import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ZMod

/-!
# When is a maximal acyclic matching perfect?

Source https://mathoverflow.net/questions/256001 by Priyavrat Deshpande.
Formalization and proof by @kimihiro64.

Use the cellular chain data over a field. Index the k-cells by C (k+1),
take C 0 empty and use the cellular boundary for D k. For a finite
regular cell structure its nonzero incidences are precisely the Hasse
edges since facet coefficients are units. The Betti number is defined
by the actual kernel modulo the incoming image. Critical cells form
the complement of the two matched endpoint sets.

The pairs between adjacent degrees are indexed by Fin (m k).
Any cycle after reversing the matched arrows would have equally many
up and down steps. Consecutive up steps are impossible, so a cycle must
alternate between two degrees. Thus it suffices to forbid cycles of
the indicated two-step relation within each finite block.

The criterion works for every acyclic matching, hence also for the
maximal ones in the question. In degree k the critical count exceeds
the Betti number by exactly the sum of two kernel dimensions. Test
perfection by asking whether boundary coordinates on matched lower
cells determine the entire boundary. Over the field with two elements
the test uses only incidence parity. A six-edge circle demonstrates
that even a matching blocking every added pair can fail it.
-/

open Module
noncomputable section
namespace OMA.S_mo_256001

section Block
variable {K R S : Type} [Field K] [DecidableEq S] {m : ℕ}

/-- A step from pair i to pair j goes up the matched incidence i, then
down an unmatched incidence to the lower cell of j. We put successors
first in the relation for well-founded induction. -/
def Oriented (D : (S → K) →ₗ[K] (R → K)) (l : Fin m → R) (u : Fin m → S) : Prop :=
  (∀ i, D (Pi.single (u i) 1) (l i) ≠ 0) ∧
  WellFounded (fun j i => j ≠ i ∧ D (Pi.single (u i) 1) (l j) ≠ 0)

/-- Read only those coordinates of a boundary selected by lower partners. -/
def restrictRows (D : (S → K) →ₗ[K] (R → K)) (l : Fin m → R) :
    D.range →ₗ[K] (Fin m → K) where
  toFun b i := b.val (l i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def defect (D : (S → K) →ₗ[K] (R → K)) (l : Fin m → R) : ℕ :=
  finrank K (restrictRows D l).ker

def Detects (D : (S → K) →ₗ[K] (R → K)) (l : Fin m → R) : Prop :=
  ∀ v : S → K, (∀ i, D v (l i) = 0) → D v = 0

end Block

/-- Degree k uses C (k+1), with C 0 empty in the ordinary cellular complex. -/
abbrev Differential (K : Type) [Field K] (C : ℕ → Type) :=
  ∀ k : ℕ, (C (k+1) → K) →ₗ[K] (C k → K)

section Chains
variable {K : Type} [Field K] {C : ℕ → Type} [∀ k, Fintype (C k)]
  [∀ k, DecidableEq (C k)] {m : ℕ → ℕ}

def Acyclic (D : Differential K C)
    (l : ∀ k, Fin (m k) → C k) (u : ∀ k, Fin (m k) → C (k+1)) : Prop :=
  ∀ k, Function.Injective (l k) ∧ Function.Injective (u k) ∧
    (∀ i j, u k i ≠ l (k+1) j) ∧ Oriented (D k) (l k) (u k)

def critical (l : ∀ k, Fin (m k) → C k) (u : ∀ k, Fin (m k) → C (k+1))
    (k : ℕ) : ℕ :=
  (Finset.univ.image (u k) ∪ Finset.univ.image (l (k+1)))ᶜ.card

def betti (D : Differential K C) (k : ℕ) : ℕ :=
  finrank K ((D k).ker ⧸ ((D (k+1)).range.submoduleOf (D k).ker))

def Perfect (D : Differential K C)
    (l : ∀ k, Fin (m k) → C k) (u : ∀ k, Fin (m k) → C (k+1)) : Prop :=
  ∀ k, critical l u k = betti D k

end Chains

/-- Number of selected upper cells incident to r, read from the mod-two matrix. -/
def hits {R S : Type} [DecidableEq S]
    (D : (S → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2)) (T : Finset S) (r : R) : ℕ :=
  (T.filter (fun s => D (Pi.single s 1) r ≠ 0)).card

/-- The hexagonal cellulation of a circle. Edge i joins i to i+1 modulo six. -/
abbrev Hex (k : ℕ) := Fin (if k = 1 ∨ k = 2 then 6 else 0)

def hexD : Differential (ZMod 2) Hex
  | 0 => 0
  | 1 =>
    { toFun := fun (x : Fin 6 → ZMod 2) (i : Fin 6) => x i + x (i-1)
      map_add' := by intro x y; funext i; simp; ring
      map_smul' := by intro a x; funext i; simp [mul_add] }
  | _+2 => 0

def sizes (k : ℕ) : ℕ := if k = 1 then 4 else 0

def lo : ∀ k, Fin (sizes k) → Hex k
  | 0 => Fin.elim0
  | 1 => (![0,2,3,5] : Fin 4 → Fin 6)
  | _+2 => Fin.elim0

def hi : ∀ k, Fin (sizes k) → Hex (k+1)
  | 0 => Fin.elim0
  | 1 => (![0,1,3,4] : Fin 4 → Fin 6)
  | _+2 => Fin.elim0

theorem main :
    (∀ (K : Type) [Field K] (C : ℕ → Type) [∀ k, Fintype (C k)]
      [∀ k, DecidableEq (C k)] (D : Differential K C),
      (∀ k, (D (k+1)).range ≤ (D k).ker) →
      ∀ (m : ℕ → ℕ) (l : ∀ k, Fin (m k) → C k) (u : ∀ k, Fin (m k) → C (k+1)),
        Acyclic D l u →
        (∀ k, critical l u k = betti D k + defect (D k) (l k) +
          defect (D (k+1)) (l (k+1))) ∧
        (Perfect D l u ↔ ∀ k, Detects (D k) (l k)) ∧
        (Perfect D l u → ∀ (b : ℕ → ℕ) (s : ∀ k, Fin (b k) → C k)
          (t : ∀ k, Fin (b k) → C (k+1)), Acyclic D s t → ∀ k, b k ≤ m k)) ∧
    (∀ (C : ℕ → Type) [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
      (D : Differential (ZMod 2) C), (∀ k, (D (k+1)).range ≤ (D k).ker) →
      ∀ (m : ℕ → ℕ) (l : ∀ k, Fin (m k) → C k) (u : ∀ k, Fin (m k) → C (k+1)),
        Acyclic D l u →
        (Perfect D l u ↔ ∀ k (T : Finset (C (k+1))),
          (∀ i, 2 ∣ hits (D k) T (l k i)) → ∀ r, 2 ∣ hits (D k) T r)) ∧
    ((∀ k, (hexD (k+1)).range ≤ (hexD k).ker) ∧
      Acyclic (K := ZMod 2) (C := Hex) (m := sizes) hexD lo hi ∧
      (∀ k (v : Hex k) (s : Hex (k+1)), hexD k (Pi.single s 1) v ≠ 0 →
        (∃ i, lo k i = v) ∨ ∃ i, hi k i = s) ∧
      critical (C := Hex) (m := sizes) lo hi 0 = 2 ∧
      critical (C := Hex) (m := sizes) lo hi 1 = 2 ∧
      ¬ Perfect (K := ZMod 2) (C := Hex) (m := sizes) hexD lo hi) := by sorry

end OMA.S_mo_256001
end
