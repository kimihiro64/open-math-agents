import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod

/-!
# An Erlangen model of finite networks

Source https://mathoverflow.net/questions/394922 by apg.
Construction and proof by @kimihiro64.

A constructive answer to the question about group theory, projective
geometry and statistical symmetry. The homogeneous space here is the
ambient hyperbolic space. No transitivity of the graph is assumed.

Use the projective lines with positive Lorentz square. Each line has
a unique representative on the upper unit sheet. In the affine chart
with first coordinate one these lines give the Klein ball. The square
of the hyperbolic cosine of distance is computed directly by a ratio
of Lorentz products, independent of the representatives. The group of
sheet-preserving linear Lorentz transformations acts transitively.

Give each pair an edge probability decreasing in this invariant.
At any fixed positive scale, equality of all finite independent test
probabilities is equivalent to lying in a single group orbit.
Positions need not span the ambient space or even be distinct. The
probabilities are parameters of a law. One random sample does not
determine them.

Every finite simple graph with n nodes admits an injective realization
using 2 n² spatial coordinates. The threshold one half recovers the
graph. Its automorphisms are exactly the permutations induced by the
setwise stabilizer, and exactly the statistical symmetries of the
associated independent-edge model. This existence result does not
assert a low-dimensional embedding or a fit to any empirical network.
-/

open Finset
noncomputable section
namespace OMA.S_mo_394922

variable {D I : Type} [Fintype D]

abbrev Space (D : Type) := ℝ × (D → ℝ)

def form (x y : Space D) : ℝ := x.1 * y.1 - ∑ i, x.2 i * y.2 i

/-- Unique representatives on the upper sheet for timelike lines. -/
def Upper (x : Space D) : Prop := form x x = 1 ∧ 0 < x.1

def Motion (T : Space D ≃ₗ[ℝ] Space D) : Prop :=
  (∀ x y, form (T x) (T y) = form x y) ∧ (∀ x, Upper (T x) ↔ Upper x)

/-- Squared hyperbolic cosine in homogeneous coordinates. We use this
only on timelike lines, where both denominator factors are positive. -/
def invariant (x y : Space D) : ℝ :=
  form x y ^ 2 / (form x x * form y y)

/-- Edge probability with fixed positive scale b. -/
def chance (b : ℝ) (x y : Space D) := b / (b + invariant x y)

/-- A test names two different vertices and an observed edge bit. -/
abbrev Trial (I : Type) := {e : I × I // e.1 ≠ e.2} × Bool

/-- Independent tests, including every joint pattern of edges and
nonedges obtained by listing each unordered vertex pair once. -/
def likelihood (b : ℝ) (p : I → Space D) : List (Trial I) → ℝ
  | [] => 1
  | (e, bit) :: rest =>
    let a := chance b (p e.val.1) (p e.val.2)
    (if bit then a else 1 - a) * likelihood b p rest

def cutoff (I : Type) [Fintype I] : ℝ :=
  (2 * (Fintype.card I : ℝ) + 1/2) ^ 2

theorem main :
    (∀ (D : Type) [Fintype D],
      (∀ x : Space D, 0 < form x x →
        ∃! y : Space D, Upper y ∧ ∃ a : ℝ, a ≠ 0 ∧ y = a • x) ∧
      (∀ x y : Space D, 0 < form x x → 0 < form y y →
        ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → invariant (a • x) (b • y) = invariant x y) ∧
      (∀ x y : Space D, Upper x → Upper y →
        (∀ b : ℝ, 0 < b → 0 < chance b x y ∧ chance b x y < 1) ∧
        (∀ b : ℝ, chance b x y = chance b y x)) ∧
      ∃ H : Subgroup (Space D ≃ₗ[ℝ] Space D),
        (∀ T, T ∈ H ↔ Motion T) ∧
        (∀ x y, Upper x → Upper y → ∃ T ∈ H, T x = y) ∧
        (∀ T ∈ H, ∀ x y, invariant (T x) (T y) = invariant x y) ∧
        ∀ (I : Type) [Fintype I] (p q : I → Space D),
          (∀ i, Upper (p i)) → (∀ i, Upper (q i)) → ∀ b : ℝ, 0 < b →
            ((∀ l, likelihood b p l = likelihood b q l) ↔
              ∃ T ∈ H, ∀ i, T (p i) = q i)) ∧
    (∀ (I : Type) [Fintype I] (G : SimpleGraph I),
      ∃ p : I → Space (I × I × Bool), Function.Injective p ∧ (∀ i, Upper (p i)) ∧
        0 < cutoff I ∧
        (∀ i j, i ≠ j → (G.Adj i j ↔ 1/2 < chance (cutoff I) (p i) (p j))) ∧
        ∀ σ : Equiv.Perm I,
          ((∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ↔
            ∃ T : Space (I × I × Bool) ≃ₗ[ℝ] Space (I × I × Bool),
              Motion T ∧ ∀ i, T (p i) = p (σ i)) ∧
          ((∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ↔
            ∀ l, likelihood (cutoff I) p l = likelihood (cutoff I) (fun i => p (σ i)) l)) := by sorry

end OMA.S_mo_394922
end
