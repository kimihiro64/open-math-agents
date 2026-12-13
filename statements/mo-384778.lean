import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-!
# Methods for multivariate polynomial equations over large finite fields

Source: https://mathoverflow.net/questions/384778 (sugyman)
Credit: @kimihiro64

The question asks for methods and asks whether resultants apply. We give
correctness specifications for two methods. No fastest method is posited.

* For the general question, take the ground field to be the rationals or
  any field. Recover extension-valued roots as simultaneous eigenvalues of
  the transpose coordinate multiplications. In the zero-dimensional case
  these are finite matrices once a quotient basis is available. The theorem
  itself does not require finite dimension or distinct simple roots.
* For the finite-field question, give each equation an independent symbolic
  weight and eliminate against the split polynomial of allowed values for
  each variable. A full finite field fits into a single finite box. This is
  why the procedure finds base-field points even in the presence of extra
  geometric roots. A nonzero final polynomial excludes the entire box.
* The binary search produces one root or certifies absence. Its depth controls
  the number of resultant tests, not their size. The method is specified
  mathematically using classical polynomial identity tests and enumerations.
-/

open MvPolynomial
noncomputable section
namespace OMA.S_mo_384778

variable {K σ ι : Type} [Field K]

/-- Coordinate algebra, with no assumption that the defining ideal is radical. -/
abbrev Coord (f : ι → MvPolynomial σ K) :=
  MvPolynomial σ K ⧸ Ideal.span (Set.range f)

/-- The transpose multiplication equations, written without choosing a basis. -/
def Joint {L : Type} [Field L] [Algebra K L] (f : ι → MvPolynomial σ K)
    (x : σ → L) (w : Coord f →ₗ[K] L) : Prop :=
  w 1 = 1 ∧ ∀ i v, w (v * Ideal.Quotient.mk (Ideal.span (Set.range f)) (X i)) = w v * x i

/-- Keep the weights of the linear combination formal, even over a tiny field. -/
def tag [Fintype ι] (f : ι → MvPolynomial σ K) : MvPolynomial σ (MvPolynomial ι K) :=
  ∑ j, MvPolynomial.map (C : K →+* MvPolynomial ι K) (f j) * C (X j)

/-- Evaluate the original variables only. -/
def atPoint (x : σ → K) : MvPolynomial σ (MvPolynomial ι K) →+* MvPolynomial ι K :=
  MvPolynomial.eval (fun i => C (x i))

/-- Regard coordinate i as a univariate indeterminate. The remaining
coordinates and the equation tags belong to the coefficient ring. -/
def sliceAt [DecidableEq σ] (i : σ) (p : MvPolynomial σ (MvPolynomial ι K)) :
    Polynomial (MvPolynomial σ (MvPolynomial ι K)) :=
  MvPolynomial.eval (fun j => if j = i then Polynomial.X else Polynomial.C (X j))
    (MvPolynomial.map (Polynomial.C.comp C) p)

/-- Eliminate a coordinate with its allowed-value polynomial as the monic input. -/
def eliminate [DecidableEq σ] (i : σ) (S : Finset K)
    (p : MvPolynomial σ (MvPolynomial ι K)) : MvPolynomial σ (MvPolynomial ι K) :=
  Polynomial.resultant (∏ a ∈ S, (Polynomial.X - Polynomial.C (C (C a)))) (sliceAt i p)

/-- A fixed elimination order. No algebraic closure or solving subroutine. -/
def sweep [DecidableEq σ] (B : σ → Finset K) (p : MvPolynomial σ (MvPolynomial ι K)) :
    List σ → MvPolynomial σ (MvPolynomial ι K)
  | [] => p
  | i :: l => eliminate i (B i) (sweep B p l)

/-- A polynomial in equation tags. The zero test is polynomial identity,
not pointwise vanishing as a function on the field of coefficients. -/
def testBox [Fintype σ] [DecidableEq σ] [Fintype ι] (f : ι → MvPolynomial σ K)
    (B : σ → Finset K) : MvPolynomial ι K :=
  atPoint (fun _ => 0) (sweep B (tag f) Finset.univ.toList)

/-- Take the first half in any fixed enumeration of the finite set. -/
def halfSet [DecidableEq K] (S : Finset K) : Finset K :=
  (S.toList.take (S.card / 2)).toFinset

open scoped Classical in
/-- One resultant test determines which half of this coordinate to keep. -/
def cutBox [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (i : σ) (B : σ → Finset K) : σ → Finset K :=
  let A := halfSet (B i)
  if testBox f (Function.update B i A) = 0 then Function.update B i A
  else Function.update B i (B i \ A)

/-- Use one binary decision per round, starting with the whole current box. -/
def narrow [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (i : σ) : ℕ → (σ → Finset K) → σ → Finset K
  | 0, B => B
  | n + 1, B => narrow f i n (cutBox f i B)

/-- Restrict all coordinates in sequence, retaining previous decisions. -/
def locate [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (n : ℕ) : List σ → (σ → Finset K) → σ → Finset K
  | [], B => B
  | i :: l, B => locate f n l (narrow f i n B)

open scoped Classical in
/-- For q ≤ 2^n, one existence test and then n binary tests per variable
suffice. These are symbolic resultant tests, not unit-cost field operations. -/
def solve [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype K] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (n : ℕ) : Option (σ → K) :=
  let B : σ → Finset K := fun _ => Finset.univ
  if testBox f B = 0 then
    let D := locate f n Finset.univ.toList B
    some (fun i => (D i).toList.headD 0)
  else none

theorem main :
    (∀ (K L σ ι : Type) [Field K] [Field L] [Algebra K L]
      (f : ι → MvPolynomial σ K) (x : σ → L),
        (∀ j, aeval x (f j) = 0) ↔ ∃! w : Coord f →ₗ[K] L, Joint f x w) ∧
    (∀ (K σ ι : Type) [Field K] [Fintype σ] [DecidableEq σ] [Fintype ι]
      (f : ι → MvPolynomial σ K) (B : σ → Finset K),
        testBox f B = 0 ↔ ∃ x : σ → K, (∀ i, x i ∈ B i) ∧ ∀ j, MvPolynomial.eval x (f j) = 0) ∧
    (∀ (K σ ι : Type) [Field K] [Fintype σ] [DecidableEq σ] [Fintype ι]
      [Fintype K] [DecidableEq K] (f : ι → MvPolynomial σ K) (n : ℕ),
        Fintype.card K ≤ 2 ^ n →
        match solve f n with
        | none => ¬ ∃ x : σ → K, ∀ j, MvPolynomial.eval x (f j) = 0
        | some x => ∀ j, MvPolynomial.eval x (f j) = 0) := by sorry

end OMA.S_mo_384778
end
