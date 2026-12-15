import CubicOverPadics
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Tactic.FieldSimp

/-! This specific cubic stays irreducible in a field of dyadic degree.
Over a characteristic-zero field containing the radical, the other
two roots are obtained explicitly from any one root. -/

namespace OddLayers
open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem cubic_monic_degree :
    And cubic_polynomial.Monic (cubic_polynomial.natDegree = 3) := by
  have h : (C (27 : Int) * X + C 82).natDegree < 3 := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    apply max_lt
    . exact lt_of_le_of_lt (natDegree_C_mul_le _ X) (by simp)
    . simp
  unfold cubic_polynomial
  rw [add_assoc]
  constructor
  . apply monic_X_pow_add
    exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)
  . rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; exact h),
      natDegree_X_pow]

theorem cubic_irreducible_rat :
    Irreducible (cubic_polynomial.map (algebraMap Int Rat)) := by
  have hm := cubic_monic_degree.1
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  letI : Fact (Nat.Prime 7) := Fact.mk (by decide)
  let F := algebraMap Int (ZMod 7)
  apply Monic.irreducible_of_irreducible_map F _ hm
  have hd := (hm.natDegree_map F).trans cubic_monic_degree.2
  apply ((hm.map F).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) hd.le).mpr
  refine Multiset.eq_zero_iff_forall_notMem.mpr ?_
  intro x hx
  have hx' := (mem_roots (hm.map F).ne_zero).mp hx
  rw [IsRoot.def, eval_map_algebraMap] at hx'
  have h7 : forall y : ZMod 7, Not (y^3 + 27*y + 82 = 0) := by decide
  exact h7 x (by simpa [cubic_polynomial, map_ofNat] using hx')

theorem cubic_irreducible_dyadic (K : Type) [Field K] [CharZero K] [Algebra Rat K]
    (n : Nat) (hn : Module.finrank Rat K = 2^n) :
    Irreducible (cubic_polynomial.map (algebraMap Int K)) := by
  have hm := cubic_monic_degree.1
  have hd := (hm.natDegree_map (algebraMap Int K)).trans cubic_monic_degree.2
  apply ((hm.map _).irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) hd.le).mpr
  refine Multiset.eq_zero_iff_forall_notMem.mpr ?_
  intro x hx
  have hx' := (mem_roots (hm.map _).ne_zero).mp hx
  rw [IsRoot.def, eval_map_algebraMap] at hx'
  have hq : aeval x (cubic_polynomial.map (algebraMap Int Rat)) = 0 := by
    rw [aeval_map_algebraMap]
    exact hx'
  have hmin := minpoly.eq_of_irreducible_of_monic cubic_irreducible_rat hq (hm.map _)
  have hi : IsIntegral Rat x := Exists.intro _ (And.intro (hm.map _) hq)
  have hdiv := Module.finrank_dvd_finrank_right Rat
    (IntermediateField.adjoin Rat ({x} : Set K)) K
  rw [IntermediateField.adjoin.finrank hi, <- hmin, hm.natDegree_map,
    cubic_monic_degree.2, hn] at hdiv
  exact (by decide : Not (Dvd.dvd (3 : Nat) 2)) (Nat.prime_three.dvd_of_dvd_pow hdiv)

theorem cubic_splits_of_radical {L : Type} [Field L] [CharZero L]
    (r s : L) (hr : r^3 + 27*r + 82 = 0) (hs : s^2 = -7230) :
    (cubic_polynomial.map (algebraMap Int L)).Splits := by
  have hprod : (3*r^2 + 27)^2 * (-3*r^2 - 108) = (6*s)^2 := by
    linear_combination (-27*r^3 - 729*r + 2214) * hr - 36 * hs
  have hn : Not (3*r^2 + 27 = 0) := by
    intro h
    rw [h, mul_pow, hs] at hprod
    norm_num at hprod
  let t := 6*s / (3*r^2 + 27)
  have ht : t^2 = -3*r^2 - 108 := by
    unfold t
    rw [div_pow, div_eq_iff (pow_ne_zero _ hn), mul_comm (-3*r^2 - 108)]
    exact hprod.symm
  let u := (-r + t)/2
  let v := (-r - t)/2
  have h1 : u + v = -r := by unfold u v; ring
  have h2 : u*v = r^2 + 27 := by unfold u v; linear_combination -ht/4
  have h3 : (X - C u)*(X - C v) = X^2 + C r*X + C (r^2 + 27) := by
    calc
      _ = X^2 - C (u+v)*X + C (u*v) := by rw [map_add, map_mul]; ring
      _ = _ := by rw [h1, h2, map_neg]; ring
  have h4 : cubic_polynomial.map (algebraMap Int L) =
      (X - C r)*((X - C u)*(X - C v)) := by
    have hc : (C r)^3 + 27*C r + 82 = 0 := by
      simpa [map_ofNat] using congrArg (C : RingHom L (Polynomial L)) hr
    rw [h3]
    simp only [cubic_polynomial, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_mul, Polynomial.map_X, map_ofNat, map_add, map_pow]
    linear_combination hc
  rw [h4]
  exact (Splits.X_sub_C r).mul ((Splits.X_sub_C u).mul (Splits.X_sub_C v))

#print axioms cubic_irreducible_dyadic
#print axioms cubic_splits_of_radical

end OddLayers
