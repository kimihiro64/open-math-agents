import PrimeCensus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Absolute convergence and domination at the endpoint. Both the
original field and its cubic extension may use the same upper
family of Euler logarithms. -/

namespace OddLayers
open Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure critical_density_data (b : Nat -> Real) : Prop where
  pos : forall j, 0 <= b j
  nine : b 7 = 1/4
  sixteen : b 14 = 1/32
  twentyfive : b 23 = 1/4
  seven : b 2399 <= 1/4
  gap : forall j : Nat, j+2 < 10000 -> Not (j = 7) -> Not (j = 14) ->
    Not (j = 23) -> Not (j = 2399) -> b j = 0
  sm : Summable (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1)))
  cap : tsum (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))) <=
    ((9 / 4 * log 2 + 1 / 2 * log 3615) - eulerMascheroniConstant -
      log (8 * Real.pi)) / 2

theorem euler_le_critical (q : Real) (hq : 2 <= q) :
    log (q / (q-1)) <= log q / (sqrt q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have h1 : 0 < sqrt q - 1 := by
    have hsq := Real.sq_sqrt hq0.le
    nlinarith [Real.sqrt_nonneg q]
  have hlo : 1/2 <= log q :=
    (show (1:Real)/2 <= log 2 by linarith only [Real.log_two_gt_d9]).trans
      (Real.log_le_log (by norm_num) hq)
  refine (Real.log_le_sub_one_of_pos (div_pos hq0 hq1)).trans ?_
  have hs : sqrt q - 1 <= (q-1) * log q := by
    have hsq := sq_nonneg (sqrt q - 1)
    nlinarith only [hsq, Real.sq_sqrt hq0.le, mul_le_mul_of_nonneg_left hlo hq1.le]
  rw [show q/(q-1)-1 = 1/(q-1) by field_simp; ring]
  field_simp
  linarith only [hs]

theorem critical_sum_at_one (b : Nat -> Real) (h : critical_density_data b) :
    exists C : Real, And (C < 423/10000)
      (forall s : Real, 1 <= s ->
        tsum (fun j : Nat => b j * (-log (1 - ((j:Real)+2) ^ (-s)))) <= C) := by
  let e := fun (s : Real) (j : Nat) => b j * (-log (1 - ((j:Real)+2) ^ (-s)))
  have h0 : forall j : Nat, 2 <= (j:Real)+2 := by
    intro j
    have : (0:Real) <= j := by positivity
    linarith
  have he : forall s : Real, 1 <= s -> Summable (e s) := by
    intro s hs
    apply Summable.of_nonneg_of_le _ _ h.sm
    . intro j
      have hp : 1 < (j:Real)+2 := by linarith [h0 j]
      have ht := Real.rpow_lt_one_of_one_lt_of_neg hp (show -s < 0 by linarith)
      exact mul_nonneg (h.pos j) (neg_nonneg.mpr
        (Real.log_nonpos (by linarith) (sub_le_self _ (by positivity))))
    . intro j
      exact mul_le_mul_of_nonneg_left ((euler_upper_241 _ _ (by linarith [h0 j]) hs).trans
        (euler_le_critical _ (h0 j))) (h.pos j)
  refine Exists.intro (tsum (e 1)) (And.intro
    (low_norm_ceiling b h.pos h.nine h.sixteen h.twentyfive h.seven h.gap h.sm h.cap 1 le_rfl) ?_)
  intro s hs
  apply (he s hs).tsum_le_tsum _ (he 1 le_rfl)
  intro j
  apply mul_le_mul_of_nonneg_left _ (h.pos j)
  have hp : 1 < (j:Real)+2 := by linarith [h0 j]
  have hz := Real.rpow_lt_one_of_one_lt_of_neg hp (show -(1:Real) < 0 by norm_num)
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz)
    (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)) 1))

#print axioms euler_le_critical
#print axioms critical_sum_at_one

end OddLayers
