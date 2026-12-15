import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A replacement for the signed-kernel numerical optimization at the
41-cap tower, given the critical-line weighted prime inequality. The
arithmetic here uses no supplied decimal values for a zeta function. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem small_norm_logs :
    And (219 / 100 <= log 9)
    (And (276 / 100 <= log 16)
    (And (3215 / 1000 <= log 25)
    (And (7 <= log 2401) (92 / 10 <= log 10000)))) := by
  have h := Real.log_two_gt_d9
  have h9 : 219 / 100 <= log 9 := by
    have a := one_sub_inv_le_log_of_pos (show 0 < (9:Real) / 2^3 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_pow] at a
    norm_num at a
    linarith
  have h16 : 276 / 100 <= log 16 := by
    rw [show (16:Real) = 2^4 by norm_num, log_pow]
    norm_num
    linarith
  have h25 : 3215 / 1000 <= log 25 := by
    have a := one_sub_inv_le_log_of_pos (show 0 < (25:Real)^3 / 2^14 by norm_num)
    rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at a
    norm_num at a
    linarith
  have h7 : 7 <= log 2401 := by
    have a := Real.log_le_log (show (0:Real) < 2^11 by norm_num)
      (show (2:Real)^11 <= 2401 by norm_num)
    rw [log_pow] at a
    norm_num at a
    linarith
  refine And.intro h9 (And.intro h16 (And.intro h25 (And.intro h7 ?_)))
  rw [show (10000:Real) = 2^4 * 25^2 by norm_num,
    log_mul (by norm_num) (by norm_num), log_pow, log_pow]
  norm_num
  linarith

theorem dyadic_budget_cap :
    ((9 / 4 * log 2 + 1 / 2 * log 3615) - eulerMascheroniConstant -
      log (8 * Real.pi)) / 2 <= 98 / 100 := by
  have a := log_le_sub_one_of_pos (show (0:Real) < 3615 / 2^12 by norm_num)
  rw [log_div (by norm_num) (by norm_num), log_pow] at a
  norm_num at a
  have hpi : (25:Real) <= 8 * Real.pi := by linarith [Real.pi_gt_d2]
  have h := small_norm_logs.2.2.1.trans (Real.log_le_log (by norm_num) hpi)
  linarith only [h, a, Real.log_two_lt_d9, Real.one_half_lt_eulerMascheroniConstant]

theorem log_ratio_power_upper {q c : Real} (hq : 1 < q) (hc : 0 <= c)
    (h : q / (q-1) <= (1 + c/64)^64) :
    log (q / (q-1)) <= c := by
  have hp : 0 < q-1 := by linarith
  have hw := Real.log_le_log (by positivity) h
  rw [log_pow] at hw
  have hy := log_le_sub_one_of_pos (show 0 < (1 + c/64) by positivity)
  norm_num at hw
  linarith only [hw,hy]

theorem critical_cost_lower :
    1 / 2 <= log 9 / (sqrt 9 - 1) / 4 +
      log 16 / (sqrt 16 - 1) / 32 + log 25 / (sqrt 25 - 1) / 4 := by
  have h9 : sqrt 9 = 3 := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h16 : sqrt 16 = 4 := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h25 : sqrt 25 = 5 := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [h9,h16,h25]
  have h := small_norm_logs
  norm_num
  linarith only [h.1,h.2.1,h.2.2.1]

theorem euler_upper_241 (q s : Real) (hq : 1 < q) (hs : 1 <= s) :
    -log (1 - q ^ (-s)) <= log (q / (q - 1)) := by
  have hp := Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
  rw [Real.rpow_neg_one] at hp
  have hq' : 0 < q := by linarith
  have hn : 0 < 1 - Inv.inv q := by
    rw [show (1 - Inv.inv q) = (q-1)/q by field_simp <;> ring]
    have : 0 < q - 1 := by linarith
    positivity
  have he := Real.log_le_log hn (sub_le_sub_left hp 1)
  have hi : Inv.inv (1 - Inv.inv q) = q / (q-1) := by
    rw [show 1 - Inv.inv q = (q-1)/q by field_simp <;> ring]
    simp
  rw [hi.symm, Real.log_inv]
  exact neg_le_neg he

theorem dyadic_tail_10000 (q : Real) (hq : 10000 <= q) :
    log (q/(q-1)) <= log q / (sqrt q - 1) / 929 := by
  have hp : 0 < q := by linarith
  have hr : 100 <= sqrt q := by
    rw [Real.le_sqrt (by norm_num) hp.le]
    norm_num
    exact hq
  have hl := small_norm_logs.2.2.2.2.trans (Real.log_le_log (by norm_num) hq)
  have hb : 929 <= log q * (sqrt q + 1) := by nlinarith
  have hh : q-1 = (sqrt q-1)*(sqrt q+1) := by nlinarith [Real.sq_sqrt hp.le]
  have hs : 0 < sqrt q - 1 := by linarith
  have ht : 0 < q - 1 := by linarith
  have ht' : 0 < sqrt q + 1 := by positivity
  refine (log_le_sub_one_of_pos (show 0 < q / (q-1) by positivity)).trans ?_
  rw [show q / (q-1) - 1 = 1 / (q-1) by field_simp <;> ring, hh]
  field_simp
  linarith only [hb]

#print axioms dyadic_budget_cap
#print axioms critical_cost_lower
#print axioms dyadic_tail_10000
#print axioms euler_upper_241

end OddLayers
