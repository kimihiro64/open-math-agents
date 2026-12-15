import EulerBlocks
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

/-! A uniform charge at the root discriminant of the 41-cap tower.
The prime density at norm q is indexed by q-2, as in the tower code.
Only prime densities and the critical-line budget enter this estimate. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3000

theorem low_norm_constants :
    And (log (9 / (9-1)) <= 11790 / 100000)
      (And (log (16 / (16-1)) <= 6460 / 100000)
        (log (25 / (25-1)) <= 4085 / 100000)) := by
  refine And.intro ?_ (And.intro ?_ ?_) <;>
    apply log_ratio_power_upper <;> norm_num

theorem seven_charge :
    log (2401 / (2401-1)) <= log 2401 / (sqrt 2401 - 1) / 929 + 26 / 100000 := by
  have h : sqrt 2401 = 49 := by rw [sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [h]
  refine (log_le_sub_one_of_pos (by norm_num)).trans ?_
  norm_num
  linarith only [small_norm_logs.2.2.2.1]

theorem low_norm_ceiling (b : Nat -> Real)
    (hb : forall j, 0 <= b j)
    (h9 : b 7 = 1/4) (h16 : b 14 = 1/32) (h25 : b 23 = 1/4)
    (h7 : b 2399 <= 1/4)
    (gap : forall j : Nat, j+2 < 10000 -> Not (j = 7) -> Not (j = 14) ->
      Not (j = 23) -> Not (j = 2399) -> b j = 0)
    (sm : Summable (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))))
    (cap : tsum (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))) <=
      ((9 / 4 * log 2 + 1 / 2 * log 3615) - eulerMascheroniConstant -
        log (8 * Real.pi)) / 2)
    (s : Real) (hs : 1 <= s) :
    tsum (fun j : Nat => b j * (-log (1 - ((j:Real)+2) ^ (-s)))) < 423 / 10000 := by
  let w : Nat -> Real := fun j => b j * (log (j+2) / (sqrt (j+2) - 1))
  let e : Nat -> Real := fun j => b j * (-log (1 - ((j:Real)+2) ^ (-s)))
  let A : Real := (11790/100000 - log 9 / (sqrt 9 - 1) / 929)/4
  let B : Real := (6460/100000 - log 16 / (sqrt 16 - 1) / 929)/32
  let C : Real := (4085/100000 - log 25 / (sqrt 25 - 1) / 929)/4
  let D : Real := 26/100000/4
  let u : Nat -> Real := fun j =>
    w j / 929 + (if j = 7 then A else 0) + (if j = 14 then B else 0) +
    (if j = 23 then C else 0) + (if j = 2399 then D else 0)
  have su : HasSum u (tsum w / 929 + A + B + C + D) :=
    ((((sm.hasSum.div_const 929).add (hasSum_ite_eq (7 : Nat) A)).add
      (hasSum_ite_eq (14 : Nat) B)).add (hasSum_ite_eq (23 : Nat) C)).add
      (hasSum_ite_eq (2399 : Nat) D)
  have bound (j : Nat) : e j <= u j := by
    have pos : 1 < (j : Real)+2 := by
      have : 0 <= (j : Real) := by positivity
      linarith
    have he := mul_le_mul_of_nonneg_left (euler_upper_241 _ _ pos hs) (hb j)
    apply le_trans he
    by_cases hj : j = 7
    case pos =>
      subst j
      norm_num [u,w,A,h9]
      linarith only [low_norm_constants.1]
    by_cases hk : j = 14
    case pos =>
      subst j
      norm_num [u,w,B,h16]
      linarith only [low_norm_constants.2.1]
    by_cases hl : j = 23
    case pos =>
      subst j
      norm_num [u,w,C,h25]
      linarith only [low_norm_constants.2.2]
    by_cases hm : j = 2399
    case pos =>
      subst j
      have ht := mul_le_mul_of_nonneg_left seven_charge (hb 2399)
      norm_num at ht
      norm_num [u,w,D]
      linarith only [h7,ht]
    simp only [u,w,if_neg hj,if_neg hk,if_neg hl,if_neg hm, add_zero]
    by_cases ha : j+2 < 10000
    case pos =>
      rw [gap j ha hj hk hl hm]
      simp
    case neg =>
      have hd : 10000 <= (j:Real)+2 := by exact_mod_cast Nat.le_of_not_gt ha
      have ha' := mul_le_mul_of_nonneg_left (dyadic_tail_10000 _ hd) (hb j)
      linarith only [ha']
  have hn (j : Nat) : 0 <= e j := by
    have hp : 1 < (j : Real)+2 := by
      have : 0 <= (j : Real) := by positivity
      linarith
    have hpos := Real.rpow_lt_one_of_one_lt_of_neg hp (show -s < 0 by linarith)
    apply mul_nonneg (hb j)
    apply neg_nonneg.mpr
    exact Real.log_nonpos (by linarith) (sub_le_self _ (by positivity))
  have se : Summable e := Summable.of_nonneg_of_le hn bound su.summable
  have hsum : tsum e <= tsum w / 929 + A + B + C + D :=
    (se.tsum_le_tsum bound su.summable).trans su.tsum_eq.le
  have hc : tsum w <= 98/100 := cap.trans dyadic_budget_cap
  change tsum e < 423/10000
  unfold A B C D at hsum
  linarith only [hsum,hc,critical_cost_lower]

#print axioms low_norm_ceiling

end OddLayers
