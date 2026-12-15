import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate the nonnegative derivatives on the open unit interval.
The two logarithms have singularities at opposite endpoints. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def powerOneLog (t : Real) := -log t

theorem powerOneLog_pos {t : Real} (ht : Membership.mem (Ioo (0 : Real) 1) t) :
    0 <= powerOneLog t := neg_nonneg.mpr (log_nonpos ht.1.le ht.2.le)

theorem chord_unit_interval {F g : Real -> Real} (h : ContinuousOn F (Icc 0 1))
    (hd : forall x, Membership.mem (Ioo (0 : Real) 1) x -> HasDerivAt F (g x) x)
    (hp : forall x, Membership.mem (Ioo (0 : Real) 1) x -> 0 <= g x) :
    And (IntegrableOn g (Ioo (0 : Real) 1))
      (integral (volume.restrict (Ioo (0 : Real) 1)) g = F 1-F 0) := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg h hd hp
  refine And.intro (hi.mono_set Ioo_subset_Ioc_self) ?_
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (by norm_num : (0 : Real) <= 1) h hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : Real) <= 1)).mpr hi)
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : Real) <= 1),
    integral_Ioc_eq_integral_Ioo] at ht
  exact ht

theorem powerOneLog_mean :
    And (IntegrableOn powerOneLog (Ioo 0 1))
      (integral (volume.restrict (Ioo 0 1)) powerOneLog = 1) := by
  have hd : forall x, Membership.mem (Ioo (0 : Real) 1) x ->
      HasDerivAt (fun t => t-t*log t) (powerOneLog x) x := by
    intro x hx
    have h := (hasDerivAt_id' x).sub (Real.hasDerivAt_mul_log hx.1.ne')
    rw [show 1-(log x+1) = powerOneLog x by unfold powerOneLog; ring] at h
    exact h
  have h := chord_unit_interval
    ((continuous_id'.sub Real.continuous_mul_log).continuousOn) hd
    (fun _ hx => powerOneLog_pos hx)
  simpa using h

theorem powerOneLog_flip_mean :
    And (IntegrableOn (fun t => powerOneLog (1-t)) (Ioo (0 : Real) 1))
      (integral (volume.restrict (Ioo (0 : Real) 1)) (fun t => powerOneLog (1-t)) = 1) := by
  have hd : forall x, Membership.mem (Ioo (0 : Real) 1) x ->
      HasDerivAt (fun t => (1-t)*log (1-t)-(1-t)) (powerOneLog (1-x)) x := by
    intro x hx
    have u := (hasDerivAt_id' x).const_sub 1
    have h := ((Real.hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp x u).sub u
    rw [show (log (1-x)+1)*(-1)-(-1) = powerOneLog (1-x)
      by unfold powerOneLog; ring] at h
    exact h
  have u : Continuous (fun t : Real => 1-t) := continuous_const.sub continuous_id'
  have h := chord_unit_interval ((Real.continuous_mul_log.comp u).sub u).continuousOn
    hd (fun x hx => powerOneLog_pos (And.intro (sub_pos.mpr hx.2) (by linarith [hx.1])))
  simpa [Function.comp_def] using h

#print axioms chord_unit_interval
#print axioms powerOneLog_mean
#print axioms powerOneLog_flip_mean
end OddLayers
