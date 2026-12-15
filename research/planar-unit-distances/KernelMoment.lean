import KernelMean
import KernelDefect

/-! A single primitive for the logarithmic second moment PLUS the
limiting kernel. Its value at the endpoints eliminates the dilogarithm. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def powerOneCross (t : Real) :=
  powerOneLog t * (powerOneLog t + powerOneLog (1-t)) + powerOneLog t / (1-t)

noncomputable def powerOnePrimitive (t : Real) :=
  t*log t^2 + t*log t*log (1-t) + 3*(t-t*log t) + ((1-t)*log (1-t)-(1-t))

theorem powerOnePrimitive_continuous : ContinuousOn powerOnePrimitive (Icc 0 1) := by
  have hc : Continuous (fun t : Real => 1-t) := continuous_const.sub continuous_id'
  have h1 : ContinuousOn (fun t : Real => t*log t^2) (Icc 0 1) := by
    have h : Continuous (fun t => 4*(sqrt t * log (sqrt t))^2) :=
      continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
    apply h.continuousOn.congr
    intro x hx
    change x*log x^2 = 4*(sqrt x*log (sqrt x))^2
    rw [mul_pow,Real.sq_sqrt hx.1,Real.log_sqrt hx.1]
    ring
  have h2 : ContinuousOn (fun t : Real => t*log t*log (1-t)) (Icc 0 1) := by
    intro x hx
    by_cases he : x = 1
    . subst x
      have hu : Continuous (fun t : Real => -((1-t)*log (1-t))) :=
        (Real.continuous_mul_log.comp hc).neg
      have hut : Tendsto (fun t : Real => -((1-t)*log (1-t))) (nhdsWithin 1 (Icc 0 1))
          (nhds 0) := by simpa using (hu.continuousWithinAt (x := 1) (s := Icc 0 1)).tendsto
      change Tendsto _ _ (nhds (1*log 1*log (1-1)))
      rw [log_one, mul_zero, zero_mul]
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hut
      . apply Filter.Eventually.mono self_mem_nhdsWithin
        intro y hy
        exact mul_nonneg_of_nonpos_of_nonpos (Real.mul_log_nonpos hy.1 hy.2)
          (Real.log_nonpos (sub_nonneg.mpr hy.2) (by linarith [hy.1]))
      . apply Filter.Eventually.mono self_mem_nhdsWithin
        intro y hy
        have h := Real.self_sub_one_le_mul_log hy.1
        have hg : log (1-y) <= 0 :=
          Real.log_nonpos (sub_nonneg.mpr hy.2) (by linarith [hy.1])
        linarith [mul_le_mul_of_nonpos_right h hg]
    . exact (Real.continuous_mul_log.continuousAt.mul
        (hc.continuousAt.log (sub_ne_zero.mpr (Ne.symm he)))).continuousWithinAt
  exact ((h1.add h2).add (continuous_const.mul
    (continuous_id'.sub Real.continuous_mul_log)).continuousOn).add
     ((Real.continuous_mul_log.comp hc).sub hc).continuousOn

theorem powerOnePrimitive_deriv (x : Real) (hx : Membership.mem (Ioo (0 : Real) 1) x) :
    HasDerivAt powerOnePrimitive (powerOneCross x) x := by
  have a := hasDerivAt_id' x
  have b := Real.hasDerivAt_log hx.1.ne'
  have c := Real.hasDerivAt_mul_log hx.1.ne'
  have d := (hasDerivAt_id' x).const_sub 1
  have e := (Real.hasDerivAt_log (sub_pos.mpr hx.2).ne').comp x d
  have f := (Real.hasDerivAt_mul_log (sub_pos.mpr hx.2).ne').comp x d
  have h := (((a.mul (b.pow 2)).add (c.mul e)).add
    ((a.sub c).const_mul 3)).add (f.sub d)
  refine HasDerivAt.congr_deriv h ?_
  unfold powerOneCross powerOneLog
  have hz := hx.1.ne'
  have hy := (sub_pos.mpr hx.2).ne'
  simp only [Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  <;> ring

theorem powerOneCross_pos {x : Real} (hx : Membership.mem (Ioo (0 : Real) 1) x) :
    0 <= powerOneCross x := by
  have a := powerOneLog_pos hx
  have b : 0 <= powerOneLog (1-x) :=
    powerOneLog_pos (And.intro (sub_pos.mpr hx.2) (by linarith [hx.1]))
  exact add_nonneg (mul_nonneg a (add_nonneg a b)) (div_nonneg a (sub_pos.mpr hx.2).le)

theorem powerOneCross_mean :
    And (IntegrableOn powerOneCross (Ioo 0 1))
      (integral (volume.restrict (Ioo 0 1)) powerOneCross = 4) := by
  have h := chord_unit_interval powerOnePrimitive_continuous powerOnePrimitive_deriv
    (fun _ hx => powerOneCross_pos hx)
  norm_num [powerOnePrimitive] at h
  exact h

#print axioms powerOnePrimitive_continuous
#print axioms powerOnePrimitive_deriv
#print axioms powerOneCross_mean
end OddLayers
