import PlaneShift
import PlaneFubini

/-! The exact convolution formula for one complex coordinate, with
arbitrary nonnegative mass and logarithm coefficients. -/

namespace OddLayers
open Real MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 1600000
attribute [local instance] powerOne_prob

theorem planeParameterLaw_integral {a : Real} (ha : 0 < a) (u b d : Real) (z : Complex) :
    integral powerOneMeasure (fun t => planeParameterLaw a u b d t z) =
      planeEdgeDensity a u b d z := by
  let A := planeBase a z
  let B := planeBase a (z+(u : Complex))
  have m := feynmanMass_mean (planeBase_lower ha z) (planeBase_lower ha (z+(u : Complex)))
  have e := feynmanLog_mean (planeBase_lower ha z) (planeBase_lower ha (z+(u : Complex)))
  have h : (fun t => planeParameterLaw a u b d t z) =
      (fun t => b*feynmanMass A B t + d*feynmanLog A B t) := by
    funext t
    unfold planeParameterLaw planeShiftMix feynmanMass feynmanLog A B
    ring
  rw [h]
  unfold A B
  rw [integral_add (m.1.const_mul b) (e.1.const_mul d),integral_const_mul,integral_const_mul,
    m.2,e.2]
  unfold planeEdgeDensity
  ring

theorem planeParameterLaw_nonneg {a b d t : Real} (ha : 0 < a) (u : Real)
    (hb : 0 <= b) (hd : 0 <= d) (ht : Membership.mem (Ioo (0 : Real) 1) t) (z : Complex) :
    0 <= planeParameterLaw a u b d t z := by
  have h : 1 <= planeShiftMix a u t z := feynman_lower (planeBase_lower ha z)
    (planeBase_lower ha _) (Ioo_subset_Icc_self ht)
  exact div_nonneg (add_nonneg hb (mul_nonneg hd (sub_nonneg.mpr
    ((log_nonpos ht.1.le ht.2.le).trans (log_nonneg h))))) (sq_nonneg _)

theorem planeParameterLaw_measurable (a u b d : Real) :
    Measurable (Function.uncurry (planeParameterLaw a u b d)) := by
  have hc : Continuous (fun x : Prod Real Complex => planeShiftMix a u x.1 x.2) := by
    unfold planeShiftMix planeBase feynmanDenom
    fun_prop
  exact (measurable_const.add (measurable_const.mul
    ((Real.measurable_log.comp hc.measurable).sub (Real.measurable_log.comp measurable_fst)))).div
      (hc.pow 2).measurable

theorem planeSliceIntegral_integrable {a b d : Real} (ha : 0 < a) (u : Real)
    (hb : 0 <= b) (hd : 0 <= d) : Integrable (planeSliceIntegral a u b d) powerOneMeasure := by
  have hC : Continuous (planeGap a u) := by unfold planeGap; fun_prop
  have hm : Measurable (planeSliceIntegral a u b d) :=
    measurable_const.mul ((measurable_const.add (measurable_const.mul
      ((Real.measurable_log.neg.add measurable_const).add
        (Real.measurable_log.comp hC.measurable)))).div hC.measurable)
  have hi : Integrable (fun t => (Real.pi/a)*((b+d)+d*powerOneLog t)) powerOneMeasure :=
    ((integrable_const _).fun_add (Integrable.const_mul powerOneLog_mean.1 d)).const_mul _
  refine hi.mono' hm.aestronglyMeasurable ?_
  apply (ae_restrict_mem measurableSet_Ioo).mono
  intro t ht
  have h1 := planeGap_lower ha u ht
  have h0 := lt_of_lt_of_le zero_lt_one h1
  have h2 := Real.log_le_sub_one_of_pos h0
  have h3 := powerOneLog_pos ht
  have h4 := Real.log_nonneg h1
  have h5 := div_pos Real.pi_pos ha
  unfold planeSliceIntegral
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ h5.le
  apply le_of_mul_le_mul_right _ h0
  rw [show (b+d*(powerOneLog t+1+log (planeGap a u t)))/planeGap a u t*planeGap a u t =
    b+d*(powerOneLog t+1+log (planeGap a u t)) by field_simp]
  linarith [mul_le_mul_of_nonneg_left h2 hd,
    mul_le_mul_of_nonneg_left h1 (add_nonneg hb (mul_nonneg hd h3))]

theorem feynman_plane_fixed_shift {a b d : Real} (ha : 0 < a) (u : Real)
    (hb : 0 <= b) (hd : 0 <= d) :
    And (Integrable (planeEdgeDensity a u b d))
      (integral volume (planeEdgeDensity a u b d) =
        integral powerOneMeasure (planeSliceIntegral a u b d)) := by
  refine (positive_product_switch (planeParameterLaw_measurable a u b d) ?_
    (Filter.Eventually.of_forall (planeParameterLaw_integral ha u b d))
    (planeSliceIntegral_integrable ha u hb hd)).2
  apply (ae_restrict_mem measurableSet_Ioo).mono
  intro t ht
  have h := planeShiftMix_integral ha u hb hd ht
  exact And.intro h.1 (And.intro (planeParameterLaw_nonneg ha u hb hd ht) h.2)

#print axioms planeParameterLaw_integral
#print axioms planeSliceIntegral_integrable
#print axioms feynman_plane_fixed_shift
end OddLayers
