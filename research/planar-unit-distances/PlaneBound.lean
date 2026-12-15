import PlaneEnergy
import UnitDistance.StudentOverlap

/-! A displacement-dependent translation leaves spatial Haar measure
unchanged. Both terms of the pointwise variance bound are integrable. -/

namespace OddLayers
open MeasureTheory Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem planeStep_translate :
    MeasurePreserving (fun z : Prod Real (Prod Complex Complex) =>
      (z.1, z.2 + powerOneStep z.1)) volume volume := by
  have hm : Measurable powerOneStep := UnitDistance.Witness.measurable_reciprocalPairStep
  letI : (volume : Measure (Prod Complex Complex)).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact MeasurePreserving.skew_product
    (g := fun u w => w + powerOneStep u)
    (MeasurePreserving.id (volume : Measure Real))
    (measurable_snd.add (hm.comp measurable_fst))
    (Filter.Eventually.of_forall (fun u =>
      (measurePreserving_add_right (volume : Measure (Prod Complex Complex))
        (powerOneStep u)).map_eq))

theorem planeEnergy_exp {a : Real} (ha : 0 < a) (p : Real) (w : Prod Complex Complex) :
    exp (-p * planeEnergy_cost a w) = powerOneCounting a p w := by
  rw [powerOneCounting,Real.rpow_def_of_pos (powerOnePlane_pos ha w),planeEnergy_cost]
  congr 1
  ring

theorem planeEnergy_majorant {a : Real} (ha : 0 < a) :
    Integrable (fun z : Prod Real (Prod Complex Complex) =>
      exp (-(1/4)*abs z.1) * (exp (-(3/2)*planeEnergy_cost a z.2) +
        exp (-(3/2)*planeEnergy_cost a (z.2 + powerOneStep z.1)))) := by
  have h1 := UnitDistance.integrable_exp_neg_mul_abs (by norm_num : (0 : Real) < 1/4)
  have h2 := (powerOneCounting_mass ha (by norm_num : (1 : Real) < 3/2)).1
  have h : Integrable (fun z : Prod Real (Prod Complex Complex) =>
      exp (-(1/4)*abs z.1) * powerOneCounting a (3/2) z.2) := h1.mul_prod h2
  have h3 := planeStep_translate.integrable_comp_of_integrable h
  simp only [planeEnergy_exp ha, mul_add]
  exact h.add h3

#print axioms planeStep_translate
#print axioms planeEnergy_majorant
end OddLayers
