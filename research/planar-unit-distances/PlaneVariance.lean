import PlaneBound
import PlaneDecay

/-! Squared edge energy is integrable against the unnormalized
overlap, even for the borderline profile of power one. -/

namespace OddLayers
open MeasureTheory Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem planeEnergy_product {a : Real} (ha : 0 < a) (z : Prod Real (Prod Complex Complex)) :
    exp (-(planeEnergy_cost a z.2 + planeEnergy_cost a (z.2+powerOneStep z.1))) =
      powerOnePair a z := by
  rw [neg_add,Real.exp_add,planeEnergy_cost,planeEnergy_cost,neg_neg,neg_neg,
    Real.exp_log (powerOnePlane_pos ha _),Real.exp_log (powerOnePlane_pos ha _)]
  rfl

theorem planeEnergy_measurable (a : Real) :
    Measurable (powerOnePair a) := by
  unfold powerOnePair powerOnePlane powerOneStep planeBase
  fun_prop

theorem planeVariance_integrable {a : Real} (ha : 0 < a) :
    Integrable (fun z : Prod Real (Prod Complex Complex) =>
      (planeEnergy_cost a z.2)^2 * powerOnePair a z) := by
  have hp : Measurable (fun z : Prod Real (Prod Complex Complex) =>
      (planeEnergy_cost a z.2)^2 * powerOnePair a z) := by
    apply Measurable.mul _ (planeEnergy_measurable a)
    unfold planeEnergy_cost powerOnePlane planeBase
    fun_prop
  refine ((planeEnergy_majorant ha).const_mul (256*exp (log (4/a)/8))).mono'
    hp.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro z
  change Norm.norm ((planeEnergy_cost a z.2)^2 * powerOnePair a z) <= _
  rw [<- planeEnergy_product ha z, Real.norm_of_nonneg (by positivity)]
  exact planeEnergy_domination (planeEnergy_nonneg ha _) (le_add_of_nonneg_right
    (planeEnergy_nonneg ha _)) (planeEnergy_step ha z.1 z.2)

#print axioms planeVariance_integrable
end OddLayers
