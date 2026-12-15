import PlaneVariance
import WindowLaw
import UnitDistance.GeometryEndpointExchange

/-! Normalize the complex edge law at power one and identify both
endpoint means by reflection. -/

namespace OddLayers
open MeasureTheory Real UnitDistance ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 2100000

noncomputable def planeEnergy_measure (L : Real) :
    Measure (Prod Real (Prod Complex Complex)) :=
  overlapLaw volume (firstEnergy (planeEnergy_cost (exp (-L))))
    (secondEnergy (planeEnergy_cost (exp (-L))) powerOneStep) (profile_mass L)

theorem planeVariance_overlap {L : Real} (hL : 15/2 <= L) :
    IsProbabilityMeasure (planeEnergy_measure L) := by
  apply overlapLaw_probability _ _ _ (profile_mass_pos hL)
  . simp only [firstEnergy,secondEnergy,planeEnergy_product (exp_pos (-L))]
    exact (shiftedPlaneMoment_mass hL).1
  . simp only [firstEnergy,secondEnergy,planeEnergy_product (exp_pos (-L))]
    exact (shiftedPlaneMoment_mass hL).2

theorem planeVariance_moment {L : Real} (hL : 15/2 <= L) :
    And (MemLp (fun z : Prod Real (Prod Complex Complex) =>
        planeEnergy_cost (exp (-L)) z.2) 2 (planeEnergy_measure L))
      (integral (planeEnergy_measure L) (fun z => planeEnergy_cost (exp (-L)) z.2) =
        profile_energy L) := by
  let a := exp (-L)
  have ha : 0 < a := exp_pos _
  have hpos (z) : 0 < powerOnePair a z :=
    mul_pos (powerOnePlane_pos ha _) (powerOnePlane_pos ha _)
  have hp := profile_mass_pos hL
  let F := fun z => ENNReal.ofReal (powerOnePair a z/profile_mass L)
  have he : planeEnergy_measure L =
      (volume : Measure (Prod Real (Prod Complex Complex))).withDensity F := by
    unfold planeEnergy_measure overlapLaw
    simp only [firstEnergy,secondEnergy,planeEnergy_product (exp_pos (-L))]
    rfl
  have hf : Measurable F := ((planeEnergy_measurable a).div_const _).ennreal_ofReal
  have hfr (z) : (F z).toReal = powerOnePair a z/profile_mass L :=
    ENNReal.toReal_ofReal (div_nonneg (hpos z).le hp.le)
  have hm : Measurable (fun z : Prod Real (Prod Complex Complex) =>
      planeEnergy_cost a z.2) := by
    unfold planeEnergy_cost powerOnePlane planeBase
    fun_prop
  rw [he]
  constructor
  . apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    rw [integrable_withDensity_iff_integrable_smul' hf
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply ((planeVariance_integrable ha).div_const (profile_mass L)).congr
    refine Filter.Eventually.of_forall ?_
    intro z
    simp only [smul_eq_mul,hfr]
    dsimp [a]
    ring
  . rw [integral_withDensity_eq_integral_toReal_smul hf
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    have ht := (shiftedPlaneMoment_energy hL).2
    rw [(shiftedPlaneMoment_mass hL).2,<- integral_div] at ht
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)) ht
    intro z
    simp only [smul_eq_mul,hfr,planeEnergy_cost,powerOneSpatial]
    dsimp [a]
    ring

#print axioms planeVariance_overlap
#print axioms planeVariance_moment
end OddLayers
