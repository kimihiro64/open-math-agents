import HyperbolicParameters

/-! The two Tonelli interchanges for the joint density on the complex pair
and the full real shift axis. All densities used for them are nonnegative. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2500000
attribute [local instance] powerOne_prob

theorem pairedPlaneDensity_measurable (a b d : Real) :
    Measurable (Function.uncurry (pairedPlaneDensity a b d)) := by
  unfold Function.uncurry pairedPlaneDensity planeEdgeDensity planeBase
  fun_prop

theorem pairedFeynman_measurable (a b d : Real) :
    Measurable (Function.uncurry (pairedFeynman a b d)) := by
  unfold Function.uncurry pairedFeynman planeSliceIntegral powerOneLog planeGap
  fun_prop

theorem reducedPairLaw_integral {L : Real} (hL : 15/2 <= L) (b d : Real) :
    And (Integrable (reducedPairLaw L b d) powerOnePairs)
      (integral powerOnePairs (reducedPairLaw L b d) =
        (Real.pi/exp (-L))^2 * ((b+2*d)*integral powerOnePairs (powerOneOverlap L) +
          d*integral powerOnePairs (powerOneEnergy L))) := by
  have h := (powerOneOverlap_bounds hL).1.const_mul (b+2*d)
  have k := (powerOneEnergy_bounds hL).1.const_mul d
  refine And.intro ((h.fun_add k).const_mul _) ?_
  unfold reducedPairLaw
  rw [integral_const_mul,integral_add h k,integral_const_mul,integral_const_mul]

noncomputable def planeSpatialAverage (a b d u : Real) :=
  integral (volume.prod volume) (pairedPlaneDensity a b d u)

theorem planeSpatialAverage_integral {L b d : Real} (hL : 15/2 <= L)
    (hb : 0 <= b) (hd : 0 <= d) :
    And (Integrable (planeSpatialAverage (exp (-L)) b d))
      (integral volume (planeSpatialAverage (exp (-L)) b d) =
        integral powerOnePairs (reducedPairLaw L b d)) := by
  have h := reducedPairLaw_integral hL b d
  refine (positive_product_switch (m := powerOnePairs) (n := volume)
    (H := planeSpatialAverage (exp (-L)) b d)
    (pairedFeynman_measurable (exp (-L)) b d) ?_ ?_ h.1).2
  . apply powerOne_pair_domain.mono
    intro x hx
    have r := pairedFeynman_integral hL b d hx
    exact And.intro r.1 (And.intro (pairedFeynman_nonneg (exp_pos _) hb hd hx) r.2)
  . exact Filter.Eventually.of_forall
      (fun u => (pairedPlaneDensity_integral (exp_pos _) hb hd u).2.symm)

noncomputable def shiftedPlaneMoment (a b d : Real) :=
  Function.uncurry (pairedPlaneDensity a b d)

theorem shiftedPlaneMoment_interchange {L b d : Real} (hL : 15/2 <= L)
    (hb : 0 <= b) (hd : 0 <= d) :
    And (Integrable (shiftedPlaneMoment (exp (-L)) b d) (volume.prod (volume.prod volume)))
      (integral (volume.prod (volume.prod volume)) (shiftedPlaneMoment (exp (-L)) b d) =
        (Real.pi/exp (-L))^2 * ((b+2*d)*integral powerOnePairs (powerOneOverlap L) +
          d*integral powerOnePairs (powerOneEnergy L))) := by
  have hi := planeSpatialAverage_integral hL hb hd
  have hh := reducedPairLaw_integral hL b d
  have hu : Integrable (shiftedPlaneMoment (exp (-L)) b d) (volume.prod (volume.prod volume)) := by
    apply (integrable_prod_iff (pairedPlaneDensity_measurable (exp (-L)) b d).aestronglyMeasurable).mpr
    refine And.intro (Filter.Eventually.of_forall
      (fun u => (pairedPlaneDensity_integral (exp_pos _) hb hd u).1)) (hi.1.congr ?_)
    apply Filter.Eventually.of_forall
    intro u
    apply integral_congr_ae
    exact Filter.Eventually.of_forall
      (fun w => (Real.norm_of_nonneg (pairedPlaneDensity_nonneg (exp_pos _) hb hd u w)).symm)
  exact And.intro hu ((integral_prod _ hu).trans (hi.2.trans hh.2))

#print axioms pairedPlaneDensity_measurable
#print axioms pairedFeynman_measurable
#print axioms planeSpatialAverage_integral
#print axioms shiftedPlaneMoment_interchange
end OddLayers
