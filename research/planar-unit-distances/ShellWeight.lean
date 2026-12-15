import UnitDistance.LocalOverlapLaw

/-! Reweight a restricted exponential law by a test function and
return to the unrestricted Haar integral. -/
namespace OddLayers
namespace Shell
open Real MeasureTheory UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem grid_weight_ratio {X : Type*} [MeasurableSpace X] (mu : Measure X)
    (S : Set X) (hs : MeasurableSet S)
    (E F W : X -> Real) (he : Measurable E) (hf : Measurable F)
    (hw : S.indicator (fun z => exp (-(E z + F z))) = W)
    (Z : Real) (hz : 0 < Z) (g : X -> Real) :
    integral (overlapLaw (mu.restrict S) E F Z) g =
      integral mu (fun x => W x * g x) / Z := by
  have hm : Measurable (fun z => ENNReal.ofReal (exp (-(E z + F z)) / Z)) :=
    ((he.add hf).neg.exp.div_const _).ennreal_ofReal
  rw [overlapLaw,integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    <- integral_indicator hs, <- integral_div, <- hw]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  by_cases h : Membership.mem S z
  . simp only [Set.indicator_of_mem h,smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le hz.le)]
    ring
  . simp [h]

#print axioms grid_weight_ratio
end Shell
end OddLayers
