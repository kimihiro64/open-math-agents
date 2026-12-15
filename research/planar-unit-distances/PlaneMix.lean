import PlaneLaplace
import PlanePowers

/-! Fubini for the oscillatory Gaussian mixture. Absolute integrability
is proved by first integrating in the mixing variable. -/

namespace OddLayers
open MeasureTheory Real UnitDistance Function
set_option autoImplicit false
set_option maxHeartbeats 2100000

noncomputable def planeMix_phase (a p : Real) (w z : Complex) (t : Real) :=
  planePhase w z * (planeMix a p 1 t z : Complex)

theorem planeMix_integrable {a p : Real} (ha : 0 < a) (hp : 1 < p) (w : Complex) :
    Integrable (uncurry (planeMix_phase a p w)) (volume.prod planeLaplace) := by
  have hp0 := lt_trans zero_lt_one hp
  have hmeas : Measurable (uncurry (planeMix_phase a p w)) := by
    unfold planeMix_phase planeMix planeMixDensity planePhase complexGaussian uncurry
    fun_prop
  letI : SFinite planeLaplace := by unfold planeLaplace; infer_instance
  have h : forall z : Complex, Filter.Eventually (fun t =>
      Norm.norm (planeMix_phase a p w z t) = planeMix a p 1 t z) (ae planeLaplace) := by
    intro z
    refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro t ht
    have ht0 : 0 < t := ht
    have hg := Real.Gamma_pos_of_pos hp0
    dsimp only [planeMix_phase]
    rw [norm_mul,planePhase_norm,one_mul,Complex.norm_real,Real.norm_of_nonneg]
    unfold planeMix planeMixDensity complexGaussian
    positivity
  apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
  constructor
  . refine Filter.Eventually.of_forall ?_
    intro z
    exact (planeMix_slice ha hp0 zero_lt_one z).mono' (hmeas.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((h z).mono fun _ ht => le_of_eq ht)
  . apply (powerOneRadialPower_mean ha hp).1.congr
    refine Filter.Eventually.of_forall ?_
    intro z
    exact (planeLaplace_identity ha hp0 zero_lt_one z).symm.trans
      (integral_congr_ae (h z)).symm

theorem planeMix_swap {a p : Real} (ha : 0 < a) (hp : 1 < p) (w : Complex) :
    integral volume (fun z : Complex => planePhase w z *
      (((1+a*(Norm.norm z)^2)^(-p) : Real) : Complex)) =
    integral planeLaplace (fun t => integral volume (fun z => planeMix_phase a p w z t)) := by
  letI : SFinite planeLaplace := by unfold planeLaplace; infer_instance
  rw [<- integral_integral_swap (planeMix_integrable ha hp w)]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro z
  dsimp only [planeMix_phase]
  rw [integral_const_mul,integral_complex_ofReal,
    planeLaplace_identity ha (lt_trans zero_lt_one hp) zero_lt_one]

#print axioms planeMix_integrable
#print axioms planeMix_swap
end OddLayers
