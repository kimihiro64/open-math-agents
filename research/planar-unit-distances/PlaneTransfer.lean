import PlaneShiftMoment

/-! Both endpoint means and variances under the same probability
measure, for edge energy (p = 1) and counting energy (arbitrary p). -/
namespace OddLayers
open MeasureTheory Real UnitDistance ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem planeVariance_counting {L : Real} (hL : 15/2 <= L) (p : Real) :
    let E := planeEnergy_cost (exp (-L))
    let mu := planeEnergy_measure L
    let X := firstEnergy (D := Real) E
    let Y := secondEnergy E powerOneStep
    sufficient_window_data mu (fun z => p*X z) (fun z => p*Y z)
      (p*profile_energy L) (p^2 * variance X mu) 1 := by
  let E := planeEnergy_cost (exp (-L))
  let mu := planeEnergy_measure L
  let X := firstEnergy (D := Real) E
  let Y := secondEnergy E powerOneStep
  have he : Measurable E := by
    unfold E planeEnergy_cost powerOnePlane planeBase
    fun_prop
  have hstep : Measurable powerOneStep := UnitDistance.Witness.measurable_reciprocalPairStep
  have hm : supportedOverlapMeasure (volume : Measure Real)
      (volume : Measure (Prod Complex Complex)) powerOneStep Set.univ = volume := by
    simp [supportedOverlapMeasure, <- Measure.volume_eq_prod]
  letI : (volume : Measure (Prod Complex Complex)).IsAddLeftInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  letI : (volume : Measure (Prod Complex Complex)).IsNegInvariant := by
    constructor
    exact ((Measure.measurePreserving_neg (volume : Measure Complex)).prod
      (Measure.measurePreserving_neg (volume : Measure Complex))).map_eq
  have hneg : forall w, E (-w) = E w := by
    intro w
    simp [E,planeEnergy_cost,powerOnePlane,planeBase]
  have ht := even_supported_endpoint_moments (volume : Measure Real)
    (volume : Measure (Prod Complex Complex)) powerOneStep hstep Set.univ MeasurableSet.univ
    (by simp) E hneg (profile_mass L)
  rw [hm] at ht
  have hx : MemLp X 2 mu := (planeVariance_moment hL).1
  have hy : And (MemLp Y 2 mu)
      (And (integral mu Y = integral mu X) (variance Y mu = variance X mu)) := ht hx
  have hmean : integral mu X = profile_energy L := (planeVariance_moment hL).2
  have hmx : Measurable X := he.comp measurable_snd
  have hmy : Measurable Y := he.comp (measurable_snd.add (hstep.comp measurable_fst))
  change sufficient_window_data mu (fun z => p*X z) (fun z => p*Y z)
    (p*profile_energy L) (p^2 * variance X mu) 1
  refine sufficient_window_data.mk (hmx.const_mul p) (hmy.const_mul p)
    (hx.const_mul p) (hy.1.const_mul p) ?_ ?_ ?_ ?_
  . rw [integral_const_mul,hmean]
  . rw [integral_const_mul,hy.2.1,hmean]
  . rw [variance_const_mul,mul_one]
  . rw [variance_const_mul,hy.2.2,mul_one]

#print axioms planeVariance_counting
end OddLayers
