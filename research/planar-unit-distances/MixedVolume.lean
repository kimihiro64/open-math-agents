import TensorWeight
import TensorFinite
import MixedIntegral

/-! Evaluate the counting mass on the entire mixed space and
bound the volume of the sublevel window by exponential weighting. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type*} [Fintype I] {G U : I -> Type*}
  [forall i, AddCommGroup (G i)] [forall i, TopologicalSpace (G i)]
  [forall i, IsTopologicalAddGroup (G i)] [forall i, SecondCountableTopology (G i)]
  [forall i, MeasurableSpace (G i)] [forall i, BorelSpace (G i)]
  [forall i, MeasurableSpace (U i)] (g : I -> Grid) (mu : forall i, Measure (G i))
  [forall i, SigmaFinite (mu i)] [forall i, (mu i).IsAddRightInvariant]
  [forall i, (mu i).IsAddLeftInvariant] [forall i, (mu i).IsNegInvariant]
  (B : forall i, BallSystem (G i) (mu i) (g i).q)
  (S : forall i, (B i).ReciprocalSteps (U i))
  (nu : forall i, Measure (U i)) [forall i, IsProbabilityMeasure (nu i)]
variable {J K : Type*} [Fintype J] [Fintype K] (L p : K -> Real)

noncomputable def allocatedMixedMass (J : Type*) [Fintype J] (L p : K -> Real) :=
  allocatedTensorMass J L p * allocatedFiniteMass g

noncomputable def allocatedMixedWeight (x : MixedPositionCoordinates J K G) :=
  allocatedTensorWeight L p x.1 * allocatedFiniteWeight g mu B x.2

theorem allocated_mixed_count_weight (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q) :
    (allocatedMixedSupport g mu B J K).indicator
      (fun x => exp (-allocatedMixedCount g mu B L p x)) =
      allocatedMixedWeight g mu B L p := by
  classical
  funext x
  have hs : Not (allocatedFiniteWeight g mu B x.2 = 0) <->
      Membership.mem (allocatedMixedSupport g mu B J K) x :=
    allocated_finite_support g mu B hb hq x.2
  by_cases hz : allocatedFiniteWeight g mu B x.2 = 0
  . have hn := mt hs.mpr (not_not.mpr hz)
    rw [Set.indicator_of_notMem hn,allocatedMixedWeight,hz,mul_zero]
  . rw [Set.indicator_of_mem (hs.mp hz),allocatedMixedWeight]
    dsimp only [allocatedMixedCount]
    rw [neg_add,Real.exp_add,allocated_tensor_count_weight,allocated_finite_eq g mu B hb hq _ hz]

theorem allocated_mixed_integral (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hp : forall j, 1 < p j) :
    let W := allocatedMixedSupport g mu B J K
    let P := allocatedMixedCount g mu B L p (J := J)
    let rho := (mixedPositionMeasure mu).restrict W
    And (Integrable (fun x => exp (-P x)) rho)
      (integral rho (fun x => exp (-P x)) = allocatedMixedMass g J L p) := by
  have hs := allocated_mixed_support_measurable g mu B J K
  have he := allocated_mixed_count_weight g mu B L p J hb hq
  dsimp only
  constructor
  . apply (integrable_indicator_iff hs).mp
    rw [he]
    exact (allocated_tensor_integrable L p J hp).mul_prod (allocated_finite_integrable g mu B hq)
  . rw [<- integral_indicator hs,he]
    unfold mixedPositionMeasure allocatedMixedWeight
    rw [integral_prod_mul (allocatedTensorWeight L p (J := J)) (allocatedFiniteWeight g mu B),
      allocated_tensor_integral,allocated_finite_integral g mu B hq]
    rfl

theorem allocated_mixed_volume (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hp : forall j, 1 < p j) (T : Real) :
    let W := supportedWindow (allocatedMixedSupport g mu B J K)
      (allocatedMixedCount g mu B L p) T
    let m := mixedPositionMeasure mu W
    And (Not (m = Top.top)) (m.toReal <= allocatedMixedMass g J L p * exp T) := by
  have hi := allocated_mixed_integral g mu B L p J hb hq hp
  have hm := allocated_mixed_count_measurable g mu B L p J
  have hw : Integrable (fun x => exp (-1 * allocatedMixedCount g mu B L p x))
      ((mixedPositionMeasure mu).restrict (allocatedMixedSupport g mu B J K)) := by
    simpa only [neg_one_mul] using hi.1
  have ht := supported_energy_window_finite _ _ _ 1 T zero_le_one hm hw
  refine And.intro ht ?_
  have hu := supported_energy_window_volume _ _ _ 1 T zero_le_one hm hw ht
  rw [mul_comm (allocatedMixedMass g J L p)]
  simpa only [neg_one_mul,one_mul,measureReal_def,hi.2] using hu

#print axioms allocated_mixed_integral
#print axioms allocated_mixed_volume
end OddLayers
