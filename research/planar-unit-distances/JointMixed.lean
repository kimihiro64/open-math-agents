import MixedPosition

/-! The normalized edge law for a full allocation of all three
types of local blocks, on the physical mixed position space. -/
namespace OddLayers
open MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 4300000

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

noncomputable def allocatedMixedMean (J : Type*) [Fintype J] (L : K -> Real) :=
  allocatedTensorMean J L + allocatedFiniteMean g

noncomputable def allocatedMixedCountMean (J : Type*) [Fintype J] (L p : K -> Real) :=
  allocatedTensorCountMean J L p + allocatedFiniteCountMean g

noncomputable def allocatedMixedOverlap (J : Type*) [Fintype J] (L : K -> Real) :=
  allocatedTensorOverlap J L * allocatedFiniteMass g

noncomputable def allocatedMixedVariance (J : Type*) [Fintype J] (L p : K -> Real) :=
  allocatedTensorVariance J L p + allocatedFiniteVariance g

theorem allocated_mixed_joint (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hs : forall i n, Measurable ((S i).step n)) (hL : forall j, 15/2 <= L j) :
    let E := allocatedMixedEnergy g mu B L (J := J)
    let P := allocatedMixedCount g mu B L p (J := J)
    let D := allocatedMixedStep g mu B S J (K := K)
    joint_energy_law
      (supportedOverlapMeasure (mixedDisplacementMeasure nu) (mixedPositionMeasure mu)
        D (allocatedMixedSupport g mu B J K))
      (firstEnergy E) (secondEnergy E D) (firstEnergy P) (secondEnergy P D)
      (allocatedMixedOverlap g J L) (allocatedMixedMean g J L)
      (allocatedMixedCountMean g J L p) (allocatedMixedVariance g J L p) := by
  letI : SigmaFinite (allocatedFiniteBase g mu B S nu) := by
    letI : forall i, SigmaFinite ((B i).shellOverlapBase (S i) (nu i) (g i).k
        (g i).indexSet (g i).edgeWeight) := by
      intro i
      change SigmaFinite (((Measure.count.prod (nu i)).prod ((mu i).prod (mu i))).restrict _)
      infer_instance
    unfold allocatedFiniteBase
    infer_instance
  have ht := joint_energy_product (allocated_tensor_joint L p J hL)
    (allocated_shell_joint g mu B S nu hb hq hs)
  exact joint_energy_rearrange _ (allocated_mixed_preserving g mu B S nu J K) ht

#print axioms allocated_mixed_joint
end OddLayers
