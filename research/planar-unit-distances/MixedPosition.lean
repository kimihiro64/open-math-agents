import ArchTensor
import ShellTensor
import JointCoordinates

/-! Regroup all displacement and position coordinates with the two
endpoint support restrictions, for nonidentical local profiles. -/
namespace OddLayers
open MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3700000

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

noncomputable def allocatedMixedStep (J : Type*) (d : MixedDisplacementCoordinates K U) :
    MixedPositionCoordinates J K G :=
  (tensorStep d.1, allocatedFiniteStep g mu B S d.2)

def allocatedMixedSupport (J K : Type*) : Set (MixedPositionCoordinates J K G) :=
  {x | forall i, Membership.mem (Function.support
    ((B i).shellProfile (g i).k (g i).indexSet (g i).edgeWeight)) (x.2 i)}

noncomputable def allocatedMixedEnergy (x : MixedPositionCoordinates J K G) :=
  allocatedEdgeEnergy L x.1 + allocatedFiniteEnergy g mu B x.2

noncomputable def allocatedMixedCount (x : MixedPositionCoordinates J K G) :=
  allocatedPointEnergy L p x.1 + allocatedFiniteCount g mu B x.2

noncomputable def allocatedMixedBase (J K : Type*) [Fintype J] [Fintype K] :
    Measure (MixedEndpointCoordinates J K G U) :=
  volume.prod (allocatedFiniteBase g mu B S nu)

def allocatedPlate (i : I) : Set (Prod (Prod Int (U i)) (Prod (G i) (G i))) :=
  let P := Function.support ((B i).shellProfile (g i).k (g i).indexSet (g i).edgeWeight)
  {z | And (Membership.mem P z.2) (Membership.mem P (z.2 + (S i).step z.1.1 z.1.2))}

theorem allocated_mixed_preserving (J K : Type*) [Fintype J] [Fintype K] :
    MeasurePreserving (mixedOverlapCoordinates :
      MeasurableEquiv (Prod (MixedDisplacementCoordinates K U)
        (MixedPositionCoordinates J K G)) (MixedEndpointCoordinates J K G U))
      (supportedOverlapMeasure (mixedDisplacementMeasure nu) (mixedPositionMeasure mu)
        (allocatedMixedStep g mu B S J) (allocatedMixedSupport g mu B J K))
      (allocatedMixedBase g mu B S nu J K) := by
  let e : MeasurableEquiv (Prod (MixedDisplacementCoordinates K U)
      (MixedPositionCoordinates J K G)) (MixedEndpointCoordinates J K G U) := mixedOverlapCoordinates
  let T : Set (MixedEndpointCoordinates J K G U) :=
    SProd.sprod (Set.univ : Set (TensorEndpointCoordinates J K)) (Set.pi Set.univ (allocatedPlate g mu B S))
  have hu : MeasurePreserving e ((mixedDisplacementMeasure nu).prod (mixedPositionMeasure mu))
      (mixedUnrestrictedBase mu nu) := mixedOverlapCoordinates_unrestricted mu nu
  have ht : allocatedMixedBase g mu B S nu J K =
      (mixedUnrestrictedBase mu nu).restrict T := by
    unfold T mixedUnrestrictedBase
    erw [<- Measure.prod_restrict,Measure.restrict_univ,Measure.restrict_pi_pi]
    rfl
  let R := allocatedMixedSupport g mu B J K
  let D := allocatedMixedStep g mu B S J (K := K)
  have hr : Set.preimage e T = {z | And (Membership.mem R z.2)
      (Membership.mem R (z.2 + D z.1))} := by
    ext z
    simp only [e,T,Set.mem_preimage,mixedOverlapCoordinates_apply,Set.mem_prod,Set.mem_univ,
      Set.mem_pi,forall_const,true_and,allocatedPlate,Set.mem_ofPred_eq,R,allocatedMixedSupport,
      D,allocatedMixedStep,allocatedFiniteStep,Prod.snd_add,Pi.add_apply]
    exact forall_and
  rw [ht]
  have hh := hu.restrict_preimage_emb e.measurableEmbedding T
  rw [hr] at hh
  exact hh

#print axioms allocated_mixed_preserving
end OddLayers
