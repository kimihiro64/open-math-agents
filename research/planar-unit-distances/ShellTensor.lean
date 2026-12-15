import JointShell
import UnitDistance.TensorMixedCoordinates

/-! The product law for a different finite grid at each prime pair.
Means and masses are independent of the choices of unit measures. -/
namespace OddLayers
open MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3300000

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

noncomputable def allocatedFiniteEnergy (x : forall i, Prod (G i) (G i)) :=
  Finset.univ.sum (fun i => (B i).shellEnergy (g i).k (g i).indexSet (g i).edgeWeight (x i))

noncomputable def allocatedFiniteCount (x : forall i, Prod (G i) (G i)) :=
  Finset.univ.sum (fun i => (B i).shellEnergy (g i).k (g i).indexSet (g i).countWeight (x i))

noncomputable def allocatedFiniteStep (d : forall i, Prod Int (U i)) :=
  fun i => (S i).step (d i).1 (d i).2

noncomputable def allocatedFiniteBase : Measure (FiniteEndpointCoordinates G U) :=
  Measure.pi (fun i => (B i).shellOverlapBase (S i) (nu i) (g i).k
    (g i).indexSet (g i).edgeWeight)

noncomputable def allocatedFiniteMass :=
  Finset.univ.prod (fun i => ((g i).q:Real)^(g i).k * total (g i).marks)

noncomputable def allocatedFiniteMean :=
  Finset.univ.sum (fun i => -(momentZ (g i).marks) / total (g i).marks)

noncomputable def allocatedFiniteCountMean :=
  Finset.univ.sum (fun i => -(momentX (g i).marks) / total (g i).marks)

noncomputable def allocatedFiniteVariance :=
  Finset.univ.sum (fun i => shellVarianceBound (g i))

theorem allocated_shell_joint {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hs : forall i n, Measurable ((S i).step n)) :
    let F := fun z : FiniteEndpointCoordinates G U => fun i => (z i).2
    let H := fun z : FiniteEndpointCoordinates G U =>
      F z + allocatedFiniteStep g mu B S (fun i => (z i).1)
    joint_energy_law (allocatedFiniteBase g mu B S nu)
      (fun z => allocatedFiniteEnergy g mu B (F z))
      (fun z => allocatedFiniteEnergy g mu B (H z))
      (fun z => allocatedFiniteCount g mu B (F z))
      (fun z => allocatedFiniteCount g mu B (H z))
      (allocatedFiniteMass g) (allocatedFiniteMean g)
      (allocatedFiniteCountMean g) (allocatedFiniteVariance g) := by
  let M := fun i => (B i).shellOverlapBase (S i) (nu i) (g i).k
    (g i).indexSet (g i).edgeWeight
  letI : forall i, SigmaFinite (M i) := by
    intro i
    change SigmaFinite (((Measure.count.prod (nu i)).prod ((mu i).prod (mu i))).restrict _)
    infer_instance
  let E := fun i => (B i).shellEnergy (g i).k (g i).indexSet (g i).edgeWeight
  let P := fun i => (B i).shellEnergy (g i).k (g i).indexSet (g i).countWeight
  let D := fun i (d : Prod Int (U i)) => (S i).step d.1 d.2
  exact joint_energy_pi M (fun i => firstEnergy (E i)) (fun i => secondEnergy (E i) (D i))
    (fun i => firstEnergy (P i)) (fun i => secondEnergy (P i) (D i))
    (fun i => ((g i).q:Real)^(g i).k * total (g i).marks)
    (fun i => -(momentZ (g i).marks) / total (g i).marks)
    (fun i => -(momentX (g i).marks) / total (g i).marks)
    (fun i => shellVarianceBound (g i))
    (fun i => shell_joint_energy (B i) (S i) (nu i) (hb i) (hq i) (hs i))

#print axioms allocated_shell_joint
end OddLayers
