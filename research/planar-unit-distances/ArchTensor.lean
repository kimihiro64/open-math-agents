import JointLocal
import JointProduct
import PlaneEnvelope

/-! Archimedean coordinates for a varying allocation of complex
weights. No fixed common complex scale is required. -/
namespace OddLayers
open Real UnitDistance UnitDistance.Witness MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 3300000

variable {J K : Type*} [Fintype J] [Fintype K]
  (L p : K -> Real)

noncomputable def allocatedEdgeEnergy (L : K -> Real) (x : TensorCoordinates J K) :=
  Finset.univ.sum (fun i : J => realGaussian_energy (1/2000) (x.1 i)) +
    Finset.univ.sum (fun j : K => planeEnergy_cost (exp (-(L j))) (x.2 j))

noncomputable def allocatedPointEnergy (x : TensorCoordinates J K) :=
  Finset.univ.sum (fun i : J => 2*realGaussian_energy (1/2000) (x.1 i)) +
    Finset.univ.sum (fun j : K => p j * planeEnergy_cost (exp (-(L j))) (x.2 j))

noncomputable def allocatedTensorOverlap (J : Type*) [Fintype J] (L : K -> Real) :=
  Finset.univ.prod (fun _ : J => realGaussian_overlap (1/2000)) *
    Finset.univ.prod (fun j : K => profile_mass (L j))

noncomputable def allocatedTensorMean (J : Type*) [Fintype J] (L : K -> Real) :=
  Finset.univ.sum (fun _ : J => (1/2+(1/2000)/4:Real)) +
    Finset.univ.sum (fun j : K => profile_energy (L j))

noncomputable def allocatedTensorCountMean (J : Type*) [Fintype J] (L p : K -> Real) :=
  Finset.univ.sum (fun _ : J => (2*(1/2+(1/2000)/4):Real)) +
    Finset.univ.sum (fun j : K => p j * profile_energy (L j))

noncomputable def allocatedTensorVariance (J : Type*) [Fintype J] (L p : K -> Real) :=
  Finset.univ.sum (fun _ : J => realVarianceBound (1/2000)) +
    Finset.univ.sum (fun j : K => planeVarianceBound (L j) (p j))

theorem allocated_tensor_joint (J : Type*) [Fintype J] (hL : forall j, 15/2 <= L j) :
    let F := fun z : TensorEndpointCoordinates J K =>
      (z.1, fun j => (z.2 j).2)
    let H := fun z : TensorEndpointCoordinates J K => F z +
      tensorStep (fun j => (z.2 j).1)
    joint_energy_law volume (fun z => allocatedEdgeEnergy L (F z))
      (fun z => allocatedEdgeEnergy L (H z)) (fun z => allocatedPointEnergy L p (F z))
      (fun z => allocatedPointEnergy L p (H z)) (allocatedTensorOverlap J L)
      (allocatedTensorMean J L) (allocatedTensorCountMean J L p) (allocatedTensorVariance J L p) := by
  let b := (1/2000:Real)
  let E := realGaussian_energy b
  have hr := joint_energy_pi (fun _ : J => (volume : Measure Complex))
    (fun _ => E) (fun _ z => E (z+1)) (fun _ z => 2*E z) (fun _ z => 2*E (z+1))
    (fun _ => realGaussian_overlap b) (fun _ => 1/2+b/4) (fun _ => 2*(1/2+b/4))
    (fun _ => realVarianceBound b) (fun _ => real_joint_energy (by norm_num [b] : 0 < b))
  let A := fun j => planeEnergy_cost (exp (-(L j)))
  let X := fun j => firstEnergy (D := Real) (A j)
  let Y := fun j => secondEnergy (A j) powerOneStep
  have hc := joint_energy_pi (fun _ : K => (volume : Measure (Prod Real (Prod Complex Complex))))
    X Y (fun j z => p j*X j z) (fun j z => p j*Y j z)
    (fun j => profile_mass (L j)) (fun j => profile_energy (L j))
    (fun j => p j * profile_energy (L j)) (fun j => planeVarianceBound (L j) (p j))
    (fun j => plane_joint_energy (hL j) (p j))
  exact joint_energy_product hr hc

#print axioms allocated_tensor_joint
end OddLayers
