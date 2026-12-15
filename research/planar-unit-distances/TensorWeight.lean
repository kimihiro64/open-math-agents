import ArchTensor
import UnitDistance.TensorFourier

/-! Ordinary volume and pointwise mass of the counting profile
with a separate pair parameter at each complex place. -/
namespace OddLayers
open Real UnitDistance UnitDistance.Witness MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {J K : Type*} [Fintype J] [Fintype K]
  (L p : K -> Real)

noncomputable def allocatedTensorWeight (x : TensorCoordinates J K) :=
  Finset.univ.prod (fun i : J => complexGaussian (1/1000) (x.1 i)) *
    Finset.univ.prod (fun j : K => powerOneCounting (exp (-(L j))) (p j) (x.2 j))

noncomputable def allocatedTensorMass (J : Type*) [Fintype J] (L p : K -> Real) :=
  Finset.univ.prod (fun _ : J => integral volume (complexGaussian (1/1000))) *
    Finset.univ.prod (fun j : K => integral volume (powerOneCounting (exp (-(L j))) (p j)))

theorem allocated_tensor_count_weight (x : TensorCoordinates J K) :
    exp (-allocatedPointEnergy L p x) = allocatedTensorWeight L p x := by
  rw [allocatedPointEnergy,neg_add,Real.exp_add,<- Finset.sum_neg_distrib,
    <- Finset.sum_neg_distrib,Real.exp_sum,Real.exp_sum]
  simp only [allocatedTensorWeight,realGaussian_counting]
  simp only [<- neg_mul,planeEnergy_exp (exp_pos _)]

theorem allocated_tensor_positive (x : TensorCoordinates J K) :
    0 < allocatedTensorWeight L p x :=
  by rw [<- allocated_tensor_count_weight]; exact exp_pos _

theorem allocated_tensor_integrable (J : Type*) [Fintype J] (hp : forall j, 1 < p j) :
    Integrable (allocatedTensorWeight L p (J := J)) := by
  exact (Integrable.fintype_prod (fun _ : J =>
    complexGaussian_integrable (by norm_num : (0:Real)<1/1000))).mul_prod
      (Integrable.fintype_prod (fun j : K => (powerOneCounting_mass
        (exp_pos (-(L j))) (hp j)).1))

theorem allocated_tensor_integral (J : Type*) [Fintype J] :
    integral volume (allocatedTensorWeight L p (J := J)) = allocatedTensorMass J L p := by
  let F := fun _ : J => complexGaussian (1/1000)
  let H := fun j : K => powerOneCounting (exp (-(L j))) (p j)
  unfold allocatedTensorWeight
  rw [Measure.volume_eq_prod,integral_prod_mul
    (fun x : J -> Complex => Finset.univ.prod fun i => F i (x i))
    (fun y : K -> Prod Complex Complex => Finset.univ.prod fun j => H j (y j))]
  rw [integral_fintype_prod_volume_eq_prod F,integral_fintype_prod_volume_eq_prod H]
  rfl

theorem allocated_tensor_positive_mass (J : Type*) [Fintype J] (hp : forall j, 1 < p j) :
    0 < allocatedTensorMass J L p := by
  apply mul_pos <;> apply Finset.prod_pos <;> intro i _
  . rw [complexGaussian_integral (by norm_num : (0:Real)<1/1000)]
    positivity
  . rw [(powerOneCounting_mass (exp_pos _) (hp i)).2]
    have ht := sub_pos.mpr (hp i)
    positivity

#print axioms allocated_tensor_count_weight
#print axioms allocated_tensor_integral
#print axioms allocated_tensor_integrable
#print axioms allocated_tensor_positive_mass
end OddLayers
