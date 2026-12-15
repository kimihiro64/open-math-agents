import ShellTensor
import UnitDistance.TensorFiniteProfiles

/-! Counting weight on the finite coordinates, with the matrix
computed separately at each place. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 2700000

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

noncomputable def allocatedFiniteWeight (x : forall i, Prod (G i) (G i)) :=
  Finset.univ.prod (fun i => (B i).shellProfile (g i).k (g i).indexSet (g i).countWeight (x i))

theorem allocated_finite_integrable (hq : forall i, 2 <= (g i).q) :
    Integrable (allocatedFiniteWeight g mu B) (Measure.pi (fun i => (mu i).prod (mu i))) := by
  have hp (i) : 0 < ((g i).q:Real) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hq i))
  exact Integrable.fintype_prod_dep (fun i =>
    (B i).shellProfile_integrable (hp i) (g i).k (g i).indexSet (g i).countWeight)

theorem allocated_finite_integral (hq : forall i, 2 <= (g i).q) :
    integral (Measure.pi (fun i => (mu i).prod (mu i))) (allocatedFiniteWeight g mu B) =
      allocatedFiniteMass g := by
  let f := fun i => (B i).shellProfile (g i).k (g i).indexSet (g i).countWeight
  refine Eq.trans (integral_fintype_prod_eq_prod f) ?_
  exact Finset.prod_congr rfl (fun i _ => grid_count_integral (B i) (hq i))

theorem allocated_finite_support {b : I -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q) (x : forall i, Prod (G i) (G i)) :
    Not (allocatedFiniteWeight g mu B x = 0) <->
      forall i, Membership.mem (Function.support
        ((B i).shellProfile (g i).k (g i).indexSet (g i).edgeWeight)) (x i) := by
  simp only [allocatedFiniteWeight,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  rw [grid_density_support (B i) (hb i) (hq i)]
  rfl

theorem allocated_finite_eq {b : I -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q) (x : forall i, Prod (G i) (G i))
    (hx : Not (allocatedFiniteWeight g mu B x = 0)) :
    exp (-allocatedFiniteCount g mu B x) = allocatedFiniteWeight g mu B x := by
  have ht := (allocated_finite_support g mu B hb hq x).mp hx
  rw [allocatedFiniteCount,<- Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  have h := ht i
  rw [grid_density_support (B i) (hb i) (hq i)] at h
  have hn := fun j hj => (grid_cell_positive (hb i) (hq i) (x := j) hj).2.2.le
  simpa only [neg_one_mul,Real.rpow_one] using
    (B i).shellEnergy_weight _ _ _ hn 1 h

#print axioms allocated_finite_integral
#print axioms allocated_finite_eq
end OddLayers
