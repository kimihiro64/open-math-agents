import TensorWeight

/-! Growth estimates for a tensor of counting profiles with independently
chosen complex parameters. -/
namespace OddLayers
open Real UnitDistance UnitDistance.Witness MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2300000

theorem product_temperate_weights {V : Type*} [NormedAddCommGroup V] [NormedSpace Real V]
    {I : Type*} (s : Finset I) (f : I -> V -> Real)
    (hf : forall i, Function.HasTemperateGrowth (f i)) :
    Function.HasTemperateGrowth (fun z => s.prod fun i => f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Function.HasTemperateGrowth.const (E := V) (1:Real)
  | insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem allocated_tensor_growth {K : Type*} [Fintype K] (L p : K -> Real)
    (J : Type*) [Fintype J] :
    Function.HasTemperateGrowth (allocatedTensorWeight L p (J := J)) := by
  let F := fun i : J => fun x : TensorCoordinates J K => complexGaussian (1/1000) (x.1 i)
  let H := fun j : K => fun x : TensorCoordinates J K =>
    powerOneCounting (exp (-(L j))) (p j) (x.2 j)
  have hf (i : J) : Function.HasTemperateGrowth (F i) := by
    have h : Function.HasTemperateGrowth (fun x : TensorCoordinates J K => x.1 i) :=
      ((ContinuousLinearMap.proj i :
        ContinuousLinearMap (RingHom.id Real) (J -> Complex) Complex).comp
        (ContinuousLinearMap.fst Real (J -> Complex) (K -> Prod Complex Complex))).hasTemperateGrowth
    exact (realGaussian_growth (by norm_num : (0:Real)<1/1000)).comp h
  have hh (j : K) : Function.HasTemperateGrowth (H j) := by
    have h : Function.HasTemperateGrowth (fun x : TensorCoordinates J K => x.2 j) :=
      ((ContinuousLinearMap.proj j :
        ContinuousLinearMap (RingHom.id Real) (K -> (Prod Complex Complex)) (Prod Complex Complex)).comp
        (ContinuousLinearMap.snd Real (J -> Complex) (K -> Prod Complex Complex))).hasTemperateGrowth
    exact (planeCounting_temperate (exp_pos _) (p j)).comp h
  exact (product_temperate_weights Finset.univ F hf).mul
    (product_temperate_weights Finset.univ H hh)

#print axioms allocated_tensor_growth
end OddLayers
