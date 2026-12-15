import TensorWeight

/-! Split the literal Fourier integral into its coordinate factors.
The paired factors use two independent dual coordinates. -/

namespace OddLayers
open Real UnitDistance UnitDistance.Witness MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2600000

theorem product_phase_exp {I : Type*} [Fintype I] (f : I -> Real) :
    Complex.exp (((-2*Real.pi*Finset.univ.sum f:Real):Complex)*Complex.I) =
    Finset.univ.prod (fun i => Complex.exp (((-2*Real.pi*f i:Real):Complex)*Complex.I)) := by
  rw [<- Complex.exp_sum]
  congr 1
  simp only [Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul]

variable {J K : Type*} [Fintype J] [Fintype K]
  (L p : K -> Real)

theorem allocated_tensor_fourier (w : TensorCoordinates J K) :
    integral volume (fun x : TensorCoordinates J K =>
      Complex.exp (((-2*Real.pi*tensorInner x w:Real):Complex)*Complex.I) *
      (allocatedTensorWeight L p x : Complex)) =
    Finset.univ.prod (fun i : J => integral volume (fun z =>
      planePhase (w.1 i) z * (complexGaussian (1/1000) z : Complex))) *
    Finset.univ.prod (fun j : K => integral volume (fun z : Prod Complex Complex =>
      (planePhase (w.2 j).1 z.1 * planePhase (w.2 j).2 z.2) *
        (powerOneCounting (exp (-(L j))) (p j) z : Complex))) := by
  let f := fun i : J => fun z => planePhase (w.1 i) z * (complexGaussian (1/1000) z : Complex)
  let h := fun j : K => fun z : Prod Complex Complex =>
    (planePhase (w.2 j).1 z.1 * planePhase (w.2 j).2 z.2) *
        (powerOneCounting (exp (-(L j))) (p j) z : Complex)
  have he (x : TensorCoordinates J K) :
      Complex.exp (((-2*Real.pi*tensorInner x w:Real):Complex)*Complex.I) *
          (allocatedTensorWeight L p x : Complex) =
        Finset.univ.prod (fun i => f i (x.1 i)) * Finset.univ.prod (fun j => h j (x.2 j)) := by
    rw [tensorInner,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,
      product_phase_exp,product_phase_exp]
    simp only [f,h,allocatedTensorWeight,planePhase,Complex.ofReal_mul,Complex.ofReal_prod,
      mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,Finset.prod_mul_distrib]
    ring
  simp_rw [he]
  rw [Measure.volume_eq_prod,integral_prod_mul
    (fun x : J -> Complex => Finset.univ.prod fun i => f i (x i))
    (fun y : K -> Prod Complex Complex => Finset.univ.prod fun j => h j (y j)),
    integral_fintype_prod_volume_eq_prod f,integral_fintype_prod_volume_eq_prod h]

#print axioms allocated_tensor_fourier
end OddLayers
