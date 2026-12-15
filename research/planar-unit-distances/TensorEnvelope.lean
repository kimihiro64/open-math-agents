import TensorPhase

/-! Combined Fourier bound with factor two per complex coordinate
and exponential rate 30 in the sum of coordinate norms. -/

namespace OddLayers
open Real UnitDistance UnitDistance.Witness MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 3100000

theorem product_fourier_mass {I : Type*} [Fintype I] (a : I -> Complex)
    (C : I -> Real) (h : forall i, Norm.norm (a i) <= C i) :
    Norm.norm (Finset.univ.prod a) <= Finset.univ.prod C := by
  have ht (s : Finset I) : Norm.norm (s.prod a) <= s.prod C := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi,norm_mul]
      exact mul_le_mul (h i) ih (norm_nonneg _) ((norm_nonneg _).trans (h i))
  exact ht _

variable {J K : Type*} [Fintype J] [Fintype K]
  (L p : K -> Real)

theorem allocated_tensor_decay (hL : forall j, 15/2 <= L j)
    (hp : forall j, 1 < p j) (hu : forall j, p j <= 2) (w : TensorCoordinates J K) :
    Norm.norm (integral volume (fun x : TensorCoordinates J K =>
      Complex.exp (((-2*Real.pi*tensorInner x w:Real):Complex)*Complex.I) *
      (allocatedTensorWeight L p x : Complex))) <=
      allocatedTensorMass J L p * 2^(Fintype.card J + 2*Fintype.card K) *
        exp (-30*tensorCoordinateNorm w) := by
  rw [allocated_tensor_fourier, norm_mul]
  have hf := product_fourier_mass (fun i => integral volume (fun z =>
    planePhase (w.1 i) z * (complexGaussian (1/1000) z : Complex)))
    (fun i => 2 * integral volume (complexGaussian (1/1000)) * exp (-30*Norm.norm (w.1 i)))
    (fun i => realGaussian_envelope (w.1 i))
  have hg := product_fourier_mass (fun j => integral volume (fun z : Prod Complex Complex =>
    (planePhase (w.2 j).1 z.1 * planePhase (w.2 j).2 z.2) *
      (powerOneCounting (exp (-(L j))) (p j) z : Complex)))
    (fun j => 4 * integral volume (powerOneCounting (exp (-(L j))) (p j)) *
      exp (-30*(Norm.norm (w.2 j).1+Norm.norm (w.2 j).2)))
    (fun j => planeCounting_decay (hL j) (hp j) (hu j) (w.2 j))
  refine le_trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf)) (le_of_eq ?_)
  simp only [allocatedTensorMass,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    <- Real.exp_sum,<- Finset.mul_sum]
  rw [show (4:Real) = 2^2 by norm_num,<- pow_mul,pow_add,tensorCoordinateNorm,
    mul_add (-30:Real),Real.exp_add]
  ring

#print axioms allocated_tensor_decay
end OddLayers
