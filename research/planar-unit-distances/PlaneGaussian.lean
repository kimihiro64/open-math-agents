import UnitDistance.GaussianProfiles
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The phase convention and the two-dimensional transform used in
the Gaussian mixture for a single complex coordinate. -/

namespace OddLayers
open MeasureTheory Real UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def planePhase (w z : Complex) : Complex :=
  Complex.exp (((-2 * Real.pi * inner Real z w : Real) : Complex)*Complex.I)

theorem planePhase_norm (w z : Complex) : Norm.norm (planePhase w z) = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem planeGaussian_transform {b : Real} (hb : 0 < b) (w : Complex) :
    integral volume (fun z : Complex => planePhase w z * (complexGaussian b z : Complex)) =
      ((Real.pi / b * exp (-Real.pi^2 * (Norm.norm w)^2 / b) : Real) : Complex) := by
  have h := fourier_gaussian_innerProductSpace (V := Complex) (b := (b : Complex)) hb w
  rw [Real.fourier_eq'] at h
  simp only [smul_eq_mul] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  . apply integral_congr_ae
    refine Filter.Eventually.of_forall ?_
    intro z
    simp only [planePhase,complexGaussian,Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg,Complex.ofReal_pow]
  . simp [Complex.finrank_real_complex, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_pow]

theorem planeGaussian_decay {b : Real} (hb : 0 < b) (w : Complex) :
    Norm.norm (integral volume (fun z : Complex =>
      planePhase w z * (complexGaussian b z : Complex))) =
      Real.pi / b * exp (-Real.pi^2 * (Norm.norm w)^2 / b) := by
  rw [planeGaussian_transform hb,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

#print axioms planeGaussian_decay
end OddLayers
