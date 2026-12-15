import PlaneRadial
import UnitDistance.GaussianProfiles
import Mathlib.MeasureTheory.Integral.Gamma

/-! Radial second moment for the Gaussian and the first energy
moment of its translate. -/

namespace OddLayers
open Real MeasureTheory UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem realGaussian_radial {b : Real} (hb : 0 < b) :
    integral (volume.restrict (Set.Ioi (0:Real))) (fun t : Real =>
      t*(t^2*exp (-b*t^2))) = b^(-2:Int)/2 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:Real) < 2)
    (by norm_num : (-1:Real) < 3) hb
  have hg : Gamma 2 = 1 := by norm_num
  rw [show -(3+1)/(2:Real) = -2 by norm_num,
    show (3+1)/(2:Real) = 2 by norm_num,hg] at h
  norm_num [Real.rpow_neg hb.le] at h
  convert h using 1
  . refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro t
    ring
  . norm_num
    <;> ring

theorem realGaussian_quadratic {b : Real} (hb : 0 < b) :
    And (Integrable (fun z : Complex => (Norm.norm z)^2 * complexGaussian b z))
      (integral volume (fun z : Complex => (Norm.norm z)^2 * complexGaussian b z)
        = Real.pi/b^2) := by
  have hi := realGaussian_radial hb
  have hp : Integrable (fun t : Real => t*(t^2*exp (-b*t^2)))
      (volume.restrict (Set.Ioi (0:Real))) := by
    apply Integrable.of_integral_ne_zero
    rw [hi]
    positivity
  have h := radialOne_norm_formula (f := fun t => t^2 * exp (-b*t^2)) hp
  refine And.intro h.1 (h.2.trans ?_)
  rw [hi]
  norm_num
  <;> field_simp

theorem realGaussian_shift {b : Real} (hb : 0 < b) (s : Complex) :
    integral volume (fun z : Complex =>
      complexGaussian b (z+s) * (b*(Norm.norm (z+s))^2)) = Real.pi/b := by
  rw [integral_add_right_eq_self
    (fun z : Complex => complexGaussian b z * (b*(Norm.norm z)^2)) s]
  rw [show (fun z : Complex => complexGaussian b z * (b*(Norm.norm z)^2)) =
      (fun z => b*((Norm.norm z)^2 * complexGaussian b z)) by funext z; ring]
  rw [integral_const_mul,(realGaussian_quadratic hb).2]
  field_simp

#print axioms realGaussian_quadratic
#print axioms realGaussian_shift
end OddLayers
