import PlaneGaussian
import UnitDistance.StudentSchwartzGaussian
import Mathlib.Analysis.Real.Pi.Bounds

/-! The real-place counting profile has exponent 1/1000. -/
namespace OddLayers
open Real MeasureTheory UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem realGaussian_growth {b : Real} (hb : 0 < b) :
    Function.HasTemperateGrowth (complexGaussian b) :=
  (gaussianSchwartz (V := Complex) b hb).hasTemperateGrowth

theorem realGaussian_envelope (w : Complex) :
    Norm.norm (integral volume (fun z : Complex =>
      planePhase w z * (complexGaussian (1/1000) z : Complex))) <=
    2 * integral volume (complexGaussian (1/1000)) * exp (-30*Norm.norm w) := by
  have hb : (0 : Real) < 1/1000 := by norm_num
  have hp : (9 : Real) <= Real.pi^2 := by nlinarith only [Real.pi_gt_three]
  have he : -Real.pi^2*(Norm.norm w)^2/(1/1000) <= 1/2 + -30 * Norm.norm w := by
    rw [div_eq_mul_inv,one_div,inv_inv]
    linarith only [sq_nonneg (Norm.norm w),mul_le_mul_of_nonneg_right hp (sq_nonneg (Norm.norm w)),
      sq_nonneg (30*Norm.norm w-1/2)]
  have hu : exp (1/2:Real) <= 2 := by
    convert Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:Real) <= 1/2)
      (by norm_num : (1/2:Real) < 1) using 1
    norm_num
  rw [planeGaussian_decay hb,complexGaussian_integral hb,mul_comm 2,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he).trans ?_) (by positivity)
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right hu (exp_pos _).le

#print axioms realGaussian_growth
#print axioms realGaussian_envelope
end OddLayers
