import RealMean
import RealProfile

/-! Identify the two real-place costs from the Gaussian overlap law
and the squared counting weight. -/
namespace OddLayers
open MeasureTheory UnitDistance Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem realGaussian_counting (z : Complex) :
    exp (-(2 * realGaussian_energy (1/2000) z)) = complexGaussian (1/1000) z := by
  unfold realGaussian_energy complexGaussian
  congr 1
  ring

theorem realGaussian_costs :
    let b := (1/2000 : Real)
    let mu := realGaussian_measure b
    let E := realGaussian_energy b
    And (log (integral volume (complexGaussian (1/1000))) +
      integral mu (fun z => 2*E z) = log (1000*Real.pi)+1+1/4000)
    (log (integral volume (fun z => complexGaussian b z * complexGaussian b (z+1))) +
      2 * integral mu E = log (1000*Real.pi)+1) := by
  have hb : (0:Real) < 1/2000 := by norm_num
  have he : Real.pi/(2*(1/2000)) = 1000*Real.pi := by ring
  have hf : Real.pi/(1/1000) = 1000*Real.pi := by ring
  dsimp only
  rw [integral_const_mul,realGaussian_mean hb,complexGaussian_overlap hb,he,
    complexGaussian_integral (by norm_num : (0:Real) < 1/1000),hf,
    Real.log_mul (exp_pos _).ne' (by positivity),Real.log_exp]
  constructor <;> ring

theorem realGaussian_moments {b : Real} (hb : 0 < b) (p : Real) :
    let E := realGaussian_energy b
    let mu := realGaussian_measure b
    sufficient_window_data mu (fun z => p*E z) (fun z => p*E (z+1))
      (p*(1/2+b/4)) (p^2 * variance E mu) 1 := by
  have h := realGaussian_variance hb
  refine sufficient_window_data.mk (h.mx.const_mul p) (h.my.const_mul p)
    (h.lx.const_mul p) (h.ly.const_mul p) ?_ ?_ ?_ ?_
  . rw [integral_const_mul,realGaussian_mean hb]
  . rw [integral_const_mul,h.ey,realGaussian_mean hb]
  . rw [variance_const_mul,mul_one]
  . rw [variance_const_mul,mul_one]
    have hv := h.vy
    rw [mul_one] at hv
    exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

#print axioms realGaussian_costs
#print axioms realGaussian_moments
end OddLayers
