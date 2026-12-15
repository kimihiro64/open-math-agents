import RealGaussian
import RealVariance

/-! The sum of the two real-place energies is a centered Gaussian
energy plus b/2. Reflection splits the sum exactly in half. -/
namespace OddLayers
open Real UnitDistance MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem realGaussian_sum {b : Real} (hb : 0 < b) :
    integral (realGaussian_measure b) (fun z =>
      realGaussian_energy b z + realGaussian_energy b (z+1) - b/2) = 1 := by
  let s : Complex := 1/2
  have hk : 0 < 2*b := by positivity
  let M := Real.pi/(2*b)
  have hM : 0 < M := by unfold M; positivity
  let F := fun z => ENNReal.ofReal (complexGaussian (2*b) (z+s)/M)
  have hF : Measurable F := by unfold F complexGaussian; fun_prop
  have he : realGaussian_measure b = (volume : Measure Complex).withDensity F := by
    unfold realGaussian_measure overlapLaw
    congr 1
    funext z
    dsimp only [F,s]
    rw [realGaussian_pair,complexGaussian_overlap_integrand,realGaussian_overlap]
    unfold M
    rw [mul_div_mul_left _ _ (exp_pos _).ne']
  rw [he,integral_withDensity_eq_integral_toReal_smul hF
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have hh : integral volume (fun z : Complex =>
      (complexGaussian (2*b) (z+s) * ((2*b)*(Norm.norm (z+s))^2))/M) = 1 := by
    rw [integral_div,realGaussian_shift hk,div_self hM.ne']
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall ?_)) hh
  intro z
  have hu : 0 < complexGaussian (2*b) (z+s) := exp_pos _
  have heq : realGaussian_energy b z + realGaussian_energy b (z+1) - b/2 =
      2*b*(Norm.norm (z+s))^2 := by
    unfold realGaussian_energy s
    linear_combination b * complex_complete_square z
  dsimp only [F]
  rw [heq,smul_eq_mul,ENNReal.toReal_ofReal (div_nonneg hu.le hM.le)]
  ring

theorem realGaussian_mean {b : Real} (hb : 0 < b) :
    integral (realGaussian_measure b) (realGaussian_energy b) = 1/2+b/4 := by
  letI : IsProbabilityMeasure (realGaussian_measure b) := realGaussian_prob hb
  have hh := realGaussian_variance hb
  have hx := hh.lx.integrable (by norm_num)
  have hy := hh.ly.integrable (by norm_num)
  have h := realGaussian_sum hb
  have hi : Integrable (fun z => realGaussian_energy b z + realGaussian_energy b (z+1))
      (realGaussian_measure b) := hx.add hy
  rw [integral_sub hi (integrable_const (b/2)),integral_add hx hy,hh.ey,
    integral_const,probReal_univ,one_smul] at h
  linarith only [h]

#print axioms realGaussian_mean
end OddLayers
