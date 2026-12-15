import PlaneMix
import PlaneMixBound

/-! A factor of at most 2 and rate 30 for one coordinate of the
counting profile, uniformly in its parameter. -/
namespace OddLayers
open MeasureTheory Real UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 2100000

theorem planeMix_oscillatory {a p t : Real} (ha : 0 < a) (hp : 0 < p) (ht : 0 < t)
    (w : Complex) :
    Norm.norm (integral volume (fun z => planeMix_phase a p w z t)) =
      planeMixDensity p 1 t * (Real.pi / (a*t) * exp (-Real.pi^2*(Norm.norm w)^2/(a*t))) := by
  have he : (fun z => planeMix_phase a p w z t) =
      fun z => (planeMixDensity p 1 t : Complex) *
        (planePhase w z * (complexGaussian (a*t) z : Complex)) := by
    funext z
    rw [planeMix_phase,planeMix,Complex.ofReal_mul]
    ring
  have hd : 0 <= planeMixDensity p 1 t := by
    have h := Real.Gamma_pos_of_pos hp
    unfold planeMixDensity
    positivity
  rw [he,integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hd,
    planeGaussian_decay (mul_pos ha ht)]

theorem planeCounting_fourier {a p : Real} (ha : 0 < a) (hu : a <= 1/50)
    (hp : 1 < p) (hp2 : p <= 2) (w : Complex) :
    Norm.norm (integral volume (fun z : Complex => planePhase w z *
      (((1+a*(Norm.norm z)^2)^(-p) : Real) : Complex))) <=
      2 * (Real.pi / (a*(p-1))) * exp (-30 * Norm.norm w) := by
  let g := fun t => planeMixDensity p (1/2) t * (Real.pi / (a*t))
  have hmass : integral planeLaplace g = Real.pi / (a*(p-1)) * (2:Real)^(p-1) := by
    simpa only [show (1:Real)/(1/2) = 2 by norm_num] using
      planeMix_total ha hp (by norm_num : (0:Real) < 1/2)
  have hpp := sub_pos.mpr hp
  have hg : Integrable g planeLaplace := by
    apply Integrable.of_integral_ne_zero
    rw [hmass]
    positivity
  rw [planeMix_swap ha hp w]
  refine le_trans (norm_integral_le_of_norm_le (hg.mul_const (exp (-30 * Norm.norm w))) ?_) ?_
  . refine (ae_restrict_mem measurableSet_Ioi).mono ?_
    intro t ht
    have ht0 : 0 < t := ht
    rw [planeMix_oscillatory ha (lt_trans zero_lt_one hp) ht0 w]
    exact planeMix_majorant ha hu (lt_trans zero_lt_one hp) ht0 _
  . rw [integral_mul_const,hmass]
    have hpow : (2:Real)^(p-1) <= 2 := by
      exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:Real) <= 2)
        (show p-1 <= 1 by linarith only [hp2])) (Real.rpow_one _).le
    rw [mul_comm (2:Real) (Real.pi / (a*(p-1)))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (exp_pos _).le

#print axioms planeCounting_fourier
end OddLayers
