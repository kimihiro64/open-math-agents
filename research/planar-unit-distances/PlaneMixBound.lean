import PlaneLaplace
import Mathlib.Analysis.Real.Pi.Bounds

/-! Exponential envelope with the required rate 30. Completing the
square leaves half the exponential factor in the mixing density. -/
namespace OddLayers
open MeasureTheory Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem planeShift_rate {L : Real} (hL : 15/2 <= L) : exp (-L) <= 1/50 := by
  have h : 50 <= exp L := by
    calc
      (50:Real) <= 2^6 := by norm_num
      _ <= (exp 1)^6 := by gcongr; linarith only [Real.add_one_le_exp 1]
      _ = exp 6 := by rw [<- Real.exp_nat_mul]; norm_num
      _ <= exp L := Real.exp_le_exp.mpr (by linarith only [hL])
  rw [Real.exp_neg]
  field_simp
  linarith only [h]

theorem planeGaussian_estimate {a t : Real} (ha : 0 < a) (hu : a <= 1/50) (ht : 0 < t)
    (b : Real) :
    -(1*t) + -Real.pi^2 * b^2 / (a*t) <= -(1/2*t) + -30*b := by
  have hs : 25*a^2*t^2 <= a*t^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 <= a*t^2 by positivity)]
  have hpi : (9:Real) <= Real.pi^2 := by nlinarith only [Real.pi_gt_three]
  have hr := mul_le_mul_of_nonneg_right hpi (sq_nonneg b)
  field_simp
  linarith only [hs,hr,sq_nonneg (3*b-5*a*t)]

theorem planeMix_majorant {a p t : Real} (ha : 0 < a) (hu : a <= 1/50)
    (hp : 0 < p) (ht : 0 < t) (b : Real) :
    planeMixDensity p 1 t * (Real.pi / (a*t) * exp (-Real.pi^2*b^2/(a*t))) <=
      (planeMixDensity p (1/2) t * (Real.pi / (a*t))) * exp (-30*b) := by
  have h := Real.exp_le_exp.mpr (planeGaussian_estimate ha hu ht b)
  rw [Real.exp_add,Real.exp_add] at h
  have hg := Real.Gamma_pos_of_pos hp
  have he := mul_le_mul_of_nonneg_left h
    (show 0 <= t^(p-1)/Gamma p * (Real.pi/(a*t)) by positivity)
  unfold planeMixDensity
  convert he using 1 <;> ring

#print axioms planeShift_rate
#print axioms planeMix_majorant
end OddLayers
