import PlaneGaussian
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! Laplace representation with a free exponential parameter. The
mass at parameter 1/2 will dominate the oscillatory integral at 1. -/

namespace OddLayers
open MeasureTheory Real UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1700000

noncomputable def planeLaplace := (volume : Measure Real).restrict (Set.Ioi (0 : Real))

noncomputable def planeMixDensity (p r t : Real) :=
  t^(p-1) * exp (-(r*t)) / Gamma p

noncomputable def planeMix (a p r t : Real) (z : Complex) :=
  planeMixDensity p r t * complexGaussian (a*t) z

theorem planeMix_normalization {p r : Real} (hp : 0 < p) (hr : 0 < r) :
    integral planeLaplace (planeMixDensity p r) = (1/r)^p := by
  unfold planeLaplace planeMixDensity
  rw [integral_div, Real.integral_rpow_mul_exp_neg_mul_Ioi hp hr]
  have hg := Real.Gamma_pos_of_pos hp
  field_simp

theorem planeLaplace_identity {a p r : Real} (ha : 0 < a) (hp : 0 < p) (hr : 0 < r)
    (z : Complex) :
    integral planeLaplace (fun t => planeMix a p r t z) =
      (r + a*(Norm.norm z)^2)^(-p) := by
  have h : 0 < r + a*(Norm.norm z)^2 := by positivity
  have he : (fun t => planeMix a p r t z) =
      planeMixDensity p (r + a*(Norm.norm z)^2) := by
    funext t
    unfold planeMix planeMixDensity complexGaussian
    rw [show -((r+a*(Norm.norm z)^2)*t) = -(r*t) + -(a*t)*(Norm.norm z)^2 by ring,
      exp_add]
    ring
  rw [he,planeMix_normalization hp h,one_div,Real.inv_rpow h.le,Real.rpow_neg h.le]

theorem planeMix_slice {a p r : Real} (ha : 0 < a) (hp : 0 < p) (hr : 0 < r)
    (z : Complex) :
    Integrable (fun t => planeMix a p r t z) planeLaplace := by
  apply Integrable.of_integral_ne_zero
  rw [planeLaplace_identity ha hp hr]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

theorem planeMix_total {a p r : Real} (ha : 0 < a) (hp : 1 < p) (hr : 0 < r) :
    integral planeLaplace (fun t => planeMixDensity p r t * (Real.pi / (a*t))) =
      Real.pi / (a*(p-1)) * (1/r)^(p-1) := by
  have ht := sub_pos.mpr hp
  have he := (Real.Gamma_pos_of_pos ht).ne'
  rw [<- planeMix_normalization ht hr, <- integral_const_mul]
  apply integral_congr_ae
  refine (ae_restrict_mem measurableSet_Ioi).mono ?_
  intro t h
  have ht0 : 0 < t := h
  have hpow : t^(p-1) = t^(p-1-1)*t := by
    rw [Real.rpow_sub_one ht0.ne' (p-1)]
    field_simp
  have hg : Gamma p = (p-1) * Gamma (p-1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one ht.ne'
  dsimp only [planeMixDensity]
  rw [hpow,hg]
  field_simp

#print axioms planeLaplace_identity
#print axioms planeMix_total
end OddLayers
