import FractionalPrimitive
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Integrate the entire nonnegative affine family b+d log Q.
The same antiderivative supplies mass and logarithmic energy. -/

namespace OddLayers
open Real MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable def radialOneEnergy (a C b d t : Real) :=
  (b + d * log (C+a*t^2))/(C+a*t^2)^2

noncomputable def radialOneMass (a C b d t : Real) :=
  -(b + d*(1+log (C+a*t^2)))/(2*a*(C+a*t^2))

theorem radialOneEnergy_deriv {a C : Real} (ha : 0 < a) (hc : 1 <= C) (b d x : Real) :
    HasDerivAt (radialOneMass a C b d) (x * radialOneEnergy a C b d x) x := by
  have pc : 0 < C := by linarith
  have hp : 0 < C+a*x^2 := by positivity
  have hu : 0 < 2*a*(C+a*x^2) := by positivity
  have k := (((hasDerivAt_id' x).pow 2).const_mul a).const_add C
  have j := ((((k.log hp.ne').const_add 1).const_mul d).const_add b).neg
  refine HasDerivAt.congr_deriv (j.div (k.const_mul (2*a)) hu.ne') ?_
  unfold radialOneEnergy
  simp only [Pi.neg_apply,Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  <;> ring

theorem radialOneEnergy_limit {a C : Real} (ha : 0 < a) (hc : 1 <= C) (b d : Real) :
    Tendsto (radialOneMass a C b d) atTop (nhds 0) := by
  have ht : Tendsto (fun t : Real => C+a*t^2) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    refine (eventually_ge_atTop (max 1 (y/a))).mono ?_
    intro t h
    have hx := (le_max_left _ _).trans h
    have hy := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h) ha.le
    rw [show y/a*a = y by field_simp] at hy
    have hh : t <= t^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh ha.le]
  have hi : Tendsto (fun t : Real => Inv.inv (C+a*t^2)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp ht
  have hq := Real.continuous_mul_log.continuousAt.tendsto.comp hi
  have h : Tendsto (fun t : Real =>
      -((b+d)*Inv.inv (C+a*t^2)-d*(Inv.inv (C+a*t^2)*log (Inv.inv (C+a*t^2))))/(2*a))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (((hi.const_mul (b+d)).sub (hq.const_mul d)).neg.div_const (2*a))
  apply h.congr
  intro t
  unfold radialOneMass
  rw [Real.log_inv]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem radialOneEnergy_integral {a C b d : Real} (ha : 0 < a) (hc : 1 <= C)
    (hb : 0 <= b) (hd : 0 <= d) :
    And (IntegrableOn (fun t => t*radialOneEnergy a C b d t) (Ioi (0 : Real)))
      (integral (volume.restrict (Ioi (0 : Real))) (fun t => t*radialOneEnergy a C b d t)
        = (b+d*(1+log C))/(2*a*C)) := by
  have der : forall x, Membership.mem (Ici (0 : Real)) x ->
      HasDerivAt (radialOneMass a C b d) (x * radialOneEnergy a C b d x) x :=
    fun x _ => radialOneEnergy_deriv ha hc b d x
  have hp : forall x, Membership.mem (Ioi (0 : Real)) x ->
      0 <= x * radialOneEnergy a C b d x := by
    intro x hx
    have h : 1 <= C+a*x^2 := hc.trans (le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg x)))
    exact mul_nonneg (le_of_lt hx) (div_nonneg
      (add_nonneg hb (mul_nonneg hd (Real.log_nonneg h))) (sq_nonneg _))
  have hl := radialOneEnergy_limit ha hc b d
  refine And.intro (integrableOn_Ioi_deriv_of_nonneg' der hp hl)
    ((integral_Ioi_of_hasDerivAt_of_nonneg' der hp hl).trans ?_)
  simp [radialOneMass]
  ring

#print axioms radialOneEnergy_deriv
#print axioms radialOneEnergy_limit
#print axioms radialOneEnergy_integral
end OddLayers
