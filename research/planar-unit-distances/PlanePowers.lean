import PlaneRadial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exact integrals of radial powers for the two counting coordinates.
Both the scale and the integrable exponent vary freely. -/

namespace OddLayers
open Real MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def powerOneRadialPower (a p x : Real) :=
  -((1+a*x^2) ^ (-(p-1)))/(2*a*(p-1))

theorem powerOneRadialPower_limit {a p : Real} (ha : 0 < a) (hp : 1 < p) :
    Tendsto (powerOneRadialPower a p) atTop (nhds 0) := by
  have ht : Tendsto (fun t : Real => 1+a*t^2) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    refine (eventually_ge_atTop (max 1 (y/a))).mono ?_
    intro t h
    have hx := (le_max_left _ _).trans h
    have hy := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans h) ha.le
    rw [show y/a*a = y by field_simp] at hy
    have hh : t <= t^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hh ha.le]
  have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp ht).neg.div_const (2*a*(p-1))
  rw [neg_zero, zero_div] at h
  exact h

theorem powerOneRadialPower_mean {a p : Real} (ha : 0 < a) (hp : 1 < p) :
    And (Integrable (fun z : Complex => (1+a*(Norm.norm z)^2)^(-p)))
      (integral volume (fun z : Complex => (1+a*(Norm.norm z)^2)^(-p)) =
        Real.pi/(a*(p-1))) := by
  have pp := sub_pos.mpr hp
  have der : forall x, Membership.mem (Ici (0 : Real)) x ->
      HasDerivAt (powerOneRadialPower a p) (x*(1+a*x^2)^(-p)) x := by
    intro x _
    have h : 0 < 1+a*x^2 := by positivity
    have k := (((hasDerivAt_id' x).pow 2).const_mul a).const_add 1
    have d := k.rpow_const (p := -(p-1)) (Or.inl h.ne')
    refine HasDerivAt.congr_deriv (d.neg.div_const (2*a*(p-1))) ?_
    simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,show -(p-1)-1 = -p by ring]
    have hpp := pp.ne'
    field_simp
  have hn : forall x, Membership.mem (Ioi (0 : Real)) x -> 0 <= x*(1+a*x^2)^(-p) :=
    fun _ hx => mul_nonneg (le_of_lt hx) (Real.rpow_nonneg (by positivity) _)
  have hl := powerOneRadialPower_limit ha hp
  have hi := integrableOn_Ioi_deriv_of_nonneg' der hn hl
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' der hn hl
  have hu := radialOne_norm_formula (f := fun t => (1+a*t^2)^(-p)) hi
  refine And.intro hu.1 (hu.2.trans ?_)
  rw [he]
  simp [powerOneRadialPower]
  field_simp

#print axioms powerOneRadialPower_mean
end OddLayers
