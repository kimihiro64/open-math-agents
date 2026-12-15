import HyperbolicChange
import Mathlib.Tactic.LinearCombination

/-! Two nonnegative integrals along reciprocal shifts. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable def reciprocalMass (x y u : Real) :=
  1/(reciprocalGap x u * reciprocalGap y (-u))

noncomputable def reciprocalEnergy (x y u : Real) :=
  log (reciprocalGap x u) * reciprocalMass x y u

theorem logisticSlice_identity {x y : Real} (hx : 0 < x) (hy : 0 < y) (u : Real) :
    (2*x*exp (2*u))/(reciprocalGap x u)^2 *
      (1 / chordD (x*y) (logisticSlice x u)) = 2*reciprocalMass x y u := by
  have hp := reciprocalGap_positive hx u
  have hq := reciprocalGap_positive hy (-u)
  have hd : chordD (x*y) (logisticSlice x u) =
      x*exp (2*u)*reciprocalGap y (-u)/reciprocalGap x u := by
    unfold chordD logisticSlice
    field_simp
    unfold reciprocalGap
    rw [show 2*(-u) = -(2*u) by ring,Real.exp_neg]
    field_simp
    <;> ring
  rw [hd]
  unfold reciprocalMass
  field_simp

theorem reciprocalMass_integral {x y r : Real} (hx : 0 < x) (hy : 0 < y)
    (hr : 8 <= r) (hxy : x*y = exp (-(2*r))) :
    And (Integrable (reciprocalMass x y)) (integral volume (reciprocalMass x y) = hyperMass r) := by
  have hi : Integrable (fun t => 1 / chordD (x*y) t) powerOneMeasure := by
    rw [hxy]
    exact (chordIntegral_mass hr).1
  have h := logisticSlice_transfer hx hi
  simp only [logisticSlice_identity hx hy] at h
  have hu : integral powerOneMeasure (fun t => 1 / chordD (x*y) t) = 2*hyperMass r := by
    rw [hxy]
    exact (chordIntegral_mass hr).2
  have hd := h.2
  rw [integral_const_mul,hu] at hd
  constructor
  . have ht := h.1.const_mul (1/2 : Real)
    simpa only [<- mul_assoc,show (1/2 : Real)*2 = 1 by norm_num,one_mul] using ht
  . linarith

theorem reciprocalEnergy_integral {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    And (Integrable (reciprocalEnergy x y))
      (integral volume (reciprocalEnergy x y) = chordPotential (x*y)/2) := by
  have h := logisticSlice_transfer hx (g := chordIntegrand (x*y))
    (chordIntegrand_integrable (mul_nonneg hx.le hy.le))
  have hid : (fun u => 2*x*exp (2*u)/(reciprocalGap x u)^2 *
        chordIntegrand (x*y) (logisticSlice x u)) = fun u => 2*reciprocalEnergy x y u := by
    funext u
    have hi : powerOneLog (logisticSlice x u) = log (reciprocalGap x u) := by
      simp [powerOneLog,logisticSlice,Real.log_inv]
    unfold chordIntegrand reciprocalEnergy
    rw [hi]
    have hv := logisticSlice_identity hx hy u
    linear_combination log (reciprocalGap x u) * hv
  rw [hid,integral_const_mul] at h
  refine And.intro ?_ ?_
  . have ht := h.1.const_mul (1/2 : Real)
    simpa only [<- mul_assoc,show (1/2 : Real)*2 = 1 by norm_num,one_mul] using ht
  . have hu : 2*integral volume (reciprocalEnergy x y) = chordPotential (x*y) := h.2
    linarith

#print axioms logisticSlice_identity
#print axioms reciprocalMass_integral
#print axioms reciprocalEnergy_integral
end OddLayers
