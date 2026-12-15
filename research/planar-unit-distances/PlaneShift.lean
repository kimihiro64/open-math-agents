import PlaneRadial

/-! Completion of the square for the real shift in a complex coordinate.
The two coefficients select either mass or the shifted logarithm. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def planeBase (a : Real) (z : Complex) := 1 + a*(Norm.norm z)^2
noncomputable def planeGap (a u t : Real) := 1+a*t*(1-t)*u^2
noncomputable def planeShiftMix (a u t : Real) (z : Complex) :=
  feynmanDenom (planeBase a z) (planeBase a (z+(u : Complex))) t

noncomputable def planeParameterLaw (a u b d t : Real) (z : Complex) :=
  (b+d*(log (planeShiftMix a u t z) - log t))/(planeShiftMix a u t z)^2

noncomputable def planeEdgeDensity (a u b d : Real) (z : Complex) :=
  (b+d*(1+log (planeBase a z)))/(planeBase a z * planeBase a (z+(u : Complex)))

noncomputable def planeSliceIntegral (a u b d t : Real) :=
  (Real.pi/a)*((b+d*(powerOneLog t+1+log (planeGap a u t)))/planeGap a u t)

theorem planeBase_lower {a : Real} (ha : 0 < a) (z : Complex) :
    1 <= planeBase a z := le_add_of_nonneg_right (mul_nonneg ha.le (sq_nonneg _))

theorem planeGap_lower {a t : Real} (ha : 0 < a) (u : Real)
    (ht : Membership.mem (Ioo (0 : Real) 1) t) : 1 <= planeGap a u t := by
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg ha.le ht.1.le) (sub_pos.mpr ht.2).le) (sq_nonneg _))

theorem planeShiftMix_identity (a u t : Real) (z : Complex) :
    planeShiftMix a u t z =
      planeGap a u t + a * (Norm.norm (z+(((1-t)*u : Real) : Complex)))^2 := by
  unfold planeShiftMix feynmanDenom planeGap planeBase
  simp only [<- Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem planeShiftMix_integral {a b d t : Real} (ha : 0 < a) (u : Real)
    (hb : 0 <= b) (hd : 0 <= d) (ht : Membership.mem (Ioo (0 : Real) 1) t) :
    And (Integrable (planeParameterLaw a u b d t))
      (integral volume (planeParameterLaw a u b d t) = planeSliceIntegral a u b d t) := by
  have h := radialOne_plane ha (planeGap_lower ha u ht)
    (add_nonneg hb (mul_nonneg hd (powerOneLog_pos ht))) hd
  let shift : Complex := (((1-t)*u : Real) : Complex)
  let F : Complex -> Real := fun z =>
    radialOneEnergy a (planeGap a u t) (b+d*powerOneLog t) d (Norm.norm z)
  have he : planeParameterLaw a u b d t = fun z => F (z + shift) := by
    funext z
    unfold planeParameterLaw
    rw [planeShiftMix_identity]
    unfold F shift radialOneEnergy powerOneLog
    ring
  rw [he]
  have hi : Integrable F := h.1
  refine And.intro (hi.comp_add_right shift) ?_
  rw [integral_add_right_eq_self F shift]
  apply h.2.trans
  unfold planeSliceIntegral
  ring

#print axioms planeShiftMix_identity
#print axioms planeShiftMix_integral
end OddLayers
