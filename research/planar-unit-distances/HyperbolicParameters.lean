import HyperbolicIntegrals
import PlaneSpatial
import KernelProfile

/-! Exact parameter substitutions for the two independent unit variables.
The opposite logarithmic contribution uses the reflection of real volume. -/

namespace OddLayers
open Real MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable def reciprocalScale (L t : Real) := exp (-L)*t*(1-t)

theorem reciprocalScale_positive (L : Real) {t : Real} (ht : Membership.mem (Ioo (0 : Real) 1) t) :
    0 < reciprocalScale L t := mul_pos (mul_pos (exp_pos _) ht.1) (sub_pos.mpr ht.2)

theorem reciprocalScale_product (L : Real) {x : Prod Real Real}
    (h : And (Membership.mem (Ioo (0 : Real) 1) x.1) (Membership.mem (Ioo (0 : Real) 1) x.2)) :
    reciprocalScale L x.1*reciprocalScale L x.2 = exp (-(2*powerOneRadius L x)) := by
  have p := reciprocalScale_positive L h.1
  have q := reciprocalScale_positive L h.2
  rw [<- Real.exp_log (mul_pos p q),Real.log_mul p.ne' q.ne']
  apply congrArg Real.exp
  unfold reciprocalScale powerOneRadius powerOneSumLog powerOneLog
  rw [Real.log_mul (mul_pos (exp_pos _) h.1.1).ne' (sub_pos.mpr h.1.2).ne',
    Real.log_mul (mul_pos (exp_pos _) h.2.1).ne' (sub_pos.mpr h.2.2).ne',
    Real.log_mul (exp_pos _).ne' h.1.1.ne',Real.log_mul (exp_pos _).ne' h.2.1.ne',
    Real.log_exp]
  ring

theorem reciprocalGap_product (L u t : Real) :
    planeGap (exp (-L)) (exp u) t = reciprocalGap (reciprocalScale L t) u := by
  unfold planeGap reciprocalGap reciprocalScale
  rw [show exp (2*u) = (exp u)^2 by rw [two_mul,Real.exp_add,sq]]

theorem reciprocalEnergy_flip {x y : Real} (hx : 0 < x) (hy : 0 < y) :
    And (Integrable (fun u => reciprocalEnergy y x (-u)))
      (integral volume (fun u => reciprocalEnergy y x (-u)) = chordPotential (x*y)/2) := by
  have h := reciprocalEnergy_integral hy hx
  refine And.intro h.1.comp_neg ?_
  rw [integral_neg_eq_self, h.2,mul_comm y x]

noncomputable def reducedPairLaw (L b d : Real) (x : Prod Real Real) :=
  (Real.pi/exp (-L))^2 * ((b+2*d)*powerOneOverlap L x + d*powerOneEnergy L x)

theorem reducedPairLaw_identity (L b d : Real) (x : Prod Real Real) :
    pairedFeynman (exp (-L)) b d x = fun u =>
      (Real.pi/exp (-L))^2 *
        ((b+2*d+d*powerOneTarget x) * reciprocalMass
          (reciprocalScale L x.1) (reciprocalScale L x.2) u +
         d * (reciprocalEnergy (reciprocalScale L x.1) (reciprocalScale L x.2) u +
          reciprocalEnergy (reciprocalScale L x.2) (reciprocalScale L x.1) (-u))) := by
  funext u
  unfold pairedFeynman planeSliceIntegral
  simp only [reciprocalGap_product,reciprocalEnergy,reciprocalMass,
    neg_neg,powerOneTarget,mul_zero,zero_mul,add_zero,zero_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pairedFeynman_integral {L : Real} (hL : 15/2 <= L) (b d : Real) {x : Prod Real Real}
    (h : And (Membership.mem (Ioo (0 : Real) 1) x.1) (Membership.mem (Ioo (0 : Real) 1) x.2)) :
    And (Integrable (pairedFeynman (exp (-L)) b d x))
      (integral volume (pairedFeynman (exp (-L)) b d x) = reducedPairLaw L b d x) := by
  have p := reciprocalScale_positive L h.1
  have q := reciprocalScale_positive L h.2
  have e := reciprocalScale_product L h
  have hm := reciprocalMass_integral p q (powerOneRadius_ge hL h) e
  have hf := reciprocalEnergy_integral p q
  have hg := reciprocalEnergy_flip p q
  have ha := hm.1.const_mul (b+2*d+d*powerOneTarget x)
  have hb := (hf.1.fun_add hg.1).const_mul d
  rw [reducedPairLaw_identity]
  refine And.intro ((ha.fun_add hb).const_mul _) ?_
  rw [integral_const_mul,integral_add ha hb,integral_const_mul,integral_const_mul,
    integral_add hf.1 hg.1,hm.2,hf.2,hg.2,e]
  unfold reducedPairLaw powerOneEnergy powerOneOverlap
  ring

#print axioms reciprocalScale_product
#print axioms reciprocalEnergy_flip
#print axioms reducedPairLaw_identity
#print axioms pairedFeynman_integral
end OddLayers
