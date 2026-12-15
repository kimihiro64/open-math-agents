import PlaneMoment
import PlanePowers

/-! Counting mass and its endpoint energy under the edge law. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def powerOnePower (B : Real) := 1+2/(2+2/B)

noncomputable def powerOneCounting (a p : Real) (w : Prod Complex Complex) :=
  (powerOnePlane a w)^p

theorem powerOnePower_gt_one {B : Real} (hb : 19/2 <= B) :
    1 < powerOnePower B := by
  have hp : 0 < B := by linarith
  unfold powerOnePower
  exact lt_add_of_pos_right _ (by positivity)

theorem powerOneCounting_mass {a p : Real} (ha : 0 < a) (hp : 1 < p) :
    And (Integrable (powerOneCounting a p))
      (integral volume (powerOneCounting a p) = (Real.pi/(a*(p-1)))^2) := by
  let f := fun z : Complex => (1+a*(Norm.norm z)^2)^(-p)
  have he : powerOneCounting a p = fun w => f w.1 * f w.2 := by
    funext w
    have h1 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha w.1)
    have h2 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha w.2)
    unfold powerOneCounting powerOnePlane
    rw [one_div,Real.inv_rpow (mul_pos h1 h2).le,Real.mul_rpow h1.le h2.le]
    change _ = (planeBase a w.1)^(-p)*(planeBase a w.2)^(-p)
    rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le,mul_inv_rev,mul_comm]
  have h := powerOneRadialPower_mean ha hp
  rw [he]
  refine And.intro (h.1.mul_prod h.1) ?_
  change integral (volume.prod volume) (fun w : Prod Complex Complex => f w.1*f w.2) = _
  rw [integral_prod_mul]
  unfold f
  rw [h.2,sq]

theorem powerOneCounting_log_mass {L p : Real} (hp : 1 < p) :
    log (integral volume (powerOneCounting (exp (-L)) p)) =
      2*(log Real.pi+L-log (p-1)) := by
  have h := (sub_pos.mpr hp).ne'
  rw [(powerOneCounting_mass (exp_pos _) hp).2,Real.log_pow,
    Real.log_div Real.pi_pos.ne' (mul_ne_zero (exp_pos _).ne' h),
    Real.log_mul (exp_pos _).ne' h,Real.log_exp]
  norm_num
  <;> ring

theorem powerOneCounting_mean {L : Real} (hL : 15/2 <= L) (p : Real) :
    And (Integrable (fun x : Prod Real (Prod Complex Complex) =>
      -log (powerOneCounting (exp (-L)) p x.2) * powerOnePair (exp (-L)) x))
    (integral volume (fun x : Prod Real (Prod Complex Complex) =>
      -log (powerOneCounting (exp (-L)) p x.2) * powerOnePair (exp (-L)) x) /
        integral volume (powerOnePair (exp (-L))) = p*profile_energy L) := by
  have he : (fun x : Prod Real (Prod Complex Complex) =>
      -log (powerOneCounting (exp (-L)) p x.2) * powerOnePair (exp (-L)) x) =
      fun x => p*powerOneSpatial (exp (-L)) x := by
    funext x
    rw [powerOneCounting,Real.log_rpow (powerOnePlane_pos (exp_pos _) _)]
    unfold powerOneSpatial
    ring
  have h := shiftedPlaneMoment_energy hL
  rw [he, integral_const_mul]
  refine And.intro (h.1.const_mul _) ?_
  rw [mul_div_assoc,h.2]

#print axioms powerOneCounting_mass
#print axioms powerOneCounting_log_mass
#print axioms powerOneCounting_mean
end OddLayers
