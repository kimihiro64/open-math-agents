import HyperbolicAverage

/-! Equalities on the original domain of reciprocal complex shifts.
Both moments are Lebesgue integrable. The unshifted log moment follows
by subtracting exactly two copies of the mass. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable def powerOnePlane (a : Real) (w : Prod Complex Complex) :=
  1 / (planeBase a w.1 * planeBase a w.2)

noncomputable def powerOneStep (u : Real) : Prod Complex Complex :=
  ((exp u : Complex),(exp (-u) : Complex))

noncomputable def powerOnePair (a : Real) (x : Prod Real (Prod Complex Complex)) :=
  powerOnePlane a x.2 * powerOnePlane a (x.2 + powerOneStep x.1)

noncomputable def powerOneSpatial (a : Real) (x : Prod Real (Prod Complex Complex)) :=
  (-log (powerOnePlane a x.2)) * powerOnePair a x

theorem powerOnePlane_pos {a : Real} (ha : 0 < a) (w : Prod Complex Complex) :
    0 < powerOnePlane a w := div_pos zero_lt_one (mul_pos
      (lt_of_lt_of_le zero_lt_one (planeBase_lower ha _))
      (lt_of_lt_of_le zero_lt_one (planeBase_lower ha _)))

theorem powerOnePlane_le {a : Real} (ha : 0 < a) (w : Prod Complex Complex) :
    powerOnePlane a w <= 1 := by
  unfold powerOnePlane
  have h := one_le_mul_of_one_le_of_one_le (planeBase_lower ha w.1) (planeBase_lower ha w.2)
  have hp := lt_of_lt_of_le zero_lt_one h
  generalize planeBase a w.1 * planeBase a w.2 = x at h hp
  field_simp
  exact h

theorem powerOnePlane_log {a : Real} (ha : 0 < a) (w : Prod Complex Complex) :
    -log (powerOnePlane a w) = log (planeBase a w.1)+log (planeBase a w.2) := by
  have h := fun z => (lt_of_lt_of_le zero_lt_one (planeBase_lower ha z)).ne'
  rw [powerOnePlane,one_div,Real.log_inv,neg_neg,Real.log_mul (h _) (h _)]

theorem powerOnePair_expansion {a : Real} (ha : 0 < a) :
    And (powerOnePair a = shiftedPlaneMoment a 1 0)
      (powerOneSpatial a = fun x => shiftedPlaneMoment a 0 1 x - 2*powerOnePair a x) := by
  constructor
  . funext x
    unfold shiftedPlaneMoment powerOnePair powerOnePlane powerOneStep
    simp only [Function.uncurry,pairedPlaneDensity,planeEdgeDensity,Prod.fst_add,Prod.snd_add,
      zero_mul,add_zero,div_eq_mul_inv,mul_inv_rev]
    ring
  . funext x
    unfold powerOneSpatial
    rw [powerOnePlane_log ha]
    unfold shiftedPlaneMoment powerOnePair powerOnePlane powerOneStep
    simp only [Function.uncurry,pairedPlaneDensity,planeEdgeDensity,Prod.fst_add,Prod.snd_add,
      zero_mul,add_zero,div_eq_mul_inv,mul_inv_rev]
    ring

theorem shiftedPlaneMoment_mass {L : Real} (hL : 15/2 <= L) :
    And (Integrable (powerOnePair (exp (-L))))
      (integral volume (powerOnePair (exp (-L))) = profile_mass L) := by
  rw [(powerOnePair_expansion (exp_pos _)).1]
  have h := shiftedPlaneMoment_interchange hL zero_le_one (le_refl 0)
  refine And.intro h.1 (h.2.trans ?_)
  simp [profile_mass]

theorem profile_mass_pos {L : Real} (hL : 15/2 <= L) : 0 < profile_mass L := by
  have h : 0 < integral powerOnePairs (powerOneOverlap L) :=
    lt_of_lt_of_le (by linarith : 0 < L+2) (powerOneOverlap_bounds hL).2.1
  unfold profile_mass
  positivity

theorem shiftedPlaneMoment_energy {L : Real} (hL : 15/2 <= L) :
    And (Integrable (powerOneSpatial (exp (-L))))
      (integral volume (powerOneSpatial (exp (-L))) /
        integral volume (powerOnePair (exp (-L))) = profile_energy L) := by
  have h := shiftedPlaneMoment_interchange hL (le_refl 0) zero_le_one
  have m := shiftedPlaneMoment_mass hL
  rw [(powerOnePair_expansion (exp_pos _)).2]
  refine And.intro (h.1.sub (m.1.const_mul _)) ?_
  have e : integral volume (shiftedPlaneMoment (exp (-L)) 0 1) = _ := h.2
  have hi : Integrable (shiftedPlaneMoment (exp (-L)) 0 1) := h.1
  rw [integral_sub hi (m.1.const_mul 2),integral_const_mul,e,m.2]
  have hu : 0 < integral powerOnePairs (powerOneOverlap L) :=
    lt_of_lt_of_le (by linarith : 0 < L+2) (powerOneOverlap_bounds hL).2.1
  unfold profile_mass profile_energy
  have hp := Real.pi_pos
  field_simp
  <;> ring

#print axioms powerOnePair_expansion
#print axioms profile_mass_pos
#print axioms shiftedPlaneMoment_mass
#print axioms shiftedPlaneMoment_energy
end OddLayers
