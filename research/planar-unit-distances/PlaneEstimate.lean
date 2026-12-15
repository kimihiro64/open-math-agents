import PlaneMoment

/-! Both estimates stated directly over Lebesgue measure on the full
reciprocal-shift space, with the exact domain of parameters used here. -/

namespace OddLayers
open Real MeasureTheory
set_option autoImplicit false

theorem powerOnePlane_errors {L : Real} (hL : 15/2 <= L) :
    And (abs (integral volume (powerOneSpatial (exp (-L))) /
          integral volume (powerOnePair (exp (-L))) - (2+2/(L+2))) <= 3/1000000)
      (abs (log (integral volume (powerOnePair (exp (-L)))) -
        (2*(log Real.pi+L)+log (L+2))) <= 1/1000000) := by
  rw [(shiftedPlaneMoment_energy hL).2,(shiftedPlaneMoment_mass hL).2]
  have h := unitProfile_bounds (B := L+2) (by linarith)
  rw [add_sub_cancel_right] at h
  exact h

#print axioms powerOnePlane_errors
end OddLayers
