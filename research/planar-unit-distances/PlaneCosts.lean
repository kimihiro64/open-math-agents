import PlaneCount
import PlaneEstimate

/-! Exact integral interpretation of both complex costs in the
four-endpoint certificate, with distinct counting and edge weights. -/

namespace OddLayers
open Real MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem powerOnePlane_contribution {B : Real} (hb : 19/2 <= B) (hu : B <= 15) :
    let a := exp (-(B-2))
    let p := powerOnePower B
    let F := powerOneProfile B hb hu
    And (F.X = log (integral volume (powerOneCounting a p)) +
      integral volume (fun x : Prod Real (Prod Complex Complex) =>
        -log (powerOneCounting a p x.2) * powerOnePair a x) /
      integral volume (powerOnePair a))
      (F.Z = log (integral volume (powerOnePair a)) +
        2*(integral volume (powerOneSpatial a) / integral volume (powerOnePair a))) := by
  have hL : 15/2 <= B-2 := by linarith
  dsimp only
  constructor
  . rw [powerOneCounting_log_mass (powerOnePower_gt_one hb),
      (powerOneCounting_mean hL (powerOnePower B)).2]
    rfl
  . rw [(shiftedPlaneMoment_energy hL).2,(shiftedPlaneMoment_mass hL).2]
    rfl

#print axioms powerOnePlane_contribution
end OddLayers
