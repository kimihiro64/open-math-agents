import TensorWeight
import PlaneCosts
import PlaneSmooth
import ShellBounds

/-! Recover the two complex costs from the allocated plane weights. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness Shell
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure PlanePick where
  B : Real
  hb : 19/2 <= B
  hu : B <= 15

noncomputable def PlanePick.pow (x : PlanePick) := powerOnePower x.B
noncomputable def PlanePick.L (x : PlanePick) := x.B-2
noncomputable def PlanePick.X (x : PlanePick) := (powerOneProfile x.B x.hb x.hu).X
noncomputable def PlanePick.Z (x : PlanePick) := (powerOneProfile x.B x.hb x.hu).Z
noncomputable def PlanePick.V (x : PlanePick) := planeVarianceBound x.L x.pow

theorem PlanePick.lower (x : PlanePick) : 15/2 <= x.L := by
  unfold PlanePick.L
  linarith only [x.hb]

theorem PlanePick.more (x : PlanePick) : 1 < x.pow := (planeMix_admissible x.hb).1
theorem PlanePick.upper (x : PlanePick) : x.pow <= 2 := (planeMix_admissible x.hb).2

theorem PlanePick.cost (x : PlanePick) :
    0 < integral volume (powerOneCounting (exp (-x.L)) x.pow) := by
  rw [(powerOneCounting_mass (exp_pos _) x.more).2]
  have ht := sub_pos.mpr x.more
  positivity

theorem PlanePick.energy (x : PlanePick) :
    And (log (integral volume (powerOneCounting (exp (-x.L)) x.pow)) +
        x.pow*profile_energy x.L = x.X)
      (log (profile_mass x.L) + 2*profile_energy x.L = x.Z) := by
  rw [powerOneCounting_log_mass x.more]
  exact And.intro rfl rfl

#print axioms PlanePick.energy
end OddLayers
