import ShellIntegral
import ShellConcentration
import JointLaw

/-! Actual finite-place law in product form. The variance bound is
independent of the completion and the unit displacements. -/
namespace OddLayers
namespace Shell
open MeasureTheory UnitDistance UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 2600000

noncomputable def shellVarianceBound (g : Grid) : Real :=
  max ((BallSystem.shellEnergyBound g.indexSet g.edgeWeight)^2)
    ((BallSystem.shellEnergyBound g.indexSet g.countWeight)^2)

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {mu : Measure G} [SFinite mu] [mu.IsAddRightInvariant]
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem shell_joint_energy [mu.IsAddLeftInvariant] [mu.IsNegInvariant]
    {b : Bounds} (hb : bounded g b)
    (hq : 2 <= g.q) (hs : forall n, Measurable (S.step n)) :
    let E := B.shellEnergy g.k g.indexSet g.edgeWeight
    let P := B.shellEnergy g.k g.indexSet g.countWeight
    let step := fun d : Prod Int U => S.step d.1 d.2
    joint_energy_law (B.shellOverlapBase S nu g.k g.indexSet g.edgeWeight)
      (firstEnergy E) (secondEnergy E step) (firstEnergy P) (secondEnergy P step)
      ((g.q:Real)^g.k * total g.marks) (-(momentZ g.marks) / total g.marks)
      (-(momentX g.marks) / total g.marks) (shellVarianceBound g) := by
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (total g.marks:Real) := Nat.cast_pos.mpr hb.positive
  have hw : forall i, Membership.mem g.indexSet i -> 0 <= g.edgeWeight i :=
    fun i hi => (grid_cell_positive hb hq hi).1.le
  dsimp only
  rw [<- grid_profile_energy B S nu hq,grid_cast_momentZ,grid_cast_momentX]
  refine joint_energy_law.mk ?_ (B.shellOverlap_exp_integrable S nu hp hs _ _ _ hw)
    (B.shellOverlap_exp_integral S nu hp hs _ _ _ hw) ?_ ?_
  . rw [grid_profile_energy B S nu hq]
    positivity
  . refine window_moment_mono (grid_energy_comp B S nu hb hq hs g.edgeWeight) ?_
    rw [mul_one,mul_one]
    exact le_max_left _ _
  . refine window_moment_mono (grid_energy_comp B S nu hb hq hs g.countWeight) ?_
    rw [mul_one,mul_one]
    exact le_max_right _ _

#print axioms shell_joint_energy
end Shell
end OddLayers
