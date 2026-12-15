import ShellCharges

/-! Both local costs from Haar measure and the normalized edge law. -/
namespace OddLayers
namespace Shell
open Real MeasureTheory UnitDistance UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {mu : Measure G} [SFinite mu] [mu.IsAddRightInvariant]
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem grid_energy_formula {b : Bounds} (hb : bounded g b)
    (hq : 2 <= g.q) (hs : forall n, Measurable (S.step n)) :
    let law := B.shellOverlapLaw S nu g.k g.indexSet g.edgeWeight
    And (log (integral (mu.prod mu) (B.shellProfile g.k g.indexSet g.countWeight)) +
        integral law (fun z => B.shellEnergy g.k g.indexSet g.countWeight z.2) = g.X)
      (log (B.profileEnergy S nu (B.shellProfile g.k g.indexSet g.edgeWeight)) +
        2 * integral law (fun z => B.shellEnergy g.k g.indexSet g.edgeWeight z.2) = g.Z) := by
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (total g.marks:Real) := Nat.cast_pos.mpr hb.positive
  dsimp only
  rw [grid_profile_energy B S nu hq,grid_count_integral B hq,
    grid_endpoint_charge B S nu hb hq hs,grid_endpoint_charge B S nu hb hq hs,
    Real.log_mul (pow_pos hp _).ne' ht.ne',Real.log_pow,Grid.X,Grid.Z,
    grid_cast_momentX,grid_cast_momentZ]
  constructor <;> ring

#print axioms grid_energy_formula
end Shell
end OddLayers
