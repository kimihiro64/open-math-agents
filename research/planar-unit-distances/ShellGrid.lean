import ShellMass
import ShellKernel
import UnitDistance.LocalOverlapLaw

/-! Haar overlap and the density of one specified endpoint.
The observable is allowed to come from a different matrix. -/
namespace OddLayers
namespace Shell
open MeasureTheory UnitDistance.Local UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {mu : Measure G}
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem grid_profile_energy [MeasurableAdd G] [SFinite mu] [mu.IsAddRightInvariant]
    (hq : 2 <= g.q) :
    B.profileEnergy S nu (B.shellProfile g.k g.indexSet g.edgeWeight) =
      (g.q:Real)^g.k * total g.marks := by
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  rw [B.shellProfile_energy S nu hp,grid_kernel_mass hq]

theorem grid_cell_term (f : Prod Nat Nat -> Real) (x y : Prod G G) :
    B.shellProfile g.k g.indexSet g.edgeWeight x *
        B.shellProfile g.k g.indexSet g.edgeWeight y *
        B.shellEnergy g.k g.indexSet f x =
      (SProd.sprod g.indexSet g.indexSet).sum (fun v =>
        ((g.edgeWeight v.1 * (-Real.log (f v.1))) * g.edgeWeight v.2) *
          ((B.shellCell g.k v.1).indicator (fun _ => (1:Real)) x *
           (B.shellCell g.k v.2).indicator (fun _ => (1:Real)) y)) := by
  classical
  rw [B.shellProfile_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases h : Membership.mem (B.shellCell g.k v.1) x
  . rw [BallSystem.shellEnergy,
      B.shellProfile_eq_weight _ _ _ (Finset.mem_product.mp hv).1 h]
    ring
  . simp only [Set.indicator_of_notMem h,zero_mul,mul_zero]

#print axioms grid_profile_energy
#print axioms grid_cell_term
end Shell
end OddLayers
