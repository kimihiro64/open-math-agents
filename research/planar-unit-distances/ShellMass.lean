import ShellSum
import UnitDistance.LocalProfiles

/-! The endpoint density per cell integrates to the total weight
multiplied by the volume of the common period. Both profiles have
the same support in the actual local field. -/
namespace OddLayers
namespace Shell
open MeasureTheory UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem grid_density_mass {g : Grid} (hq : 2 <= g.q) (x : Prod Nat Nat) :
    shellMass g.q x.1 * shellMass g.q x.2 * g.countWeight x = g.pointMass x := by
  rw [<- grid_cast_shell_size hq,<- grid_cast_shell_size hq,<- Nat.cast_mul]
  have h : Not (((g.atIndex x.1 x.2).volume:Real) = 0) :=
    (Nat.cast_pos.mpr (Nat.mul_pos (grid_size_pos hq x.1) (grid_size_pos hq x.2))).ne'
  change ((g.atIndex x.1 x.2).volume:Real) * (g.pointMass x / (g.atIndex x.1 x.2).volume) = _
  field_simp

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] {mu : Measure G}
  {g : Grid} (B : BallSystem G mu g.q)

theorem grid_count_integral [SFinite mu] (hq : 2 <= g.q) :
    integral (mu.prod mu) (B.shellProfile g.k g.indexSet g.countWeight) =
      (g.q:Real)^g.k * total g.marks := by
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have h := B.shellProfile_moment hp g.k g.indexSet g.countWeight
    (one_ne_zero : Not ((1:Real) = 0))
  simp only [Real.rpow_one,grid_density_mass hq] at h
  exact h.trans (by rw [grid_cast_total])

theorem grid_density_support {b : Bounds} (hb : bounded g b) (hq : 2 <= g.q) :
    Function.support (B.shellProfile g.k g.indexSet g.edgeWeight) =
    Function.support (B.shellProfile g.k g.indexSet g.countWeight) := by
  ext z
  by_cases h : exists x, And (Membership.mem g.indexSet x) (Membership.mem (B.shellCell g.k x) z)
  . refine Exists.elim h ?_
    intro x hx
    have hm := grid_cell_positive hb hq hx.1
    rw [Function.mem_support,Function.mem_support,B.shellProfile_eq_weight _ _ _ hx.1 hx.2,
      B.shellProfile_eq_weight _ _ _ hx.1 hx.2]
    exact iff_of_true hm.1.ne' hm.2.2.ne'
  . have ht : forall x, Membership.mem g.indexSet x -> Not (Membership.mem (B.shellCell g.k x) z) :=
      fun x hx hz => h (Exists.intro x (And.intro hx hz))
    rw [Function.mem_support,Function.mem_support,B.shellProfile_eq_zero _ _ _ ht,
      B.shellProfile_eq_zero _ _ _ ht]

#print axioms grid_count_integral
#print axioms grid_density_support
end Shell
end OddLayers
