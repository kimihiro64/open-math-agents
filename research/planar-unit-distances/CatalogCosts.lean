import ShellTensor

/-! A grid with its proof of admissibility. Both logarithmic costs
are additive, including the signed moment correction. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness Shell
set_option autoImplicit false
set_option maxHeartbeats 1400000

structure GridPick where
  g : Grid
  b : Bounds
  hb : bounded g b
  hq : 2 <= g.q

noncomputable def GridPick.X (x : GridPick) := x.g.X
noncomputable def GridPick.Z (x : GridPick) := x.g.Z
noncomputable def GridPick.H (x : GridPick) := x.g.H
noncomputable def GridPick.V (x : GridPick) := shellVarianceBound x.g
def GridPick.q (x : GridPick) := x.g.q

variable {S : Type*} [Fintype S] (d : S -> GridPick)

theorem grid_product_pos (i : S) :
    0 < ((d i).g.q:Real)^(d i).g.k * total (d i).g.marks := by
  have ht : 0 < ((total (d i).g.marks) : Real) := by exact_mod_cast (d i).hb.positive
  have hq : 0 < (d i).g.q := lt_of_lt_of_le (by decide) (d i).hq
  positivity

theorem grid_log_costs :
    let g := fun i => (d i).g
    And (0 < allocatedFiniteMass g)
      (And (log (allocatedFiniteMass g) + allocatedFiniteCountMean g =
          Finset.univ.sum (fun i => (d i).X))
        (log (allocatedFiniteMass g) + 2*allocatedFiniteMean g =
          Finset.univ.sum (fun i => (d i).Z))) := by
  dsimp only
  refine And.intro (Finset.prod_pos fun i _ => grid_product_pos d i) ?_
  unfold allocatedFiniteMass allocatedFiniteCountMean allocatedFiniteMean
  rw [Real.log_prod (fun i _ => (grid_product_pos d i).ne')]
  constructor
  . rw [<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht : 0 < ((total (d i).g.marks) : Real) := by exact_mod_cast (d i).hb.positive
    have hq : 0 < (d i).g.q := lt_of_lt_of_le (by decide) (d i).hq
    rw [log_mul (by positivity) ht.ne',log_pow,GridPick.X,Grid.X]
    ring
  . rw [Finset.mul_sum,<- Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have ht : 0 < ((total (d i).g.marks) : Real) := by exact_mod_cast (d i).hb.positive
    have hq : 0 < (d i).g.q := lt_of_lt_of_le (by decide) (d i).hq
    rw [log_mul (by positivity) ht.ne',log_pow,GridPick.Z,Grid.Z]
    ring

#print axioms grid_log_costs
end OddLayers
