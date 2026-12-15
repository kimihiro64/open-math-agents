import ShellCast

/-! Convert the ordered list of certificates into a finite matrix sum,
retaining repeated cells when equal weights occur at different indices. -/
namespace OddLayers
namespace Shell
open Real UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem grid_sum_range {R : Type} [AddCommMonoid R] (n : Nat) (f : Nat -> R) :
    ((List.range n).map f).sum = (Finset.range n).sum f := by
  have h : (List.range n).toFinset = Finset.range n := by ext i; simp
  simpa only [h] using (List.sum_toFinset f (List.nodup_range (n := n))).symm

theorem grid_sum_marks {R : Type} [AddCommMonoid R] (g : Grid) (f : Mark -> R) :
    (g.marks.map f).sum =
      g.indexSet.sum (fun x => f (g.atIndex x.1 x.2)) := by
  let row := fun i => (List.range g.n).map fun j => g.atIndex i j
  have h (xs : List Nat) : ((xs.flatMap row).map f).sum =
      (xs.map (fun i => ((row i).map f).sum)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons,ih]
  rw [Grid.marks,Grid.indexSet]
  erw [Finset.sum_product]
  refine (h (List.range g.n)).trans ?_
  rw [grid_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  unfold row
  rw [List.map_map,grid_sum_range]
  rfl

theorem grid_cell_in_marks {g : Grid} {x : Prod Nat Nat} (hx : Membership.mem g.indexSet x) :
    Membership.mem g.marks (g.atIndex x.1 x.2) := by
  have hi := Finset.mem_product.mp hx
  apply List.mem_flatMap.mpr
  refine Exists.intro x.1 (And.intro (List.mem_range.mpr (Finset.mem_range.mp hi.1)) ?_)
  exact List.mem_map.mpr (Exists.intro x.2
    (And.intro (List.mem_range.mpr (Finset.mem_range.mp hi.2)) rfl))

theorem grid_cell_positive {g : Grid} {b : Bounds} (hb : bounded g b) (hq : 2 <= g.q)
    {x : Prod Nat Nat} (hx : Membership.mem g.indexSet x) :
    And (0 < g.edgeWeight x) (And (0 < g.pointMass x) (0 < g.countWeight x)) := by
  have hu := hb.cells _ (grid_cell_in_marks hx)
  have hw : 0 < (g.read x.1 x.2).w := hu.2
  have hm : 0 < g.pointMass x := Nat.cast_pos.mpr hu.1
  refine And.intro (Nat.cast_pos.mpr hw) (And.intro hm (div_pos hm ?_))
  exact Nat.cast_pos.mpr (Nat.mul_pos (grid_size_pos hq _) (grid_size_pos hq _))

theorem grid_cast_total (g : Grid) :
    (total g.marks : Real) = g.indexSet.sum g.pointMass := by
  unfold total
  rw [grid_sum_marks, Nat.cast_sum]
  rfl

theorem grid_cast_momentX (g : Grid) :
    momentX g.marks = g.indexSet.sum (fun x => g.pointMass x * log (g.countWeight x)) :=
  grid_sum_marks g (fun m => (m.mass:Real) * log ((m.mass:Real)/m.volume))

theorem grid_cast_momentZ (g : Grid) :
    momentZ g.marks = g.indexSet.sum (fun x => g.pointMass x * log (g.edgeWeight x)) :=
  grid_sum_marks g (fun m => (m.mass:Real) * log m.entry.w)

#print axioms grid_cell_positive
#print axioms grid_cast_total
#print axioms grid_cast_momentX
#print axioms grid_cast_momentZ
end Shell
end OddLayers
