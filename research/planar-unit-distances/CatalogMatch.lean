import CatalogSums

/-! The endpoint profiles in the two degree families. The unused
cubic slot at 29 is assigned an admissible grid and has zero multiplicity. -/
namespace OddLayers
open Shell
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2400000

noncomputable def dyadicMenu : PhaseMenu where
  arch := ThreeMenu.mk (PlanePick.mk (50000/5145) (by norm_num) (by norm_num)) (PlanePick.mk (50000/5145) (by norm_num) (by norm_num))
    (PlanePick.mk (50000/3400) (by norm_num) (by norm_num))
  finite := ![ThreeMenu.mk (GridPick.mk gridAQ16K6 boundAQ16K6 checkedAQ16K6 (by decide))
        (GridPick.mk gridAQ16K6 boundAQ16K6 checkedAQ16K6 (by decide))
        (GridPick.mk gridBQ16K9 boundBQ16K9 checkedBQ16K9 (by decide)),
      ThreeMenu.mk (GridPick.mk gridAQ9K7 boundAQ9K7 checkedAQ9K7 (by decide))
        (GridPick.mk gridAQ9K7 boundAQ9K7 checkedAQ9K7 (by decide))
        (GridPick.mk gridBQ9K12 boundBQ9K12 checkedBQ9K12 (by decide)),
      ThreeMenu.mk (GridPick.mk gridAQ25K5 boundAQ25K5 checkedAQ25K5 (by decide))
        (GridPick.mk gridAQ25K5 boundAQ25K5 checkedAQ25K5 (by decide))
        (GridPick.mk gridBQ25K8 boundBQ25K8 checkedBQ25K8 (by decide)),
      ThreeMenu.mk (GridPick.mk gridAQ707281K0 boundAQ707281K0 checkedAQ707281K0 (by decide))
        (GridPick.mk gridAQ707281K1 boundAQ707281K1 checkedAQ707281K1 (by decide))
        (GridPick.mk gridBQ707281K1 boundBQ707281K1 checkedBQ707281K1 (by decide)),
      ThreeMenu.mk (GridPick.mk gridAQ2825761K0 boundAQ2825761K0 checkedAQ2825761K0 (by decide))
        (GridPick.mk gridAQ2825761K0 boundAQ2825761K0 checkedAQ2825761K0 (by decide))
        (GridPick.mk gridBQ2825761K1 boundBQ2825761K1 checkedBQ2825761K1 (by decide))]

theorem dyadicMenu_norm : dyadicMenu.valid := by
  intro j
  have h : forall i : Fin 5, Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (i = 4)))) :=
    by decide
  rcases h j with rfl | rfl | rfl | rfl | rfl <;> exact And.intro rfl (And.intro rfl rfl)

theorem dyadicMenu_valid :
    And (dyadicMenu.matches 1 kernel_dyadic.X PlanePick.X GridPick.X)
      (And (dyadicMenu.matches 1 kernel_dyadic.Z PlanePick.Z GridPick.Z)
        (dyadicMenu.matches 1 kernel_dyadic.H (fun _ => 0) GridPick.H)) := by
  have h : forall i : Fin 5, Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (i = 4)))) :=
    by decide
  refine And.intro (And.intro rfl ?_) (And.intro (And.intro rfl ?_) (And.intro rfl ?_))
  all_goals
    intro j hj
    rcases h j with rfl | rfl | rfl | rfl | rfl
    . rfl
    . rfl
    . rfl
    . rfl
    . rfl

#print axioms dyadicMenu_norm
#print axioms dyadicMenu_valid

noncomputable def cubicMenu : PhaseMenu where
  arch := ThreeMenu.mk (PlanePick.mk (50000/4500) (by norm_num) (by norm_num)) (PlanePick.mk (50000/4500) (by norm_num) (by norm_num))
    (PlanePick.mk (50000/3790) (by norm_num) (by norm_num))
  finite := ![ThreeMenu.mk (GridPick.mk gridCQ16K7 boundCQ16K7 checkedCQ16K7 (by decide))
        (GridPick.mk gridCQ16K7 boundCQ16K7 checkedCQ16K7 (by decide))
        (GridPick.mk gridDQ16K8 boundDQ16K8 checkedDQ16K8 (by decide)),
      ThreeMenu.mk (GridPick.mk gridCQ9K9 boundCQ9K9 checkedCQ9K9 (by decide))
        (GridPick.mk gridCQ9K9 boundCQ9K9 checkedCQ9K9 (by decide))
        (GridPick.mk gridDQ9K10 boundDQ9K10 checkedDQ9K10 (by decide)),
      ThreeMenu.mk (GridPick.mk gridCQ25K6 boundCQ25K6 checkedCQ25K6 (by decide))
        (GridPick.mk gridCQ25K6 boundCQ25K6 checkedCQ25K6 (by decide))
        (GridPick.mk gridDQ25K7 boundDQ25K7 checkedDQ25K7 (by decide)),
      ThreeMenu.mk (GridPick.mk gridAQ707281K0 boundAQ707281K0 checkedAQ707281K0 (by decide))
        (GridPick.mk gridAQ707281K0 boundAQ707281K0 checkedAQ707281K0 (by decide))
        (GridPick.mk gridAQ707281K0 boundAQ707281K0 checkedAQ707281K0 (by decide)),
      ThreeMenu.mk (GridPick.mk gridCQ2825761K1 boundCQ2825761K1 checkedCQ2825761K1 (by decide))
        (GridPick.mk gridCQ2825761K1 boundCQ2825761K1 checkedCQ2825761K1 (by decide))
        (GridPick.mk gridDQ2825761K1 boundDQ2825761K1 checkedDQ2825761K1 (by decide))]

theorem cubicMenu_norm : cubicMenu.valid := by
  intro j
  have h : forall i : Fin 5, Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (i = 4)))) :=
    by decide
  rcases h j with rfl | rfl | rfl | rfl | rfl <;> exact And.intro rfl (And.intro rfl rfl)

theorem cubicMenu_valid :
    And (cubicMenu.matches 0 kernel_cubic.X PlanePick.X GridPick.X)
      (And (cubicMenu.matches 0 kernel_cubic.Z PlanePick.Z GridPick.Z)
        (cubicMenu.matches 0 kernel_cubic.H (fun _ => 0) GridPick.H)) := by
  have h : forall i : Fin 5, Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (i = 4)))) :=
    by decide
  refine And.intro (And.intro rfl ?_) (And.intro (And.intro rfl ?_) (And.intro rfl ?_))
  all_goals
    intro j hj
    rcases h j with rfl | rfl | rfl | rfl | rfl
    . rfl
    . rfl
    . rfl
    . exact False.elim (hj rfl rfl)
    . rfl

#print axioms cubicMenu_norm
#print axioms cubicMenu_valid
end OddLayers
