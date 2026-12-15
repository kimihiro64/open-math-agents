import CatalogVariance

/-! The graph has the required density for every feasible integer
allocation. All hypotheses now involve the fixed tables only. -/
namespace OddLayers
open scoped Classical
open Real NumberField NumberField.InfinitePlace
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {D : Nat} {r : Real} (A : arithmetic_level D r)

theorem PhaseMenu.density (M : PhaseMenu) {u L U : Real} (w : cost_band u L U)
    (hr : r <= 1) (hD : 160000 <= (D:Real)) (hv : M.limit <= D)
    (hq : M.valid)
    (hx : M.matches r w.X PlanePick.X GridPick.X)
    (hz : M.matches r w.Z PlanePick.Z GridPick.Z)
    (hh : M.matches r w.H (fun _ => 0) GridPick.H) :
    arithmetic_level_density w A := by
  intro a b c hm hH
  have hp := (M.arch.bounded PlanePick.V).2
  have he : a 0+b 0+c 0 = Fintype.card (PairPlaceIndex A.F) := hm 0
  refine Exists.elim (M.arch.selection he (fun x => x.V <= M.arch.cap PlanePick.V)
    hp.1 hp.2.1 hp.2.2) ?_
  intro m hm1
  let P := fun (i : Fin 5) (g : GridPick) =>
    And (g.q = Witness.primeNorm i) (g.V <= M.maxVariance)
  have hP (i : Fin 5) : And (P i (M.finite i).x)
      (And (P i (M.finite i).y) (P i (M.finite i).z)) := by
    have hi := ((M.finite i).bounded GridPick.V).2
    exact And.intro (And.intro (hq i).1 (hi.1.trans (M.bounds i)))
      (And.intro (And.intro (hq i).2.1 (hi.2.1.trans (M.bounds i)))
        (And.intro (hq i).2.2 (hi.2.2.trans (M.bounds i))))
  refine Exists.elim (ThreeMenu.fibers M.finite A.primes.label
    (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ)
    (fun i => (hm i.succ).trans (level_succ_multiplicities A i)) P hP) ?_
  intro d hd
  have hvar := PhaseMenu.variance A M hr hv m d hm1.1 (fun i => (hd.1 i).2)
  have hper : 8*(D:Real) < Finset.univ.sum (fun i => (d i).H) := by
    rw [PhaseMenu.sums A M _ _ _ hh a b c hm 0] at hH
    simp only [mul_zero,zero_add,ThreeMenu.eval,add_zero] at hH
    rw [hd.2 GridPick.H]
    exact hH
  have hg := field_costs_density A hD m d (fun i => (hd.1 i).1) hper hvar
  rw [PhaseMenu.sums A M _ _ _ hx a b c hm,PhaseMenu.sums A M _ _ _ hz a b c hm]
  rw [hm1.2 PlanePick.X,hm1.2 PlanePick.Z,hd.2 GridPick.X,hd.2 GridPick.Z] at hg
  exact hg

#print axioms PhaseMenu.density
end OddLayers
