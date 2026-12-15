import CatalogAllocation
import FieldCosts

/-! Identify the two complex choices and the five groups of grids
with one row of the numerical certificate. The slot at 29 can be absent. -/
namespace OddLayers
open scoped Classical
open Real NumberField NumberField.InfinitePlace
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {D : Nat} {r : Real} (A : arithmetic_level D r)

structure PhaseMenu where
  arch : ThreeMenu PlanePick
  finite : Fin 5 -> ThreeMenu GridPick

def ThreeMenu.map {T : Type} (t : ThreeMenu T) (w : T -> Real) : ThreeMenu Real :=
  ThreeMenu.mk (w t.x) (w t.y) (w t.z)

noncomputable def PhaseMenu.row (w : cost_row) (j : Fin 6) : ThreeMenu Real :=
  let m := w.abs_metric 0 0
  ThreeMenu.mk (m.first j) (m.second j) (m.last j)

def PhaseMenu.matches (M : PhaseMenu) (r : Real) (w : cost_row)
    (u : PlanePick -> Real) (v : GridPick -> Real) : Prop :=
  And (M.arch.map u = PhaseMenu.row w 0)
    (forall j : Fin 5, (j = 3 -> Not (r = 0)) ->
      (M.finite j).map v = PhaseMenu.row w j.succ)

def PhaseMenu.valid (M : PhaseMenu) : Prop :=
  forall j, And ((M.finite j).x.q = Witness.primeNorm j)
    (And ((M.finite j).y.q = Witness.primeNorm j) ((M.finite j).z.q = Witness.primeNorm j))

theorem level_succ_multiplicities (j : Fin 5) :
    level_multiplicities A j.succ = Fintype.card {i // A.primes.label i = j} := by
  have h : forall i : Fin 5, Or (i = 0) (Or (i = 1) (Or (i = 2) (Or (i = 3) (i = 4)))) :=
    by decide
  rcases h j with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem level_card_bound (hr : r <= 1) : (Fintype.card A.primes.S : Real) <= D := by
  let h := level_block_counts A (u := r/4) rfl
  have eq : (Fintype.card A.primes.S : Real) =
      Finset.univ.sum (fun j : Fin 5 => (level_multiplicities A j.succ : Real)) := by
    have hh := Fintype.sum_fiberwise A.primes.label (fun _ => (1:Real))
    simpa only [level_succ_multiplicities,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] using hh.symm
  rw [eq]
  change Finset.univ.sum (fun j : Fin 5 => (h.m j.succ : Real)) <= D
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (h.m 1:Real) + ((h.m 2:Real) + ((h.m 3:Real) + ((h.m 4:Real) + (h.m 5:Real)))) <= D
  linarith only [h.m16,h.m9,h.m25,h.m29,h.m41,
    mul_le_mul_of_nonneg_right hr ((show (0:Real) <= D by positivity)),(show (0:Real) <= D by positivity)]

theorem PhaseMenu.sums (M : PhaseMenu) (w : cost_row) (u : PlanePick -> Real) (v : GridPick -> Real)
    (hw : M.matches r w u v)
    (a b c : Fin 6 -> Nat) (hm : forall i, a i+b i+c i = level_multiplicities A i)
    (base : Real) :
    (w.abs_metric D base).actual a b c =
      D*base + (M.arch.eval (a 0) (b 0) (c 0) u +
        Finset.univ.sum (fun j => (M.finite j).eval (a j.succ) (b j.succ) (c j.succ) v)) := by
  change D*base + Finset.univ.sum (fun i => (PhaseMenu.row w i).eval (a i) (b i) (c i) id) = _
  rw [Fin.sum_univ_succ,<- hw.1]
  congr 1
  refine congrArg (fun f : Real => M.arch.eval (a 0) (b 0) (c 0) u + f) ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j = 3 -> Not (r = 0)
  . rw [<- hw.2 j he]
    rfl
  . have hj : j = 3 := by by_contra hn; exact he (fun h => False.elim (hn h))
    have hr : r = 0 := by by_contra hn; exact he (fun _ => hn)
    have hu := A.primes.count j
    have ht : r * (D:Real) = 0 := by rw [hr,zero_mul]
    rw [ite_eq_left hj,A.deg,ht] at hu
    have hh : Fintype.card {i // A.primes.label i = j} = 0 := by
      subst j
      norm_num [Witness.ramification,Witness.residueDegree] at hu
      all_goals exact hu
    have hz := hm j.succ
    rw [level_succ_multiplicities,hh] at hz
    have ha : a j.succ = 0 := by omega
    have hb : b j.succ = 0 := by omega
    have hc : c j.succ = 0 := by omega
    simp only [ha,hb,hc,ThreeMenu.eval,Nat.cast_zero,zero_mul,add_zero]

#print axioms level_card_bound
#print axioms PhaseMenu.sums
end OddLayers
