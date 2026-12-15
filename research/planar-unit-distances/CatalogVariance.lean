import CatalogSums

/-! One variance threshold for every allocation and every field of
a given family. The cap depends only on the fixed local profiles. -/
namespace OddLayers
open scoped Classical
open Real NumberField NumberField.InfinitePlace
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {D : Nat} {r : Real} (A : arithmetic_level D r)

noncomputable def PhaseMenu.maxVariance (M : PhaseMenu) :=
  Finset.univ.sum (fun i => (M.finite i).cap GridPick.V)

noncomputable def PhaseMenu.limit (M : PhaseMenu) :=
  8*(abs (realVarianceBound (1/2000)) + M.arch.cap PlanePick.V + M.maxVariance)*320000^2

theorem PhaseMenu.bounds (M : PhaseMenu) (i : Fin 5) :
    (M.finite i).cap GridPick.V <= M.maxVariance :=
  Finset.single_le_sum (f := fun j => (M.finite j).cap GridPick.V)
    (fun j _ => ((M.finite j).bounded GridPick.V).1) (Finset.mem_univ i)

theorem PhaseMenu.variance (M : PhaseMenu) (hr : r <= 1) (hD : M.limit <= (D:Real))
    (a : PairPlaceIndex A.F -> PlanePick) (d : A.primes.S -> GridPick)
    (ha : forall j, (a j).V <= M.arch.cap PlanePick.V)
    (hd : forall i, (d i).V <= M.maxVariance) :
    8*((nrRealPlaces A.F:Real)*realVarianceBound (1/2000) +
      Finset.univ.sum (fun j => (a j).V) + Finset.univ.sum (fun i => (d i).V)) <=
      ((D:Real)/320000)^2 := by
  have hb : (nrRealPlaces A.F:Real) + 2*nrComplexPlaces A.F = D := by
    exact_mod_cast (card_add_two_mul_card_eq_rank A.F).trans A.deg
  have hp : (0:Real) <= nrComplexPlaces A.F := by positivity
  have hq : (0:Real) <= nrRealPlaces A.F := by positivity
  have hb1 : (nrRealPlaces A.F:Real) <= D := by linarith only [hb,hp]
  have hb2 : (Fintype.card (PairPlaceIndex A.F):Real) <= D := by
    change (nrComplexPlaces A.F:Real) <= D
    linarith only [hb,hp,hq]
  have ht : 0 <= M.maxVariance := Finset.sum_nonneg (fun i _ =>
    ((M.finite i).bounded GridPick.V).1)
  have h1 := (mul_le_mul_of_nonneg_left (le_abs_self (realVarianceBound (1/2000))) hq).trans
    (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
  have h2 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha i)
  have h3 := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hd i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h2 h3
  have h4 := h2.trans (mul_le_mul_of_nonneg_right hb2 (M.arch.bounded PlanePick.V).1)
  have h5 := h3.trans (mul_le_mul_of_nonneg_right (level_card_bound A hr) ht)
  have h6 := mul_le_mul_of_nonneg_right hD (show (0:Real) <= D by positivity)
  unfold PhaseMenu.limit at h6
  linarith only [h1,h4,h5,h6]

#print axioms PhaseMenu.variance
end OddLayers
