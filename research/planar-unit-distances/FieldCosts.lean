import FieldTotals
import BudgetAmplitude
import FieldDensity

/-! For large degrees the normalized table sums and a variance bound
suffice for actual graph density, with the required constants. -/
namespace OddLayers
open scoped Classical
open Real NumberField NumberField.InfinitePlace
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {D : Nat} {r : Real} (A : arithmetic_level D r)

theorem field_costs_density (hD : 160000 <= (D:Real))
    (a : PairPlaceIndex A.F -> PlanePick) (d : A.primes.S -> GridPick)
    (hq : forall s, (d s).q = Witness.primeNorm (A.primes.label s))
    (hH : 8*(D:Real) < Finset.univ.sum (fun i => (d i).H))
    (hv : 8*((nrRealPlaces A.F:Real)*realVarianceBound (1/2000) +
      Finset.univ.sum (fun j => (a j).V) + Finset.univ.sum (fun i => (d i).V)) <=
      ((D:Real)/320000)^2) :
    geometric_density_bound
      (D*real_point_base (signatureRatio A.F) +
        (Finset.univ.sum (fun j => (a j).X) + Finset.univ.sum (fun i => (d i).X)) +
        disc_slack*D + (D:Real)/160000)
      (D*real_edge_base (signatureRatio A.F) +
        (Finset.univ.sum (fun j => (a j).Z) + Finset.univ.sum (fun i => (d i).Z)) +
        3/2*disc_slack*D - 2*(D:Real)/160000) := by
  have h := mixed_log_costs d (RealPlaceIndex A.F) a
  have h1 := h.1
  have h2 := h.2
  rw [show Fintype.card (RealPlaceIndex A.F) = nrRealPlaces A.F from rfl] at h1 h2
  have hb := field_budget_amp A hD
  refine allocated_graph_density A.primes.P (fun i => (d i).g)
    (fun i => (A.primes.norm i).trans (hq i).symm)
    (fun j => (a j).L) (fun j => (a j).pow) A.hc A.unramified (field_budget_disc A)
    (b := fun i => (d i).b) (fun i => (d i).hb) (fun i => (d i).hq)
    ?_ (fun j => (a j).lower) (fun j => (a j).more) (fun j => (a j).upper)
    A.real_pos (r := (D:Real)/320000) (by linarith only [hD]) ?_ _ _ ?_ ?_
  . rw [A.deg]
    exact hH
  . unfold allocatedMixedVariance allocatedTensorVariance
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact hv
  . linarith only [hb.1,h1]
  . linarith only [hb.2,h2]

#print axioms field_costs_density
end OddLayers
