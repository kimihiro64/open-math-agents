import UnitDistanceAll

/-! State the conclusion in terms of the supremum at each cardinality.
The set of ordered counts consists of natural numbers bounded by n*n.
Dividing by two counts each unordered unit pair once. -/
namespace OddLayers
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem unit_distance_growth_all_sizes :
    Tendsto (fun n : Nat =>
      ((sSup {k : Nat | exists P : Finset Complex, And (P.card = n)
        (((P.product P).filter (fun e => dist e.1 e.2 = 1)).card = k)} : Nat) : Real) /
          2 / ((n:Real) ^ (651/625:Real))) atTop atTop := by
  refine tendsto_atTop.mpr ?_
  intro t
  refine Exists.elim (all_size_unit_distance_651_625 t) ?_
  intro N hN
  refine ((eventually_ge_atTop N).and (eventually_gt_atTop 0)).mono ?_
  intro n hn
  refine Exists.elim (hN n hn.1) ?_
  intro S hS
  let A := {k : Nat | exists P : Finset Complex, And (P.card = n)
    (((P.product P).filter (fun e => dist e.1 e.2 = 1)).card = k)}
  have hb : BddAbove A := by
    refine Exists.intro (n*n) ?_
    intro k hk
    refine Exists.elim hk ?_
    intro P hp
    rw [<- hp.2]
    refine le_trans (Finset.card_filter_le _ _) ?_
    exact le_of_eq ((Finset.card_product P P).trans (congrArg (fun j : Nat => j*j) hp.1))
  have he : ((S.product S).filter (fun e => dist e.1 e.2 = 1)).card <= sSup A :=
    le_csSup hb (Exists.intro S (And.intro hS.1 rfl))
  have hcast : (((S.product S).filter (fun e => dist e.1 e.2 = 1)).card:Real) <= ((sSup A:Nat):Real) :=
    by exact_mod_cast he
  have hp : 0 < (n:Real) ^ (651/625:Real) := Real.rpow_pos_of_pos (by exact_mod_cast hn.2) _
  change t <= ((sSup A:Nat):Real)/2/((n:Real) ^ (651/625:Real))
  apply le_of_mul_le_mul_right _ hp
  rw [div_mul_eq_mul_div,mul_div_assoc,div_self hp.ne',mul_one]
  linarith only [hS.2,hcast]

#print axioms unit_distance_growth_all_sizes
end OddLayers
