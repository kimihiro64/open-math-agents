import EndpointTotals
import UnitTransfer

/-! The remaining geometric task is a bound for integer allocations
on the two prescribed families. This theorem includes both the threshold
for rounding and the passage to every sufficiently large integer size.
It is conditional on the analytic profiles and the geometric transfers. -/

namespace OddLayers
open Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000

def family_graph_bound {r L U : Real} (w : cost_band r L U) (D : Real) : Prop :=
  exists (t : Real) (C : block_counts D t r),
    And (65535/131072 <= t) (And (t <= 1/2)
    (forall a b c : Fin 6 -> Nat, (forall i, a i+b i+c i = C.m i) ->
      8*D < (w.H.abs_metric D 0).actual a b c ->
      exists P Q : Finset Complex,
        And ((P.card : Real) + Q.card <=
          4 * exp ((w.X.abs_metric D (real_point_base t)).actual a b c + D/160000))
          (exp ((w.Z.abs_metric D (real_edge_base t)).actual a b c - 2*D/160000)/4 <=
             (ordered_unit_pairs P Q : Real))))

theorem graph_to_window {r L U D : Real} (w : cost_band r L U)
    (hd : 0 < D) (hc : w.cutoff <= D) (hlu : L < U)
    (hg : family_graph_bound w D) :
    forall x, L*D <= x -> x <= U*D -> finite_window_bound D x := by
  refine Exists.elim hg ?_
  intro t ht
  refine Exists.elim ht ?_
  intro C h
  exact realized_window (w.realization C h.1 h.2.1 hd hc) h.2.2 hd hlu

theorem all_sizes_of_profile_graphs
    (A : complex_profile (50000/5145)) (B : complex_profile (50000/3400))
    (C : complex_profile (50000/4500)) (D : complex_profile (50000/3790))
    (hdy : Filter.Eventually (fun j : Nat =>
       family_graph_bound (dyadic_cost_band A B) (2^(j+1))) atTop)
    (hcu : Filter.Eventually (fun j : Nat =>
       family_graph_bound (cubic_cost_band C D) (3*2^j)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  let a := dyadic_cost_band A B
  let b := cubic_cost_band C D
  have hp : Tendsto (fun j : Nat => (2:Real)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hc := tendsto_atTop.mp hp (max a.cutoff b.cutoff)
  refine Exists.elim (eventually_atTop.1 ((hdy.and hcu).and hc)) ?_
  intro k hk
  refine uniform_from_two_windows k ?_ ?_ T
  . intro j hj
    have he := hk j hj
    refine graph_to_window a (by positivity) ?_ (by norm_num) he.1.1
    have ht : a.cutoff <= 2^j := (le_max_left _ _).trans he.2
    rw [pow_succ]
    linarith only [ht, show (0:Real) < 2^j by positivity]
  . intro j hj
    have he := hk j hj
    refine graph_to_window b (by positivity) ?_ (by norm_num) he.1.2
    have ht : b.cutoff <= 2^j := (le_max_right _ _).trans he.2
    linarith only [ht, show (0:Real) < 2^j by positivity]

#print axioms graph_to_window
#print axioms all_sizes_of_profile_graphs

end OddLayers
