import ShiftedBands
import ShiftedCover

/-! The all-size consumer, allowing a fixed nonnegative deficit in
the log root discriminant of both families. -/

namespace OddLayers
open Filter Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem all_sizes_of_tower_graphs (g : Real) (hg : 0 <= g) (hg' : g <= 7)
    (hdy : Filter.Eventually (fun j : Nat =>
       family_discriminant_graphs kernel_dyadic g (2^(j+1))) atTop)
    (hcu : Filter.Eventually (fun j : Nat =>
       family_discriminant_graphs kernel_cubic g (3*2^j)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  let a := kernel_dyadic
  let b := kernel_cubic
  have hp : Tendsto (fun j : Nat => (2:Real)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hc := tendsto_atTop.mp hp (max a.cutoff b.cutoff)
  refine Exists.elim (eventually_atTop.1 ((hdy.and hcu).and hc)) ?_
  intro k hk
  refine two_shifted_windows g hg hg' k ?_ ?_ T
  . intro j hj
    have he := hk j hj
    refine shifted_window_graph a (by positivity) ?_ (by norm_num) hg he.1.1
    have ht : a.cutoff <= 2^j := (le_max_left _ _).trans he.2
    rw [pow_succ]
    linarith only [ht, show (0:Real) < 2^j by positivity]
  . intro j hj
    have he := hk j hj
    refine shifted_window_graph b (by positivity) ?_ (by norm_num) hg he.1.2
    have ht : b.cutoff <= 2^j := (le_max_right _ _).trans he.2
    linarith only [ht, show (0:Real) < 2^j by positivity]

#print axioms all_sizes_of_tower_graphs
end OddLayers
