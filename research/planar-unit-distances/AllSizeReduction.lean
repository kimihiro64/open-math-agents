import GeometricTarget
import LevelOutput

/-! With arithmetic levels in hand, it suffices to prove uniform
geometric transfer on those fields. Only degrees on a tail are needed. -/

namespace OddLayers
open Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem unit_graph_reduction
    (har : Filter.Eventually (fun k : Nat => And
      (Nonempty (arithmetic_level (2^k) 1))
      (Nonempty (arithmetic_level (3*2^k) 0))) atTop)
    (geom : Filter.Eventually (fun D : Nat => And
      (forall A : arithmetic_level D 1, arithmetic_level_emission kernel_dyadic A)
      (forall A : arithmetic_level D 0, arithmetic_level_emission kernel_cubic A)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  refine Exists.elim (eventually_atTop.mp (har.and geom)) ?_
  intro m hm
  refine tower41_all_sizes ?_ ?_ T
  . refine (eventually_ge_atTop m).mono ?_
    intro j hj
    have hc := (hm (j+1) (by omega)).1.1
    refine Nonempty.elim hc ?_
    intro A
    have hk : m <= 2^(j+1) := (show m <= j+1 by omega).trans Nat.lt_two_pow_self.le
    have u := lattice_bound_implies_graph kernel_dyadic A rfl ((hm _ hk).2.1 A)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using u
  . refine (eventually_ge_atTop m).mono ?_
    intro j hj
    refine Nonempty.elim (hm j hj).1.2 ?_
    intro A
    have ht : j < 2^j := Nat.lt_two_pow_self
    have hk : m <= 3*2^j := by omega
    have u := lattice_bound_implies_graph kernel_cubic A (by norm_num) ((hm _ hk).2.2 A)
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using u

#print axioms unit_graph_reduction
end OddLayers
