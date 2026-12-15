import CatalogGeometry
import CatalogMatch
import GraphBand

/-! An unconditional lower bound for every sufficiently large cardinality.
The last theorem uses the Euclidean distance on the complex plane and
counts unordered pairs by dividing the ordered count by two. -/
namespace OddLayers
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem uniform_level_geometry :
    Filter.Eventually (fun D : Nat => And
      (forall A : arithmetic_level D 1, arithmetic_level_density kernel_dyadic A)
      (forall A : arithmetic_level D 0, arithmetic_level_density kernel_cubic A)) atTop := by
  have ht : Tendsto (fun n : Nat => (n:Real)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ((tendsto_atTop.mp ht 160000).and
    ((tendsto_atTop.mp ht dyadicMenu.limit).and (tendsto_atTop.mp ht cubicMenu.limit))).mono ?_
  intro D h
  constructor
  . intro A
    exact PhaseMenu.density A dyadicMenu kernel_dyadic le_rfl h.1 h.2.1 dyadicMenu_norm
      dyadicMenu_valid.1 dyadicMenu_valid.2.1 dyadicMenu_valid.2.2
  . intro A
    exact PhaseMenu.density A cubicMenu kernel_cubic zero_le_one h.1 h.2.2 cubicMenu_norm
      cubicMenu_valid.1 cubicMenu_valid.2.1 cubicMenu_valid.2.2

theorem all_size_unit_distance_651_625 (T : Real) :
    exists N : Nat, forall n : Nat, N <= n ->
      exists S : Finset Complex, And (S.card = n)
        (T * ((n:Real) ^ (651/625:Real)) <=
          (((S.product S).filter (fun e => dist e.1 e.2 = 1)).card:Real) / 2) := by
  refine eventually_atTop.mp ((unit_distance_of_geometry uniform_level_geometry T).mono ?_)
  intro n hn
  refine Exists.elim hn ?_
  intro S hS
  refine Exists.intro S (And.intro hS.1 ?_)
  by_cases h : n = 0
  . rw [h,Nat.cast_zero,Real.zero_rpow (by norm_num : Not ((651/625:Real)=0)),mul_zero]
    positivity
  . have hp : 0 < (n:Real) ^ (651/625:Real) :=
      Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h) _
    have hh := mul_le_mul_of_nonneg_right hS.2 hp.le
    rw [div_mul_eq_mul_div,mul_div_assoc,div_self hp.ne',mul_one] at hh
    exact hh

#print axioms uniform_level_geometry
#print axioms all_size_unit_distance_651_625
end OddLayers
