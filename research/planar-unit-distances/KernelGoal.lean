import KernelProfile
import DistanceGoal

/-! Only two geometric hypotheses remain in this implication. Their
bounds now use explicit integrals instead of arbitrary profile values. -/

namespace OddLayers
open Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable def kernel_dyadic := dyadic_cost_band
  (powerOneProfile (50000/5145) (by norm_num) (by norm_num))
  (powerOneProfile (50000/3400) (by norm_num) (by norm_num))

noncomputable def kernel_cubic := cubic_cost_band
  (powerOneProfile (50000/4500) (by norm_num) (by norm_num))
  (powerOneProfile (50000/3790) (by norm_num) (by norm_num))

theorem all_sizes_of_kernel_graphs
    (hdy : Filter.Eventually (fun j : Nat =>
       family_graph_bound kernel_dyadic (2^(j+1))) atTop)
    (hcu : Filter.Eventually (fun j : Nat =>
       family_graph_bound kernel_cubic (3*2^j)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop :=
  all_sizes_of_profile_graphs
    (powerOneProfile (50000/5145) (by norm_num) (by norm_num))
    (powerOneProfile (50000/3400) (by norm_num) (by norm_num))
    (powerOneProfile (50000/4500) (by norm_num) (by norm_num))
    (powerOneProfile (50000/3790) (by norm_num) (by norm_num))
    hdy hcu T

#print axioms all_sizes_of_kernel_graphs
end OddLayers
