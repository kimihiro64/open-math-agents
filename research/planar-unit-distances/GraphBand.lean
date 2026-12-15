import DensityTransfer
import TowerCritical

/-! All arithmetic inputs are proved. Expose the remaining geometric target. -/
namespace OddLayers
open Filter
set_option autoImplicit false

theorem unit_distance_of_geometry
    (geom : Filter.Eventually (fun D : Nat => And
      (forall A : arithmetic_level D 1, arithmetic_level_density kernel_dyadic A)
      (forall A : arithmetic_level D 0, arithmetic_level_density kernel_cubic A)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  exact uniform_density_reduction arithmetic_levels_eventually geom T

#print axioms unit_distance_of_geometry
end OddLayers
