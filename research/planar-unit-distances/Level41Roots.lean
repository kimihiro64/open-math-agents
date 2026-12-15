import Genus41
import Tower41Degree

/-! Export the canonical genus radicands to the actual tower fields.
The inclusion uses the retained base field inclusion, not Galoisness
of the nonsymmetric level over the rationals. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.Sqrt241.Tower UnitDistance.Sqrt241.Retained
open UnitDistance.Sqrt241.CanonicalGenus
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable def genus41_inclusion (j : Nat) : RingHom Carrier (level j) where
  toFun x := Subtype.mk (Subtype.mk (x : Closure) (canonicalGenus_le_Omega x.2))
    (EOmega_le_level j (Input.mem_EOmega_of_mem_field x.2))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def tower41_roots (j : Nat) : genus_field_roots (towerDataV2.Ks j) :=
  genus41_transport (genus41_inclusion j)

#print axioms genus41_inclusion
#print axioms tower41_roots
end OddLayers
