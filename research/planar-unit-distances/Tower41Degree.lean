import Dyadic41Tower

/-! The actual degrees of the two members of the quadratic pair.
The finite initial segment is irrelevant for covering all large sizes. -/

namespace OddLayers
open UnitDistance UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem level41_exact_degree (j : Nat) :
    Module.finrank Rat (level j) = 2^(j+cut41_offset+1) := by
  rw [finrank_level]
  exact (cut41_index_spec j).2

theorem tower41_exact_degree (j : Nat) :
    Module.finrank Rat (towerDataV2.Ks j) = 2^(j+cut41_offset+1) := by
  exact (RationalGalois.finrank_eq (level j) _ _).trans (level41_exact_degree j)

theorem cut41_tower_degree (j : Nat) :
    Module.finrank Rat
      (GaloisConjugation.fixedField (towerDataV2.Ks j) (towerDataV2.c j)) =
        2^(j+cut41_offset) := by
  have h := GaloisConjugation.absoluteDegree_eq_two_mul
    _ (towerDataV2.c j) (towerDataV2.hc j) (towerDataV2.hc1 j)
  rw [tower41_exact_degree,pow_succ] at h
  omega

theorem tower41_eventual_degrees :
    Filter.Eventually (fun k : Nat =>
      exists j, And (Module.finrank Rat (towerDataV2.Ks j) = 2^(k+1))
        (Module.finrank Rat
          (GaloisConjugation.fixedField (towerDataV2.Ks j) (towerDataV2.c j)) = 2^k)) atTop := by
  refine (eventually_ge_atTop cut41_offset).mono ?_
  intro k hk
  refine Exists.intro (k-cut41_offset) ?_
  rw [tower41_exact_degree,cut41_tower_degree,Nat.sub_add_cancel hk]
  exact And.intro rfl rfl

#print axioms level41_exact_degree
#print axioms tower41_exact_degree
#print axioms cut41_tower_degree
#print axioms tower41_eventual_degrees
end OddLayers
