import UnitTransfer
import UnitDistance.Target
import Mathlib.Algebra.Order.Floor.Ring

/-! Amplify an edge density into an absolute number of unit pairs by
taking disjoint translated copies. Additional cross-copy edges only help. -/

namespace OddLayers
open UnitDistance
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem unit_pair_shift (U : Finset Complex) (z : Complex) :
    (orderedUnitPairs U).card <= (orderedUnitPairs (U.image (fun x => x+z))).card := by
  let f := fun p : Prod Complex Complex => (p.1+z,p.2+z)
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (add_right_cancel (congrArg Prod.fst h)) (add_right_cancel (congrArg Prod.snd h))
  rw [<- Finset.card_image_of_injective (orderedUnitPairs U) hi]
  apply Finset.card_le_card
  intro e he
  refine Exists.elim (Finset.mem_image.mp he) ?_
  intro p hp
  rw [<- hp.2]
  have h := Finset.mem_filter.mp hp.1
  have hu := Finset.mem_product.mp h.1
  apply Finset.mem_filter.mpr
  refine And.intro (Finset.mem_product.mpr (And.intro
    (Finset.mem_image_of_mem _ hu.1) (Finset.mem_image_of_mem _ hu.2))) ?_
  change dist (p.1+z) (p.2+z) = 1
  rw [dist_add_right,h.2]

theorem unit_pair_union_bound (U V : Finset Complex) (h : Disjoint U V) :
    (orderedUnitPairs U).card + (orderedUnitPairs V).card <=
      (orderedUnitPairs (Union.union U V)).card := by
  have hd : Disjoint (orderedUnitPairs U) (orderedUnitPairs V) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp h (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
  have hm : forall A B : Finset Complex, A <= B -> orderedUnitPairs A <= orderedUnitPairs B := by
    intro A B hab p hp
    have hh := Finset.mem_filter.mp hp
    have ha := Finset.mem_product.mp hh.1
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_product.mpr
      (And.intro (hab ha.1) (hab ha.2))) hh.2)
  rw [<- Finset.card_union_of_disjoint hd]
  exact Finset.card_le_card (Finset.union_subset
    (hm _ _ Finset.subset_union_left) (hm _ _ Finset.subset_union_right))

theorem unit_pairs_repeat (U : Finset Complex) (k : Nat) :
    exists V : Finset Complex, And (V.card = k*U.card)
      (k*(orderedUnitPairs U).card <= (orderedUnitPairs V).card) := by
  induction k with
  | zero => exact Exists.intro Finset.empty (by simp; rfl)
  | succ k ih =>
    refine Exists.elim ih ?_
    intro W hW
    let M := (W.product U).image (fun p => p.1-p.2)
    refine Exists.elim (Infinite.exists_notMem_finset M) ?_
    intro z hz
    let X := U.image (fun x => x+z)
    have hd : Disjoint W X := by
      apply Finset.disjoint_left.mpr
      intro x hx hh
      refine Exists.elim (Finset.mem_image.mp hh) ?_
      intro y hy
      apply hz
      exact Finset.mem_image.mpr (Exists.intro (x,y) (And.intro
        (Finset.mem_product.mpr (And.intro hx hy.1)) (show x-y=z by rw [<- hy.2]; ring)))
    have hj : X.card = U.card :=
      Finset.card_image_of_injective U (fun _ _ he => add_right_cancel he)
    refine Exists.intro (Union.union W X) (And.intro ?_ ?_)
    . rw [Finset.card_union_of_disjoint hd,hW.1,hj,Nat.succ_mul]
    . rw [Nat.succ_mul]
      exact (Nat.add_le_add hW.2 (unit_pair_shift U z)).trans (unit_pair_union_bound W X hd)

theorem replicated_density_cap (U : Finset Complex) {B Z : Real}
    (hu : 0 < U.card) (hb : (U.card : Real) <= B)
    (hz : Z <= unitPairs U / (U.card : Real) * B) :
    exists V : Finset Complex, And ((V.card : Real) <= B)
      (Z <= (ordered_unit_pairs V V : Real)) := by
  have hm : 0 < (U.card : Real) := by exact_mod_cast hu
  have ht : 1 <= B/(U.card : Real) := by field_simp; exact hb
  refine Exists.elim (exists_nat_pow_near ht (by norm_num : (1 : Real) < 2)) ?_
  intro k hk
  refine Exists.elim (unit_pairs_repeat U (2^k)) ?_
  intro V hv
  have hlo := hk.1
  have hhi := hk.2
  rw [pow_succ] at hhi
  field_simp at hlo hhi
  refine Exists.intro V (And.intro ?_ ?_)
  . rw [hv.1,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    linarith only [hlo]
  . have he : (2:Real)^k * (orderedUnitPairs U).card <= ((orderedUnitPairs V).card : Real) :=
      by exact_mod_cast hv.2
    change Z <= ((orderedUnitPairs V).card : Real)
    apply le_trans hz
    have hu0 : 0 <= unitPairs U / (U.card : Real) := by unfold unitPairs; positivity
    have hcap : B <= (2:Real)^k*2*(U.card : Real) := by linarith only [hhi]
    apply le_trans (mul_le_mul_of_nonneg_left hcap hu0)
    apply le_trans _ he
    unfold unitPairs
    field_simp
    <;> exact le_rfl

#print axioms replicated_density_cap
#print axioms unit_pair_shift
#print axioms unit_pair_union_bound
#print axioms unit_pairs_repeat
end OddLayers
