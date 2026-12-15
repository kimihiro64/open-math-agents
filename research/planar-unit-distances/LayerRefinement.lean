import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

/-! Exact layer selection. Unlike normal-subgroup existence at a given
index, this keeps a prescribed quotient and measures the index AFTER
joining with an arbitrary (possibly nonnormal) subgroup. Taking that
subgroup trivial recovers the finite selection step for the dyadic tower. -/

namespace OddLayers
open Subgroup
set_option autoImplicit false

variable {G : Type} [Group G] [Finite G]

theorem central_involution_below (hg : IsPGroup 2 G)
    (V : Subgroup G) [V.Normal] (hv : Not (V = Bot.bot)) :
    exists N : Subgroup G, And N.Normal (And (N <= V) (Nat.card N = 2)) := by
  letI : Group.IsNilpotent G := hg.isNilpotent
  let Z := Min.min V (center G)
  have hz : Nontrivial Z :=
    Z.nontrivial_iff_ne_bot.mpr (Group.IsNilpotent.inf_center_ne_bot_of_normal hv)
  have he := (hg.to_subgroup Z).nontrivial_iff_card.mp hz
  refine Exists.elim he ?_
  intro r hr
  have hd : Dvd.dvd (2^1) (Nat.card Z) := by
    rw [hr.2]
    exact pow_dvd_pow 2 hr.1
  have hn := Sylow.exists_subgroup_card_pow_prime_le_le Nat.prime_two
    (H := (Bot.bot : Subgroup G)) (by simp) hd bot_le
  refine Exists.elim hn ?_
  intro N hN
  have hv' : N <= V := le_trans hN.2.2 inf_le_left
  have hc : N <= center G := le_trans hN.2.2 inf_le_right
  exact Exists.intro N (And.intro (normal_of_le_center hc) (And.intro hv' (by simpa using hN.1)))

theorem project_index_lower (H N : Subgroup G) [N.Normal]
    (hc : Nat.card N = 2) :
    H.index <= (H.map (QuotientGroup.mk' N)).index * 2 := by
  let f := QuotientGroup.mk' N
  have hm : Nat.card (H.map f) <= Nat.card H :=
    Nat.le_of_dvd Nat.card_pos (H.card_map_dvd f)
  have hq := N.card_eq_card_quotient_mul_card_subgroup
  rw [hc] at hq
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Nat.card H from Nat.card_pos)
  rw [H.index_mul_card, hq]
  have ht := Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left (H.map f).index hm)
  rw [(H.map f).index_mul_card] at ht
  rw [Nat.mul_right_comm (H.map (QuotientGroup.mk' N)).index]
  exact ht

theorem dyadic_refinement (hg : IsPGroup 2 G)
    (H V : Subgroup G) [hV : V.Normal] (k : Nat)
    (lo : (Max.max H V).index <= 2^k) (hi : 2^k <= H.index) :
    exists W : Subgroup G, And W.Normal (And (W <= V) ((Max.max H W).index = 2^k)) := by
  induction hm : Nat.card G using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases eq : H.index = 2^k
    case pos =>
      exact Exists.intro Bot.bot (And.intro normal_bot (And.intro bot_le (by simpa using eq)))
    case neg =>
      have hv : Not (V = Bot.bot) := by
        intro he
        rw [he] at lo
        have : H.index <= 2^k := by simpa using lo
        exact eq (Nat.le_antisymm this hi)
      have gap : 2^k * 2 <= H.index := by
        refine Exists.elim (hg.index H) ?_
        intro t ht
        have hkt : k < t := by
          by_contra hf
          have hpow := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hf)
          exact eq (Nat.le_antisymm (ht.le.trans hpow) hi)
        rw [ht, (Nat.pow_succ 2 k).symm]
        exact Nat.pow_le_pow_right (by decide) hkt
      refine Exists.elim (central_involution_below hg V hv) ?_
      intro N hn
      letI : N.Normal := hn.1
      let f := QuotientGroup.mk' N
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
      have hker : f.ker <= V := by
        change (QuotientGroup.mk' N).ker <= V
        rw [QuotientGroup.ker_mk']
        exact hn.2.1
      have hq := N.card_eq_card_quotient_mul_card_subgroup
      rw [hn.2.2, hm] at hq
      have hpos : 0 < Nat.card (HasQuotient.Quotient G N) := Nat.card_pos
      have ht : Nat.card (HasQuotient.Quotient G N) < m := by omega
      have htop : 2^k <= (H.map f).index :=
        Nat.le_of_mul_le_mul_right (gap.trans (project_index_lower H N hn.2.2)) (by decide)
      have hbase : (Max.max (H.map f) (V.map f)).index <= 2^k := by
        have hmapped := (Max.max H V).index_map_eq hf (le_trans hker le_sup_right)
        rw [Subgroup.map_sup] at hmapped
        exact hmapped.le.trans lo
      letI : (V.map f).Normal := hV.map f hf
      have step := ih _ ht (hg.to_quotient N) (H.map f) (V.map f) hbase htop rfl
      refine Exists.elim step ?_
      intro U hu
      letI : U.Normal := hu.1
      have hw : U.comap f <= V := by
        have ht' := Subgroup.comap_mono (f := f) hu.2.1
        rw [Subgroup.comap_map_eq_self hker] at ht'
        exact ht'
      refine Exists.intro (U.comap f) (And.intro (normal_comap f) (And.intro hw ?_))
      have hl := (Max.max H (U.comap f)).index_map_eq hf
        (le_trans (ker_le_comap f U) le_sup_right)
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hf] at hl
      exact hl.symm.trans hu.2.2

#print axioms central_involution_below
#print axioms project_index_lower
#print axioms dyadic_refinement

end OddLayers
