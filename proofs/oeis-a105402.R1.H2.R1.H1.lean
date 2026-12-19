import OMAReductions.R_oeis_a105402_R1_H2_R1

-- Pomerance, Advanced Problem 6036, Amer. Math. Monthly 85 (1978), p. 830.
-- See Pollack and Pomerance, Prime-Perfect Numbers, p. 2.
-- This proves the odd two-prime case by comparing the two geometric lengths.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a105402_closure

open Finset ArithmeticFunction

private def rep (x n : ℕ) : ℕ := ∑ i ∈ range n, x^i

private theorem rep_succ (x n : ℕ) : rep x (n+1) = rep x n + x^n :=
  sum_range_succ _ _

private theorem rep_ge {x : ℕ} (hx : 1 < x) (n : ℕ) : n ≤ rep x n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [rep_succ]
    have hh : 0 < x^n := pow_pos (by omega) _
    omega

private theorem rep_gt {x n : ℕ} (hx : 1 < x) (hn : 1 < n) : n < rep x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hpow : x ≤ x^m := by
    simpa using Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ m by omega)
  rw [rep_succ]
  have := rep_ge hx m
  omega

private theorem rep_lt_pow {x n : ℕ} (hx : 1 < x) : rep x n < x^n := by
  have hh : rep x n * (x-1) = x^n - 1 :=
    geom_sum_mul_of_one_le hx.le n
  have hle : rep x n ≤ rep x n * (x-1) := by
    simpa using Nat.mul_le_mul_left (rep x n) (show 1 ≤ x-1 by omega)
  have hpos : 0 < x^n := pow_pos (by omega) _
  omega

private theorem rep_block (x u v : ℕ) : rep x (u*v) = rep x u * rep (x^u) v := by
  induction v with
  | zero => simp [rep]
  | succ v ih =>
    rw [Nat.mul_succ, rep_succ, mul_add]
    have hh : rep x (u*v+u) = rep x (u*v) + x^(u*v)*rep x u := by
      unfold rep
      rw [sum_range_add]
      simp_rw [pow_add, ← mul_sum]
    rw [hh, ih, pow_mul, mul_comm ((x^u)^v) (rep x u)]

private theorem rep_mod_one {x q n : ℕ} (hx : (x : ZMod q) = 1) :
    rep x n ≡ n [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [rep, hx]

private theorem rep_mod_base (q n : ℕ) (hn : 0 < n) :
    (rep q n : ZMod q) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold rep
  rw [sum_range_succ']
  simp [pow_succ]

private theorem rep_output {x q n i : ℕ} (hx : 1 < x) (hq : q.Prime)
    (ho : Odd q) (hn : 1 < n) (h : rep x n = q^i) :
    n.Prime ∧ (x : ZMod q) ≠ 1 ∧ (x : ZMod q)^n = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hr := rep_gt hx hn
  have hg : rep x n * (x-1) = x^n-1 := geom_sum_mul_of_one_le hx.le n
  have hi : i ≠ 0 := by
    intro hi
    simp [hi] at h
    omega
  have hqdiv : q ∣ rep x n := h ▸ dvd_pow_self q hi
  have hnot : (x : ZMod q) ≠ 1 := by
    intro hx1
    have hdiv : q ∣ x-1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hx.le, hx1, Nat.cast_one, sub_self]
    have hnd : ¬ q ∣ x := by
      intro hh
      have z := (ZMod.natCast_eq_zero_iff _ _).mpr hh
      rw [hx1] at z
      exact one_ne_zero z
    have hv := padicValNat.pow_sub_pow ho hx hdiv hnd (show n ≠ 0 by omega)
    rw [one_pow, ← hg, padicValNat.mul (show rep x n ≠ 0 by omega)
      (show x-1 ≠ 0 by omega), h, padicValNat.prime_pow] at hv
    have hl : i = padicValNat q n := by omega
    have hd : q^i ∣ n := (padicValNat_dvd_iff_le (show n ≠ 0 by omega)).mpr hl.le
    have hle := Nat.le_of_dvd (show 0 < n by omega) hd
    omega
  have hpw : (x : ZMod q)^n = 1 := by
    have hh := congrArg (fun t : ℕ => (t : ZMod q)) hg
    have hxle : 1 ≤ x := hx.le
    have hpw : 1 ≤ x^n := by have := pow_pos (show 0 < x by omega) n; omega
    simpa [Nat.cast_mul, Nat.cast_sub hxle, Nat.cast_sub hpw,
      (ZMod.natCast_eq_zero_iff _ _).mpr hqdiv, sub_eq_zero] using hh.symm
  refine ⟨Nat.prime_def_lt'.mpr ⟨by omega, ?_⟩, hnot, hpw⟩
  intro u hu hun huv
  obtain ⟨v, rfl⟩ := huv
  have hv : 1 < v := by
    by_contra hh
    have hz : v = 0 ∨ v = 1 := by omega
    rcases hz with rfl | rfl <;> simp at hun
  have hxpow : 1 < x^u := by
    have h := Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ u by omega)
    simpa using lt_of_lt_of_le hx (show x ≤ x^u by simpa using h)
  have hb : rep x u * rep (x^u) v = q^i := (rep_block x u v).symm.trans h
  have q_of {w : ℕ} (hw : 1 < w) (hd : w ∣ q^i) : q ∣ w := by
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hd
    have hk0 : k ≠ 0 := by
      intro hh
      simp [hh] at hk
      omega
    rw [hk]
    exact dvd_pow_self q hk0
  have hqu : q ∣ rep x u :=
    q_of (lt_trans (by omega) (rep_gt hx (by omega))) (hb ▸ dvd_mul_right _ _)
  have hqv : q ∣ rep (x^u) v :=
    q_of (lt_trans hv (rep_gt hxpow hv)) (hb ▸ dvd_mul_left _ _)
  have cast_u : ((x^u : ℕ) : ZMod q) = 1 := by
    have hd : q ∣ x^u-1 := (geom_sum_mul_of_one_le hx.le u) ▸ hqu.mul_right (x-1)
    have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hpos : 1 ≤ x^u := by have := pow_pos (show 0 < x by omega) u; omega
    simpa [Nat.cast_sub hpos, sub_eq_zero] using hs
  have hq_dvd_v : q ∣ v :=
    Nat.modEq_zero_iff_dvd.mp ((rep_mod_one cast_u).symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hqv))
  have hq_dvd_len : q ∣ u*v := dvd_mul_of_dvd_right hq_dvd_v _
  obtain ⟨w, hw⟩ := hq_dvd_len
  have hbq : rep x q * rep (x^q) w = q^i := by
    rw [← rep_block, ← hw]
    exact h
  have hq_geo : q ∣ rep x q := q_of (lt_trans hq.one_lt (rep_gt hx hq.one_lt))
    (hbq ▸ dvd_mul_right _ _)
  have hq_exp : (x : ZMod q)^q = 1 := by
    have hs := congrArg (fun t : ℕ => (t : ZMod q)) (geom_sum_mul_of_one_le hx.le q)
    have hpos : 1 ≤ x^q := by have := pow_pos (show 0 < x by omega) q; omega
    simp only [Nat.cast_mul, Nat.cast_sub hx.le, Nat.cast_sub hpos, Nat.cast_one,
      Nat.cast_pow] at hs
    change (rep x q : ZMod q) * ((x : ZMod q)-1) = (x : ZMod q)^q-1 at hs
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq_geo, zero_mul] at hs
    exact sub_eq_zero.mp hs.symm
  exact hnot ((ZMod.pow_card (x : ZMod q)).symm.trans hq_exp)

private theorem prime_order_dvd {x q n j : ℕ} (hn : n.Prime)
    (h1 : (x : ZMod q) ≠ 1) (hnp : (x : ZMod q)^n = 1)
    (hjp : (x : ZMod q)^j = 1) : n ∣ j := by
  have hd := orderOf_dvd_of_pow_eq_one hnp
  have he := (Nat.dvd_prime hn).mp hd
  rcases he with he | he
  · exact (h1 (orderOf_eq_one_iff.mp he)).elim
  · rw [← he]
    exact orderOf_dvd_of_pow_eq_one hjp

end OMA.R_oeis_a105402_closure

open OMA.R_oeis_a105402_closure
open ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1.H1 := by
  intro p q a b i j hp hq hpq hop hoq ha hb h₁ h₂
  rw [sigma_one_apply_prime_pow hp] at h₁
  rw [sigma_one_apply_prime_pow hq] at h₂
  change rep p (2*a+1) = q^i at h₁
  change rep q (2*b+1) = p^j at h₂
  have A := rep_output hp.one_lt hq hoq (show 1 < 2*a+1 by omega) h₁
  have B := rep_output hq.one_lt hp hop (show 1 < 2*b+1 by omega) h₂
  have hpj : (p : ZMod q)^j = 1 := by
    rw [← Nat.cast_pow, ← h₂]
    exact rep_mod_base q _ (by omega)
  have hqi : (q : ZMod p)^i = 1 := by
    rw [← Nat.cast_pow, ← h₁]
    exact rep_mod_base p _ (by omega)
  have ha_dvd := prime_order_dvd A.1 A.2.1 A.2.2 hpj
  have hb_dvd := prime_order_dvd B.1 B.2.1 B.2.2 hqi
  have hj : 0 < j := by
    by_contra hh
    simp [show j=0 by omega] at h₂
    have := rep_gt hq.one_lt (show 1 < 2*b+1 by omega)
    omega
  have hi : 0 < i := by
    by_contra hh
    simp [show i=0 by omega] at h₁
    have := rep_gt hp.one_lt (show 1 < 2*a+1 by omega)
    omega
  have ap := Nat.pow_le_pow_right hp.pos (Nat.le_of_dvd hj ha_dvd)
  have bq := Nat.pow_le_pow_right hq.pos (Nat.le_of_dvd hi hb_dvd)
  have ar := rep_lt_pow (n := 2*a+1) hp.one_lt
  have br := rep_lt_pow (n := 2*b+1) hq.one_lt
  rw [h₁] at ar
  rw [h₂] at br
  exact (lt_irrefl _) (bq.trans_lt (ar.trans (ap.trans_lt br)))

