import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1

/-!
# A squarefree difference from thirteen powers of two

Credit: @kimihiro64. The first-residue calculation and the
squarefree argument are adapted from @lettucrisp, #56640.
Each square contributes a periodic bit pattern by doubling.
A balanced union of both residue classes modulo six suffices,
since only primes above three need be considered. We mark all
such square multiples and allow extra bits beyond the block.
-/

namespace SquareBands

def tile (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let x := tile d k
    x ||| (x <<< (d <<< k))

def first (base d : Nat) : Nat :=
  (d / 2 + d - base % d) % d

def band (base w p : Nat) : Nat :=
  let d := p*p
  let j := first base d
  if j < w then
    if j+d < w then
      (tile d ((w/d).log2 + 1)) <<< j
    else 1 <<< j
  else 0

def strips (base w : Nat) : Nat → Nat → Nat
  | 0, i => band base w (6*i+5) ||| band base w (6*i+7)
  | k+1, i =>
    strips base w k (2*i) ||| strips base w k (2*i+1)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/56640
private theorem first_spec {base d j : Nat} (hd : 0 < d) (odd : d % 2 = 1)
    (divides : d ∣ 2 * (base + j) + 1) : j % d = first base d := by
  have remBound := Nat.mod_lt (base + j) hd
  have baseBound := Nat.mod_lt base hd
  have remDiv : d ∣ 2 * ((base + j) % d) + 1 := by
    have decomp := Nat.mod_add_div (base + j) d
    have h : d ∣ 2 * (d * ((base + j) / d)) := by
      rw [Nat.mul_left_comm]
      exact dvd_mul_right _ _
    have eq : (2 * (base + j) + 1) - 2 * (d * ((base + j) / d)) =
        2 * ((base + j) % d) + 1 := by omega
    rw [← eq]
    exact Nat.dvd_sub divides h
  obtain ⟨q, hq⟩ := remDiv
  have two : 2 * ((base + j) % d) + 1 < 2 * d := by omega
  have qpos : 0 < q := by by_contra! h; simp [show q = 0 by omega] at hq
  have qlt : q < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left d h
    omega
  have rem : (base + j) % d = d / 2 := by
    rw [show q = 1 by omega, Nat.mul_one] at hq
    omega
  have firstRem : (base + first base d) % d = d / 2 := by
    unfold first
    rw [Nat.add_mod_mod, ← Nat.mod_add_mod,
      show base % d + (d / 2 + d - base % d) = d / 2 + d by omega]
    simp [Nat.mod_eq_of_lt (show d / 2 < d by omega)]
  exact Nat.ModEq.add_left_cancel' base (show (base + j) % d = (base + first base d) % d by
    rw [rem, firstRem]) |>.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ hd))

theorem tile_hit (d k : Nat) {a : Nat} (ha : a < 2^k) :
    (tile d k).testBit (d*a) = true := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [tile]
  | succ k ih =>
    rw [tile, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : a < 2^k
    · exact Or.inl (ih h)
    right
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, Nat.shiftLeft_eq]
    refine ⟨decide_eq_true (Nat.mul_le_mul_left _ (Nat.le_of_not_gt h)), ?_⟩
    rw [← Nat.mul_sub]
    apply ih
    rw [pow_succ] at ha
    omega

theorem band_hit {base w p j : Nat} (odd : Odd p) (hj : j < w)
    (h : p ^ 2 ∣ 2 * (base + j) + 1) : (band base w p).testBit j = true := by
  let d := p*p
  have hd : 0 < d := Nat.mul_pos (by obtain ⟨k,hk⟩ := odd; omega)
    (by obtain ⟨k,hk⟩ := odd; omega)
  have hd' : d % 2 = 1 := by
    simp [d, Nat.mul_mod, Nat.odd_iff.mp odd]
  have rem : j % d = first base d :=
    first_spec hd hd' (by simpa only [d, pow_two] using h)
  have eq := Nat.mod_add_div j d
  rw [rem] at eq
  change (if first base d < w then
      if first base d + d < w then
        (tile d ((w/d).log2 + 1)) <<< first base d
      else 1 <<< first base d
    else 0).testBit j = true
  rw [if_pos (by omega : first base d < w)]
  by_cases more : first base d + d < w
  · rw [if_pos more, Nat.testBit_shiftLeft, Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega), ?_⟩
    rw [show j - first base d = d * (j/d) by omega]
    exact tile_hit d _ (lt_of_le_of_lt (Nat.div_le_div_right hj.le) Nat.lt_log2_self)
  · have hzero : j / d = 0 := by
      by_cases hn : 1 ≤ j / d
      · have hb := Nat.mul_le_mul_left d hn
        omega
      exact Nat.eq_zero_of_not_pos hn
    rw [hzero, Nat.mul_zero, Nat.add_zero] at eq
    rw [if_neg more, eq, Nat.testBit_shiftLeft]
    simp

theorem strips_hit {base w p j a : Nat} (k i : Nat)
    (lo : i * 2^k ≤ a) (hi : a < (i+1)*2^k)
    (res : p = 6*a + 5 ∨ p = 6*a + 7) (h : (band base w p).testBit j = true) :
    (strips base w k i).testBit j = true := by
  induction k generalizing i with
  | zero =>
    have e : i = a := by omega
    subst i
    rw [strips, Nat.testBit_or, Bool.or_eq_true]
    rcases res with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h
  | succ k ih =>
    rw [strips, Nat.testBit_or, Bool.or_eq_true]
    by_cases mid : a < (2*i+1)*2^k
    · left
      refine ih (2*i) ?_ mid
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lo
    · right
      refine ih (2*i+1) (by omega) ?_
      rw [show 2*i+1+1 = 2*(i+1) by omega]
      simpa only [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hi

theorem sieve_hit {base w p j : Nat} (hp : Nat.Prime p) (h3 : 3 < p)
    (hmax : p < 49152) (hj : j < w) (h : p ^ 2 ∣ 2 * (base + j) + 1) :
    (strips base w 13 0).testBit j = true := by
  have odd := hp.odd_of_ne_two (by omega)
  have nd : ¬ 3 ∣ p := by
    intro hdiv
    rcases (Nat.dvd_prime hp).mp hdiv with h1 | h2 <;> omega
  have hh := band_hit odd hj h
  obtain ⟨b, hb⟩ := odd
  have h6 : p % 6 ≠ 3 := by
    intro he
    apply nd
    exact ⟨2*(p/6)+1, by omega⟩
  have cases6 : p % 6 = 5 ∨ p % 6 = 1 := by omega
  rcases cases6 with hl | hr
  · exact strips_hit (a:=p/6) 13 0 (by omega) (by omega) (Or.inl (by omega)) hh
  · exact strips_hit (a:=p/6-1) 13 0 (by omega) (by omega) (Or.inr (by omega)) hh

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/56640
private def shift (i : Nat) : Nat := 4096 - 2 ^ i

private def intersect (width mask : Nat) : Nat :=
  (List.range 13).foldl (fun m i => m &&& (mask >>> shift i)) ((1 <<< width) - 1)

private theorem intersect_cover {width mask j : Nat} (hj : j < width)
    (hits : ∀ i : Fin 13, mask.testBit (j + shift i.val) = true) :
    (intersect width mask).testBit j = true := by
  have keep (l : List Nat) (acc : Nat) (ok : acc.testBit j = true)
      (bounded : ∀ k ∈ l, k < 13) :
      (l.foldl (fun m k => m &&& (mask >>> shift k)) acc).testBit j = true := by
    induction l generalizing acc with
    | nil => exact ok
    | cons k ks ih =>
      apply ih
      · simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
        exact ⟨ok, by simpa only [Nat.add_comm] using hits ⟨k, bounded k (by simp)⟩⟩
      · exact fun k hk => bounded k (by simp [hk])
  apply keep
  · simp [Nat.shiftLeft_eq, hj]
  · exact fun k hk => List.mem_range.mp hk

def origin (q b : Nat) : Nat :=
  q * 524288 + b * 1396736 - 4096

def reject (q b : Nat) : Nat :=
  intersect 1396736 (strips (origin q b) (1396736 + 4096) 13 0)

-- The reduction from failed squarefreeness to prime square divisors
-- follows @lettucrisp, with all thirteen shifts and larger blocks.
theorem segment (q : Nat) (qlo : 1025 ≤ q) (qhi : q ≤ 1707)
    (ok : ∀ b : Fin 128, reject q b.val = 0)
    (n : Nat) (odd : Odd n) (lo : q * 2 ^ 20 ≤ n)
    (hi : n < (q + 341) * 2 ^ 20) (three : 3 ∣ n) :
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1)) := by
  by_contra! absent
  have divisors (i : Fin 13) :
      ∃ p : Nat, p.Prime ∧ 3 < p ∧ p ^ 2 ∣ n - 2 ^ (i.val + 1) := by
    have h := absent i
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, prime, divides⟩ := h
    have divides : p ^ 2 ∣ n - 2 ^ (i.val + 1) := by simpa only [pow_two] using divides
    have small : (2 : Nat) ^ (i.val + 1) ≤ 8192 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val + 1 ≤ 13 by omega)).trans (by decide)
    have restore : n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) = n := Nat.sub_add_cancel (by omega)
    have pd : p ∣ n - 2 ^ (i.val + 1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans divides
    have above : 3 < p := by
      have two := prime.two_le
      by_contra! below
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
      · have dn : 2 ∣ n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) :=
          Nat.dvd_add pd (dvd_pow_self 2 (Nat.succ_ne_zero i.val))
        rw [restore] at dn
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dn)
      · have dt := (Nat.dvd_add_iff_right pd).mpr (restore.symm ▸ three)
        exact (by decide : ¬ (3 : Nat) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dt)
    exact ⟨p, prime, above, divides⟩
  let b := (n/2 - q*524288) / 1396736
  let j := n/2 - q*524288 - b*1396736
  have dec := Nat.mod_add_div (n/2 - q*524288) 1396736
  have hj : j < 1396736 := by dsimp [j, b]; omega
  have hb : b < 128 := by dsimp [b]; omega
  have val : n = 2 * (q*524288 + b*1396736 + j) + 1 := by
    obtain ⟨k,hk⟩ := odd
    dsimp [j,b]
    omega
  have hits (i : Fin 13) :
      (strips (origin q b) (1396736 + 4096) 13 0).testBit (j + shift i.val) = true := by
    obtain ⟨p,prime,minp,divides⟩ := divisors i
    have small : (2 : Nat)^i.val ≤ 4096 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val ≤ 12 by omega)).trans (by decide)
    have m : 2 ^ (i.val + 1) ≤ 8192 := by rw [pow_succ]; omega
    have big : p < 49152 := by
      have sq := Nat.le_of_dvd (show 0 < n - 2 ^ (i.val + 1) by omega) divides
      by_contra! hn
      have upper : n < 2147483648 :=
        lt_of_lt_of_le hi (Nat.mul_le_mul_right (2^20) (Nat.add_le_add_right qhi 341))
      have hs : 2147483648 ≤ p ^ 2 :=
        (by decide : 2147483648 ≤ (49152 : Nat)^2).trans (Nat.pow_le_pow_left hn 2)
      exact Nat.not_le_of_gt upper (hs.trans (sq.trans (Nat.sub_le _ _)))
    have eq : 2 * (origin q b + (j + shift i.val)) + 1 = n - 2 ^ (i.val+1) := by
      unfold origin shift
      rw [pow_succ]
      omega
    have fits : j + shift i.val < 1396736 + 4096 :=
      Nat.add_lt_add_of_lt_of_le hj (Nat.sub_le _ _)
    exact sieve_hit prime minp big fits (eq.symm ▸ divides)
  have hit := intersect_cover hj hits
  have h0 : reject q b = 0 := ok ⟨b,hb⟩
  change (reject q b).testBit j = true at hit
  simp [h0] at hit

end SquareBands

open SquareBands

/-- Keeping each check in a separate data declaration limits concurrent kernel memory. -/
structure RowCheck (p : Prop) : Type where
  proof : p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_0 : RowCheck (reject 1025 0 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_1 : RowCheck (reject 1025 1 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_2 : RowCheck (reject 1025 2 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_3 : RowCheck (reject 1025 3 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_4 : RowCheck (reject 1025 4 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_5 : RowCheck (reject 1025 5 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_6 : RowCheck (reject 1025 6 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_7 : RowCheck (reject 1025 7 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_8 : RowCheck (reject 1025 8 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_9 : RowCheck (reject 1025 9 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_10 : RowCheck (reject 1025 10 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_11 : RowCheck (reject 1025 11 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_12 : RowCheck (reject 1025 12 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_13 : RowCheck (reject 1025 13 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_14 : RowCheck (reject 1025 14 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_15 : RowCheck (reject 1025 15 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_16 : RowCheck (reject 1025 16 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_17 : RowCheck (reject 1025 17 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_18 : RowCheck (reject 1025 18 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_19 : RowCheck (reject 1025 19 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_20 : RowCheck (reject 1025 20 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_21 : RowCheck (reject 1025 21 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_22 : RowCheck (reject 1025 22 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_23 : RowCheck (reject 1025 23 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_24 : RowCheck (reject 1025 24 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_25 : RowCheck (reject 1025 25 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_26 : RowCheck (reject 1025 26 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_27 : RowCheck (reject 1025 27 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_28 : RowCheck (reject 1025 28 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_29 : RowCheck (reject 1025 29 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_30 : RowCheck (reject 1025 30 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_31 : RowCheck (reject 1025 31 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_32 : RowCheck (reject 1025 32 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_33 : RowCheck (reject 1025 33 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_34 : RowCheck (reject 1025 34 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_35 : RowCheck (reject 1025 35 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_36 : RowCheck (reject 1025 36 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_37 : RowCheck (reject 1025 37 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_38 : RowCheck (reject 1025 38 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_39 : RowCheck (reject 1025 39 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_40 : RowCheck (reject 1025 40 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_41 : RowCheck (reject 1025 41 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_42 : RowCheck (reject 1025 42 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_43 : RowCheck (reject 1025 43 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_44 : RowCheck (reject 1025 44 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_45 : RowCheck (reject 1025 45 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_46 : RowCheck (reject 1025 46 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_47 : RowCheck (reject 1025 47 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_48 : RowCheck (reject 1025 48 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_49 : RowCheck (reject 1025 49 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_50 : RowCheck (reject 1025 50 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_51 : RowCheck (reject 1025 51 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_52 : RowCheck (reject 1025 52 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_53 : RowCheck (reject 1025 53 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_54 : RowCheck (reject 1025 54 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_55 : RowCheck (reject 1025 55 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_56 : RowCheck (reject 1025 56 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_57 : RowCheck (reject 1025 57 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_58 : RowCheck (reject 1025 58 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_59 : RowCheck (reject 1025 59 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_60 : RowCheck (reject 1025 60 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_61 : RowCheck (reject 1025 61 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_62 : RowCheck (reject 1025 62 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_63 : RowCheck (reject 1025 63 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_64 : RowCheck (reject 1025 64 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_65 : RowCheck (reject 1025 65 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_66 : RowCheck (reject 1025 66 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_67 : RowCheck (reject 1025 67 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_68 : RowCheck (reject 1025 68 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_69 : RowCheck (reject 1025 69 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_70 : RowCheck (reject 1025 70 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_71 : RowCheck (reject 1025 71 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_72 : RowCheck (reject 1025 72 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_73 : RowCheck (reject 1025 73 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_74 : RowCheck (reject 1025 74 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_75 : RowCheck (reject 1025 75 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_76 : RowCheck (reject 1025 76 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_77 : RowCheck (reject 1025 77 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_78 : RowCheck (reject 1025 78 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_79 : RowCheck (reject 1025 79 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_80 : RowCheck (reject 1025 80 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_81 : RowCheck (reject 1025 81 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_82 : RowCheck (reject 1025 82 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_83 : RowCheck (reject 1025 83 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_84 : RowCheck (reject 1025 84 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_85 : RowCheck (reject 1025 85 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_86 : RowCheck (reject 1025 86 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_87 : RowCheck (reject 1025 87 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_88 : RowCheck (reject 1025 88 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_89 : RowCheck (reject 1025 89 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_90 : RowCheck (reject 1025 90 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_91 : RowCheck (reject 1025 91 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_92 : RowCheck (reject 1025 92 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_93 : RowCheck (reject 1025 93 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_94 : RowCheck (reject 1025 94 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_95 : RowCheck (reject 1025 95 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_96 : RowCheck (reject 1025 96 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_97 : RowCheck (reject 1025 97 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_98 : RowCheck (reject 1025 98 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_99 : RowCheck (reject 1025 99 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_100 : RowCheck (reject 1025 100 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_101 : RowCheck (reject 1025 101 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_102 : RowCheck (reject 1025 102 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_103 : RowCheck (reject 1025 103 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_104 : RowCheck (reject 1025 104 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_105 : RowCheck (reject 1025 105 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_106 : RowCheck (reject 1025 106 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_107 : RowCheck (reject 1025 107 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_108 : RowCheck (reject 1025 108 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_109 : RowCheck (reject 1025 109 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_110 : RowCheck (reject 1025 110 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_111 : RowCheck (reject 1025 111 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_112 : RowCheck (reject 1025 112 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_113 : RowCheck (reject 1025 113 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_114 : RowCheck (reject 1025 114 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_115 : RowCheck (reject 1025 115 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_116 : RowCheck (reject 1025 116 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_117 : RowCheck (reject 1025 117 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_118 : RowCheck (reject 1025 118 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_119 : RowCheck (reject 1025 119 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_120 : RowCheck (reject 1025 120 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_121 : RowCheck (reject 1025 121 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_122 : RowCheck (reject 1025 122 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_123 : RowCheck (reject 1025 123 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_124 : RowCheck (reject 1025 124 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_125 : RowCheck (reject 1025 125 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_126 : RowCheck (reject 1025 126 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def row_127 : RowCheck (reject 1025 127 = 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine segment 1025 (by decide) (by decide) ?_
  intro b
  fin_cases b
  · exact row_0.proof
  · exact row_1.proof
  · exact row_2.proof
  · exact row_3.proof
  · exact row_4.proof
  · exact row_5.proof
  · exact row_6.proof
  · exact row_7.proof
  · exact row_8.proof
  · exact row_9.proof
  · exact row_10.proof
  · exact row_11.proof
  · exact row_12.proof
  · exact row_13.proof
  · exact row_14.proof
  · exact row_15.proof
  · exact row_16.proof
  · exact row_17.proof
  · exact row_18.proof
  · exact row_19.proof
  · exact row_20.proof
  · exact row_21.proof
  · exact row_22.proof
  · exact row_23.proof
  · exact row_24.proof
  · exact row_25.proof
  · exact row_26.proof
  · exact row_27.proof
  · exact row_28.proof
  · exact row_29.proof
  · exact row_30.proof
  · exact row_31.proof
  · exact row_32.proof
  · exact row_33.proof
  · exact row_34.proof
  · exact row_35.proof
  · exact row_36.proof
  · exact row_37.proof
  · exact row_38.proof
  · exact row_39.proof
  · exact row_40.proof
  · exact row_41.proof
  · exact row_42.proof
  · exact row_43.proof
  · exact row_44.proof
  · exact row_45.proof
  · exact row_46.proof
  · exact row_47.proof
  · exact row_48.proof
  · exact row_49.proof
  · exact row_50.proof
  · exact row_51.proof
  · exact row_52.proof
  · exact row_53.proof
  · exact row_54.proof
  · exact row_55.proof
  · exact row_56.proof
  · exact row_57.proof
  · exact row_58.proof
  · exact row_59.proof
  · exact row_60.proof
  · exact row_61.proof
  · exact row_62.proof
  · exact row_63.proof
  · exact row_64.proof
  · exact row_65.proof
  · exact row_66.proof
  · exact row_67.proof
  · exact row_68.proof
  · exact row_69.proof
  · exact row_70.proof
  · exact row_71.proof
  · exact row_72.proof
  · exact row_73.proof
  · exact row_74.proof
  · exact row_75.proof
  · exact row_76.proof
  · exact row_77.proof
  · exact row_78.proof
  · exact row_79.proof
  · exact row_80.proof
  · exact row_81.proof
  · exact row_82.proof
  · exact row_83.proof
  · exact row_84.proof
  · exact row_85.proof
  · exact row_86.proof
  · exact row_87.proof
  · exact row_88.proof
  · exact row_89.proof
  · exact row_90.proof
  · exact row_91.proof
  · exact row_92.proof
  · exact row_93.proof
  · exact row_94.proof
  · exact row_95.proof
  · exact row_96.proof
  · exact row_97.proof
  · exact row_98.proof
  · exact row_99.proof
  · exact row_100.proof
  · exact row_101.proof
  · exact row_102.proof
  · exact row_103.proof
  · exact row_104.proof
  · exact row_105.proof
  · exact row_106.proof
  · exact row_107.proof
  · exact row_108.proof
  · exact row_109.proof
  · exact row_110.proof
  · exact row_111.proof
  · exact row_112.proof
  · exact row_113.proof
  · exact row_114.proof
  · exact row_115.proof
  · exact row_116.proof
  · exact row_117.proof
  · exact row_118.proof
  · exact row_119.proof
  · exact row_120.proof
  · exact row_121.proof
  · exact row_122.proof
  · exact row_123.proof
  · exact row_124.proof
  · exact row_125.proof
  · exact row_126.proof
  · exact row_127.proof
