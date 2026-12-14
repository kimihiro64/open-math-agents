import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1

/-!
# A squarefree difference from thirteen powers of two

Credit: @kimihiro64. The first-residue calculation and the
squarefree argument are adapted from @lettucrisp, #56640.
Each square contributes a periodic bit pattern by doubling.
The mask for multiples of nine is added separately to the
balanced union for primes above three. This covers every odd
input, with or without divisibility by three. The block
construction builds on our PR #293910, without importing it.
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
  q * 2097152 + b * 2097152 - 4096

def allSquares (base w : Nat) : Nat :=
  band base w 3 ||| strips base w 13 0

def reject (q b : Nat) : Nat :=
  intersect 2097152 (allSquares (origin q b) (2097152 + 4096))

theorem segment (q len : Nat) (qlo : 4 ≤ q) (qhi : q + len ≤ 512)
    (ok : ∀ b : Fin len, reject q b.val = 0)
    (n : Nat) (odd : Odd n) (lo : q * 2 ^ 22 ≤ n)
    (hi : n < (q + len) * 2 ^ 22) :
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1)) := by
  by_contra! absent
  have divisors (i : Fin 13) :
      ∃ p : Nat, p.Prime ∧ 2 < p ∧ p ^ 2 ∣ n - 2 ^ (i.val + 1) := by
    have h := absent i
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p, prime, divides⟩ := h
    have divides : p ^ 2 ∣ n - 2 ^ (i.val + 1) := by simpa only [pow_two] using divides
    have small : (2 : Nat) ^ (i.val + 1) ≤ 8192 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val + 1 ≤ 13 by omega)).trans (by decide)
    have restore : n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) = n := Nat.sub_add_cancel (by omega)
    have pd : p ∣ n - 2 ^ (i.val + 1) := (dvd_pow_self p (by decide : 2 ≠ 0)).trans divides
    have above : 2 < p := by
      by_contra! below
      have two := prime.two_le
      have htwo : p = 2 := by omega
      subst p
      have dn : 2 ∣ n - 2 ^ (i.val + 1) + 2 ^ (i.val + 1) :=
        Nat.dvd_add pd (dvd_pow_self 2 (Nat.succ_ne_zero i.val))
      rw [restore] at dn
      exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dn)
    exact ⟨p, prime, above, divides⟩
  let b := (n/2 - q*2097152) / 2097152
  let j := n/2 - q*2097152 - b*2097152
  have dec := Nat.mod_add_div (n/2 - q*2097152) 2097152
  have hj : j < 2097152 := by dsimp [j, b]; omega
  have hb : b < len := by dsimp [b]; omega
  have val : n = 2 * (q*2097152 + b*2097152 + j) + 1 := by
    obtain ⟨k,hk⟩ := odd
    dsimp [j,b]
    omega
  have hits (i : Fin 13) :
      (allSquares (origin q b) (2097152 + 4096)).testBit (j + shift i.val) = true := by
    obtain ⟨p,prime,minp,divides⟩ := divisors i
    have small : (2 : Nat)^i.val ≤ 4096 :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show i.val ≤ 12 by omega)).trans (by decide)
    have m : 2 ^ (i.val + 1) ≤ 8192 := by rw [pow_succ]; omega
    have big : p < 49152 := by
      have sq := Nat.le_of_dvd (show 0 < n - 2 ^ (i.val + 1) by omega) divides
      by_contra! hn
      have upper : n < 2147483648 :=
        lt_of_lt_of_le hi (Nat.mul_le_mul_right (2^22) qhi)
      have hs : 2147483648 ≤ p ^ 2 :=
        (by decide : 2147483648 ≤ (49152 : Nat)^2).trans (Nat.pow_le_pow_left hn 2)
      exact Nat.not_le_of_gt upper (hs.trans (sq.trans (Nat.sub_le _ _)))
    have eq : 2 * (origin q b + (j + shift i.val)) + 1 = n - 2 ^ (i.val+1) := by
      unfold origin shift
      rw [pow_succ]
      omega
    have fits : j + shift i.val < 2097152 + 4096 :=
      Nat.add_lt_add_of_lt_of_le hj (Nat.sub_le _ _)
    have hdiv : p ^ 2 ∣ 2 * (origin q b + (j + shift i.val)) + 1 := eq.symm ▸ divides
    rw [allSquares, Nat.testBit_or, Bool.or_eq_true]
    by_cases p3 : p = 3
    · subst p
      exact Or.inl (band_hit (by decide : Odd 3) fits hdiv)
    exact Or.inr (sieve_hit prime (by omega) big fits hdiv)
  have hit := intersect_cover hj hits
  have h0 : reject q b = 0 := ok ⟨b,hb⟩
  change (reject q b).testBit j = true at hit
  simp [h0] at hit

end SquareBands

open SquareBands

/-- Keep the checks in data declarations to limit concurrent kernel memory. -/
structure RowCheck (p : Prop) : Type where
  proof : p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_0 : RowCheck (reject 172 0 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_1 : RowCheck (reject 172 1 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_2 : RowCheck (reject 172 2 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_3 : RowCheck (reject 172 3 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_4 : RowCheck (reject 172 4 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_5 : RowCheck (reject 172 5 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_6 : RowCheck (reject 172 6 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_7 : RowCheck (reject 172 7 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_8 : RowCheck (reject 172 8 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_9 : RowCheck (reject 172 9 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_10 : RowCheck (reject 172 10 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_11 : RowCheck (reject 172 11 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_12 : RowCheck (reject 172 12 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_13 : RowCheck (reject 172 13 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_14 : RowCheck (reject 172 14 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_15 : RowCheck (reject 172 15 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_16 : RowCheck (reject 172 16 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_17 : RowCheck (reject 172 17 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_18 : RowCheck (reject 172 18 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_19 : RowCheck (reject 172 19 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_20 : RowCheck (reject 172 20 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_21 : RowCheck (reject 172 21 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_22 : RowCheck (reject 172 22 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_23 : RowCheck (reject 172 23 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_24 : RowCheck (reject 172 24 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_25 : RowCheck (reject 172 25 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_26 : RowCheck (reject 172 26 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_27 : RowCheck (reject 172 27 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_28 : RowCheck (reject 172 28 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_29 : RowCheck (reject 172 29 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_30 : RowCheck (reject 172 30 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_31 : RowCheck (reject 172 31 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_32 : RowCheck (reject 172 32 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_33 : RowCheck (reject 172 33 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_34 : RowCheck (reject 172 34 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_35 : RowCheck (reject 172 35 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_36 : RowCheck (reject 172 36 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_37 : RowCheck (reject 172 37 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_38 : RowCheck (reject 172 38 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_39 : RowCheck (reject 172 39 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_40 : RowCheck (reject 172 40 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_41 : RowCheck (reject 172 41 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_42 : RowCheck (reject 172 42 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_43 : RowCheck (reject 172 43 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_44 : RowCheck (reject 172 44 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_45 : RowCheck (reject 172 45 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_46 : RowCheck (reject 172 46 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_47 : RowCheck (reject 172 47 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_48 : RowCheck (reject 172 48 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_49 : RowCheck (reject 172 49 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_50 : RowCheck (reject 172 50 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_51 : RowCheck (reject 172 51 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_52 : RowCheck (reject 172 52 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_53 : RowCheck (reject 172 53 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_54 : RowCheck (reject 172 54 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_55 : RowCheck (reject 172 55 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_56 : RowCheck (reject 172 56 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_57 : RowCheck (reject 172 57 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_58 : RowCheck (reject 172 58 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_59 : RowCheck (reject 172 59 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_60 : RowCheck (reject 172 60 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_61 : RowCheck (reject 172 61 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_62 : RowCheck (reject 172 62 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_63 : RowCheck (reject 172 63 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_64 : RowCheck (reject 172 64 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_65 : RowCheck (reject 172 65 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_66 : RowCheck (reject 172 66 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_67 : RowCheck (reject 172 67 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_68 : RowCheck (reject 172 68 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_69 : RowCheck (reject 172 69 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_70 : RowCheck (reject 172 70 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_71 : RowCheck (reject 172 71 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_72 : RowCheck (reject 172 72 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_73 : RowCheck (reject 172 73 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_74 : RowCheck (reject 172 74 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_75 : RowCheck (reject 172 75 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_76 : RowCheck (reject 172 76 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_77 : RowCheck (reject 172 77 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_78 : RowCheck (reject 172 78 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_79 : RowCheck (reject 172 79 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_80 : RowCheck (reject 172 80 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_81 : RowCheck (reject 172 81 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_82 : RowCheck (reject 172 82 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_83 : RowCheck (reject 172 83 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_84 : RowCheck (reject 172 84 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_85 : RowCheck (reject 172 85 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_86 : RowCheck (reject 172 86 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_87 : RowCheck (reject 172 87 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_88 : RowCheck (reject 172 88 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_89 : RowCheck (reject 172 89 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_90 : RowCheck (reject 172 90 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_91 : RowCheck (reject 172 91 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_92 : RowCheck (reject 172 92 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_93 : RowCheck (reject 172 93 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_94 : RowCheck (reject 172 94 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_95 : RowCheck (reject 172 95 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_96 : RowCheck (reject 172 96 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_97 : RowCheck (reject 172 97 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_98 : RowCheck (reject 172 98 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_99 : RowCheck (reject 172 99 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_100 : RowCheck (reject 172 100 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_101 : RowCheck (reject 172 101 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_102 : RowCheck (reject 172 102 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_103 : RowCheck (reject 172 103 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_104 : RowCheck (reject 172 104 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_105 : RowCheck (reject 172 105 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_106 : RowCheck (reject 172 106 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_107 : RowCheck (reject 172 107 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_108 : RowCheck (reject 172 108 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_109 : RowCheck (reject 172 109 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_110 : RowCheck (reject 172 110 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_111 : RowCheck (reject 172 111 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_112 : RowCheck (reject 172 112 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_113 : RowCheck (reject 172 113 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_114 : RowCheck (reject 172 114 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_115 : RowCheck (reject 172 115 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_116 : RowCheck (reject 172 116 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_117 : RowCheck (reject 172 117 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_118 : RowCheck (reject 172 118 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_119 : RowCheck (reject 172 119 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_120 : RowCheck (reject 172 120 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_121 : RowCheck (reject 172 121 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_122 : RowCheck (reject 172 122 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_123 : RowCheck (reject 172 123 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_124 : RowCheck (reject 172 124 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_125 : RowCheck (reject 172 125 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_126 : RowCheck (reject 172 126 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_127 : RowCheck (reject 172 127 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_128 : RowCheck (reject 172 128 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_129 : RowCheck (reject 172 129 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_130 : RowCheck (reject 172 130 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_131 : RowCheck (reject 172 131 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_132 : RowCheck (reject 172 132 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_133 : RowCheck (reject 172 133 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_134 : RowCheck (reject 172 134 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_135 : RowCheck (reject 172 135 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_136 : RowCheck (reject 172 136 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_137 : RowCheck (reject 172 137 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_138 : RowCheck (reject 172 138 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_139 : RowCheck (reject 172 139 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_140 : RowCheck (reject 172 140 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_141 : RowCheck (reject 172 141 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_142 : RowCheck (reject 172 142 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_143 : RowCheck (reject 172 143 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_144 : RowCheck (reject 172 144 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_145 : RowCheck (reject 172 145 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_146 : RowCheck (reject 172 146 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_147 : RowCheck (reject 172 147 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_148 : RowCheck (reject 172 148 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_149 : RowCheck (reject 172 149 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_150 : RowCheck (reject 172 150 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_151 : RowCheck (reject 172 151 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_152 : RowCheck (reject 172 152 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_153 : RowCheck (reject 172 153 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_154 : RowCheck (reject 172 154 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_155 : RowCheck (reject 172 155 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_156 : RowCheck (reject 172 156 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_157 : RowCheck (reject 172 157 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_158 : RowCheck (reject 172 158 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_159 : RowCheck (reject 172 159 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_160 : RowCheck (reject 172 160 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_161 : RowCheck (reject 172 161 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_162 : RowCheck (reject 172 162 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_163 : RowCheck (reject 172 163 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_164 : RowCheck (reject 172 164 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_165 : RowCheck (reject 172 165 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_166 : RowCheck (reject 172 166 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_167 : RowCheck (reject 172 167 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_168 : RowCheck (reject 172 168 = 0) := ⟨by decide +kernel⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private def block_169 : RowCheck (reject 172 169 = 0) := ⟨by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1.H2 := by
  refine segment 172 170 (by decide) (by decide) ?_
  intro b
  fin_cases b
  · exact block_0.proof
  · exact block_1.proof
  · exact block_2.proof
  · exact block_3.proof
  · exact block_4.proof
  · exact block_5.proof
  · exact block_6.proof
  · exact block_7.proof
  · exact block_8.proof
  · exact block_9.proof
  · exact block_10.proof
  · exact block_11.proof
  · exact block_12.proof
  · exact block_13.proof
  · exact block_14.proof
  · exact block_15.proof
  · exact block_16.proof
  · exact block_17.proof
  · exact block_18.proof
  · exact block_19.proof
  · exact block_20.proof
  · exact block_21.proof
  · exact block_22.proof
  · exact block_23.proof
  · exact block_24.proof
  · exact block_25.proof
  · exact block_26.proof
  · exact block_27.proof
  · exact block_28.proof
  · exact block_29.proof
  · exact block_30.proof
  · exact block_31.proof
  · exact block_32.proof
  · exact block_33.proof
  · exact block_34.proof
  · exact block_35.proof
  · exact block_36.proof
  · exact block_37.proof
  · exact block_38.proof
  · exact block_39.proof
  · exact block_40.proof
  · exact block_41.proof
  · exact block_42.proof
  · exact block_43.proof
  · exact block_44.proof
  · exact block_45.proof
  · exact block_46.proof
  · exact block_47.proof
  · exact block_48.proof
  · exact block_49.proof
  · exact block_50.proof
  · exact block_51.proof
  · exact block_52.proof
  · exact block_53.proof
  · exact block_54.proof
  · exact block_55.proof
  · exact block_56.proof
  · exact block_57.proof
  · exact block_58.proof
  · exact block_59.proof
  · exact block_60.proof
  · exact block_61.proof
  · exact block_62.proof
  · exact block_63.proof
  · exact block_64.proof
  · exact block_65.proof
  · exact block_66.proof
  · exact block_67.proof
  · exact block_68.proof
  · exact block_69.proof
  · exact block_70.proof
  · exact block_71.proof
  · exact block_72.proof
  · exact block_73.proof
  · exact block_74.proof
  · exact block_75.proof
  · exact block_76.proof
  · exact block_77.proof
  · exact block_78.proof
  · exact block_79.proof
  · exact block_80.proof
  · exact block_81.proof
  · exact block_82.proof
  · exact block_83.proof
  · exact block_84.proof
  · exact block_85.proof
  · exact block_86.proof
  · exact block_87.proof
  · exact block_88.proof
  · exact block_89.proof
  · exact block_90.proof
  · exact block_91.proof
  · exact block_92.proof
  · exact block_93.proof
  · exact block_94.proof
  · exact block_95.proof
  · exact block_96.proof
  · exact block_97.proof
  · exact block_98.proof
  · exact block_99.proof
  · exact block_100.proof
  · exact block_101.proof
  · exact block_102.proof
  · exact block_103.proof
  · exact block_104.proof
  · exact block_105.proof
  · exact block_106.proof
  · exact block_107.proof
  · exact block_108.proof
  · exact block_109.proof
  · exact block_110.proof
  · exact block_111.proof
  · exact block_112.proof
  · exact block_113.proof
  · exact block_114.proof
  · exact block_115.proof
  · exact block_116.proof
  · exact block_117.proof
  · exact block_118.proof
  · exact block_119.proof
  · exact block_120.proof
  · exact block_121.proof
  · exact block_122.proof
  · exact block_123.proof
  · exact block_124.proof
  · exact block_125.proof
  · exact block_126.proof
  · exact block_127.proof
  · exact block_128.proof
  · exact block_129.proof
  · exact block_130.proof
  · exact block_131.proof
  · exact block_132.proof
  · exact block_133.proof
  · exact block_134.proof
  · exact block_135.proof
  · exact block_136.proof
  · exact block_137.proof
  · exact block_138.proof
  · exact block_139.proof
  · exact block_140.proof
  · exact block_141.proof
  · exact block_142.proof
  · exact block_143.proof
  · exact block_144.proof
  · exact block_145.proof
  · exact block_146.proof
  · exact block_147.proof
  · exact block_148.proof
  · exact block_149.proof
  · exact block_150.proof
  · exact block_151.proof
  · exact block_152.proof
  · exact block_153.proof
  · exact block_154.proof
  · exact block_155.proof
  · exact block_156.proof
  · exact block_157.proof
  · exact block_158.proof
  · exact block_159.proof
  · exact block_160.proof
  · exact block_161.proof
  · exact block_162.proof
  · exact block_163.proof
  · exact block_164.proof
  · exact block_165.proof
  · exact block_166.proof
  · exact block_167.proof
  · exact block_168.proof
  · exact block_169.proof
