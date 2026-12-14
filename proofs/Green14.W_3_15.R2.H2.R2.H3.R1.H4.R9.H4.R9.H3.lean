import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

-- Credit: @kimihiro64
-- The 338-bit lane validator, adaptive picker and decoder are adapted from @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293649
-- Earlier propagation and prefix construction:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230059
-- Our previous two-case application: https://github.com/lefttosolve2/open-math-agents/pull/294084
/-!
# A 216-cell progression exclusion

Use all of the prescribed colours. A binary decision tree covers both
possible colours at every split. Its leaves are packed in parallel lanes.
In each lane we propagate the red and blue constraints until stable, with
fuel 216, then use at most two extra adaptive splits. Each surviving lane
must contain a colour clash. The kernel checks coverage, propagation and
every terminal test independently of the program that chose the splits.
-/

namespace Colour216

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def Bit (m i : Nat) : Prop := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]

@[simp] private lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]

private lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]

private lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

private lemma pow_dbl (n : Nat) : 2 ^ (338 * 2 ^ (n + 1)) = 2 ^ (338 * 2 ^ n) * 2 ^ (338 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]

private lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]

private lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]

private lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]

private lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]

private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1

@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)

private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]

private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 338 n))

private lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 338 n = 338 * 2 ^ n := by
  change 338 <<< n = 338 * 2 ^ n
  rw [Nat.shiftLeft_eq]

private lemma one_lt_338 : (1 : Nat) < 2 ^ 338 := by decide +kernel

private lemma pow_lt_338 : (2 : Nat) ^ 216 < 2 ^ 338 := by decide +kernel

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 338) : tiles n m < 2 ^ (338 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, Nat.pow_zero, Nat.mul_one]
    exact hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (338 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 338 * (2 ^ n * 2) = 338 * 2 ^ n + 338 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 338) (hj : j < 2 ^ n) (hx : x < 338) :
    Bit (tiles n m) (338 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 338 * j + x < 338 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 338 * 2 ^ n ≤ 338 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (338 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 338 * j + x - 338 * 2 ^ n = 338 * (j - 2 ^ n) + x by omega]
      exact ih hh

private lemma bit_xor {a b i} : Bit (Nat.xor a b) i ↔ (Bit a i ↔ ¬ Bit b i) := by
  change Bit (a ^^^ b) i ↔ _
  rcases ha : a.testBit i <;> rcases hb : b.testBit i <;> simp [Bit, ha, hb]

def AtBit (j m x : Nat) : Prop := Bit m (338 * j + x)

def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b

lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 338 → ¬ AtBit j m x

lemma low_lt_338 {N : Nat} (hN : N ≤ 216) : low N < 2 ^ 338 := by
  change (1 <<< N) - 1 < 2 ^ 338
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 216 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 216 < 2 ^ 338 := pow_lt_338
  omega

lemma masked_M (N g : Nat) (hN : N ≤ 216) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_338 hN) hj hhi).mp h)
  omega

lemma masked_and_M {N g m : Nat} (hN : N ≤ 216) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2

lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M

lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN

lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 216) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN

lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (338 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 216) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 120)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 338 * j + x - k = 338 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 338 * (j' + 1) + x - k = 338 * j' + (338 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (338 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let hi := Nat.shiftRight r d
  let lo := Nat.shiftLeft r d
  Nat.lor (Nat.lor (Nat.shiftRight (Nat.land r hi) d) (Nat.land lo hi))
    (Nat.shiftLeft (Nat.land r lo) d)

lemma force3Fast_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 108)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  unfold force3Fast at hh
  dsimp only at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨hx1, hpair⟩ := rawR_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b1, b2⟩ := bit_and.mp hpair
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx1 (by omega) hm b2
      rw [show x + d + d = x + 2 * d by omega] at hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc (fr _ hx1 b1) (fr _ hx2 br2))
    · obtain ⟨lo, hi⟩ := bit_and.mp h
      obtain ⟨hdx, b0⟩ := rawL_at hN hj hx (by omega) hm lo
      obtain ⟨hx2, b2⟩ := rawR_at hN hj hx (by omega) hm hi
      cases hc : c x with
      | false => rfl
      | true =>
        apply False.elim
        refine no3 (x - d) (by omega) (fr _ (by omega) b0) ?_ ?_
        · rwa [Nat.sub_add_cancel hdx]
        · rw [show x - d + 2 * d = x + d by omega]
          exact fr _ hx2 b2
  · obtain ⟨hdx, hpair⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b1, b0⟩ := bit_and.mp hpair
    obtain ⟨hdx2, br0⟩ := rawL_at hN hj (by omega) (by omega) hm b0
    cases hc : c x with
    | false => rfl
    | true =>
      apply False.elim
      refine no3 (x - d - d) (by omega) (fr _ (by omega) br0) ?_ ?_
      · rw [Nat.sub_add_cancel hdx2]
        exact fr _ (by omega) b1
      · rwa [show x - d - d + 2 * d = x by omega]

def Need (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∃ t < n, c (a + t * d) = true

def Run (N : Nat) (c : Nat → Bool) (j d n m : Nat) : Prop :=
  ∀ a, a < N → AtBit j m a → a + (n - 1) * d < N ∧ ∀ t < n, c (a + t * d) = false

lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

lemma run_join {N : Nat} (hN : N ≤ 216) {c j g d p q m1 m2}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hm2 : Masked N g m2)
    (h1 : Run N c j d p m1) (h2 : Run N c j d q m2) :
    Run N c j d (p + q) (Nat.land m1 (Nat.shiftRight m2 (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := rawR_at hN hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

lemma st15_need {N : Nat} (hN : N ≤ 216) {c j g d} (hj : j < 2 ^ g) (hn : ¬ Goal N c)
    (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (7 * d)
      (shR1 (tiles g (low N)) (7 * d) (tiles g (low N)))) := by
  intro a ha h
  obtain ⟨h7, b7⟩ := shR1_at hN hj ha (by omega) (masked_shR1 hN) h
  obtain ⟨h14, _⟩ := shR1_at hN hj h7 (by omega) (masked_M N g hN) b7
  have hbound : a + 14 * d < N := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

lemma need_or {N c j d n m1 m2} (h1 : Need N c j d n m1) (h2 : Need N c j d n m2) :
    Need N c j d n (Nat.lor m1 m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

lemma need_left1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (_hq : 0 < q) (hpd : p * d ≤ 120) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (Nat.shiftRight r (p * d))) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := rawR_at hN hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

lemma need_right1 {N : Nat} (hN : N ≤ 216) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 120) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL1_at hN hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

lemma force2_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (Nat.shiftRight b d)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := rawR_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

lemma force3_need_ok {N : Nat} (hN : N ≤ 216) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 120) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (Nat.shiftRight b d)) (Nat.shiftRight b (2 * d)))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (Nat.shiftRight b (2 * d)))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (Nat.shiftRight b d)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := rawR_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := rawR_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := rawR_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · have hc' : c (x - 2 * d + 2 * d) = true := by simpa using hct
      rwa [show x - 2 * d + 2 * d = x by omega] at hc'

def force15 (M d b : Nat) : Nat :=
  let d2 := Nat.mul 2 d
  let d4 := Nat.mul 4 d
  let d8 := Nat.mul 8 d
  let d7 := Nat.mul 7 d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let st15 := shR1 M d7 (shR1 M d7 M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 d8)
  let st7 := shL1 M d8 (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (shL1 M d4 (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 d4))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (Nat.shiftRight b d)) (Nat.shiftRight b d2))
              (shL1 M d (Nat.land (Nat.land st3 b) (Nat.shiftRight b d2))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (Nat.shiftRight b d)))
  Nat.lor f2 f3

lemma force15_sound {N : Nat} (hN : N ≤ 216) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b (2 * d))
  let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
  let b7 := Nat.land b4 (Nat.shiftRight b3 (4 * d))
  let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
  let st15 := shR1 M (7 * d) (shR1 M (7 * d) M)
  let st8 := Nat.land st15 (Nat.shiftRight b7 (8 * d))
  let st7 := shL1 M (8 * d) (Nat.land st15 b8)
  let st4 := Nat.lor
    (Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (shL1 M (4 * d) (Nat.land st8 b4)))
    (Nat.land st7 (Nat.shiftRight b3 (4 * d)))
  let st3 := shL1 M (4 * d) (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hmb7 : Masked N g b7 := masked_and_left hmb4
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have hm15 : Masked N g st15 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 :=
    need_left1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hmb7 h15 hr7
  have hm8 : Masked N g st8 := masked_and_left hm15
  have h7 : Need N c j d 7 st7 :=
    need_right1 hN (p := 8) (q := 7) hj (by decide) (by decide) (by omega) hm15 h15 hr8
  have hm7 : Masked N g st7 := masked_shL1 hN
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right1 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4))
    (need_left1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left hm8) (masked_shL1 hN)) (masked_and_left hm7)
  have h3 : Need N c j d 3 st3 :=
    need_right1 hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hm7 h7 hr4
  have hm3 : Masked N g st3 := masked_shL1 hN
  have h2 : Need N c j d 2 st2 := need_or
    (need_left1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right1 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) hm3 hmb h3 fb)

def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))

lemma gatherAcc_ok {N c b j n acc f} (hacc : Fact N c b j acc)
    (h : ∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) :
    Fact N c b j (gatherAcc f n acc) := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ n ih =>
    exact ih (fact_or hacc (h (n + 1) (by omega) (by omega))) (fun d hd hb => h d hd (by omega))

abbrev State := Nat × Nat
def Valid (N : Nat) (c : Nat → Bool) (j : Nat) (s : State) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

def ValidM (N : Nat) (c : Nat → Bool) (g j : Nat) (s : State) : Prop :=
  Valid N c j s ∧ Masked N g s.1 ∧ Masked N g s.2

def step (M : Nat) (s : State) : State :=
  let b1 := gatherAcc (fun d => force3Fast d s.1) 107 s.2
  let b := Nat.land b1 M
  let r1 := gatherAcc (fun d => force15 M d b) 15 s.1
  (Nat.land r1 M, b)

lemma step_sound {N : Nat} (hN : N ≤ 216) {c j g s}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hs : ValidM N c g j s) :
    ValidM N c g j (step (tiles g (low N)) s) := by
  unfold step
  dsimp only
  have fb1 : Fact N c false j (gatherAcc (fun d => force3Fast d s.1) 107 s.2) :=
    gatherAcc_ok hs.1.2 (fun d hd hb => force3Fast_sound hN hj hn hd (by omega) hs.2.1 hs.1.1)
  have fb : Fact N c false j (Nat.land _ (tiles g (low N))) := fact_and_left fb1
  have fr : Fact N c true j
      (Nat.land (gatherAcc (fun d => force15 (tiles g (low N)) d _) 15 s.1) (tiles g (low N))) :=
    fact_and_left (gatherAcc_ok hs.1.1 (fun d hd hb => force15_sound hN hj hn hd hb (masked_and_M hN) fb))
  exact ⟨⟨fr, fb⟩, masked_and_M hN, masked_and_M hN⟩

def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s =>
    let s' := step M s
    match Nat.beq s'.1 s.1 with
    | true => s'
    | false => advance M n s'

lemma advance_sound {N : Nat} (hN : N ≤ 216) {c j g}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (n : Nat) (s : State)
    (hs : ValidM N c g j s) : ValidM N c g j (advance (tiles g (low N)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    unfold advance
    dsimp only
    have hs' := step_sound hN hj hn hs
    cases Nat.beq (step (tiles g (low N)) s).1 s.1
    · exact ih _ hs'
    · exact hs'

def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))

lemma diffuse_shift_eq (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := by
  change 1 <<< n = 2 ^ n
  rw [Nat.shiftLeft_eq, one_mul]


private def spread15 (M d xs : Nat) : Nat :=
  let m2 := Nat.lor xs (shL1 M d xs)
  let m4 := Nat.lor m2 (shL1 M (2*d) m2)
  let m7 := Nat.lor (Nat.lor m4 (shL1 M (4*d) m2)) (shL1 M (6*d) xs)
  let m8 := Nat.lor m4 (shL1 M (4*d) m4)
  Nat.lor m8 (shL1 M (8*d) m7)

-- Count the unassigned positions on a blue-or-free progression by
-- combining adjacent subprogressions. Accumulate the two masks separately.
private def candidateFields (M u b d : Nat) : Nat × Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (Nat.shiftRight b d)
  let b3 := Nat.land b2 (Nat.shiftRight b d2)
  let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
  let b7 := Nat.land b4 (Nat.shiftRight b3 d4)
  let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
  let u1 := Nat.lor (Nat.land u (Nat.shiftRight b d)) (Nat.land b (Nat.shiftRight u d))
  let u2 := Nat.lor (Nat.land u1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight u1 d2))
  let u3 := Nat.lor (Nat.land u1 (Nat.shiftRight b d2)) (Nat.land b2 (Nat.shiftRight u d2))
  let u4 := Nat.lor (Nat.land u2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight u2 d4))
  let u7 := Nat.lor (Nat.land u2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight u3 d4))
  let t1 := Nat.land u (Nat.shiftRight u d)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (Nat.shiftRight b2 d2)) (Nat.land b2 (Nat.shiftRight t1 d2))) (Nat.land u1 (Nat.shiftRight u1 d2))
  let t3 := Nat.lor (Nat.land t1 (Nat.shiftRight b d2)) (Nat.land u1 (Nat.shiftRight u d2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight t2 d4))) (Nat.land u2 (Nat.shiftRight u2 d4))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight t3 d4))) (Nat.land u2 (Nat.shiftRight u3 d4))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight t7 d8))) (Nat.land u4 (Nat.shiftRight u7 d8))
  let q3 := Nat.land t1 (Nat.shiftRight u d2)
  let q4 := Nat.lor (Nat.land t1 (Nat.shiftRight u1 d2)) (Nat.land u1 (Nat.shiftRight t1 d2))
  let q7 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b3 d4)) (Nat.land b4 (Nat.shiftRight q3 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t3 d4)) (Nat.land t2 (Nat.shiftRight u3 d4)))
  let q8 := Nat.lor
    (Nat.lor (Nat.land q4 (Nat.shiftRight b4 d4)) (Nat.land b4 (Nat.shiftRight q4 d4)))
    (Nat.lor (Nat.land u2 (Nat.shiftRight t2 d4)) (Nat.land t2 (Nat.shiftRight u2 d4)))
  let r3 := Nat.lor
    (Nat.lor (Nat.land q8 (Nat.shiftRight b7 d8)) (Nat.land b8 (Nat.shiftRight q7 d8)))
    (Nat.lor (Nat.land u4 (Nat.shiftRight t7 d8)) (Nat.land t4 (Nat.shiftRight u7 d8)))
  (Nat.land u (spread15 M d r2), Nat.land u (spread15 M d r3))

private def gatherFields (M u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat) × Nat × Nat
  | 0, a, c, aa, cc => ((a, c), aa, cc)
  | n + 1, a, c, aa, cc =>
    let w := candidateFields M u b (Nat.add n 1)
    gatherFields M u b n (Nat.lor a w.1) (Nat.lor c w.2)
      (Nat.lor aa (Nat.land a w.1)) (Nat.lor cc (Nat.land c w.2))

private lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]

private lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy

private lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz

private lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]

private lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]

private lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]

private lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]

private lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]

private lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring

private lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega

private lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (338 * 2 ^ n) := tiles_bound n one_lt_338
    have h2 : tiles n (Nat.shiftLeft 1 216) < 2 ^ (338 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (338 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (338 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 216)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 216)) (338 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 216) + tiles n (Nat.shiftLeft 1 216) * 2 ^ (338 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)

private def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 216)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))

private lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1

private lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (338 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (338 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (338 * 2 ^ n)) * 2 ^ (338 * 2 ^ n) := by
  set S := 338 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 216) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact pow_lt_338)
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n one_lt_338
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 216) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 216)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 216))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]

private lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb

private lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 338) (hx : x < 2 ^ (338 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 216) := by
      have : 1 ≤ Nat.shiftLeft 1 216 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 216)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 338 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (338 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 338 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 338 * j := Nat.mul_le_mul_left 338 (by omega)
      have hle : S ≤ 338 * j + y := by omega
      have hle2 : S ≤ 338 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + y - S = 338 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 338 * j + z - S = 338 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'

-- Within a 338-bit lane choose the preferred set if it is nonempty.
private def prefer (ones M preferred backup : Nat) : Nat :=
  let flags := Nat.land ones (diffuse 8 preferred)
  let nonempty := Nat.sub (Nat.shiftLeft flags 216) flags
  Nat.lor preferred (Nat.land backup (Nat.xor M nonempty))

private def pool (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let both := gatherFields M u s.2 15 0 0 0 0
  let ones := tiles g 1
  let m2 := prefer ones M both.2.1 both.1.1
  let m3 := prefer ones M both.2.2 both.1.2
  let best := prefer ones M m2 (prefer ones M m3 u)
  let middle := Nat.land best (tiles g (Nat.shiftLeft (low 110) 53))
  let centre := Nat.land best (tiles g (Nat.shiftLeft (low 66) 75))
  prefer ones M centre (prefer ones M middle best)

-- Correctness only requires at most one chosen bit per lane. No
-- assumption on the heuristic pool enters the proof of this invariant.
private def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  firstPerLane g M (Nat.land M (pool g M s))

private lemma pickMask_props {N g : Nat} (hN : N ≤ 216) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (338 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let x := Nat.land M (pool g M s)
  have hMlt : M < 2 ^ (338 * 2 ^ g) := tiles_bound g (low_lt_338 hN)
  have hx : x < 2 ^ (338 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  refine ⟨?_, lt_of_le_of_lt Nat.and_le_left hx, ?_⟩
  · intro j w hj hlo hhi h
    exact masked_M N g hN j w hj hlo hhi (bit_and.mp (firstPerLane_sub h)).1
  · intro j y z hj hy hz hby hbz
    exact firstPerLane_uniq (by omega) hx hj hy hz hby hbz

private lemma pickMask_spec {g j : Nat} (hj : j < 2 ^ g) (s : State) :
    let pm := pickMask g (tiles g (low 216)) s
    Masked 216 g pm ∧
    ((∃ p < 216, ∀ x < 338, AtBit j pm x ↔ x = p) ∨ (∀ x < 338, ¬ AtBit j pm x)) := by
  obtain ⟨hm, _, huniq⟩ := pickMask_props (N := 216) (g := g) (by decide) s
  refine ⟨hm, ?_⟩
  by_cases hex : ∃ p < 216, AtBit j (pickMask g (tiles g (low 216)) s) p
  · left
    obtain ⟨p, hp, hbp⟩ := hex
    refine ⟨p, hp, fun x hx => ⟨fun hbx => ?_, fun h => h ▸ hbp⟩⟩
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact huniq j x p hj hx216 hp hbx hbp
  · right
    intro x hx hbx
    have hx216 : x < 216 := by
      by_contra hge
      exact hm j x hj (by omega) hx hbx
    exact hex ⟨x, hx216, hbx⟩

def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := Nat.land (Nat.land s.1 s.2) M
  let roots := Nat.land (tiles g 1) (low (Nat.mul 338 size))
  Nat.beq (Nat.land (diffuse 8 clashes) roots) roots

lemma closed_false {N : Nat} (hN : N ≤ 216) {c j g n s}
    (hj : j < 2 ^ g) (hj' : j < n) (hs : Valid N c j s) :
    closed g n (tiles g (low N)) s ≠ true := by
  intro h
  have hh := Nat.eq_of_beq_eq_true h
  have hroot : Bit (Nat.land (tiles g 1) (low (Nat.mul 338 n))) (338 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by change 338 * j < 338 * n; omega)⟩
    exact (tile_bit g (m := 1) (x := 0) one_lt_338 hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := (diffuse_bit 8 _ _).mp (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (low_lt_338 hN) hj (show x < 338 by omega)).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))


lemma join_left338 {N c b j n a d} (hN : N ≤ 216) (hj : j < n) (h : Fact N c b j a) :
    Fact N c b j (joinBits (Nat.mul 338 n) a d) :=
  fun x hx hb => h x hx ((join_lo (by change 338 * j + x < 338 * n; omega : 338 * j + x < Nat.mul 338 n)).mp hb)

lemma join_right338 {N c b j n a d} (h : Fact N c b j d) :
    Fact N c b (n + j) (joinBits (Nat.mul 338 n) a d) := by
  intro x hx hb
  have he := (join_hi (by change 338 * n ≤ 338 * (n + j) + x; omega : Nat.mul 338 n ≤ 338 * (n + j) + x)).mp hb
  change Bit d (338 * (n + j) + x - 338 * n) at he
  exact h x hx (by simpa [AtBit, show 338 * (n + j) + x - 338 * n = 338 * j + x by omega] using he)

lemma masked_join_sz {N g sz a b : Nat} (hsz : sz ≤ 2 ^ g) (ha : Masked N g a) (hb : Masked N g b) :
    Masked N (g + 1) (joinBits (Nat.mul 338 sz) a (Nat.land b (low (Nat.mul 338 sz)))) := by
  intro j x _hj hlo hhi h
  by_cases hj0 : j < sz
  · exact ha j x (lt_of_lt_of_le hj0 hsz) hlo hhi ((join_lo (by change 338 * j + x < 338 * sz; omega)).mp h)
  · have he := (join_hi (by change 338 * sz ≤ 338 * j + x; omega)).mp h
    change Bit (Nat.land b (low (Nat.mul 338 sz))) (338 * j + x - 338 * sz) at he
    obtain ⟨hb1, hlow⟩ := bit_and.mp he
    have hlt_cut : 338 * j + x - 338 * sz < 338 * sz := by
      have := bit_low.mp hlow
      simpa using this
    have hj1 : j - sz < sz := by omega
    rw [show 338 * j + x - 338 * sz = 338 * (j - sz) + x by omega] at hb1
    exact hb (j - sz) x (lt_of_lt_of_le hj1 hsz) hlo hhi hb1

structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

def ceilLog2 : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, sz =>
    match Nat.ble sz 1 with
    | true => 0
    | false => Nat.add 1 (ceilLog2 k (Nat.shiftRight (Nat.add sz 1) 1))

def compact : Nat → Nat → State → Block
  | _, 0, _ => ⟨0, 0, 0, 0⟩
  | 0, _ + 1, s =>
    let rj := Nat.land s.1 (low 216)
    let bj := Nat.land s.2 (low 216)
    match Nat.beq (Nat.land rj bj) 0 with
    | false => ⟨0, 0, 0, 0⟩
    | true => ⟨1, rj, bj, 0⟩
  | g + 1, sz + 1, s =>
    let n := sz + 1
    let half := Nat.shiftLeft 1 g
    match Nat.ble n half with
    | true => compact g n s
    | false =>
      let cut := Nat.shiftLeft 338 g
      let l := compact g half (Nat.land s.1 (low cut), Nat.land s.2 (low cut))
      let r := compact g (Nat.sub n half) (Nat.shiftRight s.1 cut, Nat.shiftRight s.2 cut)
      let off := Nat.mul 338 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, 0⟩

lemma compact_cover {c : Nat → Bool} :
    ∀ g sz j s, j < sz → sz ≤ 2 ^ g → Valid 216 c j s →
      ∃ j' < (compact g sz s).size,
        Valid 216 c j' ((compact g sz s).red, (compact g sz s).blue) := by
  have hN : 216 ≤ 216 := by decide
  intro g
  induction g with
  | zero =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      have hj0 : j = 0 := by omega
      subst hj0
      unfold compact
      dsimp only
      let rj := Nat.land s.1 (low 216)
      let bj := Nat.land s.2 (low 216)
      have hvr : Fact 216 c true 0 rj := fact_and_left hs.1
      have hvb : Fact 216 c false 0 bj := fact_and_left hs.2
      cases hcl : Nat.beq (Nat.land (Nat.land s.1 (low 216)) (Nat.land s.2 (low 216))) 0
      · exfalso
        have hne : Nat.land rj bj ≠ 0 := fun hz => by
          change Nat.beq (Nat.land rj bj) 0 = false at hcl
          rw [hz] at hcl
          exact Bool.noConfusion hcl
        have hex : ∃ x, Bit (Nat.land rj bj) x := by
          by_contra! hall
          apply hne
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.zero_testBit]
          cases hk : (Nat.land rj bj).testBit k
          · rfl
          · exact False.elim (hall k hk)
        obtain ⟨x, hxb⟩ := hex
        obtain ⟨hrx, hbx⟩ := bit_and.mp hxb
        have hx216 : x < 216 := bit_low.mp (bit_and.mp hrx).2
        have hrx0 : AtBit 0 rj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        have hbx0 : AtBit 0 bj x := by unfold AtBit; rwa [Nat.mul_zero, Nat.zero_add]
        exact Bool.noConfusion ((hvr x hx216 hrx0).symm.trans (hvb x hx216 hbx0))
      · dsimp only
        exact ⟨0, Nat.zero_lt_succ 0, hvr, hvb⟩
  | succ g ih =>
    intro sz j s hjsz hsz hs
    cases sz with
    | zero => omega
    | succ sz' =>
      unfold compact
      dsimp only
      cases hle : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g)
      · dsimp only
        have hgt : 2 ^ g < sz' + 1 := by
          by_contra! hh
          have hb : Nat.ble (sz' + 1) (Nat.shiftLeft 1 g) = true :=
            Nat.ble_eq_true_of_le (by rwa [diffuse_shift_eq])
          rw [hb] at hle
          exact Bool.noConfusion hle
        by_cases hjh : j < 2 ^ g
        · obtain ⟨j', hj', hv'⟩ := ih (Nat.shiftLeft 1 g) j
            (Nat.land s.1 (low (Nat.shiftLeft 338 g)), Nat.land s.2 (low (Nat.shiftLeft 338 g)))
            (by rwa [diffuse_shift_eq]) (by rw [diffuse_shift_eq])
            ⟨fact_and_left hs.1, fact_and_left hs.2⟩
          exact ⟨j', lt_of_lt_of_le hj' (Nat.le_add_right ..),
            join_left338 hN hj' hv'.1, join_left338 hN hj' hv'.2⟩
        · let j2 := j - 2 ^ g
          have hj2 : j2 < Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) := by
            rw [diffuse_shift_eq]
            change j - 2 ^ g < sz' + 1 - 2 ^ g
            omega
          have hsub_le : Nat.sub (sz' + 1) (Nat.shiftLeft 1 g) ≤ 2 ^ g := by
            rw [diffuse_shift_eq]
            change sz' + 1 - 2 ^ g ≤ 2 ^ g
            rw [Nat.pow_succ] at hsz
            omega
          have hv2 : Valid 216 c j2 (Nat.shiftRight s.1 (Nat.shiftLeft 338 g), Nat.shiftRight s.2 (Nat.shiftLeft 338 g)) := by
            constructor
            · intro x hx hb
              have hb' : Bit s.1 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.1 x hx hb'
            · intro x hx hb
              have hb' : Bit s.2 (338 * j2 + x + Nat.shiftLeft 338 g) := bit_down.mp hb
              rw [tiles_shift_eq, show 338 * j2 + x + 338 * 2 ^ g = 338 * j + x by omega] at hb'
              exact hs.2 x hx hb'
          obtain ⟨j', hj', hv'⟩ := ih (Nat.sub (sz' + 1) (Nat.shiftLeft 1 g)) j2 _ hj2 hsub_le hv2
          exact ⟨_ + j', Nat.add_lt_add_left hj' _,
            join_right338 hv'.1, join_right338 hv'.2⟩
      · dsimp only
        have hn : sz' + 1 ≤ 2 ^ g := by
          have := Nat.le_of_ble_eq_true hle
          rwa [diffuse_shift_eq] at this
        exact ih (sz' + 1) j s hjsz hn hs

def probeClose (r2 : Nat) : Nat → Nat → Nat → Nat → State → Bool
  | 0, g, sz, rStep, s =>
    let M := tiles g (low 216)
    closed g sz M (advance M rStep s)
  | d + 1, g, sz, rStep, s =>
    let M := tiles g (low 216)
    let s1 := advance M rStep s
    let f := compact g sz s1
    match Nat.beq f.size 0 with
    | true => true
    | false =>
      let gf := ceilLog2 12 f.size
      let Mf := tiles gf (low 216)
      match Nat.ble f.size (Nat.shiftLeft 1 gf) with
      | false => false
      | true =>
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        probeClose r2 d (Nat.add gf 1) (Nat.mul 2 f.size) r2
          (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
           joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut)))

lemma probeClose_false {c : Nat → Bool} (hn : ¬ Goal 216 c) (r2 : Nat) :
    ∀ d g sz rStep j s, j < sz → sz ≤ 2 ^ g → ValidM 216 c g j s →
      probeClose r2 d g sz rStep s ≠ true := by
  intro d
  induction d with
  | zero =>
    intro g sz rStep j s hjsz hsz hs
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    exact closed_false hN hjg hjsz (advance_sound hN hjg hn rStep s hs).1
  | succ d ih =>
    intro g sz rStep j s hjsz hsz hs h
    have hN : 216 ≤ 216 := by decide
    have hjg : j < 2 ^ g := lt_of_lt_of_le hjsz hsz
    let s1 := advance (tiles g (low 216)) rStep s
    have hs1 : ValidM 216 c g j s1 := advance_sound hN hjg hn rStep s hs
    obtain ⟨jf, hjf, hvf⟩ := compact_cover g sz j s1 hjsz hsz hs1.1
    let f := compact g sz s1
    change jf < f.size at hjf
    unfold probeClose at h
    dsimp only at h
    cases hz : Nat.beq f.size 0
    · rw [hz] at h
      let gf := ceilLog2 12 f.size
      cases hle_b : Nat.ble f.size (Nat.shiftLeft 1 gf)
      · rw [hle_b] at h; exact Bool.noConfusion h
      · rw [hle_b] at h
        have hfsz : f.size ≤ 2 ^ gf := by
          have := Nat.le_of_ble_eq_true hle_b
          rwa [diffuse_shift_eq] at this
        let Mf := tiles gf (low 216)
        let sf : State := (Nat.land f.red Mf, Nat.land f.blue Mf)
        have hsf : ValidM 216 c gf jf sf :=
          ⟨⟨fact_and_left hvf.1, fact_and_left hvf.2⟩, masked_and_M hN, masked_and_M hN⟩
        obtain ⟨hmpm, hcases⟩ := pickMask_spec (g := gf) (j := jf) (lt_of_lt_of_le hjf hfsz) sf
        let pm := pickMask gf Mf sf
        let cut := Nat.mul 338 f.size
        have hmL : Masked 216 (gf + 1) (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut))) :=
          masked_join_sz hfsz (masked_or hsf.2.1 hmpm) hsf.2.1
        have hmR : Masked 216 (gf + 1) (joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
          masked_join_sz hfsz hsf.2.2 (masked_or hsf.2.2 hmpm)
        have hsz' : Nat.mul 2 f.size ≤ 2 ^ (gf + 1) := by
          change 2 * f.size ≤ 2 ^ (gf + 1)
          rw [Nat.pow_succ]; omega
        rcases hcases with ⟨p, hp, hpiff⟩ | hemp
        · cases hcp : c p with
          | true =>
            have hfpm : Fact 216 c true jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                       joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
          | false =>
            have hfpm : Fact 216 c false jf pm := fun x hx hbx => by
              have hxp := (hpiff x (by omega)).mp hbx
              exact hxp ▸ hcp
            let j2 := f.size + jf
            have hvR : Valid 216 c j2 (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                        joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
              ⟨join_right338 (fact_and_left hsf.1.1), join_right338 (fact_and_left (fact_or hsf.1.2 hfpm))⟩
            exact ih (gf + 1) (Nat.mul 2 f.size) r2 j2 _ (by change f.size + jf < 2 * f.size; omega) hsz' ⟨hvR, hmL, hmR⟩ h
        · have hfpm : Fact 216 c true jf pm := fun x hx hbx => False.elim (hemp x (by omega) hbx)
          have hvL : Valid 216 c jf (joinBits cut (Nat.lor sf.1 pm) (Nat.land sf.1 (low cut)),
                                     joinBits cut sf.2 (Nat.land (Nat.lor sf.2 pm) (low cut))) :=
            ⟨join_left338 hN hjf (fact_or hsf.1.1 hfpm), join_left338 hN hjf hsf.1.2⟩
          exact ih (gf + 1) (Nat.mul 2 f.size) r2 jf _ (by change jf < 2 * f.size; omega) hsz' ⟨hvL, hmL, hmR⟩ h
    · have hf0 : f.size = 0 := Nat.eq_of_beq_eq_true hz
      change jf < f.size at hjf
      omega

def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

def decChPt (palCh c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 3))) 255, 4)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 4 (Nat.land (Nat.shiftRight c 2) 15)))) 255, 6)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 20 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
      | false =>
        match Nat.beq (Nat.land (Nat.shiftRight c 2) 1) 0 with
        | true => (Nat.land (Nat.shiftRight palCh (Nat.mul 8 (Nat.add 52 (Nat.land (Nat.shiftRight c 3) 63)))) 255, 9)
        | false => (Nat.land (Nat.shiftRight c 3) 255, 11)

def decNcPt (palNc c : Nat) : Nat × Nat :=
  let t := Nat.land c 3
  match Nat.beq t 0 with
  | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.land (Nat.shiftRight c 2) 15))) 255, 6)
  | false =>
    match Nat.beq t 1 with
    | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 16 (Nat.land (Nat.shiftRight c 2) 31)))) 255, 7)
    | false =>
      match Nat.beq t 2 with
      | true => (Nat.land (Nat.shiftRight palNc (Nat.mul 8 (Nat.add 48 (Nat.land (Nat.shiftRight c 2) 63)))) 255, 8)
      | false => (Nat.land (Nat.shiftRight c 2) 255, 10)

def collect4 (palCh palNc : Nat) : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true =>
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      let bit := Nat.shiftLeft 1 ps.1
      let r := collect4 palCh palNc h (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 bit)
      ⟨Nat.add 1 r.size, joinBits 338 (Nat.lor s.1 bit) r.red, joinBits 338 s.2 r.blue, r.tailCode⟩
    | false =>
      match Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0 with
      | true =>
        let ps := decChPt palCh (Nat.shiftRight code 2)
        let bit := Nat.shiftLeft 1 ps.1
        ⟨2, joinBits 338 (Nat.lor s.1 bit) s.1, joinBits 338 s.2 (Nat.lor s.2 bit),
         Nat.shiftRight code (Nat.add 2 ps.2)⟩
      | false =>
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let bit := Nat.shiftLeft 1 ps.1
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        match Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0 with
        | true =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let r := collect4 palCh palNc h l.tailCode (s.1, Nat.lor s.2 bit)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.tailCode⟩
        | false =>
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 bit, s.2)
          let off := Nat.mul 338 l.size
          ⟨Nat.add l.size 1, joinBits off l.red s.1, joinBits off l.blue (Nat.lor s.2 bit), l.tailCode⟩

lemma set_color {N c b p m} (h : Fact N c b 0 m) (hp : c p = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by
      change (1 <<< p).testBit (338 * 0 + x) = true at h2
      simpa [Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

lemma collect4_cover {palCh palNc c} (h code : Nat) (s : State) (hs : Valid 216 c 0 s) :
    let z := collect4 palCh palNc h code s
    ∃ j < z.size, Valid 216 c j (z.red, z.blue) := by
  have hN : 216 ≤ 216 := by decide
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    unfold collect4
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · cases hb1 : Nat.beq (Nat.land (Nat.shiftRight code 1) 1) 0
      · dsimp only
        let ps := decNcPt palNc (Nat.shiftRight code 3)
        let nextCode := Nat.shiftRight code (Nat.add 3 ps.2)
        cases hb2 : Nat.beq (Nat.land (Nat.shiftRight code 2) 1) 0
        · -- RIGHT_LEAF
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            exact ⟨l.size + 0, Nat.add_lt_add_left (Nat.zero_lt_succ _) l.size,
              join_right338 hs.1, join_right338 (set_color hs.2 hp)⟩
        · -- BOTH_INT
          dsimp only
          let l := collect4 palCh palNc h nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2)
          cases hp : c ps.1 with
          | true =>
            obtain ⟨j, hj, hv⟩ := ih nextCode (Nat.lor s.1 (Nat.shiftLeft 1 ps.1), s.2) ⟨set_color hs.1 hp, hs.2⟩
            exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left338 hN hj hv.1, join_left338 hN hj hv.2⟩
          | false =>
            obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
            exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right338 hv.1, join_right338 hv.2⟩
      · -- CHERRY
        dsimp only
        let ps := decChPt palCh (Nat.shiftRight code 2)
        cases hp : c ps.1 with
        | true =>
          have h0 : 0 < 1 := Nat.zero_lt_succ 0
          exact ⟨0, by decide,
            join_left338 (n := 1) hN h0 (set_color hs.1 hp),
            join_left338 (n := 1) hN h0 hs.2⟩
        | false =>
          exact ⟨1 + 0, by decide,
            join_right338 (n := 1) hs.1,
            join_right338 (n := 1) (set_color hs.2 hp)⟩
    · -- LEFT_LEAF
      dsimp only
      let ps := decNcPt palNc (Nat.shiftRight code 1)
      cases hp : c ps.1 with
      | true =>
        have h0 : 0 < 1 := Nat.zero_lt_succ 0
        exact ⟨0, by change 0 < 1 + _; omega,
          join_left338 (n := 1) hN h0 (set_color hs.1 hp),
          join_left338 (n := 1) hN h0 hs.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih (Nat.shiftRight code (Nat.add 1 ps.2)) (s.1, Nat.lor s.2 (Nat.shiftLeft 1 ps.1)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨1 + j, Nat.add_lt_add_left hj 1,
          join_right338 (n := 1) hv.1,
          join_right338 (n := 1) hv.2⟩

def Impossible (s : State) : Prop :=
  ∀ c, ¬ Goal 216 c → Valid 216 c 0 s → False

def reject4 (palCh palNc d g r1 r2 height code : Nat) (s : State) : Bool :=
  let z := collect4 palCh palNc height code s
  let M := tiles g (low 216)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true => probeClose r2 d g z.size r1 (Nat.land z.red M, Nat.land z.blue M)

lemma of_check4 {palCh palNc d g r1 r2 height code : Nat} {s : State}
    (h : reject4 palCh palNc d g r1 r2 height code s = true) : Impossible s := by
  intro c hn hs
  have hN : 216 ≤ 216 := by decide
  obtain ⟨j, hj, hv⟩ := collect4_cover (palCh := palCh) (palNc := palNc) height code s hs
  unfold reject4 at h
  dsimp only at h
  cases hsz : Nat.ble (collect4 palCh palNc height code s).size (Nat.shiftLeft 1 g)
  · rw [hsz] at h; exact Bool.noConfusion h
  · rw [hsz] at h
    have hle : (collect4 palCh palNc height code s).size ≤ 2 ^ g := by
      have := Nat.le_of_ble_eq_true hsz
      rwa [diffuse_shift_eq] at this
    have hvm : ValidM 216 c g j
        (Nat.land (collect4 palCh palNc height code s).red (tiles g (low 216)),
         Nat.land (collect4 palCh palNc height code s).blue (tiles g (low 216))) :=
      ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M hN, masked_and_M hN⟩
    exact probeClose_false hn r2 d g _ r1 j _ hj hle hvm h

lemma splitAt (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩



private theorem s (p : Nat) {r b : Nat}
    (hl : Impossible (Nat.lor r (Nat.shiftLeft 1 p), b))
    (hr : Impossible (r, Nat.lor b (Nat.shiftLeft 1 p))) : Impossible (r, b) :=
  splitAt p hl hr

private lemma not_goal216 {c : Nat → Bool}
    (noRed : ∀ a d : Nat, 0 < d → a + 2 * d < 216 → ¬ ∀ t ≤ 2, c (a + t * d) = true)
    (noBlue : ∀ a d : Nat, 0 < d → a + 14 * d < 216 → ¬ ∀ t ≤ 14, c (a + t * d) = false) :
    ¬ Goal 216 c := by
  rintro ⟨b, a, d, hd, hlt, hall⟩
  cases b with
  | true =>
    simp only [↓reduceIte] at hlt hall
    exact noRed a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hlt hall
    exact noBlue a d hd hlt (fun t ht => hall ⟨t, by omega⟩ (by dsimp; omega))

namespace First

def initR : Nat := 0x1400800000000000000000000000000
def initB : Nat := 0x28144104000000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0 0 2 g 216 216 height code st = true) : Impossible st :=
  of_check4 h

private lemma force (hclosed : Impossible (initR, initB)) {c : Nat → Bool}
    (h102 : c 102 = false)
    (h113 : c 113 = false)
    (h104 : c 104 = false)
    (h111 : c 111 = false)
    (h107 : c 107 = true)
    (h120 : c 120 = true)
    (h118 : c 118 = true)
    (h86 : c 86 = false)
    (h92 : c 92 = false)
    (h98 : c 98 = false) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h118
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 86 ∨ i.val = 92 ∨ i.val = 98 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h86
    · exact h92
    · exact h98

-- 63729 leaves in 515 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 100 (s 134 (s 62 (s 76 (k 7 10 0x26f553e9bd93eb2ed5f691d2afcf683fc974abe95953655d83fc6e4ddaced97acbd3ddaafcaba97f59dc174eb0f7d3b0e74b31ff58f237567621b2adabed5faf3a0f2ae46eaced53615b9cecd657fc17e6baaff54c75bb4ec074b3486e4bf69db4ec76eab681d4ad39b57ea2646edc6d5fb39b9ad956d7fae1d59faae82daa758f256cdb64db (by decide +kernel))
    (s 121 (k 8 12 0x3dea264df9df64be7bf49db4fd8fab1f53da5752ba8f927691d47d23d9af9df647f2b9a773fb65db875c3a33ba0fb874f7697f3bea26a2ec8ecefb77f2ff97f64b0fee7f6d3b8fdaaed27a93d4afceee83a69a83ac3923725d7bc55f89ebdea2da36d2f6b3b9fe93fd9f0d7d17a55a8b496d2ba8fb59ea5e2af976d3ba6d92be9dd38c75b90ed361afa2f4ebe95893733d9fd25b3aeb3f4ab65db4aea3ecef73bb55ea2f68be75893a71a6be95bb0daff6934cfd67b21b69e9dfe8b73fda2c5db38d25b8fdaa6d97b1ffb0eb2fe47713d58d61fa7d25ba4ed17e4347f6af745d90d57adb69bb92e9efe5ff5bd91dc8f4f7b3fb8ff9ded63b45f91ed37e73416d036d3b67eb3f4bb65dd3adaaf63715768b176cd3b61f90c97d8dd41b9ddc87713b45ba4dc96d5372fd40ea76e73b1b9ef725d54fafee6b6afb (by decide +kernel))
    (s 101 (k 8 11 0x25f523e9d9f3b23a47b45d92fbe6cf36d3f36e9764ae936e73b25f6cda46e9bb05d83e9ee9cdceec6b3ef4ffed39a7a7bb4aea7e3ffc1ee4b69db58dc4f523f2bd91d13d48fa7ecffb2bf4adb4ee27af78abe9fd3ffb864adb8760fa87b46da5ed67695d83e957cdb25ecdfa8fa7bb2ba27727d38f9c749b697b48dcef60b47f693f39f1adc9f5a7496d3b6abb3fea6f4f7e8fb82e9e63fc9fb31e9d691f9efcabb13d31da7ee0fa41f40fa7e55da46eefa7bf83ea6e40d8d7627b07a4b69fb4edd8764fb07b3dea7eb0fc4ee6b48f53f44fdef516d1b6afb (by decide +kernel))
    (k 8 12 0x2a7693ee7d99d2398770ff57eabf503ec3a776b1da2e9ded03a9bb3deafee936bfd69ecbed5fa7bb67cd9b7ddac751baa98b36afd55cd3f70cabd4aca9bb0db0f5a7b3bf55dcaed53abfb89db675cf23753734e69ea261edaa645cafb8ddaa755f20fd5fa93b61c97d93ec3e58fc8fd5f6abb4eeb0e3aea3626ec97d0726ed5f677d31ea7e8dfa4749be83937f27a476afb55da4f61ff23f63fc17647eafb59d9eed2fa93d48db1f4d7ae7da9da5ed1b18751b246d6772fd92fa5f587a87937675ba9ebdf59f6b3f4adaa6ce3707b (by decide +kernel)))))
    (s 74 (s 76 (k 8 12 0x7bd70fa6e8deaaed17ee1d90f92766b64dd5be926d6fa4df98f9e6ebb67bd79fcbf627693f65d1fd3bfaaf52765fb59e9cecdb6a3b7de9b74efe9bd83d23b79cabb6ceb874dbe93b59db1ee5fb3d9c3b21b73ec6fe43476aedc2764346f63b709d8ed55b8eeda679ec6eacdcd6cdb693d2ceda6e6bed9db0fc96d27ae7abbf21b2adaa6e3bb07a5f3efe274e765fb59b84d13d3bdc7eccbb59f83ea6fe4f5a765f4d6e636d9b3decc7e131af627ef38ffaa381f759b51e95f4b322ee3ba7fb28db2ed37b1bf51face9dec6f6b367fd28db2edcf6b5b (by decide +kernel))
    (s 156 (k 8 12 0x9ae9ee8bea8ed27aabf69dc1f56fea3f83eaced1fb079b3735d7bd27dacecd6e0f71fb8ddc9f68fb17adb731937aabd99fcd75076d391f663d8bfcd75576a3b6cd98f50741fe67ad396f735d3cec1ee632dfe6bad99576a3b9dda7753bb07b3ce9a76dbf1da63276d6f6bfd38e97ed7fb4bb9debe7e0f4d6d47693b7ddb4f547127e43497547b17bb6ecc649dd26d37b2ff51ec1fe4b6b3d58d6ff95db4f66b46ee43ab7f95ea3658d9ded67b05d90dc9649dceee6bb35da7dad75634eed6ba9da43b35d7bd956edb71bd5bfb4eaafd0765f4d6eb373dd92d59d97d35b48dc7ede772bd93ecae9ddcaf56766dd9dface7ccb1b97eb4f67fe9ba7b47ee7fab196724eacd2bb79dcbf63be7bd93d99646ecf6df76b1d5acabd5ac9bb4bea8e48ca3d59da6f56371bd9dfad6e6b749d58fd4f6772aee4f693d4efadee0f6cbb (by decide +kernel))
    (s 146 (s 78 (k 7 10 0x133d49d07f8febcfda76a9a3faf3f4dde876c3b6db34fb4f4a3b41d20da6ed2371d9636a3d51ecefcd3b6df8fdbced7f6cfd4dca3d83dccf62747fdcf507667b31b9dde96cb3af9d48ddc6d7fafbf87c77d51eafee27757b67ec1e99f9a75173cfe7f6d3d47d9df57f44ed0f6b7b (by decide +kernel))
    (k 8 14 0xcbd48fd3f5cfa9bb69dc7f56fae7bb0eb87d97691f8dddf76cb4c7da7b41f49eaaece3741da4c69f54d9e6da7aa7d24d9275476d3d54dd87d47aa9fa4dd8763b679d2ceaff4d36b3d38dc3f67f526d97b21b6cdb86d37b69faacd9d4dea8fcd3761b48dc874f3527d47a49aafad3a77f5ff9aca9bb0db4f46baa9bb0fdb6d9facb953b218ebaa9ac36d9b3aeb2e54ed27ec3366c336e1baaeac74bb1d69fecd6b4dd86d2360dbbada4f557eb3957a7bb49eafe54fc6f63fec7d49daceccfa93f48ec8699d1fb55dbced23a65db0fcaed2fb07b48e99f52f6abb65da474ff1dea7c77d5fd079536b7b2adda760fac7f4bc71d51f9e6d7fb79f2cca9ba0fb86ed3ae1dafeb86b7dcff63747fd53741b48dda769fb7df9dfc6f5cf741b83eacfd2fa919576b790f713d8dd2fa8f44f547b1bba0dd5ee63715b (by decide +kernel)))
    (s 56 (s 176 (k 8 11 0x5becffe472cf56f4efe37707d5bd3ff49ed2e36dc16d17acbf83ea6ee37aa3d89daded6b6b7d5beb9fe376b5da5fccf547ab5a97713b7bccbb8edcc76bb2a7627f6db79e957d67f1bd54fa8e5bdc1f46bea9f51eb3f6376b7b5adadf6bbaa9b0add56d53a93d83ed9ec97ecf957ab78ef655bb2dd06d6baf3f9feb2ecabb6df36ed96e67733d59eaa65ad3fba0e99fe0f6b3d5accbb91ddd7553ab7b5ad2fba4dc8f52fb05f7bd179e7eabd65d23b9fdcff647ef3f65ecbee57af3f59ec7756b6cbb7bdccedefaab92ff07d54dc1f547eab913ad9a0facbb59ddd6db3b07d65d9b6e77af7dadfcc6e3baf7f36ed66f336e7d83eb2edcfa89bbadad6e37735b (by decide +kernel))
    (s 186 (k 6 8 0xb7d8dd2bd5afb2eeb3f07d83ed4ee9f4ff60fefbf83eb2ee0fb53d95dc6eeb3735b4deb2f56bed3d44ec4ed6f72fb7decbf697eabd93dc8ee0f749b (by decide +kernel))
    (k 8 11 0x141da0ec4fcef69b927b31faed1dd89fd66e57713d28ed6665dad7e27b4fd44cd3b5bdcbed13a9ba9f4c7ebb59763b2cf56b26e5aecaee6b759b5bead68aea8fe3f6b7d73dcaf597741b8dda4f5972cfd47ab7b55eace9ffa27e3faabd54c77ba7dd26e47b73faef9a75272af4ef655b5ac9bd3bed3ee5faa9b49d15ba0db2f5273df63fb1bb31dc5763723eee7b4fa83f41db6dd669fdcd6de7693d32c9b927b2bb65ead7d47a6dd44fd3e69dadee5f6d9d65ca3d4dcb79cf71bb99eadfe7fb33957715d4ded3ea4dccf6bb4d6b9ec56e8371fb36ea6ebbe9b69ffaaf62b773ba0ec7fe57693b4becaf5372d6d976f3bb2ed9f6ab72bd8dc6dfacdb1f56b4ffe8f1b7567a97b63d65ba3ebcf6371b6eb3731b8aec5f66bb15b79da1f5f7723a93697d99eaa6cabeb7d9ad9e752f2af58f709d54dc56ccfacbf5add06e0f789b (by decide +kernel))))
    (s 176 (s 36 (k 7 11 0xf3d65d1dd84d3dfbadc6f547f55d9dec86de76a9b79ec4f517ef396b72fd89fc1f4d3f1ff83eb9ee376a3b5bd957683e55d7cfc76d6fa55f82dcef64323741b4f6eeb6d3b54ea2f56b6f3f8bcb3d79fc8ed97b07a77ab796fb1ff65cb5b79dccee1f28f5531a7cd3ab5b65e9b6d1ba4596be6d85f75bd98cb3d20dcaecdbb69d5bcb5b32db9f547eb5d65dc1ee37735b (by decide +kernel))
    (s 26 (k 7 10 0x70ec3fe672df5a767bd3dea3e3bfc3f4cff09967723b83dacf5a72a756b28ed6fb07d84ca3b69eadfd6fa6df5aca3b34dc7ec4bab58d3ea3f70eaa655fb4e47db66da7ab5d51db9ee37683d45d75f54ea275676b18db697d63cb3f5bc55b33ea37cdfa9bb5bcb5b90e957d2faa39171b6e7fb21a835b7d6b697dadec6ee434876276a9d45ca9d2adda753b6b5a7f65bb8fd9a7553ab18d3ee1d44d9b6d6faa9f2adac763fab7f44da76cef6f3b (by decide +kernel))
    (k 8 14 0x79eac7d573cf55734ee63b33da4d1da434c6b6de265bdc875e7ea9b79eaa7d47aa3d3dda465bd9474efe899a766db4deb4f567713d69cb7b45eadfe77b23a7faf3f90ddb6e93669d34ea36d6fa77ba0d956d97a7bf3deb4ed23a9bb55f9ef677f07f79ccb967691d44e9ded972dee0b6a9d51ec7fd53e6db83ea47cffaf3d3bdd4e95ec6e83da76d67af3f8deadecd3e55ba0db4f5cfb1bb33e94665dc76eab72fd70fd97637ea9b65ecffdc3b2fba4da8f5cf46fd3bacbb8edcef67f5b7d57ab78ab73bdbdfc6fe77a77f79daa6e43775b (by decide +kernel))))
    (k 8 13 0x2f3b699cfb1ba57acbbacdadf5673cf553675d80d9669debcfd6f576e436b5d34fadfed3ae7d84da36ed3aa9b9ed9d760ff71997b07f54ec6feaff3dbb4d9d76b3771d65ed66cb3701a6b6e7d8dfb2e8deb2eacdd6f537f4f8cfee7dc8faa6e77f47967b1bf79ca9f54eb2e2cdc06acdc86e13ae1d90da475c3ed9d8dfd97d5360db9edc9f6474ef4cfa7bf9dfc8ee0f6a9d3beaa7e436f3babeaa7eb3f2fba4d99f57facb9f7aa3d89dadee5f6f7d8ffb6673d1bb91ed9762b4cee57b1b96fb33f8add06d97a978dbaa3b98dc1ef1365db (by decide +kernel)))))))
    (s 70 (s 56 (k 8 10 0x79ea5e40fa4f58f71bd89ea2ed17a9f9a76f9d67c6dd53f996d9fa9bb45fa6753f6a3b5bdb1f5cfacb9476cfd65fa8fd97acbd73c6db51f996e6b6c7d73edd651d9974ef44ee4b71bd79ebdee37af3a2771bdacfd26badb9f547f13a4b715b59da2f6c3e91917b35b5bcf3d20d2793fab7b89dc6f5cfb09b33cb3d53eb2fe5767793722ed0f6cfdbaed669af87ed9fa69f89c67b8deacf63f709b98eace53eb2e95da6e45da8ee5faf3a0f41f663b85b1dfd275231de33dcbf567b1bbacdcd6e93b59a5ff49d83dc9edef6b5b (by decide +kernel))
    (s 68 (k 6 9 0xc7d53fd174abeb59076a3d41fd1766b2c653dc5ed3baa3883f01ba2e9df56b68fda2eacf56b6a3b8bdce6d6fa6596fb1bd97d17bbad15b2ed9df663b1ddbafcd6d5fb45b8bd957603699b (by decide +kernel))
    (s 50 (k 8 14 0xa0eacf493f45b53ec8f52334ee27aaff41ed2f54f6d3b5bda8f547afbb57ecffe472ce89d927567a91b2edb2ed63a61967a35acb6f3ba2fa7756feaf8d3107563691d53facf5231b651dc774dbeb1b24dcd6ec3769d8dea0fd23acbb36fd66c6ba55a3bab1d51c91b36dd86de7a63f5bea8e73dacfd03b31ba2dce6d9fa7b917acff36cb7b79eb2e98c3bf8bcb3ba2fb2f53be879472dfe7bb31967735b4cda8f5e7ab3a8ff3195f747d57f986d47aa3d30d8c6e27b1fdb4db87483a91ba0dc4f567e91f98dc56d8faafd97da9f483aafb89d956d37ab7f5beabe4fdcbf62744f55f747d8efa4658d9ded3b725b (by decide +kernel))
    (k 7 13 0xb5d9ac99f4de957e4b745da2edc6d0fb3d997b45bb4d9df56ff0794fb07a57a77b65dd66d97b27f2eda1f483a878eb655d58d35b20ec775636b5b2ecafd7dfb0e69c83d4dc8fa3771bd41f97f50730ee0f6a9d2ad45f9ac69d5adbcec6b761b4deabfd37ab7b54eadfd0f68fd54fbcf5e7afb91f6cb937a57f4ec5db57dabf5a71d759f0dee1f2dee5f6afd3dc978eba75dc1d61b57f9dee5744ed2fb71da0fc763cfaa61add17d63725b57ed17d3b20f537156d17af78d71d6d1fa839efecbd35dad6d33659b (by decide +kernel)))))
    (s 78 (s 68 (k 7 12 0xaae997d6b2bf56f2df51763fd40fabfde7f13d3be97ed6f6b7d5ff916e2fa8b8cb715b80eaafcefa45d40dabed5fb13d3bdadee0b65db45ea8f6033874ab5d6e6b683dc4fbcf4efab7b79ea9f56f781b2afabf5c374db8adb9f627a77b5bfad6c6b6f3d57ec17db3a55b98dbef4ffea3d55cb7b8edc5f5c3699b (by decide +kernel))
    (s 44 (k 8 14 0x26bb3bf32ecee45d3bd95d27b40ea2e4ddb2ed27aa98cba9bb47db4f51fe6dd3ad35d36f9d645d9df50f6b7b40ea3f4cfa8b8f3a81b65da6ed1faa9b3aea1e3aea2ed6f74db1ada2f597e9bf54c8fd3ff9a7eeb715f98eadfe0b65dbc2ecdf66b5a6df3b33f9dcb7f4dc8fd9ffa6f51f4eeda76b1d9add86ccfa77f4dccbf89e9d7d1f749b5beabe3beac6d6fb61f90ed06c8b6e7d5bec4ed97ab7a43655bb6dd8759f39f62732ee27b33f87d61fa0c8fb8edc874efef3f47caff4debce55dcef51fe9ba0fa8ff4fd9e75e7a8fb89c77b5bdcc6e4b68bd45ecbed3f2dfd27acba6bf09b32ead68ed9af54f49f55320ecab699b (by decide +kernel))
    (k 8 13 0xa6ed87673735f7deb4fd6fecbd53db2f4ffeafd58cd3b57eb86d076bf93f6f3d51eb2f597b25f22d9fee03a79b9cec1f5f317e92da46d47a99b5bd9a764be69d4fc83d1adc1ecffa838bf6cbd41ccfb47e987d331eed5f6afd65fadf4dbb0599765fd36cf3b3fdc8f65744f64bf85b43ec76d0734ee4ba41d1adc1fdf355751f1eed376b1b4debefc6bb4df9cc999976b5b3bda6f57fef9d65e977df7af3a4b6cfb43e9eee9bb13f80c73db0fc0647dc6f5e740665c9bb36eb2fdcf26e53d946e4ba9bf7cd39d36da46e63acf9336b7b3deb2fcffe9b86b537cf7b31a7368fd5bfa66d6b68bb (by decide +kernel))))
    (s 58 (s 76 (k 7 12 0x45eb3fe3faa78df3ced5fe93d57fbefd9faaf99769bd57fb2e79dcd6d5fabf927ecfa4f6a9d79e9dee27a91913b1fb57da474e3ea3d32db66e57aa7997721d48c9bd38eaa7de7a9bb5bca3b8fda6f5b3701d57fade65dcbecaf727d98fc6fd47eb7d65db9ed27ae795facbb45fa8f557a71b4dc77b45ebcf5971ded5fee1b57ebefe4ba939e76abd91e9675e76afb57ed5697fbefde728ecef68fd44caff55ca397f22ee6b67bb (by decide +kernel))
    (k 7 12 0x24fb49d34fc164dea8e20da2fd47a77b53ea1f52f731d53eb2fe136a3b95eaaf4bf6cbf4bfc27547727b40d9c6cefaa7ac3ee1937a5f95fe5db5beb9f5c3457cefa5fb57dc96d57a5ff63e936d136d3d65faafd6ba93d55db1ed37a9bd5ad9ded57af9947b35fa0d3196fef39136abd3dda2ece3691b34ec2657ea6fe4ba93f5bd966ca3af999f53e8fea8fe576f9d4beade51c77b3fea4fe83a97b83da0ec6fb2ff7de9763fea1ee0f61fd87fb3e84ebe758767fb51da6ece36a9b (by decide +kernel)))
    (s 68 (k 7 11 0x47eade79ea6f50f6b18cf6b7d58fc5ed47b39f51e9a7d67e8b9376fbd34ebcef13b1bb41ea9ea6dc4f60f22f55f44fe9b6a3f3bdadec6b68bd79cf7d55c6792ff07b29e9a7d17e73a3bb1bd73f93634dc3ed476abd83fa2f61ff1bda5dc7e51dc9ee37aa3f8dec16d8f22e4ddc4f61fa1ff51f9a6e37aa3d89db9ed47a77b5bd9c6de7af3d3ddb9e3dea6f627a55b57fc4f5b372fba2dabf56faa3f4dd2fb82eb662af9eed47ab39cf731b89ecbfd5fb75d9afc9e6cdc6ee3b699b (by decide +kernel))
    (s 56 (k 8 15 0x113d7dc87f9aea1fc7b567cd3f1fd84da1f4db476e3bae791f71bba7e9de5bd94f53726f56f21fd171a7e3f6f3b28ed27e8321fcabf63da4fa6fd0ff15da4fd0641d9a6e37b1fa13707b7becaf51fea7b4fc55d3bfbdfcabb05b4bd8f74cb64653d1dd98d3bb45c69d3bd0fb51db3f4db50763772bd34fbcecabb6dda0dc2683daa6d47a9fa13aa3f51eb2ecff6cbd95fa9ee4f681b6cecaf65fecbb73d39d6ced87dcfb39ba2dc4f5b3ee7a0b4c6cab727d3df9df6b3f2fb9cec7ed47b23a2739ee1372fd3bf9976b3ecbbacecc618dcbf567b1bb89d59f98cd9b8eda66d67a9ba0fa7f8ef705d83facfe73a4df55d9374c33cee3f713d73da9f517e77997691b (by decide +kernel))
    (k 7 11 0x1df4aba61b4cfa0f51f29f4abf4df40da0f59749fcabb05b8eea3fc9ba83b4dc4fb26eadf51f1b6cd7699b2cdda76634ef4a3a7f91fecbb93da8f64ff39b65eade93ea6e65fbdf66be81d28c7fb4dc8fb5be926e9b683d4fc9fd58fa6ee0feb3a73691b65eb2f4af67bd26db6665ea8e93da2f517a8fb41cb7b45ea8fca3a57f30c87b3bec0635da6ed33665b (by decide +kernel)))))))))
    (s 128 (s 139 (s 157 (k 6 10 0x131d5aeabe67dabf54750f65f28fd2b71dd51eb56e3bb31a5f68bb44dcd769bab3d55d35b6add2f64b723b59eaa751b4fee3bab7d98dd2e51dc77557f3ff57dc4ee4bb1d90bafff98da8fe63b5196771bba6ecff51bab3b7edc6e91e9df5372cee4b6d3b (by decide +kernel))
    (s 164 (k 7 10 0x4ff567517de7efbd1afa27d2b2decabb6df5afbf6d67b239ab68dda2f9c76abe95b3be9c62aebf6d6b67dd3bea27e8b783f73e9f755f6a7b45ea77d1b5b6dab729ba2ed3657eb3ee9bb45da5cb3bb6ed2fe0f6f3ba5ed2f5e76a3d93d33acff519ab723ba6eb4ee6b707d89fbce79ecffe27abf9abab7f69cabb4dd33bb5dbcf5ff56ee9ba8dd79dcff65f76dd9fc95d42db56df7731b (by decide +kernel))
    (k 8 13 0x10ba8dda7ecd7d0b6a9b42ea3659dbef53727fdf7acff45d996d53b05d9adcd7533a77f59dc86cfb75dd5aecbf5e7516e43763da1cb7d69dc8e45ecbfde7735b44dd2f51bf2f97f3cfd13acf9f774dd79ec6e2fdc8f6b75767debce9afd36d136b3a43699d9aead64fdcbe4fec1e46eacedab729b67ec4e8eda7751b357d1bb6dd5ada16d47af3f97ecfe7ddcd7cd7a8b937357d0372fdaff9d690da66e63773b92edb7e97f0fd4ddcbf517ea3f89dcd751beb3f3bedbf5376b3f92db4edcf6b3da2fcc76676abdacc8bf9fdbf7567efdd79d3fb59ed2fd476b7d59d3fd46cfd9136afb89dcd764b48ee47ab3937efdd92d21d58cf3b55da17567eb3d92dd2eda771fb (by decide +kernel))))
    (s 99 (k 8 12 0x1e76a315f4ff257e7f416e4328f647f0fb58ec8fd3fb239f728f5f7ed39ff71db59ec8fe0f74bd79f97f4eb41ee67b0fb91fc86a4da16d57b57a3bea9d92fc8ee4fa8fd97d23b9fec9fe136f3b75ed5e92fa7f65f48ee0f707d59fc27557741d3dd07fa4dc8fe1f693b7dec8765ff31d83d27b79dcd747be93d2ad9f7cabb27f69c7f90b675d42ca9b42e9963ed05f90e997e43a7db3cda17613a75b51da66d33b05f44eac6d6b723b57dabf64beb1d93dacf4f7a7df4cdac691fd3f65f4ff64f709b79dd2f55748fe4b4be7fdaa75e7f31a4bea9d82d31d55fa56d67aab92bf5db51ed0fe97b5bf99d4fb42ed3eadd27b9adc8ee0f72db92ec97697eabf83dd2f5374275ab52f4fbf25b55dc3ee47e85d97ead6cebb41f96ecd697dc1ee0fa7bd4fd21d4fd25ba3dc8e57e9dfd53b21b97da66dd771fb (by decide +kernel))
    (s 144 (s 74 (k 8 13 0x26f563e79d55d9ef627af391367bd75dadede7ad5d8feacfd573cee6b6f3d58fbcf557727b4bdaaf567ad58dbebfd45fa16e6b727d59c7fb7dec9fd6726ed9fab38834d767beebf59c63d3cccfb34dd5f63ff2dd89dd0f677f2fa37731b9dea77c83eb3d2ddc76d6f6a3b2aedd640ee26cbbe55d3bd1ff73c99b28ecd7e63197533e81917afbf9adc76d0b6b5b89ecd682cb1d91fc9e9fe9f7cf7eabf9fed87d6371fb79dd976cbaa3db0dd3f67b3ff69f28ecb772db5becff4ffea38b7f61b4cd1fb8ddac756747f557eb38fb73bdb2d31b92db4ed9fab7f24ea16d3323f54711f56f6b7d79d35f8dedd6c936f3d3bea1e5bdd97cbb71bd79eafed37216e4bb2dd69eceee37795b34dcb767bf35967b25b3edc4f5d7b2fba1ea6e42fc6ee3b6a9b (by decide +kernel))
    (s 84 (k 7 11 0x1d759fab38a726e59ed5ed0b655d92fad645eabea9c6bf92ebce2ada16edb675d59ea16e8b757da1d1bf9efa17e3b657d58c85f2af95f5e7e85fb6dd0f65b4d68ed936de7aff8bbb619d7a9bb79fd16dfbaf3a6b74dd96fabe87d1f92ff0fd3bfcf64dd2dd39dacee4b67db (by decide +kernel))
    (s 79 (k 7 10 0x2bf50bee7d7eea06d37a5da3be85b5adc9f4abed396f0d7edbb4fd98dc96d3b735d5beabf5472dfc6b6afd16fadf56373db42da26d6fa89d4dcd595f6a3d8dea0f60ba89b57da16d636ebd2ad23d8fcebf7dd35bb6ebae98d25b4edc6f547efb96b665b92e9e7c6bb259ab3574f368595f697d4beaaecaba79abfeebd7dd27d89dd16d5f699b58ed7f5abb258836afb69eaaed3b67db (by decide +kernel))
    (k 8 13 0x29f50bad390fa65b2ae94e43c7bbb6ec174a7689b5bda274f7b1ff3beb4ecfb6abb4eeaae5fea17d5f63dd2ac75f7fec7673d43d8dd1df9ed9574d728e8ece796fe35b42da26d37b45d42fa2753b6b7b8ee9af57f57ecc7a89d5bdbaf5e726ee8b685f57d996d336cfd42edb7dfbb85b3bda6e4cea6f63be85b9edabf4afb1d8f71de79edb7cabeafb65eb9ed33713db6f957e3b3f6e37b31f2ce9ae36ea8ee3b685b44dabf5f7f1396feff8d7aaff5bc89d5bfa76d03acbf53dcfedfbafbd5bda9e79ec6e51db3ee27aa3d5bfa6e8ddcc6ccb6b5b44ea8fd0bebfd2afc6f63b6aff8eed7fd5fb5ff7eda8f53764db89ebfe49eb9ecf7226d0bee7dadd1fd7eda5fd0bb3df3bcafb3eda66d37a99f4dec77d0b69bd2cecc6e37b3bf87c9bf4cd936de7a7fa37a85937697d2aebcee3744e7eda26d6b6b3b (by decide +kernel)))))
    (s 154 (s 84 (k 7 11 0x28f5d7f4fd3bfa6ea8f9d679dc8fd33b25a8333f53349691dbafe77b2795fb37b4cecbee5fb23b57eb3edf771db92e9a77233ced7fe9bd45d33db1ed16dd772fb8fdc97567f29d67fbeee5fa7ddb6d25b75dc7f4fbf6d933aa39874bee4770fb93ed4f677f25b93ea8e51eafee5f47ed47b2fd8fdcef64b6f3b9decef61f733d9dd27b61dcf7567b4bb61eceff03ab3fa5d9aee5faa3d61dcf75cfb4bb9dfaced376b1db6d0fd3ef9d765bf09ba0daaee47707b (by decide +kernel))
    (k 8 11 0x4cf5472be67ec77de752f59ff05d51d4bf57dc1ee476ebd4aebcf5136bfb2decffe8b21760f32ece3a4dd43da565add66e0fb05b8fdc1f63f16f64b6b5d92cc3b4ae957e133566aec2760f697b57cafd84ca3b91dc3ee9bb1fd92da1f563ecbb91fbf7533b2fb5fec96e0bb3fa0bb67f58dad755f4bee0baaba4b723b45ecbf64b71fb75dacf697e41da9dc97e3f32f63f1f76db277e4b733b65ea8fd47b4bb61ea5fecfb09f51dcced63ac392bab1a13a71f51daaee4f723b83da67557277d97f27d51eb3e97dabedf769fb (by decide +kernel)))
    (s 89 (k 8 13 0xb3a99f4ac85f20c8dd35ea17d33677b4aea2e36ea67d2b216d13713d65fc6e69fb57627b1df36fa0642dbf6e37b13d8dcf3b89eac63bdb57513713d89eceedffb3b9fb46ee0f68db4bdb4f5032074fb681d6afb576e3e4fb46dabed3fa85f4ad1dd65e9dee63b07b65ebce83d5fb46dd7751b267d13aa7b73ec7e4add0ed0fb29f8ecfdb5ada1f59f2be8dea66dfb2df48367dd3eeade2adbf75e747764b64df46f9774d7e8bb42dad63bda2f63faf3f4adafee5ba69d79e9f6e4b695d92c73b9eeca65adc1ed53745d42fa5642ea5682da5756b67638fd366ad29b5beafe83c95f6aea27d5fb2da0f68db98dc1f5fb43edfbaafd6adca7d13a4d91be95a63685d79ea56e9728f52bf05b96dc7ed5fb4bfa8fabf697f3bba5ea6fd532be9efca687da3750bf31d5adb2ed57aa395f3ced2faa3a27a8df57db56e47749b (by decide +kernel))
    (k 7 12 0xabd36eac6e972af51725642faaf4fbe95933697d55fb4e97ebaed1f695d92fa3fdd7ab592b2dec8373db42ea665bcb5d42c4db55ea5e36c71b75ebaf613685f39ecbfdd7eb5b47dbcf557e75fa0eaafdfbef39e7b75b42dd2f63ff25b3edc77557f25f84eaafde7709d8ecebf5bda56cef71fd7efc9642ed5ea0d2fb75fc976273eedd7aaba3fef3b5fdd275cf21764b27fd07685d4ffa4ece7ab79d7aafb41fa4e79dd0752bf09f92ebfe92ed56a0d9f6d57707b (by decide +kernel)))))))
    (s 74 (s 146 (s 88 (s 142 (k 4 7 0x25f5f744fe7fa7ff4eccbf8fcffb9fea5f567757f8fd0fb (by decide +kernel))
    (s 72 (k 7 12 0x4ef64f41fe7b32f60ff35bb4fcaf597ee7a83707d9ed1bd83fcefe6b769fb4ebe633e957e0f739bc8dbff673f17f69ecf695d13b4deace87dde6de7ab3d87dc6f62ff3bd9adc1ee2fb05967b0fb59ec7f5576a9f4dcb7a0f6cbd2afacf4cbf1bd3ffa7e65caba0f685b04dd4ed97af3d91ebfeda7677b34ec6f61f4d7e0fab3f54db4e42dc1f6e3b07f54dcb6e7b761b (by decide +kernel))
    (k 7 11 0x49f5a71cf60fe9db39ec1fd536d5d59fb4e69ec9e83cf3b4bdaa760fad9f65f9ffe0faa9b2ada4f60fed3967aa9f69c69b42dcaf5372a639f97f4a31fee0ff49d83fbe6d3b6cbd3ff957da7a6990b6d3d4de97f4a31fee0f67fd47cf9b4eda3f50b41fdf32a6f2b67db14ede7cffb51d83fa16cbbac7d83e8fed0b651bb0dc1f6c326f58fa97a0f67bb6cec1f53b6cbb5bc59b3de96760bb61b69dbcf60b44eb0fb6760fe59b4bd9a6cb3a7ff54cd3d34c85b83ec9fda7276cfb76db (by decide +kernel))))
    (s 89 (s 131 (k 8 12 0x46f6dbb31da8d9575c36e1d40dcaf59f1c6cff67dda9ea362ad9ce49e9fe3dc85b63dcef53710fe1fb3dd46c5bb42ea6e46d2bb35dc6f657e59d70d3db24ea36cff697b33eb3f56fb49d96d90e35dc6f4cf48fcaf795b42e8669aed5ee37affdaffcb6e47731b3de897dc36a3b9ded2f63f6f9d6cdc7f5b328e9fec3ed0fa4ff8dea4f5b34b6a8da1f50b526e57795b34dcb74cf26637e9a67cc85b7ce9afcaf2176a771bd67d9c6cfb6d9d49d75f4beb1e2adc5670daa6e37b35937a67f8dd39baaea1f5b36cfd51c7bd1bd9ef53f1f6cd767bd2aec7edcf2a756f4b6caf6a9d8bd2ba37f2daa7affd9edcfecff761b96ec8febff1bd9adade98da1741315f547667d70ecd68ddb3ece3691b (by decide +kernel))
    (k 8 12 0x1d7a9fd51fade75fc5ed0ba85d9edcae51eade54cbfb89dcff63b32f63767ddb0ea46e5b6a9d5bec6f55366bb8ee9fed0b71bd51cc7953a7df48d2df0edcaed0ba8ba43b3d8ff669d35f9fe42fa8ed0bac7b32db1f62f247547f15b95ec868dda6ed8fa57f5fdbfed23ac78f7ad9b34c91da7da2f533a7fd65dd4ed9f4aed7f2df5e726ed23b4bd95dafe9fe9ff5ff73fd69fc4ecf7713d4fda1f59f26f4d76938d3685b3fe9a648d13d4ffa4768772bb3feade5fd9574abb31b8bea46ed7e9bb96dc16d8faa996f47f5cf28fd9fad596f39f547795b34daa753746fd0be7db54eade2afc8f52fb3fbabfde767347edcf216e3b6a9d38d43f9ac7bd51dc7f5cf2ded2370fb (by decide +kernel)))
    (s 91 (k 8 13 0x85d87ed0e99cf393769f9f3a7fd2af9ff53fe85bb0d997cd7a79f4cc7fd4fd9dedd7b13d7cdcf6da7771d6ad31d96fd27663456e43663d8bd2dd9cdc5f53f6f9b73ec6f5f3ae7bbadc5f62b705db0fc87e37b17b96da46e0fa9bd8afb3e8ae96ee43707d4fedc6e2f757dabecc7cd3757d38fc76d233e6d0b6a3b82ea8f5a755fe27ad3a936fff98fc5751f44fcabb0fbb6d9174eba41b73ea8fe9f731d73c9bb79ec3eb0da46e43739d8ad07917b5fd55dbaf50f713b7cdb4f5d7b13b79d07d98ed26da7b13a5b767b89ecb7e7747e7fdc5ed3b71bd45fa8e7ffc6f61f757da4d0ff75dc3f64343f69f6e1d5fdc56e5bad3f7ffc5e49ed5fd47b1fb89dbe6d27a7ff75d2dd35d17d8dda8ee0f6a9b (by decide +kernel))
    (s 85 (s 131 (k 7 13 0x24750b28fcd7a97b98ea462ad1bd48ea3ed8fafbd48dcfed0b671b8dee47d23f31947e978e7b13d2cc73fabda77d2f5c752731ecab691d6af95fcefa75b63ea4ece3727b96ea4e35ea4e91e9efc9b685b98e9e6cf3a858d7e97b99ec3e95fc5e4edbcf62fa5bb8ffb2e38ecb7e37216d2369bb9ded2f63f6c7d42fbe691ea17e7bf6da8367db9eec7fcafb61f95eb3fcafa45f38dd06df3216d236a9b8dea17e57e57da4ec6e42fc3fd47506d53749d49ec8ed8f6e1b (by decide +kernel))
    (k 8 12 0x2a75a71dfd374565fecef53f23e8bcd3b8bea8f63f6a9b8fed4ea4ec5ee4f713b54eaa74ef2169edc8757f721d98fa468ada1f57ff2ba9328f657e9ba77717b7ddb1f647f21d8dda6f53f45ecafb53f93ec87e7fb2bb3ddbced47a9ff3dea5e95dc4ee0b6a3d8beaa7547699d51c4db8fdcf75a7ed3d51db2ed47acf9f3aa9f9edafe3de9afd3b26ed0b6a3d63d3fd89fd5f6477339a766bf38eaa63ada6f553276cef6ffb8ee90f643b2b99f69bd9fec77d5366bb51ec77553693babda175c3f49b48ea3e70e9efd336d9b9ee98fd274ffd47ac7ba9ec6fe27486e3f70fb (by decide +kernel)))
    (k 7 10 0x8aea5f51baa3f8adbfee1f24f5d7e83d51c939e7707b4fecafe0ff2fd87da776dbf05d9adc1f677e79f70dbcee93a69f6aecc6cf3b2baafe71b8aec5e90ce1b89d9c75371c76db669f42eb86df3b1db9deb567fea4eabdcc6df770fd83c69d3afbffd47f13b4cea2fd0ba999376a39f771fd96cebd4cd71b4dea0e43dbced536bfb (by decide +kernel))))))
    (s 164 (s 131 (s 138 (k 8 12 0xc7d63ecee93dcaf6874ef64f6a9facda7764f27f567aa9aafe55b94ddb6dd7b17fa1ec9e19dbaf55728e2fd9d654ea7651fadef13697d2afaafd675075cf5b654db3f4d3ecfd98dad6d2fa9fd3dc7fd2eda364fe8b6eb36b3d0dfacf52f6c796b4c6cdb669d7becc6d6bf6dd54da5e43db3f553f51d87ccf967655d55dbaf553e87bbad9c6d53a8793f51f52f147d6365fd5bd35da0d97f56f27fc0b731b9ae9ef6674ae9ac87b99eaa74ef727ae3687d98d9ff61f25fd8f5d768faf3a6b757b6ce9ff61f25ed0f781b2ad97f61f2cf547ab7ba3eaa6cdb635db4fb3e54ead67dda1ecd3685b (by decide +kernel))
    (k 8 13 0x16fa6df51fa5e93ec4fe4fab3a47765b36e95691faafce3a67d7bd23f42dacee47ab39efe85f51dadf51ff0ff7dfa76e6b6abd91eacedc3eb7a27ae1f2ecb5b3cec3fd6f2cf4ff48fea3685b89ec8ea8f9c7ed3b1fdbed4bb91ec4ea8da16e63669d91fd47cf7a97f2adad752fa6d967eb5a47f51b38dd6f5ef52fcf7b23fa8da16e6b70fd95fb1e55fb874c72cee47f2bd95ebaee2f739b82dadf5c34fe93d35d95fc4e9aeacfe1fe87b87ec9e87ed76e47671b3ee9b7d671f756725ecffab7f4edc4f6b3ea9b6adca6d47af9f59ed6766bf33b65daaf5472ceaceade54dbcecbfa759d775fd51eacea8eac675dcaee2f733db3e97e63da7f64fef7d54dc9f52f727d63d9f6d37b27a636abf51ed2fea3e97d51cf9b59dc8ee83aabf51eaa7e5774bd95ca3f8bd9c76a3ea3d5bdacee2772db (by decide +kernel)))
    (s 137 (k 8 13 0x2a7663a85bb0c9dd8aecb6bac71b96e9567fecc6dc3216cdbab5a8faffd98da16f0b761913685d45fc5768f2a6d17a6df3ce9b638dbaf4f71a642da8ed7f705d96c71f5ad05d8bfbe65bdcbed2fa6df44fcae55eade5ad75b96ee17dffb43b59fadf4ef6b3d5ad2fa57671b9eebe765f3ff4df50ed13673d97d21da1d9ded0b785d82cb3f96fc86b0db2ee43ab7d54eacee5b697d2afcf7643eb5b7fecafe5babfb54dadf6cbea9d96dc16b0d976d7fb2d9b3a8bd51daafe2bab5b95dc5e54e9b7517f619136bf967671bc2edd75136a9d5bcbfb9ecabd5bcb3953a77b5fd2ba2b6a9d45fade96dc1642dbcedd7b43d5ffcb7663efff7ccb7b46ca3b35ed676437299536d5b (by decide +kernel))
    (s 135 (k 5 7 0xb5dacd35d5acfbb59ec7e7dd65d90fdb6df7ae1b9cdd7762be85d90da17643f2fbb2ea3e90fce6df7eb7b (by decide +kernel))
    (s 130 (k 7 11 0x117d91ebfe70dcbe90ebdfdff32ef27a75a7fb3bb5aeb4e75eb4e4ddc86f13a7bf38f9a750b715b79dacf6afa7bd79dcaed6faf3f42fa175e7e85d7fdcbf6bfb2bb36ddf7e73721b9cecbe8bdbff6cbf2f9d7acbb3dea8f5676f3b91dcc6d6fb43d59fa8e65d9d767732fdef6f7d3dfac6a9eaafd634b6da7b3fb45eadf67f6b3b69ecfe2ecb7d42dc86de771fb (by decide +kernel))
    (k 8 12 0x1e7a77f3bed57e5fe71b51eb56edfb39f90dbcf6434af673487663ef3b96dbfecdbad39d7b39f97d2db7cd9a750b227dffe89d7fea6ed53a71f8bea16d7f6fbbbaeacf547eb58e3759d9afbe7d6f216d67a878d3eabd44dcaf6eb6b3d5aebdfe57671b9de9576631ded373df657685ba1db2ef13a71f5beace42d9c75a7ab7f44ea6e45da16e3f68dd9deac6cd321f517f47f9ac69fb6da174ab4ef6db71fb55ea2f567671f55eace42dcc6def727d34edb6d53f31db2fd063bea6ea5ecaed27abfbc4d9c6e7fab1f55ecc6d53ab18ab6a3d4dc69b42dbeede7715b (by decide +kernel))))))
    (s 152 (s 89 (s 131 (k 8 11 0x13fa7f8ffb3d88b69bd42fbdf59fb2bf8bd1bb3fdb66d0bb53d4dd09d38fa36dd76cbd8fc85d8adca68dda37493ecfd65fb66a8dbded6b67bd3deafee5bae193f69fd6cfa7f50b6cb8ff72dd9dc85d3ffbaed3fa6ddacdc6ee2f705d65fd8638fa668aebde8dd0990b735b48ecb696ec4f6cb73590b6f9b51d9c76bf237cbba8dd38db86ea7a71d96ed7ed1b751da8ec26b6da6ee5768dd4dcf9b91ea1762b69fd91d3ba37735b4bdcef5e7b41d42dc56ea7b059d7f7dda8d2bb9dd17b7fec7f527f3bd3dd9fee476c7b (by decide +kernel))
    (k 8 12 0x237b43d46cf3ba3eb2fd17b35dc4dbcece3f35d79fa16e2b685d8fcd3d4fdb2fdab2df5ab45edf3743d5bfa6f647356d47ad39976d5d99fcae69ec86de7a89d69fb2ee7f713b69ecee51ea8f6736f3a5b717b65ecff4e3e859e7715ba8ead7d97f51d51ccbf96d2bba7ea8fda7b59b9dd17b69ed975c3721b8ddbfee57b21a27a7bf90ec8e89ccbba1dcef5ffea3d96fc5ed97b23b9cdcff6a74d75371a6d47a7bb79dc16d6fac7d51cb7a5b6e799744f63747f65768dd69c65b96eb9e45eade8fda6ecd772dd8decf6e37b67f7ccb7a5bb359a74aee73b3db20db9f4cb6a7b5bec7fce3a2baa7ea3a7b4e7653aa38e372bb65db2f60bf2dd8bdadf5e7685b3fdbcf527709b (by decide +kernel)))
    (s 90 (k 8 13 0x20baebf75ec1ee13aebd83dc6ee0ba9bd7dec4e51dcbece7a73d75fa6ed2fa73957751d6cd15d9ddc7e51dc1ee3bb2fa6bb2fd8adb66e67b27d51dc7edcf46ee27b59da1d1df7fd9cf547f35d97d89fa8ea16e2b707ba8ebfe91d3dd91ecd6e5f709b83ebde9afa6e67ec9ee0b6cbb95dc7f5d7f3bd7ddc1fd8f69fd97c85f8afcbf63b4169ddc1f63f6a3d89ca3d4dd1bb84ebafcffb1bb51fc1edcf717b42ec4e9eecf7637ea3bc4eaae2dea8ee37eb7b31eb9e8dfa6edff743d7bfb2fe0b6b7da1fcbe4dea2feafab7b8dda17e87b2f9b3acba37699bb2ec6fe2f4e6df7721b (by decide +kernel))
    (s 91 (k 7 11 0x417637b07b8aebeee5fa85f8afb4f60b713d69d1fb75ea4e79d1393bef3d8dd13947739d82ea26da772db8bdc4f4dbaa7f55d13f8bcd3b75ec5f5a7687d42eaaed0bb1db89da76e2faeb9f717750ba63b8bc85d55dc4ed476f9b42ea7e82ea6ee37afff9cebefd2768bdb2ec6edfff059e7761d6ac8bf89da76e9fb6dd44dbff65fb05bb0dc775ffb65f82dce6d27a8991fa7fb49e95636f9e6d336d3b89ea4f6773eeebfa85f73cf3d96da2f5e734ee9fb3d9ab39f4b7596e376ffb79ec16d47721b (by decide +kernel))
    (s 85 (s 77 (k 6 8 0x121d8beb56e2fae1d90dbffdf746ee43a91a57f17acf1bf523effd4bd9d6de7673d8de96edd746f5d7246d23b1ff99ebe6d2f6fbd4fec8ed8f707b (by decide +kernel))
    (s 112 (k 5 10 0x127d36d57f99c9df6cd1dd82c6dd38f9cf50b715b51dcafde7b1fd91fc1ed8f71bd8deceed0bef3d8dc99b7fec17e73721b (by decide +kernel))
    (k 8 13 0x45f5f3367e37b07f7dd17a0fb65f7cda8ee2fafbd83d15b63dd4f657f619efefbd8bfb56df7b09a37699da1e9ce42da8fe83a97b83dd87657efb9ab42762b45e79dcaf637691d36c8590ba8fb94ca3f95e9d665ea1635da5ee3fb3f98f707b38dcd6d47a4df49c9fd65db668ad07d89cf9a2f4b6cefa899f3ad9f39dcd75f341fd23685b65e9ef5e7ecba736f3d8dcc7d24fcd75f3707b42da1752741fd8fe99b2adc1f51329e79ea9f627673d3ad07b44ea4ea1ca3b6cd2bba1ecd64bd07f7cda8f5b345ede7b099f74b763f24e83db1ece3727b90ebaf613717a2fb43f7fdc876134569decffdf3b21b96ea7fd33b61b95dc4ecd7b13fb0ece690dbfed9771fd84d09da0da2762b487cf76f3b44ece6b2fc5e35ec26e376d3b (by decide +kernel))))
    (k 6 8 0x49ea168afc5764348762f4ced3769bd4efc575ef709a6b721d82fc2695ec1edd772bd9acf3a2bf27d8bdbeedcfb17a0f4bf4e3727f97ebce8bd219c3713b (by decide +kernel))))))
    (s 137 (k 8 12 0x91eadf63f747d84db4f51b4b6da7a85f5ad1db8fecbe97ecb6cefab18d7a93b8fd1db54daa763752e55ea8e8ded87d6b6e1f4cea1669dc16d33aa9953a85b69eb2ee136a9d7bd1db58ea37ec3b1b9a76a3d8dd07d55face6adaa6e5b72bbb2ec9f6bfb2fbbadcbf6ebea990b6b7db2ccbd24fdd6cefab7f54fa16e3b6f9b54eade37cf38bbf1bdbafaa7dab71dd20ca9f4ceb86e37ed9d4cce1f79dc775ab659bb6eadfd0beb5d8efa66d13691daff9afeebb43a8f743d8ddcef637b1db87fbe65bda476dbaabf65fadebadb4eec3721b (by decide +kernel))
    (s 131 (k 8 14 0x237a7fd5bc49b4cd23d8dd39b7becfe8ffd2f6a348ed97b35f65eac655d2bb8ddb1f597b2bb9cdacf58ff23d51d9f64cd9b6de7b3ff8ffd47647669d70fa468ddc8f637266d97b39b5ada6f58ff59db6fcaed67aa3f8dea6ecd3e97d3edc8f6372deabd3b923735b42da4756fa91d59db5636ee46c836b3d54c5df6cfd67553ed5b63e9f64cd966e73ad5923e89b94dc8f557ab199772bf9fd2db63ea469cfcaf50b735d8deda6c93f3988371bd54fad64cfc7f657e7fd4bdbaf557b1bb54da16cb36b5d95fc7fe3fb41d65dcafe37761b84db2f523a91d91ddd6df7b1f8fba91a47685b65ec26d97b1ff44ea47d67e97d55dc8ee5b6f9b (by decide +kernel))
    (k 8 14 0x287b21967b43f96dd47637eabda5fa8ed97f1db79ea17dffaffd8ddc9e65dcb684da3f67326634ed67d6b6ebdacd35f42db67d67ae19ffeb3d58cebb65dd4f6b3077e5b71bf9feb2f65b761f48eb2f5c3739b91dc16e5fa85d48eaa7e436a9d94db56d9fb53f97c99d59faae6cdb9e8ddc3ed67b299c32675c3f21b7ceccf65771db45ecafdf32cf597ef7b73d2fd65faaf65728edd7709b3feacfdc346fe57f35d59fc6fd973decffab7a7ff77d4ccd3d8dfcfeb0dcaede7705b91eade9cec8fdd74e7643576dab73bd84cb7967f41d84d05a876ebd9deaced0ba91f51dcff6c3f53f59fc16d33b29b9adc6ee1f71fb9feb2e55eb2e69d21b44ec8759771dbafebfe55ea6ea9daaf4e76f9d51dcd765346fdb371dd5bec77547743b51ecbee77743d97ca9f75ebe651da4ee1f6fbb (by decide +kernel)))))))
    (s 146 (s 56 (s 70 (k 6 10 0x31f58fad3a57ad3fa4ebe649d07f4bdc4ecafa9ff7cfcc75d7a53b9decaed3722ee77b1fa6bf1bb4decc760f6fdd83fbe6e5b6a3b59dbe7693b2dd43cf9b69db3f537af9b4fd31d9ad13d7cdaced476b7b (by decide +kernel))
    (s 84 (s 62 (k 7 10 0x1f7b17f67ebf7d3343ed9faaba0f65bd42c79b83ebafda743f46ba91a0f6c3b97dc5f537b49af7e5df4bea7edb3a73b83da3f6afec3d95cd9b8fd0fb5fdb6750b43f567ed9f42d53b93d2bf4fea5f5b3e85aa7727a0f643d87e95ed17a8bd2ed9d6d7f713b (by decide +kernel))
    (k 8 13 0x1a74ef1e647ec4ed17a9ba5f74dd89ed5eecb3af4aff3f97ff07d89dd86e832ff4f3af3ba2dc6f44bf0ff61ecafd7fb57b96d07b4dec1e51fc4e9decae89ec3eabdafeec3713d8ac7fd75d13d96ca3b83dc5744b43ee9374ddabfcafeafb75b87ec4e95ed2ee7fb75bb0dd06b6d9a6dffb0faaff0fda0dc7f627b57f9dd75b35eb4fe57b3ba37625bb0dc76c93a45a7fb15f89d5fd51ed5eeefb3bb83ddd6e0fb07d41da6e12daaf50f057493643d67d1bf51f916e37a3df51e92612dd36ec3691b42dc5761f4bfe1fb3f97f72bd4ceafee276bfd83eaffeaf72da47abfda7dc8f6af6bfd9ddd86e1fac3fabedefe0ff91d87dafee93669b2ee90f52f31fd47713db0ecb6e3f29ed23675b (by decide +kernel)))
    (k 6 9 0xb3d75fbee95ec4ed3fb4f96f1f7567707b97ec4e5bec1ee636a3d3ed39b97e9d76c3e85d98dacf50be09b82db1f517117567e85b51dcd6c9ba55f4bf9f7d57a75b40fa4758fa55b49f9f7cf7aabf63f9d6e6b699b (by decide +kernel))))
    (s 84 (s 66 (s 164 (k 6 8 0x75e9a76575a67ddbfe75eace89da2f567ed9d75fa3ee1f6b3d35cc38d3eb1d1af9e6d3fb3fdb4f976d3fa878b36c3d34de56d3fa9b9c3707b (by decide +kernel))
    (k 8 14 0x9fd59cf9a43f13d87d57fa8dd7f6db5469feb6687dbe659ed5ff2bac3dabfcb6a6dc1ee7bb23f7ed3bda6fc1eed3611bbcdc1f4abeb1f4deaaf683f07b96ed36cbb72fd5fc99b35e97637ea46c5370fd89d1ba37b21b33eaafe0feb1b75eace6ceaffd9f6abd2bfa7f51718ec6b6f988b71fd1dfc7f67745fe431bec87aebf67c47b9decb6a6d91f5f365db1cdcbf63b267cdfaafd59c99b27dbaf53feb3d4cdafed33a87b23ed5fe7709655e886e77b0f99fb07ba6dbe62ed926e7bb13d29dc874c7e9bb41ea6e69c8fb57ebafd873f6e1fac3f59cc3d4ddc1ecd3761b4feb0f4d368bd55c5db8deb0e8dec7ee5b50760ff219b36d9d61cc3d2dcab823769babecbf5ff6cfd2ed35d9fd3db83dd36d0f707d4ffc7fdd7a9ff10fa76cf3659b (by decide +kernel)))
    (s 76 (k 6 9 0x73d4dfabfcefaafa3ff61d6cdabf65f657b46d1fd87fa4760f6aff97ea7eb0fb66cab6d9d75eace90dc4f67bb07b96f9dfe0fb2f9d7b07f4fdb66ec3635b (by decide +kernel))
    (k 8 12 0x25f63716fd2fa9195f6abf89eacee77a69f94eb66d87657d4ed07f67c41f9dec1fdc3b07f7ddacf67bf07a27749b2eea3643c57d53cc3f34dd86c6b65dd39cabf5fec4fcbbaf9b96eceebcc69d70d49b83db0eceb6b3d90fbfe8bd3fd3bfafe59d13b2aeacf563f4ba9f6afda5fc8ee5baaf9b31cee0f68dd96f96fe5bb61fa4cafbb0e9af693655b7fec6f5d7157567713b9fedb64dec9ee0f741ba2e967dfbb49b94d9d765bf2dd4dea5e2adc1ee9b741dc8c41f7feacfd2fafff89da6f627a97b83dd26e0fb138efe9bd20da2f4af26f5170eecd3761b1ad976de76abd5fecb634dc1f5e7e91d83fbe693e95ed576afb57eb6696eb6653cffda0d07f41dcef59fad9bc8d906cd3b3bf8decb6d63ad9bb0dbf75d7eebd4bd13b75ec3ed5fafbf75c83f4dd13d58cabb83dd26c6b68fb (by decide +kernel))))
    (s 88 (k 7 10 0x15fb07f55ea47d1f24f4ffa8fb28dc9f5e7f05f87c7bb40ec9fd57e8dd9cec9ede7ec3927707b63db4f5ffa7bb57eb1e93fc8f483f1795fe9bb93ecd7cff707b4fda4f60fe7f91b31fd0bb059a76b3b6ceb4fe27e9dd7dfc5fd1bb13b47dabf537ec7d91eabee6b73bd97d1398749ee0f6f9b (by decide +kernel))
    (s 70 (k 6 11 0x9fd30ea4645ea5e4bebe6d0f691d83eb2fd3325ee276b3b79eb4e87c57f7ce986cabb07f63fc5f5f3679bafed87cb352659ed87d27b07b8bdbf75aba59fa4d45f3aebf6e7b697d3af9dee0f3e6e276afb (by decide +kernel))
    (s 78 (k 6 10 0x4fea0f52726e89e9dfdf3693d75fbeeafec4edfbe7fa2fb13a27b05b69da7ed5f71dd89ec87cf31dfdf36bfd69cd5d23da4e79eb562cc77b7eeafe42da2ee0babf8f3a99d2adb2f5f3a85b30dbf6dffa41dc2f9dfdfba85f65d2bb89db4ed3f6abb (by decide +kernel))
    (k 8 14 0x4bebe683ebe7e0bb17d40d95769bf21b14db1f5f35076d34beed3b05b87ecf76835a675dbe690da075a7b13f7cdde6dd7af3a0bf35f2aebf675fc86d1fb139f3791b20dcf760b4d7dfba7bf82ec3e63dbf753f721bb0dabed3fa6ba27a819f35e6e6bb07f4fcf99f3a79b7cec5f61f3aee43769d82da075a7b27a27ef9bbcda7f53fb4db67d1fd40cebb7eecf7e27ef9bc8d906d3fae193fb05f9adbaf517ecbd7eee16d3727ee43761b55da07673f05fa7eb2f4f74aee436fdd7cfc4fef36e1d9eed4fdc34b7e0b71bd9dd05f9adc175fbf05d96dc3f5373f642dc86ec36b3b4fe957dd7a97d4febaed5f6e7d7ed35a8b39f69b6b3b55ec175d7eafb4deb4e55fabe4fdc3f60bad3b7feb9e4ddaceec3721b4bea4752f2ced23a4df57da06d0ba9790ba5df55dbf75fbb13b32ea162edabecb3699b (by decide +kernel)))))))
    (s 152 (s 90 (k 7 11 0x9bd82cffd65fdb7ca76b7d89d3db8dea6fdfff05abfb159f771bd7ffadfe27667b7beadf5ef44ee876a3d51ebfee0b3ff5ab6abd3fe90fe3f41766b6a3b40dc5ee2bb3fd65ebdee87effb9aea6f627356d0b3df66bf3fd9edca6e0f717d38ecd665dcef67ff35f83dc16d676ffd6afbdf60f6c7b (by decide +kernel))
    (k 8 13 0x243af9957aabd63dc1f557ef9b38dd5766bf27d36cf9b55f9df62fe65d89fbe6d6f6d5b5beabf547f3bdb6fbded6fa9fa0b735b2eea8e5bfb1e7feade59dc86d47b65fb2ec7ecbbab3d32dabf56fab3b1cfcf6e277179f3685b8eecd75f7b1dbc8d9b7d5faa3d57c8bb8bfaaf50741fd8f675b8eeb874db6d9d7dfa7f69ba9ff5bdc4ecf7a9facb697d70d05b90dc8760f45f56727e82dcd6d0b699b5beadf5ff73596fa85f8ad99760b705d53cb7f89ebfe82cabb55eabe40dc5eeaba5fd3dd9de65ec6e69dbff637386d57ebfa6bb2d947b05a0f45ed5f705d83ecd6d17b13d51dc5ed6f69fb83e99756ff13b42ecd6e27b6dd5bf976dab6f9b4edc5758ff07d40d17f8aec5760f6c7b7ccafb51ec1fe5fb13a2f665d8bfa8f5ab7359f36b7b51e997cdbf13d2eea667bd956d6768db (by decide +kernel)))
    (s 124 (k 6 9 0x89e9f65bec76d0beabd2ffb5754f6d5d42eb567beabe9add06d97b7590bf39b83dabf56feafd7eda17e27691b3aec3f5fbf35b6ac8db (by decide +kernel))
    (k 8 13 0xeba9bd5bd1df3ac99b48ebfe8dea9e87dd3769bab7b51e9a7eefefdb89dc3f63bafbb51ea665bfa5f4d3efdb89d99ecc7aa3f53d0ff51eadfd57afdb89dd0ed6b6cbd65ec6edfff3bd7feb2fe37705b7beb676376d5d73ebf6d4f70fb41ea9e75ca7d90d1d9ff729d7efa6648ebf7d6b68bd48eaded0b705b9bebf764746e53dc3ee3f73bd5bd29d87dcb764773bd5bce1d9fcc3d9dfcd6e37735d9dfc8ed9773bd5bd35d9dd23b5bee3f55f4eee6bf1bb41dc1edc3afd9a746f647b05b7eea1760bf71bb0dcfed0bab5a0bf49b51ea467fcfd90beb5a43713b59dd175fb34fdfbaafb32fbf7523e6dd4cdc16ccbb07f9afa47dab6d3da4d1bd8eca3f57d13f90dcd645cd3d90c91d90fbf6e0fb05a6b65fb42da5f5abefdd83fcd6d1b69fbafed0e9decbf6773aee5bb23b83dbef63be9bd93d49d83fcd6e536abd7dfbf6e1f6c7b (by decide +kernel))))))))
    (s 90 (s 80 (s 93 (s 76 (s 140 (k 7 12 0x1ef65f1c7547f13aeb7218c7a69d89daffdffafd8d3b37d65c3db80d2fb27fcbf57f721b45da8f63bef7d8bcff91765fd7ffa9641da2f61f2fe87ec6fe0328ee8fa658bfeffa473deebbb1bd7ed21b89d9eed6773fd8bd2f8f7f13f84ec1fd4767bd97fc4f4f7b43b91dbdedcb721d32e9a7defb1ba1f4463dd9c6cf7b0ff8df9a75fb76db9eeac7637f2fa1f669d8de9eedfb737b34e9bfe37a83d45c81a5f70fb72ec26e276dbb (by decide +kernel))
    (s 128 (k 6 9 0x9aecd7647ee5b89e99752beb7ba1fb97537a8bb97dbf64ded3f5375e6d2bb1d91f71bb90dc6f63b4bf637566e47b1ba13723d73dcbf677717b (by decide +kernel))
    (k 8 12 0x25fb1df97ec3edfb4a761ff11b7febff597717d88dc26e57a5ff9afc27e23257657ee7d8bdca6e0f711d8bec76db7a7ff5bd29b89dbff517ee5a13b2ff3fce5f97ec27d6f1fe34ebf6db76fdd90dc4ee37b09f72fc1edf7b1df84c7ff7ed2fd6dc7bd59db86dfba659fbae19176e5d6dc7fb34dc8f60fafdb89eb86d97b079cbe7fb39db975cfab3b4ddcaee7b71bd7efbf76c7657d31c7b917a69b73e9ee39d9c6e37b07d7fec6ee7f6e7d38eb3edcfa81b83ed0e38fb867ec7bb95dacee37b1bd7edc4f4cbb1bb8dec76d2b743d97d35d7ffc6edcfafdb45dc86d47a95a37f1dd32fb6673ec26e57b05b97daff60ba83b3feade89dcd74ff2de4adc1ee2f671d3fed0fe6b46ed6f427d17b2fd8ddbf6db7731b (by decide +kernel))))
    (s 91 (k 7 11 0x1bf627f13d3fdc5f4d3f19d83c69f51da0ece7b1bf89ec26cbbe8fb8bec27e3742762ff31b90e9efe27691f3bec663deb3ea9ecee8dd3fb8cfc3ee0bb3ff97e96769b6ddd54dc3ee27683b6ddbff663afbb7fe9ee83da0fd63a8fb72d9df613a7bb58d13d87e97e51f9dee2fb09f2cc7bb48ec5fe13e83b2edcbf62bb07a1f717d83fca762f44edffb31f31d9eee63b3d9534267ffbef61f487cef65bd83da0ecd3695b (by decide +kernel))
    (s 82 (k 6 7 0x1ff687e69f7bec66d17a35f88c7ff59ea0f69769ba33e71b83d99f47ba8bb80e9c74d345f6db749b94dc5f5b7207d17a8bd34dc86e336fdb (by decide +kernel))
    (s 88 (k 5 8 0x7fd3dfc1f4f7e69fa4d9ff4c7a7bb32c7fd40dc26dcbf11d3ffa56e93b09a23a69d41dc66d47edbb (by decide +kernel))
    (k 8 14 0x7fda1fc27627f2b9c370fd37fc66e23b11d8cdc3fd4fb19f8be93ee13f19d87dcbed47697d87f9a7663527e63b1da33671b8be9a7e7bb31a53665d8cd9eedfb68bd45e97ed17a838d36e7d33ecbed07a41b21e8f7d2f1c7d2b1c7507669b51d97f517b19b84e9774bf721d45f93fd47467cd3671b88ec17d17e958ff6cbb91ec27dc317e3feaa620dc27553efbd70dcbed1f683d65fa5f4ff3975076a3b8eeb97d1f675b65eb6763b41f523711d88ecafe1f729d83d9a6d67aa3a3baa3d84d97ee0fb09923735b38d9a7567f2bd51dc6f663ea3d38dcd6e2fb0f8d3b2bf83dd0ecff71bd95ec46dc36bfd59ecafd67b1bb7bdcbf687edbb6dea5fcd3a83b51dc66cf76cfb34ec47dfb4275234d7deff13d83cfdb51ca9b8de8efd2ff1bda1ce1d8ced66defa8ba87711b3ddcaf61ff0fd40da8edb76c3b (by decide +kernel))))))
    (s 97 (s 109 (k 7 12 0x97d98d23997afd997b058f7abff9ffc6654cfdb21d98f60b3f753b68bb89dbf75abafdd3ddb2e8cdd6f62373ff4bfa775476fbb84ecbe88ebf63ddbf7657f1bb95eca7dbbea3b89ea2ee53addf45c57b94ea5f5174ffd67466ce3ae792feddd51dcaedfbb1bd45dc4ee6770fba2eaa767b711fa4ec6e9fecbe84fb2ee7facbab3b49b22fd0f503691d54dc46e3372fd65fa8f613705a636f7b (by decide +kernel))
    (s 84 (s 149 (k 8 12 0x51ec3fde7b2fd34ea8ece3a9bb83dd6ee23af3f9bda8f65fb1bb21fca7667713b34ec57d47efdd4bfcfeceba87f94fc4670f9374afe3bd1cc458eb687f34d99ee23a4dd83da5f57faa3b79dc26e13b3fd43fa8e88da1f4d3137d7ff2fa0f707d34ea8ed9ff11d5ff977547733b87dc1f51344ed17749b8dea1f547f4bb67fa8f5fb36763765fbacec47d03b4bdacdc26d9fafbb84ecce87dd26d9fa87f6afbfe94ebcee6f697d5fea8ec87f29d8afc6f67f733b89dc66d23b11f88ec26e1fa69d43d07f67ec3ed47647b43ea8e87ec4e6add2ee27a91f4bf9d7dfb73db (by decide +kernel))
    (k 8 14 0x89ec47677466e67f13d87cf7a5370fd7bd23b8ceb3fe03a89b87ea8f64f26fcebb539f7715d45dc1ee13b27f51ec8ee036f7d94f97f52f2474ebecfbacd9d74d3719b26dd3756f22f637356e1ff19f8cea6f51749ee3741eeab6cfd51fa1645ec6e6adc3fe37affb80d1dd42fa1f513356dfb3eee13b23d2fdd5f4bff49b43ea0ee0341ee7b735b7bebce7ed15f43ea2688dc3f4d3afd90b446e7b75bdadecf6df7a8ba93707b7eec57e3b557e7b1d7d03abfd88da26e27635d26c85f5bc87d6afc1e45fc1f50ff13a376d5d4bf9cea3fa1f59f6fbbbfdc3f50ff139abf47d5bdd2ed2fb338af3f6e3373fb88ec3e42ec6fe233f69eda274ebe81d44fbf74eb73db89dc9f5233cf5fb22ee53a91f8ddc06ceba91facf9c761fafb90f64df48ecdf47b6cfd26d95ec9fa839234f63ad9a6e33721b (by decide +kernel)))
    (s 79 (k 7 10 0x46764341f5fbb3fb21fc2695d9d766bf09f3aea075e7ecfb8cd977cebafbd67da1ee3772bd84fc6767b487eb7b01a0b6fbd90fa1ee37673b42ea6fe3746760f46f53741e79dc57653ed5b9ada17633f1bfa4ecf64ddc86def6e1d80ebcfe6bb07b1cdb3fe67b279e7e85d43cd9a3774bd79fc67637721b1decaecaf68bb (by decide +kernel))
    (s 89 (k 8 11 0x5fe9c76034af6276bff83dbfe2becaf5e7ee1b27ec1fd3b33e38dcfee27b13daddc1f633ee1a8f6fdd7ffbf7627713d40ea1e5fdc1ee67697b7fe907667affb89dcd75b3acba57701a0b747d79fcffe0fa8bf67da1ee37707d31ec6ed0fb07f4ddca75fb63bd43f9c7e37a87f3dd19ba1ecafe234af60f687d8dda2ed9f69bd67e9c7e0fe69f45dcef633efda27711d83c71f7ec8bf83ea6ee7bb35f91d35d9ddc6ed0f733b87daff5c33ff637f31b89ecff627f3fd89d33b65dd5f5973ffe1f43f627486e3767bd65c57dacfa06a4dc46e33733d91ea6ecf7a71a53f33ad76cba53a71f9fda6f50732eaaeca7e3352638dcd6e0f6f7b (by decide +kernel))
    (k 6 9 0x3ff6374c7e031a74734af4af711d44dc9ee93b0ff34ec9edabb1197f6778e3639d2ec8794b3ff657ef7d7fd31b34da6ecd3b01d94dbf6ce3acff80fccf627663da3fddf637ecfb7fda8f59ff0fb8aed0fd97effd79dc3f62746edef719b (by decide +kernel))))))
    (s 101 (s 114 (k 8 13 0x223b098c34474d3709d38f9a7e231ff537566c4b6fbd3aec26ce3b19d88d9a6c77727da6ecf7e87713f84fbef4e3f11a33681b22e98e3ffcf75b7f19b90ebde9fec67df7edbb3ddbef60f26f623f49f59ecf7e274be83fc66cd3701d9afcef633e7fb31ea6ed13687b6adc7f603ea3d80fc8fe6bf27a1371bd93ec6eaced77d1fb1db99dc46def6b3d98e99f4d3719f51f9c6c9ba87f57ce7d40f9d633e9a6d4767fb83db3ecffb31d8ddb6f50f467e63efbb41e9ce83dadee4fb45a6b427e0bb1da87b078ffb13b84dcf6df7b13d43eb57e0f74bd9ef98f67f4d6df7669b7dec76e47b13f84dc66e27b4585be87d44ec8e89dc26e03699b (by decide +kernel))
    (s 109 (s 161 (k 7 11 0x2dec9fcf7f1fa3fb09d82d4bf93dcce3fda0764ff19f82ec7ed17705d4decaee47b09f98d9ffdcf731d8fd5ff4cd2ff8feca6d67b1ff8fecf6e63416d67b3f90fab3f9fc91a33711b7bda274ffb49b8eed6694d3db7bea0764fe8bb53ea8ed23a7ff91e9eed5f719b7ddadf513f47d53d19b3dfc27653b098cb73df3dec6f54f681d2dfabed0fa7b967689ba6ed376436aff93fc776474fee3367fb3de9ffe7bb3fd8cda07d0f29ed17713b (by decide +kernel))
    (s 106 (k 6 7 0x97ea2fcffa97f9fdd3764ff27d99ecfedf7731d8ddbf6e4fa8bf98eacf4f7466e7fa65d40f9fed136fdb89dcff627e97d45d3ff7dda275ef711b (by decide +kernel))
    (k 8 13 0x98ecc7623b138d3749b9eec17e2344e89ecc6e23a91b94dbdf523447d0fa7b9fbf13b67eabf4f7683d25d3fd97d278f7697b7ddc66d67a9b95f39f55fab3a2767fb84da674f71c7e5fe75d98f9ef52f659b22d19d9ff9ff55f713b90ecff6bbf19f22dc9f52b711b9eec7f6274c6e0b713d9eec16e37426de7b27a3747e79ea5fe374aee4faf3f22ec67def711b67e9a767bf2bb8fecc6e0b753d3dfa5f64f719f7dd9ef52f22e8debef67f721da4d27b3fdc4ec1f759b88ec4e34fc17533713d82ec4689d53b73d29b48ec47d5fb13b9fe9ee3dea5edf7719b4de9ef55f713d3deb9ecff67fd89fa5ee136f3d9fea1fe33ef7b88fcaf67bf1fd98dc16d5fb1bd4bd09b9eecae82dc4ee23aafd9ffc4752ff33b93d19b7ddd66e37b27d8fdc27e13b338fff1fd57dbcee63b05f48ec67e236f7b99ec8e99ec9e8cdbeef0b63bb (by decide +kernel))))
    (s 89 (k 8 12 0x39f503f2bd57c7bb3dec47657e65b2ee8e67be9eee63a57d43fc26d03735b38dcd766ba45b8efd276431a6e6bb238c7a41f38d658af707d38fc4682ec46a1d9a6d03737d7bfbdf5ff7078f767fb20ecaf663ef7f2bda8f48fa839ef669b9becafdefe7bb31ed2760fa81b90ed96cd372bd7bf9eeebba71d9adc76d0f719b39e9fe8cf97689f9ff5ffea3b57ec6755ff13b3ddc1f66bf31f8cfa9f4ff22fcffb07f33d9a6ccfb1b8c7f35d8df9fed13687b6adc6f5fff43d7bdc476134afccbef7d45e95e7fd94fe37afff32dc1e9ad9c6cdbb1dd34c61b7feca75ef657b2fe90fe3ba61b51ea1f5ef657b38d9a74c3ef7d2bd98ee33699b (by decide +kernel))
    (k 7 11 0x13dd42ce7d88ea06e4f643d3de8e6cbbf19ba1e9a764ff2bb8de8e7d23efbd51ea9fdff669b8cd9c6d47a71f93ec46cff72bd89d19a53b31d8cd9efcb36f7d9ac9b92fafdb39ebffe336ffd8cfa06e23af7f57ec4edff1eecd36d5b34ec767fec1698dc9f4ff227e7b4c7537701b9febef5ff4c6df7aff937a3db34dc66d33697d45c7bf40e9a68decd6e4f18ed03a7fb84e9ffe4fa7f91f6b1b8ee9ffe13a2fd98d9c7cff23ed3372bd94c81d58cd9b32e9ef64f6afd58da0f55f2decd371dd9efa66e43695b (by decide +kernel)))))
    (s 95 (s 109 (s 152 (k 5 7 0x84ed3764fe7ff84ec4fdd76b7b93ec5fe67a71fb6fcff627719b6ada57533b21b97ec1634fd26e27efdb (by decide +kernel))
    (s 140 (k 8 12 0x45e9ce45e9ce27dd0f623e7bb6aebce93ebf75e74ceecb6f3d87d3bb4bec3fdabef39fb1c6edb697d6af9ef5f7446d4bafdb75ec7f55f6f3b5bea168bebf76133cee1f556e4fb0fadbf0fd3ddcf6cbf6b7d79d43d45f9ce79ea5fd4b61db84ebf65bebf687dd56ce363fdaefc5f6131ef517efbba3d9cf6674bf5e7697b26dd26d2fad5f4beccfe2372fa1ff6fd45eccee8f3f6e6f711d79c7bd97da5fdfbb2fa7ff27a8f6ebd39c979175af6872de5bee66c9f76bd7ed6db95d33b8bed3761f709d3deabee9bf27ba1ebf76231eedfbb47f5bdcfecff713b (by decide +kernel))
    (k 8 13 0x47752ff3ff72d11f88ec26e5fb5bd39face3ddc3ee53b11a1fe81da1fc47e1371fb93ed1688fa2752faf3f9ffa2e54dc76e13b0fa53713b94ebf7dabb438f7af3b94fa175e7f21b8bda5f67fe8b89be95a23711d3ded1e9ffc86e5310fdfbb21f94c95d88dccecf7a4df9ffc87667697d88fc9edabb29b3fdc4edabaf3917a7bd84da07d17b43f9ffc16e2371fb7eeb56a1c97d97dcd767f35672ec2688d9eeeb3a7f92f447e7ff5fd4bfcffeabf11f84dbcee57749b94e9a7e3b25f55f22e9fea2e99fd26e3ba95b88dbcf67ff11f6aeb974f7673d97d9a7e1f711d88ebcee1372bb57ed276136f3d82dc4761f71fb75ec17553ae1d7eda5ee5fb299fba97b82d5bb45ec2756fefd9d76afa8f643b45ec47e3b447613733b79eade9ffc7ecf7ab3f84ed36d33a5390fad59fb1eee3baaff79dc9f613eb7b9fd9fee2773db (by decide +kernel))))
    (s 117 (k 6 9 0x113a9fa33aa5d8fec7643da7e7eda7f4e7e9fd45daa6e7f68bd51c61d4cdc9e7ecf3d83eb9ee3ba67f43fa96d67675d51faa6d0fb33d39fa3ed33b19a27e7bb89ea574c36fdf79ed1f5e71eec6373fb84c8b93f72bb (by decide +kernel))
    (s 121 (k 7 9 0x1ff533e69d42ea265bdaa6cd3aa9f8bc81b42ea7fd3767fd57fb875c3b2b8877098d3a43f40e9a7cbf16edef69fb84ea8fd3fa699ef695b3dda07657b09f3ddc1f4ff207d33b2bf84f9eee97699d2decfed2f685d52c5bd40dc675fb227d4be57d30c99b3ddabee57a85d52c9f93771fd8fecde4ddd2e67ea07cffb47b4aec7ed3fb49b95d9eedef6b3b (by decide +kernel))
    (k 8 15 0x9be9c640e9c6abecdee3370ff7fec3e7ed9ef59fe99d3dd17b87fc46e13ae1a53f09d9edc2762fa99b98d96f4ff1ee45c878d3ad592fb05a13a69b43da9626db874f7ecff4fc95ba4dc1edffb0fa33f47d7bd3d9efa71b70c7fa534ef517f33b70eaa695dc1ed53a89f6aeccfe2fe7fb88dbff55fb33a2f6fdb44e9ff697f27a2fe7bb45e92e95eca6a5fc9e3ddc5fd17b17f73d21b4cd9ef56f6a3b89da274ff1ff62fe81b8bea66e2fb2192be95d72dadee0fb19f4fca98e3ea5d98d01b4dd98f643a6399f643d44fd374ff6ffa43a69f29ccfb4cd98f4fff17f21ecbfe43f47d21fc4f4ff717b4cd9a74c7ecfb3dd9ff61ff31d89f9ffe7f671d67fcbf4c7707d3ffceee67687b31ea7ed176fbb (by decide +kernel)))))
    (s 103 (s 89 (s 141 (k 8 13 0x1bbb2bf98d29f38e9a7e57badb40fc26e9bad9b90ec7698c99f8eeb66defb07a53731d44c69d83c71f88cd5a5370fd83cd9b3fdd0ed03b37a0fb3190b6d5aafb2bf84fa475bb6ffd84d07a63671b48eca7e1355e8eeb66e57f59d8fd9ff5473ffe63663b9adca76134afdffb07a7b699d7ffc1e98db86daba39d38d6df2efc76d47b0ff8ffc7754735695dc1e34d95f613e67daaec1e9ec8bb34da06d536f7d95d219ffe7bd4cca3d6adc3ee6bb09f7bea976436ffb3de9a75476d5a1f671b9eec47deff11d9dd0fb9bda2f61fa7bb51fca74e3a8bb43da9eeabaa990fea3a03719b (by decide +kernel))
    (k 7 12 0xa3d9dfa2f50fe7bd31ea06d4770ff95dcef61fe99d3dd17b8cecee91da8f5cf22f5ab691da1fc663ddc3fe57711b73ea8fce3e5b9c3a91a53f3da53b31b3dea1e54c7bd3fd9ef5c3e95b82ec3fcffa8b8d3e87a1fa7bb51d9a75ef671ba4dcaee0f687d38fc774f74afcff719d3fcafb2deb5763b48eeafea9da3fc27e57f07a976a3b9bec1e8ae99e3fed2fe474d6cf7b47f9bd49ab3b47f9bd498e3719ba1c81d54dcaedef6f3b (by decide +kernel)))
    (s 81 (s 109 (k 7 11 0x237b2bf9eed968fd9a7eabb1db3debdee6bb49ab3ea7d54d9b76b3e81d43ca9b95dd4f693f2bf88d19d54d2fb7bda1f63fea9f8fecbe8cdbaecffb2bfa7ec8e8dfdcf65f731b95ea0e97fc66e2f709b3fed4fe7bf17d8fdcc682d9ef66bb35d9edc6ee6ba7bf97dcd76e7f3ba37e7bd97fa0ee6bb65a7746fedb669d95d53d3ddcbfc87b11ba4dc66e67b65f8eca9db6ec66e6b46ee3f70fb (by decide +kernel))
    (k 8 14 0x13bd40ea2ee13a698d3a75b7becce8eec27e97687b3fea0634ec9fcf7695b95dc676572a7cb7b4ba5726750768bb90dc674c7f09d40fa2ec87b0fd8cfc063fd9ee54ec27e7bf01a13b31b8cc63b8cea262de97ee33a69b98ec3f633e71b80c81b80ea07cd34276331c6d0f755d87fb9e4cda2edcb6e7d94d19d8cec0654d9a767be95b31dcc766bea9a97a63d87dc66d17721b8ce98f633a71b70ed6ee33aa7b72d9074d31a763ba71b7fec3e53d9c76af47e6eda1ee97aa7f3adaa6dc3b4bf6cfc9f6531a6cd3b29f40dc3f533695b95d9ff66bb29f87dc4683d07d98d96f643227e0f406e2f71bb34ec7631d27f40ea2fe1fe63d40f9a750f709b54daa763f4c6a5ea07e13466e2f6ebb (by decide +kernel)))
    (s 109 (k 7 10 0x65d4bf97684eabfd0b677d38e9ff623669ba1ebce8edcbe5bdc2763ff43d88da7f4a7e99b29ecdf4a7f43a23705a67b119f76f3b45da67623e39d75ec67d2f68bd4bca7b79dc4761ff0fd48d9ffd6f683b88ebefe6fafb8c7697d5bd1190771fd95d05a134d693ec47e131c6c77a9ff95f9fee87b27f88f9374c74bfe93b2bb84dc66de767bb (by decide +kernel))
    (k 8 13 0x43eaa7d0faa9f21d95f4e3a7fb4fdccfd0faf7a43a97f4fd65f9fea176a7f2fb8bd73b8ddcaf64327e40ecfe8dd43b88d98ee5fb07a23ab7a436afd5bec86e23a77f83c95b8bda0ecffb219f727fe33a3bd7bfa4752ff27b8cea1fcff72bb9eea47697f2bf19fbded23a9795f176e37a97f83e9963fda1ee6b727d95fa5fccfa63b4fe9fed2b67bb6aec0653e9c6e0ba71d43d9fee4fa979abaf7d2ef8ef50f6a78e367f93f72bb44ed27657f27b43eb5620ea462edc66e4fb2bf26ea1f4c7691a33671b93e99750716f4a769fb3fdc86c9ba4dd38d94fd4f14f4bb29e40d9c74afa398a7e5df34da7ed5368bb79da1f53fe9fd31fd0f65fb09f79da1fd2b2a6de7b27d88f98e4ad9eee57683d4ad05a2f6ebb (by decide +kernel)))))
    (k 7 10 0x51ec67df7efbda4eac63dec4edd769fb89ec1e9ffa1f62f46edd7f1bd75c758eba83b8dea16e3bb1bf44da8ed53733d41ecffe8f717f3fea27ee7e83a37f31b3dec6f53b1ced5f18f4df20e3fdc4ecbfb2ff72ea763fdbeee53b1ffaafabf67b683d52fbae44d13d52ebae8cde26c7f677d44d29f8fec4eaadc476434a69edd76cefa89a3fb29d89dd56e7fb1ff94ec4ee7b669db6fa968cdc6ee1f6dbb (by decide +kernel)))))))
    (s 74 (s 93 (s 108 (k 7 11 0x135d32c99f55ea3f563641b9aea07e37b35f4cdd075974afe87b61f95fcf7e37705b9ce967e7bf49a536cbd4dec3694d07ba8ed8f68772bf9efc3688de06cab735d2cea37d374a658ea6e88dcaed37aa9a436cfd6ed9a6cd3a69d3dd9c7557707d8bfa6f4e3f0db46dc5f5ffe9bd95fc5e83dcd75f7f21bd0ecbf53772fd9adc36d33731b (by decide +kernel))
    (s 136 (k 7 12 0x121d87ecaecd3b09a57f07b48ece7e57b09baaea6f453a6db8eda66ef3669d9cfaaf657f09b20dac760fa21d34dc765bea46eb32a6e7fb0ff95fd67cd3f1d93372fd9ffa475334aee13761b3fea07e13eb7d34db76e2fb07d54dadfd6fab18d3f59b2ee9a66de9a76bf236e0fb65faad43b40dd57627e71d55fcaed53709ba4dac7523ab7b4de9b7ed3b61b38d51f8efa66cabaf7d36fa674e371db38ea46d5370db (by decide +kernel))
    (s 115 (k 7 11 0x87d34fc2665fc1f66ba599fb669f80ed9f66bf07b8ee9a6badcc74d34d7e63a698b36fdb94dc1f51bf07d46f976e37acb967a8df83d9c6e13681b8de9c760ff1bd7edadf603729ba9e9c74ef709b48d9cf55719f4ff237d47669d3bf9df4c76b7b1fea2e8dcfdb54dc8761ff05a5fb1db59e967e53f1bd84dc1ee13b29f90d23d8bd1db80dc8765fa9bd91f8c6e3b70db97ebfe5fcffd2fcbf81b721d8bd5fb91ebff61b46eef3707dafc8dfa1d2fd8df967dfb68bd5ff9fe4ddcaee63699b (by decide +kernel))
    (s 101 (k 7 10 0x1a7653b15f3ddc4f613b0db5bdc6f637b29b83ec3694c41da4d966e63b3ba37e69b40dd274d3f099f7b1bd91d07b91ebfee736b1b83eac7627f1dfbcdbdf647b09a0f67fd5bd13bb0dbff627427637b21f7fda6ed8fb07b63ebffd9f31f5fff5fb89eb3e19d4bba8ec2691dcaee6367fd4dd23d45ecbed0fe65d83ccfb9adbaf5f7f079d7a65f89dadee1b699b (by decide +kernel))
    (k 8 11 0xffd8dfcc7e5fafff98fa67d1ba81b51dc4f643a99f98fbfed6f699d95fcaf627f1bd4cfbfee636fdb59e9c7d1b3f75236a9947a83953eb7b58d05d2ceca6dfbb77d97d29b98da66e0f701d5bfc1e75ec1e40dadf563e91b7eea4694dbf767341f663eb7f48dac634dc3760f4374bbb1db47d07d2dd9a7627b018bb721bb0d95f557f07d2bf97634cb7b38dcaf50ff07f80cfdb54dc2762bb218d36b7f84e9c7db72374e7f09f67c71f83d9576a3f0fd67c69b7eda06e43b13f89ed5fe834bed6fe83d47c87f28eadf4d3671b83dadf4d3e8bf7edaa6e93677b (by decide +kernel))))))
    (s 99 (s 121 (k 7 12 0x163b15f84ccbf8aec1642dd676abae1b9ffa2e44ee4e2ffa2eaafc26e23759d91eabf5171a7d13717b54eabe58fd67d13a69b8adbeed57a9fa4fa9fd94dd8ed57ab3b55ea1753f671b83dc1761342766f50f5fb5274d3ee1b9fdc46e87b23f88fbeeccfb29a47e9fd34fa6670fc46e0f73db33ea2e8eebf7d17a7fb57dc06d33b07f9fea26d13a89d3fcaff65d3b933735b4cecff507a99893711bbdea6641fceed5370db (by decide +kernel))
    (s 89 (k 7 11 0x1ef60fe57d1ff9efcf7a85b8eec7fc9bb1dd42dcaedfb71fd83ec8ecf7b07a57711b8fe9bf60f691da1ea26dff6cbb55dc7f517b53d95f9efc9b71ff83dc8f60fb2bb88d9ef4e73ff657f0791b6cbb39ea0f5ff6cbd41f9bee23acb90f661b2bec7f657e7bb88c69d38dc1f60fb31b86c8db95ebf6d13699b (by decide +kernel))
    (s 65 (k 6 9 0x10bb07f33ea6691ed0e3ddc47dfb36ee3faa9d2dec9ee1bf11b54e96e83dc1f513a87957e87d4cdc7edfb6ebb9de96e44ea06a4fc7762fb53b9ddbf6d33b79fa4d51f6eed26a1dd275fb711b7dd9af503f09d7ffa26d57e7fd58da6f50ff219336cbb (by decide +kernel))
    (k 8 12 0x3af557a71f83daaf657a8bb4cfa3e88da2f5f71c75576cbb94ea6fcffb29d4ddd0fd57ae1b3ddc47ce3a71d94daafe0f73fd55fcef4f7e7fb3de9fe94c99f4ddb2edf7a8df58fd8f67f45fd4ff11fa1ec9e88fbaed971eee23a7bf65c77d99f9ef63f67f93369bb19dc8ee7ba5bd38d07b91ecce88fbf699ecafebfa67f3dd1fb88fd8f6b7f49f7edc3edb7685d57c8bd42fd27db7a81f42eaafd136afb7ed9ff6674cf533e9bb7eec862aea4638daaed33a8bb88dbeed0baabd83fbf68fd97f553e71d34fd46ea3a99d8ed956e87afda7fe69da8d99ee87a5ff8bec1ea8dc26d33a8bb88dbaee0ba7fd55cfbb55ec1eec7afba5fb159bbb1fba1dbfed97673b (by decide +kernel)))))
    (s 95 (s 121 (k 8 13 0x9cec37e67f0dd75db3f6c727651da0f4f72c7cf7a839336f7b59ea8e9aebdfcf76a3d5bdc7752f4267bc49b70ea07e13ae1f7ec69b44d17d90cb7b7bec2624dd26dd7a978f7a97d33dcfee7bb79fa4cf7b9dda16d13a99d9ff936ebfb1df7eccfd43fa6654fbf6bed926ec7a67f8ac97d4dfa7699d9ef5333ded0fa83dbddb3f5b74d6dc34fee7769bd51fadee3f73dd9ccebf41e9a75b7eb1953ee192f6a9dacecee8fd9a765373dd8edbaee7f765d99fb87657f3db84db875471ee9dea6edef711b70ea6e31eb866dfa06d37a85f40c7f9336afb (by decide +kernel))
    (s 125 (k 7 11 0x111d19fb6e88eadee5fad990f6ffd5bd11d6dda6edd7a7fd43f9375fbb21f38c89b3fc99b45dc4eccfa8b9b7a77f33ea2e42dadeccfae1d9ae9a6d0bf49b7eda5f50fa67b6dfd2749b22645da17e87b339d7f15937711b31dcbf53f1a750b749f57d27d3dfc37cf7a85b57d07bbce9ef5136e1d34ec56acdd26d37b0db88d9ced53b1dd45ec374cf669b44dcc74e3ed9d4dfc4e7ed31f90da66cc3a9d93f6a3b (by decide +kernel))
    (s 109 (k 7 11 0x15fa71d84dcd745fb27b86dc7f60bb0da3fb05a87e7fb8bdc7f517f0593ba8bf86d2fb89da0f6b7a63f99d9df6bbf2fb87dadee2fb1ff44ed57e276e1d93c85da8fcaeee3b33f9bdc3ee67b0ff8ffbaf627715d82c85ba9ec3fe87b2baabb13b84d9eee936ebd8fecffeabf09f89da2f56ff1ff4ce9ee95fd46e1f73db8bec4e5bfccfcb7b37a4f70db88dccf61fe9f933b0ff9edc4762b4af65fb11b9edc4ed13a6f95f44fe636fdb (by decide +kernel))
    (k 8 12 0xf7aa9d45fa1fcafa7f9b3a699c367bb83dccf60fe69d87dc46d9fee1d40f9ee51fa7ee13a63f33c67d3dda8fdef41f62341f59fed9b2ce936dcfb07d38dbf644da2ed3369fd98eca64cda2f533e9fa2369fd7ed92f5ffee7887a69d38d27f7ec89b2fe9fecf7663d73e92ee43b0da63e89f34da2fe1bb17913e7bb5bdd276234afcc3e9fb51dc4ed3fafdf39ed5fd6fa4fb54dcffe1fafdd8fd93f62b41ed53f09d93d1f93f735b8fea8f56ff27b9dec7e93d07b8fe8bf4b749ee2370db4de9ee42ea1fd371ee88dacf537a7bf89ea1e98dcbedfbb31f73da66e3fb07fa8ec1fd3773fd4ed27b7ec9fb82ec9f4d3f0fb51fb3ee576ebb (by decide +kernel)))))
    (s 101 (s 134 (s 76 (k 7 11 0x2a7b21f83ecd6cb3a57f45fa8e90ecd6b6d9a6e131df627efba0f4c6d0fb27917ef3d89ccf9672bee27afb9476ddd9ac65fb0e8bf66373db79eaae51d2bb4dc3bbacda6f49f2cf67faf3b45da8e51eda69aece6b0e956edb657d45fa8ebbeb9e3fdcc6cffa8bd97dc26edf665d59c879373cf4ff67fd51dd66ca3727d91ed87cf7a8ff2bc71b8eea3fe4f68bd8ded86d6f665b43ea3f4e7acfb38d9dee13afba6bf31a0f6afd45ec7ed376ebb (by decide +kernel))
    (k 8 11 0x75ec7f637586eb3f3fdb0ecf675dc76ea3aebd20dd67d37b1db9cf966e4faebd5bdc475376afd3bebaf67b6b7b88ea6eeb36afd9dea6ee0faaff43ebaed6f739b34dd2760feeba73e8fd24f9fe83eaded0b709b75ecf683c598cfaeba77eebd95fc1e2cdb3f66b36f4d3acfb46d926e73767d9aed27ea3709b40da6f563f35d75fadee0fb3bf55f94756f69bd5bcb1b9dea6fd63ef3d83fc9f5d76b7b34dc9f5d7aa796f649b9cdc9f493e8ba37b31d8dd41b97cb7b84da46cf7b6dd9de9a6d03677d83c8db91ea3f623a9bb43dac6edba55f98c77d38ea3689dd66d576d9b (by decide +kernel)))
    (s 164 (k 8 13 0xebd9dfa1fc87aaf95fb21b5bdbdf50fea3d57cabb3fec4f55f72196f6b7d75d916e0bb359fb1ff52f4efdb7687f8febde57c55f7bec4e7eec1ee6370995771fd79fcff4fff41d97cafb89ddb75e7f13a436b7b28dc576db44f6636fdd98f9a64beabe3fc55b28dc1f5fbb13b25ecae1af9a6e27b2b86beafd24d956ccf68db7dec57e0f47f62b49f51b44ed576d9b82ea5fe57f1fd46ec8e59fc1ee2333ee77b1ff7bd13d82c6fd83fc16b6d957e27b31ba8ec26e57727d7ed21b55dc47623b3ff7eeccee23b27b89dc7f54744f6a3e7fba9ed0655ed96e7b49ee136dbb40dc7f5efe7bdacd11b42ec4fe13707d9dec57deff05b93ed6688dc8f6e7e87d55c81ba8fc26e57659d2afbdf5cf26fd6f1a6e436b1b (by decide +kernel))
    (s 152 (s 76 (k 6 11 0x2bf51be89d83d35b4dec17613226e27b05f97eb9e84dd5ecf736eea3b43a5f46fe37b43ab3b43a5f71db7ffc8f6ab547e6b41ed17af7a0b753d37f95e15d51d97dc26e57683d5bfcd68dfc9f5efb43b89dd0f5efee7a0b721b (by decide +kernel))
    (k 8 15 0xfdd8decaee57a71f42d09b8debde89e937657667b46ddb75d74d76dbe8db43ec6fdd72af657e8db7edca6ccfacfa77e87f7fec1eb3ccff7eeca69cd3bb46dbef4cff13d7efce633fc86d6f669b89eadfd1b1574ffb13f5bfc26cabb09b3b671b2ce9be89fcff63ff13a372cee3bb21b2dec6fe3b2cfedbb2bb94dc77463e87d2ad936bcdbf6e43b69f9dfaafe27a638b3eb7b42da8f6abb1bb7ffcff60f739b28dc5760f1c7643f13f8acabb6cdca762bf35a37a69d90dbf6cffb09d9adc4f5fb6dbb43fc1f5fbe59a131af5cfef7d3dd946e0fb07d7edca7e53b1bf57c6fd28da26e13116d57651d44fc4fe2bafbb38ec4fe13707d84fb96cefb398d3efdd28fa26e436b7b48d9575b7a49f8deceeec7edbd7ddbf6e57afff83d67f9aebffe0f1c6d57b2bf8deb6edfb729b8debffe0f4e6e4fb51a73b27db3fd4638db6ee13681b (by decide +kernel)))
    (s 158 (s 68 (k 8 13 0x16fa8ba7ff05a13ae7b84ea667bdbfe88e9a760b655d48d1da37effb7feb77e7f426e57733d48fac7643711f8ecfbb3becef4ff699d45db6fd63a91f8ed21b3fea67dcb713b72ed9694eca76276b7d90d79f88de06c834175fb28f5174467ed29b7dec1f6db739b34dbff6233ef5ff50ee3b739d94fce7637b29b7ed9ef637afdb7debf7d6f4ffe374a6dfbb43aa7b2fa9f739b88da46e0fa99d58d2bbb3facf51773fd89fadee13651b4bebf749336ed0ff13d9bc879cfa55f48d21b5bdbf7677e87f8dec6f4aff21b5bd9a6dcfa7b8831a63bd3bd93cfd9b7681b34ec76c0e9a688ec76e5768db84ea9f6576ffd90dac6ccf739dafec46d37eb1f82eb3ee57eebb (by decide +kernel))
    (k 7 12 0x24fa91d83ea66d6f6cfd90fd8f5ef4aee7771dda8db6761326f657b43b4cdbf7613246e47affd9ffd0fea3476d33b1d9d7b09b58d9ff613e81b94ebf69cecaf623655f84da46c53779b58ea069cea37503669b83ebae95fac7493246cffa81b84dce7657e9bd95fc46cd3b21b6cd906e73a69f84d39d34fac6d63b2bfaceac7cd34afe236b1d90db66e43b1bd89ec86edb723d46eacee2344f643669b88ebdf657b1bb7fdc76e57a6b8ff426d33761b (by decide +kernel)))
    (k 7 11 0x185d45ec567bdc2769f68bd8fd27f88fcded13a7fd88dbeee3bb27a3ba7fd94dbeee5fa77faaec9fccf50e44dd07e13713b9aecde7beb6fcff3ff66b665b59d9a760ff13a37b51faccabd4cd29b89d1db8ad3fda1fce74dbf27b4dec9e83dc46ce3b55f40fd47557689d94fc6f63b699b84dcaed13b57da7ea26a1dbeee4fb2bf44ed7769ff5dd44dd0edf7711b93eac644eadee27721b (by decide +kernel))))))
    (s 68 (s 152 (k 6 10 0x75eabf5173afe87affb9cda8fe53afffb0eda686dbff50bb01ba1dcd7547f0df93dc6ee57aa3d46e9c691daaee47b1ba6b1fe95ec6e46dacedf741ee37b1bd59dd0f5473fe8debeee436fdb75ede7637757d42fc7e31dbef5076b7b (by decide +kernel))
    (s 142 (k 7 10 0xffd6dea675f770fb9ced0fe434ae88da175335a7e6bee7d8dfd06ce3ab7d8feadfed3699b54ea8f64f711baadc7f56fb11bcaebcfe7f739b86dadf63fe85d4ccfbb28e927d53a85bb4e99e4cdbcf5d74ffe7370db8febfed33b3fd9cdadfd53446e7b721d57fb9e42ea36a0faa6dfba51fb4dabf653701b (by decide +kernel))
    (k 8 13 0x16faffa0b3f679ecaecf7ab3f79d07b6ed69d90d419e7b67f46fd069cdc36dfbb2bd94fc1ee3fab7d7ecf3b88dbcf4f7447dbb67bd83fbef56f6afd79dc36df7aafd79dc06f03655f6eecf690d3dd88dc9f5e7b49fc6cb7b86dcaf683ab7fa0ec5e9cfc36e53b05b7ecdbb83ea3659dc1f5fbb3df82dadf61b6f3bb6dcaf673f0df95ebcfe0bb0d9e7aa7b75d9c7547727b83ebef6433ef62f711b88ea2f4e3749f51e98fe7370db5bdc875fb795b34dc4750b2cf5d71eee37ab3f3deca6e03685d8fec0631fadede7afdd59d9eeca36fbd90fbf7df7b21f5bdcf7cd3691b (by decide +kernel))))
    (s 131 (k 7 13 0x273b4188bb3db34fcf75c3763d9efcaf697731b94e9cf553685d39fa8e38da7648eaa64ec85d51c738e3723b55dc07523b3df87f99f547e71f25dceedefaabb54eabf653735f9efbdf663741d34faa7e1b71bb9ceb664cecc694fcf6d53b0dbaaece7e0bb119b3f39933b29b9eda37533f29f9ccd9a63791b70ea075b34c6d1bae18d7aa9b34dd26e576b3b39ec375571ce45dd2f6c7e9da2fe99d86da0edf770dd4ceaa6c0d957e53aa9f5beaa686da2f553aa3b95d9a6d53b2b9236f3b (by decide +kernel))
    (s 59 (k 7 10 0x4074e32a7cbbaa9f42dbff533671d6cfc874e32a6cc770fd42fa174c7711a4764dd33f98fe43a99f9eec3fd0b673b4ce9a75536b7f4beaae39da2edfba91d5bdadf50f266d076fbb9cecc75fbe81b7debf7d6f1a6d0fa73d38da66db76fbd91c71d6dcd9da1c7bb31dc6f4cf1c753f216e37a71d55da66d2fa8fb39d9a75333f7d076ebb (by decide +kernel))
    (s 50 (k 7 10 0x7eecc74e36b7a37b57967adba9f659d80d9a767b6fdf34ecf7e23729b59e9c7dc3b1bd98f91651ea1e34d9c6cf76a3d20facf547437ce3681b6cda2f5e7a9fb7dec776377119c36d9d79d11967ed9d34ca3b38da3f637eafd51d17db9dc06e63b1bf59fcef51746fe4370fd6ddcf6dfb657d37c69f2aec7690ecf761b669b79da2fe43a6bf42fa8edf7afbd90da2fd4720ed6f699b (by decide +kernel))
    (s 149 (k 7 12 0x85d55fbaf5b3f0fd45cabf42d98ee1fad9a3fa8bf54fa16d6771bf46e9ee3dea0625db67e73a8bdabd1bb2fc85b51da2f533a4dba4ec17e2b366d53a69f8ec85b79dc3f5c3e97d45d499e7f1dd51dc9ed23a85fb0f9a75e7eaba9368bd79fc36d53711b98ea67e2339e79e957e7bae1b55ea8e38fa6698db66c3b68bd3feaa7517f1bb59dccf637eabf47dbdf567ea7d54fa3645dbced53a7fd4ffa066cdb8748fa63b40f9a6d47641b (by decide +kernel))
    (k 8 15 0x40ea175c3af38e7a85f9cda06cb36afd51cfbda4dbaf49328f67770ddaad39b40d9a6d67a87f86ec6fd57685f73c73d75c8dd51dc7ed5370dd59ec6ed07aab91f6b3d79dbff63ff15d86da8edb371fd45fd6f68743ed53ae7b39fa1750336639ea4750b6a9b31dc7f557e7bae7b0df7eedb7d23b59b8fdd4ee63af7b45ec7fdff6b3b55ea17e3bf1dd42ecc6d3368194771bd4cea8ee37b11957723b86ed4f653f59a3bb39b54ec46e3f70ff6ddc4761b2cf4e722e2adadf63b699f34ea06de7691d39e957e1ba63b40dc074d3b0db54dbaed0ba49a73ed99fbafdd57db6f503126d236b7d51ce1f53ebf7ccfe85a43aa3b40d9a6d47b2ff80e977cffaa3f47d61b80ea47e7fae7a3b721d86c69b42dc6ed67b3b9cf46fce7a6fab3f21a37f1fb7edaa6c8373db (by decide +kernel)))))))))))
    (s 68 (s 99 (s 101 (k 8 11 0x3ff5e73cf65fe87f4bd9ef4ebb11d9ddbdfd07affb43da6ee03affd9febefe03affb9eda1ee03a7bd9ffbeedff486e6bb31d28dbded57711d57e95fdf76ffa87aab9e74d768746627dbdee77b3bd8cfbfedefadd9d7b19b88dc6767fee5a03767d7bcffd79d3db84da1ed3372bd88d27d45fc26e33f43d8ffa2f4cf466d4fb2fd41fa6ee87f15b9fec67e236f7b3fea37687efda7b67fd3fecffd5f4c6e2b743d93f97fd33a97d40fa6693da2ee7fa97f55cafa77719b7ddb6ee43afbd9cdd0fe23e7fd93d09b4ce9efe4fa63b4cea9f53317ecff701b39ebcfcc729fd572af50f4864cda4755ff43d55dceee336b1b (by decide +kernel))
    (s 136 (k 8 14 0x185d4ded27cdbaa7baadb57673aa7b40fb9632da9f4d3eabd41c459334ef6ebe69b7bea9eeab781b75ebce61d39d3dfbcfe5f4e75e7ec3963749b7bed37e6f6f7d53da96ebbadbd53d55f72da9767ff55d58daa6d236f3d53fb6fd63197e87b2b94ff55b8edbaf60f4774d3b1d8f7691a3370fd8cfbeeaeec1ef07f21d4cfa6e3dde46e7fb2fdabfd7ee8bf09a9369bd54cfbfaffbf66decffe3be91a33737b8ceaafe57af3b58fd0f4f7b19b7bfd0f4f748fdf772bd79db6ed4f73dba4ebdfe6faa5da4dcfece3b3794f2af553745da4fd1f66f68fd53da36ebf6fbd9debaed4fb2bfaaeb0ea4d3bb9cdcf767bb37ba4d33b8cdac7587f07f5fecffdd7727b86db6f55721e53ecce90eaafd5f66dd84dc775f7e7fb8bec27db7efbd90d9c6e87721d5fd17d9becae87db6ee4f663d75d3dd5fd07b9eec7648c87d61dc3ee336ddb (by decide +kernel))
    (s 87 (k 6 10 0x26faeb9f7aeb8df2c75f7f23957707b55ebefeb7b63f7df9cfdb76fdb90e9efd33efbd4cfaae90fbf6e43a7bf58f9fee03e99d9afa37e1b739d91fc9e7beb6e24dd9e53ec9fcf7aa7f8bdbde45d9ff68f527d074eee336f3b (by decide +kernel))
    (s 66 (k 7 10 0x18f4f718f50718f4ff1eed63719d97ec3edfb36ecd75276631ef4d769bd52c8f8d7ec3b35ecfee93ac38f7a758d7775b33d98f533f19d7efb0f68f4eee3f36ee1fadb94be6bb45dc3f663b15b6afc374bfb49a336f3b79ec7ea0ecc6bcfd268add5f693466e0f6f7b (by decide +kernel))
    (k 8 13 0x17fa6ba43b19f3ddbdf4f722ee7fafbf87cc39674375e7ec3aebb55f83eb96e33ed5b38da5ed87a7bf3fecdf633a71b41c7ff7dd9ef60f6ff9ab6fbd7eda6ee0fb2fd79d0df6ed39b7eecf7e1ff07a5370fd7fcf3a0f5b76eb4e7d63b61b86dbf74cfa8b9e7721b6deb96e33699b93ee07d17aa5b8cfbefdef30f65feabd7bdaaf69beb1b83db6f5573f6dd7b81d95ea96e93f31d7bfc56e33affb94ecf7d67b19b87db56d57ab1f61ebdee0f73fd45cfdb9dd9deeafaf7f87eacedcbb31d46dcc7613ef7b87cdbb46e9de75da1f5efaabb43eaaf61f6dbb58ebaee67b17acbb09b95e9df6036ebb97da66d7fb43f97fbafcf7f23d7bf9375636abb83d9df663a4db5fe9a74b74ef533ea58cf717d9dd3fb43dbaedfb71fb (by decide +kernel))))))
    (s 95 (s 134 (k 8 14 0x31eb3fdd7efb98744f61fb13987733d41c9bd7ddb6f66744ed3372fb34ea2fe77ea5d99eb77d071dee1fedbb4eea2fd33a9d9b770fd45fa8ee2768bd89fbeee93b3b9b7edbd39d9df53b42651d9af677e99d41cdbb80ebeee4fb1f93bb33b89da2ee5f73bd45eccfe2fe85da6c63d41c99b4eca5a1f6dbb93ebaed3ba77f80fbeee736b7b45ebae59cfb893ec3d61ea2ed67216dd7a49d42cfbb9decae61fdb6cbf68bd5bfc676ebb3bf45db0edbb685d42eceedd720ee0f699d4ce99e4ed39b89ea8f6ebe49b4be9ee52ea8ed6f4e6db7a4d93371fb4debafd2f4269deacecafb49d61dac654da16e33a9b933ab3b41ec67d036afb79dd275bb2c768bef7d52dd175e7b37b89d5fb54dbaf683b33f45dbaf67f6b7b57ecef63ff2b9d76c3d7dceba7f6a5da4fcff6af4f6e67719b89ebaebcebafe271ced37b45d4cdb6ee4f711b (by decide +kernel))
    (s 152 (k 7 10 0x267af79fbab7f61d13b7feb3e9deadedf7709d34eadfe67f279176d5d45fbeee2f719d52f9df633b13f51db0ee27b07a6baa3b45ecd7547677b57cfbb72dc2763344fdabe65d45ecee9adb3f6271feeaba69d4cc65b80c9bb41ecef627719b83db9f5ff3f6d6769bd4dea5e94d91b89e9de7ddc2766bb3da13f2fb4cd9df4efb05b89ec7fd3739f533709b5bdbef53ba99d57dc4edfb6dbb (by decide +kernel))
    (s 128 (k 7 11 0x113d3deb3e42eadedf76afd79fbee7eeade83c85d57cfbb45dc5ec8bb41f38fbf638ea8e2dd9c7517b099476fd8ef6a3d4dc71f45ecfedd7f139cf6b7d52d1dd75fadfd4b506d63216d53719d51fc4fd4baa3f7ddb96e3fa67d4cc87b75fcef50b4a760f67bd7edc4ed9faa5a7fa4db24ea16cf7a9bd7ec7bf4cdabede76b3b (by decide +kernel))
    (s 140 (s 132 (k 5 8 0x207547ec3d4bea8e34da5f5636b3dabda16dd7b47d97c99f6ddc7ee2fadb933eafb (by decide +kernel))
    (s 82 (k 7 12 0x57ebcfd5faa3b9dec7e9ffcbf61ff21f3bea06ccf6f3d57db6ee77b13f2aed27ce3755f22fabf623b67b2aea0fe2741fdff4eed47a7795f52fdb7b1fb87da06dfbaf3adbf21b59dd2f627b27bb1c67f26e90e3be99fe1f655d75dcfede7b1ff88cf7b54d90f61ff398efb1fd87db56c87a9ba1fec3f89d11b83ce5b (by decide +kernel))
    (k 8 13 0x7de98fe67b11f94dbf633ebce9deb0fe0feb3b72cf3d67c4fb7eebce95da5edf7afdd7dcdbb89eaced3372bd20fa0f6270d6e27ab3f9eda8ec9bb49d89d55b7dfcbf5fb486d17eebd4ccfdd33fbce33ebce27dbcf5fb4aed2f6dbb22ea5f53320ee67b55f89dacee0fa97d87db57eabb11b72dbcf623a9bd7edb6ed67af3a27b3da236c3b34ea5fc9bf35f27eace7deb96df7ab39cb26ee7b6d5b41ec8767bf55a27699b2ade06dffaf39d7ad995f41ecf7aaff4cfbf6e2fab7d61da2fe1fac3f72da8f6c74efe1fed5f79d33d79cf3d41dccf627707b59da5f5abefd9b7669bb6dcbf66ff3fd41dbcf66bee5d41f9c67fe97ee7376db4beb6fe73edbd7fd35b6edb6f62fb11d6dd9c6de7afd907e5fadb645d59fbae6decafe7752e58d3fb89dd56d0bb11a7fb139676f3d88c97f88ec3fdf726edb76fbd6afb96e7b71db (by decide +kernel))))
    (k 8 14 0x95eadf627721f45fca763fb35b6afc7762368bd4dfa6642fc464ce9cf53b71fb94ec4ed6f70ff5bec4764f50fd3372b92fa81d4cdc4ee136dbb8aeca66cebcf60fb75b8fd9c6e13a6fa43aa5b42daa6e23a65d5bfa8fe276cfd5bcfbb7eea2f61fb39d82dcff627f79f88d956e73a83d87fc9f627729b34dd37517b13f36da069ad09b4cdc1750bb1f96ff119fb43eeb7adda57f09b4ddb6ee6bafda4344695fa6f52fa87b4cecdee3f707d9afbf641dbf76276b3b8eeb57daba9bb89eb57cffe9b9476e5b88ec4f51ff11f2ada2f65f217e23476dcfadbd28fadfd63216db7b57d9fdcae88dc26d5373db (by decide +kernel))))))
    (s 97 (s 84 (k 8 12 0x109d89fca74efb09b5bdc4f6874ff6872dee23713d8ed43d88db56e27a91f8dfc4655ea8e89fc76e57a91da6f98fceb2ae89dc26d0b71dd38fa07d03a49d52eca7ce36a3b58eca65bdbef503f3fd83d3bb6ad9ded4ba4df84e9de51fac6d0b6e5d3fecfed4bf1d963aa5f8ed2bb7be91658c45d9eda46e23719b79e9ffd6fa83ba4ec4e51fc575cfb41b5bdd36ce7a8b96ff41d89cd9d2fda8ec936e7d73e9d6eebb219cfb2bb1fed2639ea8fdcf741b28db67637ef3a83ad9d73c47b83da06ce366fd52c8bd55c51f97ec6fe1f1bee276a5d79ec1e9dc39b35d9df62b4ae2fe9cea4ec3ee836a3b55ea8e9dfaaf5cf6b1b42dadf637af7d8debcee275eee836a5d52e8b6e576b7d35ec9ee33246e2370db31ea2e5bd35d83dadf493e81d51f9c6cef701b (by decide +kernel))
    (s 89 (k 7 11 0x131d80ccbf87eb56e77b0df79f9c760f6d5a033cf5ab57ed3768bd7bd07d7bd1bb98fc3f4ff41643d01ba1db2f60f43f63b356dffaffd8dda6f5efb43b83db5698dc174e3f07f79d0db87ec06e6b73bd4bfb6fd2fa87b87e9ffd4be9da27671d42ca5f3ffa174ffe77997a33b7bdb6e43d43b45ebdfcffea5d67db6f5abed98b3a3ff9df98e42dcdf693446e1f667bafebfe7fe9dee03719b (by decide +kernel))
    (s 109 (s 161 (k 6 8 0x31e9dfe33b539efea3f2fdb2f517ef7f4ec6fb98ec8f5cf4164efc4ee23b3bdafecfe65dcc6def711d7bfc6762328edf767fb (by decide +kernel))
    (k 8 13 0xffa5fd9fecff62bf13a4f67fb7ddcbf48332f613731f7bda5f67b4a7cffa97f51d19b9eec67677685b8eec67d47446e1f719d46ca59f7a8592fe75d51dbdf4eb4674eb18fd0b69bab7add8c7ea3b1fdcbec87a85d7bdcbfcdf6fbd73ccbd7bdc4f5f71ee93fdbed97b31f4efcfecff671d9fe9c69ccb7b9eeca7d4bb19b6ad9ff4e3f13d5bdb9ee9bb2bf93fa47633711b45eccf47f18f4d3446d37671d99fbde4bda16e1f667b65ea8e87e98f5ab32eafda6ee37b3f917e9df89fbee42ec4645ea8e9edce7537a85b9dec4e90fcbe73dc36e1f6b7b9debdf4eb697f38ecc695d31d7bdadf69bb15b7dda775cfaa5917697a2767fb6ae9c76272dfdcf733d3fc85b45ea6fe2370fb73eadfdaba97b6aec464dd9bee4f651b (by decide +kernel)))
    (s 114 (k 7 11 0x87ec67df7b19d21fc3ee9bad5a276a3b89ec67633b2ff89dcbf5ef6a3b80ec4e2fecaf4ff6a3b9dd9dee4fb0df43ecc6e87afff86c71f98ec4ecefb43f38ec069adcbedffb0da034e6d476e7b43ec8e82d019ef28f52fa77b3afcee8cfbeee33b2b903a7b8ffe8bb4ef9ff6af50fe5fb19b51dc674e3e97b89db2ee27a7bacfa8baabb43b7bfbdf54743ee33711b (by decide +kernel))
    (k 8 14 0x127d89d13d87fb76d47b3dd7bdc1689ea06e6366bd51d0ffafeb2fdef719b65ea6fe9bb27f89d9af627a85f51dc3fdbb6b7d7ffcf698d946e1fb058e3a9df98ea6edef731d8ccf7fa4ea17e2343ed47743b36ea8fc6bf39f36ed6f473671b80dc4f4dfe41f87c71d4edb9f547641d51cdd8e326ece7aa3d42fcbf4e339ee1f727b7bec1f50b44626fa8f5bb633d51c71b93dc4f517ea396f677b7be9c7cf7a8fa1faa3b93da06ce3b19f2fe90fe73713d51fb66e73a63d51fcd760f671b73da8f54b467e23683d82fa4760beb7d93cf78ffb27a276a5b34ea76c8370fd52f9aee0fb13a27ae7f87da8ed17705d47cb1a37a7fd0ffa2ee37a8fb52dd274ebf19f97e9fe1fd9ce51d9deccf735d89ea2ee734e76371dee0370db (by decide +kernel))))))
    (s 101 (s 114 (k 8 14 0x13fdc0fc767dfd57627f07b91ea8f60fecfb53ecffdf7edbb33da475efea3d91fbeee87707d8cfcd7613681a33afbf9aec26e53719d51fc1f537681883745d6af937d1b1ef52faa3a6b26e43da3634dd57647b19d6ddbeed03667b82ea37e8bb4d86b41694db6f5573efe9bb09b7bec16c6be81ba1dcbf64fb4db9ad09f90d6dd43d07d7bc71f67dce751b705b28dcc6d4fa99a6b41f63f739da1ea66e1371dd7dfc264cfd2f66b25f60f6d5b8cda675ab3efe13467e27b09f93d98ee9ba8799f3ef60f356c9fa8ba3b42628fabf677e39d31c4f8bf68b8ab66d93367fb4cec17e0f26ee7b6a3da1d338ebb35f51fa8f63f723b3fea5f65f723d8dd05b9fec6fd0f64dd73d23f9afc276336a3b83da6750f24643ec6edf7687d4efa8e6aea36e4fa8d957723d57f9efe33a87b2afcf76474a684da66e27701b (by decide +kernel))
    (s 89 (k 8 14 0x14faa3a6b1ffe53b11a3b46f677f35b7bec47e0b46f60bf11a5773fd89dd0ed1b739d40fa5ec0c55f3dea46dfb707d82d21d82fe17c3bf21d26db3f5ab1fee37af7a2bb49a0b68dba1da67533a8dbaaec275ef46e26d9c6dabaffdb1c99b0eda07613b3db82c49b40ea6667fb574ff68bb8aec1fdff4eee6b749d22fcf751b705d8decf6c8be8da5371bd45d63ad3f35fa4c97d43faae90d946f0ba55d6ad55b9dea37c8b4f6d036fdb98dcff50faa3d82d23a27526dcfa71f90dd0ee37a87f89d29d51fc4ea4dcef63725f557721b7edbff697b33a0f723f4cec7fd17721d8fec7f6c7729b91ed26e77735b80da47653f5dd88c41b7fec4f5b7655d84d49b9eda8f5e74ff6276fdf75ec4e80da1f67bea38d3b81f34edb6e93713d9fdc1ee37aa3f7fdceecd3aa3f7be9eed9fe6fd38fa66d17719b (by decide +kernel))
    (s 109 (s 152 (k 7 11 0x53e9ffe7ff05a4fb53fa9ec9fe7fb43ba6ecd6e37723a136abd0ef9364cee46d33a81f9ed9ff643b41a77587e7f721d90ede6e934ef4cf6abda1dabedfb6fdd7eed26d33b09f57d1fa4f705b89db574e3ad594773fd94d43b9feca75abf35d4cde46e9bb43d4cdcf6e137059ef73dd9ffbdf55f4fea1dc9f67f19eec3b57d57fcef67f643b7ee87626c59b89dcdf5fbeaff90ecfee2b6fbb (by decide +kernel))
    (s 140 (k 7 12 0x1ff64ff09f3aecffd17ea7f89da2f517a9794fb55fc0dcfedf7699d89fa2f53328ebaed56df7711d3afa2e7bdcff53722fde7b138f7eafb7bc55bb8ed2e57fcfe8edbf7517acfd3dfabedf769bd7bda46e4fa8bf57d49d97fd37e6b3dee7faa7f40fd2689dc26e876a7d40ea5ec53f21d48dc9fe4fb1dd84d3fb53fc7750f2364bdc4ed47b49d90cafb89ea9fcd3a8d92f73fb7dda5f547a97893697d4dca38eb6a3d40fa2edef667b (by decide +kernel))
    (k 7 10 0x1abb49a93a858e347ee6f49f653b43b9ffbeee67a91d93da4764ff37b95d3fda1fbeee23743d93fd0f657709b9fec9e99ed0e94ec8693dbeecffab78db25f503709b89dcff5ef20754fae7b84dc168ffc47677a55db6dd1682dc9f64fb439ef709b95dce765350fe67afdb7ddbef64f3f684ec9fdfb206e4faa7f7ee9d7d2f749b3fea9f5176d5b57ec9fe9bf5fd9fda9fdfba6fd46da5eccf73fd8dfa9fcfff5fd9ffa9fd17709d9ffa47623f69abb6fbd7ed21b57dd0ee2773db (by decide +kernel))))
    (k 7 10 0xaba69a0bb019cf731d51e93fe87657d97ce7a0377bb98e9a673d47b82e93e3dd93f4a3a8ff9ee9a6e0b4176273ee93f93ed4f6ffd38fbf689e93fcf769db98ec17d376b7b8ee93f4e7633d29fc174e7731b89ecc69ae957e633efe33743b93ebcfe8ba4fb51d1dd93cffab771dd73c8fda2c4fb9fdd976734c6e03699b (by decide +kernel)))))
    (s 103 (s 109 (s 136 (k 7 10 0x10fdaffc7fe6f43f4cff37a3bb2bb93dabf55fafbba1dd0f67fb33b8ffccf55f3eed6fea3d84ea16d5372fd42fbf6e7b6a3d8dfc6f49b71bd51f98ee2fb2ffaaec76e4f70dba4ecee51ec5ed2faa3a7bb3f94f6ebbaaed7767b73dd79ed56cab781b53eb9697eaa6d2373dd53ed56e3b719b (by decide +kernel))
    (s 66 (k 6 10 0x5bed3687fcdf61ff1db8becae84da47637f1d953b41d79ed27e6b71bd54dcaee13737d5bfc7fe0b6fda7b67fd3aea8fcc7709d4cecbeeafa63f52d1bb93d90748ba71a13663a0ba8bfb9e9ae8dda96d6f70db (by decide +kernel))
    (k 8 11 0xfbd87c53f45f99f517e999076f3d75ea66de7a5bd7eda0fccf697b59d17d45fc6e8cfd87633f0fb26ebcfe1b6a3b45ea97d3b22f53b3f6e5fb0fd41cb7b87ec6eb6fa468cfbf6e77677b8be9cfc9bafba33e67d86dbcecbfaa5f24ece626dd376abb09f9cdcc6cd3a81917a4df84da0756743ee336a3b3de98686fa9761bf55d90d0dfb6d97ee33b0ff86d37b2cec3634f9ee6eda66e37b31f8bea976936b3d9bdacf4f7ea394f719b7edabee73b2fa33e99917b33d5bda8f6674bee2f76dd8dfabf66746e33dd07673aa7f9ceabede7735da0d1bb75dcbf62f70db8decf679fc16ec3a8bd57cebb51f9c76674d76672ce4cdca74d3f19f38fb7651dc6ee1f71fb (by decide +kernel))))
    (s 89 (k 8 13 0x21fad5d9cecc673d67f80ec3ee0f6d5d7bea8ec5d67f83d96ee9766bd7bcabb90e9ff50f687d9ae99ed5339f6c3b0fb35dabf507f35d54c67b2dda8ee77707d24ea8fcd771fd24f9eeec7a9d8cfb01f57da8fe77707d9dec87e0b4ffe3f68bb79da3755328f55328f663749b7bec1683fbce8bec1683fb5698dbdf5e7ed5a336f3d98d5bb82ebde83fbdf623b0fb8cdd26ce36a9d7bfbcfe6f70fd7fec3e51da9ee57735d86fcc687ea1f49b737b7bec867bec169adb6754752fdef1a7553486e43af7a6f719b43ea8f6436f7a63671b23e9efe1fea3f51ea1ed4f6a3da5fc163dec86e3fefdd8ccafb43ecf67eed8e90dceee0371bb (by decide +kernel))
    (s 125 (k 6 9 0x4875ef2afcf7a83b53ea0fdd7467defb3da6b6fdd57faae90fc5ed0367fd9acf3d8cdcc767fe97d99dbf6e23aafa632dee37b11a6bb0db7bd997643e9995f1d74c725ecd768bb90ea5f5ef6abf3aea0697fc7635cf79176a9b (by decide +kernel))
    (s 117 (k 7 12 0x213b09d45dcbf5fb207d3b6a3f9aea0651fce760b731b46e907e73b35f38f98e33ec2638fce7d1b775b4eec3f4c775dd87d0fd9cfcd68ddc4638ddd7d1770fd5bd39d88c81b51fcf6e73b11a37b11d93dade45d9de82dc36e7ba8bf97ea5ee13b0d96fb3fb43da9761bb3da3b6a5d2bf9d7cd71d763be71b45d9c75cff11a7ba75f42dc26d476a9b (by decide +kernel))
    (s 121 (k 7 10 0x11fd7ed43a23f3df41e936a9fc7fe874ef5ff719b2dece767752642dc775fbb2fb57dc06e33a5bd46da0e8ce9eed6fa69f5be9a7ec364dd42d1bd5bd946e7fb1ff8dd01b45dc36e13a4ff90ec4761b71bf31dd8750baf7b3aec6ee134aee57a5392fa6bb90fbde6cecaf653a6bb2dda8ed176a9b (by decide +kernel))
    (k 8 12 0x3aec3e31fc3f6576a7d86fc068bdcd762fea7d88d2bb8ee9b6e87ae7f87d1ff31db96cebae7f86ec5ee571d754b217e0fad9b35dcaf61bb17b2ddaa6e0baf7a57a5bfa3eaa74b7707ba5dd1f6c3b0d8e370dd98ca7b73dc2763b4675bb40652dc3ed17701d80e8cecc7addd54e9c6c67733f7bdc8763fb17ac7673f35dc0751fb17b72c73d2fd0dd7bd09dc7fc3edff18ee2f23f4bf4aed53701d3afc074db14ecafe75d36c5bd25f9c6d1f671d8ee9b6cbf68bb51da3f547237e1b357547aafb88ce5b90ebde84e98f62f46ee57af7b51daa6e476abb (by decide +kernel)))))))
    (k 8 13 0x9dd7dd47d99cabf9ffd27d3ba6bb89d9ff4efa69a77711947709d8dca3f94ec7fd3b70ff8aea8fe77e77f42d119f76e7d8bec7ee13f35d8dfbf7e6bb45d8fdc26e53713d8dcfb9cfa77a93f358efae7a8369dd46d49f9ac69b84d906e636a3d8bfc4e7ecfb917b09a4fe77b45eca75fb71bd51fa9687dceed47aa5a1ff1fba4ec7688dc66dcfb31f8dfa1754ff13b45ebeee53b35f51fc3ee7b6dbb1ced17e83427e3b217df7b3fd89d9dedb7b1dd94f937547eb1b3bdb6f69beebd6dc4df58da16eafb55f8ed11b8cdc775cff0fd8efa16eb7b11b2aea4622ec76e6b687d3fc8ba1ff1bd88ec4ed5768bd27fa1e3af9de75dcfee7b6a9b (by decide +kernel)))))))
    (s 128 (s 84 (k 8 12 0x8fda0cddd2ceac6d1fa59f97ec7638dd06ec3723d33ec6fd676bf933721d2cea474e368bb9fcfdb58eb0e94ed5ee834a768323751ff43b5bddd7493e87d8bfa3fcbb6a5d84e9d652d41b89edd7d03671b83dcff54befdba4da37523177e53b07f4decbed33687d90c91f7edadf60fa9bd97da66d23afdb2cdb3f54b3af56f69bd5dfa66e5ff45d8bec5f68b729b26ec8fe6b707b5deccfdd73f6ce36e7b8dec8f697ea3b8dec86d67ee7d9dc8bd97da2f5fb6fdd89da5f4cf3af4b74fede76bfb4cec1f6476c7b8fdcf75574bf4d722edd7b1b94773dd45fa074e328ed4f6a3d79d3dd8ddacec87a99d83fc26e0fb41d97da2ed17ab7d9ff9d7dd7713ba8ecfeabfbfe7ecfbb7dec275d76b7d84fa8ede76bfb4febef5e719ed8f685b (by decide +kernel))
    (s 76 (s 38 (k 8 13 0x67eabf5f7f23d89dd5fd5fb2fb32ea468ddb2ed5fafbf79cbfd9bfc7f5cf1c6cb36fbd5ff9b6df7acbf8bd1f9e758f4f726f51b71bb52eb2f57f4fede7acfba2ed6698dcbee1b6fdd4bfaef52fa7b99773fb9eea6e65fcc6df7acbf41fb2f55f467de76cfb90da2ed1fb23d36fc36bcd8bfd17b23d82d9c6cdbb19f36ec3684d23b43dcff517486d97efbd3dfa3fde7e7fd3dfa3fd3748ed5f723da9ec8fe0f6cbf75d1fb63dbcf5e7abfb6ae9dee3fad5d83c77b67ecd760f743b38dc7f4ababff89c59b5febcfe27486dfb6afd75cc797726ee0fa77a2f22f523e55abff1fda2dcd6e37a9b8ef436d1b6b3b (by decide +kernel))
    (s 50 (k 7 12 0x163aebd43db2fd5f31fd3f1df53f47f64721fd97ec7b36dbef4efeaf9ffb2ffa1d3ff7deb3ed9769f9ffacbf63dc86df7b3fd90fc7fd23b19fa5ecd7e7b48ee0f687d48cfbb97ea1fe0f15767bf23b89db2edcb677d57cf3d67f9af64fab78b373fb65d9df55f28f577206e2f6afd4fdac755ff27d83ed475173cee5f671d90e97eea348ed976c7bb2dc3761ba87b31eade90d98f5fbaf3b45d0dd90ca3b5fdb1f56fb0db45e8e631ccfd5bdc86d076ebd98fc6e30c39d45f9aed37685b (by decide +kernel))
    (s 56 (k 8 13 0x2af59fb1bb5fec4ed8faebb97e977d0f33fe2fab397f73bb98e9b64de9eeb6de176330d6e0bb6df51ecbeaada47633efbba2ecffe0fa87b94ec8ee276e5b8fecd7d2fb3ff51c91d90dbcf5ff14ee3365fd30fcffe27ea3d7fd9dee27b19f9ad07b59d95f64326f4aff6df2afc16e47affd5df95e97da1ed8f723d9aecbee6bb1fb9ae9efd1b056d0fafbf9fed5fe5f44ed1ba7b82b677b79ea6ee1b6cbb36ea0697ecc7e5fb85f36daff503717ba8eca65decff63ff23997739b72dc8f673efdae7acbb98e8561efb2f4ab605bb6fb2f4efe35b90d9d7597f23d65f9dee47acbf4ddcbf567a9b8f7a77b65d856e1b6e7b (by decide +kernel))
    (s 44 (k 8 12 0xbfd79eb1ed1ff21dc2d23d9eda6ecd7abf9676fdd46cb3f91ecc7f0b6b3d1adcf673db1f633a9b8abb19f1adc86e27b19f59db2ecc3a8dd15f9aed67e91d8dea2e2ed9b770b6b7d8cc35b9ed21b3bdbaf5fbab3b4dc8fd7eeaced370fee43a83f83d21d63ec8647d9775ffe5fd9ffc4ed67719b90ea6ed97655d35fb2f58f23ed63a6b937713d59e9efd373ced7f6afb72ecff65f4e686dc4f5ffb13997721b72ec4f61b6cbf4edc1f5fb18f51b32ed67677bceda6f51fac7b36e9ffcab437ef36e7d9bdb2f51fe7fd16fa4665f9dee43661d73ecf7cab69bd36d9efe27a8db59d856d8fa9bf24e9afd372fe86fde6e1bb3b907ebfd86fa6ee6f68bd1afc3635eafe86fde6e3be83d4dc91b90daff4c3e8dd46eb3ed7f1aed67685b (by decide +kernel))
    (k 6 8 0x8ceacfcffa77b59ec77d0b66df31e9fe59eb2ed0b206d7fa7fd5bc77b86dd77597a63b3fd3ddaed3ddaed19f31d9fe40dc9f4ffeb7a1b635b (by decide +kernel))))))
    (s 72 (s 140 (k 6 12 0x273b29d38da075fb681d67e8e6cb3a1991fb1bf53c49b9aeca638db96cf7a7bd90f966e43b59fa5ec4e94d9c6d6766bd3dfac663db2ede7a83f59cc7ab3b2f9ffb21b58ccbb8fdb2f503eb1a5fb138936f3d67fc87dfb6afb58eabfd8fe85b (by decide +kernel))
    (k 8 14 0x377473ec3d55cb3d42f9eeca3685d3ffbf640da17567ae7b90f976e6ba9fd86d9df4bba398a326ed87a9bf7ec51fb0dcef61f53ee436cfd57fcf6cd7685d73d05b6eea064fc7fd63dac6c8bac7963b17b9eea06e0fb23f33ea2e58d2fa3f6e7d8fcafa2f735b9aeb2f64f6b7a1b649b7eed5760b4d6dcb4d75cfecba43b6dbaac39b9aea7fccb66bd4deb1eb6d9af55ff3db2cdcd7597e5df65eacfd4bac7b9cdacf5fb6cbd2efc5f597ab3ba9eb1ee736c3d46cb3f7ed966d2fa5df2cfaaf5cb649b26dca6daba81d86c85b38c81d2eea1626dd6766bf1390f37638d8e6d4fa6589b397e4fab7a1b675d43cafd26da174cb735b24db9750bacba6b68dd8decc7e1b49eecbaf3d93dc5e9adcf635dc5f557ac39cb677d38fa1686dc4ecb3709b (by decide +kernel)))
    (s 64 (s 44 (k 8 11 0x83ecf657ecf7e636e5d16d31a2fab1f5fc55bb6dbf7563b39b8ed19b8becf69eeafe9cdc4f53f356e13751d6aeaffd634d6dfbb3d997b2fa6b71db61ebcf57f717d47fac6dfbb0797f2bf67b731b9cdcc76834f673ea37cd76f3d4efafed1fae7f65c5db84de76e43a4ff6aeafee73a9fd6adac6de7aa7d4fc9fd2edcbee7bb0da276d5d79cbfb84d9c76273ce4beb2ed97b17d9ed07b9cdcd753fed5ba2da7769f5b760f739f53ea7e6adc4f5fb731ba4de8769323751bb49f98d906e7bb35a3b6a7d35fb2e4feafee13685b (by decide +kernel))
    (k 8 14 0x197a55f4fe907cbb0a750b67fb84f927677b35f6adc4f5abeb3f63ccbb8eec2689e98e6ad8a7d3fa47f2ac49b3bdb2f67bf1df52ca5d1add2763b4f61ce9fec83685b8cda7f57f43766bb1fb8bc85a8b6fddaafa8f61b755d97fc1f5476bf84b705a636a7d43f957cabb49b8ee8e6e536bfdb2e8e7c87b49f72ed96c87b49fbad8d7c8b1ded0b296d97b35967f3bd8bdc76e336a3d47ea8f57f717d47fd2766bf43967707b73dc4f50f41fd0fab3f5dcd5b3aeb0fd47677b2eea5fe1ba9db97fcff567f0da276cfd72fc3651db2ed0fa8fd29c8fd83da8ee1bacbb2bea7fd7f685b84d9c6e2fa9f9fbe97d4fd1df52d1dd65fbf74c7ac7fb2dabed17ac7f8efa16c73719b86ea8fd3f32f4bb731d63ed06e2fb1db65ecd6dab6cbd63fb9f65f28fe2f765b8bea8fcff33f5971c6e2fb0da1bb63b1cda16e13665b (by decide +kernel)))
    (k 5 7 0x7fd8ec6df2cfa77cb3a4dd2afce7cb3ee5b46db1f633b098cb685b (by decide +kernel))))))
    (s 134 (s 56 (s 99 (k 7 11 0x93eb2e79c8dd4dfcd633f92753fa69b45dce6e77af3f46eb2edf7af3facdcbf64f3df64f536d17adbf9cdc46e33709987af7f7bebee42fbcee43b7fd8bc87b9de9a754b24699dbdee236a9b83ecbe97e9dee5fb1fb43ea6e3ac7fa33a7bb48ed6768b68db4de9a64fdb6f65f711b79e9ffe7f3df51ff23d43fcfee47a8ff91ea1fe7f789b3ddb6f4c3a5790f68db28ecbed97699b (by decide +kernel))
    (s 93 (s 108 (k 6 9 0x1074ab22fd1fa779374bf60f687b3aca3d51ea3fd8768fd51faaed03677dacfcc7d47a7790fb1391771db46d99750ff13917e87d9ae866d674c6cf7b13f97ea1ecab70fda7fa3f5974aedd7b2fd35fa1e87da6ee3b699b (by decide +kernel))
    (k 8 12 0x49d43ec6fe1faa3f83c81b8cdd87627eb7f97fa3f51faa3b8ddcbf58741ed53707da0ecbee0fac3b87ecbf4f745ee73ef7da0eb0e43dc1ed03749b87ec8f61ff0fd91fa8ee0f6a3d53d9ff547ea9f97ea8e87ecde43da66d376e7b8cebdfd2f1cf613f19a13b19a636a3b67ea36cefab7f48dacf59fa8df91eb9ec77681d75dcd7657e9ba4321f5f7e73f89d35d59dd66ca3699b65db775efa6fb45ecbfdef36e48dc67e0fa8bf9cec77eebf2bd8efd66ea369bd97fa97eb3a91b7bec76e33699b2decbf47f699d43ca7a5fa83b4cea3edefb07d43ddefd1fb13f7bd51bbbddef65ff45fc6d90ee33a83f4cfcaf4ef23ecdf6c3d97d2fd8bda6ed53711b (by decide +kernel)))
    (s 97 (s 84 (k 6 8 0x3df627af7a3771bd9dfc67657446de7733d8dd07b7bea97e23eb78a7b2fd8cdcefca7b11b79dcef637f27a23a6bf97dc1ed07707d34f9fe51ec6fe9769bb (by decide +kernel))
    (s 72 (k 7 8 0x87d34f9ffcd3acba230eec73aa5d24da2f53be7f8d3667baaeccfcffacbb33fd375b7af78cf711b8cd8ef4ffa67b3bed06cefb41f33fb9ee1371bd42f9df6336f3d5bc69b4dec6fdcf68bd3df9cf4fff09d3af9ded2f6b3997639d34fc9fe7fb27da6dc66e23759b (by decide +kernel))
    (k 8 12 0x25f547147e4fa9fd1cd99633e987e57675d51ee17537651b98d906ccfb59a575674eb697d4fc39b51ec9e7bec3e4dd946e3b69bd4dea8e45dc1f5efe3bf4fd9a6e0fa8fd4fd9a74db47749fe75d34c41b1cda2ed3b6f7d8cec1e41d07d4dda2ed37a9789fa878eb677b46da8f4734d750f727da7fc1ea4da5f473e879b3707d4efc26de7acbf9deb9ea4ca3d6cdd3ed47b07b93eb9e83ebce88d19b34eb66f0b63bb4eea8e4eeaaf4d7707d47d5fb46db3f4ff32fe93b2fa63e8fb93dbdf52ff07d7bfa76cffa8f947735b52ea7754b13ed0ba779e7b49b6ccf3d83ccbbb6da3f54b28e32da3f5974aee33667b51ea5f4b3641d6cd9af53b32f53be8fd35dd7ed1b72fd83eb3ed47a978ff721d84eb6689da8e47dc9eca3681b (by decide +kernel))))
    (s 101 (s 76 (k 8 13 0x46752fe7f8c72774cb13ee27a7fd51d9dec9fa77f8cc9df1ce996d1773fd7bf997e33e8bd46dacee4fa69923b3191b6a3d98ec16e0f68bd79dde76bfb3fa6373fd98f9a6e1339edcfb21f82c4ff3fea1ed17e8dd73c97b46ecc667e9a6d4776fb93ec6e7de90f5cfa7fb89d9ded6728f637f27d73fade89dc675f76f3917759b1dd9af517a8fa0b6e7d27eceece7a77b40ccfd26fa474d768bb43db9f503acfb51dbaec7bb6da73e9bd2adcaf47ba3dda8dde6e73476e6bb61a73426e73a69fa8ed2fd37b27b9cd31b82dce74efab7f4dd31b90d9ef4dbf1bd9afa2f59f23eb9d996c9fa8794728f4ffedbb67e9b759fe8db59dcaed17a9bb67e95e26c8d89ba0db7decbe9aec76e5fb09b36d9deeb3651b (by decide +kernel))
    (k 8 12 0x4d750feb78afa75d59d13a3b6abb3dec4f517eb7b55c9db39ea9e9aecc7d47687d5bdc17467e878ef68db8cea9fcd3a59d73e9a6c9f669d73c87b4bdcd75cff07f8ccebd73c49f73eceec8f707d8cd31b51dbdf483a699476a3d83ed26dcf68db73ea5fd471dfe4fb39a576fbd31fa8fd2f466db7641d8cc97d51d09b89ecafdb3f07d84db9f4ebf35f84fe16ca3709d84eb6695dc2760f6fbd8efa368cd99ed57681b8cea9fcbfa87d98ce7b98eb6fe736b3d4dc97a3368db8cea6e84e9dfe27e75d3dcdbb4edadedbbb1ff8ceaced57691b (by decide +kernel)))
    (k 8 13 0x135d8dfa7fcffa9dba4ed276136a3d6cdbdf547427d47b39b46dbdf613ad9947735b6dec868feb666ec7bda4da8ee33681b3dea1f5174eeccfb078ef71dd88dbdf637ed9f7be9dee6b71fd73c8db4cda07643af7a37aa3b43dc6f637b1db73c81933677d83cf3a2f22ed536ebd21ec6fe472aecf7a859e765bd8cc87d73fb9f51b709b73ec5fd53675d98d2bd8edc6fdb36a3b47da8f547b278a7e87d32da16d47a8db51eb6e75fb674cb727d34fc7f6136d9a576a3d6cd81d34fa9688dc66d03721d45ea1ee9fb1bf8cc87d8bd2bb51daa6d4f711d75fbee34e9a75d7f39b8cec7e79d9a75e7efba0f67bd53d818d3ea5a33f11b40d9ef4cb36f50f1dedb341f5e74be8fd93f667ab7b9fe9efe336dbd93dc46d33683b (by decide +kernel))))))
    (s 44 (s 76 (k 8 11 0x10badbd4bc7fd4bfb1ecd369dd6dfcfe67fc7edbbb139232be73c8fb41ecbfc9babbb4ddccf5d73ee75e9a7e77f13d73dd36d07b07b99ea0e5dcfb953b27a2772fb90ea0fe43b3b8f7f21d41d9a7e3f67bd9de9ef643683b34fa6e42d9ef5372bede76bfb19e99756fa8d8ff1dee276c7d4dcf3b9bed8e63ebced076b1d8cc7bd83c9bb1dda7756fe77f47ec16d1fab1b75dc8f63bb13b45eadfd6fa7fba6d9ff627ab7b90d9ff51b13f66366596fa4df48fc874e7677b47d9cf4eff1fd47c33b5debdf663e8fb27da6eca36cbb (by decide +kernel))
    (s 66 (k 7 11 0x237a9ff5bea9fe63ac3f4ddbdf57f29e61ea6ed3f669b12e9ffca3ac3f46c5fb4bf9ff60f25fd7f6abd61e9fee27ac3f65c8db47da3763332fd4f681b55e95fca323646ed16cd7af7d61dc6fe3fa8dd9ddbcee3b69bd73cc3f4feafee1368bd53fadf517b3b8bfebfd36db0ed076c3d4dd9a6d5367fd55c9b95320751fee7babecee79fb1ed37ac3f3feabe6dfa36d6f46756f2aed97691b (by decide +kernel))
    (k 8 11 0x5676932c7d1be8dd26fd16acfa46ceba63fa4ec9fd7fadba33655b5de9df58768ff6dec67e9332ed1b681b58e90763b2c7d1b6b7d47d17d47fd8e46daa6d4fab1f3aea0f563e8db54d87751be91b24dd86d53a9dd47ccbf3aeb2f55f156d1ff19b3fea77d97ec3da2c55f47db66d0368fd4eccbd2afb2f68bad9b61eb2fe4f67fb4bebce4beb2ecffaabd4fc55b47dc66d03635b54eb9f48b246d87a8ff79ebdf51f719b2afcd75e7e63b40d926e9b6cbd45fb2f50723e58d9a760beebdacf907dd7af3d9fdc76d6368db5bea7633e957c7373dd3bc9d9636b1d3dfade31ea6e5bcb1f65d9a6cd7aabf9eec9e63fa3f56f32e3bdac6c9b663d31e95646d9df4c7e83d46d936c93691b5dea0fcd3aaf92fa83f53c63f3ddbced87aafd41dc1fde723ed3badbd4bda3f477677d4eca78a36f3d79ecaed3ba91963f07b33dbcf54feb1f75db2ed03739b (by decide +kernel))))
    (s 50 (s 76 (s 140 (k 6 10 0x69d2ffcefe6fb11b2ac8fa5fb1ff88c77d5bda0ed07a479b7a9fd97c87b4ddbdf623a83f43d95ed07ab1b63daee3bea8fd6733f517eb39e7697d67cfbb34ecf7e0fecfd5bc6396fb07b3bda1f60fe9bb1ddcff63bf4bf51cb19d76cbb (by decide +kernel))
    (k 8 11 0xabb1b97faf7b79eaffedbed9d5ffb76e3fad99076f3d39c3f963adbb65dd86df7b1ba636a5d65eafe57dabf57feebd65de46e5fabff98daff4f7ed9d65cdbd65d91b41daff663655b93dbaf577a8fb83ea0ed47b51f5fdc4f57f32f5773ce47d9df53f20ee3ba8bf5ffaff507611bbcdcff667f2fd9ffbae89dbaf627e8bf5fdb2f5e74bf517ecbf5dd13b47da1f5f7a7799ff21b41dd86cefad9907e83d51f9d74d71a7e77ee79176bfb98dadec73ab1a7ba19b35ea17c73e51a3b71fd88d91f52da4642eacf63b6afd8bdcbe63c87d34ea97e43683b9aec8f6b3b2fba6d94765ff23d8fda1ee4332eec3717d6efa0e63d37d73faeee6369bb (by decide +kernel)))
    (s 72 (k 7 11 0x42ed87d97a55a4f677d58faded1fa7fd40f9d665d98f503f39b33eb0fd1fec3d31eac6d976c3d5bdc46cd7aebf57ec56cc7e63d40da16defb11f5bed66d97b59fa6d118eb687d5bf916c93719b24e9fe4dd61f58ea6fec3f39b3fece7503759d61da9f537b3bb88fac6e33739d9ced86d63b07f75d19b4deb0ed6f69bd5bd3dd3ffbdfd67acbfb0dcc69adabf5f7b61f9adce6de7af7f58eade65dacf6b3ec3b8cda16cd368fd3aea0665d9a640ea1eb0e97e45c69b9cdc9f633126d03a69d24cb1b87eb0ed0b709b (by decide +kernel))
    (k 7 11 0x45eb0fd37ac3f87ea6fc9fa87937ea796f68bb42da1f537e61b8cec67537a7fb5bece661c83b34dc6769bed9d34d39b4ed92762be63f65f9dfd47f11d3bd35d3fcbfb63c97b7beafe4fda16d63685d9cca3d6cd31d42fce651fc26cab49ed7fb31d57f97f673731d4bf97fd0b709b89eb766cd9fed47aaff51ea8f613e8fb65d9df507aafbaae9ff4d3ea3b65d8d6d87adbd1ceb6633dbae65dce6db7a9fd6dea5ed471a6d47aa5b4be91f547669f47eac7e3b6cbb51ea9633fb0ee236a3d31eb6ed87216e33681b (by decide +kernel))))
    (s 32 (k 7 12 0x22f56fed9d88c81f51da07547eb7d79ca9b42db67503f35997aa3947a85b40fa17523719b42ea1759fef3b54dc675971ff50b681f48ca98bf6b3b75eadfd0baa9f40ca3b8dec47503ea3b59da0756fab1903276d2332ecef663d40eb66de7a81f42ca9b4fea761cdaa7553a85b8ada0758fa85f54dd06ec3b3bf8cf92665fa9750b691b41dbdf50be6193bab1b63ea17d53675d84ccbf3aea16d2369bb (by decide +kernel))
    (s 38 (k 7 11 0x163a6dd2bea16d53745d52ea1768b629b79ea0e34f9a769be7bda6d85b52dce76ebf57d65d4db84dc66f13a69fa6fcbf68b669da8d69a6b72fdacdcc6d33699d4dfc1f4ef49fc53709d9cd69d9afa66e63711d97c87dbbfd4f4f772f933e63d3bcb1b65db2f6ebb4da236bbbacecefe2330ee33691b (by decide +kernel))
    (s 20 (k 8 13 0x31ea67d33a7fb75ebcfd0f6a9d42da8f50bf11903681d3fd35f4fea07cc3b11923669d34e9b631da66e3371dd54d9a757fa85b4cf957523721d31c81b48ea0631d35b4bea7640fa463fdc7755365fb59d9ff5534c679ea8e79ecded03a1db59ca3d42d2bb48e99f5d7206d976cfd63c91d40c1db35dc66d77a91d54d61b54ec4750b206c93a75997e85923719b3feaa6b6eb67623216b0dc66db3b31b95d94ed4f6c3d8df9ff6236a3d97fa675b7f4dd89da675d76b7b4cec9fdd7e99d89dc46d7f685d3fea07d2f681d4ed93f56fe7bd31dadf6571fed33699d9afb6f5efeeba33691b65d9dee13a77d4fd19b48faff627e6bd5fc75b4cda175d7b11b75eb2ee33f11d42d099331fed03681d36c81da4db664fea16d5368fb (by decide +kernel))
    (k 7 12 0x8eea2f5d7af793f669b42fa7f4f7e9d963639d34c6df2be947c93aa5b67eadf53f5d6cd3685b54d9ff553a85d35fa6ee576b7d97dbcf4d7ab3b8edadf55333ec7fa61f54c7faeb31ed63a3dfa6fc774d7f7bdb5fa0f67f6cbd35fa16cd3661aeb719b18e9a697ed17cc366ddacdcc6d33677d83d27f83ec1f5776a9ba4ecaf597727f98dc47643a69893a6987b74db8ad2fd97edc6b7dd37cc3aa9d6cc55ba8dc2753fa69ba4ddd6e33681b (by decide +kernel))))))))
    (s 110 (s 84 (s 143 (k 6 10 0xa3d36ea8fd07671d51fbffe77b21a6bf29a37f0fb51eb57e1fa5390b6a7b67da075d72af687e83b59cebd97dc1e63db6f53fb07b97d63d9fd15d35fbdede76bfb (by decide +kernel))
    (k 8 15 0x41f517e87d45fc67637687d7fdacedf7a71f4cc87f4ddc4f653b07b5ffc1f53331ee33b0ff5bcb7d83daeed07723d7feacee7fa8ff89dadf61ff13f90fc3f633761b89ecaf5ff466e9b6d5f87ebae51ec4edf74beeafa91a43f0ff9fea1fe1febbf89dc6ee27ad5f5dea0fe7ff4df43ea8e58d35b8cd9c750f357e53707b6aec3f61328fd77a87fb0fc1eeafb15f7dfa1f60f6d5b36dc2751fb07b7bec1e7dcd5b40dd26cef719d83d1ba5fafbb47fc3f567671d5bfa3fe1ff45d97ec66e9ba71a53707b5dda2f6274be8bec5638ecff5d7ebb8d3729b83dafedb373fd75fbee47fc3f4d7f3bf41dcf761fa53b8eec5651ec6e84dcaed17afb9e7a8bf51d2bb53da2f5f7e8fb67d95f61ff19d8ed0ff75dc4e89ed27613eebb97dc575efef3b8bec67de7b15b83dafee3bafbf33fc8f507457def70fd75d2fb8aec1ed8f685b (by decide +kernel)))
    (s 64 (s 56 (k 8 14 0x2774d3edbd89fc1ea6dde76bbe3dd34fde64feb87473791ba6dcaf6c7ee1f52d55b88d9af567ec799fa97f1eea76dabaa39ff41e3bda169ddbcf57ff35f9aed96d47afffbad5db8fda8f58f3ffe0f32ee7faa5d87ec76ea369fd4fe8f7dc3675d52dd36e23719ba6eb869bed56a0d75b8fec1ea0ec1f69b711ba0ed0769b32ed3b755da2d51d95ed06db76a3b88e9fe4ff8f750b717da6f9d6eeb785b88eca7eabf1dd94ec7665db1f60ff11ba8d96758fabfd89fcae6ddc9ee57adba87741bd6dc26db7ac797f36f58f2fe94ecd763373bb2be9fe84eb1ed4bb0999f711b3bdcc76ebb2fd63dcbf627edbb84dc7665da66d87aaba3baf7933b0fb59da7753345ee23b07a2f4875876bf93f6d9b (by decide +kernel))
    (s 63 (k 7 11 0x97d63d11d6dfbce4bea8e32da8f623e77b5fdc2754725e65fa8f4bb71fd87ccbd8fd09b6adc275ffeffd31ebce4bd97ed2faa3a1f685b89ecff6373ced2fb09d51dc3ee236b3b8cebff6136cbf6afbef577ecba236dbd8ceb1ed0b6a7b52eb67d8f2ef62f68fb (by decide +kernel))
    (s 112 (k 7 11 0x17752fabff79f9a6d33a99d8fd1bb8beb1f51f707b3bda7f4f7e8f9b7a9f8f7e9991f466db7b4df9ec65b33e96e6deeb7e13677d4cdd3767fb3dbaac9fd34da8f51f426e9370fdbafa3f67f71ba33629ba4ea2f48ff19b51f906e236a3d1aec47cef699d32dc77473f0986be9fd55c59b47dc27623ec794f685b (by decide +kernel))
    (s 49 (k 7 13 0x133abff65ea5f4b7699d43da0ee13b1194f715da4ed3697d0fb90daff4f7effd9efd366ada5f587699d3dea46d2f17ed0bb3bd6adc56d0baa3f79ea5ee936b3b5dec5ee3fb51da6d3bf87dbfe6afbdf687a99f53cffb65db0f5b7446d8f6cbd53e9a6d57a97907e8bd65fa9ed2fa9997f6dbb8bc83d61d0ff7dcc7b93dc5f5f7e97d51d2993345e65eb1edff71fd32fa5fe37b2f8ef6d9a1f735b (by decide +kernel))
    (k 8 14 0x87ecefdb344643eb57de730ed8f42767fb13fa1ebdedff6cbb59fa975e7e77d6afb0ecefac7b27eacf5ff73ff65d9775e7a21d65dd36d3bad5b4cc59b4eea9749f6d5d8ada7753f3fee7facbf48d906d076f3d88fc4758f72fd63ebfee2332ed4f6f3d88c598d3b1190b1a7533aa590b635b51ea8f54b641b35dbff69344f6af699d51d2fb33ec46cef6bfb65eb67597537d0fb11b34eb6679fa77597775b4eeb2fe9ba97f34db56d07775d4eccbf90ecefd2fe499ab677b6ce9de8bfc8647da7f5b72fe3bebce79eb0f6271ded1f697d47c9dd1adb2ee9b6b3d3bfac76634d6d3be77d4fdb56cb3687d58d35fb4e8e653c9fa7b6a7d87eaefd6325fe7774db63ecf7cd3b4db88d996e23a5d9d7a9ff3bea76dab691d4eccbb20db5752facbb3bfd27623ef393baebd4bdb2ed076c7d88fbcf623ecbb53dc87643b318cb6d9da6fb562cda3ee4f655b (by decide +kernel))))))
    (s 72 (k 7 13 0xe3ac39abe7bd58ccbf63ec7fd973fed33b0fb63ea7e83dc66e6ba85997b13f6dfb1ea0fcf68deb0ea1da175c372bd6dfb86b8dc26d8fb07d79fb1e57dcbf61fadbb83eb1ee3f6dbd7fec1eb8dceecf7a99d89daaf58f709d6ddb2ee33659b98ec3f5abf35b41eb57d97197cef1fede7b27d52c83b4eeb2ece3737d7dcbb8cb30f53f1c6e6326ee23b1bd42fb566ae966e1f739ba3ecbe45ccbf89d0fa33721b (by decide +kernel))
    (s 76 (s 154 (k 6 11 0xb3a9fdb6f967723745b5fec3f5b7671fb6eb6fd6743fd7fecb8b3669b8becc6e47b1b8d346f63f73bd45c7fd63db2ed8fa69f83dc7f55f47f55f36fdc376bd9cd2f97fedbf35ec6e59d9a6e1f719b45ec7fce3b1bd2bdacfd976fff8deacfe1f71db (by decide +kernel))
    (s 44 (k 7 12 0xb7d8efcf64beadf4d773da5fb09fa8ebde83caff97eb1e97ed67e7f6ffd95db2ee9b6c7d84eb6ee7b719b3fe9a75b7b09bacec27cd35cee13b45b65dc2756fa2dfa2dc7ee53785b9eeacf69b6e1f5beca6d7fb39f9bec67e9b6b7d3fd45b84da3f66fecbd35f98fdc32cee3b771b59ebaf5671a7e6347ee27affd63db2edffacbd3fcb78ffa25b16dbcf5672cf55f6cb96f1a6e5375db (by decide +kernel))
    (k 7 10 0x3ff663f13d87c77d34c25b38daff663a35d98e9c6d7fe69b8fda2f4d3efff59fb2ee336dbd26facf4c363dd8cfa2f633e35b34dcff53ff19d94fb6ed7fa7fd0fd8f6cd3ea58e3711b8feb665ff9ff6334274e369ba3fb29f8fec26d7f6dbb67ea2f57f717b87eb57d0baf3b70ea2f4d3f1bd3bdc66d9f665d8eecf634ed76e336cbb59da1f50fa31a7f743d8cfbded17ab3897af7f38db2f4e73ff56769bd9efc8ed0f657b3bea3e94ecc626d9d6df7a87d65d9fed8f66db (by decide +kernel))))
    (k 7 12 0xf7b3bd45fa6fd6fe65d3ddce6db7abff41f9975b7a67907697b7debce53dc3f643e658c7e9bb42da7f493f11f90c8bd34fc7e4eda7f613f19873b99f36dd3753fa59ba6ea5f5374e6cd3721b42d9c6e1fa9df67ebde52ec6e87da16e43a9bf90ece7d3b645d79eb0f62743fd6f721b52d9d756fab7d29d9a6cdbac3da2e917ceb476d37a69b90da16ce368bb4eea2f5ef1b7df7af7a43685b8bec1e20e96645fa16ce369fb6cda5f53f1ff4d31a762b683d5ffa7ed3b6b1b (by decide +kernel))))))
    (s 50 (s 101 (s 99 (k 6 9 0x1e7a87f4bfc2767f22fd4fe83d7eebced2f6dbb40fbcf50b18f54fa69b9dc91b58dcf75efa7bb2afa4672e957def476defb2bd91cfff7dc87b5dd977567b079ef709d7dd23d7fda1ecaf691d39e9ee2ada3fd63699b (by decide +kernel))
    (s 89 (k 7 9 0x34e9efd0b33f5b7acfd45f916d47687d9fec4fdef30ee7faf7a7736ed2f681b4be9ff4bfe5dd67d9a7d0369dd61da46dffb099abe7bd9dc8ba876e5d45ecd6ce3655d95ed46d0faf391773fd83fa1f5473fee77763b34ec7750b4afea36ffd7bebced1762bb7bec47defb09b37ea2fdefa5db7be93ed473fecbf699b (by decide +kernel))
    (k 8 11 0x16fb3bd7dfa8f5ff6cff40dadf55f1c754f669f67fa46cf7b3ff3deb5667dbffc77b3bd67f9eea1dbeed33709da6f9efdf7acfb51c83d2cc67d8edb574d3753d9efc26d2f681f61eac631eac74cfb23b53d97ee6fa8bf93fbee53fb3ec8ba879031d7587697b48da07623e55d5bcf7d57c77ba6ec87e6b1c6df772fda6fdc67becd6e13699b6ddc8f6b3b1da273ded2fa87f57e9eee7ff43d9afc7691dbeec9fb09d97f9decf7a3bb97ecf69ac87f6adc1ecd3a69daadc7688fbdfcaba99f91f99f5ab47634c97b7dda2f547e97d41d2fd84da66e0f681b67ea1f5f7e97b67eade1df9a7e5f41ed236e5b (by decide +kernel))))
    (s 83 (k 7 12 0x4fea17db3a71f7eea2feefb27917e69f88da1f5474466cd9ef52f2bed036f3d59cfdf7eeabedcba87f38eade6ddc46d236cfb5dcf3d48ebf750bafbd47dd5e79da06d5f6fdd8fda7f523f2fd7bc5fd42ebaf4d368bb6dda06cc7b179f7e69d9cfc9e79dac6e236c7b (by decide +kernel))
    (s 65 (k 8 15 0x27f50beffd9dfd2f53f1a7517f3bf40eabedfbeffa436f3b6ceabe8bd11d4fdbeed03a71f51fc5fdd770fd51ecbfdf752f5031de4becfedfb73bb9bec9fd3fa97a6f4fee236dbb67db57637e7ff4bfa9683ec3e59db9642eb6e48eb96e2369dd6cdb0edd7b159b7eb3a1fb0fd8dfacecd7a99f45dc86daba97f51c81b4ceb96d03ab7d48fa8f50370fb40ec5fdcb41ecef6a3d8bface6cdaeed3fa5fd4bcb1b45e9a7e23ef3d57dc1f4eff11a3f25ed03687d47ecdee23ef39236e5d13d79d3bda1684ebafe3f7119336c7b (by decide +kernel))
    (s 71 (k 6 12 0x1e7ac7f6cc81d42dc5f58f3974e7ac3ab321edef446d03a85b8beb66e43a81d42db66b6d9c6e77ac7f75cbb903ae59e7447d87737b61eb67577713b (by decide +kernel))
    (s 77 (k 6 9 0x26bae5987ed9d5ddb1e88eb6661faef533e9198f63bb48eb6e72c91d5dea66d8f64db9aeb9661fb675cb2eed23a87d99f9ce4cdb1ecd3a85f42ea6604dcd7e1fa99d63fc7edcb71bd87fb665dfc86edb6bbd90fb9642cc7d8fdb976236d9a6f671b (by decide +kernel))
    (k 8 13 0xefb0fd72dc7f637b0fb57ea167edc86d33e97d4ccdbf42eb6652c9f93321ed03685d79d17d5dcfdb48da0749331f53371bd6aca3da9ec86dff7078d36dbd7eebce90da074d3ea3b30ea67d8f71fb40e98642da775b3671b43ea5ea8ea7ed03ef3d42c91b57eb865dcc79336f7d6dc97f4fc81f61ea17d23669d3deabed7731e4cd8a6cd3a7fd6afa1fcbb2964fc81b63ebcfd0b246d0ba85d27dbf759fe5db4cd97edfbb0fa23b59b8ded376236f7b87ec7e42cd9a4371fd67ec46db7671b9bda5f503e99d6afc87dabaffb83c69b52eb66ccfa918cfa81f42dcff623e9fb45ea07d4b69d987713b (by decide +kernel)))))))
    (s 38 (s 84 (s 52 (k 7 11 0x177a6b92f2ef657ac3f4bda1edb7afb99fac3a0f6dbd7ecebb4bccfd95dc1f5ff68bb5deb6e97ec7e8beb1e9dedb6e0f699b9decd7e0fec3b72ebde61e9dec3faffd19d90ed4b69bb45ec6f68f33fd232dedabaebf75ec6f5e768bf8decafd476cfb43da9ee5fad596fe99d5bcb7d3ffd7769b3fee2b0d6e0f699d75daff4ff30fd2f707d8fd15a9bb1f9ff69194b683b (by decide +kernel))
    (k 7 13 0xebd2efa4687ea96e2bab7d84d9d69fea96e93645d36f9175ab3aeecbb1bf7dcf794b685ba9e95fd4bacfa5f69bd6adc7eceba91a57b55f83ed26e5fad5a3f6a5b94d9d751fa85d06dcff537b2ffaedd36a8ebdfe1f596d87a479cbb65babdd27627b29a93576cebb4dbccd93ed1fb2ff89d5df5feb0ea6dcaed4b74fd97fc4ea6d2fd89d1fd9dc45d12d976aade06e7fb85faefb3f54b556e9b566d23711b33ec6e48ca5d63ea46caf446d8fa9bd63ea0ecaf6d5a3f699b (by decide +kernel)))
    (k 8 13 0x137ac3d42dd276bb236d4fa399f7acbf9deb2fd4fa69b22dcd6d97b1fd65d35b2cd9a752feab9371a752fecbb9dfc86d236bfd90fc6f66be77b36ec46d9fb0fd84cbfb8fd9b7623f3fd7bd35f7dda5f4db4d684db2ed3368dd6ad35f27fa5f5d74d7edb67b933f1fd65c69d55c45b3ded9763f71fd67e9ee65dcd6cb3691b6ceaff50b711d53fb3fd2367bda3e9dee232ff63f699b8bdb8750fb1ff55ccff3dc91b4beaffcef47e6aebffe9bb43f7ddb2ed33721b45da6f4f7e6dd42d8e754b68bd1cc7bd4bc39f46eaae0edcd6ecbb4dabb166e77af3f90da46e13b079b747e88eb2ea6ee46cdb6f7d8fd1fd98e957d9766dbaeda5f60fa77b3fea2fd9768bd87d1fb9ada6f5f7a77b45ea5f5f76cbb8fd21b4cdb1ecb3b65f3df8e754b707d9df9d752fecbb33e8e64bfa6eaafc46d236e5b (by decide +kernel)))
    (s 170 (s 108 (k 6 8 0xd3afbd5ffa06d03b75b67ea8fdc3b1d8db25ee0fa9fb61ea07e93f07f87c9db59dcff623f6d8abf11d8eda9f5873cfe57e8bd5bfcfecd36a9b (by decide +kernel))
    (s 101 (k 7 12 0xcfd45c9df4bcf7f55e9de4efa5e89dcef4d3ea3b4beb0fe0facfb72daaf58f6fbd51f9a7663617477643d79cd5b34eb3fe7f19ed2f6dbba5ebff54773fd89d9b75f7b4bb97c87f63dc2766bafbb6dd8974bb41f5f76fbd2adc2672da66d8fafbd6ddb0f65f4bf5f7edbb59ebef5b7645b9ad95748b0ef687176dcb691b (by decide +kernel))
    (s 136 (k 8 13 0x79ed666dec76c732ff6af6e5d4cfaff6eb206cf76dbd97ea97d8720fe5fa9bb54db6f5cb691b3deb97577b07953691b45e8e6abc97d4fc81f3ddafedb7aa5a87ea5d83d3bb54fc1f5cb69bb34dc6f523a73fa9db1f5d7edba87707d61d9dee4fb3f8d7e81d47c7fb61fcbf657a91d41fcffe5f761b97ebde37daeeea3a7fd93dcaf657b61b9fdafee2765dd51fa7e79ea8fe0fb27f9fc9fb59ea5edc372bd9fecafeb36a9b72e9ef4b7126e7fa4fd1ff9a633daff4b7ebfd34d956d03757d59ec5e95daa6d4b749b4feb3f50f6a9f63eb6f59f681b5bed7648d91759fea9f3adb6f5772075b7ecfb2adcff6b3b47a5373998fb3ff67d2fb1fdb3f4ebea9f3aea46cb76a7b (by decide +kernel))
    (s 143 (k 7 11 0xdbd51ea1fe1fa8bb20db6f5076dbd40ec3fd0728ed676cff6debae63dbdf5e7f39d87fb6ec7ba7590327643eb3fd3f2a7db7af3903619b52d49b5fdb3f58f3cf503ea997f6fddacfca654fb3f5e7abff51da06e936dbd7bca394f65bb7eec6e5febaee1fb39f6ddc3f5b7ec7d4dddfed03adbf94ebaee93677b (by decide +kernel))
    (s 157 (k 8 13 0x5deb97d8f4bf5474ff50f6a9b67eb6fd9fae5b29db3f55329620db5754752651e906dff2ef69328fd77b13b83dacede7aa5d51da07de7aa9bb6e9ff553699b40ece7d47e9dd40fb56e6bac396f70fb43eacf5771ffd9fab79875b7d1764fb4ee90640f8e6d4ba998f7707b95ec5ea3eaee9adbfed7f67bd59c99f48cc7dbfdc3f57fabbdbfdc1edcb707d3ffd7e5fca5dacd0fb87ea97d77a87f79cc3a0f715aff6a9b6aeacf49fb07b61d8d74ffea5b54fd26d376d5d75d1b907f1bd99dc5f577ea3b75eaa7dfb733d61c87f8beb0e51dc1edff2ef553eb3d4cda068decd6acdc3f58728ee6bb39f7fed3766b6d5b5fdcd7637ec3d9cfbeed2fafdb6dddb6d87a69d40cfda1f2eee67afdd5dd9bee276cfd4bfa2e4dea2e43da2f58fb3fbacddd76536e1a0facfa2b296a8fa1f50fac7b9fdaef627ab3b4eda06e93677b (by decide +kernel))
    (k 6 9 0x5dea9693ecae95ec5ec9fb2ba5f717d45cebf9adc5769b44f5ab733d7edcbeacdc1f56f35634fa8f4cfee58ab296e536a9b52ec3f6736bbd89cc7d47cfbb83dd375fb6bbd89f9a754b3eedab681b (by decide +kernel)))))))
    (s 26 (s 194 (k 8 13 0x2af597e8590bacb893731f52d49d65eb2f6a3743d97d49bb2dcbf5b7acbb42d4db84dc4750f2fe5feb3ecff25fd0bab3d5fd1fba8ea2e65da8ecd7a5796744757f69fb34dc1f56f31f58fa59fa4da16eb3b1bd79d65b8fdd376236e1b40ea9640ea8f5371a6d0faf38ff669d41eb0ee93685b40ed27d7fa8bd67dc87eb3759d52ed76e5371fbaceaff6b3537e5773fd27fcaea6f887e27b659cb6a5b88daa6d4bb65a37afffb2c69b90ebff6bb731da9fd6767ff4db84d97f657e7ff1ef9a6d97673d3dfa9652eca6cf7aa5acb63dda6dc46d3371bd4ffa775676e1f9fec1fd6f2ffe0fa81f8bfa8ee7fb0fa43669b83ea7fe636d9b (by decide +kernel))
    (s 206 (k 8 15 0x547473f15d67fa8fd3f52759fea3f59dbcf52fea39ffb1fb4bea7e88dafecd3713db2fc863feb1fdf76c7d7fdce76bb47ee13aa39fb526e27a97d52c4fb5de9eee23677b47ed0f5876f3d5fda16e43ad5f3ff99f5b7ecfb35eaaed67afdd6ddc8f59f396d476cfda6ec27d676e593b6cbb46ed375872de51eade9dd9dee3f23769ba81b88da0764325f5876c790b6e1b75eafe5dea8f57f717b34ea17defa81b59dadf53f1a7d0bea3d7fea2fd87717d5fc9fb40dc86db36c7d7ffb2fe73b11b7de9dfdf7acbb52ec7688dbef6736e5b70ee0f6cb4ae34dc7ea6ebefeb3ad5da6dbfed97721b4cd95754b4ef6dbf93b52ecbfe57366aedcef62b715d2cee56ecba81baee977d4b566e57b11ba4dd974d3f49f2eeacf50b1a6eb3721b42eb0f4d3685d52e9a6dff73bf34eb66e57b11b41e9764fea16cd3e59b84ee36e9b6a9b (by decide +kernel))
    (s 108 (k 5 7 0x9dda4cbbd51fc5fd3fac3a0feb3b40dca7657b4db34faa6d6fa9f8d3e85fa6eaa6d47ac3f4fd1bd79ce1b4fe956d03721b (by decide +kernel))
    (s 101 (k 6 9 0x44f58f3ff60f4ffdb70c6db7ad5f9cce5ba6ed6690dd776574fea8ecffd3bb49b72d13b84eb3fdcb28ee13a99d3ffc4eebfac39f76dbb51eb6fd9fafbb9dfa675ff655d5dea8e34d99ee43681b (by decide +kernel))
    (k 8 13 0x45eb1e72c87d54daef627e8bda4fb9667fa8ed67707d79ca394b266a6eaa6d7f68bd9ceb96d33e57d45cbbd2bc87b4ceb0e1dea96cff6a9b4dda8f657eabd4eca3a2f667d4bfb5651cdbb3feb1ed3bafdf8dc81f89ed4ec1d1bdb2da66e43739dbdcfbd9cfd9ee43597dcb687d61c55d43f9a6d77e5dd10eb9652d9fed4ba558af6a9b6aea96acfca769b3f66acb78d3707d70dc3f61321f54741eeebadbf9decaf653775fa6da776cb6fdb89eb6e6ada06e93677b94ea8fd9feb3f63ea6ede7b09d6ddafedd7b219b733fd0fafdf6acc7b2be9efdb73ae5fd9dede7ab7a93affd84d59b4feb5694daa6cb771fb63eaff53f31e90db1f613af3f35ec1ed7f681b61ea062be887d4b765d2feb0ed8fabf8ff6c3d4dfafe2bd9a6d53685b (by decide +kernel))))))
    (s 182 (s 14 (k 7 12 0x45ea075476a3d53da8f5b720ed9fed5d63d95754b2fedb7ac798fa83b6aeb6e75cbfb7eeaa7533176dfbad58ffa5db89db5761ff1bd90fbf6db76c3d51da7753328f6736bfb9ddca757fa55f83ec26d036a3d83fb86e93677b9ae8e7e6bb139b74a6d8faabf2efacf557ea788b6fbd46dd66e43aa392faa7d4bc399f77099b7681b1eea2f47be8d9236ffd9afe86d8fafffaefbdf5b74d6caba7bf90dcc6d336cbb1ee9768ecbfd2ada07defb1791b6d9b (by decide +kernel))
    (s 66 (k 7 11 0x187ad9997ac3f2ccbfd70db6edefae198f631d35ea9e24d9a7d536cbd8dfa5f4cf7099036a3d53c5ff18e9a7c732ced53aa5b0ada9f487a57b21ea7e4fec1fd6f68d903166e6ba25ab3167d7fa57d12da06d67aa5a43639b06da8f4ff29e59cb7d39c43b21e8e6d4fa8db4feacfd0363db (by decide +kernel))
    (k 8 14 0x44f60fefdd2aca5953687d51d07f89ebee83cd5b40db575ff2ef51bac3a276cfd51dc1ed47abbf67d3fd54ea5e43db9759fea3b83da0ee6ba8df8aeace1eda1f4ab69bb51ecc7d9f43e9fecc654ea6683dcd6d33a45d4bfc1f5e7276c8baa3b40dd36d7f721d6aeaef6376bbd83da1edfbadbb51d07d90cd5d87fbf66dd98750f6a39076dbd51c8793774dd5bfa77533356d7f677b9ddc8759febf9e7ea3d83fb3fde7abfb59dce75ab43fe3bb09b6dd89751becfd45fa7fcd3f1dd4fc81b46c3db5fea07cab65bb43eadf5b76cff6aeb1edb7aeb97f677b8fdaaf537a9d96fe69b22ed6661d96760fb35b46db9766ba61d12da36ea7b35d6adc4f5d7655b75e8f6d336a3d83eb9689db3f61336ec4beffd89ea8e83ddd6d2fac38cfec3d7fdc86d036cbb34ec7640f9a7587a9d93f206c7b6a9d67eb2e83c81b2adc5f51b6d9b (by decide +kernel))))
    (k 7 12 0x6deb1f5676f3d5fda07483ea5873b15883eebd7eca5b41dd26d9fac794f6ebd6dd35db2d09f40fadf60f386e93677ba4eb6f703f67893b5994f713d8decaeacdd1ec93aa5fa8da974ebb3ff70dd26ebb749db2dc46e93b35acbe59d94d5df2ced96e636ffd90ed669adcc76a7eb7d36f9d636e8f6b2dcd6e13699b72ec4fdb7577eb3b5dfacea66b2dcc6d4fa8df4cc8bf55eb1edefe8ddacec26db7735b22ed67c73effd4cdc86d236cbb4be8df53f69fd3ad9b661ea76d1b4a76636d9b (by decide +kernel)))))))))))))
    (s 88 (s 97 (s 62 (s 66 (s 134 (k 7 9 0x23f513b35ba4ec66d47ed9d63e9a6d13386d27ad9fa6ec6e87ebdeccbea3b7ceace4ed9fee4bb11f51e98edf7b3bd79db1ecd7a7ff51f9deda76f3dafd3bd97dafe43eafe70ea1e37da47507691d87faaeeff687d34c5bf51fc3f49be578bb246d4b0b6e4ba87d87eceed0faab9cf71bb2dea0e9dfbcee976a9b (by decide +kernel))
    (k 8 12 0x3feb1e69d1bd88ca3d83daa6df3aa3f70cd39b3ad3a7b6a1b36ec866cf9ffcdba39d90dd274f36c7b3ceb6ed1fa639b3b11d89d27b9ac7fb89ebfe7de9df67f711b69dbe6e9faf39b3b49d39cabf87dc1ed3be6fd55fa46cefa79f51dbdf677afbb9febe67bd13babea8e87dd2ed53725b51ecd635ecefe0fe89d55ec1ee6b645b92e937d47f15d79dc86de7b498ffe2dfa5c45f89eb6679d21b59d90f4f318f4bfe7f9ef711d92d0fb51fb6ed4baa3f92ea8e88dcd7547a63b83dbe6de7aa7d97dafe7fca3d9dfbce37ea47c8be9d95771bd9ff97f547687bbfda775236a753beabd41d2d923715b52c2db87ec97d47a87f55d3ba376a5d59d25f79dd2ed53719b (by decide +kernel)))
    (s 71 (k 6 9 0x61d51fa8f577187e2bb1bf33c91b3bdc9761fe45f3cfa8fc6ba7fda4fc96d3b6dbb31e9ffd3b1df61f43f667651d3cf9dfcff72dd30c63b51dbe6e33a77a4be55d3dfb67e4bf0fb31eb868ce986e47a73f39e90ecf7707b41ea8f54b3eede76c7b (by decide +kernel))
    (s 81 (k 8 13 0x11bd7bd0dd3bca5f92ec56d5367bd93ea275f7ef7b3bdbdf4cf6dbb9dec37e0334f64bef7b63da37677f1bd3bdc5754b41e63dc675b7687d8aea962dd99f54be8db54d93edc3b0dd7bebeedb7645d2de9dfc6b689a23a8db54d97ee5fec7d43f97670ea3649dbe75436a9d31cdba4ba63f43da9e73d97f54baf9b92eaa6e2370fb80ec968cec9646dbe692ebcfd536ffb7bea4fd131cf4efb15d95d8b63cdaa6d27a898f3e79da6fa2748b665b46ea267bf9cecd3a9db6dda4f513a93a77665d44c77f22ea4eca36a5d16f98ed53a4f8c721edf367fb (by decide +kernel))
    (k 7 12 0x4eebdf4ffef7d4edacec6bb1194bb0dd52fd36c6bf11a776b3d9df90f60f0ef537ea5b23dc96d53739d46fcee3bea47d1b496d8f725d3ffc97553e77f2fcabb2deaae48da8654ea6ecbb69bd92fa07537b0ff33faced3b6bb8e7a6ff49fb1edefab3f48c91d63dbced27adba0baf9d2ada46e2367bb97ebdf4df70df7cebef68ba65f9ffbdee1b67fb92e8d63ffacfe93b25f3ffb6ed3b6cbb (by decide +kernel)))))
    (s 110 (k 8 12 0xcbb51d20db67c83a97d34d9a748b69dd34fa96e93691d83fcd7d4b466d13b39d92f96f50f456d1b697d30ea06ccfad3a6bb39f8dda46ccb669d8dea46d4b677b44ec574f36a3f97ec9e51fa5ed1fa9d8c7ae191fe97b89da8753b2dfccbb11d4bda8753b68fb9dea275276a194770fb6dd95766bf07d8ed07d8ec9bd2ad9e6e7fa81b48d25b2aec964edc3f60f1df69b70fd83c63b87ea4760f687b87eb2f627697d2afa6f523707ba2da1f67f477e7fa81b4ec9dd47fa46e4b665b5dea8e3bf9df5470b6d47b11f87fc4767fb25b89dd7f67744764f496bcdc1ecc76a5b7cdbcf56fb0fb3ffb2f603affa3768dd3fd0fb4edc6f52f6b3b (by decide +kernel))
    (s 80 (k 7 11 0x121d8dfc3fe3bb33f87fc675ef663b79ec1e92cffd83e9cfe7f71bb42eade87da76defb1bd87dc67d0be97b36e99692faef47fa97b83c8f92fa8fa23e6dd5be9e6e4b663b52dbef677a5fb88fcffdff34fdefb0fd8cfcd763341ec7fb25b4bdc4f61fea3b2feb4ecc7685b7cdc3f4db2368cec47e5bb19f8ddc67637ee1b42fa5edefae1d8cfbeee33b25a1f685f51da6f45bb3bb84eb86d3b6dbb (by decide +kernel))
    (s 68 (s 66 (s 134 (k 7 12 0x1df66f43ea6edd7e5faf3a8b65fd9cdbe6b7dc1f54bb6d9c35bee936b3d26e9ded47b09f6deaae48d98edcf6d3d63ec474db6a7b70ea3f5efadbf16fbe61fdbdf51f43ecc7697b33dbef60f4464bfafeda7ab792772fd2be9be52fa4e2feccf5e7a7fb7bc83b8decdec7f765d8dfc4fe6f43ee7763dd8df96e55ce7b83ebcf66f6e5a936f3d79eaaebfdbef507ebf9570b6e236a9b (by decide +kernel))
    (k 8 11 0x54ebffe23b37953aa7b87dc9f56f4ef637f11d7cdb4ee5fb45f5bfc3f643f09d72dc6edf3b11b54dc4ed53ae59cbac78d3713d9dec87e1f711923711d54f9e7e37476df7697d59c63d63da8f547aabfa2dc2766b6a9b83da9752313745b4f7473691f52c63b2de9e63bd49da1f98ed7fabfd22d99f4ef697b6ddc7760f46e87faceedba63d87fbe6e23e8fd7fc5ff79d93760f6c7b83ecdf4bb655a6b0f769bea5f1adc3f69beb7f48ec87e377119f7a91d83ddd6cbbb35b9edd3769bb49dc1dbef60f4f6eeb70fda6fb6fe37aa5f48d21b88ebe6ecb72bd8dd3b8c72ae9ad936d53719b (by decide +kernel)))
    (k 7 12 0x12fdb0d2fd2ff976e73387527436e5bb1bf9cd01b8eed87e7344688ec474db665b84ecd6e0b157553a55f8ed61b6dec6f5cb739b80dc27553e558cba5df8adc66d1fa97f54c97d54d49b9decef4bb739893b07b49dcd7493f35d9cdc27dcf745d72ec76e2370db46daa74efea3d73d8d7e57ac7f54d49daaecb67cd937547ea9b9ddb1f57faa9b79dc46e33ac7f3ceb9651fb6f677e67f90e9ded53635b80dce7547ee7d49ca3f24dd275cf12679e99fc9bf11b54db9f6734675272a688da46e1b6a5b (by decide +kernel)))
    (s 128 (k 7 10 0x207633e97d34da0f50323f4abe81f48d19b92da97d07a79a33497d1b6cbd9afc1647e9a7e77ee7967acbb92da77cabb35f82ce5a6ba9df6dd0d9cb4e6d53a91d9cdc6692da36cb3697d92f98e28ea76cc7a81f52d9b7547e97f46ea3fe476e5ba6ec27dcfa97f52d39b86da9758f665b (by decide +kernel))
    (s 134 (s 44 (k 6 11 0x111d97ec8e55ea4653d3fb4bea6fe0f6a9da4fc4679da9f60f2decefa7ff65da4f4ffe49d4bda3ed1b73fd43fa6e79d25d40fb2ecd3a938ffb0fd8dc7ff1fdb6ed1f69db (by decide +kernel))
    (s 140 (k 6 12 0x8deb4e84d3df97ec3f677763fb5ed2ee9b759d99d37aa367fd87cb7923ef9927af7dc8fa46cd3697d9dea8eea3715b9fea5f4cf697da5ea8eeb36b3d49dcd6e9bae1a6becbdaadd4fd3b651d48fa7766bf1587368db88e9368ac91f4eca5b (by decide +kernel))
    (k 8 13 0x4af6a3f15f59ecefd0f28f4c7735b63e9de6cdc775f36a3d31fc26dc3adbf5bebcf657e7fb59da76d4b247493a85f84dbe64eed17673216c934975236d9b92ec77ea3e51f4ec7fd8ec9d94b3e6cffae7d69da17e13629bbcdb1f567217d4bb39b9cea8f61f216e13693d48ca3d42dbe6ea3aa393b366d67a85f52ecfe9fe9a6e7367fd59fd47d67b59b51d1bd4edb66d0ba49a13759d51ca59f37a9b36ea97d0bb09b92ea167cda074ffee19472766cdde6c8371bd9afa17d3b29f52fa77b3fea4f56f6b3b48ec97d3b691d46db66e0fa8df46e9dee3ba85b95ea976376e7b65c41d59ec6f56fe6db48db66cf7b2bf82cb3d92da17e37a9d9cf296cd3739b51ecefe3ba9db4bed17d97b45fa8fb2f677f35b8eda16df3761b (by decide +kernel))))
    (k 7 10 0x47ea9f503725d26f97e41d2bd31ebeede729ed1b67bd7dea0647da96d47a9790318f4f7f158b3e8db40ea96db7739d5bfa47d4be93d83ea5ed0fa93f33ea5ed03685b5bed7692e966de7b2bb83ecefdc34d6d3b6b3b92e95765b446e5bb25f88c63b49e9df5476c7d49fc9f64be97b87e96e47ea1ed4771db48c85b4ecf9b (by decide +kernel))))))))
    (s 99 (s 74 (s 128 (k 7 11 0x5bda5e9eede7ef3d49ecb64cdbaecefa7b9f724f647e21daada5f527b49d9edbffd27aafb91d936cf7a5fd34fa2642dd9f4fbb1da4b699b9fdbceda771fd42eabe48d96657ec1f6cf709b22e97fd4b3cfe0f226d27abb9d7a77af368f93367fb75e9df63b1564cfc96e43a99f2eea6619dd27523437eabb57f96d1db24dcb764b6f3b5ded8fd33a6bd42dacee0f6a9b (by decide +kernel))
    (s 146 (s 84 (k 7 11 0x1ffb0d9e7f3d967b0ff59ebfee1baa5d9ffc46de7723d55fa4e5dea3ed27ad5b20d9b75ab5875336dbd8aea4ed1f61db95da1f567e99f6dea3ecaba738db3ced7f6d3d87eaeed57a87d1fdb5768768f9f76ffd43d21a2bf21dbcfcef69f526e1b687d88dbcecef6f3d5ded8ed57b2bf5deaae91daaf4d73ced67707b (by decide +kernel))
    (s 76 (k 7 11 0x32ec1e69eacee0bb1d9a7e85d91ec17cdb6e1b33eb4f5c3196ca3a65d9edc8ee57ab3b14dde6cbbb17d69f9b6e47ab38cb2cf60f68df59e99695eafe3edcff6ab705f69d956e8fb1db2eea7f5670dfc77a4797fe8da7f631f36dc3f567b07b10fbff61f5e6e67ab3f83fe26cab6e1bb0dbff61f32f62348fd0fa6df39cb3b9cd2bb46e9b75c36cbd39f9efe3ba6db3dec16b4d956ccb6bbd70eacee0f659b (by decide +kernel))
    (k 8 10 0x123d48ca5903b0594f5e6e5baa5f8ed1dd9add86e9358763bf05d49fc1e3dfa3e52da36e3bb2dd9ffa47e3b1ef54b6f3b69dcb75973ff61f4f6cdbb05d95d23b20db9751ba6db8efa4647eb86ccb67dd3ff9b7597f3ff47ce1b83da3f4ffe8d8f7a41f59ec1ed67ab3d83de56cab68fd47ecfe20dd47597b3fb59fc1edc3749b2cdbef527a7b8b3a5bb8aeaaede7723d59fd8f5671bfd0732ec8bab390725e83fbcedc36fbd8aea976574fe91fc16de76d3b88ec5f6773eee2fae1d91dc1ee57b15fa7ec8fe4f416e43b3fa4f446d2fb3ff83dbcecff6d9b (by decide +kernel))))
    (s 134 (k 8 13 0x2ef527b3bf3fea7e93dd8764773bd49ecffe77e7fb95ea36def739d91ece63bdcf67ddb2ee93a49f24ed27ec3697daed1dd8bd75b9cda2767fe85bb6fce750ba5fb8ae9b642c49bc4ddf7693a85f91eabecbf669d44d21d4cdceedc3665d49f9de8ae9cee2bad3b24fd274db68dba0ec8fd5fe85d97eabed5fa77a5fb1590b749b24da3f643a5db36ed77cd3a9391f677d49f976ec3747d91fc56a4fd0642da669ddaa6de772bd91d17a47b3ff75fc9edcba49fb2e9b7ebb266e73a89b8ef9ef513296d1b6ebd2fed96e3ba99b57ebafd1f72bd8ed33abfb21b79daa6e236f3d79ec57d1b6f3d49eaa6db3b39f72c93d17f9b6d1b763b6ce977e6ba6df4cdd07623f23d9edaa6db3af3a77b51a2f709d91d9fec93a898f7e99997236d67707b (by decide +kernel))
    (s 158 (k 7 11 0x49f623417d1bad3d91fc16d1bb11f2ffc9f62359ee136f3b79ecbe9cd21a7fa8df8edbfedabadbd91d43d59dc2751b711b87ddf7597f2dd97d1da476fff91ecfe4cca9faeeb56e1f71fb87ea67647f59d9ffd0eedba55f8ec8db91eaa6e236fbb2aea1696ccbd4ceaa6d33a6da0bf2da13236cdbb09997ee1bb1da37557aa9b88fcff65b75fd87d3b957f2dd95fbfee3f751db0fd2fdc3b39b88c91d96dc8ed67707b (by decide +kernel))
    (k 8 12 0x17f68f4ee8af97f613739d8aea16da7f05b9cecb690d51d93d09b75ecd76773dee2b6cbb3be9b6a8fc27dab6ebd82d17fb7ec9f4bff09baced0fd5355764f73fb79da3f51bea9a1f711b44ec5fe43f57d3bfa1f51365dd42d27f96c61d42c87b2eea169ffc86de7715bb6ed66a1f97750ba55b5fe9de34da9654da3688dbeed53adbd3fd278f7709d6debae3fdb56e0bb7df88ecaf60b73bb65dc7ed27a8df65fa4f577723d9cfc268ae8d7e2bb11b54dc5f4afa938f715f5271ee14d8ff4e7186c93693d6cc33b9cecaf67fa85b8adc469dd9fec93a89d39d9fe3df9574ffe55d24da2665da36d67707b (by decide +kernel))))))
    (s 68 (s 134 (k 8 11 0x13bdadeceea4ed6f49b4eedf7663b87ebee7debe6d1b717d7bcd3ba4ea0e80d19d46cf7badec27e1ff3ba2f6e5d42c99b69d2fb36ed1646d49d46fc56e77b39a2b296e7bb399c3b49bbafc5691e9df5c3739d9ed57fa4d19b2fda5f68f527657a79f8cdb6ee33ab389be5f87f73bb42dbcee6baabdc4c3fb84ea5ecc7a85f55e8bfd670fed2f526e2fa7bd79dbae72eaaecbf6f9d4be936d53b19967685f46c83b83d90763b397d1be79d9ffbafe73b1dfa6ed869cc91b99ed96e33673d49e9aed2f34ecd7b1df8cea46d53685b79ebcf5f72a750b136e9373bd42fbcfdf74dedd7afb9e729ed4b711b (by decide +kernel))
    (s 128 (k 8 13 0x4fe8d7d47157533735f3efa9683ec27d97a7fb2deb2fe33a93b2adb56cb7acbf7dd07a4ff199abf39d49eb56d4b733d8cfc8f60f49edabf07d96ebcfe0f4e6cf3ad5b52ddf6c6766dd7decd7597655b93f9df5e7a99a47f1f94fa5bf93db2ecff6d5f57ec77e3bb93b42d926e0fb23d93d1dd8cd3fd7dd07a4f6cbb8fcd5b3ce997cab2bf4abe99b9febcfe0f49fd97f1f9ab67db52d49d79fc6665ebae3cec66cc767bd72e98ecff6cbd8cebceda76a99aba63d79dbcf63b707acf71fd83da9b42d97ee13b279532afdabaafd84d2fb8cfaa66ddabf5f770fb (by decide +kernel))
    (s 140 (k 8 13 0xa7d53e8f7547749d83dcd6d23af3f2ff977e2b709d84e916d97a5df7fec77d97e99b2adb2f4bbf15b46dc7f61f19653e99754ff3fb32ea9fd1f67fb84edff66bf1db4bdc3f66fe77d2fdaa6e3bb2df2feaa7cfba59b2ad9e6c6bb07daada9f4fb70fd9ffbef65b71db65ea0e0eed9ee3fadbfb3c5fb87d09b36db56e1fa91a3ba5fb7ceb2edd7acba0feff9ffafbd91d47b48ea5ee77707da3eb2ee3b3e6d4fadba1f64db65ea47df7effa0f45766b247e3b3e6dabacbd9ad937e3b4eed07adbf7dd0fb9fdc1f47b5275abe7db96ec8670dcf75f3476cf36f3d83eb8648ec47db7f37b26dbef61f29ede7b119b7ee1d31ca3b2fd9bf523f1d9f7ecbb47da16cf7ad39b747f5f7b11f42d69b6deb4e3fda07547e558dfad5f37ed57e236a9ba6e8f74b76f99e7b21b42d936e936b3d6afbcf673b2da1f4aee23737b42eb57e57a7bd7ddc46d4f6a5b (by decide +kernel))
    (k 6 9 0x2a750bf09a13affb53ed0fd57f11d9ccdbb87dd175e7f09f8eebfee13b11a1f72bb48eb4fd53217e23ed5d88d0fb7ddc8f6931975cb47fe1372fd8ffaaf693e5fda2fd27d57e97b91dcb6cd7a85f54fd274cb236e23707b (by decide +kernel)))))
    (s 128 (s 62 (k 8 13 0x81d84eb57d23679d51f97657e9566ada4ecabb35f49e957dab779d82da66e47aa59f7e99d82c65f91fd1f64749fe3b3eecffb23f7fdb2ed47a7fd7fdc674f3f17d9fdbeedab749d90da9f82e997d3fe919a7743d9bc77a7fb3db93db5765bb21f47ed26df7ad5b42d96f4f3296e336f3b47ebaf6470bed57aebdbcc9fb47c45b8beabf577b5fb91dd36e0f65fb93eb4e36c79a43b079a7b05f9cda3f4dbad3b36ed3ee0f626d33707d52ec1e57daaf5e7f2db83ec7ed536fbda6ebee7fd07a5b719b92dc8f5b7efba47a63f6decbee6bb23f83dd26e4bb35d54fc8ee3f70fb (by decide +kernel))
    (s 50 (k 8 13 0x147a998d3b39f8bec26e13a81b43ed7fe2facb9f723ed336fbd91ebee83ccbb79ecf7597655b93d9b7643a8ff2ada4f67fea7f65ea3ecabe81b34ea0fcc7f4dd47f956cf3719b24ea3f4d3767d84dc274b317f4d3681b79ea4fcdba9788b679b3fdb56e6bb0dd48dabf5cb25f5cb2be9adabf5cb17e3fdcd75a76e5d86d379a7a83d47c63b2fdc3e9cd9a6dcba83f5fc83d5fcbfd2adc9ecdbb25f69da66df7aeba1fb59f1ac39b2ac5fd34fce7da7679b3cea9fe8fa97907669d2ac8191f721d65e8e7d0373fd8edbef503a29b48dc96e1f466d0b721d47fcb7673f39d3cdc9ed27af3f40e957e5b23ee336a5b (by decide +kernel))
    (k 7 14 0x49d31f9e649e957cf3e999abe6db83ec8686c6dd4bd1db86ea47e73ed3f59ec1e54de4ecf7a97953ab3b8eea4683ea8ed7f41f553eb3b3bd9074d7a97a3b6a9d7ff94755f691b41da5f60f23ee4b6a3d4bc8f9a7a91f24da5f4f3663d2ac99b91ebefe0f2a6cbf6a9d8ccdbf7dd0fb42da3f547a858efe81d33e96fcdf216d1f6a9b43ea064bea4e42dbcf4ef71dd79fc5e42e9a69cdccf52748ed1f719b52dc674f3e91933a79d2aec9ecff356cdb659b (by decide +kernel))))
    (s 62 (s 134 (s 146 (k 7 10 0x197b1f9e7b2fd99dd26e47b49a57acbd99dbdeec3acbf9dcbfda4dbeee73aa9d9cd3bb99edafe9fb51ba4dbcee8f6a5d83d49f51ebefdf7b07b7cdaaf53f28fd0fa85947a3fd42dceede76a9b35d9b74dbb49b2cebcf5a7f07a93679b65ed47e77a7fa73779d9cc85b4cdc16cf7aa3f97fb4fe77b2397748f567707b59ec3ed53aa39a745fda7a87a77751d54fc8edf76d9b (by decide +kernel))
    (s 131 (k 8 11 0x247a59ab7e5ff47ece7cbb1af5b3467d0b683b2cec9fdc3587673236d9765dd79ebae65c85b91ec8f51bb27a73136eb76ebd42fd26c5f779b2eec6768ba8db9cda0f633ee190b6a3d51e96749b75bb9cea97d0b526c5f6a3d46fa960cdd8edb3aafd47d99768be99b39ea8fd0b741d91fb6755f586cb34af64f4e62cc4dbaddc8f4fff05d9ddb6679ec8e82f9af55fed9a2b603b41dc8f64f1ff533ae1bb0dc5760b166d976a9d8afbcf5f73ae42f8bee9374db95eaaf63f7239c3a7f927ea9d46dd26dd7a67d9ddbce33ec8ed076b3b (by decide +kernel))
    (k 8 11 0x12bd8cfb4ea6fa3762fad3b7cdcef5eff5bd41d73fa4eaeee1f669d42cd9d5dda66e5f72fd8fedce3bd3bb69ed1669ea16ec3b47f9adccee5fb3fd3fda3695d98f657b27f9dda3768ff5fd9efa6682dc8edd7737d4cec9ee474d7cefb27f93ec8e9ada16ec3a77a2b6fbb65da3760be5ddb5ed36e2b6a5a0bb05d36dd1f68332f657715ba8dd675c3a99af3723d99d37a3373dd5fc69f3cd33d3bdd26d33b47f9ff9af68f4ceebfb47f1fea6768f73fb95db2ee0ba8dd8cd47b91fabecbf73fd91fcff657737d97dcff657e4dd97d8fee67aa9da6ec56e8b48ee7fb3fdaddcde65d2bba3dd3f67f4afe7fb2fb35db4f657e8dd69d49f91dc16e776f3b (by decide +kernel))))
    (s 146 (s 131 (k 8 13 0x51ed4f5f7739da7cabf65d23bb0eb67e734ef6336f3b2ceb87e3348f577723da4ea06a5dd2f547749d55dbced27b2baa7ecbf7cea4f55745e5ddb87597723bb8ec675036a99e7645bbcda7f5f7e93d5ddc9f51b32fd772a76c36bbd8cda376334b7e33a6db32db2f57753ec8b6f3d49ec66d5332f55fe79d7cc93b46d866ec76cbd7dd27da2d2b9f754ee97a93d9ddcbe99dc67633a19ba7ebee97eaeece76e1d54c59b55ec3ee47659d22e967d07753d8cdaaf64ff27d17dd26d57aa9b79dd36d07b1fd2bcabb48fc6766ba55f55e9be36db86d57aa9b4cd957633e59d37ea66cdbee1b41e9be65faee3fda4ee33aa9a5bef3d8fea07e476f7b65ebe74f76cbd4cd956d1b6b3b (by decide +kernel))
    (s 135 (k 5 8 0x123d4cfaa61ceaa649ecafd4be79b7de957553a81b6dda3ee936a9d5dea3edb367bd3beaaed47a999b771fb (by decide +kernel))
    (s 127 (k 7 11 0xfbd52e9e651dc17647e93b54e9e651facf51b69fd52eb4fcf328ed0b681d7cc6dd3dfb562cdc1754be6dd26d9e6d27749b9fea8f503f15b90ea67d47416d33b05f46ea06d276f3d8ce937e8f679d82da16e7768dd3cf96762ff39b59ec568cdacf4bbf19d42daa6da7a7b9f351f6772ced27b17bbcec8682da66df3a7bd52dacf6474868bdaa762b723d3cfc16d4772db9dea67557679d91ea66da771fb70ed8feaf4e7e47f47d4cfcff5f371dba3ecef6873e6e2b6cbb (by decide +kernel))
    (k 8 13 0x12dda4d19f47ea8e57c55d47ea8ea3da16d536d3d97fd1f547f23b8bcf9b7cea1754b6a5d9fd2bbafeabf5ef763da3eceee7f723b9fed1fdf3b3fa776a3daffb6753ff47b9dc8fd4fca59e774db93daa74ab23fe8fb19f93c8fd93d49bb0ece7e8ff3bb42da3f5a7b19ac7f3bac376fd95d9ef577267d7f6d9b7cea9691ed46e47a7bd69fb66b7dd6eb0da6757f6afb8bdc8f6874de57fb2e9fed87e8fed3db0fc5edb3719d79faff6836f3d2dfd2f69b747b8bd27b51ec8e57fafeb5ed27e5773bb8adbeee77b2b933a6ddc4d39a6b749ac3f2fd95dc8ed4bb2ff93d61db8d3fd9dfa1f69f749b69fa974f3f49f46dc8ede7705b (by decide +kernel)))))
    (k 8 13 0x2abb0fd9adacf647ab390b70fd59d2387bf35b7ded3761f749f52dbff61f297e6ba8591fabba2b683b6dea9ee5f6a3b41ea4f6abf49d47daa751ff4dfa8dc56e6fb4986b296d67b23d7fc85b99ed1e91ece7d0b3fed4b68fda1fc9fd0baa5fa4ea3ee57733a2b65fb57ea3ea3d15d52d49b91ea0762b683b42ec57dff73bb79da176f35576c7753d9afc8ea6da8f67fa7990b645f1eecd69aec56c8ba85bb6da0edd7aa5a77b15f52c8ff4febde26ea3ec5f74db49ea3642ea0ed67749b83da0f49bf0fd9bd8f7e0fafb90b6f3d53ebeee3fb079f717fe1f626c7f66dd3cc93f43c858d7683d9df8f7cdb206d33a3df3cea16db7a99f9bea9e49da6761f626c7f709d75e9e6d27e6bb1eea4fd03647b79eaee7fd3fd3ccfbba3f9ae3fdcd7533e9f93fa4dd49dd26d67adbd49dc3fe6f71fd4cfc3f5276fbd47da9ecab6d5b (by decide +kernel))))
    (s 134 (s 44 (k 6 10 0x133a99d55c6dd22c93b48ec1e22ea4fd5faabb65d91755fef3b43ea66d0765fd48d2bf95eb2fc5f66dd25fb2f523665b53d98f5e71ff55f2a620dc9761ff07a8bb159e76e1b49ed17c93197dcb476d1f68db (by decide +kernel))
    (k 8 15 0x32f5d74d65fed475cb1e6db33e669dcef51f3667cc7fb48eabe41fbaf57f6d9d48cd3b3beb6670db976b3f45d91fc76d235175f3e7fb7cea4669d8a6ef36fbd7bfabe7debde65f9a7567f07b9ce9a7ea367fb6cea47e73a69b31fb67523f3fb69db86b0da4f53f28f523136d07a91907a9fb9fda7f5e7acbd59da0e49fa7e9fda3e3fdb675c3641b53eb2f677717d79d47d34fcbf63b663ba6eb86d07ef9d53d9e6cffae191f73bd65fbe767732fe0f4fed5faf791f735b65ec1f67f6f7d9deabed1f715b8cda17cf3abfd25f9de83d25d59f9ffe2372bd79fcdfd4f25ecf3b11f43d9eed4728f523e8fb52dc1768b367e4baf9b24ec9f63b6e1933691d52c61d24cd3d8edbe6c8ba61923ed9b53ea1e59c99bb0da4f4dbea5927ad3abbb479ef6f9b49eabe9cfc26c83739d4cca5abb1076a3e91d48ea476db739b9ada16e5fb07aa3456e3368db (by decide +kernel)))
    (s 70 (k 7 11 0x1cea07d0ba57d1cdcef597ed9b84ed7f51f32f63bf0981378fb65eacfcaf699b9adcd760fa81aa36b3d7ccf7f57c57d93d3fb8ede17567a6df4cdb86cabab3f36fbe65dea67e5bacbb2cda46e4b65ddb0fbe760f4ffd1f216d03a55db0fb86d230e67cd25b8ad9ef4f7aa7b92e987d1f6a5b (by decide +kernel))
    (k 8 13 0x42755fb1da130f6e13a6db59ea4f4c7af392f6a7b8bebce7deb2ed3f23ecab667d4bc7bf39ec274db663b2cecaf66b721967effd84c87b39e8269afc8647d956d33693d4febcf52f67f9076cbd40fc8649e9fed1f679b9dec1fd97eb3f59e96e41da475c316e41f9cf5ffb0f927655d70d21b2dca7b26dbaf5ffaeb8e76ffd6dceb9276fbd4ffb4ed4fe9fd8bc9fd4bc5bb34ea466ae9fee43683b4bea4e9aea67e1fa93b1edb6659dcfedc3b1dd7cda0fe2fb219f3157643ef9a4b6a7b3cdc7761f41e26ebefe77afba1f721b57ebde31fa06e6bb25a3be919f368fb42da475e7b37b36ea4e51ea46e4b693d6ac79d49f9a74abf11d3cda5ecf76a7b53e8f7d5fad98f7e55b2fe9ffd4fb218ab669b51ea46d1f6a5b (by decide +kernel))))))))
    (s 93 (s 74 (s 76 (s 128 (k 6 9 0x1cfa93d73c87babeb4fcf768ddabe9efda7673b2ee9fee37ab3f75c7dd84d07b54da6f5a72ff5a71ee34db4f4fb667d96cd3a37476cdb687d3dd2df5fe9ef50f196d2767fd57dc975cf655b (by decide +kernel))
    (s 134 (k 5 8 0xa8ebaf537eb7a7366dd54fade90daa766b1f6c23b79faeea4fcdbf61b8edc26 (by decide +kernel))
    (k 8 13 0x5feb4f66fa7fb95dc1e8decce8dec86dfff11d84d11d99dc3edffb21f88d21d8efbe6d07a9bf88fc8edf76ffd32cbf90fe2fd5fc7fb46eb4e3ddbff5a7e8d967761db0ea1fecb1b6dcb477e133e6cffb11d97c8df97eb4ec5f71dd57eb4eccb723b89d9b7657e7df3dc73d3dc2fb2aec17657b11b72eaff4fff2bb96dd86e23a698fb15fcdbb2d97f659b43dccf5fff0f8afa59b33d2dd5fdacee0f73db7fed6feeb4ce6cc73f39eb663dda3760fabfb3fda1f4f7197cffa7bdb1da374f7eb3b23e9b7ce7a7bad3ed3d24d996eab67fd72dd86f03667d59fce7657f07bb0faffccb21fccfabff59fc1e41daff5a7e7bb34d89760fb07d96daa6d67b79ae3b75d46fafe18dc3f4ff086ec375bd2cd956e2fb39f34eb4e2cc47b55cd3d3fca1b36d9f6e1fa6bf91ec6ecbfb23a6f66dd95ec8ed27b119f3687b65ebffcdbf11d87dacee3b725b (by decide +kernel))))
    (s 91 (s 67 (k 7 12 0x2974ff157e23a41f48dbe7c6ba3f8efe41f36faa6cf7acbd75ec37e7b62f907b07b36dc1f643acbb2aeb2fdf3665b24d9ef47fb1bab3711d20fbe74cb691b2cd957523167d3ba91a93b21b34dc975f3e65b14dc3f5d73e633ec5f4d3641b35ecff507f178d3707b34ea47cef669d52e926e73e9dd24cf9b32d916ec3b49a4badda93166e0fb17d20dce7e4bb17f6eebae90dd26cd3749d83fc26e2fb39f2aecb688dc47667b17b83dc47627717d49ec5fe97f43aeb665d52dc96df3661b (by decide +kernel))
    (k 8 15 0x18761fe6bf8be9a7e43ad58a368f887713f8bec4e69dd0f61fe61d87fa6ecc7707d2ffa3e4ee9b690e986e1f693b83ec1f4db17ed5fb09a1f701d7fd07883a918b370fd6df9df643669b8dec3fdff53fcef41e54dceee1fa65d34e9ded23667d32d15d4ddcdec7fb478d3aa5fa7eb76e73ef98cb67787fa9bb2ddce75f344f55ff0f8ef63fd8dc9bb90dc5ed4bb39f84d05b41d91766f41f60352688d17b1bec37e1bb61b8edb774efe65a4376dd6ef96f4cb18fdd7707a93166dd7a5bf20ec1e2cd9b62eecb7e4339f637f17a1b651b54dc3f60f18fe5ba65f9cecfe3bdc1e8bdbe6e0bb3df3bd07a1367fb28ec3f60f18eccbb0dda7dc1e8bdc1650ec3fe0f18fccba83d83dc5ec6f707d9fe98e2cdcefcb3b09a0b683da1c77d89dc5ec3767bb (by decide +kernel)))
    (s 71 (k 8 12 0x107d2cfa4f4a3e41d0df96ecd361bd2dee0fe7f6dbd9dd99f60ff17b34fa0ecd3a69d83fafe2dc59b34e96e5fd17b39d9a755724e3bdb6f4efb25f88c5d95765fd8afa0f60f725f21e97e2cfc46d0f67db20e917df3f25d88ccba27e67d49d966e4bb1190fef9f20ea0fcb3661b2ce98630e9f6db3673d30c77d9bc73db6ebe7cef645b2ad86f5d7a41bb0d79d7cdc76e93b07f75ec169efc46e13649b2aebaf46ba77b20d9af4b3677d28daa6d1b697d3dd07d49fa0f5274eeca372bd2aec47613f23b49dcd7657effb82d947647a738b7a83b6ddc1f527711d48d09f2de8de2ad9eee2f67fb (by decide +kernel))
    (s 101 (k 8 15 0x41f50ff0dd43fb4edb3a6d91be9b89f44f5f715763b236e57a8d9ef707d17cf9d41fa6ee57b21f7bfbee69d93ed0f72fb95ea37e57a9bb32ecff5674f6df3b2b937649dabfb6646da1edff6af8c7b07f3dec1f67f72ba276d9d8ad3fabfb07b49dc4f5f741eaffc4f64bf3dd75fdd7caf157df3e35b9febaeafebafcc7e5bf8eea36c83761d28f996d27b4bfaffc1ec93687b9fec4e83c7bb91dc1f61bb23d83dbe6e1bb09b73d93f677f3dd92d3ff91e93ed0f725d32fa6e90dbe74cbf13a47b23dafdc1ed6767bd59fa1f4e773fd2ed07a7349649dcaedff67fb (by decide +kernel))
    (k 8 12 0x107d80d17d80fce6e2fb49b34fce7523e59b3bea4680fc26e73b1790fa97f8dc67b43ec1f53b717d48d8fee4bb07d9dfd2764b735b2cdcaf603426d37725da4c91d80dc974fbb35b2cdd0763b4d624fc8f693709b3fd9474b721fca3a77b9ded2762f6fff41d8bf4d70fe2de99ed0ff25d96ea4764b707b4dc83b6ee90657e8fe48d9fecb36abd92fc6fdffafba0f0fed07a7f8ef0decdb645d2df9ffe43aabf28c6dd6ec5bb3bd976d536b3da1ea5e59cd9d43da36d27b23f91ed0ee47a1bf95dd0f483e87b3fdcf765b1de2cea4fcff6d5b59e9f68bed0ece7a8392fa3fb41e8fea1dcbedb3a7da8743ee13a97d50c2db9be8d6c83a59b83ec4e43fc4f613f37b2adc1f5f33662ccd9d1bd9b6e0bb3ba0fb13f8dd17b23ea861bdc274ab16f4aba47f8bd976e0fb1b8abe918b3629ba1d9fee2367bb (by decide +kernel))))))
    (s 62 (s 109 (k 7 11 0x8bea4f523356e33ae7d46f9de27da0f5d738765ff11a3743ecbf6e7d46fa4e3fda8ed53b1b9abb19d9afc6eca3725d57fc976236a9f88ec9646daaecefb15f8dfd2761ff25b70da3ed3bb11d73c6db23eb9f4db719f8cec2680c7fb6ada474db46f6ab35686d19b31fa4f5c368d8cb659d87fc275534d68cda37647b19f9edabfd27406cab699b (by decide +kernel))
    (s 84 (k 7 11 0x29bb19f95ed37e434bf68bf0db1afc5f65743688da96d0fa35f20fb9f4bb70df43e8d7e9bf19b8ad9ff4c7eab8d3a69d83d97f4ef677d96d1bb88ea06d07a5b9b3687b92d9b768fb11b57cd9a6baaff80fa1f633f17d43fb66d5f496cab699b55ea1e8bfc1fdbb0d74d3eaf8d3b17923aafb92d916d5fb2b923addf8bdaaf55f4ae89ec8e80d25d6edc5ee8b707d3bfabe9ad956dbba6ff8bf9df5b3a43d3bdcb75b345ee4b717d88da1ee2faddf3bfc476371df647b3fb8bd25b57daaee2b68fb (by decide +kernel))
    (s 89 (k 8 13 0x20f53b4af5ffe5d927713d34ec97dff663d46d07b52eb4e87ea36e2367bb84ea47cc7e5f8cbb179cf1a684c87b87f9a75b321fcff67fd80ec9643dbfed47693d8dec2687fa8fcc3a93b31da4f4ff67fd83fcef5ff69bb6adc675abf0fdbac55f92dc9760b616e03a87f50ebffe4bee1b87eaffe4bed5a33751d88d07d87d71b92fc4f64b466e5767bd37fa1e51d05d37fc46e2f66db34ea8670ea4649dc97597e938b372bd96d01d65dc9760be93b8dec1650d9b6e6b6bfd2cc739ffed3f82ece7cb3ee1b8debffe1f26ee4bed3d4dd01b36e8d7e4be9bd73c939ab719b90d9b742bb05b6ce996e1b699b (by decide +kernel))
    (k 7 10 0x137a9d8bba93b46ebde49ea368cd11b48e98fd2741ecf76e1d2ffcbfd27a7fb84ec57633e79b87da8ee4ba7bd82dcd771b67fd82ea6ee8b6e1d4edb8768fb1b8f3691a5fb179b3715b47d9ef4c344622ed26e47b51f4dfb4e6cd99762b426db3a35f32ecd7d4b4e6e23466d27a63a47ad9f17fa36da7a59d8cc8db88d98f4dfa5d9376d5b43ec3e7fca3b49eaaf647693d21fcefcabb11b57c9bb84ec67623e33d75d39b2af966e0bad9b46da3ee2f681b (by decide +kernel)))))
    (s 80 (s 82 (k 6 10 0x65d3ff9de46f8f74afa77f83c2d88b663f31eb6e34dbe762b3fe36da0ecdba8d967a8da872de7cebaf64745ee33707b59ea065bec1fe93ee5f3cdc6692e93636f98f4f368dda3fa068bdbe6e2367bb (by decide +kernel))
    (k 8 12 0x4474ffe45d3ffd26cffaf9b70eb8748b679b80e9ffe0ff118f7707d82c93f7fec6e82c83b5bdb8752ff25d69ec06cf7701d92ec86cafa53f95d3ff92ec8ee6f67fb4cdd87693af98af3668bebe7e8bee188b725b59ec56dbb66df37e99641d19d3ddb4f5c319756fa6ff3cda061add36e03b09aabf55d32dadf567b55b8ad976e77b17a0b4d75a7097f2b749f59ec66cd3f35d7cfa074cb466e3b725b4edb6768bf1da0fb01893f09b8ceb2fd37b1bf36fa66e0fa77b84e927e23447613e73b3fdacecbba99a6bf61d95ec46e2b747d40c6dfa2fa7753ba818cb71db92dbe6e5fb1ba6be8fd40fc6e92db6ee13b11f80d47d20e9b6e8bf61d40d1db7cfd1f63bb1bb4cdc96dcb68db (by decide +kernel)))
    (s 110 (s 89 (k 5 9 0x10fd52fc8f527ecbb4eec67e27e87d8cfa5fe234675534efc7fe7b92770fb6ada1f53b46763773bf8dec46e1fea3b (by decide +kernel))
    (s 71 (k 7 11 0x2ce997d6fa7f87fe45d49e966dc3665f3cdc3f4d3ee193b723d89c73a231674abe93b46d9474f3e73d92c69f4ed9cf4abf35f3ceb661afc56e2fa79f49d25b46daa6d53ae1d92e957df3719d1ffb866dd9bf5b7246ccb733d89d3b9f3aa990f655d48d17b3ce8d7dc369db8aec9632c35d92f96fd3b44fca767388ba51f88e957cb3693b46d9ded53b17a2fa87d8bc9bb49ec5fcff665b32ec77df3adbd2dec97df36abb2eec8e8bd956d1b681b (by decide +kernel))
    (k 8 12 0xffb3ff5becbed27f2fd43ce193b665d3fd3ff5bea3683ecd7ccb72fb49fbe6e1fa93f3fd0fd4eec5ed03713d4bf9df52767bb5fda3753ba35b4eeb8751b645b24ea8e48fb874c31e6ccb6b7d3cfa96e93b1994bb11f6ad17b40d99f4db297493641d2cd25b46f9e750fe6d91b28ee77a81f3cc91d1fea47d2766db52e9064edb56d5366fd43fa37d3b10748b691d5bea4760f697947516d2faa3927aa3d43dc76e5faa3923725b32da1f56fa77f32da1f547e81b52dbe6e33b3bf87f9ff527b19b80db87677f0ff3bfa8ed6f2474dbe8da236dbb41dadf5b35274df1e6e5facbf9dec5ed0372bd96ec5fdf7693d43d07b3ce9b651daa6e1fb23f7decbee5fa3fd3fc87f83db2ee1fb33fa9ec5fccbb2fb99c65d31d9b67ddadedf369bb (by decide +kernel))))
    (s 128 (k 8 13 0x26f4f3267507adbf8cda075376d5f36daa75231ef547467d036a9d51fade41fa6f547206d6fa7bb34da96dcba55d3cc6fd40fa3fe6bb059cb1dec93739b2aeb6f4abf19b59eaa6cf7a978f3725b59eaa64cda36d37a7992326f533f45d4cfa466ad9b6ec3b35f69d39f92fce7533b35b2deb56cdfa97a4316e92d96f567a5bf6afa06cab76db34eb569ad59b8cec369afc1659ec96d2369db92ed17cefab3f65fc1648dce760ff19a67b17b9afda76d3b41b92da6760b467567ea9a4b691b4cec4fe73b17ba0ec96e8b655b46d966d1baa5a73f098f7a938f7aa5a0f4e7e73a8df6ad19b9dda8f5cf717f40da5f52726649ea8e3fda3648ea97d6f683f9dec4e8bc9da2fa9991b68fb6dd97f613e81f4de9e6cf3a998db6b7d4dc69f84c9db2ae9264cc49d84da36dcb665b (by decide +kernel))
    (s 134 (k 8 12 0x4cec965beb4e70c99d92c29bbcdb87527af9bb0db87483683d3dcb3f51ea0feabb39997635f3bdc66d3bee5d4cd25a4ba91b70c49d4cfa675236cbd7cfa668edd86defa93f36fce7613761d9cd15a4b3e6c83691d84ea664edc568cda36d1ba83d8cd9ff4f3a9bb97ece673fa0fe336a3b33e9e7d5f2374ef46fdcf66fd3bfa6ed6f6a5b4ce99f4df197ca3a45b49faa7553b2ffacd947597eafd5bc998cb691b70c83b7bec1e97fbe756f699937713d54ebe7553546e2bae5ab3641b72e9efd2f386d1f68db97ec57d33adbd3bc65fceda46d3b659b (by decide +kernel))
    (k 7 11 0x1cfa53f73ea8ed37f25d46fa3ed07a25d48fc762bfc97cef699d9fecefe2b4b62bfc96d1b677d9deb9eb2ecb6eabb2df5bc9bb92da96df3679d84ca3d73c93a1fea5b2dea8fd33236e77a79f40ec26e4ba55f46da3edb7677d70ea0ed97a83a4ba93b3dda0f69bb13f96e9b64ed25b51da96dcfaa3f9ceb874aff25b65d9575234d7cdf2475cf699b46d96747bb21b36c83997a938f76a5b1fa97f4dd2bd7ff99e43f98e49da06dab6b3b (by decide +kernel))))))))
    (s 95 (s 75 (s 121 (k 8 15 0x13fd89fa87d43ab3b36ec276c3196d3ba59b86da974f7e69d0df9efd2b6fbd82ecf762b426cbba73b4adcaedd7a79f36c65d4ed9ff5f73aeb6fa56c97b1ff4afa5763fe73b35d2bf33da0f63ff2fd7dd9ae42d99752b2574ef73bf8ff98f677f2fb3ddc36da76dbd24ec37d33689a4ba79a2ba89b36d9e754b6a1d7de97fd13f0db42da0f5671b75efe83f2ddb6e39ebeec37a7bb4adb86cf7a5d8bba61f43ea2631fc9633fc974d3e7bb90da275d7a69ba4ec264ec29b30d2bb4ada87667f2ff6ddcaf5efeb3b4ddbaf4d7a7b8b73ae95dbaf6a3b2d8b7f2ba5f4de99db6ee77a89f42fa7750b4afdef6b3b3cea7652fb6f4bfe8f90b70db8cdc5746bb25b92e9664eda074d3a67b80ea0fcdb20626da96e77b21f3be96e6dc49b99ed7e2ced77e1b711b92c7fd39ea0e34da3ee67aeb8e7e7f8ef176d2b6a9b (by decide +kernel))
    (k 8 12 0xf9d69fbaf66b705d4edbef633aebb8cec87db76fbd86da16d67b1d9f7ae1f86f996dc3adbf50da768cea767cec4fe77b2b967735d87fb6eccb6ddb97e957ce74cfe67b0fb99eccf68fe7fb89db6fd1f725b87ec564febafe273e75a7b45a1b665b72e99753f6a1b47ca5b54e957537f278f7695b6dec4f61baebb93dcbf527a87a77681d72ca1b49ea26da770dd44fc66d0b711b95ec4fd07ab3a27b2bf97da1fd0bb19d9ac7bb4fdbaece7a7bd4dda2750be93b7ddc1edffb19f87fc1ea6ecbfcff4d7e4f447527b2bf97fceee336dbba6e98fcabb4df39db6f667e9bb4cea2650ed37e03a55b93d9fe44ea7e8cda4edf76d5b (by decide +kernel)))
    (s 87 (s 121 (k 8 13 0x23bb7dd9dd2db8aecbee0faabda2fd1fca7725b40ec97e5bb25953747953b19a03f19d84dcbecb7a9dad3e7792bb3faf3f11b8fdb6ee8fb45953b13b92f8f749351764b73fd3dea0e75db775c3b77ba3d79fb1d45b9ddc7ecbfb3b92bae1953126e4bad39a7a45b3eeaa754b65bba2dcbee1b695d8cc7dd4ad15f92faa6d2ba77d19dd4f64b6a1a7fb5da8357762370581f6a9d4afa57467753d92da8649ea6e3dd3bb2bdc47557e77f4ded4ed37aebf6ddd7ed13aabf3febaed0be998f751ee3f6a5d54ec6680dc1621ea6f63324ee77b1fba5ed1ee1b72fb90dd2f67f3ef6234e6e97b01f4aec26e5f6d3d55eaa6d57b63d4dd8ded53b3ff47fa4e4dc5bba2da07673f2da4bb11f6dfa575034b67ddcfed2ba93f3dd2df3dec96e9767fb97e9ef46b747d3fd4bf3bd9cf553e81d3dfd2fcf7b3fb3fda5750324edf76a1d9ffc46e43717b (by decide +kernel))
    (k 8 13 0x45f4cba7b927f0fb75c95d49fbeed27a7ba276d38f7b27d8bfa4edb7a93d52dc5f62b743b7dfc3f633ef9d39ca9b6df9f7633f19d31daa655dc4eda7a7df89ea56e43b4d9b7e77d6dc7db3ddb4f53b36f61be65b6eda66e4b6fbda1fcff5b7eaba7fb2f9d7713b4de9de2aea6f61b713d7dd17b40d8ff4abf179b767df75e9df5f76a5b3ddb6f4cbef9d34c659a7af9f2adc96e0b1f7e6fb13d75d21b4ada66d57a73f87fd4fe872a7493e73f44faafe27717d69dc5f48be81da6daa76436fbb22eb6fe1b257553f21b75da16e2372fd8feaaed53f47d54fc5f65b727957f13b39ea174e7207d3ba95b49dbeee0f717da9e9cfe6bb27a3324ee1f727d90ec3e3fc7bf49ec56e33773d2ad15d8cdaaee276d5b (by decide +kernel)))
    (s 78 (s 121 (k 7 11 0x103a87937a83b4ae977503693b80ea97e4bb15b86eb76db770dd2ec99a1ba999bb73fdace9e6e33456d0baa5b69daaf64bea9f8cec674b7ad3d3bddeecdb719d99dacf68f1fee57715d3beaa7e27f47d89fd86d43496e4bb13f8ad13d55da6e8cdc86e57a7f93724fe3f20f5a7f2bd30c9bb9ddc36def65dd8ffa0752be998d365dd50dcef6a7e61a1bf1990b6ebb (by decide +kernel))
    (k 8 12 0x153b25f87eaafe27655d3fc93f7dda1f507a9fb54eaaedd76d3d9debee69f9e6d27f0fd59ebaf4e769fb59ea5649da16e27afb9a7eeb90f717d35c77d83ec568bda4edf7f21da6fc3fe5bb07b59fbaeccba73f34e9aeca3f0fd9ce9cfe67717b6dd9fed6f673d8bfc5f64bf0fb6dfc3f62fb1996f49764bb0fb8bf9fed2764fd80c9bb7ddc1753ff13d28fb6ece7e95d5be9cfd3f707b75da3ee0fa6d9f7f01d8bfc275b7f13b49ec575b76fbb84eb6fe4f67fb49eacfe33e55f6deace5bdcef62f36fcff70fb49eaae7dfbdedab6d5d82d0d9a7b01f32dbe7553a7fa27a6b9a7779b3fec4f5a7761b9fecd7d0bed5967ab3d69dc96e33685d54f9fe86d9f6db3ad5a27b25f69ec9634d996dbb699b (by decide +kernel)))
    (s 84 (s 66 (k 8 11 0x83d75fa67e0faf3d35fbaed1f711d2ffa7fe1fa8fb9aea66e77aebf34ea96e23e5fd41d07b4cea3e79dc36da7af7d55facfd336d3d36eaafdef69fb52ea3ee4b67db89ec0659f9ffcb7a6ba33eebd86da0ed07aebf7bc9fb31e98f627447de72aee03b13d75dc4761f6dbb47da26cbba89d8ad07a13a7da9373d8c76dbd87faaf5e73deda73df567ef7d8ade26c7f733d2dfb4fde7ad3f39cebb43f9cf51f707d59ea1e79c89d88dd26e4b2aecab6b3d6dd278fff07d86c73d24f9b692daafdef715d7df96e69dcd761bf27d88d49b43ecff623709d83dcf6dd7747b7ded27e2bf07f9eec46d57b07dc6dc96db3695b (by decide +kernel))
    (k 8 12 0x43ec376331268cec46d136a5f97e927e4b34fd0feb3d3fd96f5a7f0fd6dda0ed2b677d8afc9692eccf64be9bb55ec97defa55b33d9f6d0fa49d31fa26d13a4bf4dfa1e69f957537ef7b33da96cb7a83f75c7f9efa87d3ee9de7bd956e43a77d7bf926e77af7f88dd76ccf673d3bcebd3bc7fb2eda56de7667d1afb77cd3e6fd26fc47db7226cefaf3f88cabd7dfb6e92fbdf5d73ceeff6f3d99f9ffe1f45ecfb67dd20e976cffe59d3efaaede7aebf39dc97623a59b34c83b4ada3ecdba5dd3cd13d8cc6db69db6f4ff707d7cd07d88dc5f4af34fdb3725f2ad9f7e27adba23b259ff1df5e76f7b43ea0e75dcb75b321fcef19f5076d3b41e9fed2b699b (by decide +kernel)))
    (s 105 (s 66 (k 7 12 0x11fd9cd0dfbbea26d3ff15d32fa267dfa4edf7b35a13aff9676fbd84ce5b50dbaf4c33af61373fd75c69b3febae7dc89b4adc5762ba87b7dec57e2bb09b82c9fb52ecaf6aff1fa4ba7db44c9fb40ec1640e9cee7ff1592b70db99ec7e4ff93fd2ba63f52c7fba5ec07e4bb699f773fb8bdbcee3faebf3cf90767370dd3edb9761b5dfd13705d86fa27d4b65fd2dfa27d3fe819276f7d59fb9626ecf68cc81b50dc46d67a87d75d01d3dd9a74d7a7db92facecdb72bd7fe9efd67f25b92ecd7e2f406d2b699b (by decide +kernel))
    (k 7 12 0x1f7a939f7b17b52fa2754bf13d89ece762f6fbb4adadee27a53d8bdc97cfbf13d7cfc97d2b699b52ea07cbba93f99fa2763f73fd75c9ba3ff21b50ea1fcbb26695dbef4b7a5db4cc6dd9ffa4fd433efcf7717b4adbceccbaa19cb21fcc7e81a2fa8793f6a5f3debae4ff9ef507e9ff7dea4ecdb6a1d43fbe74c7e89b52daded37a65d50ca5b40fa074db1574fb65df86ea97cc31eed3f6f3b92ec862aea874cb725f7cd9f7d33679b (by decide +kernel)))
    (k 6 9 0x4ce9df527a7791f67db20ec5f50f156e23f3fd43cfbf75c99b87ec5fdd723ed2b719d3fd0fd7bd11d55dc4ecf7a7390fb0fd3ffcfee0faf7b4afa4edf769fd3efc1f4f3a9fb50d9ff4cff49d2ada56dd7685b (by decide +kernel)))))))
    (s 101 (s 78 (s 74 (k 7 12 0xace9ff60fe9bd3fe9b7ccf41ef53725f3edc1761b46f6571b7657436e77b0df41ec96cffeb7a0f73fb6eea3ee7365dd42c9bd8aed577036b3dcadb4ee4b707d79ebaf6c341e5bfa16e1b759b9dec97e3b41ecaec97e0b67bd83eaded37436e73669b9ced27d23a5da5b749d90dacf4f7ab38ffb2bb89da4f4ffea1a57f07b92db4f5374e76a3735db0fddf50b73fd7dc9bd83dce6e7772bd82ea1e3fda0f60fe9bb92dc36db367fd5bc85f42ece634dd27ea3ab7a1b709b (by decide +kernel))
    (s 134 (s 62 (k 7 12 0x42ea7fe73ab38cb65fd4ffa1e95da4f49f4e75e7f27927ae7b4fdabe3bd8d753fa79d3bda16e0ba77d2ff9ced336e1b4cec1682e9b74b3a65b03dd46c8fa6df32c47d95d90f60bb27b83dc96e13a65f8aec8e95db6ed0bb09f6dea7e1ada8e59da4f627a8fd49d95edf7b15d89db6e49d05d4cd25b49eceec8f699d79d25f1aec968adc9f60ff05b3cd96e3bd9fee6bb07d9cfc16e2ba35b57ea0683fc1f6470d6a4dcbf60f366e4b69bb (by decide +kernel))
    (k 8 14 0x6dd84fc57d33b23b8eeb8620e9fecf3a7b9c323ed3f683d3dc5ff79ea4e3dc5ff5bd1fb41e9ee4fdcd76ab28eaaea361cdbcf6a3f09ba9e9ee49cd9b42ea8e34d9fed676f3d92ece6e2bb4df42d398f3755d20d3986bf07daaebcedf7b07aabefbd9adb86cbb71dd3ceb86d0b719b0ee9ff4bf735d9cfa1f50b751b84da1760b48f60f21edb36a3d57ea8e1dda4e80c99b3bdcff51f1a7e73eb7d34fb864cda3f4d3f39f22dcd7e2b52748bf61d6cfce632dce74cbe91b92db76d3fb07d43cf7d19f8a648fa66cef677d47ec1e2ec69b47e977d23645b9ce91634fb77673ed9a73a9fb6ce916d23723d8edc96e93a9fd3bed86cefa4586b1ffd37536eb3715b82c59b (by decide +kernel)))
    (s 109 (k 6 9 0xb3ea6f677749d7ddc4eb0ec9f4fbef7ba4fd87627725b9aea1684fa86dbbab3a6bb23b89ec7f6271eecf7b35a6ba8db4dd23b57dccf63ff23f7dca3b8dd01b (by decide +kernel))
    (s 79 (k 7 10 0x29fafff89eacfe0b6d3fa4ecd683f90fcf3a47a2bb21b41ec1f48f735b36dace3fdcaf6431a75d7a99b9adcaf6a3721d70ea669adadedf7a938ab3cf52371da4b719b7feb4fe4bf498b3eb3d92fb4f5a7a53b3ed9574f7b25b32dc86e13b25d43fc1634dd7f51f266ccbf39da4cb7a0fb19a4b659b9adc06d57b49f8afc9766b4af5476ffb90eb57e33b35b80dc976abe7fd99fcfee4fb25f3ff91f64be7ff3bdcaee0f6ddb (by decide +kernel))
    (k 7 11 0x1efb1bd84cf78bf71bd69ec6f5ef683d89ca3b8cfa8f65765fb2ced26c2c5bd69ebde2bdbce8cdcff60b4968dc7da036f7d92ec56e33b25f89dce766ba99b8ddb76cef6ffb50e9966eecaee6bb55a7f34f5cf719b2fecee70c67b3deadee3f721d95d21d92fbdee33b21d16d1bb7bc5bd2dec4fe436f7f79d95ee6bb07f92ec1679e96ee03641d32fa3634ca1b8debffdbb6b7b8cecae83fc7f60fb53b46cebb41e8af5ff6f7b49d9a76274974cbf05d50dbdecf767fb (by decide +kernel))))))
    (s 81 (s 62 (s 134 (k 8 13 0x273a6df34f9b76c30a67cd9e760fab3aeb72bd83c79fa2dce74d3e798db739d6cc79dc6da6f60f1e7e8b701da4c6db1adc96e4ba79f9cecd61edc0764be79f36d9876134874c7eb3d92c87b6cda6f5a7537453779f80c79b4de88614c99ba2d996c7bb4bd73ec86cdb63dd3fe9b6e7363fd4ff9e6e4ba77d49da7e6cd8f753fa79ba2f9e746b19636da66e0b72fd7cfc26a4c69d6ce906e930d6df3b7584b187d231df6931e6cbb72fdb0fb4f5f369bda4dc96e2b715d3bf9ce91eb6ed0faab8bfb09d4fd91ed5f4d6d07b1f92727fd0f1de8dec164ffa1e32fc4f53ff2bb21ea7fcef625b53cd3b7bea1f6136d9967a69b32fa7f5076e7d69d9fee27a77f8ad079c3685b (by decide +kernel))
    (k 8 11 0x20fb1fd89fc8ec7fa67f69fa3673d8cf51b12e7beb8646c7f90f6ffb41eb4f5c334f5c352ee2baff9bb6ffd92dcaecbfa33d92db4f55fad3867725a4f6e1a436e1d31c33f84eb7680cd3d6ecd3d80dea6cbf751a0fa6da0fa99b92dcd6d3f681da5ec7ee03eddd8ffc5764b6f7b88ea2764b456df76dbba2ecb75f7ef7a77ad388b725b84cf7d69fa6e92fc56d5fa8191bf07b89ed1750b45650dcbf627ed3f4dd25b6cd9ff50b4d689eb4fe27ad3faada1689ecae89ea1fcdb18ea1dc56cc7b47f8afc1e9ada86e43b13f83d07d9adb76c7b6f9b (by decide +kernel)))
    (s 70 (k 7 11 0xddd50e8efe5fb478f34aeccbb2b95fa8f957681b92ea1fc6be45d42ca1b44c87d48c87d7bf91eccb663b7cdd1763723fc83a7fb92e91f4c7e998cbef9b44ec46ccba89a2b6f7b47e98f4ff747f40cfbb6dda0f4bff23d8dcf790f71ff25e97fcdba87b7fdc175c344e6dd3bd91d23d31da1ecff6b3b (by decide +kernel))
    (s 66 (k 8 14 0x77d8ceb6edffad3f59d9a76132cf4d3f1bd43face8edd86d3fa51d14f9dee4f69fd41c778d3a879071de3bec1643c0bbc8da1f54f6d3b7ce9a631ea1e84dd474d73e7e3be87d4fcb3f34dd86d0fa41b3fdd1f4bf4969afa7f5d7f0db9aeb6ee0374dd6df95fd273e74efa6b88f699b40ecafd3f11f4ef69fd7fce7967687b91e9ffcbf27e23c5fd84f97f5f3437db3246cef643d48f97f61361b91f663b8cd996ce7a5fd91e98ecff687f7deace6ddc2763bb09a6b67ff8eec4fe7bf1dd92db4ed0fa81a3bf19b7cda86e6bb35dbbc5fb7dec06a3fc6e6dd98f4ff2cecffad3a7be63d8efc66df3689b (by decide +kernel))
    (k 8 11 0x5175c31e75c326f503ee1a37a25b59ebffe87687d33d8d6e4b6a1d22fc9746b679f8ad8a7673b01b4dea66d0336f5f3226e8be41a27af9f86c87f31eb6fcc7aaf93f689b8cec97d0371db3cea1fd3f2074ef2074ef21ec7fa77f43c9fb69da6e47e9dfd674bf5efef9b2febdfe3f24ecb7afb9b7677d8aea27cf369fb31da46ccb701d8ac89f7bd27d31fc5748be7fb7dd9df66be63f44e9fed3f709d59da27513af7b44e9ffdf7689d31fa7ed67176dbba7fd7dd23f80dcd7603f19913677d41e996ecfb35f9ae9fed1369fb44e98fcff2cecdb6d5b (by decide +kernel)))))
    (s 87 (s 124 (k 7 12 0x6eec3760f4d6c6bb13d33c77f2afb76d43496d43a89a2b73dd89fc1e48e9569adcf7627f07a8be79d31eaae48d916defb078afa7793f4f7da7f13b2adc96cc7b4dd86db4f64b715b3eda6f53327fe47f1ff91e9df61b73bd8adbeed07b3bf7bdadf6c7f07b92ed875a7f3df69ec77eab707da5ec869edc96cab73bd44d15b89da56d3fb1dd31dd1fcc7a81b55e907df7ad3d89d9dee0f256e47b37f7bec1e31fcd6df7a9fd29f9de89db4ecfb695d69ec4fe7b677d48fc66d13685b (by decide +kernel))
    (s 134 (k 8 12 0x3bea6fe03a45f41fa7ecffa63d37c77b3bea7ed23745d48c9fa97b23a8be6fda2fa47e9b677b4cdd1f68bf23a33b15b2cec674cb681b82ea4748b679d4dc918b7677b46da475331efcefe49da6d218bfa6f923677f14e98fd23e81b8aec1e17ec863ddc8750769fb32da16d33a65f4cec8fe7b69ba43a79f42c99f83ea6ed33adbf4ce9becf7246cef663d32fc4f66b23eccbad991b6f7d48ec1edd726ed03723d9eea47e276ebd9ad99765feeba2715e75ecf7e3f6d3b32e9863cc9bb75ec5691ec9e9bd51b21ea6f4f3eddb92d9fed3f67dbb0ea6eacedcfe5faf79b3a99a27713dacf9f6b9d9dedefa9bb6edb675e7b239236d9d4dea46ec7707b31ed1f67bb23fafda6642ec16d3f6d3d9eec4ed6f723d24ecee8fdbcedd7695b (by decide +kernel))
    (k 8 12 0x8fec8f637b53fb5ec8ee9b707bade9fe3fea0ed33b23b7ddc974f3f15d2fd25923727d9eec4ee03ed5b50ea16dbba99d80dc9f5e7ef3d3ffbeee4fb13b1fdcd75f7f35d93d7d8bf406e4fb018ffafbb89d25b2cd9f6cefab7d4cd3dfa4c89b7bd49d92d49d7bdc56de7af3d8adadf5373aee7fa7fd5bd13b44dc46e0b256e43719d42ec87e33f2fb44ec8e9fd1fb8cec26ebfaa7a3349fe87a81a4fab7a7f71fb88dc67513f09a33b1f9e7e5bd9beb77e93b25ba6ec66cc7743b8adbded1bb11f93e9ffe47e89d9fca7d91dc87d0b719b79ed0e9bd49d9fec66e47715b7ddc8f50349fd33b3df44d3fb46ecdfd1ba7dd4ac3ff2dea7ecff73fba0e9ffc7fe7dd42c958d7725d40dc9edf773bd8dd3dd9fdb57cc7a7db46c81d44e916e7fb23a43685b80dc5752bb018fff19a47749d3ff9f7c8ba85ba6dc26e276dbb (by decide +kernel))))
    (s 72 (s 117 (k 8 11 0x22e99754fe85b42e9b68aec574fb685a1b689d42fc66df36e7d73ea1ee2baf3b9ae997c9fa5f90b699b31ec67e3ff19d2aea36dbb1f63fda4ed67715d80ec3686ed9ee5ba7990f456ccb727d9acddf6ada1f5334d7d1fb01b9aea9fd6f3e68cda2642dc374cbe799cfa4f8c7f21d8ad7db19dcf74c7b23d23c63f21dc9ecc7af38cbed3b2fda1761bef9b3eda7ee27b2dd95d92753fe89f90fbeee0f41f50faf3937487627af9b5bdc46d6fa87a57af3b84dcf6e73a9bdaad39fb6d967493216b0cb7d9cd9676c3146e7fb91ac3217e37afbb43dcd6e1b695b (by decide +kernel))
    (s 108 (k 7 11 0x26baf9f59c8d8abed3d88fbcf567665b6ef99762b4af4b3e81967e7fd89eb4edf3725b3ed9cf62ba7df22dcbf5efe7f927ed3d7dfcd7e3321ed33b07d49ebdee8b71591b673d2eebdfda767f927e7db32da1f56f29fd67a93b69ea7f64bf61f70d9f6d0b70db83ecaf5f34b7e6b176e4fb11b9cecb7e234f6e6baf7d83d2bb69eccf537f11f7bdbe6e4b761d43ecefe7376df3bec97dc3761d7bfcd6e1b695b (by decide +kernel))
    (k 8 13 0x3beacf603689d2efd1f5f3f25b3edc47633ab39f3496cb3a99f80fa36e03a7bd4cfce692dc87e13b35b7fec0684cb3b55ec97df367db2adc8753ff13f86cfbd8decffdff735b7fea4fdf3eb3a27b13d2adbef5ff51ed3f725b86eb77603436a2dc0761b4d6d67a6dd59c99b9cea7fcf370dd7cdc96cfb725d86d25d86fbe6d1b665b92ea27633681d7fecd6e036ffd95d19d9ffbffe7fb19f7ddcd6d3f725d89ecf7d13f19b7cd9df677467e47e9fd59dbe632f9f686da16e4bb25d90dc87483b3df92dc4ee27b09b9ae9274d3eddf59d39b91ec26e5fa818d73e6e1b695b (by decide +kernel))))
    (s 108 (s 66 (k 8 11 0x5beacfd03aa7b3feacfd0324edefab3f49fc66dffa3bd3fdbae82ec1e59dc5750fe7fd83d25f16d9ff567b45f69dc4fe4b476df36a1b82ecf7d0fe6f8ffeb3f95ec9e8afc1767b69fb49e9ffcffa9fb89eb4fdf3725b59ea4fdf7a7ff75c9fb86d9f6e57b35a43417e6bb279f3a77f69dc56e6ba6dd95dc17e27b21b9eda0752750eb0edb6cabf07d70dc574efa7fd47d2fa57713b93ec1ef1b6e1d93d07f9cdc96cd3aabd12d9ce9ad3fd89c41fb0ecae34d9df4fb6d3b24ea1f483687d20f9f6cff723d8acfba0f386e1b695b (by decide +kernel))
    (s 63 (k 8 13 0x11dd8ad59d22d9674f3e55b7cec97527e9b903665b3becd761b2867cda36dffa878dbb239ff24edf3ef3d30ea1edefa93b59dbe7543457e37b51d75dcaf533286e0b6fbd90e91f64349ede7725b4fd9f6c93a5df95eb4fc93e65a43aa1b36d8874f7e63893f37d59d3bf79c318bb749d86c61b88ea4fe77ef388fb1190f66db20dce74bb49762b725d59f986e27b25f32ecffd27f27b4de99fe3766db70d9074bb657cb3b25f9de976e2b6b3d2efa7f4c7e5786b715f30db4f64baa1b25e98e39c83b31e907e23a59b37d9b6cfb721dbed3df32ea4fe73496d3fa65d37c9faaf67bd43dc97cb365bd46c49f8afd4f4dfb3bb90dd26e4ba99a7bad3d32ec96c43e65daadd86cb7a8da93649b32ea4f4df621f20de06e77af99bb23614e9062cc6fb82e9662dd9f6e43b3da77f07d92db86cab695b (by decide +kernel))
    (k 5 7 0x69d92e956df3a65b46cffd4df9bf5ff24edf3f11d75fa4fd374af623efb9ff1ded3f67db (by decide +kernel))))
    (s 66 (k 8 12 0x89ecbf5d7f3db84fbaf67bf25a0b6fbd12ed1f65f57e7dd98ee33afff99ea87d4f467df773fb7fea1fe0b39ed03a87d79cebf9ed997633705a5769fb92ec0626fbdf4c7719d91fc0760b47edcf663d8ce9bf53f286b4ecf64ada26e27749b96ecf7ed3b39a93496e3baa1f8cdbffe3fb1bd75dc774dba81a376ffba2ed0689dc06e7f649d9dea26e7bf25a0bf2bb59d9f768fefbd4adc57cfbb43d4adc57e2769fda3fa06a2fe3f52b745d97fc26e27f3db59e9369fd71da2c55d3ce95ecfb715b8eea57d2ba09bc7f95753ff49f1af9f7caf713b92da4f54321f5271af4dbeeb93367fd43d3b903286e3b719b7cd98f50324fd0fb05a37b059076e7dc8f897e7fb77b3bda1f503f0594f69fb32fbe7613a79a3770593fe7dbacebaf63b735d8ac49f84dce76c3f39d95d9a6cd7b1dd40dbe6d2b70db (by decide +kernel))
    (s 60 (k 7 11 0xddd1fe9f6cdf24fcffa9bb40cf3d88fc57e4b43762b0ef643a55f49dc96ccb701d80e97e2add2762b739d82de174efe9ba4b725d30d09a0b4aecefa9ba8bb15ae763ff8aec6ee4faebf82dc36cfb69fb2ae9963fea7fe27f2bf9ee95f53f713f86c55a8b749d86d15b7debde4dec56d3fb13d95dcf62bdc3692d9f6caba59d3edc97d1b6f9b (by decide +kernel))
    (s 74 (k 7 10 0x6eece7d03b2da2b3e6cbbb09b84ecae90c99b44ec4f5f3699d84d13d7cdcf6e73b49b3decaf537526d3321f6474ee8afa1f56f27e5bea7e11dc4edf3725b2adbe7513177cfbaffd8efc7744770d9f3725b16ea4f47711f45b6f9d84ecaef53623b90ebced3366db95e9de89ebe7693f15b8dec36c83739d79c31f90ec17de7b61a2b749bb0ed27e2bf23d4cdc976ebb49f8adbe6f03655b89ec96bad0da43a778efb2ba27699b9fec369cdc76e57b39d49d3db8fece6a4d907693436e13649b (by decide +kernel))
    (k 7 12 0x24ea7fcbba5dda2da06e4ba69f4ffbe640c5dd8aec46d0faf9b44dbe753366db1fea4fe13a6390fea1f59da6f5271b67fe9de4dfbff527655b43ec4f5cfea7b49c3db86cf9b4ce95f46b663a1baf98df659d44d11f84ebe61fd8d632d95f533b1bf92ec16ca7663d2bfa2753346ee4bb05b1ad9a7533287e8faf9b4cebe692d8fecdb6f9d86ec56e0b4875673e692d986e03a99d92d98f68feff8afef9b2ada7ecfb6e1d44d13d91ca7b3be967d4f436e4bab7a27a99b91edffd4f681d9dfa4edf368db (by decide +kernel))))))))))
    (s 106 (s 125 (k 6 9 0x9dd6eeaa6d53b179d76e5d99e98fd13b37f4fe96ed07695d49daa6cf7a9393b67fb44ea7e52e9e7e03227d3ff17b6eea8696fc3f5372868eea4644d9e6d3b36ed4baa19cb6a3b (by decide +kernel))
    (k 8 11 0x28f667e63d84d9ef687f3ff2dea8fe67719d80d09b8bdc7f567f73d35c3fa9b725da6fc67543f17ba5da774d72274e7e8fb80ea27d47733b59ec074efea3b3cea8fcff20edbbb1ff59ea2680dd76d07aa9f59ea76cd773bb87dacf63bb219276a9d44cb3967ab3d49dcded53aa7b87fc66d0fa93913f4dd31fcd7d37b33f8bda7ed6744765b256e0f6ebb57ec07d13a73f99c89d54fa0ee1f689d54fc67d2bb07b75dcf760f257d07b19f44dcef62f287cf7a95b42c9db59da27543edda1fa87d53ec3ee134d6e43466dbbaa1943b0fb92dcf750beb3f52ce5f50eb7690dc06d4771bb8ce9cf513a7fb87d9ef613a5df39c8fb4acafb8be9dfd3b695d44d0ff39c6bd4aec6ecff67bd3bc738dfa69d50d9fed3b6b3b59ecffe33b2da2f66fd4afc26d27b2ff9ffc6764370fb75dc7f507e89f50d19d59f997e33aa1b90d9975131ee41fc5ed47713b (by decide +kernel)))
    (s 68 (s 74 (k 7 11 0x4e7523e41f54c77d6ec7ff54c91923ab3d3fda16ca367fd7fe9fe48da1746f1b6d07713d75d17d42ec36df76ebd48ec5fdf7739b26e96637face48e977e7fa85b7fd2dd7dda0ee3761fb3febef507f2dd8df976d23739d48ecdfe03663d48fcf6d0b665b89ed575f7755d9ad01b8aebe6a4ec7fe0b76db35eabfd4b6afd3bc7ff3de9ef48f68390b709b31e9df4efafbb41d97f4c70a642f9eed23649b (by decide +kernel))
    (k 8 13 0x111d3ce956e2baeb8d3a7ff3cc558f769ff32da874c7b11d7cd2db29e9efcbf1be2fe98e3cfa86cc7a7bd32d9a6e2f69fb48e927543e7fb59dc6761ba49b37e937c7ba4da33711b54da96cdbaa79f7b6bf9bd35b9aebaf67f3ef523eebd84dcd6e33663d9fd3db54dc4f67be6bd8dcfff8cdcef627eeb8c7aa9b8de916e036b3b97ec27e27f3df48ec66df374bd99d358efa9f8f72ce8ddacf60b6b3d8dfa9ee13b1bf49ca9d8dfa46ce770db42dc5f61ba77b3be95761bb75b24da4f4a3b35b86ec56cbb71195371bd88cffd51d9ef4ef1fed6768db (by decide +kernel)))
    (s 74 (k 8 14 0x13bd27c87f7cea97e7f1fee1bb1f9676ebd57fa863ff98edffaffd25dcefe2fb53d46d0db8febfee37715da4fcee7dda0ed43b49d24c4df9fc85babec7ecf771bd8fcfff42ec4ecffafff6ed9ef627ef9ba7ec37e37e85d93dc4e75dabf4934e7e37b1bd89cebb84db7764bb0dd43fa16cdb63bd37daa6cc7b13d43dbe6c8373db2ee9076c340642dbaf4ffe93f3febef4ffeebb57da47603af3d9dd1fb75ea975f76afb2aebafd2767fb75ea9e86fbaf603685b24da174f7f57f43d0dd75e9ee80ddcec97b0df7fd61b34dce6df7b25d42fc4ecc7f0dd7fd25d50d13b43d95754337764b4b6e2f6f9b24ebcf50fe6db75c85f4cd996cd7a99f3dcfbd8bfc3643ea67e376fbd4ec99d3fdce6dbb6afd2de977e4bb25d86d9bed53709a2b725d89e9eee97f3dd8eec5ea4d39b8bec4ea1dbeedf3677b (by decide +kernel))
    (s 80 (k 7 10 0x10bb15d8fea16e1373bdb8ec5e8cecd6e4346edff685d52d3bd1fdcf7603f25a376fff8aebeedcb677d7deb96df7b15d7dfb96cff66df8ce9ffcdb1e652dbff693f19d3bc45f92e9b6e2f725d8dfbffdf7396e37b3ff7ffbee9ada16d3f67fd42e98ed0f44fcf7e85d42ea96d0bb27b32ed87cffa3ff8cdc7763351642fcf6e276ebb9eea17e33a85f20ca58f3a85d3bddcec7f74dd88c5dabb665d3bd19a9f1ffcffa41d52c85b4fdd1edf76f9b (by decide +kernel))
    (s 65 (k 7 13 0x9aeacea5ec9f62fe5bf7ddbe6d23af9a4ba5bf1cf9b7e2fa79b4fda96cf7a9ff36ec6f53f737b7ce9b7cef3ef53f65bb89eaced0beb3d7ce9b7cb7af3f8bc79b4fda96df3a8db54e9b7e2faf9b46f966e1b65bd8df9dfcefa8db49ed3753fe65b59ea36cf7701b49e9dfe8fa9fb3cf8d7483a45f1ad25b8cec97d3fb25f32d9e6cdb717d8ac6bd92faa7e8b717d43d13d59dc76d1b67fd8ce997d3fe79b54ea36d4b6ddb (by decide +kernel))
    (k 7 11 0x92ec4e8dfcee7ffd6f66f4ef63f719d42f9ff66f717bb0ec7f6c3b25f4edb66d3faf9b89dc36d1bb17f3decff51ba77b86dc4ecffa7fd4ce9ded1b677d43dbfedbb677d3ff9cf4ef246dcfb3da3bb3bf89ec6ecef68db8de8be35cffd51fa663bda16e036b3d80f9ff633a87b36fd3f67b236dbb6fbd88ebe6e73a85f92e966cb3b3db8ee9ffd1bf39d6cc91b59eb6659ece6df3216ec370db9cec37dbb27fe03711d59f98e3ffc4750f6a5f7debef527efbd2dda7ee3fb1ba1beb3b42dc66ccb6a7b (by decide +kernel))))))))))))
    (s 84 (s 114 (s 91 (s 74 (k 7 13 0x149d80d0d9f3b25b51ec6fd47adba1f685d35f9fe8dfbffdabb1bf87dacedf32cf557b1bf3fedefe37f0fb67d906e7b67fd8bd49d97d25a1f68bd3acd3b7cec567ddafee4bafff69fc3754b33e8ddc6f64b43f67be5dd92dbe6d77a71f52dbeecef72fd8bd6dd92d8b749fb4bba4ec26e2b715dcae9a7dc3527e77496e93b17a67b25b96dbeed0ba7f967f3bd8fd2d947727dacfcf7e5bf41d92db56e7ba83a67e71d51daeee37707b (by decide +kernel))
    (s 80 (k 7 11 0xffb47f8dd25f6de9a7ce3749d34fc7692f9e6cefa63d87ec5e6dfbee1fddcedb7b17d51ec56e0f3eee8f6b3d8cebfe83d3df6adaaf50fab3b3fea8ed9f71bb42da8f61fedbf31ea8e8dd97f5f7f47f8cec6ee2b711d92c79f49eaee1ffd1e7ddaef557a87b51d1bb83d9d6e8fa53f67ec66cd3a7594771bd47d25f20eb3f63371bd83d936d0f68db (by decide +kernel))
    (k 8 13 0x41eacf567b25b46dc1f67ba8da37eb3b42daff50bea5b87ea3f637725d6dfc3fe83a69a7bf1bb59dcef637f07b41eccfd77f49d45eafedf7707f86d966e0fb07d3adc27523137ceb507e13a41f1af9a6d0b71bd8bec7e4fd29b52db6f51fe35d67ec1e26d9d6da7a8ff97fccf587b0fb45fafed3b735d83ecd7f236b3d21edb6cd3f35d34fc26c6b691d7cf936d0b6dbda8ed2699dbef5334eee2fb2db87ec1e43eafed77a7f9076a3d41eb6ee23abfb0ddd3ecefa878dfa83b23dbef4ff28e4fda96e336fbd6dcb3a2babfd7dfaee83d9d6ca3afbd69d1bb4be1fb5febffd9fb0fbabdb4f47711fe9f4cf637147ce7687b42db4f5b71af4a7f0fdabdafecd3eb3d7cd1db4edc96e77b338ebaa5907e87d59dd2edf7a8ff29eb0e5dca5f41dcbee1b671b (by decide +kernel))))
    (s 93 (s 81 (s 74 (k 7 12 0x39f49fe7df31e97e3cdb9f5271cec83a79f2ee9f6dffb2bf89d1baf362fb41e9f7d331ff51b6b3b3aec27c2fa5dd88cd5a1369ba6765dd6ad25a97683d1ff9ae41e8ffcd72ce99d99ed4baab937aa5fa7ebfe55dcced57b4bb27dd1f4d71f7ca3a6986b1e6cef55ecb767dd83ec4673ec36e03296d331df6130a7d27671b (by decide +kernel))
    (k 8 13 0x49751bf35d92f9a7e13b3dfa6fc4640eb3f5c3747d8dc69b8ed25b3ada86c6bb07da5dc1f49b26ee5fa4dd96dca680de47507b5db86da0f54bb0986b6a5d8ed35d84d936e33ea1dbbec1fcbfacfb2b669b8ed25b41ec36ceb671b86ed07cd3aa191b717d8cc7fd7fd23b73dcd74efb61b43e9c6dcfa99b67ec5f62741ee6bb2da47701b73ec36d434bee33b01d9dd9de3fecbe86fb9ed1ba49f38ca1b8ddc57587eb3d3ffa37cffb49b50db3f60fe83d21dcd683ec6fd37b15b0fda0646ec6fd03286d0fa77b9ddcbf50fb49dc4d9a6d872cf627e69da5ea36e0f785b70e9a634ed06e2b72db92dd1f693e47dbbe90fe83a9bb83dc96e33517667a5bf3bd61b39ea9e4ddc36e2367db (by decide +kernel)))
    (s 71 (k 7 12 0xafd89ec47d5f1f6ca3a5d887f2fd46c59b4adb6f55fe5fd27dd8fcfba95d3ed61b46e94f4fb1a6cb36a1d9adcfecb3b2d9f325764bf15b89fc8f6273fee27b23a0f757b2ddc4f543a8db67eabf60f67dba2dc8f6bfb2bf8cd19d91d97ed7fb25f7ffb3ed43b09d4adbe6cd3a9df67e9f6d57a998a333e49ed9fd27b3fb13daaf693f11a13695b96ec5ee0f733b28ec27d27e95f3ed0dd4af947d1b67fb (by decide +kernel))
    (k 8 12 0x7fd31ea2ed7fa9bf99e98fd17681b88e9e7cfbf25d99faffd2b687b59e9ffd2be83d27c79907ae789367f90f745d5fe9fee97abfa6769bb52da874b71e7603affba5fc4e4aec27d4b4bee6770dd52fd16e13b138ff693b24ea6f49fb15d37da0ee6766fd89fb6f4eb67fb4de90f507e75b49eccfd3b725b52eccf4ff4a689dc2699ec1fd4b42688dc6f60fb59f89dca689ec76e7b707db6d33fa3e8de2dd9a7d67b1db92da56dab687d4afc674d3e87f3edc374e31f686e9f624dd16cf3a4fa33b11b4aea4ecfbb19f97ec06dcf687f41e93fce3e69d3ed9bed1bb0d907a71b3ecffd33f9c760fe5fb4ad8dee23a59a57e69d92fc1ed2be6bd41c69f3ed926e6768dd41ec4fce373dd86fc6759f40754b7078d36af8fb711d95fa6e46e9c683da56cff699b (by decide +kernel))))
    (s 97 (s 81 (s 62 (k 8 13 0x437677f4bd73dc0762719fdcfe77a1fb139cfe87d3bd8d6ec3719da5eb9fe1b763d43d01b2edc3765b1a7e33b0d9cf671b34ec67e1fa5bf86da16e33b35d8cfa1f59f4bfe1b6e7b8aebefe33e71da0e9deb0dc06e5b713d38ec4e86dc069ddc6ecbfb15f67d3dd89fbe6cd3b41a2becf887b15f4bc77ba4dcbf50ba7ff97d13b23ebdee77697d67d1bfa7ea1fcd3ef7f7fd15b7bec8fc87a97b89dcb6e4b72dd99e90e53ea6ec8f713d4dec3ed1ba87d4df9a6defecfd4dfc3ec8f725b91eccf65ff13b9dec6fe673dee1b711b (by decide +kernel))
    (k 7 11 0x8dea5fd4b26fe27afbdb0ec268eec6ea5dc4eceb6fbd8eecbf613713b42da1762343fd0fb49b84ea37ceba85b53ddb7637b79b3aea3643dc4ee3370fda5fb9f51b426ce7a77a93ae1b42da9f6274bfe7746ed0bb11b86da07613e8d94b2974eff1bb80da26d2fb1bd21fd2e44dc6f537689d96ec6ee0370fd8dfa6fe1b735d84d0fda5da9f52f43f57f701b53ec36e5bb35d8cdcef61b71bb4bea6fd7f3e7697725b3add7f4eb3e691d2fd87f96fe1b70fd5ffb3fdf3496d0b671b (by decide +kernel)))
    (k 8 13 0xefb11d4ddcbf62743e3ada4f53b73fd84c7ff3febeed2fa83a234af50729e49dc3ee33709d3ffd5f4b7e7f9f7755d49fc3ee27b0fd8cc53d94d1db49d96f5231dee27b0fd8cc87d89da4ee27a77b2edcf6d1370fdb4eda761ff3bb8edbe749bef9d7dd57d9efc3ed13719bb6ec4fed3f2da9bb13f87ec4ff03651f84dd1f733667683641da0e976d9fa69bb4dd0765b73bac3a71b92dacf66bf57d7dd3bd52d0fb3eda4765b147d13719b97ed37e27e9bd38c7d90f6f7d3fd41d99dc67627b81b87dceee1b71bb7cee0fe77226acebdf65b67db91ec4e3cec3eeffe7fd48cf9d89da6f61f77ff3edc96e6fb4d90ff1bf48ecee2ee8e7d0f4cedef6a5d9feacee93a89b89dc36e23685b (by decide +kernel)))
    (s 95 (k 8 14 0x257aa5f59fa7f5f76e7d55fa9644eccfdcfe89d4fda9768feb3b89da7f5371f764bf4193f2aedf7707d55ec3ee57b1dd97d53967496e3343fdb7689d43d33f99ea2fcb76abf55eacee2769fd2dfb4ee23685b31e9be2bcabd7ddc5f5a736f667a7d917e89f55dc4ee236d3d43fc4f53f6a1d2be9f6cbba95b55dc96d1f6fbd96ecae89dc5f5cf446cafa4ba5744fdf74bed4bef9d92fb9f5f353762372bd99d4bd42c81b2fe9dea3d9d6e57b11a23a89f2de9ded1f51ecaf713b55dbe7517e8bd3ed9d7e23aabf3eea1645da26e27f25d97c89d4bd078ebb25b96dbeed3f6a3b (by decide +kernel))
    (k 8 11 0x233b25a1ff19d94ecf6e1feffda4ec3ee4b6dbd51d49d92c95b87fc46d1ba85f38ca1fa4fd0761bf3da2bb11a93695b7ced067bedaee97a7df50eaae4add56e4b707b95dcf765743fdffb0fa57f1991bea3b95ec7764b70ff8cebdee236a3d7ffc9767bf0fb6adccf55fb25fa5da57e97b33abbb41d6ac6bb87dcf6d4ba57d35fa36d4768ddb1cf7b83dc8ee4bb5990ba6ff55c99a7b701d92c99d8cdcef61bf19ab3725daaea269dfc66e976d5d50fa5750beabb55ea66e7b70fb92ea17d1b23750b286def6a1d96ebdfeffa7df9edda766bb6bb9aed56e97725ba0ea3754774bf42ecf6e0373bd87fa3634fb5750b759d96fc9650da56e0f71bb (by decide +kernel))))))
    (s 106 (s 91 (s 68 (s 158 (k 6 10 0x4a76234cf5cfb078eb44687de06cabf49d89fc4f5b7b3fa1f729b83ec7fe93e87d3afca6e23745ba0ebe696c95d9fe9d6e536dbd3afa17683ef9b88da46d17a85d8dfc3ee1faffa834d6ed3a85fa2cffa7f71db (by decide +kernel))
    (k 8 11 0x41f65ba79d83d29b89d977cf3b11f94c39d94fc4648da1f61f44fe3b675b7deb6e1ffa8f587745fa0ec4fe0fb138eff29baeebf688da97e7fb13f97ec47dd7709b4add26e53b57a3ff0ff87ec5765341edd7729d87fcde75ec1ee376abda0fa4f51747f557729b75ec5ed27b41f8ed1dd27c73f45cabb9fda3763ba7fda0fc26d0b71dd50db6ee2772dd45ed8e8afa2f6c74a6e5b516e5baa5b1ceca6a0ea866dda4f683f35b8edbeedbb6ebd4ed47a6bb1bb73fc6f66baebb3bdcd7693b2d9bb6ebd9aeb6ecebaa3b26da16e13f47d26fc57e93f0fd93d4db3fecce26ea8ee5b757d73ea76e5b556d4b69dd7dd2d9ffafba6b755d94dcff65b446e3b719b (by decide +kernel)))
    (s 74 (k 8 12 0x63d43e9fe59da87653f1d9f76ddd87fd5763771fb7fec96d23b1fd0dd4fb7fec966dec7ed23a69a27647b59ec6fdffeafd6dea8e34eacee3770fb59ebe634ea46b2dc4ecbb6b3d8dfbffe37ab3d8dfbf6e9fb29faedc3ecdfb7bf23fa174df1fe2edc4ec8373db51ec6f61feebf92dc6f4d7a5bf38c9da1f735fa4ed3fe2f6fbb75e9375f3725d5deaaf53b6bbd75c87b9fdc9765b45ef0bb49923b3db90dd96dd7b1ba3bb17b7fec7690ddeee27677b7fe9a764beb3b45ed0f51718ed6722f5ff65bd3aea1ee7bf33d89d25b48dd0f61f2475d7753d7fea0ed6745e8dde46c8f71bd9efa2fe2745f5f71d76832aee5bb33977663b7fea4ec83a69967713d7de9d7557725d5dd98ed0fa69f7fcb3bbdda2f557abba87693a37ab3bc8d976e67abbf31fbef61fa87b41dc5f5d72cee9f707b (by decide +kernel))
    (s 80 (s 46 (k 7 11 0x39ec3feafeffa33a4df96ecf6d0b6a3d3ae9e627fbaee7baabd59d19b8dda1ee7bb07d27fbfe3afa1edffa93ba2d9bf61faabf43d458e7719d6ed3da8b216c83719db6ebee7fd3db4eec574eb6fbd7fd59bb6ec5694da1edd7b218ebeebd90c79b49db6f527aebb47dc76cefa8f987a9df43db0f527669b38ec4e83fbaf69ff2fd75ec4ee0f725b19e90fe4b3af59f0eee0fb07d8dd97ee7b691b (by decide +kernel))
    (k 8 13 0x187a4787fa879b7a9390f0b6ce768fd6dc71b61ea1fcb3aebf2dc93b75ea4fc8f669d43f8b7527673b3cd92f547a4fb8be9de37c4dd4ec87b23dc5f50f1ced57adb89ba5bf33c7f90f659b46dc6762bb59d8af907e0f707d75d65d39c41b8ed19b26dd1761ff159f7b13d3bdc76dbb639d39ea1fe234b624d9e6a3e927d9fa79ba2daaf6a3467e8b106c8ba399d7b07893691ba7ebaf5671cedf746f5ff71db9eda16e33afbd21dd1f4ef4f7e37b19b9eec968dec66e1f6fb9d7719d51fc6fdf733edd7b458d31e7dd7a87b43ebafd5745ee0f675b (by decide +kernel)))
    (s 56 (k 8 11 0x29ecb770b44fcef721d75e92ecff44fcefe8fb29ea7f627e77b5dea1f6773eee0f683b3fec4f50b276dd7a93b90e9ae35ea16cd3b1d8bb68bb45ec875b716ed0ba6fb53d9df577e6ddb2fa4eceba8bb99ea7ed07677d90d0fd7dcdbb49e96f4e76ebf4eeaeec5373bd49ebeee93b37a7744eeafa9fd39c4fba4ecee45e977d0b636e2b733b35db6f667aab97744ee67afbba3da3ee3370fd59fbef623b1fa1f683b87ec7f48374fb8debffdf7a69f96da2f4d3ec392773fd36fc77d4b446e33743da3ec4ed77a87f8dec3e89da0ecc7aa5a43f0fd89dacecef679d59cc3d7dc83f97d9ff62febbd8dc7f90769dd45fa4e59dc4ee0f725b (by decide +kernel))
    (k 8 12 0x47f627f17d89d09b45ec6e7fda4f63f21f5174eee33f3bd45fc6f483e85b9eda374d7a8bb46ecf7d27659b49ecee92d1fd8ddcf767f4ee89d9dee1f63dd8cf9fe36fc6f527236e43b0ff9efbaf67fa87f8ddc66d0b6a7b8bec1fce7a77d3cecfed2770fb75fccf667b0fb6dd94f517b15d96da1699dcd75276fbb3fe9df50b66d957a85f8bea36cf3006a3e9ae84f95628d976d3f36f577aaff28fc3ecdf1cee2768fb83ec667fe906cf3e93d7dfa8e8beb6edb7b1fd9dd13b59d9af63fe87b46da3753f1e74b7f07f3bd5bb53eacf5473fec7b66db3bec6683e9de2cdbef47ff3bf4fec5ee43b41f55d906d0b683b (by decide +kernel))))))
    (s 97 (s 80 (s 70 (k 6 9 0x107d83e936cb3b11f9edc1f64b673d20dcff6574a74eb48ed0fa8ba0f65ff59d19d87fa1fe7fe87d51d2bb67d9a6cb3a77a4be91b (by decide +kernel))
    (s 66 (k 6 7 0x44ec77e33f11d37ec57c8366fd2bc41f91ec76e3364db89ec87e93b11b8ce906e27a89d88f966e27b218eb691bb8ec4687ecffe27f7fb8ced2ee3b73db (by decide +kernel))
    (s 58 (k 7 11 0x89ec1e92fc5687ed2edfb44f4f3b0fb16dd17e5ba97facfa5f6a364df87ed56e27aff9ffb3fd87dd16e7b70fd4bfcee92dc76c9ba5f9ffaf7d67dbdf4bf693b3ce8ffd2fe83b87eb3f69765bd23dc6747faa3a7b62df7be8f6e1fa598ef0d6f2b677d53c43d27de06d0f669b89ec3f473a89f89dca6e1fb0fd9bdc1f473b29f44dc4ee7b6a3d34f91f4ef13ee37af788fe97bb0e9a7e7fa47a0f667d89d90ee4b691b (by decide +kernel))
    (s 78 (k 6 11 0x87ed57c83f13d87ebee43fc4e8cddb7e5bb0fd94da1f6dbf0ff59ec4ee33755bb0eda683ed9761f625b89ec3e1edc6f48fa5df43e8f6ed3727d83fc4e99dc4f643781b10ec3f44b645adb725b34dc4f677b0ff38ea2689dd56cbbb3ba4b71db (by decide +kernel))
    (k 8 13 0x14f4dff1dd3cfc874dff2df37ec56cd368bb8ee9674d367190f721d8ac41903715d79cf7d26ec674e3697b7dda475efe4dd2fc91d38da2ee0f643b3be8ef5f741f517679b1cdc774f3a7799fe77d7ff9be79d9a6cbfa9b8833ff48347679da06d9faf9a1fb13a1fa69fccd93ed17b0ff67fc3f60f735d87fbe6e576fdd45ec3ecb3e69f8ada1ecdfa73a4ba71b48d95ee0fa71f33e9a7d036778efb2bd26d9a7cf363fd33e9a7d03e798ef33ee77691d8eea4667ec77d231c6c376fbd8eebdeca7b19a1f76db8aec4e8aebdfdf773fd7bd07b92e8f7517e678bf62fd4bdace87d9a6d0f693b45e9de88e9e6c834af627f69da2fcf6e33476e5bb3d923689b (by decide +kernel))))))
    (s 68 (k 8 12 0x83d89ea9eaada9746be8389b681d84fa2f54b715f2deb1e2adc4f6afe55f52ec56e77713d7fd2bda5ecbe26dd1ed9f4b6cef6dbd0efc3f5b7e878f3136e9ba75f52ca5db6dc56d4bb299f341f627556e5b693b2ee947d07aa5f9acffd96da8f6771d7613ea5a93675d84fc7696d946df3136d0b73fd96ea8ee53b2daab6a5f8ed11b48ec4f627b27d87dca6e3350765343f67771db49d9af627aa3b2dea1ecef745d1afc4f65be29da0d1db7fecb68cda4ee8ba87d2fdc77627677bb8ed17d235b7693757d8cdc46cbb6a7d3ac93d87eca6d3fb0fa2376db2afc4f61fb29b94ec46e8b68db8ded2768344ee5bf71d28edb6e33771d67ea7e55c55ba0ea46e23719d28fc4f683735d87fceee23476d0b73db (by decide +kernel))
    (k 8 11 0x10fda5c5df6dc35d90d9ff527b0fb83e9de2efa2ee2772fd97ec26e47b27f97cfbb7eeccf66bf2fb83dbe758fb2fbb2ed27e436ffb4ddd2f4f3edb93b21659ec77e5ba81a136fdd89eccee1f296d0bb11b07677d35e93642ddb6c9f73fda4fbcf49bf2db7fda0ed2fa938ebe4dd42da9ed67a83a7fb3b9f7e9bd93dc876373ffe57b13b7dec9e83d9a6e5b765d87fc1e34e9d7d4f6ffd7bec1ed3773bd52ea1f4db6fbb94e9d625da0ed2771bd7ffb1f64f48f6ffef7b83da2f46b25e3fec8768b136d23b218ab6a5b48ebfe36da0ee43b13967677b4bec8e7dd2fd83dc3f56769bdbff9662afe6763b74fd48d9b6e27af79efb91b87ec86defa9bf3cda96e23725b (by decide +kernel))))
    (s 93 (s 74 (s 146 (k 7 12 0x111d7febee8bdccf65bef7a47b41a5bf4bb83d9e755f0d74b7a9bb2cd95f96da7624e9a74b7a458e372db52dc474dbe9da3b65bd57cabf48d9aee5baf9d96ecaee2ff138836c7d8bd138ef6cfd45e96e41c87b34fcb7697ea5b43ea0fcb7aaf957691b83dd1ed3bb07d3bdaaf55f6ffd52fd47e5b71bb (by decide +kernel))
    (s 158 (k 7 13 0x8eec4763bb5fd88dd1ee7f743d7fea3ee27f21b94ec46a1d35a37729d7cec46e27b21b34fa0f623aabb48d836cf3b2bf2cf967657b59bafecffe67526cd36abd2cfa46e23a59f95ec1fe1fe59f34daaf4b3e91b88ec4e89ed67d23167e1f75fb48ec3fe6b729b87ee068debfe48dc86ebb6f9d67d29d83d9a7e37b1190feab9236fdbaeec4fe93ea7d7eebfef03747d95e9a6e0ff1ba0fb07d6edc4eeb3683d2dc87f2deaaed2372db (by decide +kernel))
    (k 8 12 0x89eca766b41ee53b35a57f0ff87ea1fe3bf2ba27669d3be9c6cd3b35b38ed56e53f07b9ddc5f4b7a41d36c8bd38d9ded576cfd7dcfbd2ddc4f4ef687b96da8f657f21a134a761fe8fa0f721d84c6dd2dc8fd8efc863cddcec53721d9ad0ff95ebeee77b2bf94fca7683b2ba5b735a47707b1fda4eeafaf7a53f07d94fcaf65b68df83ebee83ebfed0f717b35ecb7e0fb29b89dd976aba6db49ec1f50721ee67b07facdccf6db75db7ed11b34fd7f4bf45e89d07d95d17f89d29b89ec86cefa9b9f7f3fd83dc46d4b733d8bfcd762350691dc1fe6baabda0d9df62f6ebdaefc46e57677d49eaae83dc4ee13749b (by decide +kernel))))
    (s 110 (k 8 12 0x24754be8d907e81d47db6fd1facfb87eacfe0fa8df41da1ed07a9194be9bd7dfa0f60f687b4deace67e8cf4c73eecdb713d4eda6f507296cd372db95ebde97e96fcdba9db91fc1ee2fb23d8adbeed03a87f95ec4e7bda1f627e8fd91dc1ee7bacff51ec6f56768390f70fb9dd9bf59f23f5576fbd51face8eec4ed0f72db3bd9e7507ea5f37ea9fe2fb13d55da3ed07236d5f72bda1f9c750fa3fbabdc3fe4ba6fd67fcaee133dfdefb2bf91cfbb3fea1fcefacff57c538f3707b4dd9df4aba3df3bfc3ee0f41f51bb0fb3ceaaf4e376db11da0760fa71ba0da374d30a74f3669d00d9bf6fff09d34d65b38dc1f4bbf49d2ef9363cd88751b681b8ada3ed0fb0ff9dec3fc8f667d3cd23bb6ecd7e0fe91d87cfbb9fea0689dbded07693b (by decide +kernel))
    (k 8 13 0x41e937c8bb55d16dd66ea3a4df89ed56e3b66fd43fa6750f43f677e1b90fe77d49dd2ed0fa6fb41d9bf5073ff507f21837721d91da6ed4b669d3bc81d49f906e27e69d35da4f6abe79b4eda1f43baa7b43ea6eceb721d67fa0e1fea975076fbd2ddcb6e0fb07d96dd964dec4f60f526ecb44f60f1bf627f2dbb2d89b2adb3f5f73ef507681b49d9e75033df647f13acb745d8bfcbfec3b13b91ecbfd57b13b83dc4f5ef749b89e9e765f207627707b41ebdee77713d43ed46a3dc6e96d9ded23a93907a93f22d9574b7e81b17ec5f60f6779671bf4f34867bc9bb2eda2f54f1bf4bbef7a4326eceb687d21d21d37da0fcd7a79a433de4dda96e23725b (by decide +kernel))))
    (s 99 (s 74 (k 8 13 0x95ebee8efbffd47b3bf95fcbe94fc8687dbaf66ff0fd8ffd9f65b72bb84d9c7557f29f7decb6e0f6abd52fc9f6673de94dca75d7e93f95eaaee3f707d96fa6f50f669f2febee83d4bd7fdca690ca5b8bda4f60fe6bd49fbef4df21ecd36b3d83fa8f5f76a5b88dc5f50f2ae88ed46ebbb23d96d9d6e57e93da0eaaee0f723d6dfd775d7675f8fdc26e936f7d43ebeee23f21d59e9a7d23446d67a6bf42dbf687dbef5d7b63b55ecafcd3a97a476b3b83dcf6dffb1df88ebdf60f55ee47b2fa23f2bb7bebfee3fb11a3b677d48d9b6df7b11f49eace83dabf4ef246e5b725b (by decide +kernel))
    (s 68 (k 8 12 0x23fa9fa0fef7f49ec7fd0ba8dd8fdc56e2f61f677e93f9bfca763f70fb6ddca765fe8dd3bd09b75da1f62baa3b55ea8f50f677b8eecef5574b6d0b6fbba4ec9f5e7e81d47d3bf87da4eccfb43a3f71dd88dcff503a67b33ebef6fff43a7f72d90f693da6e94694d3bb87cf98f374bb3cecb6aaca5f96ec76d1bb67d87c81b84da8ed07a6bf8becaf61f6dbbaae9e7e7f5276136ebb97dc66e47b0fa53e59d8cdc467beaafe1fadbb88edc7df7781b2afc8f657b23a53763d8fd0fb9fec3eb6eca7dd7f07b94edd7df7711ba2dbaf63ff29d87dbaf65b0e7683675d94dc46d23677d2fea06cabeffda2dc3f6231d6e1faffa23216e3b73db (by decide +kernel))
    (s 56 (k 8 11 0x167b3ba57eb3d8fda97507a5bb96fc7e8aec8642d9aee2fafbf96facf63f67fb8fec3e83d2bd25dc7f6571ded2772fd6dc79d43c87d49e9e7d3f641bacd9df527aebf97da4f5b7709b90ea4fe53aabab3af9b1beceed376dbd99fbce3fd3bd75fcef5e7693b47d976d0fb2dd34f9af497a93b2adb76cdba41f2ac4db42dd37647e9f937e6bd6dc8fb10fcb748f1e753f755b52dc66e5fb65d88fb6edf3af390fb2bd3cdd2ee8b6f7d49f9de48da3f50fa97d3cda6ec832af51f487567693f2ada462eda1f537e9bd75fcbfe7fb21b83ebcfdb7606cab6918eb693d8fec1e75fb6e3febeed37647d90faced4b725b (by decide +kernel))
    (k 7 10 0x9bd8afc5e49ec67e77f25d49eceee3f20ee1f717d4dfcf754724f677f0fb59dcaed03a8da2be8dd8bdc3e51eacedefb07a0fa93b55dc8ed0fa93d8bd1fa5f73bd47ea4f50772fb35fa0f53ff3bd49d9e6e0f6ebb2dea1e7ffccf54723ecb7b07f41da1f63b217d3fa87937e83a5b67fb8eea67e2f217d4f6fbb (by decide +kernel)))))
    (k 7 10 0xafd51cafd87c95f90d3bd7ff99e8cec26d47723b7fed1f52bf07f99dc87633b21f4ac95d44fa1eccf725d35ea56d2bb3bf88d43b45dc3edffa89d84c89d45dc3ed4772bb95ecd763370fd4aec1ee6fa8d943e8dd51dc66eb3725d4afc1fd43a89a33b35f9dfa1edbbb2592b70fba5dc975ffb3bd87dc66e43655d46fa1642ea86d131a75fb267557216d2b72bd9fc81d96ea36d0b286d4fa89b95ec7e4adbfeccfb2bf4afc1ee7b71bb (by decide +kernel))))))
    (s 112 (s 134 (s 74 (k 7 11 0x27baa3967aa3917b33f45eccfd276fbb9eec6f4dba8ba7f68bda0d15b3bdabf4bbe89b69daded67b07f55ea676235f6cd7b2b8eb6abd3bfd2760f72ba4b74bda0d3fdbafc8fe9368df4cd2bda0ec1ed2773bb79db1ed17a99f69cb7d3afc87517ecfb34fc87667ecff8edadf59fb21b43d2fb7ddbef5472cf557a8fa8fab7b9fdcef6834be8adc96ed3b33f93cb3d55d3fb88dc4ecbbb11867f25d5bc998cfa87b3add7752f477cff74bd84e9b655da6f49ff09d95da66e23ac7f43d95ede76bfb (by decide +kernel))
    (s 68 (k 8 12 0x47f683e7dfa0e966d7fa5da2ba5df4efadecd7af3f3eeafed6f23ecab6bfd61cc3d2ed92752fa5ff2edc1f5e731ede7a77f88cbfb51dc576d3b49a6f687aebe49f45e9dfd87ea3d45c57b2edc9f5e7afba8b711b5bd9d6cabb4dfa6e926c9ba7996fa578aba9fb90dc46d4b70fd51fbeea4ecbf637506e27f1bd89fa7eda76f3d5bea9655c57b51e9d751769fb5fda0f54f3cfd8f715d2fc9bd97d9d74eba83b35d97f54f28ecebb37a93a5ba0fe5fb41cbfb8dea4eb2fa8f6b7f11d97d75ba4da47547a418a3659d8ac5dba6dc4ed87685b (by decide +kernel))
    (s 62 (k 8 12 0x89ea8fd47b13f47ecffe67acfb7ddc96e4ba97f42ea96d2faa5a27711b92e96e43cfbf83da7f53faa5b88ecee3aca3b7dea6ec8e9ce35da5ed4ba878ff6f3b5ffc1f4efb49f25ea9646d3bb79db1ed57b3bf92fa8e8aea3f67fabff97fd87d33725b6cdc8f59f497d4b1b7567497d4b44ee236bbb99e977637ab3f4bc7fd33d9dee7773fd88d9b7627b1bd69c35a77715b1fe9a69dfc9762b366ceb6a3b9beaffd0f44f4d365bd99eafede745762765db4eeaaf51721ed7fabfd9fdc4e34d976bfdc6f4bff3bd8dfc4f4d366dba5dd2760ff51da0d3bf8ada8f647b49b9ad8b6d0b6c3b (by decide +kernel))
    (k 8 12 0x36e95f63b2ffd0b68dd52cb7d5febcfcaf68d90b749b5feaff4bb4bfd5f72fd42fceed47a77d5bda8f4efebbf87dbce83d49b1add274efe35f3bed2752723ecab69d8f3aa5b14da0f53b1e7d27a6db5bf9b752728ed8faa3d89fa6f4d71fe79dafed0b641b5bec87693e8fb4cd2fda8e9b6d77a8ffa4daef51ff15b4ced1764bf2ff87d2bd92ec56e276bbf47d956d1b6c3d4dfb3f507b07b5bdaff507a9b97f4dede7b45facd21b4cd9d6cefad3f3bec4fd0fb2ff97edaecc726ed37aa7b61dc1f51fa51f97ea0e36dbced8f699d97fccf623753d3bcddf3bec56de7749d7dfb0e83dafed0b659b (by decide +kernel)))))
    (s 74 (s 99 (k 7 11 0x477533f079e7afdabbb0ffc2facf6ab711b95fc7e35ed8fde7f3bd33fa8e59dc1ee93711d7fd11d91fc1ee7b693d83fc1f5473ff61f41e55dc8ed33afff69dd2762baf7b88ea6e35fa5e87db6edffb17f9debff6cb715b8eecffe57abfb91ecee95c77b88da975271afd574ff683b4bb2ddc1ede7725b (by decide +kernel))
    (s 95 (k 8 11 0x5d7653f1d883b1df8ad977e57b5df55e9e6e23707d59ea5e8edbf6da7b89f8ffadfcbbe99a7fb2fda3ecffe83715b89ed068edc8642db76ebbb75f94fcd75e7b21b42dcff62ff75f9fe9dfe27f75f90db6f61ff17a6b6fdb87eccebaed4fdf7b2fbabda2f56feabd89f95ed17ab7f34d93ee5fb5dfaee956aadcaee23749b90ec4fd33b13f84fcbee53b07b89ebf6d57b21d7dd93fd57b13f6dd57b89ecffe674aee2373db21eabf5ef15ee0fb11d8ad9d6c87b21d36cabf57cb7d87fb6ff3f657b2adbdf5fbaa391768bd7df90ee43aabf57d13d79e9e6e2baabf7bda8ecaf68bd5bfa668ae9df54b6cf947675b5bea966de95eea7ea5d89fc7f60f741b59ec76cff747b3aea8e47ca5f3ae9ff5e7e5db43da5edf7a6dd8bda67cd3afbf43d91762bb13f2bdaaedb3725b (by decide +kernel))
    (k 6 8 0xa1d46fa8fe37afff55ea3692fc1ed33707d94ec1fe7b70fd8bec1ee4b71bf45ec47517e63b34ec7649dbeee43addf8bfc4f613669d3bfd275136b3da0fcbe9edbfeda76b7b (by decide +kernel))))
    (s 80 (s 66 (k 7 12 0x41f547e77d89ed27d136d3b95e937e0ff45a13f13d96dc8f62741e9ffcae88dc4f53fea3d53c77a5743f4db723b89ebdeb0fc3f6274aee2b6fbda4ea6fe5743ed9f6a3d91ea2f50f526d17b0ff9fddfee7fb49f7edc1ee4b6c3b67ea27613b07d88dd16d9fac3d84fc1ee6b64db61ec1f4bf735f3ed92750326f65743fdb71ff623efbb67da2f69faabb61ecbe95dc5e8ada2f48bf13d79d2fb45ea7edfbb2fd7efcaeebfb0fa93f35b61dc1ee4b6bfb (by decide +kernel))
    (s 58 (k 7 12 0x87d44ea1fcefa97b61d97764b1be43eafee2ba9bda4ecd6e0f735d83fa4e53d1bd53ebeed2f73fb61faee7ed99ee8bb09f8ac5fd89d75d84fd26cbb707d8acfdb87ed2fdb74af69348e87fca760f735b92d97f537b25f67dc4f657f17d92dc56d77707d83ec96cbba89f95dc9759f6bfb51db6f513b13b83d35d7dfa2767f6cf9f7b07ba4dcff5f7b1bd83dcd6e7b677d5fd17a2be93d67dc6f5f741ee4b6b7b (by decide +kernel))
    (k 8 11 0x5ded574bbe9db5fec3f6c35875f774dd61fc1ed4767db47eaefcdfa5d97f21f5772fe87e8f760f687d96d85b36cc3b51d9f6e0fa67d67e9b647daeecdbaa3f61da36e27b0f977eb3d95e95fe0f6c3f3fe9775876f3b97ea1f4d3749d87fcaf60f6c3b51d9f6d9fadd9bbacfa6f68ff6eeace51daefe0faa3f61da36c6b725b2eecbf657ea3f5dfc4f4dbeb7bb0dcaf587e5df95ed37e67b0f8bb645b89eafe79fc7761fb139876a3b5febcfe7f7178fb755b5dec4f5272dee27a8ff46daff5e7e7db4fe9f7d47abbf46dc5ee5fabf9e7f61d1af91661fa8ecfbf2fd5dfbcf547ec3b46dcaee4b715b (by decide +kernel))))
    (s 68 (k 7 11 0x23f4abf2dd52daffcdbab7b79eaffd6f28f58f16fd5f116cbb6dbd7dd3fd8afc2669dadf60faabf52c57b45ed0762bf4f957721d52d916c73b1dda0ec56e9f116d3f6bfb83eb1ed0b735d47f957d8fb13d2efb1e3bec465fda8ee27b3fa23afbf83d45b7dec1e9adadeceb73db (by decide +kernel))
    (s 62 (s 146 (s 97 (k 8 12 0x25f4d3f29d6cdcef4eb761d89ecd69aeceeb0da5ee93b07f4dd8d6cebb3ff4bfbf767ff13f88cb3b90ed2f67f715b99e91fe0f711d89d13d3ffd36d7fb13f9fec46d67733d9fc35d2adc1ee23b2dda0eb66e234fee43456cbb6f3b95eb4f657f2192fb07fa9db67e93af3d23dc46d7fa5b94fa97ba4faff52f586cd3645b96ed874d3456ceb697d8aec4e96d9ff4ffa9bb8aecb6e0fb49b3bda6f52f366c6b6a3b9aeb1ebed23a0fe77d8aeaaf67f66db67d49d9afcff50f707bbfdc4f537b57f51d0fba5dc3f59ff9dda0fc56ebfb49fb6ec56a0dc1edfb685b (by decide +kernel))
    (s 99 (k 6 9 0x2374efea5d97fa7e42dcef54bab3a5bedba2f6fdb3becef64369fd5ffc868bdbfee47a859b347e87daaf6472cfd0ba6bd95cd9b41eceede7707b (by decide +kernel))
    (s 93 (k 7 9 0x167ad9d52da9770b73bd8ad91f4ff33fd234475b31de43dbef697f2df88c8db51dcb74ffb3bb1af96634fcbf6f31d74d3f57d87dd86db3699ba4ec5f62fb47f96d96ec8ba35a43b57a6fa8df9ddc6ec6bb49f40d9a6e5fa8d86be4fd2ad9ded0facf9b368fb (by decide +kernel))
    (k 8 15 0x6debdf5336ffd83c5bf51dc4f69bf4dd90fc5f6a36d9ba0ec7fdb3217677f1f873f3dd18d846ef3741d96d0fd83d51f6cdc4f62f366a8fc7f653791b42ecefe3f366bcd906caba85f95ec3e51c57d3fd47f41e9aed0b6b3d43c77b1cd9d74eba3fb22e95612da1f4bb675d51fa7fce7631b67ea3e69e95ed1fa97b79eb4e2bc6bb34db6f52ff13f8bd11933af3d20dcffe3f789ba5ecefc53b3ff8fdde6d67afbd4fdacf67f6d3d8bdb66ec3697d3aca58eba97f4be976de7711d6cc9ff67e9d6d2fa9f94b6a3b34eb4f623657d2ad9df54b68fba9ed074af639d45e916e8fa6b8d3687b7deb3fdefa57b4fd9ff5a751fe5fa6bb52da16e936bfb (by decide +kernel)))))
    (k 4 7 0x83eb1fd47a9fd8afc575ff6f3b89ec1ed7f735d51cbbb (by decide +kernel)))
    (k 8 13 0x93d96d1dac3efbd8bfc3f63b699a6b635d5be9a6e57a77b8eea4eec3f15b8fed9669ea0fd27eb7f49ec874ef77ffa4ec5ed1f655b20ebee96f96fcd3116e5fa9f9fff1f8b7f65d9dd61f47eadfe93669b90eace2eea8f437761d4cda1ecef635b92d95762b276c93b75f57ed86e2be99d47cc7f87ecffe2f14fcb7a878ef6a3977725b46d9074f3f2df40ec4fe9bf21b2aea37c9ba57d26c3db2ac77f40dcb76434a6bce8a6cf3725b52d9df6a7a57f52ea6610fcbee3b1bf4d7b7188b70fd90d2da1315ee93717d89d25d87fb6ec6b713d69d2bd89fa8ee0f28f547a77b4dc9bd51c6bb83e9fede7641b89ed0e69ecbee0f4576430d7e57b138ef6f3b2cdafed47b4fd9dca3f7fd0fa4b70798f685b (by decide +kernel)))))))
    (s 110 (s 93 (s 91 (k 8 13 0x83ee0692fc974f3669d47f9c6e1bb1daebed9d8bfcbfc6bf61b8becbfd0fa49b2ec55f9ada8760fa49bbafa874bbf17d9bc55d34d35bb2ec5ff1b4bec6b761b8ad9af6afb3ba8f71dac3a87da4dc57f1bb81b1af9a6e93a69d1bed26c6b65994f41f677e83b2adc96d1b70fd83d61d38d3bd47f9dfd27516cab655d2ed35d46fcbeacfcd76b31a6c6b761fa2ecbfdf7b1db38dc56d1ba8dd69ea3ee93a8ff2cc55b1eea87da7aa786b749d2ade06cd366bd47eb4ea3d8d748b106d1fa77f49c55ba2db67627e93d7ddc3e9dea4e2adc76e4b66db3ce9c68ce9a749373bd2afc96d1b6a5b2eebefd43e83d57d977627e5dd87f9776cb1a745f713bb0dcf6cbba69d38dcef67ff13b41ea2fce343ece3a71d52dbef527f61d87d976ce3afbd2ed86ee5f677b89e9df54772fd31da4f667b3b91b733d9dd2fb8add3f61b506e0f695b (by decide +kernel))
    (s 81 (k 7 12 0x49ea57d27a71f52d91751fa77faee9c7d27695b91ec3652dd06db3a87d6cf926e6baa1f8af9f752b65db46dcd7647ea1d95dc8f5ef70f9b72375d7f15f28e9dfca3a77f20d1da131c6d2b693b3be9f7c931e750fa7dba6da4f4e36a5b97daaf5f7f2bd83dcd75b7237d9fa8f9576a1b9de9c7cafeab8ef71bb43ea874ef2aec83a8f903e93b67ea1fd571f6e57a81f33fa4763769391b677d3efa4f4f3713da5ec6e83ddd6e47b4fa0fe67f49e9e6e8b713da0fbe74e372bd3cdcb6d4b725b (by decide +kernel))
    (k 8 12 0x96ea0f50f741d55dbe758faf9f9ddc3fe2fa7fb6cecee91ca5d41dcbee2faf9fa0cd9d96d2fb7dda4ee57a95f97ebe69ad25d7cfd5ed436f9d43ecbedb368bd99fc8e99eaae49dceed9f72dd43fbef62f33ee33a81f22fbaf4d3b7fb8bc55b49dc5f68be919f3efbd22fc76d576fbd67faff4ef44fe3b2aecfb671d34fa4fd3b713d7beb6f627586e7faabf87d3db29d8d74b7a9d903156cef713d7bd0fa3368db46eccfcefa95f8bd23b8bea563bea57e836a1d3beabed1b6abb92e9e755ff57fa0c55b46eabfe5fb17b8ad9574a3e51d34dc4f647507cd3b09a2b65db4ada4ee0f6a1d40fc6755f28646d9cf4fba81ba1e94fce7236d9f677d3efd07ca7a95d3bdc76cefb338db36646daaee3768fb (by decide +kernel))))
    (s 95 (s 121 (s 66 (k 8 13 0x21ba9fd2ad2fd52dc66e5fb15b97ecb765771dba4ec7e35fd1e99fb4f5d74dee43aa3f96dadee93b2df7fec1e95ec87ea353686d9a765bf95b52dd5f603b21b97ed376a34aee1b74bd9fd51a03b41b8edd37643a7fb176879a7ab7b96ddd6e27b17af3b01f8edc869becce57ed2ee5fb57f95dc36e8b73fd96f91697cabd7bfc76d13acf8abf49d2bfa06d3f715b24d9af62f5a7cfba81d4fdc87547741b7becb6cafaabf4ccafb99ec5e97d0dfb1ed1683dbdf5ff749b92dbaf4e3a638d3296d3321e41eda759f1a7ecb747b1ae9de3cea8edef1aeda7af78d7acff1ffa8ed0373bb (by decide +kernel))
    (k 8 11 0xcfd55e90748be9fb95ea96d47715d4ceceed33b25b3ef91765ff17d3efa67e5ba71b8eda96cbba81d92db3e4aea074fb695d2edcd74e3681d4bd25b51d96ee3f695d5bd21db4ed2699dc96cffaa5f5bcffd83d25b96da6f53bf0dd83cebb36ea6fd073ded4ba998f3a8394be6bb4deb3ed2f73bb34da7f4fbb15b4acb79d7b33d7bfaaee4b67dd4fea7f4fb655b92ea96d6fa878bbe95ba4dc07603aa3d2ddd2ee27aa3957713d51ed2e99cffb95dcb6d47ab7f3eea564cdc0761b477cd3296e77677b3be9a751f70dd2bf9f7cbba89b55da574afe7f9336afb (by decide +kernel)))
    (s 131 (k 6 9 0x97ed0767fed9b34ea8e9ddadfd5fb25d2bfa17e836abb97ea8f68f67df92fc5693ecbe8aec96a3da16d0bb27a7b21754771fb4fda7f65715f53f4afd4769fd39ed07e2f4b762b4aed0b685d44fabed57713b (by decide +kernel))
    (s 146 (k 8 12 0x7feb6e75cafd87cdbf7be95fd57713b3bed874d3717d87cafd6cd13bb0fc7f61fed9d89d9c6dffa77d96dabe8cd9f6dffa9bd75e95ee5f6ffd4fdc4f6a3f13d87ebfea8dc66da7a6bf9de9f6ec371dbb0ec3f6271af633635b34da16c7ba859efb13f63ebfeeeb71fd42c81d8cd8f74ffa35b8cc69b3be8d7c9b1c6f236ffd69fc3f5b7679b52da66d17b27d8fdc4fcd3a53f35d47d47e9b7e8bb1d90b6d9b89dc36e77a6ba6bb33b7fdc7763fedbf3bed27d17a69f8ecd9b75dc3ed6f71fd20d13d7fd0f90b641d86fa17e3b6f9d7ffa67cd7aebf89c9fb55c7db75ecaf5ff70fa3fa818ff44ed4b6a3b (by decide +kernel))
    (k 7 9 0x157507a69f9dfbff65b6a5b34ec5e7fc57d90ea8f64f6ebb87dc8768bb33b2bc55f34ecefe8f713b42dc7f627f17d34ed1f50b713b84dd074b7e69d4efa2ee67b17f89dbfee77aa3917f35da9fcee75dc3ee87715d42fc3fe6bb139a7713d87cebb6de8e76573aee13af9d9acffb69da66e77b3bd8fda1761feb7f75dc3765744ed4772fb (by decide +kernel)))))
    (s 99 (k 8 13 0x257a93f4fd3bd8cecefe3f6ffb8feca69dd15f7bea57657f53f49dc3edb76a5d4dfbffe1fb17927edbb8cec7e84cebb4cda374efad9ac3e7195fb19b3eda6f5f73dfd0f51f633e81d6cc9bf14d9668edcb763f14f4ef466a3dbdf5b367db42dbdf567e63d40e9c6d376a5b9decae8acfba77b2ba5bf1fd8edc567fda4f693f1fa1f6a3b9dec567bfa7f537a9fa2b6fbb75eb6e8bdc3e47dc96d3fb4df3be9c6d4bb5df4fea06d47685d2dc57da0f9c6d2b699d37c5bd7bea0ee47aa3b4fda5748be85f38c45d42fa174e3689b55dbeed0ba93f4fed7f677e93b8aec67d0be93f35dcbed13a85f4ffd5f513b2bb49d9e6cafaabf38ecafd1bb15b49da56dd7707b (by decide +kernel))
    (s 91 (s 105 (k 8 13 0x27ba95f90d1bf4fed2fe9bf4dd93da8f52bb3ba4371bb86dcbf62ff09b51e977513257e4373bd57d33d43c95a2f759d51fa57683f21b8fdc36de7649da3ebaee2f217d3ba8992b695d42c89f84dabf50ba898c7a77baddd7f62f22762f4fed5768fd9fd25f45dbe6d07b41da6d17ae7b3bb3bdd07677b41f97dc0750bf4db44dc36e2769dd8fecdf63bf139f366dd9adc97637b35f92c8db2bea0e59c85b4ac41b9edc6f4d7e85f8aec9628e91642da8f5b3296d0766bd9ec8fb8cdc5764b1b7e3ba39f28c85b8fea56e13a85f43e9afd2b699b8cea1769b725917677ba6e9574efa95b2edc074e3715d8cd179f3216d136ffb45ea8635c53f49ecd67ffc6e89d3db8debffd5f2bf4bbe8fb35fc5f527677b2eec87eebe77d3be976e6b68591ba55f75e957d0b745b42ea96d136fbb (by decide +kernel))
    (k 7 12 0x117b43f9ffccf6136a5d42d2fa4b43ee7fa8bd93da2f67ff33a1b68bd9decd7d476ffba9ed2f683735f83dbcee43b21d3fc89f8bd0990ba73f87db6ed17b3dd90c63b42e9ced5770fd90f9dfdb7b21a3371dd9afa3764bf3fdb2fa16cbba95b87dcf6d6773dd86ea26e3be85d84da575b3b21d42da26d4b6a3b8ddaaf52ba77f44eabed3bb178b72574ff6afa1f693b4aec5760ff1bd47d976e0fa95f90d0db2ee98f67b3e642da26d176fbb (by decide +kernel)))
    (k 7 12 0x1efb3dd4dd2b9b743edefb23f7ffc77517237503ea1b8fd0fb51dc97697f3bda6fc7690dc9763bf3db87f9776afb3fb7fdcdf63bf2dd7fdcaf62b751d8efd0686dbded2bb23d9ffa17e53b1d92b70ff9edc3f5b772dd94ea37e3b43ec9baa5a1b6f7b4cdc8f657a5bf7fda97543a8591b685d8edc3ed4771bb8dea4f69fb1d91b72bb8dea1f4ef1fe91fa4f65bb1db9bdbdee93b2ba47e5b9476ffb91ec7e8cecfe91ea97e4371bb80da17657b59b8feabfe77b1d94bf1bb91e9dfe574fee436f7a1b6f3b (by decide +kernel))))))
    (s 134 (s 74 (k 6 10 0x11bd4cfc476374af533f3df83d9beceba55d88faaee5fb79f3eec9760f3aed57b0fa4bf2fa27761b4cdafed0faaba1fb079276c7b3aeaafd2723651fa4f623aabb2cea36d1f66dd55d35d2ad9c74db1f6d336bbb (by decide +kernel))
    (s 62 (k 8 12 0x177abbd4cfc46d03abfd47dcf7533707b5dea1fcbb0e750331e4ffa3ee5fabbf63ea0eec3abfb4cdc3f6c3ebff59ed87d7fe99f67da07547ec3b63ebaf51fe43d51dafed3f635b92dcaf52330fd8facfd83d51977699b89ecafc4bec7d1ffe47ea3b118d3096e4b6cfd4fcfbd89d25a57b07b61dc1f58f6bba8b6a3b3ada0f57fe9ff75eaee67da3fd17a9799fa81b61fb1f53f68da9bb59987f1bf12da7f57febb9f3a49d40d9a661d9d6d47715b75eace88ebafe4bafbb4fd9274730a675e93fd47b2bb08da66d7fefbd83ebefd336c7b31eaff50f66f873f11d8dd078df20e9deb3e89c63a23b51b31e966a6dc96eb3b4d8df20e8ad9a6d87685b (by decide +kernel))
    (s 68 (k 7 11 0x14756fe87d88fadfd1b655f63ec1f63b24669ed5e8ecbfb88eb1ed47745d48d13d8eec6ee27aeba8b711b5bd9d6e23a91d5bea47e8b711f3adb1f627abfb88faafd8fa93b3aebdf633e91f37ecf6e37745da6ed96ed3446e57b1ba93b15b5fea8ea2dc1ed87781d9ac758abe8bd97fc1e75d45b51eb0e48dadeca3685b (by decide +kernel))
    (k 8 14 0x90ecbf58768bd47cb7b2afcaf5efa87a3bf1bb75eb9f4af1dfda7719d83c69b5bda1f6db56695edd7e37f2bd92dacf66facfb9fec46e5f566e3b713d7dd0790ff45b2de94629f96f4df2cecb7a9bb20e9ae9dfa0ecd36d3dbbec3e28dc3f49fe5bb95eaced37a51f37ca7b40db0ed87a83927efbd88fb0f60f669b63da16e0fa2dd5ddc1f45bec7b61eb1e8acb7d69da0eceb745d3af9a768ba8db2afd175071d6d6f6d3d92f9a7cabf11d2afa36d1f687d90c87da8dc77e9bb19923651f89eb3e28ed376c31b6d23669b83d13d7bca7afff23d8eeb3eecb711b83ec4f627a8ff75db4ee7baebf67dadee47b11f61ec1ed8f6ebd97d45d83db3f4d3e55fa8ec76e0fb45b88dafed0b659b (by decide +kernel)))))
    (s 146 (s 74 (k 7 13 0x111d4cea6fe5743ee57a71da5dcf683da86a0ec3fd57699d43fb3e4ce957cbfa71f3af86f4b3e8fb2dfa0e34da9649da4767bf6dd7dfc3e95d9de55daeecfba5da0fa69b7eea8e51e9c7cd3675b83ec3e43d4bd87d2bf8bda1f4e370fd95fa1e5decafda745ecfb707d43e9c6e2fa21b2ada66d0ba71933e55f55dafec8ba55f2bec4761f506d23693a0fb2ff3ec99b2bea3f683707d79fcbed4b6c7b (by decide +kernel))
    (s 62 (s 97 (k 8 12 0x4bb2bd40d9a631ea1e2ed9a74b34ffec3b299f3675d48ddfed17af7f89cf9f4bea2e95d91ee5fabfd39d9774e73eed7fb2fa1f6f9d43f977e2773fdb0fa0689ebe6d7fb07f87d49f94d9c6dfb687d89ebf6e57b2fd90d91ee77b21d88d9d64decae36ea5f67765b89f681b29ec8750f669b38da7f51733e45ec1ed43ab3b95e91fe0fb3fb7ed2dd3fd3ff89da5ecbb6f3b5fec4ea0ed27d7fa83a23e83d5fd41b5fea0e34dcfed07af7f89d079f377fb7deb3f543b3ff43dc3edf7af3ba5dc4f6c3f49a27af9ba3eceeb0f9a6d4ba9fd34d96f4df176e836fdb42dc1f6a71d7623af3b8aec8e7dda5f4ebabfb83dcaee23a47d7bdaff62769fd21ea6e5fdc1edf3715d7cc97d7cc45b1fe8e75e76a5b7ced2ee436a3b (by decide +kernel))
    (k 7 11 0xa3d43e9bedf3aa3f43ca1b75e9d75ef26e39cfbb51ec3f567721d69c87ba3ebe7df7ed3f8bda66e2baa3da5d3fa0f6ebf51ecafe5f28f4ebe859a7a9bb1fd9de7dda7ed7f6fdd47d07d51dbf75471d6e7fa87b87ecaf59fe75f34db3f50f2ffe47a6fb97dc764cdc4f50f4864cfa0f5476a5b5ddaff5f7f17f7cfc1f4af6f3d4dc47f79ea1e2dda1f52f687d59faee37da96cd7af3f51ea5e8cec5e69dc6760f63ed5f3eed3f6c7b (by decide +kernel)))
    (s 80 (k 7 10 0x20fa81f89eb4fdf3eb7b87ec4e61fd3f4bbf69b69ea1fd6fac38bb6f9b48d8e761fb51b87ebf761f30ed03713d7cdc76ea3ab7d22dc77d3b6bfd33fbf7c87a93f5dfc1f62730ed476b78bbacfd1cdc1f66b5a6e2ba4fd4bd9b694dc4f5f36c3f5bec1e49fadf6276a3977691ba2ec3f6a3697d7efdd6e57b13fa2f976e3b675b (by decide +kernel))
    (k 8 13 0x7ce94661e9a6d87af9d69dc76e0fa87d51cfdb37ea1e51cbbb2aea5f5236c7b4ddb0f50f25f51721e2edd3e8bec4e5bc83d4cd07b83ee06cab6ebd67fade97d07d61dbaf60fe9fb51ea5e7dea2ec9fe7fd95da2f48726e69de56cd3775d89ed16ea3476d7f71dd51e9be34dc8754716fdefb0f957651d67e9462ddc8f4df6a7b35ec3fd57e6f967713d36eace7cd079ef683b61dc3f6331d74ef6b3d61d07b5bdaaf53f1067bf9ae43c55f3aea46d8f72fd28fc1f503675d88fd5f50f146ceba57903655b87ed47e3b707d83eaded3f3af5f713fe5733ecd36bfb42dadf503a5d987699d83ea06d17a99f69d94fd0ba8faaf6bfb61eb0f5f773fd95cc3f83de06cabf21d69cb7f42ec3f627217d4f6f7d90c9bb61da075a7a8fb3fe9d6d3facfaafe41d29da16d7f669b61eade3afd57e532ff483546e3b69db (by decide +kernel)))))
    (s 140 (s 62 (k 7 10 0x7eec4e83eb0fce3f3fb88eb1e9fe9674b3b3db34db0ed0b74dd97ee57e7f721aebaf3fcafdd768f246aadcbf5e7aa7d51db0ed8fafff83c9fba6da06d47ac3f59d75daafb0f5e7f0fa9b72bb7eea3e9fdca6e2b72bda6ec86dfb537693f13a9bb21b51dd3769bb11b42db0fd37a8391b28fd77641d2fea06e93f3798f6a5b (by decide +kernel))
    (k 8 13 0xa6ea97cbb47749be45d08da16de7b07947ac7aab6a5f46e9d62edc1f507b21b41e8d6d4bf4db63ea97dfb735db2ed3652f8d6d23ac7d51fa96e9be91d5bfcd6c9b691d5bfc1f6ebec3b9eda16ca3749d52fc1fd07aa3f41e8d6d4bf4db63ebf6d03691d48ee069ffcf6d0bf13d9ffd57e9bb61d96ddd6f23296e236cfd61fbcfd6fa91987ab7b03b4da9328fe1fab7b26dcd6e93b07d5bd3fb5deadf58720ed0fa69f8ecbfb12dd56ceb775d83d49a37b35b88e906b6ea06cabebfd9aeb0ee6bb5796f669b1adb1f66bac3b5bc4db42d9c6e27a75f9eea17c8b6b7d61c5db61eaee38f9d7e53691f7eed57cebf23d26fcd7e7b216e3b6a1b (by decide +kernel)))
    (s 158 (k 8 12 0x11bd90faff56f43e59ec6fe7faf996f713b8eda17d6fb3591be55f8eedb756f487e3b506c9bb37a273e6e2351763b47768371dd7cd9f763b55f5a7516cb3a91b88d916e27b11f5ffc4f637f1dfbdedd7e8b5ff703721db2d41b88db0ee37b13f90f95749f28e88dadeca3685b44dc6f5431be87fc3f623f2bb4ce9bfe0f711d89c73d49f9a7c87b11db0dc476cb71bd9ad976d1f677d34c93f83e9f7d1b6a3b90ec876f36ffd87cabd17fc4ee0f586d336bbb99ebefe23f079575e7657af9d89dc47e57b2df83dd86d336bfb7debf7d13ab3f49faae95fc3fdf7446e1fb23a47ab3b49fc1ed8f695b (by decide +kernel))
    (k 8 11 0x9febe651e8e6df3a81b8afc1f4e3e95b96ed1762b6a3d41d07fa6dc3f67fb3fd7cd2db5dea7f587f2bb94dc1ece3713d55ec4fd7f713d83cbbb7ed9d6c43a4df8afa17d47ab78ebe8585b759f8aec1f4e3f35d1cecb6dfb6b7d94ec1edfb4a760ff55b16d9d6e2bb2190b745b38e9c7653707f5deca7dfb713d94d55b42c81d94cc3f5dea1f54733ed17b59f42fa8e61dc1ed47affd89db0fde7715b3edc4f5f7afbd8bdb1fde7735d8ac5df8ae9d7d1b1f6e1fb29f46eb1fe9fa67f5ddc56d4b6fdb52ebef70b3f6d9fa71faadb3f6f7b55ab36b3d63fa8f5776a5b96da97577f2bd67da2754bf41ba5e96663c8db8adc1ed2b749b (by decide +kernel))))))))))
    (s 82 (s 112 (s 93 (s 76 (k 7 11 0x93d86fc9761b13698ec87e4bf0d927671b92ed0fd27e7db45e9b7cdbb4bd4dc81b8bdb9650da4f61b4cf503b25b86d25d26dcef6bbb31a2f693b38db97503abff89d17b50dd96d03abfd86db1f49b49686c71b3ec83d45c83d32ea2edb7719d72da86e5f693d49ec36e1fa4da4b43692e9b7cdbabff59da4ece36d9d37e95e36fa4ed27b19b86c7db3fec5fdb7f118dbeffd92ec6697fb6ee63b19a2345ed036e594367bb (by decide +kernel))
    (k 7 12 0x41751be91943b2bf45d9c758f71bd91d19f7bdcff5eff0da27749d3dcd9f40fca74e3725f95ec4fe4bb17f89f9eecf7adbf94da86dfb725d8cec46d03f11d49c57d97c77b3cd927473b25b94fa37493e7bd14d2db2dfc3f503a9b853677b36e9efd27719b88e9b7527785d2bf9163bd9e6ce3693d1cce5d49c49b38f937493e6bd3dc39f3bdc675b3681b97ea3690eb76d1badba4b693d88d0db3cd9f6d4768bd36e9df55f467e436dba4ba77f3cfc36ccb691d41ea6ecefe71b41e9e7e33b19d8bd0ff41db6ed436b7b (by decide +kernel)))
    (s 95 (s 75 (k 7 11 0xc7d87eb6ed031df4e3ea19e7ac7f87ec4e6dd926e53685dbae8a6cefa7db9dec4fdf7397d8f36e38db6f543719b67ea175b7e75b51e92ecd7a63d51fbeecd7af3f6dd916de7adbf51ebcfcc7a85b7dda7ece3a959f7e95d72fc3689d9c74cb25686d3bd63dbcee5faf3f6dd9eecf36dbd38ebcfe27b05f89ecbedb76f3d3beb6e79f996cfb436cf7699b (by decide +kernel))
    (s 87 (k 6 10 0x4375fb24f61f6dbf4ae987cf3e89913ac7f9deacee1bb4bf49fc1f6b7717b4cea2659fb6e41ea27d0371fb3ddc97513b0db40e9efe3f72fb79da27547a77b3decbf4f7b17b69da8e40da8f4f3e9992b6fbb (by decide +kernel))
    (s 81 (s 68 (k 7 12 0x97ec67e57af3f7dd2bd93ebde3ddc4ecbfa67ae31efccfa3db63eace3df986c9b65fd3ac9ff8ce9174f3661887af7aaf67bb2ddc46d03af3fb6ecc6dbb1ef4cff11d7bd986cafa79b3bd9e7623a79fb8d95fcf717f4c3ef3d2ffc4e24da7ed27771d8cf917e93b2193f6fbd89d0f8f3f0db97ecb697ed27e1b70dd97fcc6dcb685b (by decide +kernel))
    (k 8 12 0x37753fb21a4b677d2dea3fcdbb25f49d926e5368fd3bfb4f53f4bf5f7eb7f4fce5b42d9df5271b7c5368fd2dfb9753f216cf7b29daec9fb49d926e33677d94f98753fa49b88fbdf5cba57d4fc49b38da16e33681b69eaaf62776dd89fb4eb2da0750b1de97db1f503f0da43b0d8fb677d36f9c6d27a95b3dda66e43ac793fb33d95f9dede7e77d89dc36d27afff92ebcecafa858dba93b4fda4f5f7e85d89db96ce367fd2bcfbd31fce74b7739d3ddbef4af693b94ede620fc4f64b1c6e23695b67e92e35ea5622dbef4d727ecfb679b (by decide +kernel)))
    (k 8 14 0x2df5efafbacbe57b44ed06de7b1ff4aecefe276fdd9fea8752754edf7681d79dc5ecf7671d38e8e6e33f2bd2dec36d13649d44ce5b86ea7f6234e624da6640da16e33aa1f88c85d79ec46ccb45f543681b3de9ff5436f3d7ed17f49da56e27b25913b21d88fbee49dbcedf7ab7b44ea87e1ba65f50c89f88d9875e7e93b3ddcaf50339689ec36d0b69fb3cd9c74efa99b94ec1fd331eecff52f63ff2fd8fe987cf7699b7ffb4edfba93f92ebf7e871efd1fb2fb8bdb6ed27a79927adb90b69ff49ea674ef68fd22eddfd0f72dd44f96ee57f11f30e92e38fa4ecff689d4ac5bf88fa4e3cda2750b67bb3be9af5b71ee42dcbede76c7b (by decide +kernel)))))
    (s 99 (s 89 (k 7 10 0x147b25d91fc46d2ba93d3bc7bb44e96f4ef6a3b92ea67e2f4afdfb6ffb86ed5f61b256d13a95fa4dd7f67f4ef5ff725b3eece764be99f38dc17d472474f7e89a3fa7bf4cda56e47707b8cea5655cffd7bea27d13a95b2ddbff633a41b35c7fd43da5632da2f52be6fb3dd9c750f28e51ea26d1b6f3b (by decide +kernel))
    (k 8 11 0x11fd88fbf769fa99a4b6ffb38ed27e3f497e1fedbb87ebff61f3df61f1efd33725b92ea5764bf0fb88d9e763faf7f36ec97cf367db3cec3f4af725d9cf9c7d3324ed2b695d7bc95d3cda26e0f723b38e97fd13b07f91ecb7657719b7fda37e1bb65a33af7f8cea37d4f723f7fdcfe3ddbcee2bb2fd86fbf68bda4f52bb25f51dc3eda71974f7e99f92fa2764ba95b51db6fe0fa57d3bfa664adaaee47721d3cecbfe1b721d3dea67e1b68fb7eec57e0f29f6435268cdcff51b48fe5f436d13715d91ec46e4bf63d3be9e633c8f8b7707b3cea6686da56de76afb (by decide +kernel)))
    (k 8 13 0x2774e3f1bd7fc8bf4afbde7bed96d3368dda0d23f41f9c760fb4bf4dc89b2dda8eccfb19d8ce916e33b25a53753ba0c85d57d0df8cd25a5f70ff86ea8fd47b0fb9dfbfe51ec6764b4a6e1fea3d7fdacf663b19913ea3b22dd4ee4bb0dd83da2764b43ee83719d87fa8fe5f71bb6deccfcffa79f45f91761b5c7643679f4ada0fd5f6fbb42e9c7d0faa1b24ec5fd07ee5a73aab92b679b7fec7fce3ea1943a71ac3653b89e9b7673aaff7eea86d33256e2f699d92d11d3cfb76e43711d86d996d0ba87d50da2e42e9c7d4327edf7f21d47c71d50ec5ed3f721d50cb3b7fda0f4f3e9ff4fea17ce3efbb86dc66d5fb13d98e9e7d473eee63b1bb8bd93750b117e33b21b88ea1686da2ec9baa19ff2cedf7aaff4ada26da76b7b (by decide +kernel)))))
    (s 108 (s 99 (s 74 (k 7 11 0x253b07f83ece7547e8df4dcfbb88dbef62b3cfd1bb07b90ec5683ea26ec3789d82fa268bec1fe0be81b9cdcb76ebb2bf83d29b59ec3ee3f4df51be7b93f207d13456dfb749b7fecbf5e7eff9fbf15b49ec9e79f9ef4c3a7994765bf5ddbf74b71be59dc1ee63729da0d2f9fbefdd51da3e93e9ef5e7f179a7691b51ea6f5771eecf36f3d51cf3d3ffa6e59ebce7edd26d03723d4ded96d77b2fb5dec1f5a726e59d9eed33725b (by decide +kernel))
    (k 8 12 0x1f7aa7f7ed3bd4dfc97e43af7d40dbcf4f36a7b3ddc97547721d61c8fb3cea164cc7bd87fc1e8cebffd476bb95726ee23b0ff59da2f503ea3f83fc3e61fa3edbb699d96fc1fda7a6dd7cd2196767bd5dd9ef60bf17d43dbe669ec86d3368bd4dfd2f65f4af5e75d6e0b3f6d1fa8794f3f7d17abb937641b40dc3f527afdf49ea6ee0f6d3d57daee3cdc96e9bb399e7f21f28ec97d77a6db30dd37643ea3fa6ec87d0b679b90ebde3dfa3e8aec575fb13692db7651da06e3367db83ece753fac3f83db0f65f6d3da1d0fa43711b97ed3754774dd7bfa17e73b2d9476a7d3dfd76c8b687d53e9efd1f3dec93b11d6eda8ed036fbd9cf97f54f3ffd4fafbb79dc86e33717d83cf9f83ed2fe5f526ccba4da5f4e7567a7f90b685d34da6679dc86e63689b (by decide +kernel)))
    (s 93 (s 74 (k 7 11 0x257b1b8c3f4fd21dbe74cbb2f9ff186d376cfd9cebfee2baff8c3a818f34aedffb07f98d17b46da376374b74cbe8d8cf681a4ba45f92ed0fe43679b3fdc4f50346f523e61a63681d33e9ff567661b8dea46e4b6fdb51dcb7627b61f7eca1d3feb4edfb4aeea3afdf83d9ff657f2bd83fc3eb0da6ee4b6ffd95d17f95ec4ed37b07b98da66ccbaffd51fb7762372bb40eacfe0f6ddd88fa8e95f99683d43b40e9e646db4e98ec1e40ecaee57b31f00dd2fe2fb0fd95d90edfb67bb (by decide +kernel))
    (k 7 12 0x87ed2f5fbe81f40ec4f56f6a7b8bda07627f218f7f07d51dacee0fa31d34d13daedc86e0fb138d3f07d89c79b7cdcaf687f1996f43fe2fb07b3ddcbf56728edbb6f9d27ec5fecb70591ba8dda1dc8f64bb65f89fd2fe2f719b2de93f62f717d59da074dbab3b82dbf6cf7665d36d13f90e9e6d6f713d8bec1687d25f90d93fe0fb21a4bb21f23da2fe4bb21f7cd9e6d336a1b6eea376736478f7ea1d31d25f6ed13d3dfa8e8cda06e2ff39d87e987d033f7cf7711d82fc8636fc97d33719d83fb3fcff28ed6767db (by decide +kernel)))
    (s 97 (s 89 (k 6 10 0x24bb25d8dc85b92eadee1ff65d27fcffd17e85d3eed27677ea1b7ed93f513a6bb45fadee1f6fdd7eec6ecfbafdf44eadee1f67fb89dc3f537a8bb90ec3f537a8bb50dc96e0b73fd8cea274ff67bb50ecc690ec66d0b6f7b (by decide +kernel))
    (k 8 13 0x293a81a4bb05b82ea3ecc3b49f40c7df8cec475bb689b51dcff653a9bf87da17547467cd3ab7d8dd19b7ffc6761f61fb9fecdea6e9e7e1f679d5bfc3fd07b4df7fdc66ee3689b87eb4f5e7af7a1f26ee4b65fd41d4dfbbfbffd1fb0fb8cd9f6d0ba8fd4ddc6fd37af7d8cdbced436fbd6eea4e44dadf5efa85b50dc97537f4dda4ed3679dc66e4fb25f97ebefdff466d47661d47d9f6d3f721b88ec1e51fb4f56fb0fb90d99767fb11f83c83b89dc1f6abb3bf88dc5762726e8ae8f753b5b6f2366dd51e876dfb106e27b49f40dca753faa3f42c63b3cdc96cfb721d89fce683d13d40ea2e9ddaae88dc4f60f4c6d13685d83fbdf60ff25b83ec97c8fb31b89fbf6d436f9b (by decide +kernel)))
    (k 7 12 0x28f60baa1f42da2f60faa3b90eb77d0b743b4aec1fe1f4afe23b05a93b07b51dc974dbea1d87eb76e43685b4ddcff52bb31a376fdb90ec5f5bbb2bf40da0751341fe93721947719b41ec8659d21d4fcff907ab38cbf13f7cdb76e43b13d59dc5f4dbb61b29fbaf4fff13d3cc7bb32dbe6d43667d75d13f3ded4f65f116e0ba53d8cc83f7fdc86e27b17d98dbe6d17721d75d1fd45ebffe23466e6345ed3f71fd3fecffe3f44ed67689b75ec3f5bbe83d29fbcfd13721b43ed2fcdb49761ff21b8dfaced9f6b7b (by decide +kernel)))))
    (s 110 (s 93 (s 80 (k 6 8 0x3ced0fe1ff29d4aec5ee53b43f7cdc5f623af9ba1f9eee0f72fd41f9e7cf3a77b24ec3f4efe79b41fb6ee1fb119f7b139f3e798ef717d3dfc1ed2b6b7b (by decide +kernel))
    (s 72 (k 6 8 0x117d7cfa0fc93a95b7cea36d2bb43f7cf9df5f3e95a0f671b89eabf5f3a77b7ceb4e86ec66e23683b87e96f4ff6d392b67bb49ebe7d1b44761fa77b88ea0ee336a3b (by decide +kernel))
    (s 64 (k 7 10 0x22fb31f7cfd2687ed3fe47466cf7b49fa6d19f83db575abb0fd51da6ecf7a3dd4eca3b83ec8769bf0fba7fb3f6476d5b8cda6f633497d47f19d8bfc6760f6d5ba4d9deebba67f87ea1fdf3e55b91e9e7e43b21d31dc5fe9fa87b7cdcbf60fb49b8cdb56e47a49d8cd99f5f370dd4dfd5fc53a9bf4ad2bb3cda8ee5faf9da1d86ea1ea3691dc3fcf7711b (by decide +kernel))
    (s 81 (k 7 9 0xc7d89ea56d9fb2bf2dc95f83edd7677e95d9cd96fe1f6c7b88dcbf61fac7b38f9974c743fd8f1f6e0fb0f8afe6799fb0fa0f236e23b5df83c7fb4ada4ed87b23d83c93b43ea6edefb1397fe93f9dec3fd0f719b43ea0fe1fb3bfabc3fd31d2df32da56d6f677b (by decide +kernel))
    (k 8 11 0x44761fa93b5febe7d27ec7b31ec47cffaf9f9cfa4ed2b719d7cf9ff527ec39f3e9bbafecaf65343fe47546d27e95b3bda4f60ff17a93edbd3ffb1f693466c8b69bd63fa2ea1fc3f633721b49ea4f633713d3fd9c7687f6dd91d19b41dc5f49fabf8ff41ed376f9b83e98fe53a57b83e8ff4c7e3fd49dd0ecff729daefa36d9fb07d49da6ed2b6d5b49ea0e3fea36a1fa56cc3a8da0f687d87fc3f527ea798f68b8ffb5dd95fc3fe73b2da0f743b4adc46cf7687d6dc65d83ea0fd374b74ffe65f9cd9a6d176c3d38e8e632c83b3bda0f55fe7bd31fa0e88dabf627b2db32dc3f4d3e3fd9bd0ff88da6ecffa83f8bfc3683d9974c7e65d41dc5f6f7f33d23dc3689d9ded2b6b7b (by decide +kernel))))))
    (s 91 (s 60 (k 7 12 0x3bebcf513e8bb90e9ff517efbb41dc4f52bf13d4afbaedab701d57ed2750b75dd4ac77b87dbef50fabfa27771d3beca6d876f9b75ebcf623689d7dda2f513a95b93ed1e8ec9fb89da274c71de6dfd7752b689d32ece6d1770fb90d99f68b197e77b278efeebf3dec4ed7f70db51da6f50bf0ff3fc89d22dbe757f28fd371ded4fa5fd51f9dfd0b226d3f69db3dec4fd0ba89f7dd9ff62ff13f3dfa874cb1ff5136fbba4ec867dfa2761b6ebb4fdc3755fa99ae36a192b711d86ec7ecffaa7a336899176d3b (by decide +kernel))
    (k 8 14 0x8deb6febbb2d8c3257d3f13688dc47643b2dd7cd986cef6ebd7dcf9a43b0ff86cdbf8dd98f4c31ae45da16df3b11f89fa2fdd7b13f88fa2f627f11f3fd9a6c83a8ba1bf17d7cda16da7655d8fc71f4ffb5751767bd35d0dd27d9bf48fe69d33c41b35c8bb79ec5e4fda16db7af997f44fd17af3b5febe7ce328ecef69db7dea0f5e76779f7b21d79da2ede7a67d87fa8edb7711d27d17f3dfc4fe1ba49f4adb4ed5f6ffd7ce94ed131ffe43af9a27e85d67cdbb3fec1e3bc61f4adabed43745d42ca3f97ea1e51c9db86fbe7567a69d86fbe63bda76d7f6ffd8bfa57d0bb17a331ff62ff119f76a1d57cb3d45d11b89dbe6da7699b (by decide +kernel)))
    (s 95 (s 60 (k 8 14 0x49ea5663ca3f61e9df5e7677d75db5761ff139b76dbd57fa8ea1d9fed27a4bd95fa7ed27b2bd51da8f503697d38e96fcc74afd4769fb79dcaf547e97d87ea8edf36c3b3bec1f65fec7b42e9ee2bea8ed3f6ebb49ec3fd334ef5abf13a67af3b4bd9ef55f6dbb8cdc374c7a9fb31ea5fe1feafd86d13f8cec3ed336dbb9cec37db7f07d51c9fb75dbe760fec3b93dc4752be97f3dea5651da0753f30ee1ba97f86eb1fe2f693d87db6ee4fb0da0f49687c85f4aecbe4fd11b75da6ee77aeb93fb13ba5ecee8ecf99ff717d7ffc6762f24fdf3699b99ea6f6a7e7b8cba93f8fca3b4ac81a1b6f3baeec87d0328f4f727ee27f49d86f9ef4cbe65d3ada264fdbcee236d3b (by decide +kernel))
    (s 68 (k 7 10 0x10fd83e98fdd7721d63c77d61fbe6eebf19d8fecee89dbdecc3a95f90cc79f34b6d4767fd27f9a75036ebd51ec9ed3f6a3d79fbae41ea7f547727b3bda76db7aabd6dd27b79ec4e3bfc66d5f6ffd89cffd4cdcbfd0bb0df79da7f643af9b89f97f4ffe85d4fdbcee236d3b (by decide +kernel))
    (s 64 (k 8 12 0x55d92fb5630fb574e325fd3b6cfd2afa8e6aebce51c9db7bea7651d27b93e95753b466e4bed5a93677b4eea8fd47a7fb41ea77d4749edefaa3f2aebafd2f6f3d4edc66d33af39a771fb86ebcfda7f33d1ec99dbadc4f5e734ed4769bd69c61fa4ec6630fd76cd3b19f7cc55b4bdc46c73a9dd88eb4ec53717d4fcd3a9baf7b8bea7e86ca3d79fbdee9bb75f69d906f2bb3bd92db4f5ef136ea3b998e374dd7bc359e7b3ba9be71b90dacf4efa7593b6d39efaa3b20d8e6e1ba41f69fa8f69bf1f9ef649b79ec376776d3d88dcc669e8a7e93669b8cddd7663b2fda6f9d6defb19fbad8d6e33af7f8cec4669d936d33685b (by decide +kernel))
    (k 7 11 0xe3adb8c7a93f7ffb4fce3aa3f51eacece3b27947e7f8ef713bc8ec6657ea5e92e9fee276dbb7cda174ffb45f8ceb6f633e7db1ae9468ce936ecb751da2da16cffa9dbacdcc749bb19ba2c87d30f9a63ed01d95ee17e3364db42d9a74ffe9dbc8dc36cffa77d51fd1f6631fecc3695b (by decide +kernel)))))
    (s 97 (s 60 (k 8 11 0xd3d38fa1688e917e23b49b31e98f69367db51dc8f65728fd03b1db88ebeed27a89f9dfcef62363fd44f95f50b719d3ec93b51dc3ee4bb239ffe77d2fd9f753f69bd95fa6f66766bfa4ea4ee5f707b63da8f6273efd43a93a33b1b90b657d8ce9f649da8ee1f6dbb4fecff64fa9fb88da7f603f13b89ecff53f446df7657d49ca3f6aecefe4fa43d4ddc46d8f67bd2bea17e23227d4768bb87dc86d2faa3913a9ba1fec7b51e9dee27b07a43b11f87d8b6d2fac791743fe27227527e77947671d89fc1ee5370fd89d13d88dc1e90ebff53f16ecafa89d7fda7e42da7f5ff1ded47663b51ec1fceb6f9b (by decide +kernel))
    (k 8 12 0x22f537277e1fb139b725edb7a97f47e8f7d47677b87ec1e83ed3761ff0da7768fd51fc3fd47b07ba4dc66d2faa39ab50f62741edf3685baeebef61f526cd3ef9a43e85d4bd13b42e9268cfc3f5573e6d47711b88e8e749b486cd3b11a4ba69f38fc86e7373bd88d4df98d2dd38fcef61f721ba6ea17ecbf3bf51ec46e1b719b88ec3fdb741f52fb11b89d9df4e328edf3691b89ebe764fb0fa436db92f6a1b42ea1753fe9db45eb4e83ec37d0bec7f97db4f5a7af3b90d9aed17a9393b43fe3736ed3faf9f9ceb1ece3a93b48e8f68decb693d9dee4fb0fd63f936d1b44f517b07b45ec3ed17b43f24dc6752375db63ec8683ebe6e5b681d63fc3f5a7afbb89d21b7cc3db88d9175b722f61ff21b3aea2fe1ff0db28f98f517e8ff7fe9ded576cfd2fc9fa33a77b2dda16d47689b (by decide +kernel)))
    (k 8 11 0x46ea17523699a1fb2190bb19d4cdbded3b711d8dec462dfc66d1bb1992369bd88e9c6d336a3b6ae9ef51f6959a7af9f75ec67cff436d2b266e5fb11933aa392b6ebd31fa4e87e987df728eda71f6cf36fbd46ec3ee1fa99a5f6ebd83dc1f5d7e8dd69cfbb88da26d2baffd94ec6683dbe7623681b7dec675ff6fbd80fb56e43b43f7dfc46e87b27a4728f52b719d7bdc1ed136f7d6dc9b9efa959a76f7d6ac19ac76ffd44fb6e86ebdee9b697d48c71b4cdaaee1fb0fd8cfbe66adc3f6236ffd91ec3fe23691b2bebffe97a57903f0d90f661d4adc3f647f1fd8efc3e86d25b7bda66d676c7b (by decide +kernel))))))
    (s 80 (k 7 10 0xf9d3ffb6fe37a7ff3dfc97dd76c3923e9bd7bfc6761fef78c3a93d3edc963cdc86e33afbf49ec3edb7661d30eceedf3ef9d7ceb9649da6e7dda576433cee03b27d40eccee33efbb99e9fe8ce9df6cbe43b49dc3edb76bfb4bd9ff6431ef5fbb19d30daaee27afdf23ec67cc3713d31fa674f767fb6ddbf75b7f4fd7bc81f3dd9ffde76bfb4aec4fd2ba77a27a9ff3ddbaecc7a77d30e9dfe1fa7fb31d9ee89db6ed6f6afb (by decide +kernel))
    (s 68 (s 128 (k 7 9 0x3cecefd2730fd17edbd99ec4fd17749f89eb97db730ed67ab7d8fed06db7727aabb3bf8fd0fb5fda76d3bb13d8cfb96d37b43f8cce5f61da2f5b749e4ad17f5bda1756f397633f3bf89fafed676a3b91ec6683e8cfeaf693f45e9e642d19f45ec5ee9370fd55ec8ee3f6c7b (by decide +kernel))
    (s 140 (k 7 13 0x13bd6dc79a77b29b87fb0fdcbab3d4fc5bf42ec3fd67e7fb42ec3f53f22e2dd9aee27679987f17d45eacea4dbe65bdacf667e7fd59fcefe3f43ed7f69db42ebce2ffa0e99e9e74efa7f9cb747b7cecc6e77af3903713b5ffbe74bfaf39ff526e37b3bd94fc3edcbf79d4ecf9b89db0ed67adb83b527e5bb2ddaadbe6d6f6a3b5feb6f5176bfd45d49d51d97f57fa7fb20d926df3adb97f1c66dea2fe6f661b72ed27cfbeabda4ea8ec8babfb26da16de7ac3987b49a1fac3f72d9c6ccbb55f7cf97ecf36c7b (by decide +kernel))
    (k 7 11 0x22fb27d7ed13b5ffc4763f45f4f3f13b5bda8fe0fb2dd45ecb7e0f75dd7ed11b24dc1f4e3b11b55f9e6d8f6dbd3ff917dffaf9d93fc4ed87e8bb89eb6e5bcbf9f3adb8ffabfb7bdb6f587eb79b7b07d72dc9e5fd9ffe67a7f9cbebff7bd906d3b717d32ec56e4fa95d7ccfdb89daffdcba4df8afa175f349e72ea36e276c3b7eeb6ea4ec6e8debfee2f685d8bcf9b5bda8ee5bb1f9efaf7dc8d9967bebee72f936e2b67fd42cbff8bdaff57fb6db5fed26d17ab3f4adc1ed8f731b (by decide +kernel))))
    (s 74 (s 60 (k 8 12 0x9bd94e9c6e23a71faafce6a1fb9f623546d77747d4bcbfb14ea8fdf3a29f5ddaded77b07aa3e71da1c71d5fd9c756f6f9b91ea368bfce6e5b711d91ea4fce3f07b49ec1fd5f6c7d31eabed27ea3d57cfdf2bdbcf62fafbb57ec4ecff6bfb83ea4fe0fac78ff6c7d46dbff687b39db6dbeee2fe5bd31e9f638dc1ed376bbb7de9df4d7e77d3fdabe5dd17b41ec1ee4bb21af715f57711ec8bb0795fe9fb89dadee93693d3bc9b8ffaafb8eec6e46d43fb2ec968ec6dfa8daeedb7b51fa8ec77dfb6bfb8bec866de9c6badabf63befdbaaeb96d6f701b (by decide +kernel))
    (k 7 13 0x2ef4c7ebbd95d9ff57f69bd7ffbf698fa6f57fa61b80da37577afdba4d9a6cffa619fba43f7ee986d776f9b7ce9fe8dec067edaefd5fb398efa6fa0fa83b37ea0e94dc8765311ecafa83f6dec863bdce6cd3747d7dec4e83fcc6df36b7b48d9ff53739fd77f47d63dc1f6a3e61d5df9c6e5b6afd32ea2edfbe7f8ffabfd5dd2db5de9967ed986e43a7ff14ebf7627f078cb6ab927effd83ce7b5dda1f537ab3b8bc71d59d07b63d9b6e636bfd3fe937e3f31ed37a4d927ee7977671d5fe9fedfb186e03699b (by decide +kernel)))
    (s 128 (s 60 (k 7 12 0x17fac7a77b299cbe97d5dcc793f4a6a4d9dee53a45d23dca7587e9fb49dca76434874efb55f8cfb96d07635b4beb0e5dcdbf8feb1ee9bb21b92dce7527ec7f36fc9f5036b7d7efc86d5fabbf40fd0f577e6df40cdbba1eaefdb7a9f96f721b41db6f577b17b73eaefe2fedb9036b7d5dd21b4dd996e3fb41a47b47d3ffbced5f749d21eb6fe93ac7b36db6f69bf19f90dcef4efe93a73b45b72daeee73ae5f90eb968cec86a4d9dee53b49a774a761fa7ff9dd8b6d9f24ed8767db (by decide +kernel))
    (s 76 (k 7 11 0x51ea0f633e43f4dd21f9cec668bfd3f633b39b99da075cb486bcfc8edcf681d32fa0747be7db57d9f75cbefdd32fc664dd21b49daeede7a81d57f997d5736ecfbaa3b43cc7b6decfe5deb9fd8fa77b38d9962ae99626ea4fe1f739b6dec67e4f24f4db25e63c9d8e36f3d63f996e436bbd4bd21d79fc4e8cfc9e57d9964ee9c6d036bfb (by decide +kernel))
    (k 8 13 0x51eaee2aed26e3f2ff5cf665d26c3df5de937cab6afb89eb6eb2fd369dfb6f61f6bff26fa16e37ae5947e9793b2ff53bf49b5fec7ed37abbf73da1642e98fc9ba47b57d8a6e77af39b7f65dc2dcef49bee5b9dec5f6d3b3bba7da5f53b11eeab73fd57fabf49ba7db4bf7da8fb7d917a65acb791b9ddc86e9b655d41fa6e5dfbcf63fa97b5de957d376bfb72ea8feebac3d9dfd36e4367db57eb1fcab196e73697d42d17d4edbf76637218ffa8b8db2ff4ffec7a432ff69b655b26da776ebf1fd8feacede7b75f8bda8fe736f3d89d4df90d9f6e93669b8fe9dfdfbabbf2aeb6fd6f721f94e9c6cd3691b (by decide +kernel))))
    (s 62 (s 146 (k 8 11 0xe7d59c9df73e8e6e9babfd8bfce6d7fabb93b1b6a4d9a6d47aaf987a6db43ea76df369bd7ce9c6e1fb4d8dbb4dd4edd26e33721b4deafe6dcbfd24d39b24ea6f577e6db4deaffd3f276e336a3d57cf9b20d99f503ef9d4edc3f5f3aa3b4bcbff73eaeee3fac7b36dabf673b19f4edbff633ebbb63d21b4cda8f55fb47a27697d57ea4f5e725ec8f6dbb8cea5fe33aa3b4fdbdf633a49f45daeedf3b29f5dea8f47fe93ba4dd275f7edbf4be9b753b6f9b9dda8f5f3f11b61dc1f693f21d61e9c7e0fef9b49ebe683fd26e8b67fd3bfc3f587affb49d9b6d8f679b (by decide +kernel))
    (k 8 14 0x187547b51da6c67d4ed49ba7dc4f547537e476a3d5fd39b1ed917547a47d4ed8f6d0fa478c3629b61eafe38ca3d8aed26e73236c936dbd8ef9de87ebf657daff57fa69b1ccfda7363dd8afd26d17b3bf57c6da93ab3f4edd36f23663d14f9a65dea0fe2716ed47e67947a49b5feb1e72ea6fd7766dba6ed564de9c6a4dabf4ef0e6d7fa69b4ed906d77a3df36c9d977a9d8ef73bf4eeabee9bf21b2fec8ea6ec87d5f6dbd2fd47d89dbef547efbd4bda7ed8fb219f74e6d7f6c7d36fc8672d49d63ed36e47649d63ce5a736bbb63ebef5b7f49b9fec76a4ec56e1f396e77b2993f24f5ff547d57a21fa4dc56e67a9f87b556df3749d8afc4f58fa7f9e7f7dd95ed1e9cdbfee9374db90db0ecf374dd90fbe638ea07627647b41ea8fd5f2cfe736bff38ec3f527f37b6dea9ed8f74dd90fbf7567e6d9cb20673d9b752fe93b40eabed77699b (by decide +kernel)))
    (s 56 (s 146 (k 8 11 0x22fa55f4efc474dbf1dd2ad93f577ebf8efebfd73da76e3366dd46ea0f4ef21ed77663d99eaefd0f697b6deaffe2f276df36f9d3fe91fd0f3de63db1f60fec7d87d27b33655d5dfa7673fa06eabb2df7cde46d2fabff36ec67d77655d63de3690da66d3faf9d1ad9ff4db6b79b7af99f3a6df49db0ed27b19f7dfc3e6df9df61fadbf16fa4ed87697b2ded0f52765bd49c9bf31dbdf68bf85f37ea6ecef6f9d41fbdf61f20fc876dbb5ddaef4b750f5e71dee67adb9e724ee2fb2df49e96fe0fa77b36d96f4ef4b74cbe559276f9b7fec86d376c7b3cdb1f653f21a9fb11d53dd0fd77ef7d88fc9e61dc1f6232efdd72dedf3691b (by decide +kernel))
    (k 7 10 0x8dd63fa5e8ed21d96cbbd41dd27dcb69bd5df996cc7a77f4bfa1e63e917d27687d3bfa4e5dfa0eeafb3397fe97f49eaffd8f69fbaadb6f5cba7ff5fda17587e9bd61ea5ed67b0fb5fda76cc7adbf79cf3d2af95749be85b61da1f5676c7b3bec467cea763bfc464be93f53b605ba7da5f53b487537723b5dda06e77b0ff6dfa5fd7fee5d91ea06dcff5fd31e91ee4724ed77677d6de9874db2fed27a79b23dcc769b48ed8f699b (by decide +kernel)))
    (k 7 10 0x20f547f21d30eacf66fe6bd45fa9ec7b6afb63da6f4ab21f47b1863bdc87537ee7b37eabed776a3d2ac61d2ac77b88cc3b51ec97527e87f92ea8ed47b2195f6c7b4dea6f527791d49fbe6d5fa81b36ec6f55f537dfb6ffd30ea1f47b647b96dc86d77699b40eb6e7cc7f917afbd8bfabe4fdaded873e756f31f62fa81b7cd21a6f2076433e641daeed37679b (by decide +kernel)))))))))))
    (s 80 (s 106 (s 91 (s 87 (k 7 10 0xa1ec87e9fb43f9fdbf68bf9cf4f3aa3ba9ebe6ebba7bb87db6fd2baf9fa5ec6698cf9f51dc1eaee98fd4743edd7645d3dfa474ef685d31d97f477a7bb39d9df5971ff4ef50ecf3a7fd3bd29b51da0e4ad9cf50727ee3770fd75fc5e31e9ee3debaed3f745d8de9dfdbb757d37d378f76ebd3dcfdbb6eca74e76eba53a7bb87db6ee43a63f75ecdf653747b6deaae9ef9de8fdc1f5b7b47b3bec7ed3b695d94fb6fe97acbb8feaaecaf685d4accbf3dea8e75d9bf6bbb0fb6dd9fedf3713b (by decide +kernel))
    (s 81 (k 8 12 0x3ef4f31ef523a79b2edb7767ba79b42dcb7663a9df2efca6e4ba898bb1e6d3bb13ba5ecbfe1f3aecef689d3bf9ce7dea9f62f65fb97fd3f623afba4f71b8c7afbd3ddbae98d17b3fdc7e8feca7513f01b92c9df44eb77e77a298ef719d92c45b3cd9ef5d73768ddc3edb770fd7ce8c7e9f3eee03b01d3cdc57663466e376e5b99ec5fcd3ae5f4ed0fb3fec3e75dc3f5d7e67d87ea76cf7713b41e96fe2344f6634d74b7b21b34dc66e1fb35f4eec86e53735d44dc6ed6770fd9efafe41c77aa3b1babbf2da9f677d48ea0e75e9dec8f6cfd3df9de2ed9a6c83b29d8edb6f5bbeeb88f679b87ebafcf3b13b23fcb74d3a77f4ed976df3695b (by decide +kernel))
    (k 8 10 0x20fadb9f74b752b1963cdbef5b749e6dec3edf369fd44e9e63deca7d2b717b9eec6f6636dbb87e99f68fa79b89dcf7cf7a77d39dd1fe4b687d55d3ff9fec8765b717b98dbe6dd76dbd72eace83eaafd13adbb55eb6e90cb3b39dc6ee27afbd49db0e3dec6fd67693d34ec6fd676b3d61d96edcbb1bd89facee67b13a4b47e6dd9cee1f731d7cd21d4accbb3dec4fe43b13f4ad1bb59da27627a7bb29e94f4b3733f44e9de37ea27cb3713b39dccf62f43e59db6ecff673d87ea4eccfb13b44e9de3bec4fdfb70f9b7713d90ea4ed2b71bd89cfdf4aec1ee53b29d20dcef65365634dc7687dacedd769db (by decide +kernel))))
    (s 95 (s 75 (k 8 13 0x26bb07927f0ff83ec3e7fd96f56741fce3a93a33ef9f38eacee1f707d43ea2fd373fe87cb3b7bec86e67711d92d07f49ec67ce3e8bd67e98ee6f6f9f59d0fb95db0eeefa3f9fba65f49fcbee6bb19a7772fd99d9ef6b746765fa7ba23e43b8cec9672fa769ada4ed1fb33b95db6ed0bb61d99ea16e33661d42d35b8eec5687ccfd9fecff66b693b87fa4f5b74cee3372fd4ce987d3b4d6d87a85b93d9c6d3fb35f4fea56dfb693d43eb6ecff687d99fb6fd376fbb3de9874c7b33f7ddcff4f769fb8feabfe57b3fb59dcd76aff2ff99ec66db76f3b (by decide +kernel))
    (s 87 (k 7 10 0x2cf5fb45fe3fa7b8e7e7bd59dc3ee63adb9470ff5b7aa3a63661b4eebe7e63edbd55d47b8cdc5f4f7eb3a4fa73f3dfb6ecff67fd6dfacf4afa73d3fdb6ecf7731d2bcf9d8fdaaedfb713b3fe9efd2b3f74ff4ffe03f1fa63b3f9fbf13b3dfb6ecffb07f40f9874ff1eed676f3b (by decide +kernel))
    (s 78 (k 8 12 0x45ec3fd87f21d2dec0699da2fd87b0fb55ea4e51dc4ed57aabd49ca3b2ce9a645da4f527a87a1f6abd51dcc74b3e8bb23da2f517aabb1cdbf6defb37f51ebde29e8ee34fa2ee4b65dd44fc06d37729d49f97f4bb2aee2ba93f55ea4e93da4f627f13d93dc86cdfa81a5317f527f65d37db3f633206cb36ffd4ae8f7503731f2ed9ce34dcced176e5d7cd29d72d33b2fec4fe436f7b8ceaafd2746764b33fd87e8bf8ceacf5ff693b34d91f5ef1ce49fa0751767db94eb0f567f19b8edc3ece3669d2cd15a63e93f45ea2f62b687b8bebefe33edbd4aec4edf3689a63e39d1eca3967a67b34dc67513476d0367fb (by decide +kernel))
    (k 8 14 0x21fab3f87eb6ed13a63f8bea27cff6fbb49ecc764f679d3fda56df3acf8e3e7fa6baf9f24c81b3ed9c75034675134c6d0b713d7cface79e90f5f3f13b3edbcf50b731d8ad13d90da0761f717d90cb3a67665d44fc97533b01b2ec93d3ed8f6cfba958c3689d8cfa6642dcd6e1fb2fd9acf9f42ec5edf772fd4ac85a3f44ee4f663b8fe9e631fc4fcf7b47f49ec4fdf3713d90da2ecf3af9f4adc7f61f1efd676fdb2bea163ad1fd95eacfcf7ec38f3a81ba4d936dcba8b9670f7cf3496dcbab3a0369bb45eb9f517b2da4f45ecf76f9d45e9163dfc5edf76b3d3decce8bdbcecff6a3b (by decide +kernel)))))
    (s 97 (k 7 10 0x43ec6764370fd7bcdb94f6cfd8cfbffe37f0fa43e4fd45fa4f557b65b7ee99fe7770fb89daced27b35d38eccee3771bd27ebfecbbb19f87dc86e33a49f9ed07f7eea2f5134cecc3a71f7ec93b87da1ee33b1b9ef49f5ef36ed4f697b7ee9f7523e63b96ea7697fbde6ddc6761fa77a27b0ff31dbe6d576a3b (by decide +kernel))
    (s 89 (k 8 14 0x147d43fc4fe371ffe47af3f83d4bd7cf99646fbf69efc1e2eeb6f66319747bb3db3ff906d1b747d53c41d3fda16e33713b57dc6f63ff1390fe67d73da674c721e8dfbfed47707d2ec85a43a71b8cfbe74d34ef5e74f6df3a95b83f9fecbbb31f49ea263edc6f5e7177527671d2efa1ecc3681d7cea1ed0b6fdb4bd99f677eab8ffa7b91b41f677f49b34dcaf4d3b13a0f729b40ea361fe9a7de7a81b3dc7fb44dcc76371075e7206e63b25d34dc86d03aa3b8cda76e37acbf43f9ff52b70fd2efa37493a65f3fda56d5f707d2cec1fcff719d9ffbffcffb19a1f721b4eda0769748fe3faf3b2decefcffb23b91ecced37b23a376ffb3fecefd03a7ba334a751b72bb94ea37cbbb19b8ddc3ed476cfb (by decide +kernel))
    (k 7 10 0x95d4bec67647f1fa036f7a47adda63a79d98ec66e9b6fdf3ddc4edb7727d9efc66a4e9a7e2bf139ef727d4afd1f4ff467e27707b72dc9f663f15937b11b8cecbfe3f1a7633e79b93ecf7cd3b19b89dc06e63b19f8fd1fd75dcc7633f13b7edc86dfbb19947467647715d7bd917507f23a0f63dd3fea46cb7f37a6fa53b9efa47643f47d9ff94fe6373df83cfdb4fed1feb3e8dd45fd1fd031a6cbba8da7ba85b98dc66e276f9b (by decide +kernel))))))
    (s 110 (s 93 (s 74 (k 8 12 0x46f4ffa8da0f707d23f98634fadeeb3a83d8dec1e23db2e5bf9a6cffb09d46da06eb3b4fd8bfc27e0f2dfcd3761b24db2f60f34e34ecd7cdbf35da4c49f84e9a6b0dc56d1b715d34e9dfe5be61b7cec6f60ff89b36dadecbb735d87f8bfe1fb29f8ddb2e89ed3f5f76b7f39eb6fd471a762fb09b5bdc6ecef6abd7ceadee5beb7da1d55f94dca753bb59f94d239f3735b83d9c6dd7b0f83b567557567527707b3ced0f4f7e8199f67dd6dc79f84e9d636d2bd83c79ba1da4ecff669d2ce986e57b5fdbafb6ec9368db8ee9ffd073efdf3b1dd90d8be9ed9a75f345ea7fc4e3bd9ef65bf2fd8af9ee8bdc1ed6f711b (by decide +kernel))
    (k 8 14 0x3e7547ef9d5bdc3fd6fb17b45ea7695fd176476f9f83db674f333f4f7e7bd47cb7b7cd977d1fac3f6deadecd36e1d90eb3fcff707d38dbe758726ed03735d61cab8dba3da53ed990367db3cec5f66369db6de9a694d31d53c2f9174776c3e71b4ecf9b46da3f6231a75c35c768b70fb83c7dd70fcd687fa8f61feb3ba7ea3fe0f45ee5367dd6cdcd756fb07a2f10768fa61b46dd16e7bba5f38d13f8bc6dd46dc76df3645b92dcbf64341f623116e1fb11f90fa2ee1fa7bf67ea8fd1b693967715b4dea3fd87b13d69d9776231c760fe63b1eec27d03743b98ea37d57b17a2334ee2fb13a87725b4eed67d23f07f9adbe6e37a7bd95f9ffe57b0ff70dc46e27b37d87dadeeabae1f5bd29f34eb86a4dc3fdf3496e53a8fd9bdcae87fcd6db7675b (by decide +kernel)))
    (s 97 (k 7 10 0x89ec4750f3cfda7e9fb7fec9766be8fd93da8fe0f6d3d92ec9ecefb25f69fd7f64f733b89dbe6d0fa738f7a57f99d0ff51da175f7ed3f4fda774bbad3d87ea8ecc7747d43da16df36b7b42ecaf4f3ef3b69fb4f50beffa1f3e6e23adbb53da6f67ba9ba3beb7b87fb6f627276de7a8592f6b3b (by decide +kernel))
    (s 91 (k 8 11 0x11bd8de9fedb7ab3f33d0ff7dea4fdb7ab3b3fda76cc7af39b7f15d7dfa0fd2b6afb8feacfe1fb21967f1bb88ed6764b40687db6ed476f9d3ff9ef4ffe75f84ea16df31ff66b1d7e43a85b4fd8bf67bf0792b6afb89eb6fd67276d976ffd3febeee03a7fd7ddcc75f7f31d80dc6ecef71bd3bfc6f4eff01b90dc975f7f2f8eba77f42ea26e27677d4ad9274ffe95f9ad9a74ffefbf80e9ff4f33eeceb717d3bfcbe80c95b90da7ee2fb138ffa8794714e51ec4e3bdc6f50b46f4ff73db7fdacecffb4bf9bfaaf66771dfa5ec5ee63b2ff99c77d43ea16d2b45ed0bb11b7dd99f4cfa77b9ed31d43faae3fe99fcef68990b677d4adc4edf36d3b (by decide +kernel))
    (k 8 13 0x16f60ff07d4adcff63ff1ba132374ff4ffdf7f11baeea569efa2689db6ed17aab8ffa95d88da1760369fb90dc4764bb23a0f691d20fcf7d135674ebf3df44c9ff69dc4edf3709d4fec56eebed3d42dc4684ec5698dbff66f6ffd42fc568aebff50b737b7fecde92dc47613267547effba7d94ee23b1bd7ff94ee4bf1bd84d11a43af9f89fc26bafa47623641b4adbff557e9f93fa7fb89ebe7d1b685b9eda174ffe9ff99ea37ebf6f9f89fbcf6236abd4fc85aa7f23a13709d7bfc6e51cffb95dc7750bf1bf87fc575eff0fd92fbde3eda374fff49d46f926d0b73dd4adabee13b2bd7bfbfed97e95d7ffbced3b711d84ebdee57b23f3fea6e91fd5ee674af6376ffb3decafd33a99d95f9f7d03725b3eecd7e1323753371bb87da8ed9f6b3b (by decide +kernel)))))
    (s 89 (s 66 (k 8 12 0x477627f13d7cdc175f344fe0f3df45f47fcdf2aee0bb0793371bd83fa7ed9771dd87fc1763bb0fb92dc3f62fb1da276fdb3dea67d3f41ed7f6f7d4fed67e37f1bd8fdcf6e37a91f92dc17d6fb81da9fc7e3dfc868ec39d48f9efe3b496e3770fb8aeadf6a3496df3b31b83db3ed0fb33f87e99f637b33f21dbf6c43b19b31dcff4e743e5bd99f61ff0fd9ae977ccff1bbb8ec67def663bacebdf5f3671b22da1f61fe63f87ebf6e7bb1d8b370fd8cd49d9ac71ba4ec3fd6f645b82e98f70b46fe1f721b45ecf761f6f79f3639ba2ecf7633476d036c3b (by decide +kernel))
    (s 74 (k 7 11 0x7bec7fc8ba7b93f4aee0bef3d8ada4f483b3db3fecfe95dc4ee67b2b8e3b29f4ffcfedc3f1bd94fcee7edc1ed07a7b95f28e98ecc74cb691daafca7e6341ece3723d8bc9fdacec5ea5f9eee57707f70da7f4f741fdefb0f8f7b518e3ae1b83d916dc3a81b3fdb3ee0fa81a0fb31f3decafe0f1f6d33707d38fbf640e9fed276bbb89ec1687c99d51dc5f657f0fa2744f5336fdbaae9f7d33b31b3dea4fcff731d89ecc64cdbf6e2fa7bf3fe9b74f7e8bb95db86e0f6bfb (by decide +kernel))
    (k 8 15 0x3de916aaf997e27aa388be91d7cf9ef473713d5bec1ec8b731b2eeaff50365dd15d9ff503e45b45ea4e9af977ccb71db92dc6f59fa658e3f1fb94d55f5be917c734a692dc16e5ba41d8efa07dfb681d7cc99b7eec4f60f745b7cecaf5efa3db3dfc3e7cc81b40eb87537207d2f72bd3dc8bb61db0f57f41fd3f6e1d87eaffdef1b6e431cf5f3699baaeaff547546d47b19b70ea1f5fb73fba2ec5ed03f219fbad3d8bdbf760f6f9b32dcff587f29d9fd17923467d23a25f36fb86e0f719d87dbe622dc96d87b21997b13d61fbf6df36fdd48ec96df3e5db4fecaf5c3ec3b87cf988b6c3d89f9c757ff13a0f697d61fbced47206e2b66dd96ed36cffa49b2ec81d61ecafe5372d9fb72dd36d2bda6d9b75033f6e7b771f4ce9b7ce3a9bf40dd8762bf25a7f681d95fd0f60fe71f94dcef49ff3bd3ddc1fe97b3fa57725ba4dd56ce3a45f36fa46e0b67db (by decide +kernel))))
    (s 124 (s 91 (k 6 8 0x1a7aebf5fec4ed23a45f36dc97e27b31d87d35b8ac8db92ec4f587663d75fb2ee2baebd98fc5ed13aebd9efa2631da1f67bf1df3bdc4eda7685b (by decide +kernel))
    (s 93 (k 7 11 0x21fb078e3afdf8efca689dc57627067e8bf49b3bec4f6ab735a636fbd7dea46ce3b1dd69dbf68bdabf5fbec3d55cd3b89da6762fa839276fdf83dc96c83a93d55e9ee69fbf64cdcb7533afdb83dc9765b45ee63735d3dfbf7557691b4ada8f63bb3db32ec4fe6b45f66b256e6368db (by decide +kernel))
    (k 8 13 0xfbd7eea5646cabf89dc1e89ebf7e4b247e2bb139476fdd4edc3f6273f7cdfa8fa27f25b42d9c764fb13f92da07627efdb53db0ee27a93f89ec4f663675f4ac99ba2ea4f5f7e7df51db4f64f52f67749e49dc7f64f2aed27a43f37c8fba2ea8fd0fa7fb43eb4ecfbb45f93da66e276fbd3ffa8fcdfa6fd49fc4ee4f745d89fd1f4ff44fec3699f69dc5ee4b70fd69d4bd38ea8ecffb25f8bfc9e49da1f64bb318f7e9dd95d9d6d876afd98fcc763b675f55dc4edfb743d97ea4fd3f49edfbb53d95fa6f677727b92fb0ee63a71f4cfcff64b3f7e4bb27b61dc4ee0f6bfb (by decide +kernel))))
    (s 79 (k 7 11 0x20bafb8fbb21b45ea3f66ba91b3adc1762b567c77216e37afbd69dc6f5ef685f53db0edf7ae1d8ad179a7a99b7dfc1692dc7763f45e69fca764bf35d8ad9ef4f7b47f42db4fd1745edf76fdb39ea4e92fc9764f3aed2fb3fd45dc97d87717a0f6bfb82eb4f62f6ffd90da367fec167feb4fe2f71bd7ffc86d0b6b7b (by decide +kernel))
    (s 74 (k 8 14 0x4cec1f60fa57b89eaafe2bafbf75d07b9debefd27ee1d55dc96cf7707d75fb9ed47ad3d45fa8e4cdbef5a724ee5f725d4cecc6d571ef62b3f7e7fb07b98d31d98ea67d27386e63ae18eb725b7ddbef65fe99d92fa4f67fefdb3ddb4ee2f699d98f9f7533496e436bfb97ec57e0ff0fa1fb35b38fa074f71fec83afbd8afc4e98dc5764ba2db83eb4e7ec43b3eda4ece3ad3a37f31d7edaaedfbb55f7fecd6e37e73d38fc4ee63e7fd89ecb6dfbb3db97e9eea5fd47ec3496cfb699b8decd7e7ba7db46da3765bf43d8adc1fe53b15f49fbf6cfbe93d4cc7df9aeca7557691b92da37547f2dd4cdcaf4e3effb4ce9c7cffe8da0f731b8bdcbf61f1ef52739f4f7266cff72fd98ec6edffed3b7dea6698fcd6e436bbb (by decide +kernel))
    (k 7 10 0x22bafdf3eec1ee3341f5fbf2fd70dc7670ea67d271f6e4b749d8aec6683daef60ff13f83ed4fd9fb2fb3dcfbb92dafed3ba93f92eaaecc7a5990be7bf92e9ee9ffc9761f72fb7ddbf7527e999a7713d82d15d46ea4e83d9f6d77705d92d25d5fdaef5871f6ce3a81d4cd25f5fda16e4368bb (by decide +kernel))))))))
    (s 78 (s 108 (s 95 (s 91 (k 7 10 0x167a7fd90ec67e1b22ee1f725d44d0df83fa27567f0fb99dc7f66345f4e322fe336d3b99e967cefadda4b70dfa1ea2fce7f25d35e9fe9fdca63feceed6770fb92ea2f4cbf25f86dc1edd770dd55c77f42eca760b1fedd7e89d87faaed676ddd7cec97d0fb25f86d996e5fb0df32fa66e43af9a0f48750bf19ba4ec5e90ca3da5fbe6e4b671bbaea17e0b226d17713b (by decide +kernel))
    (k 8 13 0x87ea4f5176eba1fb35b69c99d87fa6758744edfb69fd40d3192bf2bd40e8d6d2727e4decafd9f725b38f9bf50330fcffb57f95eb3ed2769f90b6fdd4cdc1ee3ba75a3ba5fb89ecae2ad9c7df3a4fd33d13d9fda2ed67b1992b43ece3f8bd36c8bf44dbf6d57717d7dfa3fd03a99b57d9f7627b31b42ec66d3fb3bd49fcc75ff6d3b99ebfe61dc375f3e95d98dbeee7370dd3afa074ffa9ba1b685b82c9fdabec4fd27695b83da4f633b0d8cf22ee1badd90367dd42ec67ce3707d6eda7edfbb13f8beb4ed27efbd4fda56e5f6f9d96fbdf5efad3b9cda5766b26f61b733b61ea7e69fa4f59f30e3fda6e3eebe7e27e9fd95fbe683da7f643a7db82d9c6eaf713d4cea0689ebe7e43506da71f6d27a8bf32d97749fed38ebe69d40c85b49eace32d9c6ca7707d8bd31f61e9d753f669b7cec76ce3edd99fa69d7cea06d87669d2fc9fb3ed8e6e4b6a3b (by decide +kernel)))
    (s 91 (k 8 12 0x10fd90fc3f5232ced67b07d4ff9d6e43a85b47ec3f643713d83cd3d9aea46e0b6b3b48ec1e4fda8f56723e83d2fd8bd61f94eb0ee276f9b92d9c6d87b21f83ea7ed87b29d34dc4e59db4f51fb25f89dbe6dbb721d8bea7fe1f487567196e1fb21f83edd6e1fb35b42dc66df3b57f42fa8f65f32f517e9f91f55f6dbf3fb90dbffe6b731b44dacf60f45f547b1bb45fccf4ef6ebb38ea9f697f25ba7ea7f4ef536e4f677d51eacee3773fd3bfc6fccbb25f59fc7edcf73fd45fcbfebfb3fd8bfd86e4b713b69dcdf68f487e0b48768f1dfe4f68bd99faceafea4f517b33b59d4bb23d96e83dc975d7b218cba8dac368bb92ed7fe0b4c7483a85db0d59ba5ebaee7f747b9fed7fe5f677b89db2ee67b39d43ca3a37707f90e9af65fe35f46c8bb59ec6ee5fb33b87dacf5f3497663653ac3f2fd44dc4ed8770db (by decide +kernel))
    (s 97 (k 7 11 0x113d92fa8f64bf1dd2cfa8f4a3e71b42dc37d036fbd79ec9ecf3a879f7effa37689d8dfa17def69fb89ea07d97e75d89ea4692fa1640db76d37b3fd65da8e86fa07dfbaf392facbb96e9cfd0769fb45c71ba1ec16a1ea2fd0b689b55da17537b25b83fcff633f07913acff9afc6ee1b725d67ec3ee436fdd95ec1e40ed269fec3ea9dc66e4b70fd79e92fce3719d65c71f7edb2f633b75a37b25b9ddbce3fda16e27735d42fc6fe0f26f523217537e7bd48d9f6c67b07d2edbdf69f6f7d89c4bb38dc96e0b6b3b (by decide +kernel))
    (k 8 13 0x3f74d3a89a0b6abd92ec17d3f721b7dec6fd074ff6476cff55c95957a79d55c95b3ec81b1dec9f4efe7db9aecd767ff23b8ccebb41ec8e83da7ee1b6f7d51d25f7bec37e1fa6ff4ad9ef61fe95f7bca3937f25b83dc17547f25d73eca692fa8ed37b25f82da6f52b707b91da4766bf37d9afc36cf7b3ff42fa6687da8f60b437e57a9bd86dc96cf7b2bf37fa56e0f71bb4aec6fd2bb2ba6b1974e3e91d90c9bbb1dc16d2bb25a0f6f3b69ebf63efc97e0bf2bd8ccaba6bacfd9afcced27693d75dc36cf7a3fd2fd3bd8fdaaee33b3bf4bf90e75c4bf3bd1dd2bc1ff32e977cef67fb49dc4ee1bb41d86c83b3dc99a4ba5df4ac7ff49dc3752bf51f3eebf752b725b4fdc1ed976b3b (by decide +kernel)))))
    (s 68 (s 91 (s 124 (k 5 8 0x12bb31d59fc3f5b771fb3cea8fdf7f31d8ccebb75e967e63e959bbb31a3f713b3bdc27627aabf98dc275bb685b (by decide +kernel))
    (k 8 13 0x28f653f13d8aeca761f741d65d29d3ffc3e8fdc26dbb67fd65d1bd75c77b89f9df693f13f7ede1764fb13b7ddcc6e67b1fa63ae7d48f9a7663f298ff733b89dcc76134a68ddca766bf29d2ad96766b4a7dcff1f923729d73fca763f709b87dc06db7729d89fa8f6dbb09a77b1da7f713b8cdd37653257683e519fb713f5febfeeabb13f3febae4adc1ee63713d9fec4fcdfa8da27e7fb99dccf627ea3b7eeaafe7ff1bb9ceca6aeeb6f66b669b73ec7e84dc3ee036b3b6eeace98eb764adbaf48f28f57f6a3d59c8db9dda8f63f6dbd3ffbf689fc9fdb7b13a4fea3b98e9ee8acebb51eace75fc6e48ed6fd1ba7fb89dcb6d47ab397fa8d8d373bb8fc77b2cec4f5d7adb8e76ddb3decc7517713f8eec07dd7b31b59dc276034c651da56d0b717b (by decide +kernel)))
    (k 8 15 0x147b01f6dea7e19dc4f5ef27e2fdbdf53ff2db42cf9d4feb2ed17a85b55da174dfe85d7dfccf627713d73c5bd7ec85b83da2ecb7a5bd83fc9ed373dee03b0fb80ebefe63b4bd8bebe693dd1ee57b17a67713b8bebe64cd2dd8fd1d8fb27edfb6e7d40fa6ed33a77d73c81b3fda8ed7f69bd34fc5f61368dd41cffd65d9ff677e5bd45da2f637b338ff685d87db0ee276ffd79c97fabec2687fbff517a69f8ed3bf87db0ede71c6de7a83b7ee977d17f33f40ea8ee1f44ed7f719b7cec7fdf3b3bb3febf62cfc4f5ffe81b7cc5db9aeca6b3f876e93b7df19fcee3fea6e65e9b7c8b3f6f236a3d7ffc4f5ff3f69ddaff5fbb13b45d976eab735d7ec71f3fd07d4fc8197f6ffd8dec1ed9f695b98dc6f51744fe63a6991bea3b87ea8f5e768bd8eea07e776fda276bfb89eafe9aedb7e1f67fd8dd13f65db0ee036b3b (by decide +kernel)))
    (s 60 (k 8 12 0x5bed27dcbec3d5bfa7ee13ae5faadc4f5f3ea3d4fda8f52727fd876a3d7dd49d83daeecfb71dd61c77d48fc765ddb0f537ef9f48fc765bdb0f4ffa9b9f3ea3f57cbfba4ec1e8cfa1f5376db97767db92dc8f5cbb07b8eec96d87adbd4fc7bf5bd9df5b7ebbb38da7f58724f5b71c7d0fa9bb5dd9f6e03713d7cf9df5efa9bb90ea7edb7abfb57da4f51b36fcefa8da2fb09a330a7d37691d46c93f38dbe6d7770fd87e906e03b13d3bf906cd3717d8fcbfd89dc26e33a69f89ec26df367fda6ec87c836f9d8bd09b4fdadedbb713d90d13d7eebced37a7f947707d4dfc9f5efe71b55dafedcfa73f3dc57d3ee8b6d2763fd1ac81f83ec2649d9f64ddaeed57a9ba93afbf7cec96e0328ee0fb21a13af9b49da4f55747655ec5ec2da8f57f717d83dc4ed6f695b (by decide +kernel))
    (s 76 (k 8 12 0x36f4efadbf80d967cffa7db1aec9646e9f651dcff627eddf2cea36e33b19d8ce93ee0368bd27fc4ee13a97f6dd9c6d976b3b46ec1feb3b09a3366fd36eace46d9a6e77affd83ce7b6dea4ed97a6bd83dc06d97b21a77b21d73dbff643ecbb35dc66ce3653d90cfdd83d01b57e9674db39f4d7e71b72d9c75cfa4fb89ca3967719b3edaeedfba7f967b79d4fc6983b76db1ac81d45e966cef44fcff376e4ba39d4becafe1fb75b90c55b59fbef6274867cda8f53f719b3ed94f677e8bf92ec87edbaf9f8cfc9695da4ed07ae7b83ea2fd17ae7b29e99e45fa2f4bf677b55da0750719f61f72bd2af98634c7792f707d49ed0edfb44fcefae788ff2bb45dacece36bfb (by decide +kernel))
    (s 64 (s 95 (k 8 12 0x2dbab3f98ec4fd67eddb49eddfe27ea3f3edbff6dbeb3f89ea5ea4ea2ed27b13d3bdaeedbb68bd5dcaf8fb7278ab733d29e876d67e93d42cddb7cea0fc53a3fd51c69b7cd25b49eb76cfb749d59ec97e0fea3d8bdc5f52fb01b9cd9a6df345f5e728fe13695b4ddd07567f0fd89cf3947376d67b39f6dec26e13af9b4ad9fee0fb13d8cec2699da2ee0fb3f92f709d95ecfe9dec4ee3370fb98e9f692ec8634d9df663f31d90f9a6df3693d87d09b67e9de3ae8fe67ebfeb2db3f4e7693b39eb3fe0ff33f73dc66d77671b (by decide +kernel))
    (k 8 12 0x119d46fa5ea4e8dfe7f377d0b65fd83d09d4adc97537b01b3edabedb7b19d2dfc4ee0fa69f9cca3d46ec4ee3373bb3eece673ec875473fee336dbd84d946e27b19f8cec26de7707d95e97fd17e41d3fdc4edb7a85b89ebced87725d84e9f651dc1f6731bf4d36f992b6cfb59d9df62f107ccfaf990f635d33ec67cfb68bd1cdbf6e5fb07f59c83d2dca3f65e94ecfb6f7d9debe7e5f66f9bb65dd1fc5bf1fec5fe73166e2fa5bf27c69d28d51b2cecc7eab4763adc26e67b25f83fabf62f6f9b4ada6ee2fab3f28d75d3be8e7c33156c6b1a761346620db76d1b715d4bfd368aeb3ecdfb17b46edb634fc5f643a77f92da5698dc8760316f52b67db2cdc1f4ef4c7e4bb49f3deb3e83fc5e98d9a6df3695d83fc4e73ccb9bbaebb87d09b8beb9fd974c762fa7d997b31b35dc86cf7a77f49c93d7fccbb89dc66ce36bbb (by decide +kernel)))
    (k 7 10 0x84ea7e6dea37d3f167e036e5d4fc7db7eeaafd3f256d97a33d3ac9f9cb37765b6a7b61d9df5cf1c7643709d98fabf677a53b3bd01b6dd9df4efa8fb8bea6ed27a4fd3bdc96ce3ef9b55eaaf66b71bd80cfdb4dc95b5dda1f60ff07d6dec874d367bb4de977df3f25b38db2f60fe9b8b7a9bf3bca3b83ec4ed2b6b7b (by decide +kernel)))))))
    (s 93 (s 128 (k 8 12 0x3eea367fee4eeafaffabf695d4aec4f5cb793b51da9f687ea38f72ff5676a3d59d0fb7fe9cfe2fb39b8bea8ee2faabb99dc675374675b7ea7b8ce9ff62fe9bb53c67d59dde6e476e7bbcec8f4fb723d7ffb1ed47e71d8cf9f68dea1f60f71391b6b3b65d96757fa4db3ec61d36c8392b697d40c7df32ea56d4767dd48faaed2768fd3deacedb7e59f90ea0653ec3f62723edb76e58cb717d9afc862aeb6f66b721967717d83d21d46c7fa276e5b2ae95749b681b3ed9974e7efdf59e9cfd1b67f91ba7f8c367992b6afb (by decide +kernel))
    (s 74 (k 7 10 0x7fd4de966b0c69b57e967dfbe7db4deb968ed9b766ba5991b66bd35ec5ecb3b1bb4dd9c63fe9c746367997fa6db3eda6f5cbf61d3fc93d38dbff53766db8edc96ccbb07a13a8db3fc93d39eb9ee37aafb7edacf5ffeabd9afc1ed67ae7f46f9fe84dc276a34af68772db8eea2f4e744ed27e59d73dbf6cc3713d8bfbffd1be9bd7feacfd1b73bb14ea8f4cb6ab927713d83ccbb8debffd1bab3f83db9ecdb731b (by decide +kernel))
    (s 62 (k 7 11 0x36ec1e59fa5f52faa3903707d9dda4ee27b07997761d59ed5ee1feb3d83dabedffa9bd83db9ee43adb9cb0f74db2cee1fb099b7f07d72d9b747ba6d8d36bfd72eeb6d2fa2df8bd5fb7fec3e95d8c6d676e7b87ec4e4bea0651daff52f2ced27663d3dfc3fdfb1575fbb85bafecd6e432cec7bb0fd6df956d036e595f719b (by decide +kernel))
    (k 8 12 0x12fb25d41d13907a73f1edcb6dcbb3d90fedba1fb21b73d9bf4d7f3bd67d07f2aecae8dc59d9bc6fa276ffb43db2ee0fb3fd84c8ba1f6f9d2afc4fe573fedb724ed1ba9b8d3ab3b41e987cf315ed67b1df3deacfcd363db51dc875f30f7cf7b23f35e9b7d473fed97663d4bfa1f4db66dd2bd9b761faa3b1edb9ed4f717d59ee166ddb6f66b70fd7ec81b72cfdd90dabee43ac7d72f99f4cfa93b1ed91f49f186d0f70fd73fa4e6ddbff4cbb13927721d7ffb2ecdb709d1ee9a6d1b68dd32c558dbb2390faffb65db6f51b39673da9ee43a6dd49daaedf3af9d46cb3b46eceed67ab3d7fdc8761f6e7b87ea5f4f748750f22ec8f723a1fa31a471b6d1fa6df55da4ee4b671b (by decide +kernel)))))
    (s 95 (k 8 12 0xff62f14f50befbb49ea1679da4f4f7a85b34ecef537b39b44c93b87e9dee0fb07d96da2ed27b0fd8fdbf7d0b72bb59dc976afef3a1fa778e3f31d7edc3f63372bb4bdccf61f45f6c7f09d95fc5e8fcb3b4aea6fdfb47f4f3406e436f3b98ea268bfcd75270bee77a7df8cf9e765b45ee9b6fbba1ed3698ec86d67a89f42c7d8dba89f40e9f6cc7719b44ec5fe63a7bf90d9fecf3b1ff96cfdb89da8ecc3ab3f8bfa5f4cbe7dd9cc7bb49f9ef633eb3b87da17677a85f9cdacfe03f21d97da6f4ff4e7dfb4268bdc5f4f7a93f59dc1ede76fdd59fa563de9f7d2b5efc636f9d7cec8645dacf64fb0f9176b3dbddb6ec8f727d90fbdee276afb (by decide +kernel))
    (s 89 (k 8 12 0x23751ba77b42d2da37f21d8df9afd1ba6fd42fc6fdfb695b57dc3f4db39f4a3e6593771bd7edc2765ba4df91fbfee57b1ba1f685d95cf3b46da8ee0fb1bd7ffa8ee13b078dbe97f38dccf60faafb43ecf7e0fe97b84ea8edb7b2192fe81d44c63f51d9b6cb3a97d57ca38c725f4ab665b31ea26d0b719b45ec6755f6a3d8ffc6ea2eabfd4744ee0373bd91d1bf7fdcf750fe97f57d07b46db2ed07b19f32fbff4afe7db46ec8fcf7f0fd95fc6765ba8db99e95fd37723b7fdc8f55ff2dd9dcffb79da8ee5bb31f83fc3e84c57d8ffc1fe77b239ff69bb30e997527e6db38dcf74fbf1fd8ed31b7eda56d97a97a57f1fd49d3bf87dbf7643f2ba2feebb8bea0f677a97b7fdbced0f6c7b (by decide +kernel))
    (k 8 14 0x427597f0fd49dd3f67f48fe57467e2f4ef61f70fd9aebdee3f73bd8cea26c9ba55d44d9f67cdd0f6333de2cdc7f5fbe95bbcd8bed0bb01a1faa3937af7b44da8f4f31f6e9b66dd7dfb2fe3fa77b87ea4ee33af9f87ea4fcdb679b98ecc764b709a1f3dee13a898eff0fd49dc7f60ff17a6bb1fd65d29b84d986cf3256ce367dd8bcf3d80dc8f61f721b92ea5693f9d7dbba8fd3dda4ee1fe31d84fc675fb743f8bdb975474268bfc7f61f701d51e9e63edc3f60f26e4adaaee47721d8ffc67dfbe79d91fc67d2bb37b84da5760f6ebb45e9ee29d01f83d17d83d17d83d79b17dcc7557a75d3ddc8ee03f21b79d9e767fb238cbe7d89ff23d8cf9e6e43723d8cfbde91ebde9bdc26d2baf9fbcf8bfe6f50e46fcc7647b01f90d9dfe03b3db93dcff613537647487e03719b89dc6752ba9b9cbb27b17d63b3ae98fcf3a7fb4dcc7d7cc7dba6dc1ed976afb (by decide +kernel))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H3 := by
  intro c h102 h113 h104 h111 h107 h120 h118 h86 h92 h98 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h111 h107 h120 h118 h86 h92 h98)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H3 :=
  Colour216.excluded
