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

def initR : Nat := 0x1000800000400000000000000000000
def initB : Nat := 0x428546044000000000000000000000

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
    (h118 : c 118 = false)
    (h106 : c 106 = false)
    (h98 : c 98 = false)
    (h90 : c 90 = false)
    (h86 : c 86 = false)
    (h82 : c 82 = true)
    (h97 : c 97 = false) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 82 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h82
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 98 ∨ i.val = 90 ∨ i.val = 86 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h98
    · exact h90
    · exact h86
    · exact h97

-- 65897 leaves in 538 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 96 (s 122 (s 125 (s 103 (k 8 12 0x96ed07e3b24fe3babb8e36e1a67b15937719d8aea6ed3f6bfd58d19d45fccfcf3ab1a33f33f41dcbee73ab1d95dd076734cfe5f711b41ed5fd27a9df9cda3f6bf4bf4dbf39d41ea9e97da76e33733b8edccf62b26fd77b33f8aecce4dfd9ed63733d57d2fb91dc36d63b19f4aed2f4dbf65d37fac631dc66d7fa959fb695da3cb7b8eda0f507ab1b8cfa0f52beb7b91dc0ed07a65f41ed96d27a8b90320f5274ff6cb72fb3cdc0f5372ee5fda6f537a9fb41ea06d63743da0ecb698c99b8aed67e3bf43f8eec56acfd267ed9e6d2b717b (by decide +kernel))
    (k 8 13 0x2c762b4976234efcdba9ff97dc0f4fb2c769b6a9d4edc8ed07b11d49daff6cb15fe832eeeafa5bf91ec5fd07e938ff6b1ba3dcbf537f25d58fcefe7fb23b49dc3763344653ec37e33e9dd92e996d5372fb4fdccedc36a9d4fea0fd271fed27a9fd8edc776bbb0db4ffc8ee5fb11d45ecbed3f72394f733b91ec4698e9b7d27e9fa73a93f81db1eb2fc9f56371db7bdbf75a7a93a774afe3b67fd51fc7753f28f4d3f0db49dd0f5fb1ff547683b8bda4f6cff41a1bf23b8adb26d27abbf58ed3769bb43f8bdb1e51d9a7e2fb1df64dc663eea76aeec5e98fc76d53715b92ea77693695d8efc777236e5f5fdaa758f50f65771df54eb1febbf49a2b74bb72ecbee676ffb (by decide +kernel)))
    (s 105 (s 138 (k 5 7 0x9fecae83ce1f83eb26eb3b41a233bfdfbb27a67b2fa2372bb73dd2f633f3fa9331fe93b41947f119df6ffb (by decide +kernel))
    (s 123 (k 7 9 0x92ec0f52b266c9ba99fa6d9b7e9ba7db54ec664edc1f663a6df82dc8f69be7da23695d63ece7eaf40ec83b11b8edcaf67724fc9bf1dd36c61b86db26cf7b33d4ae9bed37b33f8cc7dbaedc774fb4776231f7d5373fb8cea7fe67a998eba9d8fb6a9b9adda763ff4fd8ef9f6e6fa958dbe99b36eda7d3bb23d9fd1db30dc96e076ffb (by decide +kernel))
    (k 8 11 0x4ff60f2dfe37b079cf695d8cebbecfba8b9536ffb8de9afd0fefff54fc175ff40ecffafff77dd1ec97ae7f8dfc3688d11d73fc77697effb5dda0753f46fe0f2a760fee1b77ec9763747654dbfed3b733b54ec1f4ffa99f82da56dcfe8bd82ea56d6f699d82fc0fd2bb05f77dbfecc3b05f70c9ff5bc99d8cd118ebb81f36fc16dcf6a7b41ec1764741ee0bb23a07741d83ce1b53ec17d3f4475536e7b45e9f6aefaa766b705d33fc17687703b7fda4ed3fb07a07ae9f32ea66e0b705d70daff553e93d5ffc0eddf3fed3b71fb (by decide +kernel))))
    (s 117 (s 115 (k 7 10 0x23f623e5dd83d9ffdfb24fce3a71d7eda8f56341634dccf63f4468cdc1f51f24fe5769fb3eebf6a6d11f99ec76cfbabbf95daef547abbd99d9f6e03a8bb9adaa6e4fb2fd49dcd752bab1d41dc9ed47647d4ce9e63fdd96d2bb5dd82c93b23e9ff517e9fb41dd46d9fea3d7efaa760fe93d51cfdbaeda7f507f4bd51da06e3f687d4ac93d5dd35f83dcd750fa95963576e9b446e67717b (by decide +kernel))
    (s 100 (k 7 10 0x21fb2bd88dc4764ba9bf81dc8edfbb1ddc8dc8e30ea7ee2f71dd88ea7ed37b11f77dbbf647e41d31fa7f6a3e71b8edc0ec9fb35d32dc9f4c35e6d47a698eb695d45ea5651fd3ed07a9fba8dc5ed9f641d4aec0ee67e95d8bdc77d2bb2db4aeaa654ed36e5b2a762fa95b8ed9f6d6372dd3eec96a6f9ef5dff03a5b723b9aecef52b5a6e6bb51b92f98753fe3fd47c93b38edb6cc3a9ffabdccee3b701b (by decide +kernel))
    (s 103 (s 139 (k 7 11 0x47765b107d431b7d0343761bb11fa8dac7e93735da3ec9ee9ba9daa369dd92fc7687dd37683f51f99ecd6ed7b4da4f70dba3ecd7e1ba83f1cda7f66be81f3add1f503276dfb6e9b77e94753f57641ea06dd372fd4dfd9751f68bd38d2fd32ea7ed03683b51da6f507207d63719b41ea07507ea3b2bed6765f71d92b699b31ea4e3eea6641dc175632075635feca7639d58c83f49c67b45e9b632ea06d07e9b92b28ee9bb41a234167eea06e5f679b (by decide +kernel))
    (k 7 11 0x4eece754ff27f86dcaf53fe79d50eadfd33693d99f977e67b2593f719b3cec66a8fc9756ff65b9cdc0ee73b1f93bb41b38ea6e8ffdcf68f49ee6770db8edc6760b3bfd4faa7d82da7ee6bb49d58ea8e9adc66e93b19a9b699d8cd25b38eade9cdc0ed37a99f4decceecff05963b4db9fed07d07b3ff53da9f6cff3ba676e9b86dc8ee3bb27d91d3593f723d91ea0ee47b4db91ed37e4f727d7edbbee3fa99d51fa4e4feaffd634cee4f6b1d93d67d99dc8ee1b711b (by decide +kernel)))
    (k 4 7 0x45f647b47b5dfc7752bf47f80c95d8bfa9ea3fba7d63705b (by decide +kernel)))))
    (s 93 (s 153 (s 127 (k 7 9 0x1f752b24f50f26752b67dd3eea6ecfbb53d31da1ed5371dd31fc776a7ee5b54ec5ee2fa95d2efc76e07783b5fdb3f5474975fb28f66be87f8fdc0ecebb35f8efb96e37b499fbf35f3eeb97d47476d536e9b8eea6fe2faefb83ea4fcfba61a83e65d4cda8ed2b717d83c93f32ea67cfb28ed53707d74e94ed1774bb (by decide +kernel))
    (k 8 14 0x20fa5da87a7ff7eea66e33b31d83fc6e3fda2ee2f6bfd8beaffcdfab1ab3701933b17a87f35a0f67fb8cecd7e0f1c6dcb6b1d4aeac7d07735d25ec5ed476efb7ee8df69b717d9ad9f7623783d83fd67dd320fc93aa3b88ec1fccba7ff51d8c6ef7717d9ac83f58eba64ad0fb88d65b51ecd7677f0fda9da0ee9f683d4cfa674afa83f3ed9fed63ae9907e6fb91daa6e6bb2bf83fc3e9aeaff4dff358e3699d8fec66dfb703f8edd7761b41fe23735d83fcd761f436e33b03b91dd475cbe6d963b49b98ed0fddf177687eefa93679b51ebbfd1756766bf79d7eda56d33665d95d19b8bdb3ee3fb11f54ec3eeafb53f38ed06e07683da0e9f7e6b657d4dda5f6cf6a3b77e9f7553e8ba1f74bb54eaa761f6bfba1ec0fcfbb0db3bf9f74efe79b32ea6f62ba87b3edaa6d636e1b (by decide +kernel)))
    (s 145 (k 7 11 0x1c766bea3d4ddcd76a7f4fa3f6fff3eed4fdc367dd37ea0ed9f683d36d19f37ec5e82db8687ec6762f6e1da4f9f6e1b677b38ea0e4be9e75d321ee831f6dc3a79f8cd17b80e9f7d336e5b86ea9e74fb9f4fbecfd8efa6ecf3717da5fc7e73fc3f5ff4d6cfff1dd2bcff937667d3fc83f5bda66d2b717d70ec5e4dd9bfcd3a65907f1dd73fa56d3369bd37f9af50f6b1f31e9bfd37e63d3fd98f4d7b1df2dda1edff735daed1ba8f39ecfb6a9b (by decide +kernel))
    (s 149 (k 7 10 0x16bdb1d1b9ffef79efaffd8bd51b87db9f4f73975df33ee2fa97d87ccfb31dd0ed63a7bd8dd1dd36fda6cc371dd36fb96dffeb1d3efc3f52b6cfb81da6752be79d83ec3e88d98f607f1db3edb3fd33a65d4cfa56d2bb39f8fd1dd4ac95d54d25b7bd9f6dff667d3fd37f86ec3edffa63d67d996d0fa958b7717b51d8ef4b7e6f9cba6db3cec5f6937258ef715d3cfa2ee4bb178e3e77d3eda6ee07ae5943741d8ecb1d82dc9762f497543667d3cdbfee1fa37f83d1fd2fe9eeef7699d2edb9ed2b693b (by decide +kernel))
    (k 8 12 0x45edb76af53ecf3b398e3f41b7becd7e33f5dd35e95fcdb69da73725b5fe9be8ce997e8320ed2bb0ff51d31ba3d17b58ebde8ffbdf563466e33b3bb9aea77663743f8bdb86cd7b3f937af7d9add4fcf72c68cda6f5634ffe3b695da8d4dd98dd1e8bda1f553f41dabeac6e73b1df4aed06d47775b98eaa764b695d8ee9b6e736f7ba7ebf7cebe7bd58d35fa0c87b74dc7edff725d8bc77f45c9bd8efcb64adc5f4c7a9b8d36e1d74eadecf7699d4dd1db36dc16ce3b3b9dfb59f88dc165bfc7f533e99d77ce59076a39cf70fd4ceb97cf3a979df6a3b8fea1fd17a8790fb57b7ec6fb7eed3f547697b81dbfee23a9bf45d49fa8eb9fe5bae1b73ed26cf3769d80c99b32ed4e2bfac670fcc762320f5c37159cf6a3d7fdaa6e2f71bb (by decide +kernel)))))
    (s 129 (s 69 (k 7 10 0xb7d36d0f9c3b4bd7fdc5e7edc175c3ee9d51cffb4eda9f52b387d27717d41ea8fd3bea79c36a3d4efbf767329ed4fa9d9d36ffb99dc1f63bb4b90f6fdd7fcfdd26c45b87ebffe2f15ed1fa63f4ceadee3b695b3ceb274f31e761f695b70ed2fcb7e8fb9ae997697b41b8bdd0765bf1db41da8ee73a6dfa1e98fd6f43ed6fa4d91f1e752b6a3b82db3ee9ba9fd64da575fbf4bd96ca3b7eea9fcfb16f5471b64adb26e3b701b (by decide +kernel))
    (s 73 (k 8 12 0xc3a61d35d9eea3fce75eff25d3dd01b9dda6f62f765d36ec06d3fb019ef18ed3fa7ba4f6a9a1fa9fd2dda6ee47741d9cfd0e36ea563bd25b4febf6e87af7d92dcafcc766dd3ecc9f93d1dd3bc9fa3372bd31dc8ee83b4bd2ddc5ed9f69fd67fd2f68f70fd8cd3bb3eeac7ef3a9da736b1d86fd07e0f723b3ded0fe8fb2d9fb717b70d93752b4975c347fcdbb4b94fb25a576cfb38dd1f657e9fd95fbded6318ed63b25fa1d1ff4ddc16d8fa9791f48f4efe97947705d36fb9667c71d4ad1dd4bc7db51db3f5ef2a756373bb34e9c763b66df38ea56d5352ecb7695d3ce97e4bc7db42ea9f4c31c6cb7e8fb35dc974e3ef7f9cebf670fb975d3b35b7eeb9650e9b6ed3671b8fd9eee87a8f98f45f543b1db74c67b3de9b7e33f4dd4ae987d8fa77b92dc76def67bd63fa9f52ba49b38ea5692da8633dc7ed376ffb (by decide +kernel))
    (k 8 12 0x4aeb3fe97a9599348edc347f63b3fee0ba9df80d2bd67db3f633af7f58cffb47fa5630dc96e3fa8f963f1fd30c9db47ea3f53fa83f47c5bb9ddb3ee2f66bd67e996d03f05d32fa0ed07a79d41c6bb86ec767bdd6763bf01b4ada66e83a698e3eb1d8ed2bf31dbdf683ab199f6e1b38e96fe97a5bf4ec87d58dccee33a9dd38daa68fdaa769ba7bf8cdaa74e3476def6ffb3edc8f62f4b7633386dff19f6a7e53d37e9b631c67b91da9ed0fb43d8bfce6a0eba6ea3a5bd3bf9bed536ffb4edd2f4f7f539ffefdd4fec96e2f765d9cec9630dc8ee4bb33d96fde6dd346658daa75c3e9db8fd9ef647ee1f8ce987e9b1b7e9bb198fb66ddbed25f4edce75334e768374dd9cd33bb4ea5f6b7b5fb99ed6fe3710ee7373fd8cdc96e3b6ffb7bdc7754f45fe9bb0ff8eecb692dc8ee0369bb (by decide +kernel))))
    (k 7 13 0xb7a8ff4dc53f8bfa6f4c368fd7fe96fd53ee9953b0d8f3687b3edc7762fe65d87fbbedcff3bd8bc999d33fed3b6ffd82d25d77ebffcfb6b1b8fdc5f60ff33d72f9f76efa83b9ded2766f711887665d34d4bb8bdb9ee4bb17a47f4b9ff669d86e996e2fae7fa4ebbe7fd9f6d636e9d8bfa07e1b276e2b749d3cfa5ea6fd375cb74dd8ed058f3a7ffa6fccf63b6ffb8bdc06d3bae1f7fd2bd77d25b97e9263dfcaf5cb3fecfb6c9d77ec8ed0f4af5cb3fed336f7b (by decide +kernel)))))))
    (s 134 (s 128 (s 130 (k 8 13 0x237ab9d96fc6fdd76afd96d1bf8decfe8fdbcee47abbf51ec8fe63b23fa9d0fba9ecdf63f70ff64ebbecc370fd45db6eeefa77d4dc93fa9dd5fd07a9bd51dc6ed0bb2d96f49ee77ae9f5cd23b75dc96e37b239b7b73b5dec4e46e9868ecdbb9ddc77697edbf89d1fb8bd9a74e348f63f3cfe9f68bd3ffbae34f996de7af3d49dc7e64ecb6d376a7b34eb6fd7ff1dd8bc5df3bda0f56fadbf5fd93f4ffeef90bab7b3bdd4f5b7e63d41dbcf4df6c993764db27e9eea8e93752769bbcced3f63b55ecf71ded2b6b7da2fd4689ebce97f987537e7bb3bdadf5dfa7bb57da775e75aec4f9a6ccb699b (by decide +kernel))
    (s 100 (s 142 (k 6 9 0x51766bedbf36ec9649ed16e67b45a8baafbafed1764f73bb38dbeee8baa9f89da2f64b60fe9bb33fb6dabf62740eafdabf5f7f03a4f769ba7ed7e51ed5ece3b6db54fbef67fb03b4ddc0f66b731b (by decide +kernel))
    (s 145 (k 7 9 0x165d98fcc766b717d9decc6a6cfbb3bdd3764fafbfb2dcb651ebee92da7765b4cfde74d6ec373bd7dfa0fd5fa97d57cefb92eccf67770fa6b6dbb7dec9e30ea669ada8ee9f67dd8fcdbf99ed37e07735d99ed37eaf36edd34d769773bb6decefec3f2dd8aecb646dd96e2bb4db81e9f64efcd6e4b69bb (by decide +kernel))
    (k 8 12 0x30ea6663d0ff49fa6fe67afb97fb13b7edc6f507eefba7ec5765fa8bf9dd1fb99dcef607f03db1d99750f1f681fcceec34c692dcd6e5baaff8fe9a763fb33f97da2ee77b33d8fddb6d3765dda2e996d17f2dd98ec56efb71bd99fd36d536a7db2fc7f63faaf8fb4bfee3745b53ed174fb72db8deccfd4fb1ba9fa8bf53d15b97dd36dfb733d46eccfe7fb4ff8aecfe74ea5ee6768bb8fdcd6de76dbd8ffbbf677745f77ed17e67aeff8dec9eeab749bb0ecc699ec9f6ab749bbedccf52746f5fbe9bd77dceed27b5ff97ebf6ddf2bee9b6b1da6eac7e77f49a9771fd51eac7e77733b2fea2e97fbcee6b717b (by decide +kernel))))
    (s 121 (s 154 (k 7 11 0x26f57fb1df4cdd2f67f22f65f6f7d3eeba6d47af7f9ddade97edcf4b7e7d8d7ee9b45dc7ecefa9bf74fae6a5ea8fd5f4eed4f26691dd3ee93ae98fbaa9b4dee1ff3f156d07a9fdc3dcbf673f5fb5becee5fd9aed37af7d9ddba7517697b6dea7e45eaa7ec3f2fb8adba7537e9bd51d4fb5cea7eecfb2fb91da57533f3bda8d89b54faff52f2ff6a36b9baaecef69f745db0dba6e3b733b5ceba68fc7fd74fce657dd8f55358f6631a6e93717b (by decide +kernel))
    (k 8 12 0x5e769351762f6a79fbaa7a97a69f53d31b9ded3fe77b49a67715b57ea6e9dfd9f65f22ec3fa7990b2be7ddcbf69ff3bfabec56a4dcceccba9b94f71bb9fea6f54f671d53e9a6d3b656e77b3fd7dda9ea4ecee99dc56e47749d91ecbe98cafb8bdd36d73a8bd38c7d9d3e99937733da6d45acfe5dd34c8bbbdecefe67b4dba2d61b45ea668decfeb2dcc6d53737d9fca7d5cfa17d37a6f973b579d32fed3b733b9feda766774dbcbecce8decfeb2dcc6d17b7ba8b6b7b5ced3fe63f3ba97b4ffabee27d53e69d4efadfd736b7d5cfda6e67755b99ed16ea371db (by decide +kernel)))
    (s 103 (k 7 11 0x12dd54ec96e47f45d93ed26e2f6efd92fc3f6c729f5f76afd51fc6ee2f6b1db4eadf6af6b1d9fdd3ed77ae9a5f4eeb0da1752736f5d34eed37723ba6dd3f5d3b0fd58ec7ee73725b5cea37d6345ed4fb61f9ffbafdb7aebfa7fae6d63aa9b97ea66e47735b93ec9f6d36999533afe7fa85d36cbfb81da8f637ea9db4cbbdabfd47ed31b6d4740ee9f717a77b31d91ecbee377459f771db (by decide +kernel))
    (k 8 13 0x149d8bfc4f693a79b5cc63d87eba7e93146d17739d5ccfbba2ede7e7355fd33733d74fa1642eac7667ee9ba4d9ff537ea3a67ae9fa4d15ba4e9eed276b1d3cc9995f717b8beccfe2fab1d3edceed37a7df81dac762be7df4dec0e74d9e6d0bab9b4cd23ba6dcbf667b2fd8bd9f6cf7b17f45ec5e32dce6d17b1ff77ec8fd0fb1fb8fea2ee6767dd81fcef63f40e99dcdf607b4ff91dc7ea8dcef6a3b1fb9cdc96e77ab1da7da8fe97ea3d58fcefe67717b74d9f751bf17b0b14f647f0fa0722f607e9ff5dc53f46d9df4a720ee9f737d87c61a4bf3bd99d17b5fdae6e5fb23dc4d9df65fa7b97f6658f7a95b9cda66e6b755d8fd4596ff33d8ffccf62f735b74fd3f57f53f51b757d46d33d8bdcd6cd7a69d4edaded7371db (by decide +kernel))))))
    (s 138 (s 121 (s 83 (k 6 8 0xa7b4bd74c65a9f6afd42c8bd49d887e97b2ffaadc66d27b2da3f52f5f76cf98fa93f8fcb9b95d9a766b3a7d17a61917acfb97d9875ef69bb (by decide +kernel))
    (s 139 (k 6 10 0x4d75d3f2dd96ecd6a4dd2ee9ff4bd57fcd7693745b6decc6ec3b518cbe87d7cf9f6d07e95a5bb33a936b1ba8ea576cbf49d69fd2f55f683baeed1e8fdd16d37b07d5cd9a7d17b1fbb1dccf507f31b49dcc763f4cf54756fe5b69db (by decide +kernel))
    (k 8 12 0x4b76a352749352767774db97ecd6d5fb3bd7bfa6edf371bd95d31d83dbe763f74da97b2dfa3dc7f527e9da5f6e9d97d35d4aeba6cff6a3d51ea0ed3b74fb45db6f65f1c7d37a9794747fdf3e95b4eecd75f324ed7369dd3fea6eda7a7f9076b9d4ac5bf63e9aed1ba7f937693b37dcef65feb1da3fcbe8cfcb6d27a93da4dd275d3f71b97d35b6dea37d63527e9b71fd51fa6f5471fee6ba9db95e9364dc93b7cd9f6d07b2fd3bda169afd368fec1f697669d74d9fee63ab9f51eba641da76e0fa8dd42c79a336e9d46fae683ed26cfb707d95c95b49da2ee67749d4aedc646ed9698db26e97b4ff7cdccf6cff65d58fc4e9fdc8ed2bb33d49ed16e33b2db9fecb699d49b7cdccf693f31993747b8cecfe5fed27e67757da3fc67d734aee9b6fbb (by decide +kernel))))
    (s 124 (k 8 13 0xa4ec5fe67f0ff5dfd27693b5ba77733f57ebbedb7733da4fd06a4eccfe574eee27723d9decceccbb6197f1f7683eefa676dbb53eaeed6fb2397fb47b42ed7ee8bb27fa0c77d31c93f8cdceedf7757b89ed1fcfbb2bb5feaff52be49bbcd9a76abb1fb96c93d30fd57e77aafa8b695ba3ed3e5fecefe27f3bd0edd56e47b57f9dd45b3ed906e57b13daadb6f5f71f7ee3765a3f3ef62748ed5fb1fa2f761ba7ed7e3be9f7e2721ee27a7dae3e87a8f713d9ddc8f6c3a93d93fafedf7717ba4dc8f63f29f527526cfbf7ddbdec7fe27e77b1b74f9a7adb9f726ece3761d89ed87cef6fbd30e9f689dafec9ba19f16c9bb4add06e4b69dd43ed07e77693d77d0fd99dccf5df4ef5ef67db49ea2edb76f7d45ea9e87dcb7667f0fa2f6bbbaaea2f54fb57f9dd79ba2dc7f67f516b0dd8763fe87d45f9ded7f506e2772fb (by decide +kernel))
    (s 109 (k 8 12 0x133d98ea4f4fbebffa0dd07593713b8ceccfd7fb41f3edb27573b318ef76193753763368bb97d92761f32757326f4cff2d8a7725ba4ed37d63b49fa6fcced73b41b3edd07593b25b4dec9fd3b33e33fa6f5732bf63367dba6dbeee4771bd45fd37693e77d3efdc7cd3a97ba4fd8f6336efb99dcd6d37afdd3edbf752b741f41e9f7e9b677d4dd3591ba77f4dd1bd9ad9f6cd373bd58eccfe93e9dd41c93b95ea8fd5f74db49ed964aeac7677e7dbb8da4f6ffb71f9dda6e58e9f7d7f749b45ed27ec7f61b9adba6e1faa3a67ac7d3de9fed276bfb98ecaed7368dd4aeac6d2ba7fd51e9dee5fa9bb38dd06e77b1ba5f4c6d93717b (by decide +kernel))
    (k 7 10 0x12dd57d2bdbceccee6ba79a67f49b97eae6d77693d7dd9bf4fb2efcd3a95a83aa9b8ccb1f7ddc8ee6ba93d4afb4ece3b3195fea3d93ed064add26df76fbdb3ebefe9f6a7db3fa57df7e9bb7decd669d41b91db26d63aafa0ff4bd8bfcbe8ffb4ee3fb33f99ec8e8fe9f6d17abfd97c77b5cdccf63370fb5dda4f52be8bf8fed06a0ec8ecfb72fd98fc7f54724f65f2fee836b9ba0eb26e276e1b (by decide +kernel)))))
    (s 78 (s 62 (s 143 (k 8 11 0x25bad3d9cfdc6db7b5da5bef3d38d39b7cdb3f69faa3f3dfbcee3b669db0faa74e3761d58db3f5a7b17b74dd06e33b49a67f2ff9deb27d7f527ee36dbd8bfb866ded27d932a658dd06db7b33d97dcef633ef3b8edd56dc3b5dd7cdb87693af9b96dc5f4e3af3f7cdce6dd3af99b7b5fb69ce1a83795b97ea6fdb7ea9d67fa6f5b76cfd4deb6ed63741b54eb6e4deaa664dc76d0fabfdb0c99b58cf9b92de0748bf19f40fbe75b7a35b38dce748b3cfcd3645d32c6994f3cf57fef3d7bd99765736ee676cfd64ea666ddc96f236e1d49ea6f5b7f49f30db26d47a51a93edbf79c69b79ecbe7bca9b20dce764b36f593ef9937abb953761b20e9dfd37ec9f4deb6fcd369bd5dca9ba4db875f3466d63735b (by decide +kernel))
    (s 123 (k 6 8 0x69eb6e3fe9ded27f91d7cfc97d53af99934d6da7a81f79f9c76bb1df6c36f9b9cdbe75b7506e776dbd8eed3766b466de7703b (by decide +kernel))
    (s 153 (k 8 12 0xefadb8ffa87d3fc6db6df90752faf3f3ff9a6d37a61b3bda4edb7a87f4deb3edb7aefd8bfc8f64b74db74db876ab2c766b741b7cebaf59f69bd29cdbb42dd075d31dfda7ae9917717da0fc5f5d36dbb49dd26d77aa9f8ef9a74cb72fd8efb2670cd3b67eaa7d0336ea4eb268beaa6d63741b64ec5f5f334ede7b13d7cdce6e47ac99f31df53736ee83795b91ec8f69b6cfd9cfc76d47a9b9633e6e4b6bbd3bec1fd47677d6dd8c75b7a69b32dbcf5a7735b9ddcbf633af3f9ada1f5b74ef5476f9b7ce9dfcffa9ba83edbb38c25b54ebcf6336a9d70da1f65ff13a57326c83719d7ccc98efec9d7ccdbb69ea6fd772a6d6372db58ecd7e93b41a6bedbb70ec3ea9fa6f553506e4b327547ac9a97671d4dcdbb9adc8eea7ab19e769bd79ed47e832a6e3b703b (by decide +kernel))
    (k 7 10 0x4ceaa64ceb6ee4bae1a4bb35ba9fd3766b2c6d63ae9a836dbd9dfc0e8edaef533aa3b4cec0f5936dbb51ea1649ce9baddb3ee3ba83f81e9b7cef22e49da675d3477517b61b79c69b51da4f5b7f27f75cbff34ec0e41c5b9476b1b91ec7677eb6ec4bab9f4cc87d54db86d77747b (by decide +kernel)))))
    (s 56 (s 142 (k 8 11 0x1b7af3f79ebded53a8399f653d95ea3ed53a6ff4ddb6f537af7b41eb3ed0b6dbd4dea8e79dbcf5ef717d7cfaeede7a9bf41ccfb3bdceedf3af3f79e986e67f05d75eb3ee4b6f7d6dccff7dda6f5b7ef3947a77f37ea6edef6dbd5dd987703b17b8becd6dd3b25b67dceed37a69f7bfbefe33b3bf99fbcedb73cf5f3765b49da9f5b7b058d34c6e832a64dea9e29ebee3bcb9b9cdccf5efea3d67dc66e07761d4dc9bd8bda5f5f3e9fd4bfae6cc369fd5de9decefa93f41dbe74d3ae98ef6f3d67ca9b4dd9bed77a9b94f71fb (by decide +kernel))
    (k 8 13 0xdbd67f94f4a7a93d41d07b37ea3fdc3a7fb95da7ee63b2d907a5bf9ad9b6cf7a9fa4b41752fe61b70e977d77a4db37d9ded73713d82fc8f507b17b19eaee3bf9bed4f33ee83ee9b91eba7e6b3ce54dcb75c3f17a2fb05d37d8bfe27a97b8fda3f53744e3fea3e4bcdbb2dea0e51dcef5b74d62edcceda7af394f3dedf36a9d4fd41f74f9a7547669db2fae7683717f7dcdbba8eae7cf7b2fa33735f79dd07657e9ff8be9be3bd97753fb33f51dc66dc3725d8fc9fd37e9dee836b9f82dd56db7b17f99ea4e9dccfd53fc0ede76fbdafea4f4c3546e2f6dbfa0d98762f29e79f907683b17b30cdbb9adb6f527aa3a076cff82d9874df27f5a7f05b8feccfe3faa7b79dc7f66745edf3739b (by decide +kernel)))
    (s 116 (k 7 12 0x1774cb14fe2feb1d42fc0f6a3f05f58f9b6d1faf3d5cda4f6671df4bbe93d4dca3d3bd9b6d63653b8bda2e20dc8f5171bf527687d45cbbb45ec77de76a9b6de9df59f71fd82d9df527a77f51e9ff4b7e93b47d916e2f69fd26ea4fd371decdf6a79b7b1dd79dc7e4dea8f62fe939b7741d82c93d8edbaede733ed17669b51e9bf4d7717d79eaffcdf68b907697d8cca7b53ea0f5771ff5e766ff35c4db8ee956c6b681b (by decide +kernel))
    (s 50 (k 8 13 0x7deb27d37af9a333efc7369bd82d33d4dfb26e47aeff8cd986d07abbd5fc83f37dc4f5176a9b51e97667cf7933713d7beb4ee4badbf3bca3b51e9ffd7f6efd54ecc6cdff17d79cdbd64fb3ed1769bb34d9875f7a83f58fc66d77abbd37dc4f5176a9b51e97667c99b7dedc7cc33e75f7a83f9cc77d41f8a6d63719b25ea0fdf7f13d45daa6cb7699d9cd51d7cd9a6e5b6f9d8cc6ff67c99d51da5e4ce9dede7aa9f2dd9bf48b2ef50f705d8bc99d97da0ed7f6c9da0fc8f62f36f65f6a9d41daa7517a69b77dd86cd3aa9917a61b20da2f473e51d54dc66d37699d45e9a6df3a99a0b6a7b8fdaff663f35d82ed06bcdd9769b28f5fb5e6d934c6d33713d91cf39536a3d7bfc17e67a6d933aa3b79dce6e6baf3f58eb86e33703b (by decide +kernel))
    (s 143 (k 7 11 0x117ae1d9ad059e7a8bf20dcaedf3af79e7ef3d97fb86e33687d3fcbfb35fcd76ab3cfe5fef78dba858ff4bf60b22ee7341ee5fae1f9ac85d46c9fa0b72bb2fd9574bb22f4b7e6db41d96f52f1ef4db697d34da2fde7a69f37d90f683b91db2dc1622c69b36c93d1ce8c641d976d336bbd4bfa4f57f639f43eaefd47467527647b37ea4fdfba93f4bd956cc3677b (by decide +kernel))
    (k 8 12 0xa3d3bec4edf33bf51b36ed27a6f90fa61f3bf9874efe93b7cdb6ea3da1f4efb059e722ee0ba8bf47cbfd34c5dd4be986e6b6f38df1ded276dbd28c859d7a99f3bf976d17b03d28d9b6d076cfb2ae9df4df1b6d33edbd79d1d8dfa879b7a85b96e96fcdf1dedc3661b67ec8f51bb03a576f3b34d9b74d7b03d36d946d0ba778d3625b8eeaffe37b258efe6bd3bd57b9aecaedb772bd8bc69d30dcd7d0ba61aafed3d9ddcff60771db79dadf4b7e5590be39db2fda753fb71b9ad9b6cdba6b8b7a77b30db86c83693d43f9a74ff6a9d42da4f5772a7d3f17ed27abf90fa61b4cc8592fa93f51cf3b5de9becef6ebd4cf9dfd3f20ecbb733b37ea4fd073e642eb6ed27a6ff4cca79e76f7b (by decide +kernel)))))))
    (s 88 (s 62 (s 143 (k 8 12 0x103aefa67f2fd91da575533aed27a7ff4dce9f6dda6f4f3ea9a9fa6bf40d1db79d94f4ffe93f6dfb6f4d74efde76c9b26ed5762f3becdfa4dfa4e9a6e6f6f3d2ddaa754fac9b4ad9ef6074974676a9d4dc5bf41d9e75533cfc8ba79f7cda8ed0f6e1d63e9fee4bae1a8f725d69fa6e35da4ecdb73bd79fce7e47b7fd9decbee7345ee83741d34e9e64deb3ee736f3da8d19b64d1db89ed47e773bf53733ee77ad3993711b49ec974f70b6e73aebf8bd9ef4b7a939d7687b9fe9df51be9ba736a3d4dea9ee676f3b7cdd76e83ae1953b41a6b546e47acfd4deb27db7741b70d25b57ea8e79fbcf5d76f9b96db1f4ffa45d93db6ed27e85b (by decide +kernel))
    (s 123 (k 6 9 0x283b61927ebbd51ca3d81db3ed27abbd8dec0e51db3ee23687d43ea4e9dda4f6276f9b9aed06abe9ffd375469dfbe6e07b19b6dda0f657aaff7cda5766f557e7771dd42c87d8efceee07207537f1ba23733b3fea4f63369b94f6f3b (by decide +kernel))
    (s 163 (k 7 11 0x3cea37d2ba7fb8bec4e8bec4e3ffb1ecb7b13d3fdabed1f687d75fc6754f6cfd31ea562dfbced5f683b43ea1677ebcf4af3cf593e61b46dabecf76a9d3fe9074ffecfb57e9de3ff9e6d1b6e1d43daeecffb11f3ceabede7b11fa2daa765b6fbd7de8bfd5fa698ff6dbb6dec0f4b76cfb47da0f677af3d2ddc46ddfb1d867f3ba07713da5e97eddf1ded0f6a3b6dec1e81cf9d64d27b9bea9e74d19b31f9e751b737d7ccfbd64db27683717d2bd13d47db6fdd367fb3be987e33e799c3693b (by decide +kernel))
    (s 153 (s 150 (k 6 9 0xd3af3db0fde620eb4fe6b506a4daa6d53ae1adbb49a6b679d6decee9add56e336ebd95fb4e63c83d9be9fed1f28ee5fa7994f6f9b3fec46a0d6dd9ac9bd69dd26e6badbf49eb4eec36c9b (by decide +kernel))
    (k 8 14 0x5b76834e640ece7dd3b41bc2db6f6ffb17f8dd61ba0fcefd4fb17d77eb8697dd06e93755b20ebe7d9358f677a69f8de98fcc36c9ba4dd275933a6e6b749d70cdba234ef62346ee93b11f69ea6f5df73bb8bdcbf673466db7b4dd79dde7633446de7b03bc2dc4f65ff2fd8bed06e93665da4ed06e77755b9cec4e91ed37e936e9da4fbbfd7fb13b9ddc4691eb6e4dfbbe81dc96ebb66fd29eb3ede7b03a6f737d64c95b51e9174f3ec9a236efd08ce9d20dc0ed0f67fd69c41d74dbcf477e51f3cd8ffd93a45d25c79b35da4ecdb67fd79c9bf6debce51db6f5777499a7a7fd6dfba6da7a79d53cf9b6deb269add26d27687db3ea3f62fb67b7cdbaee2720f537ea397fad3b53cf3b88dd16d4fa83d47d92f4f3ec7f63edcedb7af9d34c61d25c79b63d9aed27685b (by decide +kernel)))
    (k 7 11 0xc7a838ffa77d3cda37d77723d75ea0ede726ecd3ae9d46dba74cba5b95368fb51daff55f3ce91ec47e37af3b4ddc0f607a5bb57c61daefa3fcd372dd34fabe79d03acf6e9947685d9af907cd33a7e3336ed1bb03f4aeabeccfb23f3bd907553ee1b74eb6ed77751b (by decide +kernel))))))
    (s 74 (k 7 13 0xa749bf33d3bf986cbba7ff99ebafcdf6a7d24dd27503749da4e8676f3677b2ecafd5dec1e37c93b46d986e8b67bd26f927c93a5db69eccfd1b5463fe8a6cffa5df69ec1e4dc8dba4d986e5b66fd20ea1fcc36bbd41e936d1ba93b24d9b6df3e41d24c67f32fbef62fad3f28c6fb2edbef5a734f61f146cdfe65d53d9b6d9367fd32d41d2ee96f5931b6e93637b4dea6f60fa93b2eda6f693a5db41ec6f5376938db641b3fe977ec3ad3d4dd1bfa3d49b36d946cdf6a9b8bec9636f947c9ba81b37fa4f4b71b7d4f6e9b (by decide +kernel))
    (s 50 (s 54 (k 6 9 0xf9d64c61f37c87f2feadfcefaf7d0dc5bb4fd96f4b7a9fb29da7f50f1bed07719d41fc67473e5bb8ceb4fcb7e87b53dbe763320626f9df50f62bd30c81d29d92f50f29ecb769bb (by decide +kernel))
    (k 8 15 0x119d88fabe54ec6637eba6c9b661d63ea9ed4fa9bf9cd19f88dabe2ec79b37e98624eaa6b0ec96d53a6fb41dc675b7f17f57fc4647da36e23b79d54dc176bfb17fa0dba6df7a5bf14fc47623af9b30dc47553719bbcea1f537f19b81ca7d41fa9f50f6a7d8cfa6ecb76af87fa5bf24c7fd99c37b8be96fd4f683f54eafe7dfa9e4bdd8753761db41ea6e29ea6fe2f65db3cdd8762fa8ff4dd17d9dfa6f63f725bb0fb26cffaa3a2ff05d92dba6c1bae9f69ed0682d61b9cd9a6c93a618ffa49d54c53b3fe9bed076dbd8bfbde57fc6762370391f68dbaedabf50f15f46fe5bf41da7f4c3e9bb31ea0fcf716fd3fec794f737d4dfc674a720fd373eecbb761d9cf9a6c93aa991b72db (by decide +kernel)))
    (k 7 13 0x14fd4dc6dda0d1ff82fc8f5b7703b82ea8f5b74aee2765dd46f96f507e8f90b747d99d4dd9ad49b2deb268fda0fd371b6d1ba83f34ea6ec6b693d41fa07547e8fb26da17503a93d42d936d1fe45b8bd9b7577ec9aa3b25f36e907d1b68fd26dc16cdf685d40c69d4ddc6749b6a7b (by decide +kernel)))))
    (s 48 (s 123 (k 8 12 0x125d8febbee83ef389ba9bf32fa67de7aa7b8fea7e4dfa8e4dea4ed9f496e0b69fda0c99d2fec66e73ef3b3eed0664dc46e67a39d2ac85ac3f71d9dfc16aedc96e27a7fa674ef5a7e85ba0dc676afeefd93d3bba2dbe6e3badb9e7267c9bb27da2da4f50fe6db7cda8f637aa3f67dc0f4cfedbb64ea9e4ccf3b51eb4e8febcedf3665b79ec67e3baa79936d3d92eb6ed37b33d53dbcedf3671b6dec675e76f3d7cdae6ecb6bbd4fc8dda0ecce69da4f57773bb88ec474db72bd49fc0ee57b1ba3be7dd88daeed9f697d8cea36e6faf9f9cfc964dda4f5f3e9992b6b9973b199f34d63edb6ed37af9d38da4f5f3eb9b4deae64cdcaf63bf19f4de9c6cf7a65b53dcef62318f50f4cfe3b753d9dd2bf88d33d8edd16e6b1f6de7751b (by decide +kernel))
    (s 93 (s 124 (k 8 13 0x6dd3bebf7e6b256d27aa7a77b1792b671b49e9b74ef6b9f8bebbe4adde6e97b17f91d65b7eea4f537749f89ea575276b9b9cec97dc321e4aed2fe2f671b92e8bf4abf41b77ea6eaed3bfa4dd2fd27ae1d89dcfeec7aa3f91d2dbbcda4f633b23b92eb6eecb71fb9aec7e83ecd7e93b618b7efdb43d9df527a7790f6b9b8fec1f52be95d4dda4ed0fa95a5fa9394726ecef671b4aec1f66bea390f71fd49f8d763f41fd0f74bb32ecd7d7336eecb677d32ca78dfafdd77d1fb5cdc7f52b779b99da1f4dbe5bf3bd4bd53c71b43ec5e45e9b6d736bfd4cfc1f4b7f07d3bda1ecf3b4190fb1ff87d33b49d90f57fa9bb83ea1ee57b2bda3dc1649dc5ed2b751b (by decide +kernel))
    (k 7 10 0x26bb23f9aed5fe3b70fd49fc8e8eca3b49ed9fe83f41d88dafee47b07f7ecef8fbb11fbcd997533e79a6bab9bb2dcbee0b4c7533f45d97ed56e37b4bf97d2fd32dd96e336efd31fa1f4db693d45d9174f71f74db5decb7a7df36d35b97ea5f4b71eee3f66f8ef6b9b70d9e75335074ffe65933e7992b71dd8ce9e6cfb66dd3bfa1fcfba93b8fe9dfe33a7f927679b3feccf6afee1d92da1ecfbb35d95dc6649d96ed736dbb (by decide +kernel)))
    (s 103 (s 168 (k 6 8 0x24f4dfa93f81dc3f64bb23b81d1dd3efbced47695d3bcb9d9af9b6e83a7db5fda374f3e79d49faff4db6b9b9aed0638dc6763bf25d49fae7e8367db6dd9c7673f05b (by decide +kernel))
    (s 188 (k 7 11 0x447607ef39273af5e726ee5bb23f81cf394771bd92c8dd91dc5e92ece638fc5f537e8fb8bebce46f9f6d93699d5cd1bd91fc5e3cdd06db7717d51ec46cafe95d32c9fb3eec0f52b741b5fda8f6aff1fda0dcdf547f41d5fd33b8bdb6fd17a9b99354fdf7745d7efbcee5f679d9ce9c7d93693d26ea2ed73705b (by decide +kernel))
    (k 8 12 0x79ecc64cfae64aea8ed93a71f64e997d1f679d4ad9e75736dbb3ce98f683a93b5cdb274cb6bfba0ecb7ccf4cf693b25b4ded06e1f665d51eccea0dc5edb7e9bd99fc8e53e9a649dbeece3b19d8ed97f51753e9adbcee5f68fd4be9f6dfbaf3b8debf7e0768fd38ea5ed5f18edb7b33f7eeb6fddfb05b81da574fb1fe97ebf6de768bb6debef60727ec8ba85f5fea56cffa33f3ed9df573ec98e3735ba0ec5fdb7edbd87fcbedfb693b47ecc7533e7992b71dd3cfbbf4d367db51da674f34e754fac9fb0db6f623a79f45eb26e5f6c9d2bdc4765fa79d6ddd06cd3749b3ed9df6c3ec9f32dcbf45bb41f9cd9e7c9ba7ff87c77f64d9c6d3778db (by decide +kernel))))
    (k 8 13 0xf9d70c87a2fac9f7cd05b97c8dd3fe9e6db76a3d4fd33d4cec66d3fabfb35db6f62f45f65769fd83d9c6df3b2fd6dfbce87c97d7cd976ce3a4db3bdae6cf3b03d4cda6f65fabfb6ddb4f677e8ba67e499e7741d3fec1f4db47646d9ff57f649b51ea6e99dbe6d2b69bd79d25da0cb9f3cce1b97ed0692fcee5fe9b6d2fa7f8ef677d45db26d37a8d9d7f19daafbcedf3679d75f9df5a7a8bb79d9e7537edbb2be9ee3ccbfd6dfbe6dc3625d6dfd07d37a7bb97eb4ed9378db43e9ef62f713fa5ec4e70dc4f5e7687d9aeb86eaff35d79db6eea367db4ced3f53f3cedd7b49d88d9af5276f9b81e99753fe7dd49dc0f50f6c9b49ea7f5176f3ba5dbcf673467d93ae19f7e93d79da6ee5f6f9d49ec5e95dc4ede7b2ff79ed2e49eb4e82d94ee0baf3f57ebcfd1765bd4ffc175e76d3b32dc8f62f3867ced8664ebe638dc16d17af3f97da6ee3f6a7b (by decide +kernel)))))
    (s 38 (s 178 (s 123 (k 6 10 0x4c762324fd33b2fd7dd97fe4b40f533ea9d8cd33d4ddd5fdf771db67dbe65cec6697fc9f53746697fa4e4cdb6ed27a33d54fbe64ddc77633b45b8eecc6d33719d7cea6ed4f6f3b (by decide +kernel))
    (k 8 13 0x103d81eb86df34ef517ae9b45ecbede7671d29ec5ed172e75336dbb70ebce8cfa6e40ed3fd2b6e99e7b2ff74d1fb53da6f5e74df6e3b79f4cda4f57367fd7dfb26d2b741dbcfa67d7320f533f25da0cc9bbcfc475d7f91b32dafedf7ac9f98ebefe931a6d1fb41d49d96f5176b9b79ecc7cd3207683699b6dda2f633a93f8ce90fd0b20ed2fa5dd4ac8bb4ddbeee33a65f4ced5ed73a81d4add06db7665d53d5ff8ccf3b97dbbf63345fe33b17f45db6fe9fb41f8cd41d91d947633476dd7683d53d4dd45dbcedd36cfb8eea8e8bec763ffaa7e332fed37a8ba332e640ea0e4cdcbece3b239d36cff99ebee87ca397f386d73b17f45c95d98ec6632da66db7717d4cd4bf8beafee3fb1fd92db6edf36bbb (by decide +kernel)))
    (s 168 (k 8 11 0x207b139d7af9b46e9162dc718fff37d41c99b6dd9f763bb05ad7266db7b33b7cec768bdbcedc3b13d7cda57dd341763f6a7b45eba7ccbb1d9337118fba7bd82f9ef4fb699b3eea365cdb86e2fb4ba0fa95f95fc5fd7f699d4aec46e7344eec7b2ddbcdc16df36e1d3bebbecefb23fa7fafebbd90fc87a77f57cafd5fd0f92774bb33ea3636ea3622d9f74b7719d9bdd0762fe71b8fdb6ed7767dd4cd3bf8cebe641ea66db769bd5fec7e49dc6f497a93baaebe75d3516cff6f9d4dfc775f31fee9f67dbc8ec164cd9c763bf4da57f11da6ecafe3b72bd7cdc66e23af9f4dda9ede76f7b (by decide +kernel))
    (s 123 (k 6 9 0x82ebe653ec17cfbb3bf89c99d5ddbe6d2771bd41ebeee5ff11f67dc6750754e49e9efe9baefda0dcbed27af9b4cdbbf683e9bda0fbe6cfb6dbb98ebe76ab745aabb45a9bb11a8baf9ba7d9f6e8ba99b7cecafe9bb11a3369b94f6f3b (by decide +kernel))
    (s 143 (k 7 10 0x467533ae1b81ebe637da675373a760be8bf4dea66d2b6b7b4cebbe4cebe6ddfb41f82da2f533386db76bfd70fc1670ec1646dccf5dfebbf70eb6ee0baf3b97dd175dfb0392b705a836cfba4edc670fd1760b699d92fd2628ecbf533739b88db27537adbb92ec1e70dd06d53ae18e3b19b82d41dc2dc9f57fe9ba4b6f9b49dba74a7ef3d97fc164ddc1768bb2fb95dba76336a7b (by decide +kernel))
    (k 8 12 0x155d8cfc9f5f7ef393772ff74d03d7cecaedf3b4b903b2fb4dda56f13ab7f77cefd3ffb86e5fb4f9533be97ed17e37386e9fab7f77c5bd70dddec876dbd49d57f46ebe69ddc17527b239f372dba5dcbf5c3f63d91cf9b37dd2f627ebf937b11a5f6e1f70ed3765f45fe976dbb70ea4f6976efd97fa6ee8ba5df37dbe6e676bbb8bed176477059d3ae18dbac9b22db6f5d346f467416e836b9d64cdbf74d41d5cecb6e0b68db79ebcf493757f4de9b6e5baf394772fb64ed175d34176ef4174df633ba0dc6f5df5de42cf3a5f693d75ec17cdf745da6fc1679dc175b72e7dd3216d1b747b74eaff5c366dd64d9df6072175c3f3bb2bdd176cfe43d4dcdbb83ec8fdd3741b79ea4fd4726f593af3b42cdbb92eba6d1b683d7dfb6e4aea2fdf7e43b5deb6e4bea2e7dda6ed7fb41d6dda16de74bee676cfb (by decide +kernel))))))
    (s 28 (s 178 (k 7 10 0x117d45cdbd8bc71b34ea2fde7a5df4cdae6e07a65f5cc65d3cdae74cb4bedd348f593ee98cba8bf79fcbee3f6a7b31ecee5ccb9d49fcbedb7e9993faf9897a9bf5cc658db6f3f53dbdece3a878cbabfb3be9b7e33a71b5cd2fb45ea664ce997d7f68dd45e907cdb653d38dae6db768bd3cea9f63f66dd3bd996d0fadb9ef1c6df36bbb (by decide +kernel))
    (k 8 12 0xcfd9af9df63ff05b75e91667fc5ecdbb05a6badbb79ccff5dc8bb41ec8e8beb6ed07a8b99fea78a3e69a6b71fd92faee5dea2ecd3aa7b82d8d6d77a8b9b7b178ab68dd42dc77533e41d74cbb9176f3d7bfcae53d9b6de7af79b7b17f6dea2ed9f72bd53d9a6d736bbd42eae7e07b05b8feba6d9f68dd6dfb3fcf3a8df5ddb6f59febb88b717b82eb3fe57af7a0b3e6d2fa7983be97d95fd2e8efc66d0ba1df4fe8b6ca769fd16fa4f4db69bb79da9ece3705d75fba75333ced07f2dd79c9bb3bea2fd333874b71de4ddc5f57f6bbb7bc5bd43fbde70ebe63cdb1f63ff4583be5bd36dc16d4f665b (by decide +kernel)))
    (s 83 (k 6 9 0x4174d3ef98e3f05d38fba6a7dbcf59faf9d75dae75e7693b5cebdfdc33df5f36d3b95dd4f5731e75031263edbdfdd3466d0baf9d8fe8d6a9cf3b82eb3ece3693d81c95b7cebcf4d3635f79e926cfb69bb (by decide +kernel))
    (k 8 13 0xbfd74d57d6dfb6f5e767db43ed5f5b76e18fbf41b6decae79eba6e83b13f70d13d74cf3b74ed0763b4e6db7773ba0ec4fdc33ce95ebafe9736ee8f705a2f6bfd79eba6e0bae9a836e9d4ae9476cbe69da6dae751be83d4dc79b8fe9c6e836e9b82cebb9beae634ea0f537506ce36a3d29ed07d27645b6ddc5eeffb1df9aed4fd53b199b7ab9b8edcaedd35ff657477e9f6e9d51ea576576e99d768dd8ecdbb8bdaff63736fdb7a71b9deb6fdd745fdb7aeba476e9ba0d9f6d9f6f9d41e9c7de7741a07ae9d9af9af5037119e76dba57b11d9dcd3b7cdbe7677f1df9acdbf8eebe63ffbcee57b1df67dd3ee77a93f8eec0fd9f6b9d6ddd06cfb6f7b (by decide +kernel))))))))))
    (s 142 (s 140 (s 62 (s 78 (k 7 10 0x26bb478a3f39d9bfb4fdfff1ff73c81b30e9465cf9475a7e99b36f97f5cf26f5e7699903703b79ea0fd773df653e71b4bea6ea8ec7fdff6e790365bd2bcfff4debced9fa8bd79dd66df7af39ef4a6c836a9b38ea2f4c36f3d99fca67bdc0f6bbef7963496e07b23f8ffc3f6676f7a6b6f9b (by decide +kernel))
    (s 128 (k 6 10 0x161d94cdbd63d55b9febce73cdbd79c3dd8bec9620dac6de7af3d3cda66c9f745d96d29aa3a99b7fdaa6d8fb03a2fb25a4baffb6dd947d631b765b147d736c7d4cdbcf6c3267d53735b (by decide +kernel))
    (s 148 (k 6 9 0x72eabf66fea9b54eac6d1fab1f87fd0f5ff6dbfb6ebeedf3a83f53ca7da2dbcee9f6f3d72cbfd79fbe6d37af39b7ef3d7cda86db7af9d79dabede7b1fbabeac74dbf25f7fed5ee7f725d67fb6e79ccfd43dccee076f7b (by decide +kernel))
    (s 88 (k 7 13 0x20f59f1b75f3577de7a81b7bdc5f507ea7a3f6c7d49fc8f51f747b67ec0fcf7b03f7cd17b67ed1fdf7683f8bec4ecdbaf994f7a5b1ee9e7e4baf3d89d907d536d3d2de8f7cc33ced03785d3cf8f7cc7a6d8b7e93907f47d7bd25b53c41b99ec4fe4b16f4f329ecc36f9b43da4f4a31e7cbbb13d92c41b54dba7453137d0374dba7ea0640edbedf3b17f8fdcb75ef4e688ed16e4b4cee27af79efabb9a73fee8f737b (by decide +kernel))
    (k 7 10 0xa9d7decb6a7dbef493ea9f67dba757720769f29ee676a7d5dd17f79ecced17a49f7cfa06c8da4f667e5db43ebff65f74fb8fdaa75032075530f6de7af9fa2db6f59f396def6ffd25c99abbe47d91c87f43ebcee97b2fa3f6a7ba7ebf7e9fb0fb36ec7f49be81b88e90626faa6dff6bbb95ed5f68b48ee5f3e764baa9b9fea8f6d7b25b9cdc0edff74dd6ddce76bfb33faadbe768b6f3b7bdd774e3b03f72dae764ba49f3adaa6d9f751b (by decide +kernel))))))
    (s 80 (k 8 13 0x99d81fc466dec46b2dc97577b57b81fccf5eff03f79dbcf667e5dd3cdb6ee536c7d6dd65f7bea67db7b47f22fd67cf3701b6de9e7d27acfd6ddbcf59f1e6dd327ee07acff79cfbd6ddbdee53725d63eb6e92d65bb6ed564ffba754f703d7bd9ef5773de4febdf4ff693f3cdba66dd9e753faf7a076cfb94dd76cdb66dd1ec35a67a6dd7bdc96e47b339b7aa79b7abbb8fdcdf6673deecb725d63eb6eebba9797f68bd2ef87743ba71b9bc79b4fdd3f5776f3d7dea7ee2729ed27a9b8df24f507a79b4cdcaf57729ee07b25b7bdca6df3733d87faee6debeeecbef7d67fb6e30fdb7dcfb17d6dd936ea36e5b5dea37eaba5db69eaef65f69bd69faee7bddb764b36ecc3755d87e96e1ed9b61ee8d6a3e9b692de86ceb717d2efc0f53365dd1cfa66c4dbcf52f566e03735b (by decide +kernel))
    (s 116 (k 5 8 0xe5d8bd29d9beccee2fe81db2fca645db6ee1ff5dd8bfb4f5cf675d49ea6e94db6edfb6dbd45ca79e7b1fa2f6ffb (by decide +kernel))
    (s 92 (s 128 (k 6 7 0x1cfa41d92fb9f62f556c736e7d6decb6eabb3fa5b40ef0b6a99ffb47d8bdb6fd47b43fabd03ba7ec5ea5fa7752f4cede7735b (by decide +kernel))
    (k 8 13 0x36ed57e3fe87d36fd57e8f66dda3d25b12eb9f4a3711a4ba6dfaeda9f67faf7b30e9374eb6bbb7bebdf5efa71b26dd16defb4fd7bc71b23ea1fcebea7d42d8f6e27a8bda7faeedef1b6eab6f9b26ea2fd77af9faafc5ee23b25b54d987577f6d90ba85d45e9d6cb7651d8bea4fdf3671b26db96ea36f9d7bf9875f3e8d977635f43e987df3ef7d7cfaa62eda9f5331d6a5ec0fe5f45f547adb8376bbb7bc39b81ea1fd9f3e76072eee07af7b30d9b6eab675d7cfb3f5ef22f6232eecf31b6d1b496d53ae59f329e8ffc5f527efffa5fbff5f347ed77717daceb6ed9f6a7d4ccfb9ef64dbb2da2f53f187dffaa3f51e9dfd3f45ee97b33d79dd57517a4dfacda66aedc0ecdb70fdacec7f6672fecb7ab7f51dc0ee6b65dd26e9b6c9ba4dd36da7e38dc7f5ef1374bb76dd26d59b30dbe6c9ba4dd45e906eb3693d7dfb9e79c4da4b146d5369db (by decide +kernel)))
    (s 56 (s 83 (k 7 10 0xf9d4ffa0657ec4e41ea4e47cf7b67e98fdcb697d89fbe75ef681b26dc4f5f3af7b40fa76df3abbd73f946e2fb53d7bd03b67d2fd89ce7b94ec4fd0f2ef5ef6f9b41da175cff17d94cf9b89fc0f5f33decb7729d0fc9b90f497607af9aa36d3d7febdee53703d80da4ecf366db (by decide +kernel))
    (s 146 (k 8 12 0x1df577e9fd49dbe755310fcdb21749b6ffd94ebe6d3b653b36ebe649f9b75f324fec3681d36eb6e94ebe6d2774bb6dea16df764dd49ea76cdf6cfd46ea7766b68dd36fca6d3bb4bd94fbdedf3661b4fea4f5b7747d49fb3eca3af995f586d3baf9f21dc075b7ef990b6fbb54eca7df324fd27b29f7cfb4ecdf68fb9ded7640c39f49e9eedb7f29d7cda07577adbb99e90f6536f9b67c53b40eb3e99ebde7be90694dbe6cdf683b54ebffd9fa79d36fca7db7733d94fbe6ecb693f99eb6fdf33efe77729d30ebdedefaa9d49db6edefaf7d94dbe6e0769bb (by decide +kernel))
    (k 8 13 0xdbb299b7a63b7eeb3ed1b25e81eb6e4feb6e9adc3f5cb6d3d9bcf9b4ddbaf607af3b4de88e81fd5ede7afda576f9d69d9bed7fa45a7333f6032367cea76d77a61b3b635b4dea6f4dbadbb75ea7ee53703d6debfed9f6a3d75ec3ed47affb4eda7757744ed37b73f6ded1ecdbf01baada77507e93d4dc8d893af3d7cda0eebb681d7fec0eaedaffcdf6f9d30dce751fe45b26dc5ed3ba0d8f7aff903aa9a67276d53acfb6debdeeff69dd89dc0626fbff5e7a7bf7fc6db4ffa7681e9b7d5333edb7af7b4febde94fa7689dccf5b7ea9a03755b7beaa7e073e699ed36bad29b80ca9d94ea067feaa6db76e59f3596edb6fbb (by decide +kernel))))
    (k 5 7 0x5bd22c47d45db1f5336dbd28fac7473799b7fea0f69f3de46d29ba6ed47eeba85f42e976c0d8a6d336a9b (by decide +kernel)))))))
    (s 128 (s 154 (s 77 (k 7 9 0x8be9df54322e3efbcecbba7dab3a95b9bc99b38ec9767740e3ed9f7677e7dd45dd3fcfba9df79fa8f5ff733bc4daa6dd7a7fd49c3bf79dccf4dbf31d92dc5f4a3aa19b767db43dc97663e71b74dd47667f3b93fb23a67f1fd92dbaed1ba95ab3b25d91d9f6e076c9b (by decide +kernel))
    (s 95 (k 6 8 0x41ea4f6076eb9773ff5d72e759340edd7b038df725b74e9ffe67ebba97af3b79ec965ceb2627dc0ee2f66bd79fc0fd431b7527abb8bb146d2b699b (by decide +kernel))
    (k 8 13 0x4cf5d3ef3f3eeba663cebb7fe9af63f733d92dd1f62f6dbb51ec8fcc7ae9d3efa8edff73bd3efbded47b17b3ee9f74fbb89b54dd574d7eb9b53ea8f4fb6e9b79d9f752ba8d9e7adb8c76b9babeaa6eb3ac9b81dd2f62fe87d99fae7dff6ffd8bcbbb51eaa7547ee7b50e90e31eae6d1fa5bf41ca9b6dd9f7593703b54ea2f533566d53b03d63cb9b6dd9ef54fa6ba6322edd36f3b29dd3eeb7b1fd4ed71b64eb275d7743d73dbfeb9da7f677effd4ecb9f74cc99b76c7d4fcebb74ec8e73faeeec3771d91ec9e75fb27ec3725b98ed8651ed2fd5faa3d99db6ed3baf3f3ded0ee07773b8bdb9f5cfaa3f45da8f533a7bb35ecff6974c6d176f3b5bea1fd6fa9db5cfccf5d36cfd2dfc0fdef28f62f6c9b6ddb9f68badbb5cfd175d3703d91ce7f54daeee9f677b (by decide +kernel))))
    (s 84 (s 139 (k 7 12 0x46f55fa8bb49c99d2de9f6d4768fd9deb9e5cdae7707f25b8dea8f4bb67db8dea2e7dd47d8dca3b5dc77bb0da2f57722f5cfa8ff3eda8ed77b83f79ec56d076e7d6dee0ec9fe4dd8ada0fdcfadbf51d0391f6e7dc1cf3d8ada8f5d367db29dbef55fa8bb81ec6e51db9f577677ba7da3f50f36f50768fd29fa575336a3b98ed476376bbb5fdc0f677a8b93b68bd6dfcffdb7b33b81d31b8dc9bb (by decide +kernel))
    (k 8 13 0x1f755fb37f7dd9f768fafbb92ddc76aff3bfc1ea0fd1f25645da5f4d3ab1f47da8fdefae797767db8feb9fd47aaf9f7653ba7da5f55f3efd7f69dd7df93751769dd99fa5fcfb697d3efc7f5176f3d99fbeeea769bb3eeafe57ecb6a7dabf5f7e97d3eddc6d7faa39273ff537753b63dbdf5e7eff937f85d5fd55d79fd464ccf3d4fc8bb4ddcced7fadbd7fcebd3bda6ee4b683d3efa2e5dc9bd4dea66d37aafd3edcdf4b718edb7a83b45dbcee9f73fb42e9a63beb2764be9bb38dae634ea1667eb267dda2e42ea3fd17adbf79c9bbc1da2f5b7b25bc1fae6c7374dd9fd25d7dd31bb9c95d7dd1fd9dd3fa4b69fd99dafecdfa9faabefb93fa9fd91dc7f6f736ee4b69bb9fee67e9b5376d36f7da1cf3d3bfcfedb7af7d9dfd56e67751b64e9be9debeed2ba99b98dd3eeaf703b (by decide +kernel)))
    (s 74 (k 8 13 0x5bd8ffb9e3dec0eea3b719e7a5bd81dd975cf759b94c79b7dea8e81d43f81ec9ed93661d7fea2fd1bb43f7ec7dba7d9474fb4a74f3771d43cb9b64d25b8aeca664cfbb3ce96fd931ffe9fadb9fb6c7b43eb2664ed3fc9f6c9d4cc7bb81da4f4ffaa1b5dd29d79eabfd473a6cb7729d74c71b5dea1ed9345ecef703d37fae753fa93d1ed9e6c8b6f3d3dfbff4f745ec9fb03b4cdafece3a7df38ec5fdd3671d30fa9f593f03b30eb6f5e747fd77a93b8bdb6f59340ec7763fd3efb27d8f679b7debfe79ea4fe2f70393369bb (by decide +kernel))
    (k 8 13 0x1fbafb9e7b1bb45fbf7517ebf9fbab9f8bed3e79dd675fbeb9f73d9dee0767dd3dfa2e94ebfed8f74fd5cfd3f6876b9d92fa36cabb05adb4a7cfbae9b4dddef69f1f7dfb71bd46eae7ea367dd7eda9f53726f5d3b3bb8dd9374f346f5d3705b45dc9f64b27ee2f725d46fd3fe4bb2797f759da7f8ee4ed55f6dc9bb81da6f49b157d7fab9f94eae63cd9aee53b29d50dc16d8f6bbd92ed3e81dbcf62ff03a63aa1d38cdbf99d9c7667b25933286e7f76db4dda875f7aa793fa93b50ea2ed33076d9faa1d94fba66ddc96dfb69dd4ffbcfdcfb2da7ff47a0774fd9bfbcfd8f727bc2d9f76674cf653ec99f769bd92da6f50b67ddc2cf7d92da7f4f3ec9a67efbb49daff667ea3d91fd3edcf679d26c9fdaaeb27d733a66ddceed17af3f5dd4bd51fafe6ddb9ee2f67fd4dc9bd3ec93babfb1ef3366db (by decide +kernel)))))
    (s 116 (s 139 (k 7 11 0x4ef563f47fa1eb6fd2bab193b34eda7b3fb8fdadf5375efdb7ea3a2b6cfd8ad59d9fc81d4ad15b99cd3b64eccf63fecfb75dcaf55facfbb2ea5762b729927725d4edb6ee3fa9df89dbf6dfbb37f98eceedfbb31a67733da1fa8fe376eba1f74bd3aea2ea1fccee67af3b67ed97d2bb65f94da86d73b43f3bec4eea7af3f45f8df4b7f65a97b39b51dccee3f6ffb (by decide +kernel))
    (s 149 (k 6 9 0x27f653f29d75fbaf683705f69eb9fdfb6a9d5dfbfecdf695d79fc4e8aec4fd9346f5cf6fdb5ceccfd77ee7f7bea8f547b41ba5daef5272c64ed33b8fdbfecfb729d8ace5a9fb29f4de927cf3577e2b695b69eb9fdfb733d5dfc7fdff68bb (by decide +kernel))
    (k 8 14 0x267b0ff5dfb4f5cf6f39ff1f7dcfb0ff7fc8bb40eb9f63f1b6e4fb1fa37afdbb2ec7ea9fd4f63ff33b87dbf75ff6bfb4eec3fdff53ee53a93d4edc3fdff26eceba9dabbb15b8fea8647ca1d47c53ba7dbff4fff0fd93dc4f4d7e6bda9dc165bdca752ba43b7ed9decdba95a53e95d8ada764dda2ed1fb15da7ea6ebddaa6d3ba81aa7f4fd9bda7764b727ba7ec9687fc976376afd3bd13b7edd3769fb41b4efc7f5636cfd8fd4ff94dbfecfb6dbb53ecdf6c3ebf8ebeeba37efdb45ea9e79eafe4fd1fd99fccf57ff31a4b6dbb3ada4f5b7b1fb58dbfee6b733d67fa4e94ecde3edb6fe1fe87d43ea2ee67f1ff5dfa6f697f1ff9aeca63edb6edff6ffd99e9dee276e5b (by decide +kernel))))
    (s 152 (s 80 (k 8 13 0x20bb3589ba21b5cfce65beb97e6b2ff66fe6df72d69b5cfc0f5ef36f64bf858c3e6db63ec5fe6726f57f3ffecb6e5b9cd9a6e67a53f99e9dee07ab7a6b1d6e6bb03fa7eafe87dd46ecb33f5e7456d73ef3d7bfd9770be6db7bec5641e96fe6f33edcb703d79fc5e9ad9a6d37a5d8db1e6eb3687d63ca7d43fc0eceb40f66bb35d4ac61b1efa1ee9b546e1fb65b4cdd2f6673cfd77a498f336ee0bafff7beb6ee8f76dd3cfa663bdbf7627a3bb8bca7d4cea9e7bdc0ed1bafd91721f487ed3b63dc0f59f693d4dfc4eb6fbf66ddd76d8fb178f7a4590f3ef43be71b95d9c75f7ebfb69eafe9bf8f7ce3abfd9bd9b6cf365dd43fa66d2b729b (by decide +kernel))
    (s 92 (s 149 (k 7 9 0x3beaef5cb4ced2bafdf69d1fb67c6fd72eccfe87703d9ad9d6e5bb1f9cfaf399f40ee6bafdb99ebdeea36d3d18fbff59f40fe6b71fd5fea3681dc7f6073fed1badbb36dbcf607f55f4beaee26daa6d3b6f7d49fbef67763bd8fdbdf553e959f7ecfb6dd15b (by decide +kernel))
    (k 8 13 0xdbd4efb975ffeffd87cdbb5ddcb75ffb33f87c93b6dfb3eebbb55f8adbcf5b7f03da5fa9edcfadb977703d82d2dd2dea7fe076dbb67d93762b74fb4ced065deb3fe07f1fd6ddccee3faa3d8adb6f59f717b8bec6e99ec5e79dc3f667e61da0da2fe83a93a4b70fd8bdb6ee2fb17d73dd0f66b36ed77761b45ec0fd6fa4d99f3de79dc3f66bf5dd99da2f4ff33edef36ee07b0fd6ddc5f61ff35d81db9ed7774fb5deccfdef2ef577b33b30dc0f577eb7d79e9b6d5340fe676f793b71bd6dccfd7bd35d5ddc0eecb785b3bdbff577ef78dbb17f4cc6dd4cf896ea366fd4aed962edbdf4db675b8ad55d2ef9164fec5f5b7735b81eb6e36dc3f62fefbaabf41d92daa6d3b6bfb (by decide +kernel)))
    (s 74 (s 100 (k 6 8 0x5d751b1574db677d36fbef533596c9b6cfd2efa4f607e93d81e976d33693d81ca7babda8f533f03d97ebded3f24ee07afba57ea7b36dca6d1ba9bd45f976d8fb3bd95dbefeaf715b (by decide +kernel))
    (k 8 12 0x1b750f27fda7af7b81e9b7df7ebfb21ecdfd27e6df53ebee36e90edef717d8fd37f45ea1ecbb69bb69ebce26cafa9f66dd53eaeec8b10759ff65d12faeecc3ecfd5dc8df8ad9c6d37a75a87b0ffb2dcdedefa9bf92f8f74df737d53da375776f7d63c93d37ca78ab6f3d49f8a7e07af7d49da9ece36f7d5fc93f9bd9b6e53681d12ea6fd37b37f1ed986e73679b8aec575f7693d22db1f657afb8df68b9f7abbd2efafed9fadb937715ba0dbff4dbed3d4dea4ed9f31f62f3cecdf641d3be8c6cbbe87f45d9ff52733e95fafe43f916e536a9b49eca7d7ff23acbaf7d94da4fcf7b17d5ddca65fdcdecdba9bd45e9dfd371becc36f7d7beafe81d9775efa6db3bdca6d0f699b (by decide +kernel)))
    (k 7 11 0xffd40c6d97fef7d3bcfff4ddc0f63f33e8bdd3f4dbb4ba3f2fec63b1fda7dbde30e9ded376dbb94fa8f53ba9fb22eb6ee2fa4df82ea76d03739b7fe937607735993693d7fc6df3aca3d67fa3fe9fedbd29f9be4dd936c53a55f67e84626d9375b7a53f94d906d3b6a9b (by decide +kernel)))))
    (s 146 (s 80 (k 8 12 0xa7ed1669ebdf68b6bbd7beafeebb675baeed96ee3ebbd99ec7ee97b17f2aeccf64fb17b1ed8e6ecb71fd69ebded771d6ec3687d4beccee3fb338835776eb156defb1f92f675b91ecce7bd65b30e9d67cf9d74db77592b2e6d2babfdb2dcdfcc3a87b4cdda6e67b1f9f3ed3d67ec0edb7a53ba7dc0f5b733fd771dee3fa9bb6debdf4db1dedefa9bb7cea361cdbe766fe7197fe4dbb2da6f69fa45b4cc99d26dcd76bbb4fb1cdd46e73693d7efb6fdffb71f22db3f5fbadbb9be926defa71d3ffa4edb7e79b14e9e6a1eb6fe6f703d30eb6ee73b85b38dc16cdb699da1ebf63bcdbfa7d9b74fb1b7533693d7ff9e6d7f703d7ee927d8f36edff4aed2b697d5ffd0fc7babff69da5f5fff65b69ebf64fd95f4dbe8d97772bd53dc0f537f5ff4de987d37a8db69dbdedf3729b (by decide +kernel))
    (s 92 (s 78 (k 7 12 0x89ed476076cfd29daef607a7fa1f36eceba9fb5fd9875f3aa987b6fdd30faef5fbe69b22d9dee77ae799f45f7536a9d7fec6e36dda6e2fb1fd8bfb6ed9f5d68beb6f59f799ba8dc4f51bebfa2ff39b8beb3e22fa7f4ef117cc36759b7b33f67c43f81e9d667d35b7fe9ae8fd9b6ee36fbd5fece681da2f51fe6df34d946c83669d93eafe8ffd87df3705b (by decide +kernel))
    (k 8 10 0x19fb2b91bf03f36eb9ed53b03d95ca7f36dda6c83f61d73eb6eb4fa2f5f36bbf36dd96d77acf98fa6fda1e96ecdb66dd47fbe61edb3f57714ee9f6dbd7ceaefdfbeb790f6718ef6e7d81d33f67cfdd73fbf74e339e67d03ba8dcaecc3761d9bfa1f6a361dd69fbe6df3b1ffb4d41ac3b65b37e94ea8daa6c7fa8b893ea9f7beaff5a72a643daff66f695b3ed8e74d7ef9f69ecd69aed96d33b1bf4adda6c73a87d20db3f6776b7d43fcde8fdd86d9fa51d3cc958b765fd35c4997fa41f1cdb6f5cf40e28da9f657f11b43dd46cdb675b (by decide +kernel)))
    (s 56 (s 148 (k 8 13 0x1b7a3bd47c6fd41dc0ed77aafb5dea37cdb25f4df20ee3f765d5ded4fe872bedefb03b7ceaef607777b81e9b7db7acfdb2fc5ec8b6f7d3edb6f53bedbda1ebe6d27653ba5dc5f5ffaf7a0766fb81e9b767369f9efa7db9cec0fcdf6d3d81d17b8fdafee2faf9977ed392baaffa5ca3da1d1fb6ddd3ecfbacfda8db4e7bfd5f55ff03a97751d69cf7f81ea4fdf3ad3b4fd9bee576f7d6dfc5e82c93f6dec7edb7a6dd18da0752b1e74db739b99eb6e7bdc0ed3ba6daa7adbf1bdc5f6071becdba61b3bdc5f5a7b3bbb4ecffe2faebd9fdce6e7faa793f74bd7bdc0ee73b39da1c93b81fc7edf369bb (by decide +kernel))
    (k 8 13 0x51d67eb3f4a369db57ec0e5dfbde49ea776076ffb34eb3eea3751d7bea76e83649d3ef9476cbf03d37f9bf6cb6ffb26d9374fb3ff527acfb29c51b67ebfebada76ed36a9fb2ec0f62f416a8dcd76c3b65b81ecd7e6ba39ba8db3ee6ba9594f6c9b9beceeb6ecfeeab18757fa75b81fcd6d77aa7a6bb2f9ff713a6775fd26e9f6b2e986e77687d81ed7edff6bfd89d987677ea7d9fdd5682dbded77abbda5fcce8fdc5f4b7a61b36fd96c1babbf7bec7e3ed9d6e67b5ff99ebdf697f75b9ddc5e6dea7f677ed3f7bdc16d3b761b7cdb6f66bf1fdaed9b6aeeaff577afbf53c79b36dd96db7abfd36f98fe2f3e6df3abfaeb75189b645d9acc9fa3eaefe07b17a3f69bd4de9b6ecb6f9b30da7f5b71f66decd6e0ba81b89ec7f62f703d82dbe6d3b739b (by decide +kernel)))
    (k 8 14 0x29f57fa9b927729f94e9e7cafb5ff7cdbded4facf88b69fd81fa374c3ef9b81e9b7d53687b7fec164dfafe73d11a6f729d64d9bf493a6db58fbe7d932074c32c614de46c7ba6dd4cdce7e2fa6dfb2fbe6d9fa51dccdaa7e6fa61d43dbe6ceb641d24cf9f36fac6ec3735d7cfda7e27a9bd81dce6d3bef9d58db27537afff67d39b81fb4f57ff39d64c9bb8fdd46eabb03daeec7edf3f71baeea3658fbe7d0fb5f9ffb5df8ffdeeeaba9db54dda6defb29b8feb6f537f03b7bfca7dffb1ff43eac7e076a9ba8d9b7607f03d94fb9e3cdd0f5633df563236df3739bb4ecd7d63ef9f4aeac664ed77e07eb1f4ed35b67ed46e73791b20db4f593b2b9b73e6b6da9f5f3efdba8c3dd24ca9f89ebdfdf3675b47ea1763773bd51ebffe3f641b9cd1fd54f94752b6c9b7ded1fe2fe41d54fb4e89dbe6d636c9d7eeb6edfbb3bf64ec7ed536b1d7cda76ec367db (by decide +kernel)))))
    (s 92 (s 182 (k 8 13 0x51eb3f5b769ddaeec56ec36cfd7bc39a67adbf4edccf65b567ec3456d7f699d6dec0ea0daef5b74ced77af3a67e9dda0dd86e67a83d51cdbb51e9f7d47a8bb81da7f5473cee9f687d67cf389b34f527276e9fb33f8adbcf4df6c7d4cdafee3f6ffd99d03d8fdc0f66becfb30ea1f52b703da5faa6d77af7a9fef9b43ebcfd9f3dfd3f257637e7ff7fdc46aadd37607396ea36bbda8ecb6de7b1fb7ffa2f4dbea399faa9d79dcceeb3f41aebb51b81da76d9fb4ff88ecced4f3cf54f3dede7b4bd4accfba6d59f79eb3eabfcb6b0dbeee2b72bb (by decide +kernel))
    (s 176 (s 149 (k 7 10 0x87d38d33d8fcd3b7ec5dd38cf7da2fbe7da7649d45c7df4aca9b69eaa630e9b6d0ba958bb6ffd2ecf78fb7a1b3adbdf627ef3d8ffcb67ceaee43fa56cdba7ff8fe9b7ce3755b7fdaef53f3f6ea372dd82ed56defb13f3eda76e3fadba5baa9f7bccfb79ed5fe3f3e6c63af7d7bea76d5371fd3efbe6eab71fd30ebe7d4372d92b715b (by decide +kernel))
    (k 8 11 0xebb6593b0d7d9fb2df41ea16eab70fd67fd5f65b557e2b6dbf5decb762b6a3b29da774c7adbd4edcb762b67db7becefcdbb2dacb69d953b2df8add56d7f6ffd9ced46d77a9da6767ddabfaa75cb4b6e2b6ffd96fd0699d15f54ebdedf3abbb3bdccf5ef3df6a36f9d8bc9db3eed77e2b6bfb89db6f4e3ed3d45ebcecd7715d41dd57de7a87f4adc574c3117d77a87ba5ecee5bea2fdb7713d99cbbb6decee79dd56de7b4ffa0cbbd46fc57c8b6bbd54fa3643daa753b67db3bdccf5a7a6fb4aea66d33af98a3a718bbf4f9ef1d6db7b1793b717d8ad9f6d7f71fb (by decide +kernel)))
    (s 149 (k 7 12 0x28babbf99ca3d0dd1fb8feccea1fcd65dfa4f59f65db36ecd7d3f6f3d93cf7b51eaa76874cee07f35d54d69b54ed06d3b695d96ca9d7cfbcfdef47ed53afba23715b79ea2f59f703f6de9c7dff687d5dfbe6e67b03f5dfaffcffafff6dd86ed53acfd36dc0f53b69fb37eaa752ba51b7ccf3db5fccee831f6dffb2fd7cda9edef751b (by decide +kernel))
    (k 8 13 0x1cfaf3953eb7a67a9dfc2dbdf667ebbd8bda665fdaef677a9db8aca3d67eb6eca7693d5dfbde42e8e64cd65b96ed67e83456e83a9db5fdbeedffb2ff4eedc7dffb69babdccfd77adba2340f687741b5bea8ea1fcbe8bddc7697ef3d7ffcbed4faf7b42e96e38c4db43e8f6db7aa7d7bcf3b38ec0eecb6f3d79ed66e2b6dbd87c45d81dbcf65f566ed3276e87aa3f6dfd5f60769fd51eadede7677ba7dd1f687f2f953af9d7fec0f5ff33ee9f6f7aa36a9d8bd5d9f3456e07b4ff7bc9db3edb4f4df687d4ed03db2da66d7f71fb (by decide +kernel)))))
    (k 7 10 0x223b179a7f33d9adbe7d0fafffb4d51b7be9a7de7e959e7af9b8adbff5e7b4ffa1dd6f66f26ee07a8fd7cdb4ee53765d36fcd68aea57cf3759f81ea1eb2c99ba7ed874e3671d99fcd6db7a9bd75dc5f5e7765b3ee9ffe5fb33b99eaeee2b6f9b53ec0f6bb6d3d7ffc3ea7dbff60745ee5371fb5bec576bb50f62b3e6db7b33f8bc77bb0da67667e7fd3feaeee2f6bfb94ec5f5cf34ee57713b (by decide +kernel))))))))
    (s 126 (s 128 (s 121 (k 8 11 0x133da2d75d3efd26cd3a9593fa95f3ee9a6e93715b8fedd7e93b15b98ddc7553e65f2ee9f7e5b6c9b8bea7fe6f4c6b6d31d9becbe8cd9b7e37b33a2f2a6ccb6a9d54eccee2bf37dabecbeeebea9a3367dba6dd37533a8bacb70392baa1d45fe16d43a99fb2dd3fdb7679d4ffe17ea7b0395376dd99ca79431f6a4dc66d4fb03f8fdd2f527b45b9fed1f68b74fb53e9b7553196ecb695dc2ed3f66f74bf9fd73ba4ec6ed3f717b94da9f6b3b2f9332e7533257f0372fd54f9f6e9f74fd5cfa7fd6faa9f4fcbfb45ea7e97dccecfba95a4ff4bd45fa563ed2fba7f9af69ff61a932a7e9fa9593f733b8adca74f7e9b9b7a69da5eae6cf769ba3faa78ff0a6ccba95937a95d3ddd8ee4f156ee7747a2f735b (by decide +kernel))
    (s 115 (k 6 10 0x97ed3762f6b9d8bfdcf553735b8cecc692ed2fe5f735a67a83d57d35da1d35d99da8eddf749d51fccfe333a75531f7d47f35bb9dc5edb7725d83fccf5534d7e3f6ebb92ec6664ecef547f27f87dcd6d77b49f9afa0f4f722e9afdcee2f703b (by decide +kernel))
    (s 109 (k 8 12 0x8cec9762b326e33a99d99d19d7dd996e2bb33fa7c7dba6da37667ea9d4ad2fba4e9ef65f536e33771d92dc5edf7abffa2e9efdf7f33937665db6e8d7ccb3eee7fa6bfb1fc96ecb73bd50ecee41dd97d37a9bd9dc77b41ea86ea774fb9bea875f7e79f4fde66a7ed2e22d49b27ea7f607e9b8cb6a9b8cdaff52bb4fb4ced97e9ff65d92dd2ee376afda7fb1f4afa9bb4de997edf765b8bdca6cd3a7df46fd976634ceb2ea876a774fb94ddc76e3b03fa7fb26ecbb29b92dc3fcbbb4fa93b49d3bf9ff4f70a6ee76efaef74fda4fcbee7fb51da7ecfee0774fd32fc0fedf761d74fd6632fc969ddd96e2f735b (by decide +kernel))
    (k 7 9 0x8fedb75f7735a87b1bfa1ea8e4dec968fd9a6ddf669d7dd4bd51cfbd92cbfbbaec97d4f1c6ecb74bd8cfa9fe97b25b4fdc0ee77aaf8abb479276bbd51d1bb92e9976cbf27d4fdca6d1ba8bd4fdcd6e07725d57d25d8acfbb89d75d41ea4e45c9fb92c93da7ea36e77a9b8e3e5bd4dc8b8cb69fb9adc0ed93717b (by decide +kernel)))))
    (s 138 (s 146 (k 8 13 0x9bd8cd3bf7ffd175cff2bac3f4bda4dc5ee77b17f99ca3d77fcaed7772bd97c9bd99fa6f6776ffb6ddcef6f7f49d97d3b93f713ba4ecef53fb659f3749f38db26df3abbf9deb4edb7aafd32daef5a73ffc8baa9f67d9af57fe9b9b7717d7cd9c6df3aa1bb2dbef5ffa93d7cdb4ed8fa9b9b7677d57c65b7cea86d27adbf7cc95b4fdca6d53abfd69cf9b54ec5f5b7ee7a936bfd89fbe6f1b6afd7cfa3664daa75f320fcf3669da4fd3f5536a7da7c79b3edbe7693ee786353e49ebe743bb57a93679b4fda56e83645d94fa067fea4f62f586e27b41b7cdb9f5b744e7cfb6f6272a6d2b6e7d6dd1fd49d13b7cfc7f55367db8feaef62724ed736e1b (by decide +kernel))
    (s 62 (k 8 14 0x257b6dd49db6f59f1074ef3cfd9f3ff57768db8fea8fe57af3b73daa6e23b41a57afba23f91ba0eb9ea7d9e6de7adb927a9bfa7cbfa3f65dd89dbe6eefb29dbbfbcecd3ae7b69ec4e7cda86df3aa1f9aec7ed2ba7bf79ebe6edb717d7dd33da6fcd67fd9ef51b3cee27aa7d79dbe6e936b9b46ea8fe37f1fd54f9df693eefb99fcd7d77f33d8bfd368bea2fe57a95b9adb4edcf72fd9ad17d99ecbfe2f536e6b5eee2fb49fb8ec5fe93f35b97eca6cbb6dbb74d917693e5195fa81b9deb9fde7566de7b4ff94dccf54f5efd27a83d49fd7699d976e97abf8ffea1d69dd3edf3719b (by decide +kernel))
    (s 74 (k 8 15 0x177afff53ebced43e9fd95fbbe4fea86cf36cfd5dcf3d3ffa4e5dc5dbaceca6aefd0673c75b45fbee24eb9ecedaa6cf7b6d927e8dd5dea37d4374fb95ec1e4bc9fb95ec47db7b7bb7de81646eb9e95dd3ee23afbd6ddbef6c7a81f79ebeeb1fdd6e3fb2bb1b771b50d17b4fd9e6c8bb4fa27afff6dc5db37e9174eb28f63fb2b9e765db45db9ee9fa6bf22fadf48be79b7de9af4ef22ed27af3f37d976d1b6a9b99ea9e79fbcf5e7abb89f717ba5eccfd27a9bf5fca7dafdbcee3f6a7d89dbe6e936f9d49f987cc3b59d88c47b70d11d7cebce23db8699da875a7ecf97753ed1771fdbbebe6a7fa7ea4dc5ed7fb2ba93f11f7ddae6d47aa3d69c7fb6dea4ed27a6fb8bfb3f62fa798efe9b9b7731d32e927e3fa51bacda874b7a75f32ed66c93717dbdfd3e28dcd6dcf68bb53ce9b (by decide +kernel))
    (k 7 10 0x79ebee51fc1638ca9d4fc79b5cfbff5e74a688c1dfa4faef54f3e6d43735da2ecd67cea86ea3aa99f35b6e3fb59faeca1d53dcd7e636b9b73eaa6a8ecdfdcfe81d4ecd3b47ecdf4a76dbb8bdb9f62739f53b34ed07ae7f54cbbb9bec4e41c9b9b768bb74dbcf69b2bf653681f3aeaa6cdfabba8bf3bd3bfa3f5cf6a19176f3d73fa8653dbe6e33665b (by decide +kernel)))))
    (s 78 (s 62 (k 7 14 0x40f63ff4ff5fecafe1fb1fb8dd33bacea8f5c3717b95ed86e3fb75fa7ec1fe374af5c3f17b9adc6f6db717db0dcb6cd3aeff87ed36dd36a9db4cfff6dd41a3faf9b73ecd7e3f4cf553b35b20dd075d36dbd9afbe7627791b23dd875a7a519a7a45b34ed4fe5f2a6e936c9db0fc0f5b7327e07aa9b73ed2ebade46a4dcd6e5bb07a8fea3d8bfb3fdd3741b7cc43d51d3ba3f36f6a7b1bfa1c53b9dec7e51dba6e5374fb92daa75f311fcebf19b (by decide +kernel))
    (k 8 14 0x43e8e7cc3ea98ebe61d1ceaa632d9d7d03a39d6ddca7ca7adbf54da0745bf1fd81ea7fe5379186b6f9bc6fa7f633a81b29ea9ea4f9a6d03a9fd94daff693f03f89d1fb8fee46e0b3e6d07aa9b3adc96ce36e7d99fcafe2faa3d99dd67ccbf1fb99ea7f57f6a3d81fa2f4c3f9db1add26d17b35d54ec5eec3717d36ca98cb703d7ffbff63776db96dc6670ec6f69fa65f8fdcd6e67b13f9aec7ed53677d70f9a6a3ec0f69fe65f8fdcd6c43731b8febffe07acfb4fec0f5ff775b89ec0f677b61f89dc7edf369fd81ec7fdf3705b92dae6e27b419fff05a63f4dd8cd9975dfaff9b71b638db6f62fa77b1afa06e53785d34fd47e9fb7d88bb65ba4fb26ddfadba93e45db2d9967feb6ea4f9c6d3fa779b7b65f6de9d6a4d9c6d03729b67ea7fce3f49f3beb3ec6e9c6d036cfd54dd06e4b6e9b (by decide +kernel)))
    (s 83 (s 148 (k 7 11 0x13fb2bf7fed2ed0f4b75c33e753ff4fa3f69bf95c95b99ebae69c9fd7dd2bb38ea574f3a7da93765d70c71b21dc7f5f369bb92dc17543ef3d70d03d4dfc6e4fda56e6368bd29faee69cd3d49d27d81da6edd36a1d92fbbf5f3196dd3a1bba5ebcfcf7effd79d2fb92ebe6e9f727d92d2ff3cfa87eb3a87fa5ec4679ebe645fa86cb71e6ccb6e993f719b (by decide +kernel))
    (s 58 (k 7 10 0x207abbd4cda57d43b25f89ebe7e63196ec3679d4afa5766367dd74da2f66bf03f73ec5f65f6d3b92dc5f5a7f27d81dba7e4be53b8feb4fd93ebbd8debcee63665ba7d9f7623a79f4add275f751fe67496d2bb31b95dccf4b7b13a4bb2fb4fec4673caf903665b43ea2fdf3ee7d23fa06cfb719b (by decide +kernel))
    (s 48 (k 8 12 0x1a7a4bf8dea5760b45edf3b05a2ff43b89c47b70d03d7cea2f64beb9b95dc4f4a7703d8bf996c8fb19ba3dc9769fe9fd8cdc0fd374675276cfb5cea2fd03467633a6bb97dc0f63345e4fec47ccbe7da33f59b5becbed0f6e1d50ec0f54322ed2727ee2fa9f897a6391768bd4fc93b21dc4ed37a9ffa4fd07663e99b92ebe6d2b733b3ee94ea7ebe7e5faf9f4dda56df3a65fa4ecd6d73735d50c65d4dd59f4dea66d2b731b69ebe75f3a71b29dc0f60bad3ba7dc5f65f26ee4b717d79fc0e32fd3f4fb74b9a7af39f3b4ff3edcbee3371fb (by decide +kernel))
    (k 7 10 0x24f62fef3a073e75e72565cebe7d0326f52b647b4aeb86e63aa197327ee67695d74e94ee63ad3f97fcaecfba81f88cf9a336f9d3efcc752b705d9aec5edd369bb8fdcb750fa65f98dae7e07b1ff9afd3fdd36ebd8fec5fda76e9d9afd0681dcd76c36b9d95dc96d3facfd32d17f38ea7f68b196de7759b45eb9fd3f51632fbe6e33735d29ec7fdd3703d73d179d3f61a4b687d2dce78dbe8bd43fbef4f3665f1edc66ecb639b (by decide +kernel)))))
    (s 93 (s 148 (k 8 13 0xcfd46ecce81cffb6dc5bd22fc1f51b707d0fd95e54da2f63f51f62f6f9b99ebffdb745f5f36a1b77eb6f4fb70fd7fec7ed176e9b50e9f75d3a77b88d1bf77fc67693b41b8bdb3ee3fb11a57f19da5ec5eda772bd99dbfed07a7794345eb4ed4fe1f72fda0d4bb92ed4fe2f4d6db7707d8fd45d8bfa86e97a95f99ec1ee4b665d5fea86e336f9ba7db6f5f3637ceb3e760febfaeb6f9d92c75f51eb6e0df8f7537665b8cdaff5f3b19f9dec96db76a1b8dea6f607effb49ea875176dbb74dd96d27b0ff6dfb6f6ebf17b54e9f6e4bee1b (by decide +kernel))
    (s 58 (k 7 10 0x21f5f3e1bf7ce9967cea1e7cebe74ef693b29e9be41dc96ce3647d81ea4e49ea0ecdf6e7d9bfa2edd3683d4be996d33ae9a6be83d2dfb6f4e36f9b92da86e5bb35d99da1f69ff25b30fc974cbf2bd74d91f64bef9f32e927ca33a6d0f68bb50ecdfcbbb4fa07b1bd9adafee63699b4adc4766b4d7543747d7ffd3e4cebff693ea9b9ad9df553ee1b92dbff63753f5fff1bd9adc96dd3711d54e91ee3367db (by decide +kernel))
    (k 8 13 0x6dd8bfa6636ea2eccba6db23717da0c8bd8cfbe6e63ae9a4b4d6e9f63dd36fb86e2fb1bdb6dcd68feba6d43adbf7ccf9d8fda67543197c7b719b50e9c650eda74e3791b36e9c638eb86c8373bd45ce9b92dd96c73f33d9aede62edc5f60f47ea7d98f62f3e7d436a1db4ea87d33717d8fc77d4dde37ce3a8bdbcdd3eb2ca1b36e9c699ec1fe3f53ed2b6f9b92d95f50fe7fd49db9e9becd7d43699f98dbe763745f5cfe95fb0dc5f5c3ef9a93703d45d1ffacecbe8ffc6e99dd474fbf2bd73fa56e2f749f9ada576ebb05a07761da4d17f89c95d89d33b23ea57d17ae1af3765a3f6f9b92da2f4db4175df735d82c95b98dae6d73b17f88d2dd92d4bd51cdba676f9b3eec5f4fbb11b43ebe6c7b737d8bfc46a4c8bd3beae7d0f6f9b02dd3ecfba6df88d17d96fd4765766fd4dd33b7cd91ee33661b (by decide +kernel))))
    (s 103 (s 58 (k 7 10 0x41ea07e2fa6590fadbd49da3e40e9be41dc96ce369fd92f9df507e8bb6dfc6763f197e33b25b75dba6e83b4ff97eb6fdc3757d97fd3688ca9f8cdbaf66badbb74d9f6e3fb0797fb11f3cdbbf4cbe49917f1fd8decdecf3737d4cdcc6ca3ae1a07b41b9becc7d33725b45e9dfdb7f35d3bfbaedd3695b (by decide +kernel))
    (s 148 (k 8 13 0x141d2eecd681fc1ede7b4ff8bd1fb6dea1f51768bd70c9fa07757d57dc0f553ae1b87dd3f69fa99b8fdcc6ed3b4ff51eb6e46d65b4fec0f51b775b4fea7f66b705b64fbbf5b755ea9eb6fe6b765d54dc5f5f73ae81d75b8decd74c369ff82de36e1fafb9b7ae1f20d9f6df7adbb1b36f55ff4fb75ea4fe0fb03b4fda56e4b725d3bfc5f4b76efd2fedd64fda3ed3fa9fd36da0ee4ba7db1efc66d17b65f87fabf6834cf6df596e2f69fd9ad3b95f47f55f28ee376efd9aeb6ee37f33d41c83d57da6f64bf1992774bd51fa4e8fdc5edd76e9b (by decide +kernel))
    (k 7 12 0x13fa71f9af8d674fa4f5736e9d4adc5fd73a99b75ebbe8ceb6ede7b91b9ae9a6bbfba765f741a9f6e18fb6f3d51ec5ee8b40f62ff4db47e8d75b7717d75dba6e6bac9d92fc5ece3717d79c65d36c8bf43fc0ed73639b88ec0f5df52651ec0fe37f1f933731b82e916a0ea4f51f116e9369fd75fc0e87e9de81cdbb9ad9f664fb876f3e99b92d9974fb1df537e7d90369bd40e9f6e23719b82ebee79d65d4bc9fa07717d1cebfe81da4ed73661b (by decide +kernel))))
    (s 143 (k 7 11 0x27f6331c7d17a9ff74ec5fe536a1b94ea87d73a99b88ecafe074ceedb675dbdca9d74c5db79eb9f6bb731f4cdba75333e75734c630d9af66bee9a631d6e6769fd79fc47e6ba61f94c55b96ebe7d3ff47ba4fca75d3717b4adae74c3ec7d35ea2fceb695d99fae68cc61b96ecd67cfc674eb695d30de46c8f6e9d5cebe65cea56cc36ffd4aec6679dca6cbb661d5cfb86cfb729d4dfb1f60f765d82eca64dfbfee0bb17f4debfed3f703b4aec17d7fb4bd4fd9d67cda8fe2767dda3e9ef62ff61b4dcf9b8beb9edd7725b (by decide +kernel))
    (k 7 12 0xffd6dd25f95ec5fe3334f5fff4bd69cf9b35e9df62f7199b76fbd6dfbfe83d03d7fcf9a2f69fb5febef5b745ee6ba6d9b7f0fb70dc96ce36fbd45c9fdb2ec3fdb7b19b02ddb6df3b17d9dcdbb1ee9e7dff0f74dbedbb4fdc96d4368bd7cec66db7ae9b7deb86cfb70fd6dfc475e772bd83ca9b8bebe6e633a646eaa7cf3b31b7dec3e57ec5ee4b6e1b88ebff4f341f5f3747d7cfc96dd345ed3f695b (by decide +kernel)))))))))
    (s 138 (s 78 (s 135 (k 7 11 0x4975b7e45d6dfbef5536a9d74d65b49da0766badbb95ec5e98ecae6ddd575f76a9b9ddccf54f2a74fb6bbf92ecae6ddb9edcfaeff3becefdffa5b87fe93b73ca9b5dfbee95ecde9bea2e9deb9e3edcced27b35af7b23a936b9b9dec8fdf72a7677327553526e67701b54ed5fdcf5ef6cb44f647749b92db6ee9b68bd99fc9677cf9977ef9d7ddae74fbae9b99fc8f653496db776db (by decide +kernel))
    (s 81 (k 7 13 0xa6e9a7cefaefb7dec8fdb76b9d28e94fce369fb74ec9749b1dfcc3e7bd34dae6e53aeff34f9f6ee31a7573eefd6dc7dba4d916e03b17f8fecc7ceb1a7603677d73d19b45d997e33aefd80eb6ed7367db9adc4f4fb47fe47b49bb6c77d79ecce45dcb74efefbb32fa2f47be718fb719b4de987e93b3ba33e6997362dd34c7db29e8e7cebe71b92dbe6e0faffd7cd25b3bebeece3e5bd30c29f1efbe7e33ee98fb681b (by decide +kernel))
    (s 153 (k 8 14 0x13fb19d7cdaff5f767dd4dc77d5fc6bb6dda5fe2fae9f32ea3e3ed61f80ea6edb768bb54ebbe2ecb197f3a669da4f5072a7df3a93f41c77b74e9c7d03655f41eb6e41e9decfba81b33d9774fbadbb74c8bb5dda6f5a73ff57767df74ebcfd176bfd89cfbb8ceaef60367df9ada375cf3ee95da0f573a8bb38eb4ed3f6d3d74fc068bdaa757fea9da4d59973b35bb0fafe80daa75173eedb76a9d58c7dfaeec4fe3fafbd96d996d63aa98fb719ba4ec4f6b36b9b7cd96edffaf990327e69fc675d345f66b406de76f9d2dfc67d53a7db5fd139f76b9d7dfa7e5fd01d5ccfbf3ec6bb5ceadfd3f587d176f9d3ecfbf7ce9f7dff725f74cb1d80da6edb767fb (by decide +kernel))
    (k 7 12 0x7dd6dfbe75b73eed3fadba376f79ffa7df92cfba4ba7df6ddd0f4ebf25d3af9c7e33677d54cb9b7cdaeed4fa7dd46c69d7ccb7f5cda2edd3a81b69fa0f64f45fd73b019f3b01ac369b9176a9d7cd25f74c9bf5fc7db6dda6f603b17b8fec9fd4f69bd54fbe63edbcedf3ab9a83aa9f8cebe6e5b6dbd6dec8edf3526df76ffd93d29d89ebe6e4bb41b3edb6fd37af993faa7b79db3f5ff3ce95cefa83aa9f64cb99b76f3da5d27f7cdbeeeaf67fb (by decide +kernel)))))
    (s 62 (s 150 (s 99 (k 6 10 0x11ba93d5cdb4fe93b23da4fd0fe53645da6dbeee27ae1b49eac692fbbe7dcf9b5ceaff573f13b7ceae692dc976336fff8cea16a1e94e31c7fb7ddcd76036dbb54ea374d33e650da4f493ea7d9adaa693ecbe7cdc66e33aa9a036f3b (by decide +kernel))
    (s 81 (k 7 10 0x283b07d73daa7e3fae7a831e6e57aaff3bd1fd49dbe6cf3afb9f7aefb7deb96e6bae7f46eca6c83ab1b54dbcf63fb33b23ebeedf3719ba0ed27d2b36f537b17b7ffaa6e2fa87d8bd7bb7feb6e70dac765748edf3725b3deb863bec8edffe69d7dea4edf36b9b34ebbfe3faefd91db6fcd3aa9f79dccfe6b701b (by decide +kernel))
    (s 153 (k 7 11 0xdbd7deafed27ef9d9deac7df33cecefa959b769bb3ffa4f52baa9d4acf3b4dd9df527e69d21fbce4ddb6ed2f6dbd7dfbcf5b7afbb4bdbff633b4ba5f3ced4f695d7fcf9d97cf3b7deb3fcefa698ff6dbb4dda2eddfaf9d45da6f507ef9f4ad96f537ea9b69ddef66bb4fb3cec968cce7b2de9e6a4ea86e4b52f627237e27b41b8fecbed736ffb94ec8e54ed2f5df6ffb7ddb6f553ea9d54ed267fdaa76934666ddcd6e036bbb (by decide +kernel))
    (k 8 13 0x3ef5e736e4deb6e8dda5fd07afba4badbb57dc675cfb19f1ddae673eae64ada1f647a9bb41ca9b89ebffdb76bbb4dea57e4badbb4bf926dcbadba93edbda0ea56dcb527cf3647dacd5da6b3be72d19b6deb976836dbd80ea56d1b6b9b92eac7d37f13d29faeed53727da5ea86e333cfd7fa8ba87afbd79da56da76f9b45ebcfcbbb239b7683d29d43a0f2eee97f43d77d01d34dd27d43b29b34eaef51b6b9b8ddbbf52b2e7df7af3fa5ec96df36d3bc6dbe759fafbb7dea4edffaf39376f9d80cb99f7f49d5ccf9a4b6dbb7dea4fdb7b43b72ebffe47687d49cfff89daeeeaf67fb (by decide +kernel)))))
    (s 166 (s 84 (k 7 10 0x97ed4695fcefdffb49b95ec46d77ae7f7bce9b87ebfea7fc66e47a6b99febbf91eabfdb76dbd9dd119ef711d22ed06e5f3fee4b6bbd45ebcee9ff89863ae7db0daef5cff89b8cd1bd79d3fdbad23f8bdb9f667749b58db9f5e7b1bd99d75d8bda8ee27526cd3701b (by decide +kernel))
    (k 8 14 0x101d67ebbfdd36efd70c3da53f25f74ce7d8cdac75733a618dd76e9fae9977a77f67d77d4dd19d89dbfeddf70fd74fc6674ec6692ecce7ffccf5e7647bbddc3f49fe57d1ed0fd27f906d1faf3d4bda6e28d9dee476dbb58ec8fed7b019e7693d46fd0634cffb63dba749fa8db3beb3e5deddf5476ffb77da3761fee9f5cc498bbaefd91fc3ee0313ee03a79f5ccb9d91d33bb6db6ec8b6fbd73cff9dff27d4dd0ff74fae66ddbff573adbb63d8c6e936b9d79fc07dd346f693b33b5dfd276333ffda76efb7feae76334bfe03ef3b63dd67573ea3d74dc5fdd3b17d9dec8ed73406e676dbb9adac7693eb1d4bcdbd79cafb8cd8c7693eaf9b7ef79d3681b (by decide +kernel)))
    (s 174 (s 116 (k 5 7 0x11ba7ff79ea37e5f33ee77b49f95fc5eb6ea1fe6b6e7b8deaa75e76f7b (by decide +kernel))
    (s 140 (k 7 10 0x3ef647f1fd97db8646eac663eb9649dbcf5436dbd40eaa679dabee536a7d8feb9e7fdcbf5cf41ee6b69bd7dcdba4bb29a276dbd9bdc97527aa3aaf723f9bd6db79ecbfde7ae7d6ddc8ed17a7ff53d13b27db4f4ff4bf627ef39cf663d91fcbe79fabed37a63f45ca1b41da1f547b35f45eb6e99dbcee3f6f9b (by decide +kernel))
    (k 8 12 0x2dbb2391bb11b2deac7d77ae7f83d907563f29b73ecef63fefffbddc8ea0da2f5372eea0ecaf5e7ee7b24dc46d53711d95ec47e835eee23ae7fa7dca762339e4ded06e47679b79ebe694fbcf5cf39f6236f3d94dbcf50febfac3abfa276f9ba4da86ddfab19cfa79b46e917563749f88faa6defa95d67daef627386e93aa3d7bfb3ee27a7b9c3777b70ecce89cf7d6ddcbed77b4ffa4fac6e536dbd8ffd275a76e7d70dd87d27b3bf3dc77d89fb6edf74ef4c7ec7d50daa76236d3b5fdcef62328f6e33ffe9321f63f6dbb7dc9bb7cdc96edbb3bf9acdbd3debcee93f59b51ea575df1eed77a8db7fed57e5f711b32ec7f57f6dbd91eb3ee3ff61b99ebffcefb23ba4dd06de7b61f8fed46e47a7797f526e3fb23da4dd66df36b9b (by decide +kernel))))
    (s 182 (s 124 (k 7 10 0x12bd88fb4fe57aafa3f1ff657f43fa2d79b79dc9f55fb45f8ced1e3fdcaee8fa7ff8fdbcfe9f723d9dfcef5e7719fa2fc9f65731f54748ecc7f47dbdf9ff69f72bf9fe96fce31ffe476f3ba4dcff647f4fa93ea1da1dca6df773bd9dec4fd27a6ba8f4feee3763d69fc46defb3bf7beb6eeaff29babec8fdef4a7d43b71b7be917493606ee31e6d63516e7fb4592ff57d43ce1ac7b57fb8dd1eec3725b (by decide +kernel))
    (k 8 13 0x4cf5f73bf653749d88d33d9adbfee6badbb95ec463fe9ff52fa93b99dcd6de7761d92fb86dffb35f79ebfe91db866dec4691ec6694dbeed27af3f88eb8679ca7b3dde26da7afff8deb3ee57af3b88eb3f54346694dbeedffb35f9aeb6fde74d75f7af3a9f6cfba4dccee53b11a4b6f7d99ebde9ada876536efd94fb3edb753f667527647711a533cecd3729d24ec67dffab9b70db6e49eb1f54f6f3b3ddddede7a9bf2efbcf4f33ff5b72a7e6b701b6de9e7e53e85d30d35b9aea06d03aa9b8cdbcf5b73a6e4b2c6dcbadba77f0fd91daef6b3b2bb88dd27eb3a49f2ee92687ec66e032a6e0fae9b8ced9fcefae9bb1dc1f67f4ae43ecee6dd9c6e6b6a3d54fcae83ea0fcefaef947733b69cb1d54fbcee9f719d95ca7b92ce7b (by decide +kernel)))
    (k 7 11 0x4675f3e7fd4bc97d00de1ed073975f31a6d73ae9837e838a3ab9d74ce9d00de1ede7a4fb3bdc9766bb01b34dceedd3b19a4bb19977ef7d6ddaa75f76cfb9aebcedf7adbd7dee06e4b6f9b57dc1f5ef3ee7fd29d79d9ff5f36a1b51ebe7ee3b25f7cfd16dd3b01fa7ec66e6b6e7b (by decide +kernel))))))
    (s 70 (s 146 (s 150 (k 6 9 0x119d5ce8c6ebbf13d6dcfffa6fae7683749b45e947cf34465cfc5f4e3326d2b665d3be857db7b018cb6b9b3fe917e47a79b32c95b54dc675dfb5fabfb71a8f21ed47b17ba4da6f6836f9b (by decide +kernel))
    (k 8 13 0x131d64fc4677ed47657729b4ae8f7e53e81b9fecee7ffd87647765f94d11953701d74d29d50ddc6d43b29f64cf7d49d71bb8ea4f68f761b7cdd975c3e79fa0eae6dd3597593695f8cea5755f723d7dfd5ee83b6592bf41d5cdceed536cfd94f9c7d03761d50d2bd94fa876e3741963abb8cfee1d49dd86eaf771d50ea1fd2745eb0db9edf377db4dedf669ec1ee93afbb64fb274e324f5736e1ba4eb3e7dfc6637ec1ed27ecfda5fbde58ce1d5dd9dee77ae1f89dca6cffab1993e79d54cbbb50cbbd5cdc46d37aa3d8bdaefe93b1f937e93b64c71fc6eae6e27af79436f9baedba75433876232e6d73a31baefb6f573ea1943ac7a27edb9ff713d5ceb6ee1f749b74eba74e3681b51ec07dd3407507719da4ed87e57636e032e6d5374db (by decide +kernel)))
    (s 50 (k 8 11 0x3cf57746654ecd7de7f01b94ed675e7ac9a57f29b98dbeedb7ac9f54d35f80fbcf4df257db74d7d7367fd24fb27d0312757332680ca9b98dccee83b29953e87d64dbcf653ea1b83ec46b0d59d98dd675b7b59f98d886d736d3d3ffa8f60b717f51ec1fd47a95f24fca750f41ecff68bb74dd67517b35b8cdd76c43aa3d87d17f3fea2edd3681d7dfc66d77a8bf99fba75e7ac9b8bdcd7de7a83d73fccedcfaa3f6dcb197720fe2f6a9b80dd36e2fb41953edbd9acfbdacf927683695b5decc69ad11d98c95b10dae6e6bb19b6decd7d73ea3d9fed876334d6e6773fd7ddaa6e0372db (by decide +kernel))
    (s 74 (s 69 (k 7 11 0x1e7a77f49e9be2be9fec836a18f7a5fd49e91eebbb318837078ff649b8de9ffe9fb078fff2bdbcd92766bb41af7663d83fca75e774fb96daa6e0fa638ffe6b977a67f3bdae6cffb4ff79ec5ebedba6ca3707d57fa4fc5faaff3fdaee70c79b8decc6a7fa8f4fff019c30f63cda4f5f3661b (by decide +kernel))
    (k 8 15 0x63ec1fde7b2bb3fea4fe636efd67ec7f527749b80c79b7cc83d95eb1e49dbff657ac7a0f733f69d9bedb7af3a572ef5a741ecffabb89f6afd50c7ff5bd9df5ffed3d49fa4f54747fe93ebbb83dd76df3ad3d99f9ff637ea3b83db4f60ff31b96da4f657b078ff6c7d83e9fede766fb95ecc677ec0691ebcf60ff2dba4d9e6e57af9b30dc5ee0fb47d49fd2e67ea074ff6f3b40eac6c6f117527af3a57683da7d9decdfad3d5dc93b3ceb2688da6ed53ac99e7f11a23b57b88ebfe5ddc1eedbb11dbdc83d3bdd3ede7b29a0f679d64c9bb88ed5f5e7b29b88d6db95dd76e9faa9d3cc77b5be9e7d376ffd79d07b96dd26e2fb41f41eb3fde74a6d934c6e63b2da036fbb (by decide +kernel)))
    (k 7 11 0x133d91ce5a03e93d6dfae6d431ff527abb9e71ded071a7527a5db50da2edf3afbf8dec1fe2fecfd45dc3f54745fd1f6e9b8beb2654fbef51f669d72c9bb80da6f5ffeeff8cebe6cc7e93d63dc1748fa9397744edd322ed4374fd80fb867ded66d17a6bf49e8c637d916e831bf4d363622cdbdacfcc7c6375dba6ec67df7ee99e7a8bf89dd26e93a8bd1edbe6d7364db (by decide +kernel)))))
    (s 150 (s 38 (s 74 (k 7 11 0x1a7a6f943507573e51ba7ea2fe57aa7b24dbe75a7a51f37dc1f69fb49f28de37657b07a67631b45daa6dffae7d3ae926a0dcc6e032a7c83aa9f92fbe6e2fa7bf37d4fd2be9ee18ddb760bebbd8bd91ed176b9b32dbef683527d9316f4ffefbf24fd27df3717d8bec4e89ec1edb7afbba0dc5f5cfec99cfb3bf8bc31fa0dcc6e032a6cbb6b9d3bea4f5e7a5bb7deb4e4bed27de7723d79fd27f13751af36d3d9bd9fedf3661b (by decide +kernel))
    (k 7 12 0xdbd28fbe66debe7cf7af3da3ebcfd7f6f9b7ddbe762729ed93ae7d7ffd06a4db27593b41b54dbef57ff41d9dfb866ddbe6e4b671b8cede765fe8bf99fc9654daa7593701b98ed264bebef687affb70c93b97ea4fcb7a8bb3adbef4b7edbf42da5f4d36e5b7fe8cf4e3a85a93741b51ea1645fcbed27a8fa9fa8bb34daa6ddfaefd5dda2f5b76bfd8bcfbb7cdae6e0ba7ff89ec4f66768bb79eb1ee0bb139cb719d79e9ffd7f7059f36a1b (by decide +kernel)))
    (s 46 (k 7 13 0x203af9d41e9df5376f3d7fd3bd79cf9b49dbeee93afbfa6fc06eab68bd7dc7ff3bebcf4ffef9b4ddbef52fe8b953f01b32da4f517117df345f527ec7faeed2669eaee7cdcceeab68bd67faee32da86cffabff2dea6edf7f17d83dd27e6bb419cfe8bf79ec5ecdfa77d73c8bb7fd9174fff29f3beb6ea0dbeed17b3bf8bce7f6decfe9dfc5e7ffd06e6368bd9afc06d53663d93fbefdf7b43b99edaf6b3f35f99fc7ec93a7ff3fe9c6df76f3ba4fbe6d47a7ff8beb4e37dc17663ea9d80da2ed93695b (by decide +kernel))
    (k 7 10 0x22f5774cfd471e67cfc06a6e9a7e93e79d34d4df7ffd57dcb677d20f9df483f25b32c5bd9bc69b34ea16df36b9b7ce92669e9e7577649d3cfa2ee67675d63da86da7a51f51ebe6d9329f58fa47f45d926d47a5bd24ca19176b9f32d9d7687b33d51cf3ba4fc967cda2f5472e6cc36efd45faee5dedb6e67e8bd7dd17d23ea2eea36cfdb6da8ecf3695b (by decide +kernel))))
    (k 7 10 0x10fd8bfc5f4fff0f93722ec8bb55fa4fbefe336fbd5dea1fd2745edd3b33daaf9c7ce3a6989b749b79e9a7ccbf35b41dac75b7f3bf79ecce37db1f6ab1a749b749f7ddb275d356634fd2645da6ee036bbd63ec5ee27b49f7ddccf61f1a74f345ed77f17d3cfa4ed176a1b (by decide +kernel))))))
    (s 130 (s 78 (k 8 13 0x67eb6f4cba77f9af9b651ec8e29da9e81da6f4df29e40fc0f5b74d6cd3729b83ed77e77f23d81dc0f5ef693d4dc97a3f6f9b32ed5645e9a68ffcb6e3fb03917e9fa73b5ff9ced0edb7725b32ec0f637556e07b25b8bec968bec965ddd1ee5bb71f81ec3fe6370fd8dd3fdb4fd76eab75dd92dc7ee6b75dd9ad03d3fc61d38d8194771ff3bea7e7bdc96df36b9ba1e9ffe53aefb34fca7683b25a3f69ff92ebaf4df677b38da37507f03f37d25f45ea9e53ed56d37a9bd29da9e92da3f54f136cd3739d4fd5df92fa9e38d9b6d7fa83f53cdbdaed1ff92fa0f5371bed37aa7b38da06dd369bd4cc9bd34fa6692db9f6631a75b7ee9f4cd25b8bda0f5d739f7336efb73ec5feabf39d6dfc96d3fadb8e3717d73d17d92ec5e34dc5f5cf71fb1b723d96d996e6b701b (by decide +kernel))
    (s 150 (k 8 13 0x22f533627d33abbd1ed986d2bf1ff67ed3f50fa95f7cd41b8fddb6c7ba99d5de8f6cc3695f8ffc6f64733ea0e8f6aced3f5cbef9a8364db8fddb6ef3739d83ebe7e73286d7328f62ff2392bf03d6dc6dd50c4df4cfa56e73751b5dfc0f453547d2b4e7d7333ee5fa6df36eaff49b751fbdfd87647695b4aeae6ce3b6192bec9ba1ede7d7340f6836f9b8fdc96e2fb79d8fda87cf3b51d9cdc8f6f3b1fb5cdb96cf3a99ab3b17d9cd23933751baceb26a3fd674f3ec9aa36cfb3aedb74c3eb9bb0e9d679ede6e57a61adb6dbda7c7bd91dd46d3366dd53e9efceb6c9b8fda56e636f3d4aebff547ee5b8ddb1f4f7a9bd63da56e47b35b2eea5672d9ef5cf36fdcbb61d4adc8ed2bae5a3774fb4cda675935464afa6f52be79d4cc65b36da9ed1bb61f6dece749b699f26eb26ea36c7d9cf9b6e4b701b (by decide +kernel))
    (s 70 (k 8 14 0xd3d58ec0fdd36b9a53b29d80d9e759fae9b7ceae6e8368bb74ec07e07b1b93ff29b38ea06d43ae9f81ea4fd3ff29b36dca75f36e9d58f9df537f03fa8f9df61f72bd81fc6ee536efd80d9bec9bb298dbb01b45dbaf4e3ea192baa1a8f713a53ea1d7cd986e4b71bda8eb3fe83b47d9cdac6e2f64dd67fa8f637f13d49dca6d176e9fa8ebaf577aebf49c77b49eaef5436f9b94dba756371fd74ed46d6327f4e31df53f3e650dca6ca76e9d5deb3e26dba75434a6d17679d94eb3e7cebdfd9f4e6ce36bbdb8c93d5dcf9db8dca6df3a39f5de9b7cd3739b50d986e4b75db58eb3f5d3f51b36ecc7e6b406d63ae9d36fc06e4b6e9da8c4df8bed1fd637018df6ebd8dc4df5ceaeee63b35a2fe6dd92dc06d1774db (by decide +kernel))
    (s 54 (k 8 14 0x26fb39f92d4fd53dc975776e7d67dba7c9badbd92fba7ceb699da3fa6768fe75b8bea6fe63f25a47a75ba8daeed43723d91ed3ed33e65d91fc6e53dc4f5cff35d9ddc5eea7b0ff75d3fda7fc8edd3f69a4b701b8febe69afd4759faf78c3739b9bec7f4b74de45dd3f65729ee5371fda5ecbedcf5e7d7fb1fdb0d957653687b4debdf57f779f5fed86e6f699f3be9df537f79b94f9e6cd3b39f75eca6e9b36f5d750fd77aeba47679d7cd03bbcd9e7607b35f30faef4ef6f9b2ddd7f6a3f39a533e63fea6feff729d81eca68fdd4ed9f4ded4371fd30fbe7e6baf9f7cea7ed27ea3d4dcbfa07acfb5fe8e650ecd7da73e6d27661b8fea4e1cf9e653dca6ce3725b20ec7f537ea7ba8e9bf59f4e6c9b71fd41f997d2b4d7e2febfd41fc7f5376d3d81c6fb4dea9ee4b6b1ba7ea4f53f703d8ff9bed47b1ff5dc7fd69c93b45da7f63fe9bf53dca6dd375db (by decide +kernel))
    (k 5 7 0x72eae7533f178dfa8b99f6f78eb71bd91cb7f8becc6ccbae7d6dfc5ee6b701b (by decide +kernel))))))
    (s 150 (s 128 (k 6 10 0x9ae9ee99ec4ee33afbb9aedb7e9fea799f74ddb6eccfdb7b1fb83eb6e81d19b9adb9ee67b35f91ea2f547e99a6736ee3f733d51c5dd5bdd0ea4eae67dfd2765ff33b26dd37ecfb2fda5ca3f77dd3f53750ee5371bb45ed56a1eca6e276ffb (by decide +kernel))
    (s 92 (k 7 11 0x44f4e3aa3f81dc67667b03b53dbff5f741e8dfc667febe68bdc1f60744ea0ecc67fed07ec3675b51ebffdb73e6bcdbff60f40eb2dc7ee6bb1bf8fce1d7ffd86dffae1a6371bd8bd138c36dbd81ec1e73dbe6bcdc6760ff57d8cfbe6d7fb4ba5f3feecb733b95e9ef65f53689dbffe6baa3a3fb43b81da1f663b17b4cd23db6d199f3735d7fdc1eea36bbb (by decide +kernel))
    (k 7 11 0x117d81fd5f65369bd37d03d95d17b8becbe7cfbeed77713d26fa9ed9fa49f88cf9a23af98c36a7d99fd67ec351f5cff11f7cd79b3adb3f6233e6a8dd5f5c3ebb8f7f59d3cce1f53dca6cfb729d9cd33d81d41d3ced074fb6bbb7dd23b83dc1f4eba75d58ca9ba0dc0f687afbb94dc6edffb29f89d9d7553ebbd67e896c7b1d63cd8f74afafff73c75f54dd06e63695b4fea2fdf736f57fadb9f371fb99eb6fe3fb31aaf4e7e9bb49b7fdc5f62fb1fb8fed26ef3b4ff6ded96e336f9b5ddb6f5fff4dd99fc0ed9f6a1b (by decide +kernel))))
    (s 166 (k 7 11 0x207a8da1fa93f8bf9c7e2fb03f36dd56d7fb17f81fb6f62764db88cffd73ec5ee63eefd94dc8f5b7b31f8dddb6e2fb39d5dd39d81dcd6e2fa69f7ffc5f5cf731b7dea4f5ff6cf8e3f29baad9bf4d3efff73d17d8bea6ee736efda7ea6ea1dca6c9b669d89ea6f5273fedf7e87d41c7bd4debfed27717b38dc6f673f59d8bfcc6d73669d8dfadfd07b4ff4dd31b49e9d649ebffcd3729b26d976ce3aa19ffafbf38fdb6d53ae988b136d1b701b (by decide +kernel))
    (k 8 13 0xe1d7cd19f24ec67607f13aa3751d50d198c3711b89ed47e23f45b91ebffe07b33d51db9edd3b33d38dc7fe3336ee03f35b5cec7feb3b33d7cdbdf54f3e7ea3719b7ceb9f5f3186ea3ae7d7cca1ba4dc4f4f3187e73ef9da8dc66e236e1d97f9ee88ea4e3dd2f9b740f59f703dabfbe6e33741da7ecd68ddc5e89cfff74dca6ebb67df89ec5f6274a7e03751d80d299f31f7e33713d99fcc67cebefd431f68cdc06b6dc67653e7fd8bfaa68bebffe2fadbb34dc06d0fb01f99fc07667e71b73ec0fe3fb199b76ffd99dc07cfb76db9adc0f637f13917afff24eaa6cc7b298f3711b50d17d8dd139ffee9b89ecbe3ceb87e3771bd89cfff74dcc6ce3b51db6dd476233e694ebe7ce36e989b711da2c61f7ced46d77a938f33e667d29b3edc66ebb68db (by decide +kernel))))))))))
    (s 100 (s 134 (s 138 (s 116 (k 8 13 0x77d8dea8fda72bf5b7f2fb69eacf537723b57ea6e69cf3b69eace4deb4e79d9bee4b6a3d57d4df9ad37da5ecae57fd36dcfae7da5dd1e9adda6da7ab1f9dfabf5a74beda7aafa6b759b7eeccf64f6d389b49f5a74efd1bad3d58dccee9b691d93eac6eb371bd3feb4ee37b3b95f735ba4dd9f4dbaa3f58fceeeb3e8dd48fb4f52b76dfaad0fd69eac7e77759b8dec6f6b3747db6da47547f3bb9add26c8b6b3d79caff57eabf66bf59ba7ea6ea4db4ecdf717b8deabfd67f23d8bed26deb6dbd57fa7644daaf5376a7b79ea8ea7cf3d95dd3f5e7f179a72cee2fad3f48ecd6d57683d3cf94f4abf17d3ff976d23679d79ea46ccb735d8bfa26d5f68bb (by decide +kernel))
    (s 126 (s 92 (k 6 9 0x4d75f3227517ef3b44ea2fde7f65da5fc4e51ec1eacdc869dd9a6cdba8d91333e4bea8e4edbcfe67b13b3bda2f517b3ff79fa5ed17a79f51dcaf60f34ed3fa8b93b693b (by decide +kernel))
    (k 8 12 0x99ed07e67b17fa4da8f5cf28f5276bffa7ec4e9bcb3b8ded3fe37b25a275c6de7a6faaf6afb79ec87667737d79ed67d07717b9ded1692da9f5a7af3a2f759f14de46e5fb59d5feabe97dd16d17aa7a5feafd97fda6e9b713d57ec6fe6f6afd73d25b99d41bbcdb9f4ffac794724ed7fe55d47eaa6d27a8b9e7e79b57dc06ccb6f3d51d1391f36f54f6aff35e99fd27ea3d67db3f55fe83b8de9be54fb3f52f69bb95ebd653daaede7b1b927ad38ffac79a721ed4752ed5fadbb89cb3b38dbef693b41a2f71bd8fe9dfcf36a3f2ee9dfd3b701b3cea8fd276e7d90d13917ac7b8fec6f50f717f45ca3b59d99f5471dfd3bebfb51ea3e7de9e7627a93b45dc4f51f29ec676dbd53fa8f527e8bb7dc8fd4ee9e651dc5ee6f6c7d53eacee2fafbf3bd99ed5f689b (by decide +kernel)))
    (s 146 (k 8 11 0x7fd97e99fd536b9d90fda695db4f65ff69fa5eb4febf526e2fb2fa6374fb58ea2e8dc8bd8dc9db9decbfe3722f67f697b55eb4ed37767d4afac698ecbede7f45d97eb9eb4dae764372bb4bea4670faa65fda775531df563f57d9dca9b32d9c64dda3ee93b318c3a3fb98e997d1b6f3f87c7fd4aeb86df7aa9b5fda576d34ef64372bba0ec0658f9c75171c74c36b3b8feb9e5fda6ed4771bd9dfb4f5cf6d3da4d4bf97c93d47dcc76bbf1bda4d3191b6a3b8bdabf6c7eb9953b2da77e93dbefd2fe77f47adb74fd70ed1eecb731b63ed7fda7526de7707b (by decide +kernel))
    (k 8 14 0x113d55eabe45da2f5f722f5f723ee37741d73d07b87ea5f5532be7dea8ee37689d95ca9d89faa768f6fbb63eabe57ed16e57ea7b79dbcf65f4cfe57b59f7ddc1ee83adbf30ec8f5f76f5d5cd35d54cafb47dc6ee6bb4bda7dcbf5f345ee93b31d57ed16e576afda7da9ede779db38db4f537adbf89c8bb9beb9fdf726f66b22ee93af5f8beaffdcf735d54c8b95f68fb8ddaa769fa69b46c79d4ee9e646dae6d17a91d14dcd76036e1d48fde6ccb6a9d73ec5fd67aaf91768bd3dd2fab3f79b5fea77d37ea9a03665ba4ec5fcefafbb6dea2ed1365db45eb9f4536e7dbcdcef57f24fd73649b63ecbfe5faaff57ecbfcdf717b3beabfdf774fdacecaed5fea7b38dbcee5fb359a7b41ba4cf3d69ed06d8fb33a2f66fb9ae9dfe2f3eee0f74db (by decide +kernel)))))
    (s 128 (s 126 (k 8 12 0x18fac7d44da6e87eb1e4bcbfb4ced07d8ff13f57dd8f6cbf3bdabfcef667771b87ed86e4bf35b93ec9657ed3fe776bfd92fd06d5fb3ba1f36edcf6afd7dfd17e5b29f6b3a8bd57fcbee9f749d97fccee3f689d44ed97e5b71bb8de9eea6fcde57eabf6b372fb99d21ba2eacf6c3f3bb3ceabfe8bf2fbb0ecd6e4b6f3b3feaffe37a67f3ee9dfd1322ed5776dd9ded06e27ab3b5fca9ba0e9e7d3b4d7517e29b49ed275e7713a1f5076933ce99d9aee3fb47ba6ec6ed47735d8fcc7b44ed17e4fb27d97fdced071af5476fbb73ecbe9fcf3b97ed17e2771b95f717b (by decide +kernel))
    (s 121 (k 7 11 0x4bed5f64ba7fb38ec9697ec96a6dd16d5f703d45cbfd9fd25f58ecced2f655d4bfcef4ef22e4eddb6d3765dd97e9c6df7f2fdbbfa66edbb2fd90fb1e2adc96e63b83fabd57dafd9b75331b74fb671adb77db3eea2e92ee0eeaf1b74fbe9bd45c65babd5fb34ec8e99fc5e81ed17e4b76dba6daa6d5faafd4cd5bb9fd4ff9fecced5fac7a5fa99b63ea9ee9fefbac7b67a5ff33b91dd1755ff2ff51ed2fe7f39ee2f74bd51d71d99da77e4b735b (by decide +kernel))
    (k 8 13 0x113d7dc71d91d4dd38cfbb9adc4f4cbb61f38cfbb93db1f61f2bf52faefb4dcdbb4eea8e51ea4ee47aa395f6fbb96ecff68b745dbbd0f953713b4cdc0f52f40f553665d5ffabee5fb05a4372fd93ca998fa71f4dfe76e8b6c7d73d23fa0ea6f647703b96daaf5dfedbd3fdaaf55369db96ec5f5cfb0fb4edb6fd5fb3bf91eabfcffb3bb4edbeed1f6a9d93c9bda7d23f81fcb6d1fa65f3ad2791b26e4eda8ee4b717d8ec99f47d23d57fcb7647aafb47dbbed5faa7d4cda6764b45f51b6a3b93dc6edcfb03da2d9566de9b6e4fb45d4cfacf5176b3d45fcd6cdb6a3b93ed17e37b4bd49ebbee6b36ee4bae7f81d956d5f717d81cafd81d1bd91d21f55dbbed1baa3f93dcef60743f6071f7d571ded1726ed3b6e9b (by decide +kernel))))
    (s 123 (s 121 (k 7 9 0xefb079134e7677b45b8fdc4e53ea2e44fc0f69fb3bb9cec7ee576b1913a7d98fe75d4adc7f657e8bb55db4ed7fa71d55dd876234b7e5ba83db0fc86e6767db32ed97d3367dd3afa7645daa6e57a99913a99d81ed16ec3b2db53ea76e57689d4afacf55f1f7eb76f9d53dc7ee9f6a3d47c7dd54d9a76cf53f68b3e6ce36abfa9eafee67735b (by decide +kernel))
    (s 136 (k 7 11 0x9fd3df9f74eb22645d9f76674df5336a39174eecf7a8b93fea3d9ddaa754fb27b55dc4ed53ab3f96ecd7d33e8dd93fcd645da8ecf7a91a9fea7a4fe75d36fafe44d35b5fe9d7d536abb8ddcbf513b45f47ec86e77eaff77dd6f66f56f547f33b51ec6ee5f4d6e5fb35f34c75f51eac6d536fbb59e9efe67a8bd8ffd4ed57675d55fa275176fba5f67dd58faaf5eb69fd51cb998faefd7ac8bb55da26e776d3b (by decide +kernel))
    (k 8 12 0x44ed1e4bc99d81ecc644fd06d33a95d51dccee3770fd57c93d77dae7507f27b4cfc3f55f49e67ea36d4772fb7de9ef64f6abd9dcd3b58ea26b0ea264edcd6da7a61d58faaf66b6fbb36ea1e45dcaf553ea395f266e5f68bd55ea3689dac765feaba7734edd368fd51d03d4bebd6d63aafb77d9ff567aaff81d69b36ea8ee4f6abd4cfd97cdbf3ba072af683eafb9adc6ee3b6b9d97fb4f513b35b8dc8fd97dd3ed47e8bf53d61d9decaf6a7735b83c6dd3dfc7655fa8f557e7bf9adc6ee5f266e0b689d9cfd8767322ee5fb2fd49db4fe0f6f9b (by decide +kernel))))
    (s 153 (s 78 (k 8 12 0x21fadbf3bfa67657af3b45eb4ed2f689d95ca7b4fc6bd23d35d87fa7e70da2f5a7725d7dec3e21dc1f723f0fa4bb1b9b7735b8fc7fb51d9ff5f7b0f9b769bf29ea0f6436a9f3bd6dd33f9f6d37ef3b81e9de41f9874efe9bb92ebee3ffae6d4767dd51e9b6e07aef8df26fcef6e9b58dc9f527e9b927a9b947717a4ba839fbe77f3eec97d072a6de76fdd7eebf75333f751f67fb49d9f764be9bb6ddafecd3a77873aa7a3fef3b3ceb6e4bfa66d07ae1947e77f8be977d07e77f45da26d37b17d44eb4ed176779d36abb (by decide +kernel))
    (s 88 (k 7 11 0x1b7567a91b29ea9fcdf25ecc3a97f3feaa7d2f26ecbbe7fd4df9f7d53e7fd49f9f74ffea7d4bda6eebf63fd8bec7ed8fa7fb69d99ede76f3d49fb6f52f6f3d49c7dd4ddaa6d1f68dd89fd17e5b34f5ebb1bb8deb6ee23a6d8cbf13b96ec6e9afc9e3febe7da7645b8bd8ef63726fda7577cdb197da7b39d92c7fb5cd986e1fb8793fad3b4fec6edf76a3b (by decide +kernel))
    (k 8 13 0x4b75171e74cb077cdb266e73b498cff3f9d3aa39a7725d96d95765b1be2aec8767f72d933765b26dae7627a97f97eb4ece373fd5cea5ed3372dd4ffcb757f6a3b30dc476c7ad3a5f6b9d33faff547669b38ea8e55fae67cd9d6e5bb2f917a99b5ce9a7523e8b8dfeabb69db4f627f5dd87c4db9dec3e38d937637a71b55dafe9ce9774d771b973661d45c1d91b0fe8dc79b69e9c645d178d7a879576bf9236a3b44da67643ef3937af3f6dec0ed7f699d4deba6d57699d36f96f517226e77b1fd87dc8630dcb7657e9fd4dea56e376bfb44ea3e36ec1ee1f2aed476abd7de9965fdcbf4fbb49f5fdde6c9be57d3ffa57d47e57d91faaeceb6a9b67d9e7517227e573a756772bd36f99f51f22ece3a8f913e8fd95dc4ed5769bd95c95d91fc3eebfb11f95fc4ed57e97b89ec47e27aabf97dc4751f689d95d2fd55dbced8f6a7b (by decide +kernel))))
    (s 143 (s 78 (k 8 13 0x92ec17de749f5372fecefaefd69c8bb55d9b74ffb25fabda4658dc9753fad3f8bda2e7cece7d1726f537ae9b5cd25b79d976db7aa7db6c9bb81ea6e77dc7764f697d92fbe7e2f1f7e27f039fb703d8dc6da7fb03a4bf178ef725d3efaa6cfbb3ff55fa2ede7667b45ec0fd3fef3d95fa9edc3a779e7adbb57d9df53f497c9fa9bf3edac6e4bb13d79c7db3bf96f5a7a69b3ef96f4fbe89b45daaecf769bd29fac7db7b4bf4ded2fd63717b81e9ffda73f77036ab9176a3b54ed07d47ab9f87eb6fd17226c5f635d7eebcfd73697b49e9dfd533cfdfba67f54c97d36daaed5faeff5feabe3fdb6ecfb699b (by decide +kernel))
    (s 88 (k 7 9 0x123d36d3bd92fc1e69f9f764bed3f89dc46d2faaf9b7ad3a8b246d4fad3f36dba6cfba63f3bcaff53ea6ee4ba7fd4dc678fb6a9b4dea9fd2be9bd3efaa6da76f3b4ded77cefb079736d3d81c83d4dd45b74c53baeecd74dbf39b69eb4f50769b923a89b5cd45b7cece7e4b4b6e2f6a3b (by decide +kernel))
    (s 68 (k 8 11 0x6deb4e55ec4f5fbec7b45d9ef517ae9b53e9c6c6fac7933671d74e94ecf7a5d9176e9d53de06de7a53f45c8bd4cd8bed5f67bd7efbce45fc4f5fbe99917ec7b88e9c696e937d33707d79c2fb46ebcfcfb6afb3feacf65b653d16fa2ee37a99f45c63b51d986e27b039fbf17d83dc475d345f4e367bd79ec5ec5f717d83fba679d81b79e977db7a67b3edabecfbb4ff2fe9c7ccf29ece3b49faee9ae9cdc5ece3b07f2deaafdd3741b69db4f527f2d9a7a9bda2eb4ef03717b51d9e6d8faabdaefb4ee2fefdd74ca39176f3d59fa4f55768bf9aec1fde744674cd3d7edc5ee8bae9f53de06df3b17f83e9c7cf731e89ec5e51daaecc7691b (by decide +kernel))
    (s 83 (k 7 12 0x25f533aafb63e9c7cab6c7d4bc6db74e99695cf592362dd36cf39fb53fcfbaaffb0f996d33aaff7adb4f52f26ee27b4bd97d139fb663d59d39d57f996d373cece3a7fd26d92758f6f5d4bda66ef3661b46ea4657ea37cdb186ce3e4dd6deabfd571c6e9f711d91fb1fcc3a67da7dabeccb74fd9afd067adbcf4f325fd37765b33e9c64cebf663dbd753725ed57e99d6df98fd27ac7b3eea2ed5f675b (by decide +kernel))
    (s 73 (k 8 14 0xc7d4bd2d9e7ab9917679d63eaa632d877ce3a6db4cdc1f55fed38fb34f55faf3b74cd3d51dc5eca7a91f54cc7d57c6f8ab705d38fbce51d2db92dce7673a6dabb4fed67a7f8abeafbbeece6a0d2db4cdabf5a725f4abebfd57dcb654e9bee4b697d2afc874db5769fd95755f671d96da66ecb64db83e9c7cf726683eae7d7f25ed4740f573aa3b96dc8f6272e76271ef57f697b9fd9f757334edb7b1397f41f4f71f6d5f707d5cfc4f52f28e3cdae7517703d5cea8ee5b671d3fe936d7f1ef4fb6afb3dea6e5ccd3bc6da675a7b25b5cec3f533edbd92d9c6cc7707d4cfae7d2f765b30d99752b1e7d47b2db3decfed7fed3da0c71d51c678d3697d38fa8e7cdaaee0fac7d95cd3b93ecb7da728ed73665d41c63d30f9f6d5f675b (by decide +kernel))
    (k 6 8 0x26f55721f51728ed5f26f5572be46e997d1ba9b8e36a3b81ea5eabeabed07b25d43da8ec9b779b59eafe46eabed73a97b57ea5e43ecb651dc97d47a87f41c99b26dd96d2fa83d4aea0e55da8ed17af3d45fa0ed5f675b (by decide +kernel)))))))
    (s 103 (s 178 (k 7 11 0x1e7b03d6dc99f5fdbcf56366dd91fc8f61f6abb38e9b7637aabb44ea274c36b3b4cdc6f45f187d5722ed476b3d3bc71f3acb3d4ceb6fdd34d6de7226ce3a89f2eca3d38fa36cc36b3d44ebf7de766f9631e6d5f68bd33ca391f4c765be77d88c6db51eaffceb699b51ecbe3ac71b3be9bf463e71abb66d937abff3adbef563665b54da0f4efadba4b68fd4dfa8e58d9e7507eafb6dea67e07f41d49d9df5176b9b27ea7e57eaae3bdaaf517689b79ec3f64771b9d369db (by decide +kernel))
    (k 8 12 0x95ebcfe47b23d87daaed1faf396368bd44fa37637a65f45da2630dbf75131869acabb46ea3e30fc5fd636a3b6decd7de726f4c3aa3b58da4f5472aed3b71bd3eec8ed671ff4cf2cfd472c6d536b3d44eacfd073ced3badbd44db6f5d36b3d79d99ee1fa89f59fbef507ef3a5f689d7efcbf5e76dbb38da2755324fd173a7643227d67699b8bea7e45c8dd45c61f3cea26d676839476afb81ea3f55722ece3ab3f59ec0ed172a6d07a8b97fa8ba376f3f49ea2e58d03b4bda3750722ea7f9f764b71bd79d17d2edba6cabaf3d30da0f5271d6db7b17f44d9c6e83b2f9b7e5fd45dc87567699b57dc6f60fe71d30dd8766b4bf5e7699b9dec6fe37aaf9b7717b59ea5657ed7644da2ed47747b (by decide +kernel)))
    (k 7 10 0x7fa7ff59f9ff5536dbd48fabfdb7b27f77c9db57eb6fd67176dd365bd3efbee3feb1fd533ee49d9874c7eaff8decd6e4baefb6dda3ee5ba97913a79b4ec63d91fa9fde7eafb3aed07d4f40fdf74d6dd3aa7f81fbee93da775b7aafb77d9eee0fa8dd4ed13b3feae7cc368fd44d4dd6dfcd6d1bb23d3ffb6ee4f6a9a2f689d9cec9e36ea36d3b71b9f76a3b (by decide +kernel))))))))
    (s 142 (s 116 (s 154 (k 6 8 0x277b2bfa7ca7913ab19d7eb3d8dfbdee2371bd8fcebd8dd1f947689f75ec5eced15b7edc87697eafd45ca3b8bfa8f6476a3da0eabedd7701b (by decide +kernel))
    (s 144 (k 7 10 0x45ec3f4ff727d8debf6d4769dd8ac93d7bdb4ee77b11d4dcfd91769bd7ec99b69cb3b3eeb6fe37af7a2f28edb7a97b5fdbbf61fb6592767dd4dd17d77da77da74eee2bb11b55dc6f5ef3bf61f6efd7bd0fa9f713d7bfc3f653741ba1eca7e87b15b8aec3ee27aefd8ddc06e2f6afb (by decide +kernel))
    (k 8 13 0x2bf53b36fd63aefb87ea2763f3f6c7baa3b69cefd3bfa7e4edc5ee2fa93d44d17f57facecf3a9d957a97b77d9bed5fa779efaaff51cb3b4cda2762ba799fbaef9136afb8aea6f4f3665f44cb3b3be9e66debbe69c9df32dae6d176fdd95ebf7d3f70fd49fc7fddf6ebf8be90fe3fa93f87db6ee1fb61a2fb2b8876ebd95c6fb59da3755faaba1feefb4edbf7517f43d7ed2bb8fec3ea1f9a763fb15a531e6dfb717b51dca762befdf8aec46da7645b88ed37e2faa3f69d55b8bea5e6dfafeda7ad3d8bfa7ecfbb3bf6ddac6deba99a03b2b91772bd8bd15f58d299a76b3b6debbf5a76b9f4bea8e4feb4ed63717d3cc8b933b29d45da8ed6775db99ec064eeb6fd7f6b39a7a6ff4bea9eda7a7db58de16cdb713d45e9fe82da374db227653266e57eb9d4cd17b51daaf4efeeff67eaafd634aed2f695b (by decide +kernel))))
    (s 146 (s 74 (k 6 9 0xb1d94eac64bfd161ecffd67fa4f4634ef68b701b7deac6d5368fb81ede7d9fea9f53eb1fc7bb0fd81ccfb54dca6e8bb03f3fd23d75dc8f607e67d2ad23f49db1ee03699b69ec6f59f757d95ed5fd27729b8de9e649ea2ed27a79f4cdc0f6af516e036a3b (by decide +kernel))
    (s 154 (k 8 12 0x21f5474bf54748ece3b39bb0ed3e4eeae7e7372fd55fafe3ddb3f637ea98e36fdf54eae755727750f72fb67ecff53b406db767dd99fa77d7f68fb6cea37603645d34d01d8dea1fe67665b5cfa76d47641b51eaffe07f0f8e3a71d6dfa5ed47186ec3afdd81fae6d3b6d9a47acfdabfb6ee9faa3b4eec0f69f6bfb51ed2e9fd31b5fec9eafed3fe2f703f55ed3fe47751b93ed86e03775b55ea766deabfce3f65f5fed46d4f2768fd9f7557aa3947aa3d91dabece36cfb99ea3f557a65947751b75eaae5fca38d3703d32faff48b699b80de46e77a7dd5cd1b90b70fd3fec6e57cfbb47db4f4cbeb9f81ebeea0fc06d476b1b (by decide +kernel))
    (s 124 (k 6 9 0x9feabe4beabe53da9f667b61f4edce75b36abd73d3ba67eb1d20fce66cda3ed4fb13d6cda17563711b3eda1764fa9dbb0fa7767fa8dd43dac6e6773fd51ea76e3f6b9b (by decide +kernel))
    (s 84 (k 8 12 0x1eea7634fa0f4a7e69f51da665fe887db7abff4dc778636b1d1cda16e2faeb95fa9390736ed1fe99a8bab1f63ca3b32da3f547b31b34fda7603e87d80fd46c63b01fbafcc6d0b701daeeac6d47eb1d46fa3edfba99b32daff547f01d58c8d91f641b7adb3f607efd93ba5dd58dd86d17a799b7aaba9feb1d7ada6e8ddc06d0bf23d6cc698bb33f53b3d66cc41b31eb6fd372c6d1f723d4eed86cbbb238f3f2fa03699b3edc8f607affda7fa6e98dc46b2db3fd7fa9f957a41b81eaff6376af8bb6fdd4fc93b94d977547b23b8fea8f607657b75ea8e26dc6f607f17f6dcaf947a5dd7edacecff703d97c5dd81fafed1fb33d4dec0fe836fdb6ddbf757ff4fa53731d26fa17deb66bb4cea8ebafb6f6c3e45f7eda4ee03671b (by decide +kernel))
    (k 7 10 0x28f5b3e6189b1064ee9e697ebaf4ffebfb4cd9f6db7aab9672fe5feca6db7a55d5fda5fc93aa3b67d9e75b7a97b57ca7b38d8f754fecf8c3e9d9736a3d26caf947a9999f6b1967abfd57daff63f697d46ea0e57db3ece368dd58fb6f6631976a368d9a7276d73631b (by decide +kernel))))))
    (s 152 (s 141 (k 8 10 0x167ad9d7bca9b4deacf5372a6e0366dd54fc07ce36b3d57ceff35eafe7debdee6b689b80ec868aecd6d73697d69cfbd5fdb4f5f72bed2baa792fe95d89ceff45dbef603e85d80fb66d9f2a6d5768fb59ea27e6f457573721d42eaa6e03695d5cd35d81da5759ff0fb22daaf607aafafb70f9f7695d5ceaa64ad51b7aea264acb9a87761d42d35b45da8eecbaef9f7a6df9ad9b754f6b3d2ecb3d36d9966cdacf537a65a4369bd32cf5d57c71b54dc06d57a8bf45eabe9aea8ed67689b90ecd673cd3d42d35a076b9b94ec0e80ccf9a74d76033d7dcf28ed2b699b (by decide +kernel))
    (k 7 9 0xdbd81c89d55c9dd5cdccee67b51d87dc0eaedd77573277573e8bb99eb4ebac45b8bdbdf5f7703daefa27643665d36c4df4dea26d2b699b6deb4f6bb6d3d87d17b80eca67ddc1758faf79ff6a9d63d5df87dd3f5efe9dd7fdb4eed7b17a27739d51eabe80fc86e1f3eed3372fb (by decide +kernel)))
    (s 92 (s 128 (k 6 9 0x2376b3b2da07f85f99ecb7607733d9dd4df7ddc86e9fb4fd5fd5bba8ea2eacdd676436a3d45fd5f53b6fbb9adbf6e43aefd55fa5ee43a9592bb51b93c65d90fbf6d4771bb (by decide +kernel))
    (k 8 13 0x9ded3fccbad393bf33b81ebdee1fb35f8fdb4f643f33faeec7ee43b51a5769dd99fd77527b3ba43715b7ddbf6e6faa3d8aeac651fd3ed47abfb7ddb4f63f703d7feacfd8f6b1d7dfa8ee43ad3b95dc46e73afbf8dcffd7dd11b3cea3f5176c7a57aabf4bdc4f5f746e42fb4f6373efd476b1babecb64ce997e27f65b7decae9ada76e6772bd87ea4fdf7e9db67dbef657a99b97f9a765be85a37689d9bfb4f627711b7bdb4f66ba959a7f2ff51dd47627f35d69dbf6d47a89f69ea8e58dc46e3f761b7dec5f53ba8bb69dbff50bafbb4cd937607f03d7dcc7b7dea8ed47a99963b61b2eecaeda7711b58ea9e8aeb4fd9faf7a57eabb4bd9b764faf7b7deac6d47703d7dcd3a07a8bf77da76e37755b (by decide +kernel)))
    (s 128 (s 141 (k 8 14 0xf5d5fcabd77dbd762fea3ba1eacfdb36abd2fea2e51e9c6ccb3f6f0b68fd7ec8fd47e976ccfabfd41face37d97748b3ee1cda16d7fa5ff2fe8a6ea3a6dd9dc21b12da17cbb266c9b685d2ed55f37eaffd0ba9bb26da675eb66ddaafa1751f4efc9b6cfb57ec5f5b72fecff671b8bea2f5b72aea8ea2ea0fd5ebadd3eca7eb1d4ddaaf69fe85f55ea3ee9bb619336f5b3ed9c757faaf91f6bfd8bfa2e51da6632daa6eaba7df4ce996e67a7dd3eea6ed5fb4ffa6fa26d0b6abd59c89f42fa6e4cdbbec3baafd32d9bf55fe7db7edc5f69fb4fda6dd86baddf755fa8bbaadd0ee436bfd7aea66d57af597f25ecdba8bf81ea66d47695b (by decide +kernel))
    (k 8 12 0x4cf517ea9d99fc4fe2f721d8bd359f76c7d77fd47cbf257513f1f98fb51d54dc8ee3fa89a474cedd773fd2eec5ed53f13b51eaffd53aafb7dda66e2faf5d89cabb89eaceecfa8b957a99d51d9c6df7a5ff32de16d8faafa67aa3d93dbaee3faa3f51eabee2fb51d44fd6eea3b4fb5fdc0ed3baaba9fb03f93cdbdabdabedf7735b28e95769b699f0efcff677537e07b4fb51ecceedb65fd4ce98f62f26663f9e6cbfb35d9dda76d5f665b57eabf5f765ff45d03da7fabf6b7efbf75d61b9ad9f6e43761d36c67d3cdaff48be7fd35c5dba0e917cffb3f8bb61dbb6fc0f62fe999eb671b55e97e45d61d4dc77d4dd45b2edc4f4e331e4fdc0f5b7e8bd41caff7ddd3ecfb683d2fc31d49e9c6d5f65fd63d996d536fdb (by decide +kernel)))
    (s 136 (k 6 9 0x4af567e99d45cefb4cea8f5676bf88b697d26fb1ea7ebdfd6766db55ea8e7deb1ed2b6b1d9febdfd271c6d53699dc8fbef553e71b7beacfcc3765f38e9c752b751b7bea8e51ebde57da26df7a9ff51ecbfdf7b5fb43dbef6776cf963735b (by decide +kernel))
    (k 8 13 0x6dd7fceff7fea56e1fa93f6cca9b87e98766bab1bb0da57517f17aa36fbd95fc5e94dc3f517efb98fe95d59fcd6d17a95d44d9b7533ebfb9aeabee07739b51d9f7683a89b8fe92638da0f547eb3b44ea2759f6d99dfad3f8fdd476576abb4beb3fce3b15b5fd9c759feb3d20fb66d07adbd51faaee3fa79f1efabed13631b30ed87db7b618fb679d3ce9eed47106e07b03d4bdbef62be7fb9bea7fd276bfb6ce907d2faef8e36abb36dcbf57f47fd07ab3f55ca3f6dea27d5f6cfb44eb66e6b73fd41f907e7fb59f94c71b38ed67e2be9fd94da4ee07ad9b54dbf6e2fb17d5fd5bb2eea56ef3f17d57c71b57ea5644daaf50bf65d94c99b3fc978ffaa9f9acafb4aea2fea3f27a6b28edef6abd97ebde77fbdf54756ed53779f99ed4762f689b6cdcaf52feb3a6baafb53db6f52b25fec3b4d9536fbd54fcd651dd874fbe89d9ada16d6371bb (by decide +kernel))))))))
    (s 138 (s 78 (k 8 12 0x137abf8bba8f8a7a6f90b6a9b90ebcfe7ff47d99dd4692fa6f643e8dd9ad9775cfaf3d9dfc96d1f6a9ba6db6f5cff1f93faafb7ed996d7fa41f34cb1a3fb7bf91c83dbdeafec8b717b53d25d7eeb4f507aebb8bd996d3f68b9d36fbd3df9ae27ca3d80fc5fcef6dbf74eb4fe63b01947717f83ec067dda7ec8bafdd3bdb6fdfbae99e7a859d3556d176abb41ebf74c36fb9b7efdd4fdafed136bfd51c85f91ea9e74dcaf64b717db6fbf7d47a77f92dbe6dd3b17a5724f5a7f2bd92fbe6d2f67bd96c69f53dd5762fae9f8be91fdfb665b30e9975fb689b34ebaf5f7486e9f6f3d97d2fd8bdbe695da8ed1767bd51cfbd9dec5fdf740651f996dfb6a7d47ebafe2f6e9ba4ea367cec9edf3b49f7edc96d3f6b9b (by decide +kernel))
    (s 70 (s 92 (k 6 10 0x3e74e3a6fd45c7bb58e9274df1fed0b6b3b7dea27563f2bb88fa4f563f17f83d9374d3b5d92b749b42ec1e98dc1f4f7ef9d24f9efccb67ff42d25b63da9f4f7f2bd45dc1f527e6ff45cebb7cec1e79edb7e4b3e7d2b4aeda7697b (by decide +kernel))
    (s 87 (k 7 10 0x1775b7a61953217c9bea9d7ef996e036a7d3cea26cffa5df44c89d6ddc5fc9b683d4fec5ed23e65b74dc1f553e65d59f99751f4aedd3693d53cdbd30db6f54fe79b6de8c6e0fb07d59fb3ee57aa7ba4dcaf54fef9b38dc96ea3b2bf51e987ea3eebd7dd41b8bdb6f4e3f17d83fcb6cc3a719135b6dfbadbf18db6f4e3edbd38fd36c3b749b8bebee32fa3fd536f5b (by decide +kernel))
    (k 7 13 0xdfafb9f7a8fd49f9bed2b6a9dc4c71917aa3faefc46d47af3d34c5db38c5dd44dcc6e6ba45f3ffa2e9dec464ae9e6d9fa7f9176a3b8bec1fdef34edd368bd8bfc5f60fea9b80da2f5a7e8bd4aecc63cfa2e8dd17b51dcaf63722fd4f1eecc3b49f18ec6e8bfaa6d0b6f5b6ded275531ffd476e9a0faa9f80dd775d3e65b3feaa7cf71e74d3a8bb51da56d4fac7f4aeb3fd47671b92dacee93a619ebea3d48cdb9d3ea3d54fc06ccb65dd24c8fd69e9ffd4fa97b3dd906d2b6c7d3cea8ed136b1b (by decide +kernel))))
    (s 150 (s 54 (k 6 9 0x2174e32a74df29e97ec5fd0b6a3d59fd37c8367fd8bfa9e38dbd6e37a8bf38d1192b717d53c71f8dec1e99fc1f62f685b8bec1fe236b9b (by decide +kernel))
    (k 8 13 0x9aebe647ebe752fe77d80faa6ce36b3d63cf990b649d80ea17db76f98c3733b42ea27e63e9bd8deaa6e0fef5b42eb1fd472e6e2f695d79fc4653da9f50fef9d5fd07927749d88eaa6d4faffb5fec8f51f6f9bbad8c752fea392faf9f3fdbe755f6dbd3ffaa6c8374fd48e8c654cffb7adc0654ea5f4d3e6fb48ea9ed2b725ba4eaa663ea0f567691f22f9a74ffa91f22d906deb6bfd98cffda4dcaf5372cfde7abfb7cdacf54736e54dbd654ec06ce3741d80d31daedd0f6936f991367fd69facf57faa3b3ffaa6d67ac7f69c55f55e957d2f6abd93fa46cffb17d92cf3b47ca9b37dbd75132afd53aa3f44ea6e79daced17695b2eda1766be41d20ed26deb75dd42ec06c9b3ff50bf49f7ada26d0bb49f51ea1692fbe6d73679d79ec9f52366ff59ea2ecbb651dabec9fd2367bd51c79b92da6f523abfbbcfae692fc46d2b63db (by decide +kernel)))
    (s 126 (s 146 (k 8 12 0x147a91f3ccaff54d17d6dcaff74dd07523f71daedcff653ea9b97ec5f6836a9f80dc5f56736f55ff17d48cb3baedc8674d996e7faaff49d65f6ded97ea36dbd49ea7e94dabfc636c7d4dec1e59fceedb7ab3d6dc7bb59eabe4fdca6d8fadbd57daff5b7f07db2c91d49d75b59d916d8faab83b741ba4dabf677b45b5fea4fd4f506e57a9b967ebf937abff49da9ea4dbe6d47b4ff20f9ff53fa93b3cdd2760f4aea3e996d27e93d41c75b06d9af6d3b49a5333ecefb1f95f1fecbb6a9b38dda76ebaf9b45eb4fe436cfd9dfbffcaba6990b3e6e936b9b (by decide +kernel))
    (s 122 (k 7 10 0x247683a41b4fea9e38f9c74f3e619136dbd9bed5e97db6f557b2fb44dd06d67ad9d3fdacf51768bd38d2fd6dc89b57d8c6ebb717d53eaaed23ab3b95eacfd4fa71ba8db1f4e3e41db8dca6cdb6dbd48f9e657fd2f4f7a6fb3cfa4659dd976832afd0baafb57ea7ee57a85f36cc7b38dacf50feafd6dda7f55745fd6728fd57aa3f57cdbb22da26e9377bda7c9fa9fa9fa2fe6fb32e907d17683d51f9b634ce7d4fd17f88ebeece3749b51e9b697e907ccb69fd49f9c6e536a9b (by decide +kernel))
    (k 7 10 0xb2ed27e4fea9da6ed26e6774dd8bed37e43689b73ecef5d7e9fb8bfca769bb17f94d21b44dba6dffa89d4bed97e43705d51cc7b34dacf60bb2bb7febeeb2d21b45f9eed47b17f75fc475f769fb53ecafdf36b9b49ea2e8feacfd4f31f5276d3b3be9a63ce98644d98762fef9f30ec86d276a3b44eabfd6746f547ed3a6faafb4fdc5fe2faa3f59d43d8fd2b907b2bd9bdc5ee9f2bed176e9b49ea8e90ecd68bfa8fd736f3d6dd35f4febcf69b679f90dabee27a9f91f31e41ea3e5fdaa6e03665b (by decide +kernel))))
    (s 54 (k 8 12 0x117af5f7aec6fd73af3b3fea9ec4d9c6d63a7ff58ebefd536a7d38fb1f547f33fa4dbd6e6bb4ff3becd769f71fb90e9ffe0f6b1da8d43d90dcaee57b43f3ffb4ea4da2f4ef1ff69f6fb9f7b2bbaadae6e23653d45c97963a7ffa1d94f51728fd17a97b9adb9f57353f62fa87a576b1b69dba6dcfa85f3dd11d42fa8ec8da8f57f526cf7a65b8be9ef567641b8deaae7dfa9e38d99757f28f50fa8b9a76b3b74dac74e350fc9bab1d32dbef54f1c6e6b6f3d8dcf3d47ec6ecdf45ed53701b95ec1eaad2bd45fba6ce3a71da4d9decf7b55d58dd5e1ceac7e93685b8bed3fe5731e83ed96d8fab1b51ec5fdf7aebb4fdc46d7374db (by decide +kernel))
    (k 7 12 0x179d38cafd38fc96d5fb17f8be9becffa799176e9b51e9e76db6afd7dc8b9b7edbd3ffc0644c7198f743b67ec5f6cfedb9eb68bd74dc9ed5fa71f18dd26e4bab3f55c9bf80fbdf5a7e89d55da274df45fe4fa8bb57dba6e4366fd3ff9974f3ed9da1d1bb8bf9c756745f4ef26ecdf68ba036a9b (by decide +kernel)))))))
    (s 122 (s 150 (s 141 (k 7 12 0x257b07f69c7bf91ec07def216db7affd2bda2f5a71eed33717d83fccf60368bd7fea66def699d8bc89b51da2f62fb23a2fb7fb25da27517ea3b59ec9f5df67bb82ebbe82ec7eea774fd77fa8f603edbb8bd2fb55da67513b5db8bc9fd53ebf6e53adbf53fb6f6473dee07723d80d916e47b01f45ecbf5336f7b54dabedb7b039ef2fee4badbd47d9f75b7e87d3eca9f59da16d1fab3d54c4db92fc9f553aa9da4d936d1345ed476b1b (by decide +kernel))
    (k 8 11 0x9deacfd63ad39ff6d3d58ecaed2bf05b3debdfe5f28f533257e4b699d4fca3d9dfacee6bf5bd69ed1ee5773bd92ca9d4bd25f58daa752328e57dc0ee0f723b81ea5760b6ebd57eb6eda7b05b97d8ff5b7f0595fa8bf9cdb6f60b48f60b40ee4b6a3b94eca76b3703f7edc17647b35b9fc71d4cea56d33b23faddcaeeb7a75dacdc97563f4bb91fc0ee0f71fba4ea3f547256dff4176a3f41a3fea3f81dcbe57eb3fdb7e9fd9bc89d8fd9f75134d657fb3edd76cfd51fa7f507ecff53c3fba9edafd27acf94766bba3d03b7eda7f557b33f51fcd755f723b49ec7fd67a8d9b368dd51cb1b75dc8f53f24fe77ab3f57ccfba4ea2635fc97647e838d7ea3b58dc0ee0f717b (by decide +kernel)))
    (s 126 (s 136 (k 5 8 0xbaed276cb47e7deb3ed5ff1fd49fa9e77eb3ed5772fb7deace49cbfb (by decide +kernel))
    (s 148 (k 7 14 0x99e9e753ff33f5fdb1f5534bedb3a79d0edaff69be6db75eaa6d13b6d913b4db0ed41b3cea2655fabe57e876d7fa6db75eaa6e5f74bdacc89da8dc9f67f22fe93f51aa3b25b97dd9f697a53fb1ddd7cdfb6dbb6ed3fee3741b22dbef5d72bfd47ab3b46dc0f55fa8fa93b27b7dda8f51faa39276ebb4fdc5ece3b65fb6ec0f523f65b5fed9636ddc6ecbaa9b51ea7f62feab9d3717d81fafee6b71fb55ea3e59cb3d3edd27db3ea3da5f9b755f2a68bdc06d67aaf94f71bb (by decide +kernel))
    (k 7 13 0x151d30d2fd80ddc75b31c76cbf71aa3771d38ccfd6cd69b18dd76d5fa75fa8d07a07b0fb67fcbf6ebb41b8bfb66e9377dd8bfb67efbb1bf80daa6e07b0ff43ecbe8ddc6f57f4be8fdb6e87ec6e54eaff56771fb73da2f567aabaa36a3f73ed2768351e44d9d7607546d5f6cff99eabf5136afd74fba760772baa371fb51ed0f58f6af97faa3a83a6bba3d03b80daaf50feb3d81fa8edb3717b9adb67567b0fbaeebfe97cb3d73fcd6e3f739b (by decide +kernel))))
    (s 70 (k 7 11 0x22fb3fd8bfdd7e0feebd57fc5fdd3729b4aeac75535d6d63a61d80fcd6e6bb01f54d937ce3216e4b6e9d45ebded67ef7d57dbaf64fe85d99dac6e236b1d51e9e7cd30c6cfba69a6b68fd54dc47517b29b94ec5fd53775ba4e94f523631d80fc97e63a49f37daa6ce3216d47b01f69e9ee45ea8ee53665967e6dba6dc5f653f47d58fd2f60f46e94dc96e9bae9d94dc1f6373a69adc07547ee9967e61d94ed26d532bee4b689d92ca9d94ddd6c7b6afd67fbff693e4df58d9c764bb91f24ca9f26dcc6d0b77db (by decide +kernel))
    (s 62 (k 7 12 0x49e9efe53eafd74f8f6defa71f58c71d80da16db7ae9f3de9a756323ec7b701d77e9e7cd32c6d0b749b92ec464cec1f6536b1d88d896e47a9fa2ff11aeb707d97e9fe6ccb1a4b6b1d88da16d53707d80fd475b34e6defab3f26fc46d33ae98f72cf53f71bd97dca6cdb707d8feba6d132c66cec6e4cec8ee73649da4c8fd67fa5fdb3127cf3256db3a49f3cc45b4ceb6f5636a9b92dacf49ba6df77fafe4bdd27513ab188b6afb4ce9d7d632a6e2375db (by decide +kernel))
    (k 8 13 0x59eb8755f731db2fcc74eb6f7b59e9066cdc4764beb1b58ea3f5b3691d42d9c764bab1faedbbf563e85b18dd26d9faa78e3f51f6cc8bd51fc6fd4fb23b9cdcd7693137defa61b59f9c7667aa7f67d35d7bd936e67a41fb0d498eb6abb88d99f5a741fd4f47fe1fadbd9afcbeb2ebfee37765d4cf937ceb597533eb3b91dbdee0fad9b98dc075b740762f3bee2fa83b3dea9ed47a8bd77faa647f9a6cf7106cbfb29f80c83933a578f729ece36abf51e9ee42e9be53d35d3bce7a1fa7bb4cd936d4fb31f7beb3e26dd9753f1ee94d996d67737d80d1bf98ebef6374be4fd29b8bdafee9b66db (by decide +kernel))))))
    (s 130 (s 146 (s 78 (k 7 12 0x42e99e51c7dd35c7f937b77b34dabf4f76f9947b01d33fa8e51eddecd367ba3faafd58d218fb693d51eafe8fdae6e0767bd6dfabfcf3b218fbeabb77db67647b1fb3efbe6cef703d81e9a7e7372dd80d9ef52f1975a7affb51dd3fe3f74fd8ffbe634c7df55da2ecf3a7fd75ecd7e9b701f32dc1f507217cc3a7bb58cbf8fb665d51f9ff64f6a3d8ffbf6d7369fb (by decide +kernel))
    (s 126 (k 7 10 0x97e9c7cfb1f7627a7d97f761d4febe7ef36b9b30dbcf5a711fdc31d6df3a9f8cb1974c3f51a9f69b94f697d3eeaae5cc61b57ebcf65f67dd57f9a6ceb6cfb3ceacf547f2fd49ea7ed5f671b48ea7f527ea78f3a1db38da7f4f31f6e936a7d3df9f74aba318e369fb9adca6e73a799e7eb39f3ed9b (by decide +kernel))
    (k 8 11 0xebad9a034075d7ad9f75ebce80dc87e93a9bdabd01f3dea7e58cd9b90dd36d0b669d4cc8bd57c9fd4ad29b34ea57d5f33ecffaaf9b3649b57eac7d5fad9b79ec7fd1faaf9b36f9b30da576a3ec7d4afca6d6348f4bb2666cd9e6ebb67db38eac757faa78e3749ba7ea6fddf537e03a5d973747d58fc7f63fad3bb0fa3f5e7526db376dd42edc7d0bb89ba6dc06cfb721bb6ebcfcfbf49d6cdd27643af3fa7ed26cfb707d5cdc7edf36a3d91ca78ebe75d67dd4769341fcf3a9bb95e9df64f69b9576d9b93ea3f5df723d77fa8f5b7751b80da474fb2c6d2b72db (by decide +kernel))))
    (s 139 (k 7 13 0x107d8dc8f89ba9d9476b9faeea475471b7e9b74dda1ed76e736a3d51ed76cfb4d6dd3693d81c9df59ea2fd4772dd96ea26d3b17f517227e07a9db4fdacf5472c6e8f6fdda4fd2766b7119d3e9dd98dd46d9f6a3d6cdc1f5fb50f60f3f760f1a6d6322f65f6d3b69ebf7d3b6ffd44fa2760f4be96da7651dae7e57a9da5f4c6cdbb31f58ecff607a7ff57d9f6d3fb03f7edcd6dd371fb83ed27637b21b91ecd6e9b70fda4fc6f64373593b701b (by decide +kernel))
    (s 83 (k 8 11 0x1d3a6dd88d9976571b7e9b669d7cce9d45d9b64ed9c75e7f35d7ccb9b58ebcfdb7b1bb80da575f34c6e5b71fd94e9efe5f3a6dfb671d88cf3d88fc7ee23b49a23ab1fa3fa675ef72bbaaebf753b586d3ba89b4cecaee3f6b9b8deca64aeca7cfbb35b44fc7edd375db8feba7d17a4dd44dc07623b2bb44c1dba4dc075d31b6e57b39d88c9b8fb679d38d2fd4cdc4696da56dfbaf9bbcdc474e33cf51f6f3d8fdc47563b47f7bd2bb79e9c64eeb4f513667b7efc8753371fb5cdc7f5e7f31b96ed0fdb7f1bf3deabfd8f3cee036b1d81fc7fe2336f517077e93f1fd9adabedd374fb (by decide +kernel))
    (s 76 (k 8 12 0x247a9dd55d8c659ec07cdb711d8dd2df4adc0f567b1bb91d2bd91d1b95774fb88ec4763f689d9afa775274a6dd375db4eecc68feba6d8fb07f80dba760fab3f5fd01b36dc6f603f2df4adc0753bab9d4efcc6dd33cf5df48f63f36ee03735b4eeae7d17b1bf80dc86da7af3f8ffcc7cdba77f6cd01b96fa56e9f689d51ea76d13b35f32e9f64ec89f94dba6ebb67bb5feaaf6a3b23f80fcb7d8f735b91ec07d2b6efd96ec8fe03eefa6b69dd5cd23d55fbbfe03721b8feb1f547406d2b74fb77ec87d2ba93f69fbbeaad1fb94eba6ebb72fb (by decide +kernel))
    (k 7 11 0x11fb11d38c6db3cd07d69faaf52fecfb7cea3f6436f7b59eb1e4bc9da3f6b9b58ea768feabfda74d6cdb25674daaf53f487dd7f6dd9ace9ba1eb6fe376c7d79dc06e5bacfd74dbcf4fbf01b8fea27663701913a7df4ece9b55dc7f5e7f2df79ecc6dd32cee43a89d8fdc0651fa3f5eff018fb72dd9ad21947ecf9fb703d69c9fa5faf7f8fca3b4edae6d67a8fd9cea77d47f2bf7bdc874cbea3f44fbf7cf7aa38eb446e3f6b9b88ec6e3eea27e6bf1fb49ea2644e9f657dace94dba6ebb68bb (by decide +kernel))))))
    (s 128 (s 148 (k 8 13 0x127a5dd4dda6f4fb72dd8deb6f6cb657fa4ec6f59f597d53741b9be97fd07b25b4fdc0ed3baa3f81fc5fd3ba979b7f0fb79ec7ecef717d81cf393b3cf5f728ed2f24ed7f6f3d8ffa5f58f46f553671fb2dc8751711f517a7ba6b635f51db6f5df1dfd3b689b55d9af4eff41d8deaffe4b765f38daa7d13a6b917a89d30d8d6e4b28ed6774fd4fc71f6dea9fce3efbd3ddd9768b266d13679d90c1dd22f95654c71bb6dcbf57f117d53e71f92dc1f53fedbd41cf3a9f745d6dfcd628e9e690da26cfb703d79c79f46ed964fd35b8becd768ff4fb90d9df6cbef3da3fd3ed3f2a6ccb6afb (by decide +kernel))
    (s 154 (k 8 12 0xa3d92fc3fe9fb65d92dc86e67b65d92dc9760f721f3dec7edd7757d9bcbffa7ed66a6ea27e776afbb2ecff69f70fb6ddc9f6cbf25fb0ecce57ed4f57f703b3ee99654da2756771fb79da8f53726f51726f6ef64bd4dea2e31dd06e9f677d45ce7f46c8bdbafd06d13689d74c85f57e9c6d4727ee8fa71d51c65fb9d91ebdfc0f57ff03d9fed0ed5f74fb59ed0f60731ed57a9db51ed1767f50ed1ba65d73dceed5f689b6ddcbf6b7ea3d57fdded47aa3d57fa36e9fa8995ff2fb47ea8e4fd996d57aaf94f745da5d4bdaddcfea0dbeef5fa65f53ca3d46db1f55faa7fa6db6748f2269fdcbede7717b (by decide +kernel))
    (k 7 11 0xa0ea2622faa61afdc769faf3f8fd13953713d36d9f6d07a65f8bfc0f57fb03fa0dc5fdd36f3d97dcef637ef3f23ea7e18c65fa2fdc7e37adba77e8dd83fa8e6ccbfd8ddc0ee83717b54dc96ed3a6bf44c6fd41dabfe9ff1f917b1ba7739f70bf33ba9ec6eb0fc7f6cbf61fa3dc96de76dbd7dd33a4b4beefbb49a7fa7ddcadd3f53f2bfd5fa7dbbadd66e9faaff53fb9f4ebe8ba7f7859cfb3ff57ed3f6db73bbcadd36e2f721b (by decide +kernel))))
    (s 116 (s 148 (k 7 12 0x127adbf49e9df537b53f90ed06db771bd8bfc964fda76e07717d49facedb7b0ff8fea2f63fe57b8bda4fdb7a9df3bdaaee1fb3593fab3a37ecfb67ea4e9bee07e931bed17b03f8fda775274df5df48644d95ee4bb49fa4ec86d13b49d16da2f4df645ba0da4f50749645fcbecfbb25a3ff49d37dcd646da0f5df47fe931df64b6ebf51ebafe9ff63a734aee4ba9df8dda7ee2f6afb (by decide +kernel))
    (k 8 11 0x28f67fb37fa1fabee97b25f87dd27557e8bd92cafb75d99746ba7d90bf51d44cafb9adacf53ba9bba0ecee59ea17dff74fb92dc6ee37a97f92ec6fd476e7d8bfa5e53dd876db616a6fa2f5b7596db7aabd45de17ee7b17f5fec5fdcf721da0ddb6d17b21fb2dce6dffb399ffb21b97ed4f65f616d73adbd5fdd96e93725b4edcceda7b49d81fce681eaffe37a8bf55dc86dff74fdbbfa77d3fb85b3eee1644d5dbaeed77513f85fbedc86da7a75a7fb49f9cc9db4debfea4fa77efb725b49eabfd5fb03b3eea9e69dabf53fe25b5fe9d6d0ba7df5fcefd97cabb44dcd6e2f71fb (by decide +kernel)))
    (s 92 (s 143 (k 8 11 0x5febe6a7ec87d13b11a8b6a3d4efafe30ea264ed21b9ad996e43b5dda2daff4cfa85a2fa9db90dcd6cfb735d83d17fa2ecb765faf9b30dd3ee57b4f90f4bfe9fb51f63c9d97f6bfda8fc47513745b3edd26e8bb65a97b49f44dc0f6efb17ba4c9db9cfd275f33e76b372db3eece7697f4faa74ee44dbaf44ff5fa2fe9db9debe767753eecb721bb6ddc766b237517ea7acb721d89ec4f643196d2faa397f6c7d22e9e6da7b65a43707b49db4f69fa65b53d986d47abfd51d03b53ec87e2fb03f90fd3ed1763fd51fa7ed3b725b (by decide +kernel))
    (k 7 12 0x92ec0fd2746f50fe8bba7ec87e07eabd8dda7f4efa9dfb2fc0ee43f25b4bdc6f507b03f90fc96ddfa7fa27a8f917721da7d2b92f6a7b9debe75e7596e43f17d32fa8fd7f41f643735b3eecb6e2fb17d9cdc8681e987d3f0d6e43af9d96da1f57f4d6cfb749b95ec5fe5b4ef60f45e90ddb6de7a93f51cf99ffaffd89dc6e90fa2ee37aa3f4fdc96d3b733b (by decide +kernel)))
    (s 56 (k 7 11 0x4ef627aa3ac772d9334d76a3717d63f9df62767dd7cfaaee2fb1394725e5fd986d7faf9f3bc47d7cfb1ed531d6d7fa9fd81daff5c31e75472fe4fdd26e2ff03d8bfa8f55358fdb770fb81ec5fd7fe9fd97dc1ee53765d5fed976eb729b81eacfdb7b29f57d8c6d0fab3f5fea5ed5fb65dc8da16d67abff5fe876d23749b4fe91753f40ed5725fd0bab3f51da8f653eafb9ad9f767fb65d8ddafeeebb17d87d3fb81ec6ee5faafb94daa6d9f71bd6dfa5fe3fac7b89eb1fd676dbd97eca6d5f6a7b (by decide +kernel))
    (k 7 13 0x12fb47d87ecbed07b35bc8ece655da76e6bb07d5fcd38f7186ceb10769fe9b94f749d90fa663dd9195fb4fb81ebe7627e77f45dce6d3f276e3f69dd20fb6f53f2ffd3be45b70eb876f374fd4fc9db54db3ed3baa9f20eaa7c2b679d33e9e7c8b6abd57c41f4eca9ba4dca6de7af9fa4ebe697dd2750ba79f7cd9875f3f13b59d977567f2fa83ae1f59fc4ed536d9b (by decide +kernel)))))))))))
    (s 92 (s 138 (s 146 (s 136 (s 70 (k 6 9 0x14dd8bebffd6f2a7e5b669d4af8c65de99758f649b5deb4e3cddd765fb61b3fec1fe57626d5375db59ebdf527ec7b5dc3dbb2eac7e93b17a0f6b1d70c9fa5778db (by decide +kernel))
    (k 8 12 0x153ae1d90fb1e3ddc5f553af7b54ea9e99fc86ecb6fbd3aebceca7afb87f6c7d53da7ee93ab1bb3ec8fe7f3af647f2fb79eb87d77aeb8ff75fd79faaf6cff2fa47675b9ded0f6773ceeab74fbc3eaa7677f5fb83dac7553acfb4fecbe70dcaeebb6bfd45c41d51d9d7cd32167cfa8f56f256d3fb17f7cca3d5bc95b7deac6dffaebd83dcbee47afbd9fdbe67bd9b6e5b6a9d58ea56de7b47db0dd464afcaeec3b45a77486d47aa99a751f6c36bfd93ed86e8b6f9b51eba64ff877693741d59ce1d4fdc86e43b77d79fa7ee832a6e9b6f9d91ecaea8d9ffe5fab397faf9b69da5765fef3d4fdb86dffaa3f7fecbede7a8fd45da8e4fdbe654dd76e2faa3d58c6db91ecae3cca9b54ebfe4adaa75633e6e5b67db (by decide +kernel)))
    (s 124 (s 155 (k 6 10 0x9dea1e9deafe7fdc675efedbb69ecafdf7723d8bcebb49ed3f643e95a2f6ebf7edcb75533ef62f276d6f69ddabcfdd8fdd5f6cbb2df6dfc8e7bdbae8cda176ab57f52f55ee5b4aed27aeb97f6a3b (by decide +kernel))
    (s 51 (k 8 12 0x28f657387633719db6ed86e4772dd97dd3f63fef7d96da77443f23ba7ec5ecefaa18ffa9da9f73bb49eaa7dd7a9db5dea3643c87d49dbf6d53a9d96f67fd4efa4e51d8feebb693d30fd276476bfd47fd06d77a95f58d17b54ea4f51769d8ffa9d96f67fd49cfdb3bea4e63fbff65f2fed1f75db47ecae70ec66e5bb2fb46ea768cfd8691de26cab641da7fafe43eade51d2db20e9863bdac74c329f4a7e71b69eade53c41b42dbf75c3b2fa47466e7fb2fa57693b35dc7f5e7f55d7bfcaedd7b4fb70ed3e8cda9f5774af5ef70d9ffaeba9f72fb55ea8ea0d887647697b (by decide +kernel))
    (k 8 13 0x54eb8751f72df3deade51c9dda4dadf65b677b37ea0e7ee9efd47196cffaa393b5065fdcbf6474aed276b7da5fac663cbb94373bd97d3bd75db4f5ff73bd69ea7689daaf5d772fd30ea2ef1b67bb54e9af54f25ee3fa9db53ea5fd1747f53b67bb79dc8f65b1ffd532765bd90f4c7e8b9f7a8b8db31edb7a7ff49ca9b9debcfd5725ede7a69f49ec86d63276d1f67dd24f9df647a93b30dc8f6c3b19a5f75db79ed7fe5ba7da476839d7abfb7bebef5ef467e5b71f8b772dd8fd5ff8ceceed3baf3b34dc3750f2ff5ffb19b9ddbff5c3693ba3dcb74fbaf7b4bda8ec6773fdaefc7fdfbb49f29dc4f65bb83db1d906e5bb61a932c6e7fb23baaecb7e5f713da4fd576db6a3d7ffbef53bab1947effbb2dcb6e77719ba1ebde91c5bd5dcebb9fecee35fd2768f6f3ba7dd576d3b57b96d49a5776bb (by decide +kernel))))
    (s 160 (k 7 11 0x59eb6e58c85d22faa6db7b3bd4bfbfee4373fd6dc49f3cca3d5bccf9b723f62faa3b67cdb8fb695b96dadf62fb07b63eb3e6dd17a5b653d7fed3edffb07babed3680dcffe5bb4fa5bb07b8bdaa6e9fb0799fb75fc6cfff54dc1f56346f5b774dba4da36db7abfd6df876e2fb17d7fd99757f36ed536ffd6dd079b7ab7d69cffba6dc86d3b723d6dcbbd97fc4fd7fea3d8dfc1edc370db (by decide +kernel))
    (s 112 (k 8 14 0x21bb6dda5fc1ed8fa6dd8bda86e1bba9fabdc3763f717d8beafedfff0da5b717d20cd9f8becfe97ebdee5b74dd22f9f7e5fb178db757a5fa778dbea3d7bdcb6ebb75dd96d8df51ea7ecf327f5fb77dd4fe9e6cfb693d47fa4f50b6f3d47d17d42de36d1b6a9b91ecbf5fb366ecb597697f3fd91dadf54751eefb695bb0dcff5e72875ffb2db89ec36e9f24f51bf3ff79ec36e0f73bbaeecef61b72fb86eaffdb3b2d91b4ef61b679b86ea364adc5ee63747d5deb663cfb6f48374db6cedb696d61b6cea3651eb6fd8f28f5b7e77b7ffa866cc6dbaedc66e2fb2bdaefd169dde5697ede75e74eee1befdacb6f3d3efc3e6cedf75efef7d3edc369dde66e9b721b (by decide +kernel))
    (s 166 (k 8 12 0x90eba634facf5772c6e5faf79d35275d3e69b59eac6e47651da4e9de86ea4ed636a3d95fd2f58f14686ed2658d9dec43a8dfa4e9eed9fb49f58da16e4770dd89ed47657757b9dd2da5f6dbb54ed774d3eb1a436a9d46dc1f61b6b1d46ca1b54ec6695ecaf5536f7da7d5dbb4dcbf527a9fbb4ec6634dac690dceed53b2bd7dda1f6431d7d6341eebba9fd90daa63edb66cd3ac7a4fa9fb91ea7e3eda36bbeac7da7ab1f3edac751b707b58eac76bf41eda7ab1fa7dc36e936f3b3bea16a4ec67cd366df43ec1fd1b68ddb2ea7e51fc5ed3ba21a93aa98a36dbb20daa7567adba936a9dc4ec67e0f2cfe27f49bb0ed268bd9a6d47adbfa4d17d54d946cf3757d8ceceee27b65d99dcbe8ceceee5fa7db99ecee89eccebbdcef5e7f2fb4ed9a6e436ffb (by decide +kernel))
    (k 6 9 0x69ed27def53fc83a75baefbcf62ff23aa3f17d91d49b86dc5f547ef393ff21d67cfff83ec5ede72cee93b61f6dda76cabb69fb0c79d3cec36e93761da4d8db80c8db (by decide +kernel)))))))
    (s 125 (s 136 (s 170 (k 6 10 0x95ec87ebb487517af9fa7c9f9e7b5dba6d2bb3edbe764353e7ceceee37aefdbaee2654da56e5771db4fe9b651ed9feb345fd13b43a776f9b77eade4adcef547b17facda1759f6b795372db (by decide +kernel))
    (s 164 (k 7 10 0x22f517abb9476b197fafdb3cea36e57b0790fea391b136e43b07f95d07d95c21f99ec1fedb68db44ea2756f6cf9fb695ba1ea5f54722691dbe75a7f43a6768fd34ebcee57735d46c8bf4bea7ee9b689d4feb3edfb74fd45faa76f7b07ba7ec5e5fda56cffaa3d3cda2e4fda7f5633e651f8f6df3b1bd4fde36edb67db (by decide +kernel))
    (s 182 (k 8 13 0x1f75f323651ecb762febfb8bec1ee9fb23a57695b7ce9f7e43e87f90ec1fd2b759db0ed3e24fbe7cfbf21b23dbde45dcdf6574d74ffe79947e7fd54d9f6d1b27ee87b43da7d3bb99ed0fcfbafda77759b95eac753f4efe67486e9b737d99d45bacebbe95ca3d5bd5db36fadf52b669d51fbe6e5b63db58ed0fe8fa9ff54fbe696da7f66fb81ba3fac757f486a1dcd6e67a7dd90dd16f1b759d91ec86e87e8bd3ffaee90faef5476b1a9f759d90d43f90edced2fa83f3febde45d9ff493ab1b51dd3eccb6a3d63ecced8fb43b5fdbe752fa8ff4afb3ee5771db (by decide +kernel))
    (k 7 11 0xb7d90ebe651dc77e57b21963a3db95e8f6aedac76b33de96dc875631eff0fe8bd5bdbe7643b35b41dc76cdb735d99d4fa5719f59f733d3fea8fe6f6b7b7eda5f58feb7963e8db5fec867ffa3763b3cedefaa9f7fec86d176cfd7efbcf553697d45ea8ee6b69fb99ec8e90d43f45ec76df367db (by decide +kernel)))))
    (s 126 (k 6 10 0x93d90fa4f66b74fd9dfd2f4cbb21bb0fafe49dc76d3fb27f8bfc874f727e9ddd3f67f19fd9f22754f4afe4f31ee4fb6b99f27ee9b6a3db0ec36c4c7bb4aea36e93b7bf3eed86d3f735b93ed5e49fa86a7eceee3b6f3b (by decide +kernel))
    (s 66 (k 7 11 0x13bd8efcb66dea27e5bb19b8beb6e5fd936db7b6db77ea2763322edfff19d51fb6ee9b6a3d34eac636d9a75632274c76e5b72ec4fd4722ed7fb1df54d94f57fe8b99f71bb51ed37e63b41f26dac766bb49a8367db7ffc1ee1bb4d93ba9dd36d0dbb2dd275b7b35b9aeaffc73663dacda2f58f19ecf7701d86fb6f66b68db63eac6d1fb27f90fd3f6b3b01b63ecc6e6b71bd51fd5fd1fb4fa776a9b8eda1f4dff1dd8cecefe7fb49b86da3edf36f3b (by decide +kernel))
    (k 8 13 0xa3d4ffbffe43ac7947b19f4fdbffe0f697d63fa8f4ab43753b1eee43b1db6de9ee46da2ee1bb19f46c9fb79dd07547b67f9adadf59f71bf90eac63ce9f7e836fff83da7f6434d67cd6df3efa3650ec76de767fd50c8df54ecb6d57b41f51ed87e334d6d53a8b96f33ee3769fd3efa1f563236d53b2df4fd41b83d9ef53f4d653ea1fdb74d7d1b6a1d93eceee3b6f3bbadc4f517b75b6cea8ed9f2ff64323e44ea7e51dbffe0f6d3d51ccf9cba5bb96fa865bdc9f6371ef52f69ff90ecd634eceed4334fd2fb3fb63da8f5a7aa38d3693f53ea4e50da7f4fb2366cda2ede774db24dd0f53baf3b7bec1ee0fa9fd63cdba9b6a3d4fe9f7d3b41ed47adb96f669b96dc77553f3fd4fda5fd53a9d9476f3d51ea7fdff707b49dadf69bafff83da5f58f3ced43671b (by decide +kernel)))))
    (s 83 (s 149 (k 7 11 0x4be9f763b23e7bda5f5f3f75b6ce887e9b697d46ea77d2f47ed2faa1b38da3769fb4dba4fc8690ebdee3baf9b63ea5e4beb4e8fdc36d0b685d86fb3e38ea2f66bab3b42dc16e6baf7a6bb1ff86dbcee3768bd44fb1f61b27e90ec3697e9c690cc7b4fc69b79da7f61babb93b55eec3b51a3f63dd3efc4ea4dbe6d0fac7d97dc8687c85d49d57f6cd13b70dbf6df3a8bd91ea5ed5767bd5ddbe751bacfa0b6ebb75e9ef577717d46ec8ed6770fb69ea2fcdbab1f7eec86d8f6979e7711b (by decide +kernel))
    (s 140 (k 7 13 0x26bb239ff36f5a74bee47affa9b6d9d97fa5e3cd35d70c3ddb6d9f7d8faf991b735d9aea36eeb727d6ced3e97dd36c93697d4ec71b98ecd659ec8f58f74fb97ec7e86fcced0b6f3b6dea2f50bf0df79dd77693537e6b3fee376c7d90ec3697db1f61b53e97fd36e43a69f7fda2f5e7f47fa8ecbedf36fdb (by decide +kernel))
    (s 68 (k 7 10 0x47f53be71f4eeb675a7536d67e05d77c8bb42dc7f4e3e9dd59ea2e7fdacf517416d0b71bb6cea2fdd7a9df38da77567e53d45d9bf58f685b79dc8761b54769344fdd724e86ea16df371fd79d1393fb35d8ffdb698c7dda4da2ee0b669b7edbaf5a748763b5b6cebb49b42ed76b0ea36e93b8df7edc8f5e7476e3f711b (by decide +kernel))
    (s 50 (k 8 11 0x23faebf8deb3f5d76bb927aebd67dc4f5ff667b5debffe373ae3ddbf6db3b2fd89dcc650ea4e45fc7ee63b1f8e3701d4bec7ed2fac7a6367bb79dc47493a8db7ec8bf7cec4f63f22eda765bd3ffbf68ffa76d6f71fd75fb3f52741763ff138f3b6db5decc6ce3713d75c7bb7edc8768fb45a5f697d4ec97d4ed6db9adcbf62772fd90fcd67efc06d8fac7daef9eedfbe9dd4bcc78e3731b79ddcee3faebf8fea77d17aebb69cb7b8deaefda733f643f059d76fdb7cedb753b4d6d8fb35f80dd77517ac7f9adcc6de774fb (by decide +kernel))
    (k 8 13 0x127d4eec8ee67367637f65d7edc8762371dd18d65967b17a476e9ba1da4f4d3ad9b80dbaf61f4dedcbb51d8edbff5e7537dffaf3a9bef9aafb2da3b6b7d79ce9da1fc46f23647b7fe9c688d65b63ea7ecdb69daab6bbd75cd39f3af3b36fa1763fe9db75ec47d6f2df6233ce8fdc6f6234475e747ee936d3d82fb3e79ce9b26da374b7a8bb72d379ffad9f88d23d99d49b77da2f5d3efd9d7af390b735d90cd9b80db975f354763b71bd7ffbe68dec46de71b6d3b556e3bb0ff5bed576236e9a37b11a936efb43ec6fd0fb059e7731b26dbcf6afe85d96dc36ca774fb (by decide +kernel))))))
    (s 139 (s 136 (s 150 (k 5 6 0xebd9ac95a8fb59faacf9b95faef52bab7f75dcae75ecaea3faef5d74eeedb707b (by decide +kernel))
    (s 126 (k 6 9 0xabdb0ceb913aa3f67d37f8dd9f767faf3b75d21d9fd45a676cfd75fcefe8bb33bb6dccf677b97f82c89ba7cbfa9371fb10ebcf69b767da8dbe76a3f6dba4d2bb (by decide +kernel))
    (s 70 (k 7 11 0x2ef5532ef60bee9a0bab1b03735b3feccf60ff239a76bba936c7d58eba69ada4f5d3ea9ba6dde763fb2ba8b5b6ccbb07d82ed37e57799bbcd91d3eed36dd3761b3feb4e45eb1edffa7bf5ddd26ebb6bbd6cebe6a2dccf57731ea4db4f56fe8f9d3576ebbabbd63d49ba6d8f6e93af3d54fba6e5fb2bda2d418cb761f26ed26ebb6b1da1cb1da2dac75d3526edb78db (by decide +kernel))
    (k 8 12 0xf7b33d83fc87ecb6ffd79c9fbaaea17ccbb558df21ed636a3d58fd47d2b2576a3526d17a1df74dc1f63fb07a67749d95ddb6d17a9ff47e9ff5a7f07f95c8bb26dac74df59751771bd45c9fb32de36d17a87d45ea56e93675b97ecbf63f72baab75db79ea8fd7722752728fdffabbb3dda2f647a89f3fca3b8debaebbda7ee43a79f51fa8f5776bbd44eaceda76b1baaea274cf68b947e89d51ecaeda76f9b9aeb4fe3753ea1fbbfe47aebd51fbe6d13ad3f7fdb675633cee3f733d51cf3f79ebaed13ab3a5fa8bb69dc1ecebb61f97eac6a8db4f563f49b95dd76e37af3947eefd3dda275e7ef3dbbda7ee93b07a8367fd69d0793f1e75774af5a7705f77dac6e9b67db (by decide +kernel)))))
    (s 116 (k 7 10 0x237a6bd37d9ffe57a8bb7eeb67e37e8bf55da4f4a7a93f41c9db46ea7e95ea4fd07276e1b693dacd0fb75da774fff1fdb0fa2ee97b1ff8fed86d4777bd91cb1dacd49b87dacf53bf35d51da375474aed63abfb86db6ed1bad9f45f9f75476a9d4ecebf3eea8eceba9d8eba9da67765d4fc93b45dc1ee67b51d49fcd7e3f6b1da4dc36de769dd9deb4ee9bed3d3ffc775171f68fca3b72da37663e95b45ea57da7a85917236d47a7db9adc8f69fb23aef6d3d3ec9d963735d75fa7ee93705b (by decide +kernel))
    (s 126 (k 8 14 0x83ea2f5a7ed3d49daee50dcd75b375dda8fd16b2ed67e4369fd69ea8ebbdd9610fd6763b735b8fd9ff68bad9b46ecd7da7a21f9afddedf334f5e7476e3f67db3fecaf66bed9b9aec17d3f1a7577f43d69f9eee0baa3bbbdbe679ed4669d1db8fda56e67ad9d9bdcdf5f3aebf9ddbcf63bf59f99dc7ee43b65f4fd33f83db875f35369debe7e3b546e5776db90e9a75d7a9fb82da7f6b36bfd22ea8edf369fda6c9fd9addb74a314769b6cfd82d35b79ed66eef6d3da2d2bfaccf9b3eda7f4d31a760b69fd8ffd66d77a9fda2ec16e576f9b4add26eb3ab3f46ea575b3eb3a8768bfa1ea2fd8f695d9ac93a3f28ede7701ba8ed6766bf51a3f759d79d27d99cf9ba4dd4763fef9d51fd26cd3759da2d51ab3b3bb7cee37e93685b95eafe70ccfa5fabfa573ced2770db (by decide +kernel))
    (s 66 (k 8 11 0x3af603b0d9df36edd7b33a93f23d80db6f57fb49b86daaf663ad3b80eb6ee8768bd51cd39d74bed6f6cfd75e9fe4efdcf513f2b9476dbb44eafe6dfc06e93b2bf82db6766bab1fa0d49ba0eb97e83aa9b80daff6636ffb8ddccf643abfa63749d95fbe6d17aa3963a89b51eb1e9af9a755374fb5fd01b63eaffe7fb59f70eda7eb3516ea347ed7fa93f99eac6e9370db79dac7687b77967ab1b4ed9e758fab1b46dcbf683b2db37eafe4ed9ff50fe8db26d9ef65f2c697eac623dbaf66bafff69dbcea7db4f5fff41f59eac6d1373bd58d6df70d9f6e63b59d8fdd67563526de7ecfa1b707b (by decide +kernel))
    (s 166 (k 7 11 0x12fd51fa2769f2ded47b0fa576f3d49fc36d53b2df96eb4f643ea99b367dbaceb66b6dc36a0eb4fd1b23749b69fdb6db3f4d3b4189b78db86e9ff5531f6ceb749b83db6f5d736f60bb01d7fdc6ed4767dda4faaea5ea8fda7f4fd4fca3f8ddbfed9f41edb3aa9f80faa76c3b4991b707b9aea4fe93f0db79d886e6fb55f51eadfe936a3d87d2bb51e94fdb7f73d6dfd26ceff2bd79fa4ee1b6ffd96fcb74fb73bdb6dc369aecefd4327f5531f7ceb67ddc6dd26e0f671b (by decide +kernel))
    (k 8 12 0x3675c33e6a0ec1fd47ad99536d9d70dbe76573cfd27ad9aeff07bb6d9f6e6bb35da4d05b83ed66e93b05f6ceac69add06aeda5760ff7db6cea57ebb23f56f5b6c7b6b7d8ffadf5a7f1b9e7366f1b68db5bebce8ffc76e63aa3d82dbaf65f695d46f9f646ed06a5fccf6376ffb8deb3ee0f72db5de9e7d1be93d37c9db8ed1dd50c8dd30ed77d3b6f3d8edc7edffaffd83dcb6ccb72dd50c6df4ed55b79ec6f5e74aed47ae1d49db876bbf2d943707b3edc7763fa9db69ebaf5f3f1ff98cdbda0eb6fcc370db51dcbee83b49f6decc6e0b36f547e77f86dc6edb7af9d8fdc7f6a3a93b86dbcef3b671b (by decide +kernel)))))))
    (s 69 (s 160 (k 8 13 0x58758f1f7693b61f51dc6ee43b05f3eed27dff707ba6ed866dec7fe274b6e1b1ff5133dfdc344f60b72dd34cd9ac3effba7eb6751368fb8ddb6763ba8da9b53ee5ba65d46dd86d6f761d72ecb6e93b4db6ce9f7e6343670da2749bf1fd54eb4e96dd0f69b576a4d9f6dc3a7bf46dbfee0f649b90ea7680e93696dbbf5b7f0db75ed874ef69dd7cec4fdb73af69f64db6decbfe1b689b5bdbff567effd51dbff69fe53b82ebde72ed26a7dc776ab679d77faa63edb6f61b677b86ebff693f35a8771dd3cec36d47edbb44dc6ee1bb21d3ed05b96ecd7e935276ef68da93b43f3edbfee0f685b75ec6e3dea36b0fc768fdcb766bf5dd3efd26e0f711b (by decide +kernel))
    (s 153 (s 136 (k 6 9 0x13fda7ed26e5f19f52fefdfaed21b67ec3fe43a95d4aedb6ebf6f3b95da7f4fbf21faeccfd96dcd752bf2bdacd9f764376db51edb76bb566ebbb65f4fc7da43749b83dc3f56f53f657477d27a8db95ed7ede76e9b (by decide +kernel))
    (s 116 (k 5 6 0x10fd9aecbf66b1dee3bb0fac36dbb8eec7fe9f48766ba8db9aed2ee0f73bd49d35a1b6f3b (by decide +kernel))
    (s 66 (k 7 12 0x107d89fb6e69eb6e7fdc4f6eff359fff07d86d4df83ea77dfb53761b765b79d9a6db7af3d89cdb89b6f3d86da36eabafff55ebced6faab9b7687d51faae7fd0dd8cfd8fd3b36eed774ddaad21d86d89d9add6679dc876335666ddadf48b227e5bad3947e9db70d936e43b0df67dcbeec3b319cbf3fa6b4868deb3eddfa47f80f9dfd1336ee9fb2b9e771db26ea27e1bb1da5bab7b97da1f51321f527713da4fc36dfb70dd49ecd753b719ba4ecaede76f9b (by decide +kernel))
    (k 8 12 0x9aebcf5c31a7547f1ff9adbcf53ff6db3ed9ff5b32dfd1b6abd6dd35f7ffcb6d6faf9d79dc7fd47ab7a5b71db80ec1e49ec36db7a6bd6dcf3b47d9e7637aabda5d07b7fdc6f5b774bd41d07f95cf3b51dc4f6370b769741edffedb947f07d96fb665bdd2760fe93d86dbcec9374db5debbfe77b2f9c3687d5decbed77aabb7cdd27677aa1927486d77e77d43ec1ed576ffb67ea5fd0fa93f55dbcedffaf98a3a65a3ba9db7fec675e7669b9ddaaf5e73cf53b6f3d34fb4ee3f665d6cdadee5fb1fd89fbe6d27b35a3f487663537693713b8dcffb3bed2f4d372bd6cda4f64f693daefdde33dbced476abd9aeb4edffeabd7cda276334674ef73bf4aeb66d433ced1f6fdb (by decide +kernel)))))
    (s 167 (s 121 (k 7 12 0x1d3aeba3ff4bacbb1da7774993bb1ff7cdc7760bafda5f689d4ecf9b95db1f65ff1dd8fdcbf63b4aee57b1bfa5e96fe7f6a9f67db1f623ac7f47dc7769bb1fa5f6a3b7bd9a75d3eb7d8fda76ebb70dd7cd1ff8eeb1e86d31b7bebe686d2fba5ed7f4b76d3913b499b32aee57777ba3eb4f63bf1fb9fec77df32dee7fb1fd9ffc76e3faf9b59dd1f65fa8ff7bdb1ee87677d5bd1ff33ea1f4b76a9f86eace26db3edd3b01f6ccb7f63e947ccf6f9d20fc3642d9aecdbaeba1bafdb5bec7ed3b68db (by decide +kernel))
    (k 7 12 0x20bab7f82ec1fdef4bed0bb07b1fb1f9fb6ffb8fe9ff56faaba3f705b83fbde3fec1fe33b35f8fdbfee8771fd97fcbf663ef9d8cdbf6dd3af7b9ddbf75a747f5c33a67bdaaf61f72bb36ec1fd9f25766b27e87ecaebbdc1f64f4bee0b705d7efcbf4ff446df36ebb55ed8e70ecdf68ff2fac775df51dc4756fa6fa3b705d5dec46e23b65b42ec76d1b6b3b95ec47e0b4ff623f65b77e9eee57aef91b731d7ffc76e8771bb (by decide +kernel)))
    (s 136 (k 7 13 0x3cf5d3f43f74ecff4efef3b7cea7f5273cecf76f9d4fe9de79da8ee3f6f7d75d2ff8dce9a87e31d4fc65f8dec17de7236cefa7db3ad1da6bf05d75d1ba5f71fbb0dc8766beffdb6d2db3eeba697dc8756feebb9aec8679dc1edb3af38f7ecfd47d9ef5136fdd79fa7eeefa959e7a8dfa1fd1eb6dbcf65b556dc372bb (by decide +kernel))
    (s 116 (k 6 9 0x1df63ff1df86cdbf9fec7f63fad3f51fceee5774dd95fc36cfbaa9f97faa7643ecfd95dd36d27b35b83dbcee5fa93d7ec69b5bd49d34fcaf4cbe7dab367bbb0e9e7ec3b35f32f8e6e6bb59b23d9976b3f35dacd2bda4d9a6d3f705b (by decide +kernel))
    (s 126 (k 7 14 0x7febce97cf9acb1f75c373bd97ea4fde76f9a1b669d2ac79db6fb87d276e1d34ec4f5276ffb3fd9975b367bb3fe9f7cc3e7fd3cda8ecd3a778ffed996f621f55ebe7677b13927effb5ddbe765f4ef527f4bf69fbfede731ecd3ab7b44ea8663c8fb3be9a67fe9a63fdb8758fb43a7744e7fd9f7627ef9b33ebced276a3b1edd274fbf35a57a69d33fa4ee5fb6199f6f3b82d2bd90c45d9dfc37d2b186e43a7db70d9df643a89b3efbe6f1b6f3d95fcff527ecfae7e93d95dcc6da7af3a5747fec371db (by decide +kernel))
    (k 8 13 0x3eeb87ccba7d9ff675d3ecebd8dda3edb3b19a1b50f6273ffe0f665d54c798efe69a376a3b6ce9f7657f49b26e9f68cdd2760fb21d95dceee1b6f3b82ed67df33af633f2ff7cf8f6cd3b19f9afcbf633edbf8febdfd53ef3bacdc1f66bb2fa336e1b3edc175c324f5e76d9d8ccb7b46dc6f5e728fd132375e7f2bb8edcb751bf13d50c7dd6cdb86de7a7df7cdb8756faf3a3fef9ba3d9ff527e69947f1ff8debffe0f4b6cfbeb7d79c8db9adadf5e747fe0baa3f96dc76ec363dd49c69a5bf07d96fcaf5b367db79eb6689ea8f6376fff96dc66de7b19f23fa268debffd3fb2bf79d9f6e9372bda4cf3f49fc36e9b649b (by decide +kernel))))))))
    (s 153 (s 48 (k 8 11 0x26bafff96fa8f543a6db8ed9ff51fe7fd7ceb4ed4767db44ea1f4ff697d5bec1e96d96ee0fab3f55c4dd3fc9d947677b7cea767cecbf657436de769fd79faaf5ff707b49dbe75e7e9df7cebcfe0f24fde7aa1b3edd86db7a9dd7cda775f3eb7b8dd1fd3bea7fc4baf9b86dbcef3b671b7ceb4f5f3f1db36facf5cb276eabef9d4efd676833e68ed936d3baf9f34e98e7ffc6ee37b35f70d07b6debe679d9f6df3adb957acf947adbb8ddc1e31eb4e58eb86e5fb35bb4eb4f6936f9b79dc36d0b71dd4afa8f53f6f3f90ed2766b6ffb90ecc670da8f677a7ff3eea5649db4eecba65facfa76df36fdb (by decide +kernel))
    (s 62 (s 66 (k 7 11 0x12fd83fcbf52728ec8ba89f55db4f5673f762343e35dbbf50fea3f59d1bb49eb4f5136abb7fdbaf50fab19676cfb24ecee97fa8f63b6a9f9deb4fd8f6f3b55ec4f63b749dacc87dacd45b7edcaf623689d58c9d9e76f9ba3ebbe9aec3f63b6e9b9ded2635cf3b7fea767fea8ee376dbb (by decide +kernel))
    (s 56 (k 7 11 0x1f3afdf77eba6a7daaf5c33f7e231e759f27679dba75f3afdb87ec46d27af3b29dc775c3afdf3cebced276f3d50da8f62361db95dbe75b746e7ed1fd4ef9e753b24ede7719b79ec47dcb53fdcbac79b74bee8324f53f6bfb88ea86a3ecee49db87e5fb35fb0fd06a4c79abbabbf90dbfee8fa979e7707b (by decide +kernel))
    (k 8 12 0xabd54fbbe4beaa7de7687d49cdbb41eaae4bc97d24d4db55ea5e88daa7557e87d6ddaaf52f3cedd36ebd67fcff5df3fed2faab9e76f99fb667b7cea27e5b1ff4d3707d69ebced276ffd6cdcb75271e76433fee37adbb83ecefde7693d90ec1fdff6dba1baf3b24dd36e1fab1d79dba6e5fb21da4cffb4fe97fe9fb19a776f3b69ea767cdbf6e1fb1bd69cbbd83dbfee47af3b88da8ee43aa3f6dea7e4ed9a75536ffd3fea4edb33cf65bb4bba6d926d47adbf58ea8f6776d99e76e9b95eb67e1bb19a776f3f9aed27dff719d9dfa4e7cdbf6d2bb07f79ecaee2368fb (by decide +kernel))))
    (k 7 12 0x69ec1fd6fafd9df4bf557f0fb97e9c768ff1bd9ddaced27aabb83db86e0fa9d8fff0fa47b0ff55dc3f5776eb99f6ebd55cd3d97dc465dea1f53b713d69dbf6df36b3d5df997e27ab3f55d07b38fbbf58f46f5676f9d3bcb3957685b35ea5fda723edff70dd4bf9e7d3b25f6372a758f477553ec791f31f4cf693b69dc7f50733f553e9f92769dbaedc77643b1ff97db4f52f256d8f24f53b3e6e876c7d47fa7752f6838f3a959d324ed1b6f3b (by decide +kernel))))
    (s 160 (k 8 14 0x123d4eec17e472cee1fef9d69dc8760bf2dd42cf9b75dc4f5c3f0df82cd3d75c8fb59eafe72fcd659ebffe93749daadc3642dc6ee37a95d46fd0eec3f49ac3b1da3f711b7fec163ffacfdffaaba276e5da4eaced2b43669dc8760beebb83dd7763fef9d7ceafee276f9d72ecd67ffb6e7cd1fbb0dcd750bf01b89ea275f3685d42ea26db770db44eb6fdeff13d55ed87e5bf1fb7fdc3624f9a757f1c6cd3ad9893e7191f6dbd7fd3ff80ecb7e3b4fe72dcd67fed26dc3a89d51fb6ee1b685b8ddb976bb53689ecbfe6b43670db97627b2df9fdcb7637f35b80cd3d42ea26d3f526dff707b9febe6aefc7fcf7b5dfa1ed3e77dd56ddfaa3d5fd07a4348eaedd26e2367db (by decide +kernel))
    (k 8 11 0x97ea8fd9f3e7677ef79676c7d5dfbffe1fae9b87ec46e4767bd4fce1f8eecbf5df6ffb77ec8e67fb975df3fed77723d54f96e67ea5e5dc6db82ecbf5dfeffb51daaedffaa3f46ca3d88fbff693f0d90b6b1b77ec76d6771bba5ecbfe0feabd83fcb75df705b7cd35d8cfc7766b47ee93b05f8ffcbf69beefb8ddbe7633f35d8fdbf6e6bb1ba6bb43b83dbfeda76c7d3dfba753f689d55dc8f61ba83b67da7f6233e6dd7685d8de9e675faaf5673e765f1afcdb6f7b8feafe69daa6d67b3bf54ea0fdefab3b4fd1fb4eda1f633b3bf31da3fd0ba7bb37eaced8f71fd9dfd27d63b5dd9dfd37e5f70db6ced1e58ec7757f6a9db7c9fb21dcef63ba89f5fda7e35dac763b4168ded4688dc7ee3fabfda8fceedef72bb4eeb4f53b47fe5f69dd8ffc068edcd6d476f3b (by decide +kernel)))))))))
    (s 114 (s 131 (s 130 (k 7 10 0x7dd3dfd2f5336d3fa0ec6fe2f4d6d47aa3d5ddc5fd63727da7ea67e77b17b91dd3765b49e3feadee37701b59ec8e51ea7fd5746edef6e7d9ac8b9cfab7a6b266d47a85917e99933b23b4cea2753b22ee376b3b3ee9f74c7735f5dd8d752b227663507663256cbb66fd45c4dba0e9bfd17436e1ba7bd31c8ba83ae7977779b51e98ea7eacec93a85917689b3edacf517276da771fb (by decide +kernel))
    (s 127 (k 7 11 0x4cf63f4d7d0fa9da47f33d98fc4fe67a3fd9cdc8ed6fb43a7346ee9b701b8fecc7673abbd33ddb6d3b717da9ed1f527777f4efccee47ab7a0374db90dd2f4eba71da5daa6e5fb21ac3f49a6b74bda4ecd6e8f767db0ed2ee2fe8bd4cd13ba8db4f68ff1bdb0f93750b733b58da67577f23fa1eccfe276a9d99eadee37701b45ea6645ed2fe3734ed671c765fb2fdaed41b3eda2e69ed07e43b35b4cdaeee3f72db (by decide +kernel))
    (k 8 12 0x93d99fd1f4afe9f947f2fa67f35b4efdb7667f1f93be93d7bfd276db4cee9b721b37ea8f50b71bd51ed1ed63671da0ea16da7f4bd91facee3f70db51ed77e6bb31b86ec664cd9d7683e7fd4cdd1ed77f17d96d17d89dcd74fbe99947ebba47701b9aeaefe2fe99947ab3fa1e9fe54c7df3fea66d77745d51d2fd96ddb76436d3ba0dc7ee8fa9df9afc8f69b689d5fedb7d3b71bd4efd76e3376dd8dfa77d3ba99dbbdb4f62f5b7533743ba6dc86d47b01f58c87d54fd863ef9874fb1c6e7fb2fac3f4ba3f266d7772db99db9ee3fb2ff73eb4fd33f33b8fea1f4e3ae1b4efccee93761d38fcc6e67b33d7bda875bbf21b98d45b45ea6690d47f5dfac75bbf19d51ea1e8cfd76d47b21a8f69db99dac757f48753beb3b90ea67d7771fb9adccf5efb1f8e3703d59cf7f58c85b59e9b750fb19b5dd9ff64f4667bda66e5b6f9b (by decide +kernel))))
    (s 116 (k 8 12 0x98ecefd6fa8bf8efc7ee1fe99d99ec5ed7fa9df8bfc0e99fa2f4efebfa3f6b7b8eeccfe3f53f517727b86da2f4f3a9db9ded07e1b4ff667536e9bb4dda7dc8ecff6a9a9bb17f9adc06ddfb4bf9dfce6a6fa8f63f4d6e6bb17d5bd35a9b721b9aeaef667eefd98f9df57f50ee67e93bb2d9f7533b47b4eea8698ed0e49dcceeaf733d6dfcd7667ebff99ecaed7771fb8edbfee83a7dfa0e9d6d3b28f62fea7963699d51faeeabfcd7547f1bda0d9dfd7f46f547f4fb9ddc06da7ad3d45dd0753322e4ee9ffcfbf61ba1ecd651fd3ecef671da0fa77cfbebfba0ec374eb6efd3fd27d6dda76d634aee3f705b (by decide +kernel))
    (s 141 (s 143 (k 7 12 0xaeecb6aeeb7690d0fb9afcb756fa9df90c85db0cbfae3e99a5b741b4ced8f6c3f2ffbbddb76dbb41b90dcd6dff735db6fcb69ded07e1b6a3d87db9ee63b03a1f277e5fa97d5fc99acbf41b86dadf567a89f4cdcb6dc374fd9fd3ba6b2ff603506d13b35faedcaf6b72df5a7486eb7b41f9add57e77ad397fb55f5bdcaf533f63db0dcd6ebb69db3beafe5bfd07d0bb49b86dd87683eb1da7d9dfec3a89b51eb9fd6f56ee5b705b (by decide +kernel))
    (s 128 (k 6 10 0x7dd5bec664cdaa76334bed17b0df4ec9dda6d43b54d17b9deadfd3bf23d98c53db8e9dee87741f96da2f6f34869cd3bf50cb7d5dedde2efde677da9f5135e6a1dcb6e9b6ffba0ecefe9bf4dd7ffd07e9f4b6d47a8b8efeb7b93d05b (by decide +kernel))
    (k 8 11 0x3ef5cf53e86ea7681eb875cf653b95dc874dfa7fb44dc375cff19b7fecb7e0739e3bec0e73c75b4cec5e9dda8ee1bb17f82ea17da7ea7b42edb761b4b6e5baffb7ddac6e77b21f81ecb6e63b19a4fb0db50ecee87db6ee57a8bd98da2f547f2df54da8f657f41fa1dbfeedbaa3d6dd43b93d2bf82dbdedefa99d86fa8f61f677b50d0dd51fadfdef34f62faa3b58da16d0bb1997fab7b86fd0761bf19a77f49a1f6dbb6ded0e5bea16b2fd5e50da6753bb6db6dea868edddf6cbaa1f53dd36e43731d45ecc7d536a3da0fd0ed33abbb53ca3dbbfd87d0b2c6e5b6ffb53ed37e5b47689fcae98cb1d51fc3edcf733b (by decide +kernel))))
    (s 91 (k 7 12 0x1a7aa3a2ff03a1ba53d7dfa8edf7b2dd8cfa17e73b03b45da9edf7affa1bafbd7cd19b3bd49b5febbe5fec667ddb6f63b4be87dbfe9ddb9e8eea2f633731d86d19a73703b4edcced7faa3a33aa7b5fec0f63368bd81faff607edbb3bda76dffad3f97dd07667ee7a1be5bd4efa776336bfa07739b8fdc8f667b17b51f9d747be99f51fc1751772db6dea2fe1fa85f51dc5f547b23ba6dc5f5f7b03917739b86da6763345f62fb33d3bfcbee1f6dbb99eb6fcbf4efdf7717d3bfb9e9cfc0ed3b701b (by decide +kernel))
    (s 151 (k 8 14 0x20bafff8ffc8f6036dbd7bdcaf5eff0dd8fdc06a0dc3f61bae1b8eec4fdf36bbd8ffc4e7fdc6753b3ff68f6dbb99dbdf60327f5b720edb7b39b9aeac634dcb7e3bb1dd99dc0654ec666ddbe649dc374c7a9da67719d6dfc06e33b19d70dbded0b6fbb8eec4fe1f36f61b733f9de9f75cf701badeb6e7cc7df8fdc5ee33b13a93f19d69d3bb7feb6e80dd075c3afbb7bda275f3b13b54eb6ee3f68bb8eec4fe3baffb50eb9e7ffc77e2755686d0dd7dd19ba3db1f543a89a27f0da27af9d7ddc368cdaeeeafb3ba33ae7b51fb9f57769db99dc3f5bb43696ebe66dd19b7bda2f5dfe9d91344f6ab43682ec176ab70da5770dd8cdaeee5ba89faad05f69dc3763336ee3f6ffd93cfbd55ec8eddf719a03699b (by decide +kernel))
    (k 7 13 0x8ee98fd07a99b81fc0766bf199f771fd31d03d8ffa0fce3683d3fdc5ed7fa89fa8ebef5136bbb8bec06e57a9dd3efa668fdc7f63bf43b38dc77627b4dd80dc7641da6752f701da0fc7f663b33b8edd0ee3fb01907f1dd90c97b9ad9fed63b4bd9dd1fb69dbfee67b41d3ffc06ca7f13d99fc3763f735da0d3bf3ffc06cfb717d80fbfe44ec368efc7ed336e7b3feac67bd2dd8bec8e9adc06e0b67dd3eea1ed17b41d3edbdec9bf13d7dec66e67f61d22ea16def69db96ec5fd636e1b (by decide +kernel)))))))
    (s 130 (s 128 (s 154 (k 7 11 0x4ef64be9dd51fb9fd47b3bb8bdc97577a9dd9fdd0ee3f73bd90d39f51ed4fe4b70fbabecee92fd0f6af36692fc3ee97aa3f51ed4ee1fb6bba0c85d42ec36d1b2cf53b725b93dbaee3fb4ff46ea5fcabe8dd86c85b5bea364edc96de76c7d30d4fda6da5f5dfac7b42faef52f2364bec36cab763b4bea17d0ba8db4cea362afd3f50b697da7ea16f0774db86d3fb83eaaf4fbaa3bb0fd3ee5b699d51fc3764b717a2faebd92da7ee2fa5bd92daced3b723b (by decide +kernel))
    (k 7 11 0x107d8bfc9659fa9f5774963cece6a7fc9651db6edd7aebd79c63b59ea9f5e7e55b4edc7693dbaf5df71dda1ec97e5be99d8dec5ee3b6a3ba6ecb63cec97e9ba65b0eda76d6f6e9d79c97a9fb2f9df72dd51fce7ea7b4ffa9eafee4b723a5fae9a2765bd55fa5fd4746ee4f6ebd6dec8ed17af3b45ea662ee9e6d132ced63a79f2eea17d33651d45da8ed6f70db4be957e1be99dc4ca3f63c99d74e9e6d1b516e3b745d51ec6e91ebaedb7587e9f761d92db1f61b46e2de9874cb6a3f6ddd06e5b695b (by decide +kernel)))
    (s 123 (s 134 (k 7 13 0x45ea9e79fcbf5df725d92ecafd0f707d58ecaed27b2bd42da8f563687b97dc7f65ff2bf95ea3fe5fb1f94773bb55dcaf4dfaa3a57a8d90b725b53cc7f30ed77e4be95baeecbfe7f53e9dfc7e95fc1e53ea26d176f3b69da4f607f07d59fa76e43aabf69da2f6e3ed3947727b (by decide +kernel))
    (s 74 (k 7 13 0x45eb4fd17a8dba2ec1f673721d92db4fcfb65d8ffaf9f6de9ffcbb72df26ec7645dc974b72fe7ce977e4b1dee3ba4db92ec77ceb6e1d83eb4fcd36d9b3eda8ed47ad3d3ff976e3b1be69ec776833be96ec96cc3f1dd3ad9a75b36a3b2eeaaf4c36d992f67db3ae9368ecefd3eda2ed1f675d5de9ff547661f24e9d6cffb21d5dd9874bbe3d947689b96dc9f4eba65d30db4ee3b699b (by decide +kernel))
    (s 124 (k 7 9 0x5774c3a8b9a7f1fa3b743da2d4fa6375dda0d1da634c7533f4194771fd8eed3fe636f3b97dd7768353f6834af6474b6edb6d3da7d31b83ddc747b47669ed0e42cd3da0fcb6cfb6d3d53eb4fe5b703db0eceee4f476ceb68dd51ea163edac6e57b0796734fe3fb41f90ed3febb743bc6ecefec3f2dda0dc9ed3b725b (by decide +kernel))
    (k 8 13 0x143d69d2bf59fd0f5b7711d77dc1f6234b7edb71bd9cfa2f63b755b4eeb6651ecb7e576b3f46ed0fda740ed1fb43f4efb6ee4b671d4cd2dd8ffcc644dc7753b3cfe374aecc3a7df83eb87e57b1f9a76ef9476efd83c8fb38ecaf51f6a7b95ec7ea1cef913b2daa7f1dadb699baedc6f51f4bf58fa61b97ec7eddf28ee0f46f663a8fb98e9a76a771d957a87a374bed4768bb53d31d63ca1d2bd53b8ec69d69fcbed3374fba6ec6fd1f4e763b53670ea2ed4771fd4cecae8feaee6dfd0ee3772bd8dd07bb6dd06d33a9fd6cd9875b31874bb72db51ecbe96ed06ceb4ef65f27e69ebcedb3679d4fe986ebbf2d947e61d47dacf50b6b1b3edacf677b41f6ddacf4e36a3d4cd4196734ece3b71917a39b58ecbebedb6f677f4db93da76e4b721b (by decide +kernel)))))
    (s 143 (s 76 (s 78 (k 7 10 0x35ea9fd7728e3feb6fd07e7fd49dade23ecb7647647d2ed21b5bec8fdf366bd5fd9775b7f27f7ecff9076a3b3bda0f5f3e67d69d2ba6b70da4bb35f7ed9c74fbf35d92f8bee1f65dd44d07907e5dd26c67f32dbbe70e9bf5a76bbb90dacec9bb2da4b3f749b4c7cffb0faab707da7d25b9adcc749b4967cd9a75271a762f4c6e5fa4db18ec6f547b2fb1cddf697eddfed3576eab72fda7fc96e436bbd41c97a1b68bb (by decide +kernel))
    (s 68 (k 7 10 0x263af9f7ec7d8d7b63b7cebbf61b693d98fbf6d17731d91fd8752bf0da27703a5b6fdd95ed87e5b72dd86dc6ee1ba7fd26e99ecab3e749be61b31dda761bf43d3fdbbe8decb76636fdb4adb875df46f6633f6ccfeb3b3fe937e3b1bf49bf0dba2ec868dd319fb68bb5dda2f5674d7dfbb2f9cfaef8cfea3f59d9375fb22ee4367fd24f9d698e936dcfa3db98ebf6d2b6d3b (by decide +kernel))
    (k 7 12 0x25bb07d63db1f51725ee5bb21f95eafe4adb4edc3b2fd69da5757f7078fbee1d32daeeccbaa7b3bed8e79ebcf63b70d917703d96dcb7643ed3bb6eb4f65f6a1d69ec6e3ffa56d7f6e1d32d9ef4c7b1b90f707b5dda9e92ecc63fea2e1eda575f3177cefad387b72db81ea567cd23d7cf996e3b721d96d0db7eec6e4afaffdc3afdf32d9ff60f6bbb53d79b30da2f5b7b25d96fc7669db1ee0fb25a5bef9d91dc3651da9eb4ec37e6bb0dd4acbfb9bd9275c3a61a5b6efd86dc86d77675b (by decide +kernel))))
    (s 83 (k 8 13 0x4d75f352642ec466deba6c9b735d90d1daab6d3d7ef987d6321f643366d07a8bf79ea7ed3b725b70ec8f5e771bd79c71b89ec468debcecf768bd69d23d69d81f4edadedb3af3d98c9db7efb1f623711d45eb87dfb667b3cea2fda72765bda7f637af39fb2ced3be71bb9dbcf5a7af38cf679d45fc0fe233ce3dd9e7567eb3d79c9db69cb7ba7d996e6bb1bf79c8bd69daee3dea168ed21d42c9dbaadbcf5fb4c6d67af3d3efa2ecfba9db59ea175176d3b88e9efd77761b59ebcf51771bd59fbce59ea2e42dbf64edb4ea7da26d13b0d967eabd59c8df86c8dd86c85b88da7764fed3a43e7bd42cd9b79d99f577efff44fcd753beb3d42fa2f4bf19ed1367db59ebceb6d21d7cd31b4ee9c6e43a9d98f2ce33d996dfb72bb (by decide +kernel))
    (s 69 (s 68 (k 7 13 0x1ffab7a3b1ef5a7a9f8ff28ecfb65bd51f96f63b6d3d79d2dd3fca3b3eda8f49b28f4fb71daeb649b9de8f7577e67f7fec6fd47761b34fc87ccfa3dfa4dc87547f49947a1fb2de9efd6f48747bea3b1cdd3ee43a67d5dfc4ebbeb4eec3669d69cb78d3afff51d8f7e93717b7edd174f7b5dba2eaef56f3bf547749b9aee36dfb6d3d5bd5df86dc46e07afff69cb7d51cd387369dd59e99ecfb5c6ddfa61f6cd0dd69dadf53b741b9fea0f5fbf03b51ebf618facf53b4d6e1b34ee2f685b (by decide +kernel))
    (s 78 (k 7 11 0x3de9dfd6feb7d23c779476a3d4fd9ef5e7ad98cbe7796f661d3bfa8ee9f6f3d5bf99f547707b9aec5e51ea1e98dd3f693f49d34c7bb34e99ecfb6b7d83d07d4fd99f5e7ab7b90e987cd328ee9f725b7edc974f7aa38d3f49b34ec36dd3657d2fe9eeccfab3d2dfa5e3bd9ae26d9d669ecafe0f437cd36b7d2df9be69ea5ecc3685b (by decide +kernel))
    (k 8 13 0xf9d46fc8760fe7db93ec77d1bb0db74dc1f493e7df90fc46cfbb07f67c85b92eb4f5e767bd3bf99f547196dfb6f3d83da1759f67bd5ddbf74f7ed3d92fbe75ff3f6d47665f33e9ee7ef9decfbb21f86cf3a0f685d67db8760f1efd77779b30d99f5a7f1dd35c7fd3edb4f4ef41e86da8ed27e65d23f9de3dfaeeceb769d92f94764be85a93761da7fc97d47b4f8d3e65b9adcbf4d328e81e90fcaf1eecd3aa383b695b7ef9ef65be7bd69fd76c63ee1d31ea8ec93a7bb4ada5f5e7ed3f42eb86e4367db3eeba76b371db5becb7d0bb5da0fa7bf5bd2dba4dd3f53f4d6ccbafdfa7e926cb7a69ba0ebce32fc1e24f9e63dda56d1b6d9b (by decide +kernel))))
    (s 55 (k 7 10 0x2df61ff0fd96ebf68dd9fee83a7bd91fc96e1feb7d42fd07e4b46ed67e9db8dea4f4c3ed9957697b5beadf4f36b1d4bda57d1ba49d3dfa26d57b17d3dda27cf372dd8dec36c97ab7f33da27d0b73bd91c5bf41c89d83c7bb4edaceda769dd44cb3f44ed8f4f3b41b8decaee23725d8ed118ef67bb4bebbfdd36bbb (by decide +kernel))
    (s 62 (s 146 (k 7 10 0x4eec463dfa5f5e76c7d9aeb6edf34d76476b1d4ec9fb51da8f563f21d6cd9ff567e7fd4fda76e9f6f3d33fa774f76b3d42da1753b36f53ff27b4febf6d47685d51fac7d47ab39b36a3d3ffa76e9f677b81ea8fd2bad3b67d2fd3dca397772dd51fa8f577675b58c7fd3bf9c753f69db5fdd8f52beabd59da5753f147563e9d96771bb63ecee87c95d58eaceda7f2db91dc9f5e7707b (by decide +kernel))
    (k 8 13 0x1a7a87d87ea16d476b1f93ebff5b71fee1fafdb73e99fda7689b4feacea4ca3d96fa56da7b07d69fd76da7aa3f96dc86db36a3d7eea8fcef671d7eca3f4fd96f4f741fce3f35da4cfdb59da76e27ad392bb61f1eedb6e1b1d761f56ed2bad393bb2fa6b777b6deace2fecb6e43f0fd9afb4e86da16e376c7d51cb3d3cc5df5ddaaf53faa3b9deb3f61f6b3b8ddcaf5675774ebeb3ac3e95b69dc1eeeba85d8ddb4e3de9e763734e51dd76d13a79f69ea16e1b711baeecd68eed17ebb256cebab193b436dd3741b5dea5765bed9b69e99f677ebbb44dbe766b527d3b763d91fa374cfafdb5ddacf52b34ee0f745d9fc7bf44eacfda7711b74c5fd81d43f9debf6d07aaba43a79bb1dc776074864edcbf657af9f7edcb6d07a658f7eaba570e7563b23b9ddb4ed47717b (by decide +kernel)))
    (k 7 10 0x2575a7ea3f97faef5a741ee5bb2bf5dfc774ffe95f69da27577eb7947257e9372dd51eaee81dc8752b34eedb6fdb51ea57dfbac7b91cfdd4eca3f4fdadf63b3cf6f728f53f6fdb58ea5e4ed9dedb7ad39572775b7eab9b7a75963a9d8b76a3b3bdb4f5fba9d947665ba7dc6f5a724f52babbbbcdb4f52fe7bd5ddc0f57728ee5b6a3d3bc5dd42f9aee1b69fd49e9ded3b6bfb51eaee90eb4f69375db4aea5e79ea4eeef25f527576f1763bf91ecb7d0ba77f38c93d49e9c6d2b176e1b69fd4edd6ee0f725b (by decide +kernel)))))))
    (s 163 (s 88 (s 83 (k 5 8 0x7dd59f9ffd1bab3f5bf9e69aebe642db4ede7a8fa9fb23d86d11f69ebcee57685b63d9ef58fe97b (by decide +kernel))
    (k 8 14 0x47eb4f49be69967e85b30ec87cc3b0db3afc6f5c3ed3a6b4eed4769dd47c859d3ab3977ab3a3765fb88eba63adc6f58f17f4f7ebbb90ebbe63c7bd4adb4ecebab3d4fcb7b75d9bee83675d44cbbd69c8db59ea37d6f1e6cffab3f69fb1e42d9e7637b1db83ec3696da8ecf7a65d3fda8f5771ded47a9fb4ed9ef51f1ff4c7b1ba5b18f49f63db3beba7d3b677d4fcff8d7a5fb3cda8ee43abfd50c4db59eb1e34da16cfb69dd8dfb1e95eadf4d768dd3ffa5663c7bb69dadf4f334f567ec790b685d5bc9f93b6ebb46e9e7d7766fb8eea7683ec6e42dcb760ff0da73661b8bda8f50bf0df4fe9974ffe8596769db69ec1e59fd5e46da57577ab3b3ffb1e46faef4cba7fb59fa76cdf685d51fc9e4ec61b30e9e669ea8fcc3f39d70f9e6ebb69fd30fa8fe5b69fd59ca3f69c9db3fe9df5a7ac7b30da16cfb725b (by decide +kernel)))
    (s 108 (k 8 11 0xa3da9fc7681c8bf81ea7ee07a79f5bf9e74ff1be69d9f75c36b3ba6ec8f6bb6b3d37fc6f65772dbbaebf7dcfad3d47db86e4b6c7da9ec5ee6fb1bf8bed76e8369fd79eb1ee4b61dba4dcdf50b28e8bfd9f54fe8ba83b1bb75ec5ee5773fda4d3fd8dd61b7ec9fd8bc9db92dcd6de7b1dd42fd7653dd3765b447da7b1bba7dc47637b49ba0d997517e9df69e9f6cdfa7d967e9dd70e9f6d17749b83db1f53f31f53f1bec73ad3f95ec1fdc375df3edc5f56fb07b96dbaf4f34b6a0fc9f5a71a6d3b725b90dc974d3b25f7eda374f3e7bd4bd9becffb11f97e9a765f28ecaba7bb7ed997493e7991b68bb69ea8f5c376da4bb2db88ebf6e87ae19a70f76db6fd83b65bd96ec86e57ee1daefbf689dbf764b677b45ecfe30eb4eebbf6dadbb25a5b717d7edc1ecfb695b (by decide +kernel))
    (s 93 (k 8 11 0x10dda0f9f649e9d7dfba9db29d9d753b157517a798eb717d53c6fd53c79b24ed163fc8bb44dc46d3ba61a4bf41db0ebe6e2f745d46ebfe3fda2ee0f677d43c8b8fba5db7fea2fe73717d9cea2ed3b737d9debff5176f9a2f68bd53da26dfb67bb5fec1e2ec7ff70ea2eda7a498ab38761b22eceb703d2ac63f35e97e4ad8f7643e7fa23b1bd1ed9bed17689b86ebf692e8e763b6efd86db9f673497dfb721b7eea5765b6fdd45dc6e9bd97f4df40e43d986e07a83f3dc4ff75cb3f77ec1f5277039fb22ed3b699b30e9df51369d8bfee1d96c9d8eb687d3fc43d30d90f4eba61a6b71bb4ec99b88e9d7ec3b118ebf41b8ed2dd7efbe6e2f679d3ff9e75c3677d70f9df6376e1dc6fcb6cc369da4b6a3b (by decide +kernel))
    (k 6 8 0xfba85d5becb6e37eb3b3fe96e81dbf74efe9fd41dbaee5bafdd81d9ff5fb40fd1f6ebd8debaea4dcc761b16fd0740ed0b68bb4aea175176abd47ea2ed57b03d45de36cc3683d75ea7ede7b0391f22ed3b697b (by decide +kernel)))))
    (s 108 (s 173 (s 144 (k 6 7 0x1ef6371e75476f3d69dc9e69edb74df506dd7abba2f6e1d3efb4f53b68bb83dacf53f41f65b6d3d79d07d70d9f6d3fb57f45e8e6d3b725b (by decide +kernel))
    (s 74 (k 7 10 0x24bb35d2eeb8634d25b7eda4f5672af51ba7bb3cdbf768325ecdf66fda7e9574cf4e6cd3643d32eaeecf7735d92ca3d49fcbec3b6fdf41e927cd32ef4cbe49f3cc7bb46da2ed47b23d69dc976db711d96dce74d3f119fb723d69fd176db669d7ed876e5bafddb1da8f4b772dda0fc5e89dbf76c7e61d2ddc96cef649d92fb9e45eb1ee2f34f683e19b51eaee7febce63d96ee0f67db (by decide +kernel))
    (k 7 11 0x54f64bf63d4ed13f75cb7d21fd2e81da2edc3a9fb9fec4fd3ba8ba9ff17d9fc77b92da8f5c3ed3a576b3b8ded7761ff2bf8dc8bb87ebf7e57ea7b8bebf762ff4fd8ddcaee7fac78fbafdf8bdc4ee5b6fdd51eb86d8fa9fa0f6fdd51eb86cef67dfaeea2f4a33f6cf3725b8deb4f657f5db81ec8f69bb2bb63dce6dc3b5df3efbf645ea7e4edc96c3b749b7eea2fccbebbd8dc8bf4fea2ea0ec6ed3bb23b53daef64728e59d17b95dc6f6c3eb3d8bcfdb4fea7f54f717d45da76e4b735b (by decide +kernel))))
    (s 74 (k 7 11 0x497547e69d5dfa4fd5723e51c5dd3bed27dc3669a4b6fdb59e9efda7a97b92ebf7d1ba7bb3cd9bec93af39e7a65f24f9e63dda37d176a3d70fb4eb6d2da4ba69a233f6e93a7fda1db8669d6d8d3afdb0edc5f673b25b90d39da1cd39c34aeebbf17d69fcb6eb3b59da7dc5f673669d92dbf6e0f6ebd88eba67ed03b3cea8ecef67db (by decide +kernel))
    (k 8 12 0xf3d3fd13f96ec3e8ed3fdb4fbf7673725b95dacfdc3b2ff92ea3769bb2fbb0d8b6dd7ab7d69d9bedc3a7ff89fbf76576b3b4fd17b95ec77e7fb69f92dc0ee1fb2bf8dd85d95fac6aefd368bde1765741f657f1bb63eaef543efdf8bdc4ee5b6c7d1ccd3f73ea7e28fbf6e1fb5dd59fc1ee37b2b8ef6e1b3ef9776072dfd0fa83b0ba3df28dbf6cf3725baeecbfd1bb1bfaed2bb3eecbfd1b46f53f73fd69d13faeecaed8f739b70ed77cfbf2fd63fa7e7eda2f607a9fb4edc96c3b749b8bed3fe6ff11d46fa7645fcdf623eb3d8dda9ed3bb2d9fb616b0fd26a7ec47edb717b95d94f62fb0fa9f69fd34fd8750b6fdb8bea2fe57a51f29e9a6d67641d34c9fb4edc96e6b68bd79d43d45fc6ee5bb39adba85b70fbcf53b47693dcaee37af3d8dc6fb96d27d59ec6fdc367dba7ec0fe87157567e9fa4f679d5bda76e4b721b (by decide +kernel))))
    (k 7 12 0x93d45c898cfa93d37da2e74da0f62fa8fd79cfda4b693f41c77b3ee9f750769fb8ded27e5b1bfce3a5bd42d9f6d67685d8dfa0e49cebd41face96dc8766b4974c31dfd132dee4ba9fa6be8fb86e93e2dfa0e42dc0ed1769db53e9f642ea2ee07a8fa43b03f7edbce47ec875fb6f3af3661b58c7dd79ecd7e1b725f79ea0e4fda0f51fb2bd27c85b81da2ed3b697b (by decide +kernel)))))))
    (s 142 (s 103 (s 75 (k 8 12 0x12bd92faa7d3f2ff677ef7d92fc4695dc0ece3af3953ef3d4fdbeedfba4bd4ae9f6d334eede7efdd79ea7ed2b3eed07761d8cd33f3bea668ce93edefb21adb73bb35ec876c3e53b3bd1bb7bec7e8fec36e234aed1fa95f42ea66aeea3edef71bd9debf7dfbaa9a37679a9f74fd88ceff54d2bb90dc0ee5bafdf41ec87637f4ff29dbbf657685b8cec0f4d772bd4ada3ecd7afd9336fbb45dbff66be8bd86d33f77dbef5d3a95a676bfd30ea56d7fa71b81da575f7f1bd33fa2ee436fdb5fec8643ec7ee07e6dd34ebf6d17699b5dda67657f79d88fc975fb186e033eee5ba61d80d21fa1daa7677b65b26f9c74c3733b8ddc475d33de93d21d8ddbbfe43a6fd7bdd175d36a9b90ea56e476abb (by decide +kernel))
    (s 78 (k 8 11 0x43f53f3df497a89f3cf99ee37a6ff42ec96cfb16ecef70fd74eb6e92d9f67fe96fcdf67fb81ecefcfba5bf79d96f4ff40fdd329f607e8d9e76dbb81ec0f53f6fbb41db6f4b7efbd6dcd9d6dea3ee4bf19d92cfb9fb65bb81dc9f6332a74ef19edef6bfd3bf9df5b76bfd4cdc3f5b7ee9b7debf6cff693b9deba7def46fe37a87f90eb67e3f3fecdbb21a77f3fd8fdc36de770fd49fa4f5ef6fbb8decc7e1b16f663f0d91372ba4bab7f4cc77d5bf96ed6fa65d5bfd66d1b687b8debce7bdc0eca7ae9f49ea16d1f43f6071974ef236e1faf3a3fb39f92c77f81d96ed6f6dbb45d9c7517aefb45ec8f4dfa93b45d0db7fca9f49ec37ddf6e9b8bea4f5df693d7dddcf6632ffe4340ee07a87f3bec0e45dc6edfb6bbb (by decide +kernel))
    (s 84 (k 8 11 0x43e96e91cdbf81fa176a3f0fb6deb6f567b1bb33dc6f57771bd92d03b47e99fd77116e2f65bd8dfc3fe57a79d8dd9fed67f25d88d0fa47e95d95e99fd1f71bb55dccf4e346fccf1e7527689d8dfbf6d7766fb81ea3e4fc63d33ec0fdfb687f5ddbf75efa77b8debf7ccfb259e7687b59da1752ba6fb26ec8f5ef68fb55d9f6e07b25d81f98ed13a67f33ec0fd0f6bbb33ea2621ec8fdefe8fb55dbf75e71e7d0ba89d7edcb6def24edf770dd3bfcefdfbb0f9b3765d88d9df4eba7d95765bd3bfbcecd3a63d59d4fb90ea5644dbf6ccf761d32f9de3be9374cb62bd0ddd96d67adba67afbb3aecd7e7f3cee9f675daefc36e07afda43b2fa23689b5bd98f4f3e89f79e9dee57a5fd37c89b49d9174d33a74b7641d35f8e74ef66991b66fd80c79b59dbdf4dfe7da37a53f3bdaaed0b66fd4fc89daefa275f76db90badbfa1daaed1f68bb (by decide +kernel))
    (k 8 11 0x24f607f01d7ed23d7ec89a1f71bd44cfda37aefb81dbde59dc975fba6bb92e9afe4772ba9fa89a43a85b8ddacfcff6e9d90d43f5bec87e676efd3bea2687fadedd3afdb8dfacee23b1b90bf19d88ec86d1f689d46ece7d0f72196f703b95e98fe07b2196f6b3d90d7bb3cec0fe432dfcef6f3b45dc8761fe8bd8dfbffe6b733d49fbff61b14fd176efb43ea2e8dfbbf62f4c763fa6f9df733bacec7fd0fb35a3f50ee07687d46d65f46ea1e45d4fb90eace43c8b91371bb33dc0f6a3f03d43fc6ece36fdb7eec87e07b1b9fbe87f30da275fbe618cfabff41ea26cff695b9ae9be90f9374dfa3db3fda4f52ba89d90d9a6dfb68bb32eacfccbb03b43fc0f5dfe8bb5fec0fd7fb35f37c53b3fd9b6d336bbb (by decide +kernel)))))
    (s 124 (s 143 (s 146 (k 6 10 0x14bd49edd630f9d645dc9f5ef765d98ed2feeb71793b727da5c8ba97af7b99ed5f5fb71793b677b7bea5f577186d8fa75b9febde58dbdf5b73ff6eb6b19efb75a5f196d3b74fb58ecffdef1bf5332676eb6b193b6bfb (by decide +kernel))
    (s 154 (k 6 9 0x58e997623b2bba1ec66e07abfb97c99b5dea7681ebce45ddb757f4be4cdd76e23b03d98fbf6db7abfa07e9df79dd3ed3baf3f6dfa9f53b3cfdfb566e23b61f96c9da5f733b (by decide +kernel))
    (k 8 13 0xcfb1196f2775fbef3bb0ebf75e74c6c9b3cf6db75db44eafebcfbcf6575b6e7fb6dfa1d19b96cbbd4afcbe79d6da6369dd95ec4697cbbb96cf3db0d31ba7da8f5e75b7e77ef3d8cfcbee5b197627b2fb51ea7679dcc6ebb699b88ebf64ceb1ed0ba4df79e986d6325edefb19f44fbf74bf4be32da76d4f6b1d51f9c7577eb7a27a99a2f4b7577f33b51dcbee57b11b99ec0e99ea2ee33b51a634cfd476a9d99ea4fe67aa7ba8dac64bdbceeab68bd45ea76d17a99a2f28ed17a6dd4feade99da76d33b43d53dcce4bdcef6abb31ac34ced476f3ba8ed87e07b4bfa1ebce99ca3b99ec4f667f51bb0d996d17aa7a5bf03fb6dbf6d17aa7a7ff4fd7bfcfe8ced86a8dccee23765b (by decide +kernel))))
    (s 123 (k 8 12 0x9fea17e774674dfb51f98c93aaf68bd43d4ff9ddcceebba99f9bea9ee2774fd99fd4754fb33aab697da2dcaed7fb3f91fabfa9f731b81da6766f19f48baa3baffcced4fb55b89fbcf4eba99a8bb37f99cf3bb5daeea7ec9fe7f34f68bf4fd47fd96e676abb8cdcdf64f5cf69f34f68b733b86dc46e67aa790bf45d9ddcef6aff0df99fa8ee33b0fa63b19a1b616e8b266e33b23f88dcbee33b13fa3ecfea5c93b95edc7da7ea9d55dd17547713d49ea77e33699babdb4f64f4c695ed7e95eafe69dc4ee77719da7cf3da7fb4fe77769d5fcd3f8cd3fb95ec6630fcef5a7f71a331d6eab6a3d79d69fb8c75f53ea5fd63745b69ecc6e076a9d69ca7a8bb5dae377fd69fcce79ec9eec36b1a23725b (by decide +kernel))
    (s 153 (k 8 11 0x3eeace38ea1e97dc3756744ee43b138ff6b7d43fcbfe4344e45dc47517f13f88ebce35dbcf5b76c7b7de8cf5f71c6df7b2b89f486d57b0da27697b69ecc75fff35927b31913e6fb33dd2f633ec7d89fc46d2ba75a4b68bda7fb1f6a3196e333bf4cfe8b91372fb4cdcbf633b2ff96da8ed77693da8c87d96cd3d5bdb4f633a97b79da16df7a87f89ebee31fcaf57721eebf761da2fceeebba979e7711b5becbe89c87d7fdbce81ed76b8fa176bb25eb4dcfee4b6b1b73ec5f6af39f607466eb36fdd79d4fdaed03b98dcbf533f2db4cec5e43ea1f527f13f4ce9bf50f719b32dbf6d63b4fdacdc67e1b27f6bf4fea7d31b79dd96d33a75d4cd2fb51ecbe79dc67e77b6592f3cfe1b735b4ced875cf703ad3b61b1b74fd3febce34dd76db7b4ffa5ec4e8cdd96d2faf3f69eade30dac6e4b69db (by decide +kernel))
    (k 7 13 0x8becbe42eb4fd4ff79d96fbeee2374bd93d17d51fc9e4edd87e4b6d3d45c8bd36dc9762f44f50ff21d9dfcb68bd9eedfb717d7eec96d3bea3b8cecc65fede7e27b2ba43e75b3fea2e44dc46d17b3f8eb27692d9875a7f11d45da7688ecb6d3dcbed33755d44ea4ee77f2d92bae7b4cfa574dbf13d21ea1fcdb6a7b97ec4e26fa1f4d3a7587b775b4ac99b88da274c3f13d95d2fda7eceec83b17f9dfd96e5bb2ba8b719b4ee8f7533e61b81ecd6e63665b4cecc7d2b74fd95fd96b6dbf6ea36bbb (by decide +kernel)))))
    (s 109 (s 81 (s 69 (k 6 11 0x13bd96d038efa5bba5ec975f7f47f99fa1756f1fe8ddceedf7aefa5fe7fda6fc6ee5b703a03623d32ebeee4fb0fd54dceee03affa5b67fd9cfc968dd03b7bdc3761f52f5ff40ea3dd0765f50e77dce7607f0fa07b0fab7737d8cfa0ee6371fb (by decide +kernel))
    (s 125 (k 6 9 0x10dd36d03d36c9db9cec6636fcd696dbbf65b23f56f1fe3feadfe6372fd77da76e67703d49ec0e92ed1fddf61ecf366dd4edbbf69b2a76af51f66772fb96dc06cdba65f8cfc67563f2bd42dcbee57b19a4b6f7b (by decide +kernel))
    (s 62 (k 7 13 0x8cebdfd13a69f26c65d55c93b8fd9ff5273ff65b626d13a9d93bb41b3bed3e92d9ff4f3e9da8345eb9dc0f61f576e3f73bd3becbeebbb25b7bd8fee4fa9df99ecaf5ff2aee5f751d3fec5e7bd01b99ebfee4b747b3ce9e753b6f7d3bfc3769bf33b8bd2fb77dc0f5ffb03d31cb1ba3db9f677b0db87d33b3fea27cef43767772da4bb03b7bd9e74f3b43b96ebbeec3a659132a6e0371bb (by decide +kernel))
    (k 8 12 0x1efb0df9cfbff65f663d97fbbee73af3acbf31b7fecb7dcf4c761b596e1bb35b8dda1f637b71b55ce7d8fcff96fb01b7fec0632dd86ee3aab8ffa51b5bec06e07affa8774fb9decaedefa6da3370fd49faefe1fb0393bf33b7fea7769ff03b8dd01b29dc96cefa89a4bb2193bb0db4ac79b92ec07e37b0fb32dbff6a3affa3f743d90d01b55dadf61ba79a07b0daa3e93b4ed1fb44ea1f47f51e77d51b4ed03d8ddaeec8b73bd7fd039cfb03913f0fd92fa2677e9c6d2773bd7fd03a8f6bbb7fec0e81ecbf5276bbb87ec0f4cb69db99dbbf64bb51b81ea76d07b03f8ddc06ca7717b (by decide +kernel)))))
    (s 78 (k 8 12 0x117d95ec8766714ed1329ee07a7fa03a83b5fda2f53fe75d45ca7b43eccfe6be8df99ec0fd53703d9af907d4f733d81f9c680ecce3fdafee4b68fb43e9b75531d6e67e75d99fc7ee67b1fd93dc36d17b3bf8fd0fb46e9a74f3eefb45edc7cf3b41b54dc06dd374dd81ec7ea6c7bf9de9de99ec0e2dda2eceb703d87e9fe96ec0e45dccee67b13f45ec3ed17b03b8fda1ee03a8bd99dcb699ec7ee73a8d917f03b8bdadee77b33f54ea3692e9b7e3f69fd91f99f553ebfb49d33b81da7f51bf03d99fcdf63f6b7b45dc9f5ef6f3b (by decide +kernel))
    (k 8 12 0x113d3ae98f6e3e6db7ffcd6d27b33d8fc8bb77dc0f50baa7d36dc66d63a8db7becefcb7e6dd86d4db3fdd0f527f3b8dba85a6be79d35fcc699dbde31da9f4d7b03a33ef7b46dbced8f70fd79e9f7d6fa8bb8fdcaf5674af53fb1bb47da2f53fb03b79dbded27b25f4fe99f52765db81e9fe2efd174ebf03f92dadee2fa7d8bbe39d36f9a68be9fee07e93a4b68fb5fec0f633a899176b7b81ebde1ff907513abf873653d8ccbf8d366bb79da2f4a7507513667d47c6bf3fc53f5fdc6ed0b6bfd9ff9f757767fd8dda4f4cbb1fb45dba6e036a9b (by decide +kernel))))
    (s 121 (s 143 (s 69 (k 7 12 0xa2ed5681ecd6d27a9da33f2ba1b69dd5be9aee6bad9b46dcaf65fae9a6b70d94f719da2fce75a772bdbded3fe57436e67703abb72bd8cec37e5734ee33a97a1bf0dd95dccee8bb2bf81dddee67b45a8bb35b4beccfd2fb45b86da4f667b459b3685d44daa6dbb733d81d31b9dedae55ed763bda265bec5f50f13fd5769fa9f6d3d43eaaee5773fb (by decide +kernel))
    (k 8 13 0x207ab3d4be9deebb6a7a2f4cf5a745eb0dbdf5a734f66be83d4ad5dbabec0e9af9f7e2f0fed4774fb31ea8f533a97b36da7e37ea274fb6a9b5fda6769ff3fa2fa67d7efa8fe9f703b69c7bb93eb4e69eaa7e7f6d3da2fa8e3eeaa7defee992fad3b99dc36e77733d7bd19d4bda8f52f256d6734f61bb178df6f7d3afa263edaa6d57703daeeaa6a8da575336a7a67b27947f27d4bda5f4dba9db86c71b4aeb4ee2faa9baadd3f607f2797fa97f6cea4eaceccfc876a3ba8dc0f607b5df38fa8ed3b65bd4ecd3b9adc67633a7195328fe67aa792f6e9d4afb4ee1b6d9da8fcce4cc97d53dc0ee8b72bb (by decide +kernel)))
    (s 123 (k 8 12 0x117b31f63fc469deafe51ea9e4aea4ee4bb4fd45dceee5770db9decef69ff25b5fecc6d0fa8ffa7fa5f67f72bb81dc0f5a7b2bb99ec4f6976d9d95dccf6a3b2bb81dd76d17ad3a97f33d81db675ff22f667f45a0772bb36ddaf68bf45da8d57b95fcdf6cbf4bfa7d2fba8ed16a5cc7d4fc93fabd9c7607711a6770db8cdc87643b11bafea9f47f725d38fa7ee07727b3ceb1fd57b2bf36dc0f63322686da5f5a7437e57a85f49fb1ecdf6d3d4aea5ecfb677d55cc7d35e9b6cbfa6fa1b685b45da36e1ba93d63db674d3b0db8cec46e57a93f46dcceea3b2bf6cecbecd7a75a6f683d95ed47d4773bb6cec37623703abbb55b99dc0f6a3ad9b34f9af677aab8eb711b92d9f6d47b4ff42ea7641fcae99db6750be8db3aeaafd6736762327e51dcef6231f647dd76d176a9b (by decide +kernel))
    (s 153 (k 8 15 0x97ea3f5476a9f95ea8fd3f737da5ec6e74ed0ed13617d8fb4fb98dbf7547f35a576ffb95ea2fd47f4fd9ffcae74dcdf657486e23731d95d79f51f9e7697e8b90f68bd95d21b81da4f55725fdffaa3b49ed5f54774dda5da8f697f2fa776abaa3693d4beceed574fee33a89913b19b5769fd46fceee0722ed47b17d5bec86db374dd9ffd569ddc6ee03711d33ec5fe6b4866cda4fe97a97a0768bf9be9af65f6d3d90db1ed4f697d25e9ae3cfb1fd3fa97b49d98f50be97f35ea1ed2725669dd47633ed38fbeffd81c6df90d19d86d986d476b1b5becc7d47e83d2de9ae51da8f61b677b35eadf51f69790fa6f97fe83b49ca9b4be9874a3a6bd7dc5db4bda4ee63b31d1cd8e74c3e4fd3ed9c6cd7ab7b51da7ee33b21d98fbf697ecbf5fb731d44fa8f6576ffbd5db66e6bb219d3b4ff86dceee63b2ba43f77d5bca3f3bdc0ed1769db (by decide +kernel))
    (s 128 (k 8 13 0x22f547b3bd54dddfe376fbd4bda774f7ec792f40f64bae7d4cdd46cfbafb8f36b7d4eda8ed67aa3a2fb4f947a89b4ecfdb4eec6f5476b7b51ea775b3496e07aaba2f73bd7ddaa6c8775bb36ec6663fda770749ec73b17d3cfa2e31dc0eed3ac7da7fcfed8fb038f7efdfaddb6748ff83b51eb9f57fb03b8bdcef5f77abb12da8f64baa3f23db676072a6db3b1bd31ebefeaf6a3b51ebf7d5340ed1fafdf54cc7badd8fee07a97b07a8bb46d9aeea3a7bf63fa77547737d6cebf6a5db6766350edfbad991b68bb8bfd6f663b4bbb2ecd6b0dc0f4d3ea9f9ad19b8cecff6073f6d7f725b8bebf7d5352fe43b23a4f6fbb49dc0f643b0391768bd46ec0ed3b70dd81c8bf4bd99f697a638f7e79b3cec4e6cfa2ed8f6a7b (by decide +kernel))
    (k 8 13 0x27fb2bf2eedbeda7aa9a57f5bb95e9dea5ecaf67f713b35fcbf65fb35a07467d3fb2bb7fda4ee57b03abbf03dc1c77b35fd3ed17739dadd21d35fc6fe63e93d45fcdee87a89ae3a6da33739bb2da8f657b1bfa1c85ba1ece6e6b74bdb7d518d7f85db8faa649dc67dfb66dd9cedbe9add2fe43b6bd49d39b98dc0ee2f69dd47ea8fe7fb13b21dd6fe5faa38a3a6db51eaa6d17a7d873ea9d34dd76cd773fd89fd6f4bbe9f93fb51b95dddf553466d2773fdaee9afe9f751d36c79ba7e98f66b2a635da3f5276a3b4fe9b7d63703b93eaa7627f3fbbcd2bd58ed3eea3711b92dbff62ff039fbb17a5f44e95db4f51ba79f3dfb1ed0fb03baedba7517a87b9adc0f623497ccbb31ba7faaf5a7b4bb55ea2f6bf22f5a723ee97765b89ed2fd8ff4bd81dd46e336b1d4fd23a5766db45eadfd13f2ba436a7b (by decide +kernel))))))
    (s 115 (s 93 (k 8 14 0xabd3ac49da0d9f7e5fb25b43ec0fd6729ed67aa7f81ec96e37ad38c32574ff69da2f73bd43facf50fe61b37d33f81ec96ea3b1fd4afd2ee4334f6674bee2f667b90ec875676a7d53ed46e33b59f43f986eb3a5193b66db8be9974fb276d53671b7edacf657a75f49fa1e4eec6e3bda1f567741b8decd695cb38ebaefb99d9bfd27a77f77fa1f553675d3bc95b3edacf54f6e9b8fec7f603277633735b3fec37cc3b03b92dbbf53bb35b86e9dfd6748ee5bafdd4edc0ee67b25a3767dba8ebf7e1f48757f40ee67abff99ec3fec371bb8bda8ee43a53f51ec7ed0fb03b7eec8633fba75d3b01d7edc86d3b67bd7eea1ecc366fd8cf99643fc7f5d3a6fb3dd9b6d6771bd8bfd0f4ff6ffd69dd2fccfaeff49ecafcff6ffd69dc7ed2b699b (by decide +kernel))
    (k 8 13 0x22fad3f51ec6eddfaa3f59cffb59ec3ed33b19d4fec96d27735d92ed2ed47703b59eadf567e9db4bca7b51ea1fcdba85b59fc5fda7f35d92ec5ed47f1bb55eaaf4ef6a3d3efaa6d3f3fecb7b13967f0fb4beadf64729ed533f756f52f62321fd0b6b3b7eea1f623693b90eaa692ed2ee4bb17a6b6a3b81db66ddfb43d86d17947f13b54ea769dea1fe67f4fd9dfc5ed3328ecf7b33d8bd4bb49dbf7e97abf927e79d9ae9fe5bc9db51dc96e07701b87ec3f61b75bd99d17b8beaaecb7b1393bb0ff91fa8ed67735d59c959dfaffb95ec36da771fb (by decide +kernel)))
    (s 127 (s 154 (s 85 (k 6 10 0x17fa8bd3ece9b69ea568debbee3fb19d44cd9b3eea2e19db4f51b6a9b43dc6f547ebbf44eaefd53671b45ec6f5b3f31b96eccfe5ff01b90dace (by decide +kernel))
    (s 139 (k 6 9 0xb9ea8f577ea3d69db66e3f4c7637ebfd51dc0ee43b19d8dd5bd80d43ba5dba63ddc6f637b21b51eaefd7f6e98c7719d81ea8fecf496dd34975fb693b (by decide +kernel))
    (s 175 (k 6 10 0x125d95fc47683f2bd99dc9649da274cbe5ba57ea3f45dd6f563b03f51eccee576b3b90eafeadfd2e69dbf75d3497607f23a4bb4ba67757bb4ec7fe23b25a576e9d8fec96e4769dd99da8ed776d3d92ea4ed434cf6236fbb (by decide +kernel))
    (s 184 (k 7 11 0x6cec7e74ec9699dda7db3addb8ded0f6dff51a031eed77a93b9fdd47577b01b74eaefe3f6e9d8fd4fd92dccee4769dd6cd1bd88d1fd92dc0ed8fb11d51fccedf7685d4ed19d6cda2f63f6d3b81ec6f62349651daa74db3a6d77675b95ec97d3bb23a4bb2b977f2bd4eda4ee6768bd63c8fa036d3d81c7bf97ec0e45dc8f577733d81cb3a5771fb4cdd6f65747fe07ad39b372ddabfcce7dfc06e37a5dd30d11d3ac6db4cdc975fb723d9feccee57b1bb74dd47657b33aeff23a5b697d8dda8ed77663b (by decide +kernel))
    (k 7 11 0x14fa61d44fd8764b546d77733d7dfc06ea3aa1f81d01a57b03a3f67bb81ec97e6740695ecaf57771fb91dd2f547ab3a576bfd69fccf54771bb6cecc7db3ae9b92ec0f6231f6d476bbbabed5f6474ced47b01b7ddb4f63740f5a723ee67a93d7ddc6e4aeb7688d9274732a7d3f24f607725b51dccf577ee9b3add5f513b11b81d31d81ec96ea3725d8decaee07aa7b4ed33babec06e57b03d45dc7ed33783b (by decide +kernel))))))
    (s 146 (k 7 10 0x31f62f1b7ee3e959fbb5da73b17b9fc93b8cea8769f6b3f5dea67e47b33977e93b42cc7babdcaf553ac7b9fe9b7d2b21fd63711b99ec476bb6c7d69d17b8fdce757fe99f5feddee73ac7b51eac6e9fb39f4aed06eafb3fb7bda7756360e51ebdee73abbf5fdc7ed77a8dd58daff53fb51f95dc4ed1ba8bd54dbdee67703b (by decide +kernel))
    (s 170 (s 74 (k 6 9 0x237b5fd4ccbbdaddc46dd347f5ef506b2d5ddb0f9776cb661b44d2dd7dfc6e77fc06f136a3d8dfade24fa27577f1bf8fecbed3371fd3fecaee23751b (by decide +kernel))
    (k 8 13 0xb7d8dec4645dc0fe23ab793f711da1d1fd5bdb4e59dd8765bb118df6bbf6cd11d97d1fb9fec5e58dbbee03a61f2ec99d3ed51f12dc075b33bfdb3ab7b8ceb67da7685ba8eccfddfed390bb33f8fcb7b4edba76074bf623699d63fcbfe2347ee57b11f77eba6db375db22dcdf623f79f74ecc6c83b89f7bec06bcda9f5ef406b0dcb6d6fb2f96fae9bb4dcbf533ab3da1db67627ef7a236e98ff72fd69dc5f667b03b5bddc6ddfb17d89ebbed8fb2fb5bd2db55eba66cde66d17b1ff5bd1fd4cdcbfeefb31a0746edd34b768731f5634fee2375db36db67657ebbd99dac7627b039b3711b7debef66772fb59ed075b3733a376efd59cefd97dcdf5f7446da7675d36c8bf9fec6fe03703d4efb6658ed76d4f4ced6f721b (by decide +kernel)))
    (s 178 (k 8 12 0x5df6c3f37a63487d67b1bf74eaeeddf6a3d43e9aeddfaefd51dace8dd98f50f3f7d776ab8c3739da1faaf6374c6e6fb39da1da17663689b5debbfeefb21bb0dc8756ff21d7edb4fd57a8da8746ee5bafdf88d03ba7dd3f673ae98d3f31b63ec4fe3fb03b8cdd76d17751dbcd03d7efbbe99daaf4d3f31f43ec0fd8f466ebb675d3dfc4fddfeab93bac7967771d81d9b6e23b4dd9fd1bbb0ecde99fbf6d3bab7b90da9ee9bb1bfabed37e27eb7a9bb61f97dccee23ac7ba6eaa68dfa8f56f61dd32d4fdb6dc6f54fab7b98dccee436fbb5ded0f4e3737d2bea2fd076fb8ff6bfd69dcff6674c7e97ad9f99d4dba5ec7fda7b4bd45fc0edb3739b5bddc75532776eff43f9cdaef5a74dee6fb13f99cbbfb0db4f63fb03bb6dbf6ec3a8bfb0ea2fe97ea3b74dd0f643ae9957a95a9bb399b3f21b5deafedd31a6ec3b67f51fba628dcc6e37717b (by decide +kernel))
    (s 194 (s 128 (k 6 7 0x121d99fd5f663f3fd91daef5b3ebbdabdccedd3733d7dd4dfabfbbf643aa9a9b72db97dccf69bb7bb9fc99db0d21d54c85b5bdd37513b57ba0ed6ed57b2fd51dd3eddf71bb (by decide +kernel))
    (k 8 14 0x12dd63ec4fe736a3d3beba6e27ea7d45ea9e42d9be8ddcc6e87b5df7eeba698da8f6233a6a0dcaee57ab1adbf41d95fba6eb76fbd50fd5fe9fa75f9fec6e44dc46d47afbfa6ec4695dc6e96d9ef58f40ee37b21abba89f55ec5e9cdc4ee57b41a87b21a33b5db45dc8762f6a3b9cec4fe373a6db3685d47c75a5bb39d69da8edd32c6e8f72dd90fa77d6353fd7f3efdb3b21f8dfa575b32c688dcaee37a89f58ca3d5bcb1f8dd57b97ebf677ea8e3ada8f4dfafdb44daefe23ab796372dbb0db6750bea99bb761d9fec6ea1dd3f6576e9b95ec6f567b21fabd9bed8f44f5d31b7e4329ef23b2196faefd3add5ee73b03b4eda8f50bb39a276b7da6fce690daaf5773a6db3731b99dd7f6674dea6e8e7e834aee57abb8df71bd42ec6fe5b703a2322ed53f11d89fcbf6636d3b4cecbf67fb03f88dd76e336f7b (by decide +kernel)))
    (s 144 (k 6 7 0x141d3efd77517699d98fb4ee83aa9a57ea9d95faa766374fb6cdc475b34afcebab1ac3703da7fcc6e8f731d51fcff557f23ba7fd375f7701b (by decide +kernel))
    (k 8 13 0x6ced3f5b3f39ba5ed0e95ecffe4753eea3719f77ed5fe5fb51ba0d01bb0d11da8fc0f6233ded33a4df69eaee4cea4fd67abbb51dd7f49ba61f4cdb1eea3699d5bfa8fd3b71fb45e9a7cc318f657b11b74c7dba5e9bf5df731d63da1fccb6d9b43ebf763faa3b95facee57a8ba6340ee07b51f5dfa2f5b372bd45d1fb77d8c6ebb711d95ec6ee57b01d8ddbf634fb676a3446db3b2bfb0ec46d77ae9ba0d9f6e27b19f7bea8fe5771bd51ea7ee57f41b8dea8f5674aee63af7947f03ba7da2ee5bb01f7ddaa6ef3b51f51fcaf517711d74d41b63e98654e9d6d17a99917b31f7ef986ceb47ed57b61a57e7bd45d9d74fba7587b661933751b5ddcaf4dfb41b51ea2ed333ded77b3fdaffd06df72c6e47b1b9dff3fa03695b (by decide +kernel))))))))
    (k 5 7 0x113d1becce7dfa8fd6370fd51ec4ee3f733d89fa1f647aabb87dc67517f25a076d9b (by decide +kernel))))))))
    (s 126 (s 128 (k 8 12 0x237b4df81ecd6d27b03a6bea9b8dec87e37b2fb81ea66d77717da2d17da6dc5f4cfee9d51dcd6e43b4ff99d39d90d17ba1ec87e67f21d53da7767f5c7e9fb51b92d9af527e7dd4efa8ee6fb51facfc865ddc5ee6b703b90ed3fe6753697d3bd53d33a7fb3bf59eaaee4b735b75db9eeebb45d36db6762ff85f6cec5fd2b739b4aecc6e9fb1ffc2ec6e98dc7f68b70db97ea4f547b3bb7ddcce99ecfec2fb1f6cb717b90dd3f57f4869fea9e90fafe92fd5f57faebb9fd33b4eeaa697ea2eec7a9dab7f3194774fb8fd8ff6a34bf53b6a3f97ed4663dd6fcf7b4fd97c8df45db6754331ee7f717b9adccf63322f58f29e89daa752f4ee86fc868dda1f65f367d17ea3917b35d6cda8663dc5ee9b6f3b (by decide +kernel))
    (s 108 (s 136 (k 7 11 0xcbab3d95fccf65b566d2b767d3ce99629d9174d3a95b7febce32da2eccbafbb8fecb765767db51dc5f4fb237553753d9bfd0e9fcffb45eacfd532dee4faa9daecb7ba2dc4ee57b4df95ec4f657f85f9cdd76e6b376d53a778dba65b95ec9f6674afe8b1f765b6a9b51dd9f657afba5b69fdb3fce6d2b76dba6edd679ecafe67576cfbb77f96f9f769b6a9b54ecb7e2ff39daedce75ffea9d47dbceebba8fd9fd33b5bdc4eeeba6dd54d65b69eaee36d65d9cdd76e5f719b (by decide +kernel))
    (s 154 (k 8 14 0xf3dacfd3f517ee9b9bed6641eb9f4cb743db4edde95da56dcfa65fc2eb9f4cb6a3b69ecef63f695bacdd86cc3b6fab359f4a3e8588fa61b1afa8ee5f4af657b67a5f386eb3256e93727d79fd8f5a7527de7aa392b546e9f6e1d51d2bb4aed476efb39b51dd9ede7b51d95dcbee4b685d59fa5669fa2f547b4ff73dc0edd3717b74ea8e74ecc651ec5fd67256b0d996dd3b43f74ed87e873a7693733bb4ed8692d9decbba9f9e7ea3d4afcbe70dcaec43efbd74ed0edd3b3fd99fc5f5f750eec3665ba1eba7687ee9d8fdccecef6ddd99e9dfd2b749f51eb9f5d3761b95ddc6e57b43d3bfcae74dc5fd2bae1f95d319f769fda5fda64fecaee4b78db8ddb9f62f197d13b25da7dd2ed57ab39cfb59b73ea3ee2fb17db7db9f6b367bb4ada4f65f70fb (by decide +kernel))
    (s 166 (k 6 10 0x7fecafd53b85da4dc6ee57b37d95d5db36d2fd28fd26e2ff39b54ed2651ecbe36c7dd54dc6ee5b66dd8bfb4fdffe6dd43cf3bb7ec6f5176fffa3e9e7657f5df45dbee79d91757749e7feaa6a5dc5ed47717da8e9a74db2a6cad9f6e5f719b (by decide +kernel))
    (k 8 14 0x11fd89c8bda3ca9d95ebeed2bf2fbcada8f52bf17f4aee57edfb71fa2dcafe2ff17da2fc7ee9770fd98fcbee5fb31fa3ec5ec2d8d762fb27fb0dd96e27739b54ecefe5f4af63774bdc2ed6f4fbf85f89daa6b0dd4f51b44fe8b5f6a4dc5ee5b713d9cece760ff51d95da56d5353f52ba7bf7dd07bbed9074dbea3abba79bb2dc1f4f35874f3ea3bbeea56ecf6b3d3ffc7e3ced96cafe7fd8fe9074f34fed17679d51c95b3ddc4ee2f707d8bed9ed2bf1bd83ca3bb2eccf60f72b967f13b9ddd2f58fed3fa4ec5fe9f75dd4acd3d89d0fa9372bb97dc96df7b75f9dfb1f71b5d7e5f73fd8ffcefe5f58f6c3e7dd74fccf6db645abb6e9d32eba6b6d9b6eefae9adb256e2f739b97ec4fe37ae7bb0ed267dfc6f5f733ee6fb4fa3f4ef52bad3b8dd07b73dc5ee5b759b (by decide +kernel)))))
    (s 103 (s 78 (k 7 10 0x99eaefd673af65f6a9d8cfcbf61b765d99fc86de768bd81fc874cbe93f41cebb41ea2e90fafe5ddc5ed67b2fa37affb49ebefd07ae9d49dbaec9fb21f5fcbbb8bdccf643f1ba1bef3ba6dc0f507e9390f2ef65f693d8bea1e45dc0fd07a87a9febbb8bea1765f6fbb90db86d07a93a1ba77f4fc83f7dea7fd276bfbb8ecc6a7edc7d67a99b92dc0f517f25d59dd8764b4cfd7764fb5debef53fe93b5fdc86e07afb8afa9f9ff40fe3fb039e768bb7dea4ed17b03d4cdaeed0f735b (by decide +kernel))
    (k 8 12 0x3eec0fd67eebd3cdc0f65b695d2bea7e90dbaf5e74bed1778df79ec0f5f7487d0bb31b70dcbf5e7b1fb7dd49f8cd11b1eda27dd3ab3f34ea2ee6bb4ff3eeb86ccfebfd81f9b7d33771b36ed364ceb86c7b751f34ea2fd33f11d8de9f690ea564cdcef643f2fa2f6e7b3becbfd2b236e43b11f34d99ed13687d97c77d49fa574d722ee2f733d4afc5e7fd35b43eb9f5136e1b3fec0f50f693d34c8bb4cdb87513e939cfab3f3bc87b38d986d7773bd81ebaee07aeb927693d8dcabb4fe9975176f3d81c85b9aeba7e07a9f97f703d8cebced0f771b1cda575574be86e98f5176f3b97eaaf637f21b90ecefe076e1b5fecbe42ecbe73c71d4fde36d3fabff90cbbd90ea2ee376bfd53d0dbb2dcd6cc3697b (by decide +kernel)))
    (s 143 (s 78 (s 154 (k 7 10 0x1f3abba2fb4f9e76f3d7fed3edf3b07fb8d25b99ec5e7cd61da7cf3bacda8edcfb1bd35faee7fdbe7663496c8ecae86daa76b7f1bb79daef62f6bfb99ebcfda7aeba0f733d8ddb875e745ee5f707d7cebce9debce8bdd86e6353f62fb53da1cbfb79dacf5cf6f9a4b721b (by decide +kernel))
    (k 8 12 0xd3da7fd976676a9d77d2fb9deacfda7f21da8cebb96edb7643795b8bdc8757f5b7e7fb6df8bfcce90fd96e43b75b79dcff67729f663717d5fd2faa3f6dd81fbae8bfd66e5b687d96ecc64cdbcf50f29eeeb733d8bfa1e99ed46b8fc66eb3abfd4ccbbd4cea2ea5da1ee076eba5b737d8bfde7ec3e8bd53ceba5bf6db90dd96e5fb61a27b65f32dc0f60f703d35fc4f5776eb97f73fda9d3fd9ddcef52f1ded77abfb89fc1ebadd4f607eeba634ef60f4ef66f45eec3721b92dbe6e73b39d8bfc86edbf4fd86fcc644ed2fe2fb21bb6dcb6e5fb13a9fb0dfacedb6ec34b6edba67d32fc4fe2ff61ba4d39b9dec37d4fa65f8bfc5f4f3773f83d33d9dd4fbb6dc86ecb74fd97e99754ff13b54d49a636ffd8dfcc75fff03ba7fc86eeb6e1b (by decide +kernel)))
    (s 68 (k 8 14 0x12fd99d6ddb2fc86e43b49a5b72fdcad31b9becce42d65d9ded87ecb22ee4368bda3fceebafcc6edbb53f97d51fa4edd6e97b21acb72db7cdc6f667f33daeddd6a4fc46ed3b69d97dc3f66745e5ffddf667f57d99d4fb97dd26ccfaa9abb577493a65a57699b53d31b9ade37d2bb49a63f65d90daaf69f28f633547e63b5db4cdcbf54f699db6ea8edd7abba7719fea7b37f97ca3d9dda2ee436a3d51ea56e77b6db98dcbf5334cf62f4be51dd47e5b795b9decce51faff6936ebd99d21b30ed2f6a3376e2fb21f45fa9eb6dc0fe33aa3f8bfbaee5b765b7cdcbf5473e7d17b75d9df99eef3486d47b4fd45dccf4dfe35d45dd96e936b7d79d45b88d8f6da7b21f28d61f97ed26dcf21f547ef3bb6ecd689ed96de727f5cf70dd89face69fadee23739b (by decide +kernel))
    (s 48 (s 83 (k 6 7 0x12faf3f90ea1e7cdcbf693ef9d63d2ff6edbe7607b65b90fcbe92d906e2faf3adbb25acbb21b70dcbf6cbb21b9adc0f62748762725ed17a8bd43daeedf3665b (by decide +kernel))
    (s 93 (k 8 12 0x1dfb0dd4cfcce9ddd47633b51f69d3bb8bd9ef5a7f17d97fcaee6b725d95eb1fd0fa95b5fdcc76d3b25fb2dc86e5f3fee2fa99d3dfd462adc9761b2564ce9eed67a71f31c87bb2ec0e9aed3eb2c99bbadcd7663b35a9f70daa3667b31ec9762f24ed27a63d4cd9eee43afff90ea66d2bb59f90d17b3fdc9762f40fe87b33b43dcb6e5fb21d83dc8762718f60753ee1b19ed0fb65d3bd13b3dda2edf368bd4bc77f4bea2e32d9df637e9791724e3ed9efdcfb2fa9febf8ef44f57f24ecefb6597fb2b8cf677d8dda1ece36bfd49e996d336e1b (by decide +kernel))
    (k 7 10 0x3becee51fc3753f25eec3a77a43b0da1bb51b8cda2ede7ed3d5fec37d2febfd86fc0e51dbceda7abfd8bdcaf57ff03b7fdcd6e07a65d75dc5f66718f5d74b6e1ba87957e658cf6abd87e96eecba9f8cb68bb51d98f51717761b576d33f0dd86e99fe5b28ede7a9fb99d99760f2fe92da5edf3703d3dec875176959a7713d83cbf92f6e1b (by decide +kernel))))
    (k 8 12 0x2ff4d7e7190be8dd74e9dfcd3677d1efa8ecf721645dcd75e7e65d70da66cabad39c3b77d34fa367fd9df4dbe7bb45d9975c3e99b5dd9574db1b765f21ea7fc87627e87ac3665b79ec875f3719b53db1f61ba959476f3d7cca3f63ec474f3e69947717b3edbe758fea392f1274d3216d33749d6ed2fd95dd2f52fac7a5f719b53dc97657b2ff74d35b43ea6677ea2e7fdc4f6cbe67f45fbe6d17a67f4cd25d32d9f670ddc6dc3a8bd7cd8f6e4bb2fd7feba6e6b683d92e9c6e0fb2ba6be7db42d9174d3e65917a7bf3ed9ef517e998ab719d5fc838d3a7db42ddc6ebbaa3d7cd8f6d2772fd6ed35f97ec96ec3b13fb0ea1eccb72fd95dd676cbb2fb8cda9ec73751b (by decide +kernel)))))
    (s 93 (s 153 (s 127 (k 7 10 0x24f51b1c7e43ae9a4b1f6d27af9d30fa2690dba63fdc976a324f513661ac36f9d89fcc7cafa93a2ff2db45edde96fc86d17af9953aefd96eaa6e9b6f9b2b713d9cd2dd90dd96c0374bb8decae5fd13d33fbe7cc36f9d4cfa4f553e8b8cf689b37dcaf637ae9b77ea8f6374aee9371bda8d2fd90c61b90ea76e4b735b (by decide +kernel))
    (k 8 12 0x8bed776432ceecbb17f54dcaf62ff11aef70fdb6ed37e2f74bb3beace33ec475136a9b37dacf55341fe5746f5df4aea4dba683eaae9dd25b9adc4f6072ff62f70fd3bf99f54715eea767fd87d13f46dacf55339ed17a67d54dcbedc366bd8bfc1f5cfe6bd8bddbecfff4fa77b0d92b4868bfbbee1ba87d44fc66d2fb07b3beb77cdf44ee5f693d32e9de43d987cefa6ff41fa76c43e63d44f99fd53177527f31d89fc8644d98f4ef21ecc36e1d90ec5ed3b78db38da1f507a67f43ce7d16dd2ecbbb13db2fc86cdf7359336efd36ecbf4c3751b30ea2697fc1fe2f197e574b6d27a6dd43da76d476f9b (by decide +kernel)))
    (s 163 (k 8 12 0x89ec4f68776dd51dc474ffb17ba9da3686ea1e89fcbee4bb07f90e90e9ad03b5fecbe8ddb9ed13b19a43b198fff03b4eecafd0fa8bb95ed2fe4bb35b4cdc1ed4fa93d30fa4f53b725b89dcef64bf25d9dceba33b03b96dc4f4dff4bd5fdcaee2f6f9b49e94e8bfc6f54f68ba4bb658dba41b74d51b9dea4e4cd3bd69fc8765b67fb49ea4f6074b6d0f707d90ea1e3dda2ee07a6df49eb1ed17386e2fb2bd8ddcd6cc3687d3dcf9d9ac61f31ea563fda66e57b138c3a7f8d3703a5baf9f30fa4ee2f6a7a43a6b92b44f52b1eed17689b96ec97ee3eefa071c7553693d3dfa2ed3b6ffb (by decide +kernel))
    (k 8 11 0x46f6b3eefd97dc469aec0fe23ab3b53d8e7557496e07b1bd51fc37d7fb03b3bda8f5676a3d30fcd7d2b717b87ec6e88c99d89d3bb92ec4fe5f735d3bfc6fe4b54f5cf4aed47a8dadfa7bb3ff9df57f6c7d97dc4ee2f6e1b95ecb689eacf637731b20ea4f4c3725b8bec67ddfb31f73ec66ebb731d96cefd8bc9db36dd36e5fb65a93e8bd4adc46e23b31d8ddc4769f72bd83d1ba4b749d92d91aefa95b8bdcd6dff717d4ec9dd34dc3f6272ff6572575df72df8bd986e27aa7a33b2ffa5e9afe5b717b95ebbf65b6a3b37e997cd344f4cbb19b4ac61b4cd8f6e1bb2bf53ed2f657f19d95cefb8bdcb6ee36f9b (by decide +kernel))))
    (s 83 (k 7 11 0x12fd37eaae89dc4f4ff6e7d77dadf5cf39f5f3a85b3fd17b59dcbf62738679cf3d34fd96e2fa87d55c85f89db8697ed27de7661b7cec4689f9e644da2ecaba41d36dbff627ee99f3a63f12dd46dcfa6dd79ea2edf3721f77ec8751772fb30da5ed67a8b9c3a8bf19da175f3eb3d73d92ed3fa83f43ea2ede769db (by decide +kernel))
    (k 8 12 0x5fd9dd65a43ee9d81fce6e33b6dacbf2dba4ec5fe2fb39b8bec86e9b71bd9cd07f95ca3d8bfcaf46b71bd77d2b8fb749b9dea1e92dcd6ecba8bf49fcee8dd77d90fa2fda7739db2fc4feefb21b59dd2f62ff1ba93f2fd90d25b9adbfee63b19a2fa93dabfcee86dd36e37a8ddc8d39a1b735b79dc0f6e3b39b8bedb7e9b486e43b2fa2f4b6e2fa77d97dc5f62743696dc4f60f45fe73707db6fd3f5e741f65f70db90dd96e0fb2b947f61f4fea8fe37efba57526d47aa3d69ecbee9370db9adb86e1fa5bf7fec3e41d9776b3a61b43dd2765f687d92fc4ee27a97acbf61a4378dfa7ec1e92ed86e0fb35f96d31ab3735d92eceee5bb17bacea1ee93621ba4ec86a4ec36e2fb0daa3b65a3372db97ecef69344ee27b61f90dc96ee36f9b (by decide +kernel))))))))
    (s 134 (s 103 (s 75 (k 7 10 0x1f7b2590bb21a67f21d81dc6ed07b1bd81db9ee4ba8ff97e9dfd33677d41cbb91baabb74ddc7dd3aabd29dd075333a764b677b80dc8edd3aebf55ca79d7a55f36c69f45fc8f4ef49ebcd936e5fb199f7e83f58dc46cd7a79d38f9f64fdccf643aebf92de2fcef733da8ea7675dbee8cfa0edd3a8df54ea3695da3f533466d176f3b (by decide +kernel))
    (s 78 (k 8 11 0x9fd44e9e7ccfef78dfa8dd92d9f62dd9dedb7a85a47adba4b67da47a5bf37d9fed33a87f5ddba7663af3b8cc6fd9aebeee0f6a9f8beba7de74663fe9f683dacece3af79d73a74ff69fb33e9fe92ec0fe57647d87c67f47eba63fdb6edd3abbb79ed074f3f2bd37dba6dd7677b49d93f51fa7fd81e94fcb7671b4fdb6f4b7ea7d79fc0ecdb719d5dec1ed67723d79cebd79fcd6e4be53f75e9becffadbf49ebaed33677b41dc0f673e77d92dc6e96ea1649c83a5f699d43eb6e42db86d27a8df41c77d87f9be41ce9b8bdccf5d74869dfc8756f566cefa8df6dfcd6de768bb (by decide +kernel))
    (k 8 11 0xebd75e94fcc7a898df6fbda8c89a2f23ee67707d3be99e87d96f4efe8dda0ec86d2b23edd7723b46ec8692fbcf5efe7db44e96fe1ff2bd74e9a764371bb3fd9bed6767fd75cebd95d07a4b689d88fbce83ec87623703f96dbde7ddd475d343fe4bb21f74ed46dd76f3d7bd9bed27663d97fa17e5fa77d42c8df59fa4f5d76e9b8bdbef4ebf03d3afa574f3226eef643d43c93967576e23685dbbf9e76bb72f91fa9fb80ecd646dbced1772fd46cf7d49d987637a7db43db9f4ebef78cfb1b90f66ff3be9b766bf23d54da1ed271f6eefa75f88fa2edd36dbd70fbbe3aea2ed07a6fa8b1fed07a75d45d95f5cf15f66b66f8ff655b4aeaffd17aabb45e9becc3703d81e95ee5f1ff633a87b73d9b6d336bbb (by decide +kernel))))
    (s 128 (s 121 (k 7 9 0x45ea17e43b85d98dc876afb31b9dfb9ea6da76c7fb3bd92fe26e4bb25db4d9a6d53757d73d7396fa9dd54dd3ed13537d1b72fd54ea9f51b703fa7dcdf65f36e5fdb1f54739e8bdcff66745eb9ca3d42fa8f53b689b63ea8e75ea8e4edd3ee4772fd44faa747faa3ba7daa767f2fee3f735b (by decide +kernel))
    (k 8 12 0x24bab1f99eadfe836bb90bab196fea3b9dfa37697f25facece6e3f699d5df9e75476eff89ec7f637e77d44c85fc4da8ed6f72fb8bed97e07a99da0fcb6f0b70fda0ec6ed3bb17a4b6bbd46da8f5df67fd87e9eed0baa3b5bdd3ed3ba85fa0fd0765f6b7d9dc85fa6da26e4774fd42ed8fd7f725f8fe9b7dd3ebbb41ea2f65b14ecb7a61f41e96e42d9ded17a85f44da8ee77b5bd8ffce6e3fb2fb5beccf607a8fb46dd3fe83a7ff5fdc96d3b735b75ec8f533739d3ffa8fe2f753d87fc9f5d7735d81dd6f51b4ff66b6a3d5bdc8ee4b67fd74fa1753b266cffb2fd9cca3b8bddcecc3abbd37dc975d7ebb91bb25f81dc8f65f2a65bca3b41c77b5dec8f65f2a65bca3b29dd3ed33aa3f5bfb6f533f03d74faeec4baa3b3fdaa65fda8f547b39b5beaa651fcbed136e7b (by decide +kernel)))
    (s 123 (k 8 13 0x83d4cf9d74eff2dd8fd41b93d199476d3d99ea6768372bb5ded074fbe8b947667d55fa0e8ceaeed3372fb6deb4f64fadbf99db4f65772fb99ecb7eaf51ed7fa8ff69fc9e4bed06da7b31b9ddc96d7fb2fd47c6f957f33b93ec9f70b689957abfb89dc46df3725d9decaee4ba85f88d11d81d9b6e97b25d9dda4f677537e576c7b92ebe7d2b685d9ded37d13b11b34dcaf677e8fd8fd2bfaefd3eacdcbee23af9b45db1f52f27688ea2ee3fb2ff8febe6e23266e57b59da6fd169bddaeecbb2ff81d1fa2353ee0faa790be93dabfd5763f6f9bbbee16c2ece6d0faaba8b711b99dc66d67aa7d34c6fd42da4ed1729f4f3ea7d42d93750be8bb69da2f64bb45f99c93b8cea9ed6325ee63af9f9dea2f66724ee9b69db46d9d753b4476bb68d87fa93d4edc96e5fb19f88ed3699dc474ebe9da4b67db24ec4764b5674d323eaedc86d0fb5df51da2ed536f3b (by decide +kernel))
    (s 143 (s 124 (k 7 10 0x46ea77db7f3fa83a99f51ea66a5fc8fecb6bfd95ed07eb3735b83dcd766bb63b99fa67577f23f73eb6ee5b72fbb1ed469aec9ecdbb55963b5dbacfd7757f6bbdaeed5644dafea0fc4ee7f711b4eeac658e906e5fb5dda0d23fa5dc1ecdbb5da7ff2d8d7a83963276d7f725b (by decide +kernel))
    (s 121 (k 7 12 0x45f47f4bfe8bb1bd42db6ec7fb11b51fa3768bb11f3eda2e54dccf62f18fd6f34e51fb4f5a7b25b4bdac6e67a9ff45d33d33ea2ed5368bd8cfaa651dccf51727e45eaa6d17a9ff38d59d8cdaa651dd46cfba9ff45c8dd4fca9b9fd9e74c3a5ff33ca3b4afd7755717fcdf1af52f68bb69da4ee43b19f95c8bf45e9ef5174aed2f6a7b99ec87dc3f55daeea67e43739ab3699d2dca3a2fb6dd99fe46d7f759da7d51f8dd39a47a9fd2ddafe99db6ee73b4fd99dcbee6b69db (by decide +kernel))
    (s 109 (k 7 9 0x77e99f4fbf1b9174d6e57b35d92da2e96ce7d95d77f8dda66d7fb2f98f6b3d46ed07d7fb65b74dd3f4efe89917eb7b44ecbf657e51b41c7fd5fda66d3b725d8bc8bd91ebbf65f699b96ecbfe2f759b92eb9e92ec5ed3ba77d4efd3ed33b1bf44daded0bab1d3cdcbf5136efba0dcaf657aef8cf689d45dd4756348f65f72db81ed6eb4d47d92dd3f65f69db44ecae4efa17513e9dad3725d75dc6ee6b6a3b (by decide +kernel))
    (k 8 16 0x157d44fc4fe3728fd53a8b913e8bd83db4ee93b2d9a7f13d5dfa66d7fb25b69ea2e55ea16e5fabbf4cdc6ed13b17d4cd55a4b2fee27f11b4cea2e4be95752f48fd2768bd5bdb4ecffa8b913f3bd91c93f63daa690ea76d6768bd69fa4e55dc1edc3735d54cebf91eba7d77689d95d07a0fb2b87f75d9a76e9d9fca3d8dda1765f4e651fa8f6bbe85a23689b88eb4f5d372bb41ea8e54fafed67ae18ebad3fa2d8ff637b0fb9adc1ee5fb23d69d07b4eeaa7da7ee9b54e9d7e2374fb3edaef647e77f4eea7f5632763edb8752bad3b30dc1ed77aa397f725b4eeaaf5a7759d97d2fd3fec6669d5db83daeedd7aef8e334e91ebae3feb4ecfb6ebda8fb4f677739f92c61b51dc5ee37b19f95ca7b75ea4f5073be4afd2f6432ced77693dafea76cc3a95f91ec6e5bda275df741b91ec4ea8fc6e88da8ed3ba93f3bfa5ed336e7b (by decide +kernel)))))
    (s 153 (s 83 (k 7 11 0x1b7a5bf79ed5ee37b2db79ec46e6badbf79d03b81ecb75f368bd7cd11b49e9e7d1731fd3b3ceda7ab7f8dc8bd42d49f81cf3b59ebef58f6bba23797b2deb6f6af72da2340ea7da26d3bb57d96c99b97fc6e41ecbe11fb1f6af679d97e9aed8fe9792774fd81dbced0ba79a5f446e336f9d8dd4fd49d039e7721d79eac6e2372bb (by decide +kernel))
    (s 78 (k 8 14 0x77d87ea1fd3f28fceff0fd43fa8fd0b71bb5becd7547e77b5bec3f547685b97dc0f547ad3d8bdcbeb2dc3f53f28fd634be9adc1ee37b49d3bfac769bebfa93a8dd49dd37e836e9b9bed07693f0fb5fd1bb5beaff6776b1fb7eafea0dce6e2f661dabeba629dc3f683ee9fb2ed9769f785a3770fda6fc96cef685d8dfa26e47717d58ed27d7fa93babea16e9b677dabfb86d33ab7fb9e9dfdc3741b97da7f5674976076938efa89f4ce9dfe9f647b8dec6f4e36a3f27ed3fd6f65bb8de94f50ff41d3bface8bdaded1b67fd42ecb621faded7f735b6dda0f50bb4bb51fa17563749d96fa66c2cdbd42f9d643d49f9adcbed0fb49f83fc4f60f21fd63725b7cda8f53fb07bb6eb4e8cdafe54eb6e95ebae51c9ff49dd5ed6fa8bf5bea8ed07ab7d51c8bb47eafe6dda16dd7a839172df547677b5fecd7633693b9ddb8768faa3f5fc9fd27fc8e6ddcd6e076f3b (by decide +kernel))
    (k 8 14 0x69d5bfadf4f366bd77c7fd43cf9f59da16d27b11f6dea3ecd7a9fd3cfa4ede76c7b7dec474f3f11d96dd1eddf3875e746ede7b2fd88fcb6e23b57f95c79ba3fbbe8ce9afdf74ae05de46cdbad3f2fecb763727ed1f16ed13b2dd8dc9ff36da0ee2fafba9bb259c369fd79d9e6ebb687d49cf9a1f661d23d03d96fcaf61f46ecb7745da6f9dfd27efbda2ed37d0b1f6d13679b6dda8ee37a87d36fa1651da8f60fa63f49fbef4d721ed0b6f9b69eaff5c34667dd99f527467cbfa85f69d986de7697b88ec6e55ea1e97dcbf72371bd87dc0f527266e83b17f92d1b8a7b1bf4ac93a5f71bd3efa2e9afba6ccfb2ff81c99b6ddd2f50ff17d7dd2ff77d2df51dc4f60fb2dd4ae956eaf697d37d2bb49da66df36bbb (by decide +kernel))))
    (s 93 (k 8 12 0x10fb17d36ed67e2367bb8dea5f69ff23b29ec96d4f3a6cffb5df3bec3ee37e7fd92da8eddfab3a97aef92b699b73ea67e27a93d73d0fb4cd25b95ea1fcdbf45d3df9d6eb3e99d8be9eee27711b70dd2f5cff35d4afc96cffb17f4ce9c74eff17b8ddd5f6571ff69f725b51dcaf67753f64771bd91d2ba6b6e9b6ddc8f533f23d95d59f89d11b7cdc5f64b49765f40e4cdbbf66b3a6e5fb53d97d11b43ea4e92da5f52715f6a7e8bd26fcbee23699b70dba760f3bf55738637d41b74ea9ee6baa3d8ddb87647725b4aeacf5c37199df266dcf6efd73c99f95eb9e97eaa64eca3b92dc8f5dfb13b7decb7d47717d77ecbee27266e23783d49facf5474aee33b2ff91dc1edf3747b (by decide +kernel))
    (k 8 13 0x141d9dec468bdb6f69f55f657725ba0ec9675ec5ecb7b41d4fda0f4db6fbb96dcb75cf1af56f41f4fbefb8ff683b35e96ee3767fd70ed06d3fa85d70dbce42ed37e7336edf7727d97fc1f5c3e9fb88eb9e6dc7fb92db8753fee1d6dc7fb77d17b3cdd3762fa77f42db87d0fab7b74ebef65f6efb6dec9628e9f6df74975f755ee73b17d74da8f6273ee92dc9edcfa5dd42fc5fd7fa7db6ddc6ecff739d74d419f740ed0bb2ba2fe8dd41d9ff4fb6ebb4eda8f5d7b11f46ebcee7f6fbd75ec46cc7aa3b96db87547e87d27ce1f97ea36de7679b63dcaf5cfb1bb79d25f4fea8fd1fa6dd51dcb7e7f3e6de73eecf7b2bf79ec66d4f697b (by decide +kernel))))))))
    (s 124 (s 143 (k 7 12 0x54ea8e97cf3d79ea16e43741d9ffbcf657486e23697d51c99f06d03d44fd57cb7aa3f5dc75b99e9c7e7fb75933661b3ee9c7d5375db37ea2e2ad9bf5e7b078fb6a3d87ca3d3ada66d3b735b97ea6768faa3b45d03f45eaeee0f72db32ea67e2f4468bea8f527ebb8c3ea3d3adac651ea76e27699d51d03b5fdccf577f33d93ca3f79dcd764f40ee0f725b (by decide +kernel))
    (s 153 (k 7 12 0x233aa3f8cea66e5fea3da8d35a33f45d8bdbcec43a93d69daaf4e3f47d51fa76d634d6d57af7f42fbdf53372db83dc8757728f56372fd8ccb1d96d9569adc46cbba7fd45d2d94fa85bc6d2ddb2faee2edc1f607b8db90d986d8fb3bda1d3bd89fc1ea3da8ed8faa7b49ea8e5dd9d6d3fb2da073ce81eceed3b697d3eea8eccba7d9e7e75d30da76d63725b (by decide +kernel))
    (k 8 12 0x59e9efd3b44765bf07d96f9974efa61b4edc96d47665d46c97b90ea2fcab4ef62f24fcc3a87b97ecb762f18ed0fa7ff45d9eee0f707d88ecb7df76a3b89ec1fd17aa7a23751b5ddc4f643f2bdaed4fa07f19b6dec3e97dd07517487e07a8bd42d21b42e9be55ea66e4772db83da4f5e71f7d7ff4fa77edbd95d2df81d19ba0ecfe50c93d51faaf533757b81c93d3bc93d55c8ff3ae9de90e9f6d47693d55c99b5fd98765773bb89dd07547abba8f73bd96ed96d2fb47a836b1da2d8fed1b48f65f2a76e3f3bbaedc1ee4b6f7b (by decide +kernel))))
    (s 144 (s 136 (k 6 10 0x99ec7e45eac7547753dadd5bd89da276e3e7fd29dbaed17f1fd59fc3edb36b7b44eadfd17f1fd3dda9f67fab3d8fdb66ea7689d45fc9e45ecd6db3e9fb4beac6de76efd44ed06d3f22fd67a7fb74eaeee07aeff81e9fedb3eb192f6cfb (by decide +kernel))
    (k 8 13 0x13bae9f8dd23a83e8bd8ffce7e4b28fdd34d6df749761f71bd97cf7b8dec0fe1f4d7d1fb1bdaddd0763740ed67b59ab7f0fb8deaa7527e8ba076a9d5ddc1ee2f745d42fd17683e85d6cdd075136a9b6debef5276b393b6e9d5ddc8ed9f725d91c85d89cfbb9aecef6832169ad1bb81da8f65fe89d58d45a776f7f8fd0fb63ea7f52771bda3d25d99dd26e8fb33a6bf03b92ea2f607f1ba6b71fb83db86ea7a75d4fdcef69b496e27afbba2ece762fea7d8bd45bacd9d751322fe3fb25f4eda2f63fb25b92ea77e67753b9adc0ed63b17d6cfac6acdc7f64b6d9da9fb6765f6f7d6ceb876bb733b4fdadf6a7a4bb6cfa2ee9b689d81eccfe73b1fb4edcd6e0f6f3b (by decide +kernel)))
    (s 136 (s 154 (k 7 11 0x44ea7f563751d8fea8fd136fbd58d896cebaa3d44daef5472c6ebb6b1d96d82751ba31b4feb1e7df896cffb3ff33d41d34fba7d17697d34fa8f4eb625b95ea2fee3eb18d3efbd44d8c6ebb6b1db2ebefd47f67b4febefe5f72db6cdaef52fa77fa7ea366cfbbf48fe75b45dba6e5f27f4ffe97963655b (by decide +kernel))
    (k 8 16 0x3676cb22f5b3e55baad25913b1b8f7a79f1ed73d9ffce6ea369fd9cfd6ee57e79d51d23b59eb1e99dd6f53fa3dfa8dc8e44eac699de56e7fb23fa1ec5fe67679fb2da7f517a89b97e9ef6a3f2bb8beadfe3f739baadb3f62fa79f5bda8f4f3eb3f4fcb1b92dd47657f2bd8bd1fb45eba7e87f13a3744f54748ef2ba89d58d61b1ee9e63eca39b3eb1b0b72bba6daef59f2df627f4dd77fade51db66d3fb2bd59dac6e5b68bd5bf9e7ea327f527a8d9676b1b92d8c6ebb6b1d4beb3ed7fab1a6764dd3eea8f4f36b1b45ea26cfba4df4bed474f3751d3edac6d3fac7913631baad8ff50b15653e9e6d67a79f51e917c93576cab2c6e4b749b (by decide +kernel)))
    (s 150 (k 8 12 0x139d89eb6fe73b39da9fcbe4cdc976a3f71b7fdd36d9fb23f83ec5eeb372bd77ecae3bda8f607699d81eac64fca3b7bfcef65f4cee276b1d9cfd1fe5fb33b8bdb86e37b17d7ddc0e8debee81d95b97ec6fdffeffd83dd36e0fb59ba4dd1f5b7b1fd69fb6ea7dc5e58e927d17ad9b3bea2e59c9db8ddbfedb7a8ba3febbd58ca3f8ddc0ed9fb07b6dec7f547e8ba67aa3f4efb6ee37effb6deac7547f1bb81dac7557b1fb67d07b18dcd6d27aaba0ff03d97ec1ee2f733d8bcfbf81ce1b7dec6f6076dbb8beb3f547ad9b14d9a74bbb1bf47db87513b41b7bfb6651daaf66b3674bb506e0f67db34ec6fd1fed9d89fadedb3aa3b45dc1f50be5dd99fb6647d9bedff6a9b (by decide +kernel))
    (s 146 (s 154 (k 7 10 0x1c74c3ab1b6cd07d5dfc3f527b07b5fed3f57f36ee07751b79eb66d2fab1b2ada8f607e418c3f07d8ff95760771fd81c61ba8d9ff5171ef4d3126c13e75b81ebcfdb3697d3aea8ed6375db51ec7fdfff03d83d1ff6ccf3b51ea6757f71ff81fc7f61f6dbb8fea8fdffea3d7dd3bd8fd07b5fea8e81dbcee1fb33f51ec0fe1f2fe8fdb6ec8369fd59cfff7fea8f607703d99fc7e87db6ed6369db (by decide +kernel))
    (s 84 (k 6 7 0x81ec0f50b67dabba85acb741d8bc69d49fbcedb3723da4eb6ee1fef3d83db6f4ffaf7b79ea4f4a3733b7fdc5f607adbb8dec7e8febde3fdbfee8369db (by decide +kernel))
    (k 8 13 0xa7da8c85d2ada5f4f3157d63685d5bd41fa2e9dfd47aa798fe85b70d986e33afff95ca3da0d03b8bc9db34e9df4c36d9d5bcdbd51d9e6e33a6987b1e650d5793bb31f9dd9f762fa69b6cdd36cc3aa3d58dac75436e1b3ce9863ce9869ddc5f5b7b17a0753ee07abfb38ec5f47b24fcc36e1bb2dd5f687a9dfb0ec4fd6373bb8beb66e9b631baedadf5471e7d47afff6dc9db8cec5e4ffbff61feb3b4eec3f5636dbba6dc9f607edbf4eec7f5476ffba0da175c3669da8c8da2fafff46ec0eebb67dd30fac658ea174c3771b42ed96dc372bd7fd17f4eeb66adfc8f65f4cee1f6b1d63ecbee0f74db18d9174f3e9fd34eb6ed3b707d8bc9ff63d0fd6ddd36e07b17d8ffc0fdb7703d4bccff8dec7edff741b1eea163afb86c3b749b (by decide +kernel))))
    (k 8 11 0x22fad9f8bea17ecb747d4ee9e6b2dbff62faf3b6cdd76dffb1bd8bec1eecb71bd83d47ba4ddc7657af3b7bebffd17f4fb6ced968bdaa6e07b07a2f4e7607f03d58dd375b36f3b42ece642ed67c3b6f3f87cc7d91fb876b345ee0f749ba8ed67d53745b69ea8e54ea7e79dce76cb6d9fa7ebcf5b3f5dba3db1f58fab39a768bd4eea66e3771fb6cea2fe3fb4ff99eb86d3b68bd51c9dd45ccfb3aeaffd53a8bf51dc7ed47a9df99dbcee73a99acbaa3d4cf9d6d47a8bbaedc6ee0775dda7e9efd33f39b6dfc7fdc3b2fd6ddccee1f757d4efc6f5632eea3dbff547e8bf63ea66d3ba99f97ece6e2f71fb38ea2f53f22f5c3af393f739b4edccee0f735b (by decide +kernel)))))))))))))
    (s 99 (s 114 (k 8 12 0x227533efba1fa93d38f9df63318ee2fb138c7eabb4cdcbed33a89a27aab933f2fb5dec4fe23735d57fccf633721d89dc7e8fec5fd27e71f3dcbbb83dbe6defb39d89da8fe0f44689ea4fe23f0797f713d53d11f59dbfee53a93f5dc7dd7bfc374efebbb44ecb76336bbd86da66e5f72bd7beccedebf4df8ceca769bef5b7ae9e6e2fa89b46dc6765b699d5dec7e44dc4fe1b711b91eccf5332afe2768dd8bfabfd1bafffa4ea6752b723b59dc7edffa71d8bdb4fe274ef633715b83db86ca7b3991ba8fb7dcd3d99ebff6576a394fa7bb59daee88d9bf667ed3d3deaeee2f68dd7ffbeee0f6b1b (by decide +kernel))
    (s 112 (s 126 (s 93 (k 7 10 0x4bf527a8ba1f68dd9dc89d51da4f65f50ee2f693d51d21d3df9c74f7e93b8bed27e4b28edff693d4cea8ed1743ee576dbd82c7bf2ad17d94fc1766fb17b8fd99ee43b1fa9ff0dda0db775eb45ee5b703b43ea2696d57d97c71d50c61d44dcc6ce3aa1a57496d3367dd44d2d9476a7d98fc96b7faff51ba89f50cffb92ecc65fedbee4bb57b97dd46ea3b4ba2b6ffd9dd2fa4be89d8bdc7eccf713b (by decide +kernel))
    (s 138 (k 7 10 0x89d94d2fda1fc1ee57547657e89da1dc5fdb76d3d57c7dd57ca9b9aec4f683685d57faa63ada26e1b707d89cd3f59ea57d43367d2bb1391368bb4aea87db3f27d97cf3f89c89b53dcc6d5fb61fb6fc7e40d61d79fc4e50dcc7543e819b3695d4aea06f1bb6df38db4f65fb2bf5fcf3b50dca6de7a7dd89dc9f4cbe53f59e9ffcfb73fb79eabed53725b (by decide +kernel))
    (k 8 14 0x257b17f96ec4ed67ab3d97d39f83dc5fe4fb2fa73f13b4adc0f62fef5b43eace3cebe7ccb61644da676a7f75d97dd064ada875132afe27f0fb98dbe74f74b755374bf95ecbee97b17f57ecbe69dc1ee1f4ff567aa9b9fecbf657eabb50dc3f6afa87a83741d83d2fb4adc4ee4b72fd50fa1f62feb3f3edcaf567b03f7adc5fe57b07a1f496d2b707d7aecafe0fe95d87dd06d43b2bf95eb4fdb7376cf7b5bfa5d03f5fed07cf736edeb717b95ed2f5a71c74d7e7bfa5ecae4fdaffde7741d6ddc5ee83a7baa743ee4b693b7aebd7607b2bb88da5764336f6572bee2f70f94f729b8bec1751b58f57ff53b7fdacf62ff4fd59ed2fe5745ee0f6d3b59ebff533747d53d9874f7eb3f44ea4ecf7b37da3c93b4dcf5b59ed2fcf726ea4dc5ee0768bd86ea27d67f17ba9ed87cc3af9d5fe986d67693b92dbff517a89f55da9ee2771fb (by decide +kernel))))
    (s 134 (k 8 13 0x4bf627ef3957ef9d3cfc97d47f2dd96e9f7cfbaf9ba4d25b96ed2692fa2750b717b49ea1653dbced13ad3d97f9e764b67db51fa174d7edbf97ea7e3efa8ee9bb17a33a89adb693b79dcced6367dd5ffc4fe27a9ba63e718c373bd49d2d94772dd4cd2fb97ea67cf7b51b97ecbf533713f99dc46d7772dd3efc5e89e9c754767dd51faa6e4b693d42e9f6d2313f4e3671d91ecbe53dc66d27a6ff4ac77d42c7f8fb6a9b99ed1f647f4fb49eabeb0fa168bdc5f54fa7190b733d3bde1eccfad390be8dd99e9dee5b717d57d93ed136f3b59eb4e37f9ff4fb695d90ea175e7e5fb57edb638dde6d13719a0f715b89ed07e27b41f6dec8fcf7789ba5ec5e89cf9b77ecb762772fb55eaaf53344ee236afd44d3bd8bed67d2b6afda8c8996348ed67693d99fac7657717f3dea27e5f689d3eea4ee476d3b49ec0ee0f71fb (by decide +kernel))
    (s 138 (s 150 (k 6 11 0x7cec8fda744e54ebff6db2a7cfb691d36fdb76833e6ce3725f51dbdf483f61953ef9a4bf5dd89d5dd58d47f9ad2bb38ed77e6b3fee4baa7a5ff4fd93dbe6e3375dd54d31b79dc46 (by decide +kernel))
    (k 8 13 0x13bd49fc4692fd87623367e63256d17b19f9debe7de7e77f88d25b50da3f553f199eb757d8cfb6654d21d8cfb6654d25f37da876dba89b45da87633e8bf97eb4f60f70fb23eb1d8cf996ce3367543725b36dd36debb4df97eb4fdebf2fd89d19b83da174eff27a67b4d943ad9abb719b79dcff677f71f7cfbe7677f19b6ceaa75eff57b94dc5f5b3f61ba8c8fd79d07d7ceceedeb16f567ed9b30dbe755336679faa751f677b58ebe7527f3bb7ad21d1cca9f69fb66d4775db89ec8eabfbff60f4eee5343f5b365ddbcfb676c36a9ba6dc96cfb729d99ed36e23f2bd69fc1ee0faa1f50edc7e77ef3f38ed86d373e6da7a8ff49ebcfcdfe95b7aec7e3edaa6e4b695d89cf3a4b41f553b25b44e8f6edb6f3d50f9c654ec96ebb731b3eec97d47ea1d44cf7fa5eca7e8b3e6de775dd89fc1ee3368db (by decide +kernel)))
    (s 130 (k 7 12 0xd9d4afc3f5eb695d89ecc64cdcbee57a79f7afc46d5fa7dd4afacee5fb21f95fc8e7bdcc751bf1fb83dc8f6a3ebb9632374c3f2dd36fa8fd432c6cf3739f91ebdfd432cf697f79f7bfb4f547b1fa276b1b3edbe6d47adbf88ecefda767dd7cd2dd55fcbee47713d5ff92fe231d636fcbf5271f6d776f9d96fc7ed336abd59c95f59ea3e50dc8f60f287e9b68fd89fcb6e0fb13947e6fd3df9b7d33ea396766dd89fa8e5dd9f6db3725b (by decide +kernel))
    (k 8 14 0x71d87c95d45cabd3ed9e75171aedffabfd9ddc4fe6bb19b30dbdecf3b0ff3efaeecfbaabd44fc7fe1faf7b4cdcbee53b179f3aa991f2ff5f3f1fb5dc77d49faffd1724f65b27f57ff3bb3eda2f49ba718c3eabb4cdaff51f6f7b89dca763f24fe2724f57770fb92d9ef61f29e94fccf61f47ee4bb1fda8d23a071eed77711b5fec8691e9bed1734fd17aabf89da2f5a7e7bd91cabb9aeaffd2b1ef6436d3f54ec0ed2771fb57ea4f55372fd8ff9be49eaffe2772fd49eabee6bb25a3f723b55dbdee0f6b3d45fcaf653496e2f3df4f31f7e67b19b81d9e7537547e67497d77f0fb51fc5f667e7b977f1fd92eccf69b73fd46dbdeda7711baeea57e53af7a4b6a3a97b21a3fe7dd49fc7f5136abb6cea27557ef7b97db4ed1bb29f8bfc0ee0f6f5b (by decide +kernel))))))
    (s 110 (s 127 (s 89 (k 6 8 0x3dec0fe3f4a7687a7b9ef693b53d13d8ffbf6e27b13d94da9e88ddaf65748f5a7a8bb91ea6edebb2bb92dcaf667b2ba4b66bb80ca3b (by decide +kernel))
    (k 8 12 0x26754fb41d4afc4fdb36f7d69f9eec8ba5df69ea56d3368bb44ec0683fa6648d9875dfa89da0fc4ecef6dbd18d49b43ea276276d9f44ec4fe3f725d7bdbe6e03af7937ea7903685b49ec6764bef7f40d9875b3e71d4cda56e03adbd89d1fb4ce93edf3b1ff42fc4f5dfe8bb9cebdecef74fd7dc87b44da8ee27a9bd3bc89b89e9aed37a79d4dc93b4cda8f53724e92dd07627f29a27b1fb7eda7f4fbf198fbb29b51fb67e0325754728f5a7729d4afc4ed27707b54db4f55744f5a71f7cf7a99b51da17633a53f48dccf64b1e6cf3b19d97db6fce3adb8f7699b30ea5e4cec6762767bd4cd3bd51dc4669d9e6e53693b3ce9f7cafa9bf3dc99b81e9d649d13dabdbe7523e818c36abd4dc99b92dbdee3fb13a036bfb (by decide +kernel)))
    (s 109 (k 8 12 0x93d38ea3644d9c7513f1ff7dcabb3ceaeec7fa75d86c7db87d3bd3dd0ff86ec7ed4f1ef52747fd53b13b50ec5ed43aafa1f701b98ecd7ea3b19b54ec3ee6bb2bd99d19b86dbded3372fb3aea4e81ebdf4f343ed7769ba1fa7d953ef7f53c8fb87e9c74f7a7fb5ffc7ece3a7fa332a655cf7b81e98fd5729ed33725b96ea2e49ecbfe27f25d87dd46d27a99fa0fc3e97fd37643e67d57c9395fb41dbfdd0ee6b6a1da1fc4e97dc5ee03669d7dd3fa4f28755f14ee83a69f8ced0697c61b49dc5fd2fb37f98cafd51fcaee33b2babb699f97ec5ecf7b25b49fc3ee536fdb (by decide +kernel))
    (s 93 (k 6 11 0x2ff52faabb2ae977e77a79b3fd258ffa79f5fd5df8bda4ee43b23f3ddc1fe2fb21f9de9bfe2f21eea3b2fd8fec5eccf713b7ed98f4f3f45d3bea06defe65d3dc79b3cea4fca7725b7dca3b (by decide +kernel))
    (k 8 13 0x11fa89d89fa1fd47665d8bea26d27703d4ddc5f4f7f23a0ff07d3efa2651fc4ecf7b17f45d23d51dbeed5f667d89fc0f62721ee77f25d32ecefd37446e47665d90ea1ea7dc5ed67723d99ebeee2f217543a77b3aea1697ea8fd33689b89daaee1fb2fd89da8f55341ee2fb2fd99dc1fe0fb23b47ea664cec6764b757fa2ec96a0da8ee27693b94dcb760f28fd57ebfd5fea4fd17afd90be999136abb5fea4fe67a8b917aabf4cda26d47713b91ea27d47f07d8bfdb74cb3f7e2fe6bb59e9eed27703b8fdbef623efda43ea7b87ec8feb7f0dd89d3bb5fea4fd575aed33f3bd94fc4fe1b506e6734f65f72fda5ec664dcbfd4deaff547721b9ddc0ed27b43d5ffceee77aaba47713b92da6f527b03f57da7f57f66fd89d25d96fcbfd47a99f92cafb9dea67d47a938fb71fb91daaee0f6f7b (by decide +kernel)))))
    (s 130 (k 8 13 0x141d46eac6e0ff35d3ceac646dbceec3f21d69fa07547707abbeb1d96dce6ec7b1fd8bed8fccff2bb55d9e653ebcf4fb7179036fdb93ec9f6276f3fa6ec1ee57a77d97ea1655fcaee276abd45d15f46fa3754f44ede76f3da7c8bf8bd07ba4da86d63aabd58cd3b4cea6ede7b13d87d2bb4dcabf7eda675a7f13a23a79a5fa99b79da9f56372db69ecef5fbf49f3cfa0659dc775fbef9d3fdb4f5a7a61f3cc53b91cafb79da17567ebb90bab3d3fdc9ecf7a85927b07b83ea7e43c859476d3b58d9f6de7b4dd3ff9b7e6b6b3d5dec0ee57b1df59fbcecefb2fd95daaedfb6f3d59fc4f527af3b55dc9ecdbb23f55fa6ed43725b81ea8fd47ab39a741edeb6a3d83d25d4dfaaee272cf69fb2df9ad9ef56752fd5749ede7701b (by decide +kernel))
    (s 121 (s 142 (k 8 12 0x1ffb1394fb37a9fe41da9e9e6e576a9d90fc5f66b735d34dd4750b4e68bfbe6e6bafdf4cda26e6372fd58c8bd7edacf60774ff59ec0fdfbb13b95dc0f553b29b95fd475f334f6efb51b81dd3ecfb725b93ec97e97b21f89d17f99c45d34c85f7ecabd4cde16d1374bd3dfa2e54caba9f701b59ea4f4f744f503701d57da274fb16e54dd7f55f5769bed7e57d17b8bec0ea7dacee97737d92e96fe9fb37b47dc97623af79176b3b3cea4f5671b6d5fab3903729d59ea06e4bea9b3edc5f69f4d755f6a991368bd49cf7d89cb3b50dcaeedfab3fa2ed3694c7db50d25f99d3bb53ed3fe674bf603f13a2f689f7bea1e3ccffd37c4df43f9e642dcd74dbb29b2eda86d57719b (by decide +kernel))
    (k 8 13 0x12fd94ecafd2b69fda7ecbee6bf01b94ed3f55321f5436f9ba5fcaf65f725b88ca7d44fcc7ec3a7df92dc0765fa95f98dd66e2344ed47b6d9432a7547ea9d97d9f6d67aa3a27aa9913711b54eace50d29b8cdd7766b4d75fbf01b32f9b764beb1f46ec4fd27ab3963693d59cab803787b46ec8643c5bd49cb396376db50dc07603b2ff26dcc74cb3f6e03aa3f97d35f7cc5df88d2db53ecc74cb719d2efc4626da36d1367fd92ea1e69dac7603527663126e4b44696d987653f75f9ae926e63236cf7a9fa5fb2fd9adc06e5fb59f94d31ba7ec96dfb695b4fe9ee42ea86e5fafdf80dac7503b21963527d4f466d53b01b90ea07d43b07f58dc96e9b743d2efcaf5fb72bdb6fd5650d9775fb466e33aa99fb496e5368bd89f8e75a7ea9f7ed6d8f7ab1f97d4fb92dbe6cfb715b (by decide +kernel)))
    (k 8 15 0x5274f3f4bf81fa4f60fe79d54d17f59eceeec3713b81ed3fd37476d47b6df4dcfbf89d15b9dea1ec2eaaee27f2fd4cee1632ea9e81dbf6e3b689b7bec5e89c8fa4bf15a07b03d43dcbe97ea9e3eec5ee2b197533ea7a6373bd5dea3e29d17b49ec1ee4b713b7eda86e3fb19977f39f94eac64dec5f51b67b977707b69e9f7d174b76533ef4cff2df45cd38bb6bbda6da8fe9bab190b707b88d15b5ded3f577a89b98dc8f69ff01b91ecce4cec8fe03713913b17f8cfc4fe736a3b53ec46e3b68bd4cc5f913e8bd8bc95bc2ec6698ec6763b6a1b98ec464adc4ecfbaa3f3eea8fe276a9b3ee96fd47e7bd49fcbe4ce9f696faaf4cf6a3b95dcbf63b28e8cfa2763b227683731b89daeedfb6ffb (by decide +kernel)))))))
    (s 95 (s 112 (s 62 (s 75 (k 7 10 0x96eb6f553496d77a93a1b6e5d50db774ff16f5276f7f6deb3ec4b78dd3deaefe33af7b40da7f5efaf9b3cd986c73af7d7cd987d3fa818936f7d54d9d6e23b4da4bb11927576cf3aa9a5b6bbd8dfa8f53fefbb6dcf5b7debef5b724ed773f6e33a79d8cfcb6dcb729b3deca755327ed27adbf51ecff627ef3faedceedf3725f49ea7fe676f9d86eca67cc79b86eaa6e83715b (by decide +kernel))
    (s 93 (k 6 9 0x121d87d4f913e61f49eace50d29f86e9df4cf689b3be9ae54dbf6e5fae78f7aabd3dec46cb7661d3df9dee33ae7b44d9df5276a3b36e9b760b66dd86da4f5b7a4db92fde749bf0dba8dc37503ee7d86fbff5cf3d6d53675b33e937e1be3d913699b (by decide +kernel))
    (k 8 12 0x127667b15d7eda26c9fa458b7227dcb6b1d7cfc1fd27f77d8ffc1fe2f6f7d8acf9f79d9fed13af9d3fc85d44dc56e4baf5a2b3ded0bab1b3cd9bf667eabf59c9bd59c89b99ec37de7eb1b58ea2658ea17d63a8fb2ddc3ee3fb1fd4fea1e86fa16d636d3b79e9afdf7ab1d8dfbced3771bd8acdbf99ebced076b38ff677d90ea16e3fa77d42d57b47ec8750b715b92daaf53f3d6def6a9b89ea7fdcb22635eb775f3679b88eb9748be9f90b66bd86fc6692ce7b8dfb3ee37b1bd73f9fed53ef9d41c79b99ec4fe6fb13adb689b86fbcf53fb33b8cda7f5cf46fdf3ae78ff6f9d3cd6df49dc96e2b713d94fc8642d13d90d35a776a9d90d13f96da175f3ae5a2b4b6cf7b11b8cdcb748bef3d59f9eecdba6dd9ddcef6af735a4327ee27a81d89f9dee77f15d96dbe6e4b719d9dec86e23a9ff9dfbeeea7afff3dfcd74c3e9fb8ddbd6def6a3b (by decide +kernel))))
    (s 125 (k 6 9 0x6dd7bec6f65371bd44dbdf637ea1b96db6f66baf7f26ec6765374db36dca75b71b753f719f8bd2db7ada5764bb17f4aea2651da5e4fda57537a9392f6cfb44eaeedfb6bbd49c93d58fa8f577747b4bec976a7b11ba9ecbed77693d5bc89d42dac6e6770db (by decide +kernel))
    (s 76 (k 8 12 0x41ec3fd2fedbf59e9fe4bd0dd44d11a1bae7b51dc6edb7ab392f1c75f3e7bd59dbcf52b6aff7cea5ed2767fd4aeb77e63afdb79ec36d5f689b8fdcb764ba61d8ddc3e36dc4f63712fd43e6df36ea87d134b6e0b663d89eaced13eb3d59ebe673c61b3acf9d3afa86e4b67bd30faa68beb6edeb6fdb40ec6fe37b2fd3dcdbb8bda4f61f71bd97c7bd36fbf649dc4eccbf2fd89ec46e8b3f687ecdfcffb13b2adc6f4bf207623e93a27661b44dc36d77735da9ebfee37f4d8dbf2d9f3b25fa6c6df59ecb6e0b713d96fcd74af707d89d41b54fd075ebaa3b8cd139676afd31ea4ee0ff0f927b5df89dbe6dbb6f7b (by decide +kernel))
    (s 55 (k 8 12 0x58e9ffd2ba93d4fda46debaf9d38da4f52b679b69ebe75efe939e76afb97ec4fdf3efdf5dd8ff50bab18f3b29b6eda7f637ef5b7eeac759f436d2b6a9b8dec6f507a7b913f4bd49dbced5f671d3dc93f94fbe752b497d13a7ff49d0db8ada176e3eb189feafa97b3b8f7f07d58d9fee3f6d3b95ec4e7cfc6f523af9f3bea26dfb67bb5ddc5ee0fab3f5ded0e59d1bb93eca7e2faaff7ad15b6eec7edbbabbd7ed987dff6f79a767fd55d1fd42cd3b49e9de5ddc4ee836f7d59ea6f5e71fed13af39ef6a9b79e99fcb7a9ff44ea7f527679b7eed07cff671b2deadedeba6bf3ce9c6dcbb1bd4fda26d0b6d3b54e99fd77733b (by decide +kernel))
    (s 139 (s 34 (k 7 10 0x25752baa9b7eedde3dfd0694dd2f6573cfdf36afd7efb6f507e85b7cd0df6debcf55f65bd5bea0e35dbf76771eeda771fb44dabf5b7eb3907ab7a4bf0dd42db4ed636b3d4aea2761b71bf51db3ecefaf59f3a87b44d51d86fbe75f3af5923661d48d0df44dbf6cf7677d38fc6f5fb44686fa26d476bbb (by decide +kernel))
    (k 8 14 0x71d41ce7d32ca9b8dec6f4f7729b7ccddd54fa875a76ddd3bec36de7eafb58dbf74f7a639e76aff51c93b51eb3ed23b29f7cc81d48fa875eb4a7d23efdb3dda475f3b2df38da8ed77685d42edc7e3f689f3fea5763f6859636fdd8ac9f9e7efdd7cfc1ece3e71d3ff9b7cf7689d4ffa16d276d3f47ea3f5b7b39d92cf9f79da4ee53711d83d1fb8ae9ef56741fde747ee1b729d8ad11a3fb0db79fcb6d5f6f3d7efc37637ecfb4aea5756f1e6cffa959f3689a2b6a3b86ea27dbba89f44ebe694eb4f5f3725b7ac71b7ed9c75fbb0df44da8ed77661b (by decide +kernel)))
    (s 146 (k 8 12 0xdbd94faa69dec4fdf3677d48fca74efb13f7cd9c6dfbee7d38ebfed476bbb90ec57e33f2995faa39f36f9d3bfa7e89fabf5e7691b7eebe752f6a1b59eb6e8aebf760fb139bb729b7cd9e6d276dbd38ea8fd0baddf54dc6ed9f761d57ede6e8ba6dac3ef9b2eebd6cbbb05d36da86cefaf3f7ce927ceb719d32c93d3dc29b79fade3cdb76d636b3d7ec6d9031b7567eafd6dda4f52fa93d59da7e38fbf6d67addb1cdca6e5bb1bd7ffbff65b6f5b99eca687fc3f5ff6bbd40fc8748b1c6d676ddb8cd9df49ba4dd3bda46d0341f52fabba1b665ba0ec57e3f437d2b6f3d89d07d89cfdd89ebfeb6dc56d5fb1fb49dc1765bf3bd96d579bb6f7b33ec7fdfbebbb38dbe6df3a71f7acffd88eacec7ba77f51fa4fe27e71d40d07b7cdb76e53a95d69fbe752f693b7edd07663436cf3661b (by decide +kernel))
    (k 6 9 0x3775b7a81947af5b49ea068dec1e7ad8e6e5372dd38fbcf4efedb967376e33757d90eb4f547256deb6fdf86c93d7efacf623695d90d39b59ec368cdb76cf370dd38e96fcf3a93b42cd3b6eebf6abec6f59f70db51db6f61b3f7d77689b (by decide +kernel))))))))
    (s 110 (s 76 (s 103 (k 7 10 0xb3d59ec3ee5bab3f4debcedef72dd34fb6e3fd9774ffe67d43cb3b81da0f507af7b3beaafdb7a83b33db6f5071fed3b6b3d88d1bf4deacf63be85f88d1bb86dc474bfa85f54da5633ea174d76b3b95daa74d7e6bd88c57b35ec6fce3b11ba0dc07553f01d8dfaa7e5b71db81da8ed07a819533cfcffa6b90328fe57a93b81dc6f66bb1bf34d0dda0dc0ecffb2fd87f9ded27719d34ecbe87da0edb7697b (by decide +kernel))
    (s 123 (k 8 11 0x93b2bd94fc0f547e7fa6b64bb41e9c74ef6abbb2ec37e4bb29b54eaaf52367f967a6bf55d53b9ad9a6d67b4fd9ad0db3ddccf52bab3d05de46cdfb29b81ecef4f763ec8be719675dee3b6afd51fa0f55faa3b9ddc7f4c7a69f83d98f6bfe6fa0766bb8eec0fd376afda7c91db8d9eecf7b13f31ea6e81fb4e9ddacf4ffb71f31da6f5671deaedc6764b6f3b49dddf5e7f07a57ea9d48fa8e89daaedf36a3d69cf393b47f5e7e91da0ea76e376b3b35e9c68ffa56a0ec7694c9d95372bb99ecd7e4bb1ba83681da8eaa6e3b66bf51ec77d37703b3bec0e81ea8fd2340f557b13babdc96df36ffb (by decide +kernel))
    (s 128 (k 7 12 0x103d74fc7feabb19a3f25f6a7e7ba1f71bda9fc4ee53669d4ef9ffcefaafb8bd8df63fb13f4ee9dfe67667b3bec4fd5f733d89fa5ee5f74fd97fa569cfa5761b4c6e3354f69f4ce4eeaa7d67466e2f4bf50fa9dad74ce8fdcc755ff17b6ddcd6e5fb2fd57da5e59c7fd34faa6cffa77f57fc5ee53751d4df9ffcffa7795f697a1bb77d81da8ee3b6f3b9aeb6fd2feffb (by decide +kernel))
    (s 143 (k 7 11 0x51e92fcefa61b3fe9aecefab38d370dd54fcbee83a83f81fca761f741d22fa0e3ffc36db76abd6dcffb51e92fe07b39d79d9aee27a77f51faaed07a7ff6ddbe6d2faa3a072ce57ea8e9dc95b4be9afd672567fd94f52b3f74f3e63b31ea5ecafaabd38f9dee07a63b51dc0f4f71fedf3669d31e91e3fcafb6dda4ece3aff9e7b0db7fec0eccfb13f81cf9b51fd1f637257d27aab8ef3e6cffa719b76afb55ebe7e6baff957af9b40dc3f653e7fd86db6ed3b689b (by decide +kernel))
    (k 7 11 0x21fa93d3ffc5ecd7b0fd49dcbee07b17f86e9dfd57a69f81d53b96ecbee6b6f3b81eb6ea9fcbe87ec6ea9fb6f65f735b6deaa674d41b7fdaa760f45f5ff6f3d97ebfecffb17b89cafd87db6ee1fb17d96da27627b0fb236f3d6dc79b57dbe6cffaaf9473cfd6744f61f4bf4c343fd5f67bd30fc3fd2f6dbb6de9ffcf31ff4c36aff3ce9fe98e9ffe2fe95b69d92f4c318fcef25ee27b07d69fc3e31dc67627e77b51dbe6d27729b (by decide +kernel))))))
    (s 139 (s 93 (k 6 9 0x13bb03f8dd35d54e9a6b2d92764b506d5fb2da5f6dbb9ced0fe07f29a8f3e6e67a63f49c4fd41da4f4ff687da1e987d2be93b81ec7ee57b29b7cdc1ee1fa91f7efb4f4ffe538c7a818c3707b30ea47db767bb (by decide +kernel))
    (s 87 (k 7 12 0x86ecc74fff21d29d35b9aed0647f9df6276fdb59ec6ee0371bd87eba6e87a939fb729b3fed0e81fc7ee1bb1190ba4bd30d35d58d47b9aed2fe371ee3fd97ee33b358eb701b44e9dfd2b1d7d27b03f6dfa4f53b5c6e4b71fb4aec0688d2fd4aeaa634d9ee7edca6de772bd3dcf3f83ecaf5e7671f7eed2e3ddc7ee0fb13f95eb4fe8bb19bb1ecfe7edbcee536f9b (by decide +kernel))
    (k 8 14 0x13ba53a03f3bf31ecced3ba93b58ea4f5633e64edaced27a87d47cf3a3fa89b79ec975d36b1b67ca9b38eb3f5fb6a9d96fa7e44d33b34ebe67efac760323ee1f6cfd93da76dfbafdd35eccfde7683b79ebcf51f36fe6769bb4ef93ee07653d8dfb6fcf3b038d7f1ba57a6b9e7b1bb59dbcf537695d2ef98f5cb23ecc7b1fd74dc0f68368fd74da5b0fda17607acff96fc6e47d8e6e03a87b81ebf76375068ed01b58c53b81eb3fd1fab1b3edb6ed5371bd8dec0ee67b0ff3ad03d38fd06e4bae98d7ab7b58daa7683e8fd58d9f6e07b0f8d3a85b8debf687fc9647dcb7563e69da0dacfd6f645b6dd9df4df1df4975deea71a7d1fb1fd5bdac6de7729d8fcf9b4ed9fecf7af9f7fc95d30fcb7d03b11b79dc474bbef3f3ce9fe5bdaa765bf2dd7fda76e67671d4ef9ff62373fd4ecf9d4af9fed27729b4febcfd27a7ba773fee3f6d3b (by decide +kernel))))
    (s 62 (s 153 (k 8 12 0x107d44eba767770fb27ecae5dec3ece3abbf81dc46e37b0ff51ea5e5dd03b8edc4f61f46e47fca763f24f67770ff54ea5e81dba6e1fb21d81fc6e87d35b87ed5f62772fb7edb6ed03b2bd9ac71b3cea267eda6e40ecd692ec3fe3726ee1fb29f44c45f9acfdb4ed9af607edb92ba79f7eda6e4bda775cbe79d59db4ee1fa9df51ed07e27f3bda6c89d7bd41b8ddcb6d9fb0fdabc8fdb8da76d63acfd47fa76e6b725b55ec7f5136b1a4bb1b99f71db6dea3fe1fafdb67ea8ee536a9b7fda5753f33f5271e7d07af7903697b40ebdfd574674f3e95903476d03b0df97d9e753f6a3b4de93fd13a7f8ef703d69c71903671d4fda76d3ba5dd58d9fe81ebdfd635fee4bb3b8d3e85937ecfb8ee96f59f703d8efa7e7bda8edefa9dd55d9ded536f3b (by decide +kernel))
    (s 146 (k 8 13 0x27e91642ea764fde4761b33fe83af99ef6f3d5dc77d7fed068ec85b67d8e7ea36fdd9afbdf63fb35b79dbf761f3fee43a71d8fdbe6d3b6f7d4fec1fdfb1c6d3faa3b7fec3e4bec4ef236bbd5debf6cbb729b54d987693a9db5dd1dd54ec767fda8f6c3f3bf4efbe6def693d4ec45d59daa654ecafdff6ffd79d0fd49cfdb6ddc1f55fafdb2dec4fd476f9b94d9e6ccfa97a37a9f9476ffd7ccf9daef8e6d47f1fd81c97b7bdc475b72eee53af3d23c67b7fec0e7cec1ee43af3b38dbff5e740f6433e6d4769db40da3f55feafd3cd97750fae9b81e92fd3712f59f36ed1f6a9b3feb6f5efb21f79d99ecffadbf49cdbd4dda3ed3b6b1b (by decide +kernel))
    (k 8 12 0x8fec0fe1fb03a3770fd94fbf6e3fafdf7cdc6f4fff11d94db4f4c7a45f81e96ed476d3d54cb1b42ea8e30d0df7cebf6d3b71fb1cedbf50bb51babdc6ea2ec77d3bb35b8fdc7f537aa3d40dc66e3b477637703b7bdbced47b1bf87d35d7cc5bf69eaaf4f728ed1371fb4eeba75536b1b74ecaf6534d68cfa8f63b6f3b94ecaf63b71bb7bdbfed3bb1bd86fc4651da6f5474afde7ef7b95ec77d47f19d7bdacf63baa3b8ddbfee33b4df7fcfdd86d19a6b6b1d88daef52f4af63771db81db3ed47b11f8dd07f44ec47e0770dd8feba7e3b40ee2736ee5bafd93bedbd69ea06d2f703d8eeca640dc7f607e89b51dc4f493b1fb96fc6f653757d51d1bf8edaa6dff713d90ec4f6af707f7bdd776abf13f51fc7edf3741b (by decide +kernel))))
    (s 55 (k 8 13 0x8debdfe0733fdefafdd4efaa681dbf753bf1fd48daa669dbfee27b27d81d1fb55edc67bdc4f5fbebbb7cdda7553e9df4eeca6e07aa9f3dd1d93f3dede7ed3d89faeeaeeabfd7744fe0747ee57ad3f83fa7f5a7b39b89dca6d57b7193baa99233ced57a91db8da3edef6f9b79ec6e81fc7f53beb19a76a9d48fbe74efb03babdbdedff6b3d34ec0ed7726f5ef3cfd77b03b54db3ee4b71dd81fb3fe6bb2b957ef7f4ee96f53be93b4dd03b42ea6e47d1bf72fa3f66b6d3b7fdc07527a79f4afa2752727eda7703d9aec0e97c81b9ae9a74f3576e33b29b4fda76d0ba89f5bea0f50b69db8dea6e41f9fecffa69f67dbdf53ba83b3bdaa6de7733b (by decide +kernel))
    (s 146 (s 48 (k 8 14 0x1ffa69d79dbcf5efef9b4eecd7de7e69f93ec0e79d1ff79ebdedf3677b47eadf52fa8fb3ffbcf4c71eedb7691d3dfacec3faaf93b467de7e93d4bec67cff36ed1f6b78ef6b1b79ebff677b5df7ee916db7729b5dea4e59fc46e53a97f35e9c622da1f63fa45f49d8f74e324fcd76f7d4dd98ed27a879676f3d6dc97f51ebf649da1e3bdbe6cf36b1d34c85d51eadfcc73e748b06ecef68fa9f6f9d4ef91ede7aff9f33dee3fb1fd81dbe7e63735d2ac9d8d3ef9977adbf24cf9a3364db3cebcf5773e6ccb6bbd7cebdeeebf03d4dfbcf5b71eed7727658dbff4efab7f6ddca7e231df53bea3f7cd9e6c53681b (by decide +kernel))
    (k 8 13 0x20fa9fd54fc0ed3fb03f9adbcfd6fad3a93e81d9adbfeec7b0dfb4faa7de7f35d7fdabf6073cfd57b13f51dbe6e3f71fd83cb3d7fdd3f5fbf13903b33f57d1fa1f6dbb40ec4f4f36f9b94dbff5e736f4efaf3f7eeace3bcf9b48dbe75b71e6e3f6b3d87eabe6dd9e7e53693b7eea4fe53aabb89fa0f4f3a93b6ddaeed1fb139b7eb7d47d13f8fec4f653707b7cdcef60fe7bd57fc4ee9fab3d54dc6ee3bb03f6dfb4f6776a9d8ddc7ed3ba7ff69ec1fe8b729b54e9dfe0f26f553f4df8ed03b69ecefe23733b79da5f53fad3b7fdac6e1faf393badbb4fc75d34c9df58dc6f547ef3d8cec0ed2f791d81ec66e1faff9d365bd34da76d036fdd83d1bd42eb6ee1f67fd32fbcfdb7a85f8edc0ed536cfb (by decide +kernel)))
    (k 7 10 0x49ec87d77f07f9ceacfe1f685d89ed27693a89b9adc6f527b0fb94dbf6e5bb01f89d35d87dadedb7739d44d41f9cec7f637226e6b689d3ccb3d49d0ff7edca6dff6dbd8cfce65bea77513f65b34fc674efea3d4afb6e44da0697dcd6d3bb01d8dfa56e536f3b51ea8f5576b3d3ceca6de724ed772ef577abbd34dd96e93a818d3f3fd81faefd13741b97ccfb86ea4751f6b7963711b (by decide +kernel)))))))
    (s 114 (s 84 (s 62 (k 7 12 0x47f57733e86ec575eb3fed9facfd3ada2686ec56dcf69ddacec77e2b719a6fb1dfa0eb9ee1b685b8aeb6e7aebfee1ba49f67da3ee3772bd5dfbffedb11f65bb37f8bdc66d77b15d73dbd6e07b1fd73dc36d9fa8fb8aec37513685b88dacf61bf33f4aec668bdc5761bb41b88ec57d3faf5b27ecd762b719b99db9ee67b5df5dfc47e6baf5b7fdbe683d90f667ea3a67b07f5ddccf66ff1fa3bf039b7735d44f97f513f5db51eb6e8febd65ddc76dff6e9b (by decide +kernel))
    (k 8 12 0x103d5dec0fd9f6b3d7afa3e8dfa775a7f07b8de97f66f2eee3bee9b7fdaef5cf6ffd8dfc07c9bb11f5dec6e8efbfedd367fd2bec0fd6f68f92b741b43e9fe55cbba03f07d88c89f8cfa1749bef5b96dba749bef5a3b669d47ea26d07adbf35fba6d3b733dbcfca6a6fb6f5cfa8fd42cdbb26dbd6d47acff80ed07603f31f4edccf63b6dbb74da1f49b407d77b2db7aeba626fc76cffae9d41db6fd3b671b29d9ff607e9bf7cebfe69daee37dc5ee53b29d8ac71f8cd9ff687edbb7aea77663f33d58d2fb38ea77e876f5f8ed9c7577b31b5debd6e034b6dff6fbb (by decide +kernel)))
    (k 7 11 0x2574ffa85d26d9763fea76dd36bbd67fb4f5ff6e78bbb2df86cf5a5baa1b30dcceda7b0dd88fc4f4ffebbf69d07b3dda0f5b7e9b91f683d4ecdbf69cb7b99ec07d5f2bf603b41d86d9fec8b691d36c7fd4dd29f4edc0ee0bad3b74dc5eda7afff83fb4f56f6fbb (by decide +kernel)))
    (s 62 (k 7 10 0x6dea1f53719fcf71b6d0ba9fd42fc16da7727d3bc85f57d9b74cf16f503f03d29f9b6e4b69bf29e9de0bec9f61be83b6dd9fed3faf390b34ed3b737d88cdbd92db9f623a87f4dd25d3ad4df92e99688da0ede770db43eccfcbff17d41dbcf5e7b11b92dc56d77adb9ff20f64b3cee3b6a9b (by decide +kernel))
    (k 8 13 0x8dec475a7b3bf4beb4e4ddc36d5fadbb6deb4f61b72fb54ec169fed1f62b70db8ddbced77affb8fe9b7d3fb1ff82fa76e8bb4df79fc07e9fb4df79fc4699dc1763f70db81dc1753be31d9ffa6f4afe87a37733d93d019b7ef3a0bb03b4ed9fecefa7ff6dfabee67b0df88fb4ed5fad39a7a6db87ed7692d5dd32da76e2beb7d8dec9e99cdbf79c7fb57d33d40fbcfda770db22dc5ed67b1bf69d35d88cff95fb05b81da0760be9df7febff65771db67ec6f60ff03a0b701d81fb9ee1b741b8eec77657715d83fc775ff6b3b81cbbd8eccff86dccee0bb03f82eb4ee2f66fb (by decide +kernel))))))
    (s 93 (s 112 (s 81 (s 62 (s 146 (k 7 9 0x40e9b7cc30f74c324f5034a6c73729d94eb6ed6739f503649b30ebbf5036d9b33e8f6a8c759b3266cb7b2ff7aea1fc8b683d96e87f48365bb43fac6ddfa67f35cf5f46daa6d27a93d36dbff5ffad990f6e7967687d2dfa4e6dd87f50fa5f8b76a9b29e97649fa1e22ce78ef679b (by decide +kernel))
    (k 8 14 0x29fa7ff77d33da4fbfee5befbda7cd9a9fb499fff33b90dc0f69bb2ba5bb23fa6d49b7fdca6e2b17f513f35d90c99b73ea3654dbf6dffb1bf59fa0f6f3e719371b74e3f35b81dce6d07b33d73da275331eee57aeffb0ea37dcf2a6e9b68dd8dfaa7dfb711b9ceb3f607f1bb90ec6f65f4ee49d29b87daaf5dfa7bb49d13b3bebee77fa27d67b2bf3cdc46dbb70fd7fce7a7353762369dd9cfd7765b446e5bb2fb72dd1f607f0fa43af5f58ecbe9adccedbb733d97fc56e3364dd4cd0fd43fc5e7ad9ff4ffb47b77ec56dcf679da8ec3fec36e7d3cfd36cef71bd8af917683e7b9cf1d644da4f5cf266dfb675d73fbbf51b67ba23713d89ea1f68ff3389b711b8aed3f49ff23b73dbf74c3227d0faab953715d3cd9dee5f70db (by decide +kernel)))
    (s 68 (k 7 11 0x97ebd7637671f86ec46d03a77d4edb774cf6fdb86ecbf5fb3e6e23b51d8ad0db86ebf6dcf64fd31c2dd40dbf76231fed1b72dd8dfc467ecf5d8cd9df4efb2fb3bea467edc4686d916debb0dd38dd47677437e23671d2dec3f52370db7ed986e2f67bd2ff97749b19fd3bef5d99e99fe1b649b41da66e07a938bbf118f3eb7d35d94f4cf6fdd33e9fe0ddbff5df19fcff0d6dbba79f26cb7b31da4756fb47b86fadf4e3f03d7edd06cb7a798bbeb1b33ecbfdf3677b8debdf6236d9a1baf9b3fea36d036fbb (by decide +kernel))
    (k 8 12 0x11ba9bf22e9b7d53efbd3dc6df48d99f5b739f553f2df3ada66d0768dd8bf9d75531174a71e6d07641b4debdf61f26fd07b0ff89c53b92da0756fe79d40d23d55c77b41dbeedbb70dd3bfc663cec5694cf5b40e9de2bfca7493ef9d96dc6e3cd25b29da1f5033bf557e77b7dd93749ba53b4ee9d7c9fef5b4cd9df61b4663fe94ee2fe8dd29c778c3653d4cdacecafa678ff46f65bb1b8db715d94c79b92d98f65ff239ff3de3febd7d0316f4c7677a536fbb43ea5fcc7a87d3bd9e6c93ae7d7cda36cc3661d3cfa66d37671b (by decide +kernel))))
    (s 76 (s 134 (s 68 (k 7 10 0x41752718f5071f63fdd175fb47fe5faf9a67667b89ec7f4cfe3ff49cab8bb71fd24fa2e3fd2fd32daae82d956e43b2df96e937e5f72dd90fbf6e5bb03d73d9ee90ec174f7711b49ec87dfb723d89c4dd31dcbecdf637d7ec93957661b9dec8e0eede7473645b1b6e5a43f1bf91eb9fe43f0fa5f65dd22ec86dfb69db (by decide +kernel))
    (k 8 13 0xeba83f8dfc17643446dcfb79f95fd8681ea1feafb1f8f771bb36ea7614fc4f6636fdb73ec7e2ad2da4bee7d40e98e8fdcbef23a29f40ecc6dfb6a7b67ea77637ecfd7edbd6cf3a87da8d8d7637ecfd7eda76cf3a9d8eb63fb7eea4ed23b91d14da774ab3d746f649a6372dd8dfc7f65f719b26da0ee4bb1fd97d98746ff2db24e9af50f4c7cc36fdb77ea2f50f186d03a8789b66db4dd996e47b2df7eec5ee07b33b72e93fdfba9df40dbf74c771fb6dea47dcba79b31ea47c9b655d3adb97607b1990369db41dc6753ba79f29dcaf49be61a77b03f57d1bb3dea77cc33f6ccb6b3b32e987d0fa6db8fe9ff4c3679b4dd9c6e37b2f8eb40f5fbaf5b2ffc0f4a769df41eb9fcf73d7d371d6c636fdd88c53f6de9b7cf7693bbceaa7e5fa9db91ec6fdcfe6dd3dd9b753b4becdf72fd33c6bd36daaec9b67db (by decide +kernel)))
    (s 122 (k 8 14 0x65d43facfcdbed9d44d11da6d9f6dffad9f44d2db3ee9874e36899fb711d90fccfdef4c74f3487cf3b05a8f653baded1e91ebdee87671d5bda8766340f543a838ffeb3d41c87b7fdd1ed37b31f7ffc87e67731da7cfff41fa0f50f6f7b8dda87623b4db8beace8dfa76d0fafdbb2d95ee5ba9da4b21f513a83b22fc5fdfb741b87ea0f49bf11f92ec5fe3752ed0f6fdd88d47f95ec6e8fda2762fafdb88d33b90dcaf6374b7663b21b8fdc16dcf66dd82fc976437659ffb05a37f2df7fec169ded3ed3b6afd59f9c749f6b3d81c87b7edc7ee1fa4bf30c83d45c91d59da77ccbaa18db6a1d26c7db8dda5f4db5363efc46def67bb (by decide +kernel))
    (k 7 9 0x3cec47cfbe71d44d2df9aec87cdb2264ed9274ff227d13a93b3edc66e23a7df96ed3765fe89b98d9ff5b3e9bd25dc4636facf567ad9f88fcaedb3ab3f77c9bb3edc96e0b76dd32d1bd7cec3ecc3b219030f6edbf13d33fa07e4344f63fb13aa7681d1ef986df3665b44db6f6a3afba5769b937a93f30fbe74eb671b54e9d7db31f6e4b6fdb (by decide +kernel))))
    (s 126 (s 56 (k 8 12 0x243b03f59d25d92ec5fe1f52ee2fb25acbf35b87eb76db7721d43ec0e40dace87ed2f693f21a836a1d97db6ec93729f89ec4f61f4cfd07b21f95d39d89dc5edbb683d97fc5fd5fb0fb49ecef4ef713b86dbff65745fcefa75f8ad61f95d13b92dbe6c8baddd40d9ffc9fa6391ba81b33dc37567f33d9ad49f86fa06df7a41f37e96e86f976cef69db7ae91632e91761b6b3b97eb6e31da774bbe41d37f8b6c87a45b3bd986f1be63d33ea06df7a77f40c55b3adbe762fb17d94db6fdeb693d8feacfcef526cbbb49f7cdc36d23689b (by decide +kernel))
    (s 61 (k 7 13 0x92e9f7d23497627f1ff94cddf94eb663eda06df3b2bd92cd9f87ec0e7cdc16e2fab3f6cfc9752f3e6e2767dd45d25d8dd99765f45ee53edbb50d91756745f50366fd2ee996d17717d40f977517711b7cea0646d927e2fb0df6ee9063bf9f6cbb2cf517196d3b721d40ca7d7add27627b51b86dcb76a3f0fd94db76cc3667d3ef8d7503a8b8cb731b49ec0e27ea069bdc0f63f7139bb717d35fb6fc9fab38ef53f63f22ee436f5b1edbd761b37689c8bf41ec462acddd30dc5ed23663d3bcdbd7afa2eceb689b (by decide +kernel))
    (k 8 14 0x107a91f54ca9d86d997e2fb11f3bc81f6edb6f4ffa839033e6d4372dd45fabf5b32a6df7aaff50d2fb57ec7f6271dee5ba83f8bfc87e8fb49f8bfc87e836f5b3bea77cdfa77a5fa5dd8bdde6d2370db22db4f61bf2ff45ea0fd4f486dcf713d2ee986b6fe37e6365dd2eea46e1b6f9b44db77517b25d97c9bb7fe93f62766ba2badbb41d996db7af5f94fc5618f9774831dee5fa41f3bc6bb92eb66cfb6a9f3bebe74cbf31b53e9de97f9df5f3641b6efc97657e39d3bd9df61b1df5b3ae7b92d906cfb681b8fec966cfc0f5f3705f46e9bfe57ed9f95ec97d03a778b7717d59dbe6e276a1b54eb6e81ed3ed17a8bd54dbd67fdaa75173efcb7b0df6dd13b97d9f763fb05a43b49b45dacf5031bfcefb05a1bb2fb45da0edcf6fbd32cdda77b13b54fcc75ffedba27e81b46dc4f607b1ff53ed0699d13b98dc5f627376e3fb13f86dbe6d13667b (by decide +kernel))))
    (s 91 (s 68 (k 8 11 0xf5d87ecc7e0b46f643e719eb69db7cecc760b721d81f9dfe07b43f90fa2ecbbe77d38dbd6e5b747db0c5df38cfbf7dec4ed5fb21f3aec66e3fb21f94c5db99eabf5eb45ece370fb45e9df4f7721f77ecbee236ddb3bebee7aecefe0b22ed3ba81f3bc6ff22ebeece368bd73c45d67ec3fcff176ce31deec3677d7dd0fd4efbbf64368bb87ea4746b677f4eeabeec3691d73caf8a7b33f12f9e74df246cef671b97d9df4dfe8bd2efc57667126ccf721d4efc56aad9bf4efe4dd45f9de28d9df4dfea9b48dd36cf7ae7a07ae7f82dc876931df4f7713b96ec4fc9ba79d16da47cef6af9cf4bee2370db (by decide +kernel))
    (k 8 14 0x73ec67ce3e63d32f9e7cffa71b8ce99640da1ee33adbd7ad98f4e3ef9d8cc65b86da46d23af5f3cec36ccbedd91772dd8cecb7deb6a9d8cd4da4b1368ad0db32fbd74efa79f26d15a1b671b96ec976432a769b70db24eb6fccbe91f7ad9e75bb68bb7aebffdbbb0fb67ec3e86fcbf6aff47f58ec37e67645b7dd9e754f691d32e9b6ce3a43f26c67b37da1ed0766dd3bd23f99ebee7cf98edf3b03b86e9b7d0fa6df38dbe754fed9d36c53b3cda0ee1badd8f3e8bb86e9afdf7a6db38fcbf623eddb40da6ece3a57d2ef9dfcf372df24ebe622ec97473e77b7ce94ecf36ddb7cec9760b6f5a4bafba9b725d3bd199eb4b6cdb679d8ae9bfcdb66fd6ec79f40da6ee0baf5a9b1b7debaf9d8adcb6d236a1b (by decide +kernel)))
    (k 7 12 0x43e9b762ba81b24db6659e8f7c931df4c3689b6eea074fb649d8ae9e6d4372dd90cf7a1bb2fb55ebfe97d13b44dd27607aefb6ed4fb45db6761bb0dd97dc4e45eca7dbbf21b44da0f677ab3f6eec3645da26dbbaa1b3cda475b320f5bbaa1b3cd95edeba7da33af5abb713d3cd51f86dca75bb649b82ed768cd13d44fd47e1b729d6eda06e2f717d6cec17cf3a8bfa1eaafd13721b87eb7768772fb95dc17607ef79bbb0d903723b3cec6682d3fd8fc89f86dc4ed4f6f5d95ebd63cdca7e332075b3725b (by decide +kernel))))))
    (s 110 (s 124 (s 81 (k 6 9 0x22765fb03a0f2df65f3beccf739d77ea57d276b78f36abd44fa76e47b07d5bfa6edb7aab907e9b8a7725b49ea1ea3fa4f5573bee1f51f4cf39649ea76e8bb0da234b6e5f6fbb (by decide +kernel))
    (s 91 (k 8 13 0x29fb33f7dfc8f60f70f8ffa61f45d33f83fc8761f72dd69ec46e1bb11a8f6fbbb8dc4765fefbf45e987d2bf07b3bea2f51372fda0fd46e83a89f8fdc7f6bff39d44d2fb99dc4ed5772dd3ff9de30fa2e99fc9755fb21b7ddc1fe67afdd54dc3ece3b2fd33fd0e9cdc9689dca6e87b23f87fa274dff41f92d13babe9fe94cfbb43d9ff507aafba3fca7687739d92d2dda5d43a0fe7ffa3dbeeda7b5ffa3eabecffb4bf8fdd3f4fff63d31d986e43aaff7ddc3e91d9c76533f638ebf650dd57643f3ff88da3760fa8bb40ea86e73b21f9cec76d136d9b9ced2fe73b63ac7b39fcbda26e3f713b69eac76cb1ffe7f72fa3f567e7fb2fa8b743d37e98fe43a83b7edbbee23a71f4ed0fb41ec4752b22fc9771fd55dc4ee67717b (by decide +kernel))
    (s 126 (s 56 (k 7 10 0xdbd55c9df6dea8768f71f8eb729a53b33907b1ff81dc87d5fa819274ce8fd13b94eaa74ff226c8b717b3fed9761fb61b9dfca649d9df63f4bf60f6abb90ec1fcefb13b50fc96e3fa77d4ada4f4c72774b713f557677b44d97752b286e2f661b34ea6f49ff17f2edc3e8ceccf62f725d9cec7ee2ff03b90dc5f4ef24e87c87ba3ea8768ff25b44ecaf6a3741b4eea4fe2fe4bd55dccee2766fb (by decide +kernel))
    (k 7 10 0x113d83d13d8fdaae8fea1ee77f33d30fc1fe4ba93d99dc4ee5f73bd89fc4f65f6dbb43ecaf627713db7fcbed13b13fa1ece7e0771fba5ed8f68bf2ffa5d2bb94dd6763fe93d77dc7f6c7f2da4371fd49fd176871bee27741da0ea26d13b85bb1ecb6a2dcbee67717b55ec4fe27a879b744f68f41ea0da475b753ed17681d37ea47ccfa81b41dc4f543725b87ec0e53dca7643e95a8fb2fda1dc1ed0fb43d49d2fb95da57673b1ff90dc0ee73aa1d92da0f657a89b24fc66a3dd97673e89f8fdc4ee2f67bb (by decide +kernel)))
    (k 8 12 0x121d95fd07657f25d91fd3ee2f40ed17b17a1f725d69d3bfa0d43a43f3bd55d41f8bd39b89dca7633b358bf4eec97a5ff4afaaec8fb19f55c9bd4de9decc3725b90ecbe94f97f4ff4a643dcff643f2fd99daaedf764fd8fe93f65f683b41eabed5faabba5ec67d5347f55f18ecf3f5df57eaa75a7a95b3fdd1ed27683d69ec0e49c7fb94c63d49ea56cc3f1fb43dc5ecefa61f41d2dd69eb66e3f2be69ec87e271e7627286da7a95b3fd98f50320751367ff8ce9deca7719d2dfa075a76ab91ba63f3bca1b30dc5ed57b21d3fec4ee2f6abd8bca1b44ea46a0fb4f4fff17b4ada2ecf7707b (by decide +kernel)))))
    (s 109 (s 126 (k 8 13 0x2a7503a89f3ddcaf633f3991b72dd99ca7d99ca9d96dd96eb3749da7fa07cd3e9dd96d2ba9f2a6d27b33fa3ebd7667721bb2ece6d13741b99eabf513e45b80ec6f69f721d96d33b3edc5f54f74fd8bfd66e67b1bf44e9f7cfba89a67713b90ed3e95d17ba0dcbee9fb33a03aaff9bdc87e07f41d44fd47d2fb33b9bec0ee37739d50f9a7cd3a3dda0dd1fe97b33f34fd076672decf7526cd7b0da574e6d13671d4efa37513701953717b35ec07d13b51b44ea77e374cee1f735b57edb7677597edbb33da0d19a874eed136b3da5fbd75431de41da5ea7dc6ee4baa9f38fa4f56fb49f99d8df687669ba1ea27d031eee43b43da7dcaea0dcb7633b33ba1d2fb8bda2f527b25b9dea7657c93d45dadf4eff19d9ddcceee3b57a8bf25ba9dc9753bb1ba2f653d5bc93d3dda2eecb69dd99fcbee1f729b (by decide +kernel))
    (s 81 (k 7 10 0x87eca7e37b0ffb0dd174f3e9d93ba89f81dce6cf3b1fd87dc0f61f20ee4b71bda0fbdfe6bb25f8ffa276333ded13a93a5fa77b77dc36ccfb33d8fed06e4771dda7ea26a8ea2626d9dea0dc6ee77aa9d9adc6763b725b81d9e753b46e97e9df637733b3be9df63f74fd94fd56e43496e1f67db (by decide +kernel))
    (k 8 13 0x94ec3fd4324fddfb35a3320ee3fa89d8cd1ff86d98f513f35f81da9ee8bb35a3ff45d99d13b8fec4e3cea7677dc36d63a67d8dd41b3ffd075631ffce320f50f2a6e6b703b91ec77527b5ff77fc6694dc96cffa97a6770fb3edccf63340699ec6e3dd0fb8de94fd27a7bb87fca6d23a89d48c63f3eea0e54d9fe81dcd6d176a7d45eccfe27743d1bd45f8dea0fe274ff64767fb3cea87cefb358a7226e3b4be90dcbf65fb3bb8fd33b8bdc07cf3a7ff41f9ff4efeaf913677d99fa27ca7717f3be9e7d5fa7791368bb44ec7fd4f70db92ece7603f5bd30dcce8bdc4f4d3b33f89c89b9dec87cd3e5dd3cc77b41da2ee1f6b7b (by decide +kernel))))
    (s 103 (s 81 (k 7 13 0x137a89d40dc1f60719fe374776231e6d2b703d87cb3b40e9ff653a65f40daced03a7f937e838a7725b4aeaa686eb96b3f93ee3fa93a1bf41d72d98ee4bb2bb80ebdee4bb0fb92ea1ecdc8df99ec6e9cd2596368dd9aca9a83703b33ed3fe37f018e3b338b7aa9b83dc3e94da2748b2cf5032c6e1faefa5f711b31e9864ad03f7bece7607741b81ec3e99dacf553496e3b67db (by decide +kernel))
    (s 91 (k 8 12 0xb1ec5fe1f2075174bf623f07a43f41d90fd8ee1f18ee87645d3cfcbfd2ba7ff45c65d3cdc5eccfb21d44fa2ee43a79bb1dc47517507673e818f3a8bb8bdc5f5df743b41de0f63bb2dd8bdc3e90d9975f7f2fb8bee0e83ea57d17b4f93771dd58c69913721ba1dc6ecefa7ff87ebef64368bb72ea86e2fa81f90ea2ed37695d86ec5e74cfbd90dc875f7e77f4ad9fee23b2192b22ed13ab1d4ad11f40da57623b17d34da06cf364fd34fa2ed37663b3cebbfcffa798ef679d40d9df623efbf4ae9ffccba79b8bd916df7a7f8df70fd74fa276531a7db3486d17683b99d9ff673257cefaaff9cea57cff683b4deb97ec7b41f4decced2b6338c3725d4aeac74c7695d37c83b8bdc3ed13b11d90ec5ed03649d3ff9a7623a63f44d986ccba79b86d21d8dd17b4ad9df5132a6df7723b (by decide +kernel))
    (s 116 (k 7 11 0x21bab3d54d0fb8dec3686ebdee87aa9a47f2bd59fc3699dc3ecdf70dd31ec8fe53a71a47f41baeecd672fc47e534cee0f6a9d54ec3699dc3ee87b3bd99dc6fe1b44677d9f6e3fb1bf80c53d87dccf683487e0f71bd29eccf60f669b99ec1fe83711b54ec3fe87f33d87fc6ee3b68bb (by decide +kernel))
    (k 8 12 0x50761ba81a73a95ba0eaa6df7681d3cd1fd97daa768367db4aea27683f21bacecafe5f711b87ebefe6724f5f7f21b99ec3f65ff8db90d35953729ba1ea0f66ba6bba0dc87d37a37d33d33f90c7f927695b40ea0fe67f2fb8bdcbf637f2fd99fc87e0f733d90fc6e7ddca7513b41b94e997d1be69d7ded3fd5374fd40d9a7513741b4ada57527e89d41dcbee2f72fd3bec6640da074d3f2f913711ba6ed4fd13a89d35dd06e77b1fa5f675d97ecd6e73aa9a07a67d49da26e83695b49eaa7d5fe9dd90fccee2fb2ff8fec0690dc6ee5371bd44fd07e43f0fd8bfbbe97dc46ce36fdb (by decide +kernel)))))
    (k 8 13 0xa1ec5fd4f46fdf73ef4f3e83b90ecce8bfc1fdcb655d3cc83d89d17fa0ebeed13713d46d9e74c34cfe0fee5b22ecbe7dc89f37e93f62fefb83f689f3cdc36cef713da0fbf7e53afbb72d13d46fa0f50f629d97ec8699dd0f6a743f6477338f369bb89ec87637ed38d766bd43d8f74ab34f643653d9fd13b3fdc4f5f719ed13717b3aec67cffa679fb226c93e7fd44f956cdfa9bf3af9e6e1b681b89ed27683f07b90f9a7507a7ff3cc89b97e9a7563663f58e90e11d6db34ec4f513741b30dc5ed63a9bd30e9a7cef729b77ed4f667757b51e9fe44f9ff667741b7ddc3f4ffb439f77338c7f0dd3cec868bdc8ed4f695b4ae9e7c83a69f20ea06db3b29da4db6761bb89b20dca752b679b41ea0f61f6fb9a741f667689b90dccf5d3681d3fe9e6d2b4cf5f750f60f6efaa7aabd55ed0ea0dd4e34dd8f4f7717b99ecb633d5df86da26e2768bb (by decide +kernel)))))
    (s 108 (s 130 (s 146 (s 145 (k 5 8 0x4cea8756f6a3d58f9f6d63b49fb1ed46e07eb1d59dd36da7b2bab7b499f3699d89cb3b96dce759fab3b7cd1db (by decide +kernel))
    (k 8 12 0x44760f1efdf3a99b3eecb651d9ffe27b07f3dfb9f5336d3b83ec0e4cecaec9fa999f36fdb81ea0fcffa77d41da86d6f6a7d9deb4fd57266d4741f6274ae45d9bf60fae7b59dbf7533ab79436f9b36eb4f643717d3eecb67ed2bb4adbf752bf218cbe4dd34dcaf61fee7f67c6db59dbf7497afdd5bc77b36dd5f5fbe95b7cde46c8f74dd74ecafe8771fd96ea57ec3699f74cd3b7cec4fd2bab392ba7d8c372fd3bdcaedf3a99a0f6fdb45ec0f4ef286d6f6d3d83c7bda3d2bb95ea57d5772ddb0ebf7d436f9b50eadeef772bdb0fa57d33ee99a7ea1d5bdd5f66f50e30ea86a4dbf6f2365db74eba7543a99b89ed47ccf713d45d9fed3726f5eb40fe272deea3a9b9a71f6e77b6fd8bfd1e57fc3e89dbf6d9fad3d7ec95f8bdb4f69333f52b6fdd36dacee57b3ba0fef9b96dbf756fa6df81fbd6e37b0fd81da6ee3b739b (by decide +kernel)))
    (s 139 (k 7 13 0x54751bf6fd9cfa07e07af9b30e97640e9f6cf76fdb89ec1e5bda37517f39a0faabd73d2bb7cc81a37b2bf83c5df9aece6cc36e7da0f90f63f3e6d13677d83cf992320644c7bb7edc1f51bf2dd8dcfdb3fec1fcef1f6d47695b51ed3765bf4391b41ee9ba6da3bb039176b7b7adc8f69be8df3fea66d03a8df46e9fe9dda8ee27a8196f701b (by decide +kernel))
    (k 8 12 0x19f5fbe49d8feca74f76fdb4add27d6faf5b3dede67ad37a57b0fa272cee23b298f7ab7a3f703b74dcb75674af5d3ef5a076f988fb13d9cd9b7e23b79a6f2ce94ec0edd3695d55cb79eb75db4cda6756743f5334afdf36b7d7afc474f7e99a57723d8fdc0ed6fb2bd7fe99ed6f526d17af5b44ec7fe07ee9baedbf74f7ef5d4cdcafd2ba99f5bd21b7eebe6e6fb2b9fff1fa07779b53da8f4c3b13dbdda9f5136fdba1eb4e3bebf6e53b1f913b6dba6c7df8debf6e0771dd59dba6d6fab7d3bdb3f56772bd83fd0f6bbf2bf87da56d33a89f83fce690dbd6e93b35a03741b (by decide +kernel))))
    (s 142 (s 124 (k 6 8 0x133aa3d43ec87517699b97dc8756fea3a736abd2dcb38cba87b7edc4f69fb2fb2de9df4db486d6ff13d7edcc6d63ab3a4b6a1b (by decide +kernel))
    (s 127 (k 8 12 0x95ea9f4c346fe63721f8cec4ee67b31a5f3a699ecbe44ea8ed13b2f9d3576c8b69bd51fcbe9adc6f547b33b2eeba751372bb90dc474f7e8dd5bdc47663b01a5f71393374fd9ffc6e74d9b6ddf67dd50d65957b1bf99d4fb8deccf603719913719d81dd3756fefda37b01b8bda06e9bb1bd67dccfe03b33f97da275d3b1988b713b43ebf7627717b81d2fd8deade67dcd765f4af63726fdd3669d7afa267ae9b6d6f753b95ec4fe23721b45dc674eba99fa7fc6fdd31067adc07533efd933b23f74d996cdfb1bf80fba74cb699f4ddbf7627afdf33f9beebba5df37ec4fdfb667f89e9d7627efdb2ecb7b45da26d47afdf67ea1e8bca3f8cdbd7637e99f80d9ff637e5d99fa639fb19ed473a6cfb6a9b (by decide +kernel))
    (k 8 11 0x121d77eaa7607466d13725d8fcb3d51d1bf80fba765f47fd13b2f917a9b9133a6e376fdb77dcdf64b2a7e83b21b44ec5fe67b37f54dadee4ba9bf59faa64cdc3eccfa6ff41fac7d43b1bd9afa26e436b7f80ea2f647b1bb90da66d13b35f54ec7ed67a79b8dca3b81db3ee67b25d8ddcdf55346fe6b677d3eed0e92ea4ed534bee5767bd51ca3d3efa8692dc5ed6fa89d98fc964cdacf4efb1fa67eefb90ce9b87dadf663f21f4dea8ee076e9d9ffa8f5d3f35b99fcbf6a33f7e2f721d51d03b92ea6fd67f3fd74f9f7d47a99b54dc8ee036e7b (by decide +kernel))))
    (s 126 (s 124 (k 7 11 0x4bf63ff13a73b17f51da2f547246e2fa7bf53ec5e9cda06e07a99d87da6767344ee63699d3dd17d3dea8e83dd2fe2711ed0fa918d322e83ea5e51c61b89ecafe0f266cbb73bd8bd4bf83fd1f63ff13b9cdc96da7a7ff53c8ba2faa3b53e9af50fe8df30d99ee07a87d97d0fb32eace45fcbf54f6ffda2fd1ea0dd17667713b98da26cefa5ba4bf17d2eece697d9b754f1eee3fb17d83d25b4cda56ecbb17f8acb3d98da074cfa6db4ac6fd33f96ed2bb17f59dc96e276a1b (by decide +kernel))
    (s 127 (k 7 11 0x4d748bf1bf98ec6632fc675d31f6e5f733d40ca3b89c81d40ea8ed13b19f89dc5ee37a67d8dc81f41eadfed322ec6b71fd8dd53b8dea07d47731da0fc4ee07699d51fbd7dd32675d3a8bb4ddc4f4cfe6ff9aed0698ec46a0fc4eccbb2fb45da26d0fb4ff51fa1f65328fdeb6e98fb6a9b89eb3f62f749f9cd15a37b1bd81dc3f6374aee6372bda4fc7f5eb749d8bfe46cbbf15d8dec5ee5753edebb39b94dc469cee17e57b1bb4dec7fe2fb17daddcaee93717d8dcf5b8dea9e87ec6e4cdcc6e6b695b (by decide +kernel))
    (k 8 14 0x227b2fa33a7dfacd25d8dd41b54ec7fec7b37a37735b8ced77e4b4d7667719d88d2bba0ecce8ddccf64ba5db8bdd074cbe89f99e9f6d5372fb80ec668bfc6f6b3f03b32f99f6334968bfd37637b41b74fc0ecfb687b77ecef6234d659ed46e3f6b3d77d2db2eed17cefb51b3ffc0edd3a7d907b31d77da26e376a3b8bec5f677f49b8becb6e3fb4ff97d31b8decae8becae8decae0bdd2eddfb1bf87c9bba0dc4697ea8e8de99750fb4fb44c67b3dc8bb53d2bd51ec0e80dd6f69ff25b8bdcd6d2b6e7b45ea0eb1fc5fe5f3bf4cfb41f41fa57e2f699b94ebef61f4d6e33aefb7ae99fd47f35d8ffcb763f4d67ada56e2f733b97ea8fe2352f4df2cfe9b4a6ddfe95d51eba7667711913735b3eea2651fa6766fb4ff44ca3b4adc5ee37665d3ed17d8decd6e3f59e2eed67d2721e8fea0ed33695b9aec5fe3f4d763f176e3728ee076cfb (by decide +kernel))))
    (s 138 (k 8 11 0x37ec3f60f22ee1fb25f97ea2ee23b5db36dc8f553eef8fb725d97ec3fe0f22ee77b07a1fb07a9b66dba2ea1f5174cfd53f4db54ecae83fc46cfb6e7b44eaa626ec075ff226d17711d74fbd67cea86e0faf59dfaa1ba6d9b6cefa89f50c5df7cec96e234b6debaf5d44dc074bbea9d7cc87b89c4db54ea2e7ced7624d996d1b6b7b8deb4fd6741fdf343f60f4b764bef9b3bdbff62f3e669ebfe8bfc1ed1b6a7d3ec7dd92dc46cf76f9d96fcb764b46f5ffef5b46ec07e5baa9d40c8db44d94ee2f717d88c8dda6ceff44ea3752b717b8ddbe67ddcaf4ffb17b83fc8762f4ef6eb2574f372da036e7b99e98fd53f49d2efc6fe233bed53aefd8ddc468bdbfecfb6a3b (by decide +kernel))
    (k 7 9 0xa0ecafe0fe99d96fa6fe1f2ced47ab7a076a3d5bd03f4dea3760774dd95dc8683dca6d2bb078fff03da1ea3683da8ed1bb03f5bdc5ed17b19f74fba74fb735d83d39d9ceadee0f5b6d1b699d4cec87d17695d4cd29b44ec8e9afc6ee734b6ddfaa98dbb19f54ce9b41ea67d0fa7db54fa8ee9b6ffb (by decide +kernel))))))
    (s 88 (s 116 (s 62 (k 8 12 0x1974b72274ffe7fd21eb4e2dda6ecbb6cfd3ffb9f537653baeeb9fe23a87f7ffd77deb6f7d6dd11d7acffb8eda8f5cfe89d43ce7f99dc968ad99ed0fa959dfb15b54ec8fdffedba3b695d44cf5a1faff92b3be4aeb6ee3b741b54ec66aefa8f5ffb13f33dc76ccfaa3a2b733b1ed9df63317f5df6efd67fbfe6dc53b3be93e77f9eec83a81f2dfaa7ccf69db29ea8e69e94e51ce7b9de94e4eea8edcfedba1b6dbd7fd1db6debff63b70d9ffb1df6dec36ccf71bd4ed1da23acff86da8ee6772bd8cc9ba57b1990feffd4dd90ee271de41eb9f5ff26ed2714ee07a9bf54c93d94ec7620dbbf5370c6ccb62dd2dfa1fe3320ed4772bd77ebfedb71eee4b66db (by decide +kernel))
    (k 8 12 0x2de9ef4cb67fd49fa86d3bb03d1bca18db719953af5b41dadf4c7a97b40fa775dfee7d7fd03b41dc374bb39f607f4df50eacecdb67fb4ddc0f61beefd86facf647b0db87db3edebae7b7aebbf637e9bd36e9fed07a938bb675d50c67b72dc76dff71bd7ffcae89ecd659da074f7eefb26ebffdcb71df4de9d7c9ba67f3fd5dd73f93759f6a9b44dc36d07aa9d32da76e8366dd77ec0e8cdbd62eebdf6371b6cdbb03b50d9775ffef7d2ed4df1aea76ddf69dd81dc1748f1b7c6b2774cb70db4dd9a74bbf1bd26c67d3dc65b36d9df50743f46be81b4edacee4b66fb (by decide +kernel)))
    (k 7 10 0x11ba83f7afc0f643b07b7acf5d7ccfbb4ada6f603a6fb41ec1fe5b3d680d17b7febeed4364dd22c83f7afc4749323760374dd88ede6c9bb51f9cdc36e77a499dfb39a1b645b44dbd750fa89b7ccfbb51d927513f2dd7ad4dd80da86cefa8d8c3739d40fbd650ca1d5bd9bee2fe7bb (by decide +kernel)))
    (s 81 (k 7 10 0x253a79f86ea0ece3f07d7ad1d8bbb01a1b695b3fea6fddfae7d67dcef63faf9b3bdb9f4ff689b38ea367af9ff623a7ff8cda26c8b683d80ec37d2b699b8bdc1f65bb2fb97e96fe0fa8992768dd8dfbd6dff6fbb46e937e07a8dd8cdcb7653f01b34dc5f667f2fd46d23b81c5bb8dec07defe5fd8dfc0edb7715d94c63daefc46e0fb119eb741d94ec6ecd3a5ba5bf2fb80dd074bfa75fa5f96fe3b6e9b7fdc0761b207e2bb3bf3ad1bb2de9374bb46ed0f64dd8df99fcbb3d76031a6cff6779cf67db (by decide +kernel))
    (k 8 13 0x97ec4e2ee916df3afbb3ced2f68739ee03affb43ebffd07f35b26ea1fe2367db49ec6e88cf7a47a8bd99fcbee0f67dd81fb6ed3bb11d7ac89f2fc89d26fbd63adc76ce3a83adba9bba0dbd7527477d13a4df2eda2ed13b5df88f99f4b7e89d88dccf6373d6e3b67db7fdba6dd3a8d9f7a6f90f649d24eccee1ba5d85bf1f8ff729d7cfbeed2b6b7b94ec368cc83d27d9f7cfba83d38fa0f52b67d86f745b38ea77d2bb1db34e9f6e3ba55b4ae9a74fb64fb86e9a63ef926d07a83d38dbd761b1d7d07256c9fa678d31f6c6f733b74e9c750771dd86c95b7aeb9e57d13d34d9f6cff699b (by decide +kernel)))))))
    (s 103 (s 88 (s 81 (s 62 (s 112 (k 6 7 0x139d7bec96e4ba9da57717d86fc3e54ec96db768dd2dd25f54eb76d3faa99cfe5fd3cfa16e1b71bb86ea1761bf07b3ceb77e73703b (by decide +kernel))
    (k 8 13 0x5bd20d15a07b2f9eb703d22cb3d2dec0ee0b526d07a5b90365bd54dc96e3baa9faeea3692c5bd7bec47d03733b86dc07623aefb46cefd82fc36a0da3f66fe8da77a27903f0dd9debd6e3327ed07717b75dc375efb15faef92f4dbaa9a2b71db36ebbf53b70db32dc5747be81f54c8db46ea6e8bfc5f62b47654d96ee3765bd7fd0f95fa5fb92ec8f61f715b8eecce7ad9ff5eba83b2dd1fd36da0f50b70db6ddba6e07b39f81ec8f637711b86eba7e07a9fa736b3d4fd11b91ed2fdb752f657767b8ce977607ea9b9ced77e1b77db19d98f4eb69bd40ea36e57b1bd2efc0eccfea9b9ddd875b3b39b8deba6e37b03a23741b7aeb6687ec1f61b74db77ec7e74db6753f4e6d3fb11b99dc0f68ba39a33e81d6cd986cffb03f6cfc375d365bd40fc66d3b6d9d46e9fe81d99f6bb4b62ddaa6e4b6ddb (by decide +kernel)))
    (k 8 14 0x2df4ff447ccbef5d3cea063fcddb4dda075bbe8fb35eb77e07a29a33e87d6cd996c37a97d1adc67d03eddf47db6f5ebe43da1c81f6eda6edffa8dd35db6753be8190f196e07addd40dc0f55369fa37effd40ed3fe076dbb47dbff64f40e6dfa0ee47affd6ddacf603aefb8dda6eca7725b47ea6e47ebaf507681d46c81d41d936deb71bd46f9ff53768dd40ea37cb7136d1f681d36cebf41dba6e3bb19f40eb9f4ffe9bb3aea0647da0e74d996ec3aafa6fb5df42d0df8ed1bb2de96f637e85b86fb86e1bb03a1bb3bd80dc6edcb689b40e997cd7a81f42ce9f86d97f50ba6bb7adb975b33d7e1bb0f9b7f0fd4eea7fcffe57d46dceee1beebb74da0ee33af5f4eea174cfa9d9d7681d32e9fee3770db74da3ee5bae58d7a7990b2bf50bee9b77ec6fdcb70db44d916d1ba8ff26c658c3717b (by decide +kernel)))
    (s 65 (k 7 11 0x24753b27752f36ed5fb2fa2fe81d8bfa5e6dea9eccf69dd57c978a76ebb53eb6e7dc91f24ea463bc8195f6b7b5be96fcd749763bab7f7adb67e07697d74fb6ed3faf5f44ce9f75db675f7685b81ea5fe07af5f8cc7fd77d11b4bfbeee4fb179d3eebb47dc3760716fd3736e48eb6f633e9b92f6af94f703d42caf93fab3937276cfb697d86eabedf76f3b (by decide +kernel))
    (s 77 (k 7 11 0x4b74ffe49d92c7fdb6fd0e7dda5ee1bb019dfa9db2deb9e3eec966cdc975eb276cff6efd53cf392f67fd8debae37d9975ef1ffdd7b15d8dd96ecfb6978d3a6ff4ed976dd364dd37fbee75cb7b75e96e75ea76cb7ad9a2fa65f29ec076ffef3f2dd9f6e43a9da4be65f99ecff6673cecb76fbb54d9fecc7adbf6cd33f30fccf4c7e6fb91e9dfdbba81b8dea07ca772fd9fc77f9fec6e40dbced53a5bf2ad65f96ec37dbbe61b31dbeed2f68fb (by decide +kernel))
    (k 8 13 0x12ba859d325764b685d3eda4764bae9d30c95b4aeba63edabecff6ebd81ebee3ffaa6d1f70dd81d25f47fbcf5f76f5d81d19d34f9d6d1fea7b4bda9f4ffafbd44da275536b7b8dea3ed2fae9b91fa5f64be8ff81da7f553efbd81ea1653da5ede766bb33ea9fcbba87d3bc67b8dec97d0ff1bd8bfc6f4df6e9b6eea1f4a767da4bef3b3fdc9760bf25d7add2762be45f92e9b6cfb6e9d92cf5a3b685b6cd99752badd9d3b0df44f94ee2f689d6ceba6e1ba89f42d9bee4ba858fb685d3ff99e37f9f643dc0f64ba5ba3768dd92fa163ed94f50b207cb7e6fb3bdaa6defa79d32c67b81e99f64be81f6efc3ed6ff25d79dc5f637a6fb74d96ecefe81d6efbcf5d3196dbba5bd2fdb776334375b33a6ccb685d6decae93c65d91f96e8ddba6ca7717b37c85d3ed9fed3b6b3b (by decide +kernel)))))
    (s 91 (s 112 (s 151 (k 6 9 0xafd83fd3753b4cf62b436e1f6a3d9bd25a1b45fd17a89f44ea16d3bb25d91fabecef6a1a1f6dbb87eccf64736ed5fa85a1fe89f87ea6ed4771bb99ec37e1bb33f4eda2fe2fb23d86da0fd5f6fbb (by decide +kernel))
    (s 160 (k 8 11 0x4dd87ec0e51ec1ece3b39b7afa76e07af5f44fbd76e3e95b7eda0f547e85d51fc8f643f0593b689b51e877d13a9db3cdacf567aaba436a395370db51ebffdf7b0db8dea8fe0f6ddb26e9c76733d7d3b665d32ec5654fa56cc3b27dc6ec6ee636f59136fdb8dea7760bb1bf44daa69adaa7547a1db4dea6763769db91dc36e43aff95fafbf91fc36e43aa395faa9b83db76c676fbd81caff98ebd67aec0fd073eee47aabb98ebd681facee9770dd6ec89f6eea27d076fbf99e98f6376ddd86d23b55dc86d13a83957e95d83fc37643addb44dc6ee1baf5a076a3b87eaafc9ba83b4ee996d33f0dd3cda5755371bd7aec5edfbf17da4ec5fe3778df86da26db7645b (by decide +kernel))
    (k 8 11 0x12ba8bf99fc9687fb6f667f25d3ffa57643e8bb59dc9752bb71d44da2ee77b0f9336a3b8dda2f5b746f513a9591773fd53dd76e33afda77b0db99dc0ecf3a9df7ddc7f517f33f92d0ffb9ea8fe0ff0dd92cabf87dc8ed47a9ba4b1e7547e99b83eaae51ec3ed1771bb4ae9e7e1fb5df99c83b45fc0edb7a8bf55ea2e57dbeee07b1b957b039fba79d86da56ecf6abd44ea8fd6746ecafa95d33da0fd17f03b81ea0e7ddd2ed5fb0dd41ebd6e0768bf44ea0fd2b377607a95b8dda8ee6bafbf83ec3e91daaee4371bda1c89d54dd27e1fb39b8cd19d7dfccf61f68bd41d03b9ddbef61be83d81dc3e91db6ec8b753b (by decide +kernel))))
    (s 108 (s 129 (k 7 10 0x2474eff17d3fda77643e87a77677d44d1df82d1bb9de96fd0765dd90ec06ccbb1df53d1dd8ee9a7cbbe65b90d907673f05b7adbbf6033d62efc77e43f0591368bb2eea2fd17b1df8cd997ddfa8bfa5fc8e44da674a7a81b2ee87fcd3a89913af58936798ff73bd8bfbce7eea276b771fb33da2ed076a3b (by decide +kernel))
    (k 8 11 0x57ea767afc3fd533be82ea8fe0ff33d55fd2f4ff741d90ecc7e4b476cb770fb59dbbf60b3bf543e89a43663f87ec8f63b21ee97f1dd90dc7760b6b3b32ec1e6eec87c63b239df69bb45eaa682ec1ee9fb21f80fc77e2faabd9bd2fb8bed2edfb6efb44da8ee3774bda9d33f83f9974bbf15b34fc6f63b74bd8dfbf7e43b11f8ac69baeea874c3496e4346f64bf1bd45dcfee3b6b3b8dea8e94ec6fe3ba8fb7eec076231be8eda26d176a9b79dc07637e89d53d43f87dbd754728f66722ee2f6a3d90e98f63b685f51d23b80fbbee1fae9d80da27d536ebb (by decide +kernel)))
    (s 110 (s 81 (k 7 11 0x223a79f88ea06e1fb0fd35ea6ee3bafff77cabb6dd23b8eebcee33a959b7a89b3cea17d0ba87b4ddc6ed336dbd40fc674c3657d40fa164cdc674c3e81f4cc9bb88ea164cfa0ee4b6afd94d1da1ff35d42ea063cc8db8ecf3b2de997d2b2674f326ed5fa57d42da26e3768bb (by decide +kernel))
    (k 8 14 0x1d7667f0df8fe9de3ce9dfe9b70fb31e9e756771bb59eaae37e96fcefeb3f87dc6f52b4b7e5bab3b3fda3f4efb21da1fa3ed67406de7a8f9671975b7eb3a0fa95b34fcb6e37a95a3f6fbd59cffda5fc8679d9dee536f3d42f9de44da2ed53721d7ecb3f29e9be3bf99e59fc3ee1fb2d88bf17f6dfb6f4df46ecff6e9d9de9069bebf6e2ff0f8a7edbb99face3bec37677a4fb90fba634da3679da2ed3b653d22fa5631c79d2bea26d2ba63b3bdd075f7487e47efbd37daaecffb219e7e6fd7dcf3f44da2ecf3a8bf79fc5f4abe45f44f9e64af9af4efa79b45dbeed076afb (by decide +kernel)))
    (k 4 5 0x3beba7cdfa71b6dea3ee1baabd3bdaaf4dfe8ba0f695b (by decide +kernel)))))
    (s 112 (s 81 (k 8 13 0x1efaff907a5b95fb25d7ad917e836f5d57c8db8bdbf75ebf17f83ed2fe2fe6bb86ec669afb9fe2fb39d2ddbd7d1356ee67b19a83a4bf7efbd7e3345ee9768bb7aece75ebf21f9cebd68cdd2eee3a83f4fd19d86ce7b9ad9e75ebf33d88d19b6edceee076ffda0ea2e81da3760ff4bb7bea5764baaf91b707b23dc575efeffa6f707d92d17d4fdd2760ff25a8365bb95dc1f5b3b07f92c57b99e9ff55f45ee0feafd54d25b46dccf6533d7e1b41fe2ba95a4b741b93e96f4fba83b35d35f9ddc1f697757d43fa6edcf723b92e95fe8311e45eb6686eb7657d9e6e2fa8ba5bb3bf45e8cee4740ed1b671d44c7dd44d41b2feabe46d98751327ecb771bb (by decide +kernel))
    (k 8 11 0xa0ecc75cfe79d44d31d54dd2edebb21fa0ea56e77703ba9e9df6074974dfad9f57c95b83dd06e37717d3bfc6fd13b31f86d03b8decef63740ed5f731d9dfa77dfba95f24d4bd95fa5761bb49b8ddc5ee4b2bee0f671b57ecaf697e8bb91ec1e7bdc97517f07f91d07da5d219ffaf7b8ddd2f697a8bb83eceed5fb11d92eceec9f68bd83fbdeb6da468ddd96caf70dd98d1bf81fbf755fb21a1b707b90ed0fe4b3d75eff03a0f725d7beb76d13b21f86dc6ecaf717d7efabf553256e1ba79b22dd06e0fb2bf88ec1e45dc675fb21f677b21b86dc0edcf699b (by decide +kernel)))
    (s 108 (s 121 (k 8 12 0x1ff547a7fd4fdc57e9371dd81fc466edbdf5bbaddd95da7f653f49b51dc66e07afddbbdb9fe07b05a2b1a6e23b3bd8fc83b95ecdee3b695d4dd15f8febf6dcff05d8ac69b41ecde8edd76d1769bd34fb9f5fb703d88d5da3b699b42e9afe07eafd33d1bb7eea2ed4f71bd7efa6f62b4d75fb6e7b88ea57643597e2b743d93ca3d4ddc16cd36ddd3fea86ca7e7fd35fa6e3eda7ecfba619434467ed2bda1fbf64dc31b8cee1650ec9f5d374ff4dd3fb7bea2fd3b4aecdb711d32ec0ee23b2bb54d9b749be658c33a7533703d50dcd6e3b725b (by decide +kernel))
    (s 141 (k 8 14 0x92ecd6a7ea9ea0dc0fe4bb0fb4ceca6e87b35a1ff03a2f70fd88da6754752fdd3507dd3b4ff92fba76cbf35b2bda7e45ea4640d079d3e6fd83fa475d3f65da5d916ea76a3da5fd276cbee9ba0da7e94dd676236fdb8bed0753f4a7e83a9fa2f6fdba0ea7e7efd0e8bfc1ee2b725d7bd25d74cfdd2dc8bf51dba74fbaa3b19dd06e4ba859d31a6e4ba85d3eda9e4fdc16e4ba65d4cc799133a6e83a9ba03725d82d119ef725da7ed2fe77731da7ec96e47703b8becce74ecdedd3b33f90ec5ee636e9d54fcd64dfc96e1f71db (by decide +kernel))
    (s 149 (k 6 11 0x43f60f41f4df68b9bbb0ff83cabd37dc1f553f0fd3fda2eccf715d82d378bbb4df4ed25ba9eb76e1ff078a7705d6ed1d9d3b11b50e9f692fc1ed0b71dd54fa2f537699b92e99765be95fa0e9f7d53a7df32dc96e0f71dd2be95f697725d91d9fee076a3b (by decide +kernel))
    (k 8 12 0xa9d2dcf7a4bb178ff6abd83e96ee0fb1dd8bc9dda5fc96e1f67fb3eebded0b6a9d83e9dfcd7f43d87fc4615fc1e4dd99e7bdaa74d7eafb4cdc4760b41f4b752ee0fb3bb40ebdf4c3a79b43dbdf64be7fb4dda8ee0faa3a0ba85923ae7d8ec67b4cdc776a3497647ef7b3cca3b7eebf760f685f7eea8ee9766bb83ea17e43aa9d43d99eef7a89d54da8edcfa95f4cc83d3cc85b6ee9ff4f36a3b35dd4755328fcb773bb73ea57e0b447553377663197d0ff4fd44d41f4adbf6d33711d54c87d82cfdb42daa7683a83b33ecce73dbbf4cba899536fdd7af97ecff56eddfa57d32faa6c97e33a9765dd3ef9962be97e32f99f65316ed53735d2be8cea5dcd750767fb9dda8ed17703b (by decide +kernel)))))
    (s 110 (s 81 (k 8 12 0x467503f03d2dc858f3665d8cfa07d0ba8dd8eea16d53703d43c57a37e9d8cf206ca7725b80ec0fd1be9fd31e96e46dc37637f51f81eceee3b703d4fea16cb74cecf369fd40d9f6e1fb03d79dbfe80c5bd94da4632e9ffd1b2a74cbe6b9ffe57b40dccf63bb11b30fc6f6572bfcafa5bb94d9e6d1766bd35ea2f4d720ecbf6f5d42c87b74e9974fbe4dd38d8cee83671d54ed0691dc0fe47a71d41dd07dff657b41ea1750f687d3ed1bd1dda2e33d97f477a8b8cf733b7bea17647effba1e9c7e07741b81ed17d0b496e3b699b (by decide +kernel))
    (s 78 (k 7 10 0x10bb1bf92e9ffcefb1bb7eda6761b6fdd34ea66e1f6a9d7efc9760727e79dc86e9bb0d8cfea9d42dc6f523f29d8dd0fb4cdbdecdfa85f40eb6e81ec8763774db7fc77d90d1bf94dbf6d3fa9994f3cecf3749d3ffca68dfc6698ebffd5fb29b8dfbf6e4badbf3fec8eeb3af3b86dc8f647b59b8dec67e4f4a6cd3e71daceca629da36e1f6e9b (by decide +kernel))
    (k 8 12 0x8eec4680ed0f61fb3bf9de96ecef46ee53e79b74dc6f537e99b4cec6fd17a61a23691b3ce9e752322ecc3a91f92da47477e79d8ed99eca7a79f92c71b6dec6e8bf9c7cf3efdb7ae8e769f711d48c698f3126d0b76bda1d17f79d29d95dd2f61f45fe2fa6f8ef68dd42c6ff53d9774f3f29f45dc6edd3677d3ce9de38d95f6833f6d336afb6dec3f63bb79b81e8e6e533deebbb0ff6dc8bd57fa476076f7b7bec074d364dd92fa36e03adbf91ebdee43506ca7b21d3fc9bb55d1db42dc6ee1bb17d91ec36e1bb4fbb2d937e1faffaa3741d87e9de4dd17b80dba6e07b1ba2ff01f49eabe3bec868ddca6dfb71dda8fca67fec367eeca6e9fe8bb43e9a68ec99bb4e9ffe07a91bb2fd474736fdd94dc96de76a9b (by decide +kernel))))
    (k 7 11 0x203a85f80ec3fe47e71d4efc068ddba6d0ba9dd8efa362dfc3fce3a5bf4dc7fb74dcced2ba6bd3cc89b86ec77d13e85b7fec3f63be89d8efc46e376e9b45d97f653b1ff2ed9a74f3667d2ddcb763bb0db42d96f547f11b34e9e7cb74b7647f01f42dc474e3707b3ed9e750fb29d3cda56cdfb29d4ec79b38dc3f60f507e03e79f80ec1fe371becfb699b (by decide +kernel)))))))
    (s 108 (s 68 (k 7 11 0x51eba67cec4ed07b13a5faa3b3b635b45e877e93f39d8cfa06df35b6e6bb31f8cc65b9bec1e1eec4698e976e5b749d8bfbe67ce996dfb6e9d8bfc5f55369f91b715b8fec7f66b68dd8bec7f68369db40dc16e47b07f90ea2fdff707d59fc8f63f40ecbba9da43705b7ada2f60fea9d3cec4e8bdbfee7fb41d89dd0f6abf3fd19fcb6e0ff21b45fc5f63ff1993f711b45ec5fd33b5bf8be9eed03b21f45dc1ed03a8ba23f45d90dc4edf36ddb (by decide +kernel))
    (s 80 (k 6 9 0x1b756727e7eebe68dec0ed4f6e7d4fcf3d81dc4f5e7b4fb83cf9b92dbe75ebb1bf81da66e2bb07f7ec81f4fd25d7efb86cf7b1ff46e96fcf71fed03eb1d90c9fb7fdc575fb1b764b725d98d4fb3dea474ff7318cb713d6ec7ff3dfc1edf3717b (by decide +kernel))
    (k 8 13 0x12dd9cec5fdfff13d79ed2ee0771dbaee9b69cea06d4f2ce8bfa1f623b13b81dbf6dfbb11a93b07f35fcff627f258cb705b36ec17dfb2cf62f417e9f6fdd26d19b53dbf746bf1dd45fc5fcffefddb0d996dfbb19b46ec5fcffe8bf8bec16dfb41ed076a9d88ec86e0bb03b47dba6cdfaf9f45ea1f5fb665d75ec66e236a7b92ec6750f45fdfb761d8cd11b45ea068bf9975f3713b35ea0690e9ffd17721d45fc46cc7a81a7fa7ff45dbe6e0f681d4fc53903aa99336f9d51fc6748bf13b45dbfed076ffd54fa2f623f21b88ebffd17a7bd45c65b89da676971afcf748762322ee0f6f9b47db76d3ba7bd43dc9751f20e83dc8764fab3ba5ea0fe83eb3f83dc774cbe5bd31d1bf45ca7b93ec97d1f691d41dc0ee0b66bd30fa6682ec8681ec864cda0edff6f5b (by decide +kernel))))
    (s 88 (s 116 (k 6 10 0x8aec3681eceee23e89d3dea0ee0b733d3ffc368acebf88f916e2fe6bd88ebaecffea7b4fec7fe1be7bd44ed7fe1beebb41ec3751373bb88da074abe83d24da37c7fa6db3ff96f4dbe8d92369da0b66fb (by decide +kernel))
    (k 8 15 0x253aa1f92fa7f5f3466e0b24750f1e74b7a6db8fea46d0f20ecf3aa7b57ed3659eaa62ed9bf54f216d13687d7cc8992b70db86ecb761b41ee9fb15d7ddc5f65bafbb83da86dcb67bd8bf987543713f92ea2765b67ff89cfbb41ec5fd2beaff92e9e7e2fb258ff6a1b83da2753ff25947f17d92cfb8f3707d75d1b903b2dd4fdbeecff711b83ebefd03b17f83d4db7fea574ffb2db3fecdf53fe89b50dc5fdf76afd7cfa27e27695d83dce6d5faffd83ca1b92dbaf637a89f3fdb9659d19d96e9ff6436fbf44da7ee23729b3cea0fd07a83d44e9fecd372db44ec1e41fc8769b27f5f7f21d83d926e4b1fed4369fd44ea7e41da7f507e8994769fd41facf51b663d34c89b3fdc46e67711d79f9bf6971ee8dd07b92ed0f6734ee8bdbfee3f6ddb (by decide +kernel)))
    (s 110 (k 8 12 0x89ec5e54d3bd45f9a6dfbaff9eb699d9fc6bf54fa7e45c8fb96ebd659dbff5e7b13917a6bb47e96ee5b68fd4fecef627e8bb44da16e67689d44ec86e33b1b9fbf0d8ffa8babfa89f90dc46de7661d3cfc47cf3a89b7ddc6754345fe373f7d43a89f8bfbeee43ae9a33aebf8bfbee45dc674f3711b94da9ec67a7bd4fd9bfd33437627f11f74ec47643f33b79dbfe45dc8767fb13b83ea074d71ef4c3f539176ffba5dc475ff4eecdfa8b957717b89ebffcf7a6ba2fea993f3a75e7eff917689b4edc37513b0df74dd4f53f486d4f71fb (by decide +kernel))
    (k 8 11 0x4a766723fdf7b13d8bcfdb44ec47d13a85b86dc67517a89f42fc36d3b707da0faa74bba71a43e89b7ddbd7debaf5d4edbd7623f179fb6a7b94dd0760b25752bb49f99dc5e7edaaf5eb507e67b11a83af5b45dc5e86dc1752bb4bf55c8b9fb695d8cc65d44d198f370db53dc674e3f0df7ad0dd8cca7b40ec17e43b4ffa0cf5b8bea9e45d0db44da76e3f681d47cf5d24d25d50d25da7dbe6d67b25f38fa868cd9c74dbb0df32ebf6d2b6a18f367fbb0ebe7ccba61d73fd3ecf370dd79fc4e8cda9ee43b8df8fea76e5b4c7ccfb43d4edc87deb721da1fa77df3b2db8cdc4f517ee7daefa2f5eb68bd53d92edeba8bf51dc9e86da26e2b6e1b (by decide +kernel))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H4 := by
  intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h97 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h111 h107 h120 h118 h106 h98 h90 h86 h82 h97)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H4 :=
  Colour216.excluded
