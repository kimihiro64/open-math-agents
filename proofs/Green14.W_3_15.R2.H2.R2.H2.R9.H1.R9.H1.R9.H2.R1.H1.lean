import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1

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

def initR : Nat := 0x1000100000200000000000000000000
def initB : Nat := 0x208228248208000000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0 0 2 g 216 216 height code st = true) : Impossible st :=
  of_check4 h

private lemma force (hclosed : Impossible (initR, initB)) {c : Nat → Bool}
    (h102 : c 102 = false)
    (h113 : c 113 = false)
    (h104 : c 104 = true)
    (h117 : c 117 = false)
    (h105 : c 105 = false)
    (h93 : c 93 = false)
    (h111 : c 111 = false)
    (h123 : c 123 = false)
    (h99 : c 99 = false)
    (h129 : c 129 = false)
    (h87 : c 87 = false)
    (h81 : c 81 = true)
    (h120 : c 120 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 81 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h104
    · exact h81
    · exact h120
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h117
    · exact h105
    · exact h93
    · exact h111
    · exact h123
    · exact h99
    · exact h129
    · exact h87

-- 83853 leaves in 675 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 135 (s 103 (s 109 (s 107 (k 8 13 0xc1dc6e90ed17ac193770df74eba75176c1a2b68bd9bec6ee63ac1b8eda97c8bb37aa3a49b41fadfd2b65fd41e95ee5fe8bf94eb06d53a5ff45f9fe8ddad6ce3b1b94be8bd8dc95b5bfc976a7b35f8ddaced1bac1b3eea1f59367dd52d9f74e34174bb68db5ada1f54bab7f52eb06dd36b7d76fc6ed1bb01d46fa6eddbab7faaead6d2b725b34dc7754be7df52ea364ecb3b2ddc7ecf7a618871e750f73bd46fc6fd1ba7b93b67fb8debb7e37afdb8de9a7e37aa5b86dc6f6132a7693725b84ec97d67b1bb8fdadee1bafd8fb417613705d45dc374ffb3dbabfcee9aec7ee376b5b42dc6f64bb1bf5bdc8f523b1bb8dec974ffb1bb46dacec3bb65d31d6fb46fb06e0b687d3dcb7d34d05b82ea06d6b6a1b (by decide +kernel))
    (s 77 (k 8 13 0x15f52f45f54ba61f98dba767349ee57739d43fc7ec87b27f9bea1ed1765dd37fcc7657b17b39ec5752329640da57663727b2bdc7f66f21ed3b6f3d3eea3674dce752fb2fb8fca5b4becbfe733a695fc7e42dc26d97abda57ef3da9c6ff8fdcbf4772f7e2f6a1d5ed1dd28f9bee6f70dd46e97ed03b67b46ea2e37d1fb40ec9fe0bb1db40e9ee37d31b9bd95ee0babdf80ecef663176d7bf37b34ea868fda1ed2ba8d943a2fd43c43f5edcaed2baa5a6f697b60dc9754bb31b54ecaee57b17b42e9e7cdf4ded7ba8590ba8db50c85d3cd94f64f49763f6a5db3dc26d0f6b3b60ec37d4be5dd45cbdb45e9e686fc9fd0b705d42ca1b9bfe674f3437583679d98dc2646e8eed1ba8594b1bf673aedf3cda56eb3701a3f6b7b (by decide +kernel))
    (s 65 (k 7 13 0x13bd8bfdffd1ba798cf17ece7b1dd91d39f8bdbcf673297d234c7e4f671d46d39f7ec87b42c91d43ca1bb3dc9f503eb5f2eeaf6d2fa81db3fc9ecfb645d4acbdf4bc91b65daf7597b2f96bf0bd5afa1682eba6cbb2f6d1babdf48da8751ba8dd9ddaf6d0f709b60ea27613eb5f42dc375d3e81d36d27d38dce6e33b3bf97daf6d4b72bb5aea87e73abdb5bec6757b68bd5efc76d2370dd60ec76e4fa579d3a39b45c9d97b68dd5bc97d93da16d4b737b (by decide +kernel))
    (k 8 11 0x10dd40fad7d03a89b5ee99fe4febdd4bd9f6d2bb15d3efc7752b69797b691b2deb768aeaf7dbb1e6ccfa9db9cea868fcbdd33da8757be79b5eec5757be79b8dc67d4eda46e3b72bd3ffcef50be87b43ea468eed975bbf27b64ea274b7751b8fd99ec8fb27f3ff9c763bb25d93dc7eccf69db8fec765becdfcff4eee376a5b54ecc7e5746763fecbd54d1fd85dd5ed03b39d92d1fb48eaf6e4f667b8eec6eb3ece6e2f691d52cb7b6eeb775436bd90bb01d9ddaf7e73f57d50d25b95da9750b54f6aff51f93d25b8fda1ee136b3b (by decide +kernel)))))
    (s 133 (s 115 (k 7 11 0x4076c3ef3a7bb4bd98dba6debb3bfb0e9cfe67f67b65da975371bfdebb05937e6ffbfda6f6cf6b3f98ea468bea6ed4f75bb9aea6f663731db3fc5e4eeaced4babdf53eacee3371dbb3ea6e65edff5076b3b8efa1f53748edeb743b44ea7f4fb69fd5efa46e3bb27f60fa9764f25753fe73b5ad9aee13abd8e7ebdd43da9ed0bac9f98ebd640da9e43d01d2bfa1e45da6ee77b3bd9ec69badcd5f8eeceea1da074e3f3bf79dd2f6b757e0ffc77687f4ba3bb5fb39dce6d6771fb (by decide +kernel))
    (s 110 (s 91 (k 6 9 0x14baa7d43da675ebf37d7aed0fe3347ed0f71bd5efcdf47bb43b50da6ed0fb1bd4cfaf6deb4a76433d642da96d67715d7afa5638eaf6d37b43f9bc6bd8fda96e87b19a3ff37da1ca7ba1ea6ed0f68bb (by decide +kernel))
    (k 8 13 0x2cf597a9f9ebab3b39db0e5eeb0e9decaf4ffec3b5fdd6767747631ea2e98daf754369bb25e9f7cffe738e7ab5b84eaf7d37691d42ea6ed7baa5b59d91ee6f681d79eacecffa6b97f72bd9bcc3b9be9ffdabf3dd97dc26e6fa7f9ebb1f9abb2bb4cfafede7a9fd65fcbed7b679b59ea46b5cd5f98ebd766f47e9adbf6e5f276ce7b2fd4dda0e5efc2754b2d6caf72fd40e9ae7ad9ff567761d98f9ff693761dabd3db65dcf7523b319676bfab773dd61ecd7d9772bb9aed5e6afbce48ebf6e3f667b93daf7533ab597b2d7503ebda13673b97ec9fd03e83d42c8d9032ced23699d42ea06d03abdb4dda1751b1cf5f3217523681b6aea87d7b0f771f663b9aea176e3719913b71f8ccd5babecbee576c3b53da675ebe7fd52ea06d0b71dd79ca1b7eecc7d43a81b40ebe653da0e5adcc766bf09d40dcdf5ebb0994f26e95dcbed7b757d95fa9fd87687b (by decide +kernel)))
    (s 114 (k 7 10 0x12bd9bfcaf54f6cbfaeeadf50b687daeeadee3f72bd65cc3b9dda775abf5dd65ed5767772bbaeecdfe3f729b8cea0753becbd6adcbe95dcd6d6bb3596bacbf95f9a763f705b65ec7e64dcf6e1367dd9ec99fa1ecf7d93715f3eea364cfd67e9329f5974bfe13735b7add6f543ecb997a73d5bfceee876b3d50c91d65dcded87ac3d9bdde7537eb7f9bd43b7adacf4d7e8dd4ccb594369fd65dc66d6faa7d5acb787f576e6fb41aa3b71f9edc16e6baa7f46ea2e5bd9aee3f71db (by decide +kernel))
    (s 116 (s 142 (k 7 12 0x11fd4aea6e64dcc753bb3db91da2f5ebe8df7ae9cfd37276debaa5b54e9f7d33a9db64c9dd7afc7e52dafed1ba6ffb3ec8ecd3b3ba3f296d8365bda1ea5758375dd45dbd6d37aa1baeec7ed6f761b98ed9fd4bb3bf41e95fce3a9596f69bb41ea1ee876cbd5bea56e3f6c1d5bcf5f43cc1d5fcf5f8fca5b9bd90ed4bb17f5bcabb6aeb2652cbff91ea77debaa5b59da5762fb05b7aec7e59d21a2f4c6d6f691b (by decide +kernel))
    (k 7 11 0x1f750b4af62f2f7d3bb15b46eaf65eebf6d6fb2ba2f416e77acba2b69bb98dcc75fbf15a7bb2bf82dc175fb45765335682d3db48dd0766fb29b5efc5652dc9ee93abdf21eaf7d03eb796fb59b82fcf6e13727d95ed76c9bac597b753d8ffc8eb1eb0695dc7f6572f684dcf6e57a81d5eddc7d4bb59b46eb27c87a81f5edbf6e73751d9ed15b65ed07d0f4de40ea165eed56d4f75fd8ad5dbbaec9fecbb23ba4da67507a41fa1fdf6d3be9fdb3edd7e67a81f4edd96d7b717b44ecf76bff41a4f749d43dcaee636f5b (by decide +kernel)))
    (s 122 (k 7 12 0xb0ecdf533f69b9bea1e3cfd66d57ac1ab3f57f97d2bf61ed7695ed5ee5f4dee1375dd42ea0753b69dd5ed9f7503a9dbaedc26d3bb35d7ed9a7503576d13689d9afbf7ebb266e63731d4cfd4766fa79b9be9b7cf3277d33759b8edd47513efdd9afa67ed36c1d9bea77647a85b26d9a64cdcdf50f1e6eb373db9bed6f54f6a7d8ff9cf6476b3b91ea2ee3fb35b5fecde91c6bd8edd4eebbb5ddc4dcd697ea97583566e136a7dacfcc6e57739b (by decide +kernel))
    (k 7 11 0x2f766ff09f53eace5efcf7597727b9becd7e7b4eed7bb5994fecb987f53d9bccba136bdd8bed6f567737a776cba3b719b84eb0e37ecde61fb0f66bf51f9ec7ddcedc9ed97667d9eea9ee5facb987a8797b735f84da875975b7eebabdb9afcf693dd5ecf7a47f35ec9ed7babfa6bf17b41ea1ee7772bb4eea9fdfba63d95d75f9ed9e640eaffd3b69dd31d1db48dd776634ef673476e1375dd4ec5fd9bc6bd4adc76d4b71fb (by decide +kernel)))))))
    (s 121 (s 77 (k 8 12 0x2beb9e8eeade5fdadf633f1dd50db769bda776bbb05a3b71fb84eb1758755ee63b0997f4de5edc775db47764f276e7bb5bd5fd1db72dc7ec9f709dadfa8757baddb9bdbb753b29f56f2f6add1db8fdccf54ff5bf5eeb77e6f725d82cbfd72db9e93cbfd5ecbdd5bd5bb8edc7ef1f733d53c9dd8fdcdeb0ea9e4eecdee63b1fbb5da9f5cf2f763b709ab7767b31dc3750b28653eaf7dbb737d72ecced6fabd8771f654d39da0cedfb5dc9ed4fab797b476dcfabdf76e95e5bd9f654d3bb8fda2ed43b0dd9ddc6f4dfb3bb6edc9e9bea074c7f5bd8fc6bb1fdaf7663b5bf9bc85b27dcdf50314637dadee3fa9dd52fc16addb9ee4faa1d9bdc67663edda63ae5f8fdceed0f6b3b (by decide +kernel))
    (s 97 (k 5 7 0x2874d7e3bd9bda8764bf4bf9dd73b5ff8ef57f4674774a763322eddbedd8d7707b (by decide +kernel))
    (s 82 (k 7 11 0x4ef4b7f0dd45d9af5174ef56fee7ab771bd8deaf6d6fa6f90f1f750fe8bb6ae91fcb773bb9bdacee63b1da374c750b71dda9cb7f35ea7fd2f73bb5fdacf64fabdf41db9f4d76b7d93c83f5efb9e45d9af6b76e7d41ea065fea0fd3f69fd37cb3b2ddc9f653397567719d73fa7ecd7737d5be9a74ffe7db41d97f4d768bb9ddc1ed7fa9ff59c5bf9dec6ecfbb1b967e8bb6aed77d2fabff5bcddb8ed27a43b0dd5bec76dd36bfd48dceecd771fb (by decide +kernel))
    (k 7 12 0x62e9ae8ffa2f567a8ba6f6edd83dd2ee6bb07f6eeacee776e7d9aea2e41c8bd59dcdee6fb37d98dacfe776bdd73eaf645f97f67756ed6faa1f5ed37b8fcb3b8decdf677735f34eb97d6f6bfb48dc76d7bab796fa9fa77687d9aea7ecf768b917b1b8e7b5bb53dd4f68b497e6bb19b50eaf68dd0dd45fa8642c87f9ddcdee33a91faddaced7ba5f93fb19f9ddaf74cfe9fd4bd9f6ecfa67d4bc9fb39dafee4ba87d39c8df42eb26dcb6bd923a73ab7735d46eb2672dceee0f709b (by decide +kernel)))))
    (s 115 (s 141 (k 8 13 0x13bd52fc275976a7a3bb31917acbb98ed0eea7a63d40f9b62bf9be45dc7ed376bdf6aecef60fea5b92e8f753b4d6d1ba81d4cd3db72dcd7663b25a2f71db40ea3652d05b6bdb06e3fb35d83da3769727e83f9cece7a41a4ba95f39f90646da3761ba9df9ec71d55d9ff54f236c83735b8eecc7ea7477483743b3eea5653c8df54db5ed17ad7d54da27d4b6b5b39e9c747754fca7717d3fea2ed3778b9aff39d50ec96d374975af70dd92d33a2f725d53d59d9dc9bba9dd0ed97a8dd52c638cfb43b82ed67d1319fc77753b86ec1665fa2ee0f6c3b (by decide +kernel))
    (s 145 (k 7 13 0x123b35f60eaa64ffceed3fa47f93d9bf4c7e8b93766bd65c9fd65fc9ed97aa5d35da775aff09903687d9dfd0ee87ad7a4f671b93ed2fe3fb35d83d9be9dd9bf5af49ea5fc7f4df4eecb7745d27f94e98fa1fd176cb91b707d52eba7e0f22ed17b07f37fceed972a6e43a53f9dfba692c5dd8fe96fe036f5f74c81d46d45a4b66fb4ddacee77b0794f41f4df22fd9766bd9dd0794f20768722e65d9c6e77aa7a0f1f751732ed53743d45d179376c3b (by decide +kernel))
    (k 7 11 0xe3b27a6ba47acf1bf4c7eb3b39dacf63be9dd5eface8ef9ced7bab3a4f691b40ea164ec63f4dd9ff4ffaf5f3edacf5d319fd2371fd93d9ff5ebf09903ab3b39dccee3baf5f8fea474dff07b45dc1f57bb098fb6b3d35fa46d3f73bba2ec97e4f2a764fb25b0b747dd7d91ee4baa7b86ec964efb974ffa9db27dd9edafb59d94fcbe83d9c744726eb9ece6dafecbd35d07b45d9ff5aff17b9ddc1f687a3b9432267ae9c6e937258ffb25d83c8bb65dd2f59729ee676c3b (by decide +kernel))))
    (s 131 (s 145 (k 8 15 0x1cbb45d52fc26cdfae5f7ad9cfe8bb27b6bc5bf76ea1fe4f22edeba9f8d3a2bd27fcc74a768db45da1fd0fad7b95db1761bab7b39eba75cbe6bba3eb97cd7e8b89f653d45fa1ee8fb4bacbae9b37da36e93b63dabd59ba5d41b35ed67e93b59f74da7ee77735d3eeaf7dbb6f5f9decd757b691b65da2f53f4efcbfa73a53b53b74ea7ee13741d59fa876a76d7b8dda7f4d7f8bf7af9cfe83a5fd45dbd753f73bb93c8dd8fcb5f44e9cf58b63bd95cb5b2fdd6f6cf63f54347e8dd53b95c57b6bdaaee57b73d97dc9e9dc79d4cfa165efa9642ece76531f7d7b671b7ecddba9ea17543547e534aedaf6c3b (by decide +kernel))
    (k 8 12 0x3d764f23762b35edf34d762b527e4b35fe53753d42ecefdcba5dd45d99f50f47fe0ba85b38dd26e93aa1a4b6d7b76d9cf653f09f65da2f653ecbf99fbd764bef5da4dcd7487a8df94db76d3baa98f7b57ba2ec97e6ba89fabd9774fbb35da2da26e936a1ba2e9e7583a71fa2dcd6eebaa798b667d53d27b5edbb6e57735d6ec71d97c85d52d59b6efca6cdfb2fd48c79f44eb06cd7669d1dd9bf513a9194321635da375531eee57743d13eb5e43c7db86ea1e50d59b42e89fe03a5ff43dcbed0ba69f54e93ed7f68bb76dceed87739da9fc368cfd4f6b3edda6b4a6e77f39d94d09b8fea175434d6cffab7fbaea5756f68bb3feacee7772bd8fed06eb3b35b82dd8f66ba69aa7753dacfbb7e77705d9debb6d43729b6bdcef653f29d6edd6750bebd877aa1dacd8ef4bfe8bb9ddbb6d8771bb (by decide +kernel)))
    (s 141 (s 80 (k 7 12 0x48f58ba7fd62cb5a4b729b3dea474bbe7bf9edc674fb6d5d9eeb96d036998fba7dd55da4672cc591b735b9aed27653e8db34ea565ad35d3edcd7513f2391b75db94eade9ad59a6fa958bbf55b2ceba63cd59f42dcf6e0b75bd53cc5a7bb6df44fd5ee53f3dd90dcef643e7bd5bfb1694dc7ee33247653b6db91d25b76dc8f56fb35d5bc7fb3cd31b92d1db (by decide +kernel))
    (k 8 12 0x4776dfb41f98d0db35e9c6aaec06e7bb19aef627d38fc77593773b8ce9eea1dd4ee43a5bd90d3df94dc6751339754b31686dbb6e1bb0dd98dc76d1770dd8eca5f76ea2691ce5b54eb56d1ba5ff3fcb5b59dc874b72cf567b0dac7759b3ceadfe836c5d5bc8bf80eacee77759d7efcf7eb3b43f9ad2bb46ecd7e8316ee0b75dd62fd4f67bf19babed27677769d9dd63da4d59ba9dcd6daba7bd6ad63b3deacfeaff5baef6c5d6aeacee7765bba4ed069dd5dfaaecefddb719d9ed9a6e5371fb92ebf69eea77523b3db92dc8ed1bafda47b3db82dcf7593b25f97c73d48fc97eb3b0db9adbb6d87ab5aa72d7657705bbfed0ea9fcd7567723babdd4f523f5996fb41ba9ecf7e6baa5f2ddd6766bf2bb82dc7eea7b3dd7ed3dd80dcd7567f59f86dbb6e1bab7f35fc8ece3b01a47b35daadcc6bfdcd76a3f37b86fc5ee77685b (by decide +kernel)))
    (s 145 (k 8 14 0x23764feb7aafb09d1fda37e4bb17b46ea9ed6f216e4bb59a3f681d1fea9e46fe2f54b2ded0769dd1ffa0642eaa7d6f673b3cebd744fe8df84dbd762f66bba5da374f32375cb74bd43da6ee73b49fafed5e92da874cff17ba0e96e92ece63cc8df35da9ee57679dc3e91fd0768dd3cf9af50765fb46eb963cfa1ee77725d53ea37ecfef5b35fcf761b496c5fa8747771793766bd9ddb1751b4567afaa750fea7d3cf9aed0b69dd76c67d1edaa74af6a1b95db0edaba97a57e97d3efa675cbeb7f62d1790772bd2ffa5e3efa0e01da3756f23758be79b8bea0fd8b49766b6e5b6aeb17eb7f09b35dad75cbb1796f689d62dc86cd7b2ba776f5bb5e9af71fa63ba9dad758b4aee3f681d46fc5f56f721d8bd17d2ff9a662da0ed436abb (by decide +kernel))
    (s 97 (k 8 14 0x125d97ea26ddbb39b92ebb75136f9d76fce6e9376bd9cc81d46e9eed4f76bd9eecbee734dedabb3dd3de97ee6f725a6bad5f3decded4f226d1bac5a73757b62ea3760b745d92cedba4da86efbb25d9edcd760b735d44fc368ad17b7adbb7673f2bf4ded0ea5fcae8bfd9f6a74d7673f17d45d59ba5daae8edbd6df3b29acbaf5ab368dd46ea76d03f2bda4c7db9ad9a76cbf25f76da86e67685d2ff95e35f9ef6732075db1a6deb0eee03af597fa81f80ebb6d4b4075dbea5863701d76fbe650ec76cbb765b6ae95f4ff71dd97c5fb44dbf761b65fd50fa169cda2ed53a899abf398e33b765ff39a93729d44fb57e53b2fb9bdcaee03b2ff72f9e635fc675abf51d50c39b9afa063ddd0f5fb3f74d369dd42d9fee2f73bb (by decide +kernel))
    (k 6 10 0x105d76ca7d9ada9f63f73b8f7b1fa87687d44fd5ee1baa1d82da876536e9b50e98fe6ba5ff53c8db8bec36d3ba8bd86ea76d0b6edb7ad39b8bec16abd05da4ebb6e13b35b50db2756bf179eb725b (by decide +kernel))))))))))
    (s 109 (s 78 (s 79 (k 7 12 0xfbd29cb9d47dace46eae75df733b39ecbf52349ed573f76534cfd73b0bb23fa1ecffb09d5adcc7533eb9b39fc2f50f6b9d3ffab74e36e9d79c7db9aec9679d33b93dc7edf7b47facebce8ffc9ecfb4eecef681d93f9cf4fb1dfe136b3f47ea1e61da16d0fab5f5cd27d5ce8eee13aa596bec1acfb1ba4b2e6cef6c1d43eae6d1f71fb92eccfe4bb1fb8fec2ed4ba9191b6b3b73dca7517eadf61f9df62be99f5cd99f533a99d5cd9ded236cbb (by decide +kernel))
    (s 119 (k 7 14 0x8dd3bec57d03f3dd9ac99b84c7db92ec5673fccf54371fa1321edf3a9bbb6ec9e8fecc6e2bea5b60f9f75cfed5d50dc9763b3567ccadb42ea96d8771dd6bfa07d37a8db73ea075f3b1f8c7677b52dbe763bb0bf50dcf76171ff6e7f33b73da2749beada13b1df6bdc7ed0f6b5b4cebe68afc765cdd6764f46f663729f52ec26e6bf35d98cfdbade9ff4f767bd28cb9a47671d74fa96e3b68fd9eecd7e5335766bed5d95d29b98dc76abdcc763b3f6e2b6bdb (by decide +kernel))
    (s 107 (k 8 12 0x45f4efe99a2fb49f9dc87b99fbef6634efd03aed943639b1feacfd830bf5cfe778f7729d73c8f8ef296e2bac398345756b6a1d95fcee2bdad750b2d7543733b60eb2764bb5fb92ecd6d6b71fb43da6ed4bb15a034cf64b651d2dd29d52daae4cd1fb60ead68dca5f5cea66d4bafd96be81b3bdae758723ece362fd99d1f96bb1ff98fb0e43dbe7667ec1f47da36d0bb1fd92cd5f41ec56dcfe77943306e2bb31a6bf1fd1deb06e77b1ff94d5bb3de9c754b681a2b6e7b20ea07cef681d50dad6cdba7194be99933ac1f9cfc6ea4ec96e6b739d92d25d76c99b93dae6d13a3ff32e9f619fa1628d9df47f206d1b28750b1eed6767fb (by decide +kernel))
    (k 7 10 0x101d74cb9d92dc0761b47751b673d92ec3693da6e3bdae75834563fdb2ee13b01f9cec36d37b25b84ea968bea97d37236d1f69bdadfc2e37daceea3a71d80d35b92ea6fd37abdd9adceed7373dd86fc9684da3f667ea5d46dc97673b25a4769bb94ecf6b8ece6e1773bd99d3bdb9db2f64b576e8f4d6e3b6b9d1dfa975734e7e4b56ed9720755b4d764bf53b4dd98f4df2cee4f71fb (by decide +kernel)))))
    (s 63 (s 133 (k 7 13 0x11dd95eb0eeafacb97bec3fa3da87587aa5d9afc26d37ad5a6b45698dd1f663f1db5edc5eca3a85a13e73f4dc83d84fa6e5adae63bdae75372f7d432874fba9ba832f6c7f747d84d53d8edc7ed0f683d39fdbf667f5390f739d4ddad75831cf50f49e52dc9f6b7739d4ddc7ece7ab993732edcf677d98fa1f63374ff42ea867dda1f4e7a77b39ec0766bac1babfd2f673687b59dc7ed6f6b9d82ec26ce7f29d82ca5f4ceb2f60b6b9b93dbf75bb32fd876fbd29d09d42faced0f69fb (by decide +kernel))
    (s 138 (s 96 (k 7 11 0x25f5cfa7bf40cd7b5eeb0eddbab9b77e9f7cef32f5df1f7d8767dd6aea26d4ba77f4adb5ecfbad7fbcd916d03ab9a3faedf86cbd94b72fd74ca5f9ddb2f5f7f41d82ed86e3f71db40ec7761b296daf671b4deb575af6b3b2eeacfd6b3575afed7d8fd9f6ddba3bd77c7db73da6f57b687b (by decide +kernel))
    (k 8 14 0xbdd3efae65eea96dbbb31b9aecc7e3f54e7dd1db5eea97d6faef9736efd4fd31b9eec7ea9cfba3b689d52fa566bd8f6d7bb1fd97d2594b6b9d5ec95b30dae7573a95b61eae65ed9e6f07ac3a4feddd5ed29f97ce7d65d35b98dc7f63b71fd65cfbb5eecaed87b0dd5ed27b8ed53b6bec5f6b777fd6bed5ee776fbd59ecae52dae65aeb9fdfbab7d95ead6dd373bb6bde0ed67a9b97349fe57b1fa7771daa76a5d44cefd5ef9f6d7330ec8765dd4ccd5f5ce9f6d2b30f5732f6cf3751b4feb2fdf73be90ea6f5f721ee636cbd7dd1fa3b6c3d4fccbf7eebeee77733d5aec7edd3afda776fdd92eb9ee3f136d6fa77b6bdb5f5971b757b327e63f1dae76cbd61dae76e7efbb6beadf6ffee9b3eebf6e5f4eeea7546d0fab9d6bdcbf57b5ced97ac3b7dd5397ba7df65ebee6adceeeeb68bb (by decide +kernel)))
    (s 128 (k 7 11 0xb7d59d5bd45dc6e36ea1e60dbef5cf26f54baefb5edb7758332ed876b3d5eebb64feade86da96d73697da5ecce92fb9fe1bb39f92cb9b32ea0e86c8d96f6a5b8dea974ef679d46fc7ee2fb77da0fceee37e85b59db57653e99d52c77b43ec1673dc7e60db5ee6ba7dd97ec969ac8db6adc37593b2bd59dcd6d7b71fd5bfca7dbb709b (by decide +kernel))
    (k 8 12 0x23756ba7df6bec2646d9b7583ec1d74d31b5cea56e4fb09f46dcf6e0b6d7d84c7dd4aeb5ed67b09baedbbf67b6d5b59eb065cea56d2bb5bf5bfa87567687d60db56d1ba7d8e3b27b9ceb5677dbbf6b7ec1a8b725d6aca9b5ada1f5932e764b2ced6fae795368f94b71db60ec776b775bd73dd6f5afeb7b5af9c756beb3aa3f09ab7e8dd5ae99ee4b725d8dcb9b52dc36d83a77d5bda6763b3e65cdb76e37a87d45fbeed4be83d43d3bd8cfc96bbdd775f36d7b73ecef5aff1bf42dbef537297d536c3b8dec9e8ffcae52faf6ea3b1b9f337638f99f517297e4b21ed73725d38ecef4e3ea5f3bda867dda3f4efab7b4fd1fb43ea3e41c9fa576c1b60ec7fd43477d13a9f973669d50f99ebbec67e77f1f8bfaa1b8ddb5ed676edb (by decide +kernel)))))
    (s 68 (s 143 (s 91 (s 119 (k 5 7 0x11bab99abad5dbeda37daba9bd5adcf6e63729d6efcf7667a8db82dc26ea7a95d6af9e6d1727f5abf51babeb77e1371db (by decide +kernel))
    (s 79 (k 4 6 0x3b74d3f0dd52fc9fccfeb3b52ecefe13a79a4f677b (by decide +kernel))
    (s 15 (k 7 11 0x80e97747bea5b48d51d8dca5f5ccb5d33fa4684d9cecb3a9190f677d3cec263bfa1edf76a5d9dd09d3bc65d52f99ece7725d84ca591b21ed676e9d9ceba6bcda37663f05d86d09bafda9763be3ff98d05adfb01aa3f35887691a8b69bb8dea97e0ba8db8eed4e8eecdee03356d1ba67f4aeb56e47b57f74d45b4aeb57d53751b60ec6f553735b86ece7ce3a959d36d5abf6d7b (by decide +kernel))
    (k 7 13 0x109d43fa97573eedd43d91ee73a8bf9ceae7d2319eeb7e67d40ea1eca76d7b33eacecafa3b8cfe8df28ead6d376a5d48c7b94bab3b2bec1766319ed376e7b4de9efcc3ac1f84c7bf6ee9e6d0f6a1b9deb07cdb2d611ea57d73691a4fa8ba1baddaa3691d84da96cef709d6ee9e6d0fe53f80e8f7e03ab9b48d3bf33eae7ccfb51a13296e4f691d33c73b48eb574b3687b3bd99f4ef08eb9f88f4f3a73b22ec863bdd6ecf3a73a6ff018a76d7b86e9cfe37e65f6beb57d436b3b4ae9cf4d32d6d3763fb (by decide +kernel)))))
    (k 8 14 0x2d75ab2e76bf739fafec96ea7b5ff92f9c75d369bb9dec7631d4bd99c2f8c749ee3bab5f5cd0bb3bdc774f342659fc27583741d52fae6d1f65fd6eec9ec7b297d4bb27a3b4274a372190f6b5f8dece63bfa1e5cdbbece3a87d9bfa37603671d3bfd2754be67b9cdc6e59dcc767bf23d45d15badec17e1b687d77fd4f6dff558fba8daeb667b84cd5b86ec9f5df5168edce6e63b1bb5adcc766bf1bf5cda5751b417d6ba8d9dfed5b93ed4e9ad1db82ea37e1b6c1b6bdc2751bec1f8eebb652f9c7cf3a6990fe8db59dbbf4cbeddf92ece68dca5b77ea56d7369fb (by decide +kernel)))
    (s 133 (k 7 11 0x45f4cf21e52ea1e65eae6cef695d52d27d84cfbda4da16e4fa87f60fcc74f3709a7baa9d8efcdeeaf717da4da86d6f6b7d5cd09d61c85b46ebf66eccbb4fda0f567eb5d65dc17613e9ba7b687d5afa365aed76e53ab996b476e9342756bb1db5cd3db77dc276036e7b (by decide +kernel))
    (s 128 (k 7 10 0x2974e3ab7f4adc266bec2756f699d82cb9b82ec265bfd26d0b735db5eccedabf35da8d2fb91edaf6676d5f9cd6db82eb07d4bac3b3ceb065cdd3ed67ad5f84db9ed53a97fa2fae684ccbb86eb769ceb0665ec6e54dacf50ba8d983ad5b6bdadeedb715d64d3dd4aea965bdb56e47aa5d8ddc16ea36b7d64eb2eb0dbef59732f653ac1bb7dd1eabdb075dbf0d9bb4e6e6b6c1d8ad1b9fb73bb (by decide +kernel))
    (k 8 17 0x1fbb17f6bea966ada5f5f727f52f4dedfbb2f9fbb83b61cd7b6bebeea4c77b93eb5ea4c83d5bfa7e4bd3bb42db5f5df39ed73acbbb7da1756ff05d8ed178fb39f5ab73bd8bfa56daf677d5afc7686ca5b5cd5bb9bebbe52fae661d47b5aeb5fdfbea5d8efa9764f749dadfcce98fd4754bf0db6bdcc763b30e9eeba7e7bb1daa36b5b77db9ed3facbb33daa75abef9d64c95b3cdaaf60b49686ea6e7eebeed6fe7dd7eeade6adb0f50b6fdd5bc77b6bdceed6bab5d74db5698fa0f56b436d87a43d5adbbedcf69fd65da2ed0fa97a2fab7b8eeca7dab681d4ac7da63ad5b6bfcefcef699d65da57587257663f1db6ae9f6dcf6c1b46eb07d43b1df59db0754bab7f5ccd7b60eadf5af46ed6770db45ea97517b3bb59cc18ef68bd42db0f51730650dbeed67a85f6bea86e576edb (by decide +kernel)))))
    (s 43 (k 7 13 0x1df57ba97b1feadecd3a97f60dc9f57351f64fea5b41ea161ffa6ed8754765fefda4fe9bd5bdcef68f30ed7baa5f60da5ed3f3eee4fa67d4dfa3e61da7e95dc6f54bac1b52ec965cda975e7a69d47db074ef6b9b4fda9757322f54bf39d45fc6e48d9ded17ac19376b7b8fdcaf62b29694eab7e77aa5b99da5764ba95f8ada0f63fa67b82ea2ed2ba858efe83a376a5b5bda5756fe7194bee7d45ec7ee4b72f9736d7b (by decide +kernel))
    (k 8 14 0xa5d60fa574e3b0b91f725d4ddae6e3fe87d8fec77ccf6c196771ddaeec6e50eae692dd3ed67f39d6ae977d43e2fb9dec77d23aa5a8ff27b3bd8bf4efb47fc5d8ee23dca756730660e9e6e9f6fbb43e9e64ae9dfd23b99b45da1f66ba9bf82db06d67b1bb90eae648c878efe85d43cb3b3cea6ec7f6b9d48c77f59c95d4dd9bee3f6b7b86eadf58356ee4bac1f99da874d3a9bf5edc375434e766768f98772bb61e9a75872f7ccf67996fa77d93da97d836fbb50eaced2f6b9d7deb0fd0b687d73d9df56fea5d5bfa9758371db85e9c64aeaded7371fb4fda574efea196fe87db3ca1967a71d5cd9ded37aa5f5bd4fd95cb3b38eae6c9f687d38f97ed73b05d42e9e61fdadeeb7643bb1e9c652f99f6372ced37b1bd3bda567cea86d6f669d9dfc975cf6b9b99d9e75172cf6376b7f43e9c7cefa95f5bdae6e3f6d7b (by decide +kernel))))))
    (s 107 (s 97 (s 80 (k 8 12 0x157d9dd35f5bcd5f7cecee9afb5766be81a5369db33ea1e9acc5b95ecbf5f7f3bd7cd2f90ba9da6bf07b95dd26dfba87d62dc4ed3bb25b76dc775abe81d4dfa76cc7ab7f34ecd6d8b729da4ec6e9adcef5174d7693afdfa1d3bb95dc56e57a5ff8eeca689dbe6ddb6d5d9dea76e0bab7d7cdb16d03a9df92de0ecaf71dd3ecf5a6bb239abeb7d7cdb16e47b35ab3b359ab6f9d62faaed1b45f51baabb39e91fd3721ed7f206d3b715d83d35d94d2bba4fa2f657ac5d7cfc5645da1ed3b44ee47b07d91c57b8eea76e4b6edb99da2751b3bf50f729d92fbbe77ec4ee53aeff89fd2ecf76d5d82cf5f7cec1691ebb6e0bb3df8acf5bc7d9cf5f3a81b91c87d91fbb6eaf681d8aec1767b78fb39ea1633ec2633ea76d03773b25da3760b3f7647a8db9eda7762b72fd7cd239db67bb95db9f5834a763bb17b98dd4f62f48ee376a7b (by decide +kernel))
    (s 66 (k 8 12 0x7aebd764b39edf3b53f97ec8f5f31964dd73b8bdceee57b2bd73d2bd82dcc6e93b2bf7cd93f5aba9dfa5dcae8dd23b8becc7debad5a476f9a676a7b9aec8fe67b33d91db26e7bb17a63f3bd91db56e7bac9f56f9a65bcf9b62dd3f61b1ffcd3ab994b226d13aa5f97ec16dab396e47af99ab22653c79b82ea3e2bc89f45da0754b3e75174eedf3a87b3debd7503681d4df9fe52dc5ed3b715b95ea1fea3b05b95ec17cd7663d7cecaecff723d95fa1fe0b29eea7b1bd31da3f5176e7ba0ecd6b5fc5753bee5a57e8ba57a6b8ff18eebf679d2bfcafcff4576d7f23a67721d8acf9a57ea7b43d9f755be89d52dc16e93753d91ecaecffb2bfb5d9f754b136e67b07f91c8bdbfd9c6e2bb07aa7457667f15d99fc66d1768dd8aedbee2ba7fb95dd26d6fb21d2bfdbee57a7fb8aed2699dc4ee776edb (by decide +kernel))
    (s 122 (k 7 10 0x20bb31d8bdc1764723760bf2bf46ea67e4348ed4f73db9eed4fd4fb2fb92ec5ee73aa5d90dcbf6d33068bdceee7ba6df46fcd750f2664eda9fe47701b73eaaf67722691dc8f66bf17b6aec8fe47b0dd52dc5ed8b6efd91fd075cf6d5d98fcc7683723d32eb06e6b717b4cec97ddf4c7ddfb23b8eda76e57a87f91eb9e4cdc8f65746e8bda9ee67689d44ea9664db2763b715b (by decide +kernel))
    (s 115 (k 7 11 0x183a7df60ecd7d83a7fa0b68db9aec1646fc3652dc1f54be89f92e9fee2b707d8df99f537a57bc1c6bdc5fccecff54ee97a7fd8dd93fe37a63bb3daa764bb15f83cadb33e95e27c5bf8dec4e90da96d176edb4de95fddfb238d763bd8aec668bd9f749fe8bb46e96fd173bee67729d46d3badfe8bd77fa3699da1ecd7b17f43c6bd46da3ee4bb77a67ef998349762b67fb4edc57537ec1d35fca74f7731d8ad33b8aea77e53b25d8bdab6e4774bb4ce98e60ec8ea9dc9766745ee376a7b (by decide +kernel))
    (k 7 11 0xe5d9aeade6add0f54be8bd9bfc4e6ad9fecbfad5d2bdb975ab4cee1baa5f47ec17d1b6c1d8ad239ab66bb52e98fd17417e37ac1a2b45ecff701b86ec6f513719d89c97fb4fccf60f6f9aa76a5d72cfdd5cf9e6e5767dd5cfaa62dec8652da2eddb72fd8dd1bd83cf9aa768dd8dec36dfb45ecf3ae5a5768fd64e98fcd7e5fb2fea3e2bd97f4871fed176c5b (by decide +kernel))))))
    (s 125 (s 139 (k 8 13 0x22749f1dfe77eb5d27ea6fcef2ded13ea5d62d98ed6fad5d50ea27d6f64fb3ddb17543ef595773bda1fb275fb70dd80da767cec37d6feab98b743d97ed26d6fa81a776edbaddbf762be47d46c9db9aea9662da7755baa5f62dbe6eb7b15d62fbd6d936b9da4eae767775bb76d95ed93aefd5bdbf76b7e77b76ec575fb6edd80ce5f3ccd5b72e94e3de93f56f6d5b42db175db527ddbac592b75bd8ad01b3bdceed8baf5b35dcdf5eb3e676c85d3ceceed8baf5b64dcc75f33575733b7677f93bc1da1ed43aa1d5adafe6afa875733b6cf76f9d80d61da5d43f86c6bd40cfdb8adbe762b3b6d6f67fb (by decide +kernel))
    (k 8 12 0x62ebe676eae75f368bd64fb17517ed5f9bdbb7573783b3fdae75dbf39d64dad75ab68bf99db2754ba79d95c8b9336bff5ccedb5aeb57d933b756bad5ba4ea2e9dfb26e67687b97dcd75dbf33d9afa86deb317543357d43af9b97dad74b3b29f8ed5db95d39d8ed35b6afc876eff33d9adb175436edb38eb27cb3b3598b66bd62f9a6d8baa1b7cdceed5773bd7ec8bf4ac89d9dfb1765f68bd9ce9dee2baa1b94db56ebfa7ff31ea1e42fcf75436c5b7cdc375134d765f3574d3e6bf9dda16e0fa89943729d31fa87707749daef9aeafd95f62bb078f3ee5abb715d35dceed33b49d94db976bf715d72d15d83c79b9dde3ecef69bd52c6994bb1594ba69a0f66bb9dfa2eddb6b7b (by decide +kernel)))
    (s 141 (s 115 (k 8 13 0x173ad59934efe833bf6536c1d2ddcf756fe8da1bb3bf52daa6e27b29f8ec91d54d9cf653a41b9dea57653669b9de9b7cf718644c91b83dcef51316f6b74969cda96d6feabd52c71f5bcb7d35dadf553226cff2e6ddb71dd9dcaba0fb3bf8fdc8f6536b5f3bec5e52fbbf6f3e99b5cda9751b2668fc7fd46c99a536c1b4edb2760b54f6536b5f64eae682eca694eaa6d6f689badfb2751b26672eadfe6bac9f45fb2762f6b5b94dcc6e67ab5f76ec5ed3349756bf29b91dde74d345f4f7695d36d1d96f6999836a7b (by decide +kernel))
    (s 91 (k 7 11 0x9eebd7653b23a776fd92bab38ff22646dc06d13af5f91fd076474eedebafda2f75dd46ecf6e536c5b44ecbfe2f47751bb57b8fd29b53d9af47fe7f98bf23d9efc07d13ac5b7add4f647f3df8beb16d0b73dd8fdb26e77b2f94ba77f62dcf75ebea7b46ec07e5fb17a4729ed1baf5f62dde6e7baa5d46dcef62f237d8b6b3d91ca7b2ddc16d4bb07dabca1b52ec9754ba77b55dcd694d39da0ea2e52ddaee3f733d8fc89953a69f3fdc7f633296d1bb1fdb1dce754b769b94ece69ad4fda8dc1ee776edb (by decide +kernel))
    (k 8 12 0x62ec075833167adc87673407e77701d46eb16debf01d9ddb26e1bb3bf76dce7677f2991baa1f59ead680da9e91dcef6b729e9dec5ecd3b1f8ffb1f94b6b9b76dd0f54fb35b4decd676ea5fdfb72fb64d9eee6bb1ff5afc5f663ea58fba77ad325e4eea27e63735b98ed77e6b4f67afcee91db16e6bafda57f79d9dda3760373bd94fc1fe6bf4fd46ed27d13689d94da96e2fb839ebb57da4dd6ee476c5b82da3f58be89d97ea3feb7a719136c5b7adcaf4aff3ba0bf1fb64da274fbb35b62fa8652ea4759363fd5cdda74afb07b9ddc7eddb6abb (by decide +kernel))))
    (s 137 (s 115 (s 157 (k 7 11 0xc1d5bfaa7573ec98b76b5d44ea57d6f6abb8ceade72ebb6c9fa7bf4bc8df43e92fd5366bd3dcb7b44d9ef633e9db59dbb76d3b21b72ebb676ea76e536e9dbfeaaea1dc7eea7657d34ea27d6fe77b43ca9d59ec66e03a89f97e9afddb6b7b27dc5753bf21d5bda1f54bf21d5bdad6cff68bb (by decide +kernel))
    (s 85 (k 5 8 0x52e9df4f322e76d98f523e95f82ec26cafa8bb44dc0763fb07a4b3b6d7368dd94ec27cefa8bb44d9df4e3e8d93b6b5b (by decide +kernel))
    (s 165 (k 7 10 0x133b21933a9db77ea36ea7a7fb77eb263fec17d4b6b5d60e9fed67aa7b46d92edd3b05d6adc8f4e7456d13e95d46c79967b07aa36edb46ebbfea729ed6f6efd44ebbe33f92ed4faa9f4eea9e5ccefb43d96ed0fb07d5afade3ffd4ee3fa67f3fca7d46fade94da9f51bea5967ab7b82da9f4e3a7ff5ada9f567687b25da2ed6fa4bd98edbfc8f68df59dad756f1ffd17689d9eeca7d3b699d53dc1754feb7b82eae6ddf67bb (by decide +kernel))
    (k 7 11 0x2e756f50fd6fb15b99e9ee93ead756f4bee0b6c1d4cdc5756bf33d60da1ed17705d52facf533727f5aec1754b6999df729d4beaced3bb05d44db06e03b05f94cb5b46de1f6a7e4bd94ca5d4cdc7f6eb667b46eb06ebfa99973b05b3cdadee87a79d60cb7b5be9ded1ba3bd27cb7b59dc57647eb9a53aa796f6efb3dda9f51be89d53cb7b8fecbe4ceaa6eefb51d42d2fb5bdcf76934bfe4f64fb53ec1756b671d5bdbbed2ba99a53ab5f4ed9fed1775bb (by decide +kernel)))))
    (s 91 (s 157 (k 7 12 0x4176cbb0d9db705d8afd2760f3b6e3bb5bfc3dd4e82ebb7d2ba858d7677b82e9af5ab6b3b3cdd6f63bb1fb3bec16d836c5d3fd01d3bda166afc5756757feb750fdfbb49b86cbfd8ffa27e0329769370d8ef689d86c85b82dc7f54ba77f27d5bf8ac85d34d07b35da1765ff43d8fdc16ddb68bb (by decide +kernel))
    (k 8 13 0x1ff60bb01b45e9af4871ef517e89b4adbb6d8bb159f3f41d97cedb35ec0765fe8bb82d9e76b7f09db5d5b8f7757b42dacf6d72cf54f48ee47a99a3baeda53753b77edd74f3ec1abf673d53ceff91db07683f53badda375dff23d82fbbfd4f75fda9ebbe53dd6ee6fa87a5354fe73b538cfa8794f6efbb5d9eec97b29913e7f8f7e8dd76c7fd4cc69b82ea16e53a7bb44eddff1718eeb76edd7cd1dd94d5bba9da5751b1c7513a7f8f775fb92ec176876edb7eebe7ddb1a6df3b5fd82da16ed768bb3ded4e62e9e6ddba8bb62ea2634db576bff23913e8bd76d9ded5771fbb5ec7fe2ba7fb6aed4fdaba87d82dbbed4f687d33eca6e0b3b6df3b1ff4ae9e6ddbf15d8ffb16d576a1b (by decide +kernel)))
    (k 8 12 0x2775db297d5bac9b76ea865aead76a773bd59dc7eebfa5ff53da36e7bb1ff6afae677da675733b7d0bafdf46cc9b97dbb7567aedf3deb26e976c9d53dbb7543e8bf62e95f5abea1b50ea9ee5772fb4eeb1683eae662c8bd3bf9a65cfa66ddb681d3cea26dcba8b8ff69dd40ea26d83721d45fc57d131ff51b276d6b72bd76ca598b6d5b44ea767efb163deb176a36c5d45da768fdacf53bac5917733b64dceed0f715d7cd05aa7b239db689d2beb16e67aedd45fa767efa2755362db80ea762cd9dee7773bd76fcce98ec17ddb48e76ecced8b6a1b6ae9df5173b6d8bad5f94da27573eb5a3b6c5d54e9dee83ac5f4ecefb91daff513aed93b1ded8baf9f62ec16e2bafdf76da2ee776c9d2ff9de92ebb7d2f6c5d3bc8b93b296ddbac5d34e9dea1db26d13ab5f62cd5b91dbf767bad5b7cdd4ee3f6abb (by decide +kernel))))
    (s 145 (s 85 (k 8 12 0x92ebbe92eb17e97689d4ec57f4eed86d8ba0196fa2fba5dc26adda775f341f64b3b6e676e5d8bec06dabb17f95cc5b62e967eb7ee9d9cc6bf99d17b3bdceed6fb3dd64dc5751369da63a6df38ea263cda374f3f05b46ea2767ba5ff46d9e6cf3a8993b6d5b62dbd6df3b05907a95d3bf93f64bb158bf683b21ec2647d95eeb76f5d6afcced8bea1b92ec17d6fad5ba1e9c7ddf2de6aeb265cc79b82ead7d73426d13679d54eae6ddb73dd7cfc1643fa574efef9d43dcf695ec16cf36f9d6ad05a136c5b5aea1f67b316d3b71fb (by decide +kernel))
    (k 7 11 0x3574f7e99d4dfc97537e77b4bce7b86e93f6b7f07d9cd57a7768db5bda6f4d741f533b25b3dfb96ddb69bd73fa6f56f683d74fb975db74bda0ed5e9cd5bb80d9aee73ae98d7b4bb3ceb965be87ee7769ba676b7da1fcaf60f73d8efae7f46eaa64dc87b38ea6fd6f74bb8fda26d37a77937a8dd4dc6bb9eea6e38d1fb3dda76cc7ab7a13a4bf5bd5fd2fd9eed6fa6bfb0ea37d1baed8bf67bba5d9c7483b09d6af97ed1b67bf3dea1ee576a7b (by decide +kernel)))
    (k 6 7 0x7ceae763fe89b4dea2e5cec7ed17a7fb76d99f4ff35754f685d50c679db643d76fa875abaf5b53d9ff5db26ed0f715d53cd5f3fea864efbb6cf7717b (by decide +kernel)))))))
    (s 115 (s 97 (s 83 (k 7 14 0x143d91fc7764b567673733b77ed0f5df48ff1769bb50ec97ddff438f7e9dd35dccfd43b05da1dc97d43b29b89dcf7627e43d60cbdd92eab6cc7767b94eccfddf731b94ec97e67456ca3ac191ba99f35dd4e7aeca755b739d5edbbee4bb4fa8745ee4774bb98ed0fd33b43f54d29d9eed0ed7ba99a63ef9a6767fba1e98eecf6cbb2ce9ffcdfa5bb9aeaf7d53a85f46c5bba1daf753348f533f3db94ccbb9aecc764b733d7ad98ee83aedf60cf9a1baa1a0f759d91ecf6e87753b8bd1bb (by decide +kernel))
    (s 78 (k 7 9 0x89eb074f7f4ba67727d97fa6ed37a8bd31c8bd4dda2f60f6ef8d766fb31ed9f487e8bbb3ec4fd37733d7afd9fe2b32ee4bb29f89fd0f51752f4d7715d65dcceddf67fba1e9ae65d25d8dfa6e65c63b92ec6665d01d8dd19f83da2ee6bb3bf8deccee87f17ba3e9ae91fa2f5974ceddf68fb (by decide +kernel))
    (k 8 12 0x217583aa99cb70dd47ca5b64ecce45fc975df6a5d4df9f645f91fddf44ecff68dd86ea97cc7a9ba53b059176adb56ec1fd4b32f5cbf0598368db37da6f54bec9d56dc1f503a6d94b6c191b68fb8bec27d2f2af62fec1b4dc7bd9ceb07e2b52eddf671d7acc1f64ecce8adb2ed37a7d917e47f52ed9ee2767fb9aea675eb67df60eca67acc1d82da36d1ba8bd4dfa2f62770db52da26e03719d5cd25a37f43d4dda2f677a6fb21e98e44fa1638ea2ecff767d4bfc97677b43a37657bb7fd9f4ff69bb89da2f51ff33f94e9bfe671c74d7e8bb9dd98f52fe8bd47dc6ee0f6edb (by decide +kernel))))
    (s 85 (s 78 (k 6 10 0x52e9ffd0f20fcc3a57d3ffa0e38da97cef6e9d40e9ffe3fa57d74d9c6cef713d41cef91344f4c7a7fb3bd9f6e53b0b9dfe87b60d94747fa73b28e9f6df3a7df4fd9afd4bb1ff39ec6ed13a878fb207ce3aa5b89d9ded6b707d48d15d4cc818fb6cbb (by decide +kernel))
    (s 118 (k 7 10 0x46754ba9fd47fb06e3f695d8ff9df60f677d8ff9df60f6b9b9dec76e376a1d43ec57667e7db90ec3648cb7b3eed9f68771df92cb9bb0dadf573ab785f226cff1dfd4bb21d3bfadece3ab9b35dd2ecffab9f5bd1bd99ea97d6f6b9d93da2757b1eea1d9dee3f713b (by decide +kernel))
    (s 68 (k 7 12 0x8fdb1fc2756beb98e7749d5aea56e1ba6bf5cdceed6fa3dd5af8eed2fab5fa3ec7660dbbf6bfeb7b35dad754b2df5abe81d5ad966d3f1dee2769fd52e9ded1f3ced6bacbb48ea9645f9df56b6a9d2ee9fecfbec1b65d15b6aec27e0bab9b7aec863bed0fe1b64ecb723754b2a6e27701b90ec07d73ab9d3fd94f49f0fe5bdad756ba81b52c87b77dbd756b577d6fab99ebad598373db52ea2f5df2ded4bab9b60d1db8fdcf760bf1d92330766b673d3bea7e3eda06d9770bb (by decide +kernel))
    (k 7 11 0x183a9fd38fcced1ba9ff9ddc9f53fe71f52ea5fd1b68dd5bdc4ed1baad93fb3bf93cc1b85dc27667b3b9eb707d3efa975ebac1b7aec1ecd767dda0eaf683db9750325ed33a8b94b677b60ea97613683b89d9f7583e7dd60ed1ed03166cfba8bd52d9dfcfbac1f35dd1f59771fb89fc56e2facb8fbab98efa8b94b71fb84ea968ac73b4fe9afd1f307d4b47fe4f687a1767fb (by decide +kernel)))))
    (s 101 (s 78 (k 7 10 0xdbb15937e73d38cb3d3bda46deba3fd3bda6e48c63d31e9decfb2cfdab691d4dcc9b40d9ff507b23a3fb35f83daf6cb3a71967a79b5efa46d03a7db4fd9b751fabdb91fa6fe53a6bf4ffacfd2368db83ec563bfc9f647e81a27aa7bacec064fdaced23e77d60c7db85ec2f473657d38d96f4efe8393f67f973699b (by decide +kernel))
    (k 8 11 0x60ead74e76b5d60c9fd93fc4ee131f6d5ba91b72ea67d736bdd8fea7fe776bdd25ec4ed3fa8ba77707b7ae9f7d83747d93fb275eb6bdd45ea66d37715b8eea6f60b6c9d5efbd6cfbab998373bd4dfc56e1767fb8febbe85c7df5af9b74c7eb5f64d9ff573e7fd5cfa57e3b705d5cf9f6d3f67dd60cf5d8fec77dcb6b9b4cdc17603e8fd5acb5d2ed0bb7ada3f53768db44daf757ba6387b713f4aea365ef98e25da674f3abdb4aeb27cc7ab3f85eca69ad31b64ebe6d7b709b39da6751b18f51beadb48d9bf4c7e8b91be8dd56da374c7e95d42d09f91ec6ecef67fd45daf6d376a7b (by decide +kernel)))
    (s 89 (s 133 (k 8 12 0x45eae65cec67e3b71dd5cc83d9cea0e8edae68cdc27613a9bb60ece6b4fc7fe87b39a5356ee77739d3bfc7e93dc06cd773dd38fb5754b20ecefb39da4dce763beb9b5bea36adfb5751b5e6d1baa9b41dbd6ccfa779cbaeda93709d9aec76ce3705db3ecd68edbb65cdc7ed4bb3dd7adc2660ece6a4dc175ab1e6e03689b3de9cf53718ece7abd9330fecf7a4fb39ea368bebce52d9bedebb19a9ff19d8be9de8efceecefb27baddcef6bf3ce8fda7eeb7b39f25f9c74c76bdf76eba757bef3a33747f52dc6754b51fd1b68fb4ed91f49f3a7497709d7ac8df41ea37c47691b5eeae6dcba79d9cdae7dabad5d1ef9a6a7dc7e7adb576871c74d3f19a9f709b39dc8f63bebdd84dc7f613b43b82dc275eb206e97b4bd8fdba75e73068cd4fb8ced06a1dcc6d0f6a7b (by decide +kernel))
    (s 145 (s 157 (k 7 10 0x135dabd49d7afce6d1baa59cbb35d8fd9bee3fa97b5be87e60eb574f376fb3bdd0ee97b35f83dcd75172974dfe978d76edb99e96f4d7735d6adb575cb70da7bb5bd60ed3eeaf715b4ded0e9acedbb7ed47e1bb39aa3f65daed43b89dd876874f6e3f689b80ec9fe6bb1ff38d96f54be9bb4cea6f51b673d13da97537e8dd4dc6bb52ed0fe6b47ecb766fb31ec7f537ea5b7ae92f54b69b91b68fb52ec7f66b72793f69db (by decide +kernel))
    (k 8 12 0x50f72f237627e99da1fc7fd37727a6bb43a27a77a87f35a3fa9bb35dbb6ce7a8ba9f3b760f733f93ea7fd6f1aed53b71d94d51b8eedc770753ee8771fb44dc9f51b26e13cb9d60dc97687f13fa1ea67e3b6edb4edd4766b22f51be91fa7dae753ba91b89d9ef57be9da1ba71a13673b0fecc7c9fb31f46fa2ed0f6a7ba5dc5f54faa9ba1c6fd37ea9e5ed43f46da9754f2a6d4baa5d44da2f54f6b7b89db574c7e77f9eec57d1368dd99c8b8e3a91d31d9aed3b727b4beca751f689f40eaf7d3b6f3d9cd39d4edd47e27b8ff5ed43b8fdc07673a9d8b7b25f9ccedb3bda5e76ea7637d9aed3775bb (by decide +kernel)))
    (s 137 (s 157 (k 7 11 0x5b76a361f6bbf0da4350edabb19b4de9dfd2f397d17306a1ea2e60c61b76dd7f63baa9fa8dbcfea3b39b34eadf6b76c1a87741d9cd21adbb29b80dba760f456dabab7d45dd4f693306ddb689b3de91f4f7e7dd48c63b8cdc574f7207d4b26ecd7b1dda8dc776877198d7b51a3fb43b35ec66cb766fb52ed7e52ec57e3b466d3f69db (by decide +kernel))
    (s 173 (k 7 12 0x133d93ed0fe0b729a67b29933aa5d5cda46a8ed16a9fa6ee4b733dafec96e4bb29b30dbb6ca3a1ff52f99f54be67d4ddd4f51763fba7e93ed4bab7f35fa9756fe8bb52ea9756f6d5d54d9eecef67dd46fade46e8ffd37697b52e9ee86ec9ed4ba7d8d7e8db4fda26c9fa9b8f7e7bd4cf8ff57b246e73a9bb31d98f4f7a919e7a6bf38dc66cd7a91f46da7ee4fab997ba9bb4de8a7e53b19b2dd9bed3b73dd8efd065be9afcdfab79531eed73743d27fa37cd7e8b9236a7b (by decide +kernel))
    (k 7 12 0x24fb05f94c9fd46fc975376c1d45cb7b9eedc763bf33bafed4692fca6cc36edb80ece763f727d80c27b4deade80ce5daffc97dab47ecd3747d5bcc1b4dea1f553733d52fa2fd6f721d8efdd7583506e876edb44da6f64f3064dec976876edb4edc7760b3275db1efd0fe4bd82fd0fd2368db46ea374d321fd176edd64cedd43fae617d9be3ddaa6d0ba8d8e7a85d5cd9eed172ded4f74bf (by decide +kernel))))
    (k 5 8 0x27bb49f82ec77e7b2e6e1bb51d8edd6ed23a9b94ba9bf5cfc776a3e9bf9cec66eb771fb4eda4766ba87f48eca6e976a7b (by decide +kernel)))))
    (s 133 (k 7 10 0x2a7a73fa1fae75eb54fd1753ee87b19f76fd6f663b43b53da2e4dda4757352f6b724757368ee6373dd91dc77637aedb52d9af637e53d35ca5b76ea9e48d99f513e41d52dce764769bb45da97513e5bd4afa97d731aed3f71fb46ea47497f15d39dc8f4f741762b146d376a7b48eaa754b69b94bb338e763fd8ee99ed37e99b6aeca6d136efb (by decide +kernel))
    (s 141 (k 7 10 0x8dd5ceb567ad3dbadec36d6bad594bb5df46dc276274ee86dd7edabaa59df2a6d73a89d48daf7573e83d45c91b89dd1f627b53b91ecf7d33b29a3b723d5edbbece772fd98fcc75dff23b77ed7fe3f71dd72ecc6e5369bb53dc9752bf41d38ec96e43296cf7a8bd41da2f54f691b92ec37e3f507e7b50e4ddae763ff1fd90eda6e2770dd3bfae7e33aa5b83dceee4bb43f4aea963bfc4ee3b6edb (by decide +kernel))
    (k 8 15 0x7fd3fea7ed13b07d3fda2753f683b60ed476c3e71dafea66a8dc7eccfec194b6edd52e99fd83266c97b05b5cdc775331cea8ec268ac89f76ca5b4cec16a0fa9e4aebb6d7374bb52ea57e93f21a2bb29ab7ee9da1d1fba9da2761bb01b4fdceecd76a5d60faf7697673d48d4bf31d947513e83973b05d52d9aed3f6b9dade9e76b7f1db46c89b77d9eed4fabdd53f98edebb1fd76d19a436a5b86ea0f64bb1ff4adb5644dca760b29ed2368bba1ec374efea5d45dd6ed17a77d33f9df4f3753f45d5bb52e9e645d25f8fdbb6ddbb29d33f98ea9fd3f5176efab7739da9ed0eef3eefda5fd6e8eed069dce9ba9ed0eebf71fb44d9df5df42682ea57cf375bd91c51f80c1ff45da9ed37667d45ca5f35fd4f51726ed17a77dadfc7fe4726ed4f6f3b (by decide +kernel))))))))
    (s 119 (s 91 (s 68 (k 7 12 0x46f5bbb0bb43ca5d89dbf75f3efdd82dbe760b4a75bb757b42da1f63ba7b8a3a8db5ae9dedfba85b89dc77637b1bd52da1e89db56d23b1bd39da1e43ed7fcd373dd9eecc6e13216df368dd54d05f84fb5754b37639e9decd3476e1771fb43ec17e27ed5d82c8df6ecc3b82ea37dbb426e3fa5df36eb76d0fab5b84ec17d1b71db50d8ff4d7ea7987f1dda0ecf68ffc16e276abd8ed17a37699d98fce68efa37697731d8efc16e87a87a13a6bf55da7f4cfeb9d42d43b4cdcf6e176f5b (by decide +kernel))
    (k 8 14 0x25750b3ee91ebd7cbb6fda17af5f46dd9767345f60b52ed43e85d42ec5f4b774bb4dd23b39ec17d73b5bb61eae660ea1ed83ab9d43d71d42f9cee0b74bb5ced6ecf7705d82ea1f60bf1fb7ad8bb45dc7f5f3e1fd39d5ff98ec8ee0b69bb89daf75bbaa1f61dd2757bb399376b9a6371fd40c6df46d05fa1ec7e94d3597b729d6edc26d53b31f6afc8f6736f5b3cea2e98fa6f4f322e91da1f57bb43b6eda6f51ba87b3ddc76e1771dd80d298d3a919ab749d8eeaf6e274d763f71dd94dbe6d73a91a9ff09d7ac85f36ea46d73af5933673ba4ea675eb66bf5eebd698dc7e4ddc2ee376a7b46ec7fe17b1b97b729d8bd1bf46ece750f68dd43c6da636c1a53b3594b70bb84dc6f663abdda5fcf634fd26e7342edeb687d45ec8edf7aab90fef9b52ea1e55fa2e82dc4ee47b0bf46f9e7647f0791be85b7debf7d1b286d876c5b (by decide +kernel)))
    (s 97 (s 83 (s 80 (k 7 10 0x85db9fb57e8ff29f91d1ddafc87877a2385f57ff2f6f9d8ed13fa3dcceeb3b73a2bb17b82c9dd82d13ba1ee3f4f7699d82d8ff35dc8ee97735d82c81d9ad17b99fa0760bb49d8bdcd6e2fa3df91dc56d03b5fab3b17b40ea474df71793bf21aaf729b95dc8f4b3a3da33276d13ac1b46eaf67ad1da7370bb (by decide +kernel))
    (k 8 11 0x159d9cfcc7627731d91dc8f533f23d56dc8f51b705d8bd05d89dc8e3ddd2ee2ba35a63e9bb37ebe7e9fa73a0b715d40fc5766b717b25ec5f537a71bb9db1766363ee4772bb98e94fe5755e6afa0766b4c77276b9d91dd0ed8bb1da6b4e6e1768dd94ec5fe274e7617681b85eaa628eb56e53e73d82d9bee17a8df56ebe6cdfb23a0b749ba7ec8e7efbe7663f39b8ae96f503166d3b6add2de9ee43f966cf370bd9efcd69cfc26d7b685b99ec8e98eccfe67b17d35dc8ed37731d82fc1772ff15d92fc5ee4774bb4cea3766bb33b92ecf6e0b6fdd3cd31d46dc5ee57689d9afcf6a7ec8fe47a99fb0dcc6dabf1ddafed2e91dce6e176f5b (by decide +kernel)))
    (s 63 (k 8 12 0x14ba8dfa1ec2fd3bafd957e8da576f5b27e92e47fc2fe97aabf9ce92ed7f4e75fb17ee576bdb82eb07d3b4a7533456cd3b1dd4efa66e2bf27b3eea7e85fa67dabb0bf92ebf695dc5edeb715d65fcdf5f31ef62f72bb65ed5fdebb39b3eed976cf476e87739d95fa0753b2369aee4ee87717b85daf6c8f66fd8afcd7657ea9d56d37b85dc17d83a43f7cd39d7ce9bfeaf70bba4eccfe8f729b82ed5f60be99a176fdd52ec07e6345695dcc75abf0bb8bdbd6c97b1dd7cc4ba8f6cbf4dd33f62eb0762b753d7cda3753726f4f7717b95d8ff53f27f6af653d47e92ed3745ec4fb43f9ced0e25dc77597747b85daf6ccf72bd42e9763dde4f55ba47ba1fce685da6e5efc775fbb25a57f17b44eb57e7342edeb687b (by decide +kernel))
    (s 98 (k 7 10 0x89d44e91fd13a67b98dc1e34fa9691ec1e46fc1f5174e75136f5b42c9fb33edafd7baa5f8bdc5f4d7707d35fd1e91dc5f657f33ba1ece68bfdc74d319ee1768fb29eaafe6bef5d83ecc76a3f39b5edc8ed7ba8ba2faf99f7747b2fecae45d33b5eebd66afcf75eb4e6e17687b (by decide +kernel))
    (k 8 14 0x82e99fe0f42f60f48f62f6f5b7cec7685edc7d4ba3fb5eed1eccf7079eba5f8d7a47b8bdc8f61748f63b6bda3ba47d9bfc2ee2f3d6d0b27ed43b298f3a73a17ebdb8eebefe8febdf93da8763ba1bf65d47f65ea6e99da7f66f32f68f70bb5ed99ee0f1e751b2375eb68594345ed1f6add7cfa076473ef69351ed57af9da3dc56df3ad5d3ecc1b99da0751752685da86ccbb1dd6af99766b64ddaad07a2b6a1b7eebefeebb0bb47dccf5fbe9bb5edc57667357663b23a7370bb7ada1ed3b707d3eea7623da074fba9d943667b82eb07d1bf29d4edc1e99ec1fd0b715d8ae9aee2fb33b9cec2edeb69fb55ebd7d43417617b17b50c47b82eae685ec5fcbb3d6cd3aa1b33dc1755741ed1f723d8ac71da0d33b6aecd76eff39b85dccf4bba819abf21a0f456e17286d0f689b (by decide +kernel)))))
    (k 7 11 0x4eeaf7df7f29d89fc16a9dd1f5f32776aff29f82d13fa3f9ded576a1d50ebe6d3babdb7aebe65ce9ce4dca7f55c9f97b71bb8bdaaf4efaabfa4dcdf54f477e63a99f8bdb57deb677d9cea7ecffa7bb41e99f62f1fed4f12ee3baa5f74fd1f663f39b2fda6e5edc2eccfa5fd3bd97f4efe7fb5efc2fcefa5ff3fc79d5efa47dab6b9d44fbe6d3f6f9d44e9fe85ea27617f47b39db574d7f23f93d9ded73b05f7cc89f91fa5ed576cbb (by decide +kernel))))
    (s 121 (s 91 (s 118 (s 157 (k 7 10 0x3ef62741e5fec7e8edbef537527627f2195371fd52cbfb90eb7754b47fe1771fd89cbfa3b78fb3bda9761b46757f691d52cc1d4ddc7ecf3b29d60dd6fe3f44edcbb19f94d6dd8cfca6a8dc1eea7729d60fc6e8feae6e3fa7f9cbf19d94ec4edbbb1fb8dda96dcbabfd32dc6f54b71db59dc87617ea5faeed1ebbd99757b376d4bab9d59dacf5535deeb3abd9bb71fb6ee9df4d3297d0b2a6e27729d86c69f61d59f35eca761b136ea32a6e0f68bb (by decide +kernel))
    (k 8 11 0x28bb25f55ea97df7f07a4f729d52fc4edf7b27f8dec9e8deca6e276a7d45fa6e89fb0e52d49b42dc5f66bf33a8b44e8cec867dfc9ed7b74fda9fc876b3b49d33dca6e7bf13b3bebefcefb3df89dcd760f727b6eec9751be95a7b733a3b6a1b44ea4753754fcef687d59da7e52ea6feb73eea2dacf523afdfafd3db52ed77e835d7517306a2de27e53713b4de9df54b6dd8f318f53f58eec7aa5f83c8bb82ea976536c1b93dce754bf53daec9bd93d9e75cb297583757b1fda2752b257537757d52d9aed3fafbd59da5ee3b71fb (by decide +kernel)))
    (k 7 10 0xaeeca652fc77d4bb1df9eec765aea9686dc7ed13695d89ea865adcc762fb23b4dfaf6d4f6a5d94fa3769369bd46fc7fe4b731d36faf7d1be9bf34ea37d2373db62d9df5f7f1f94be71d43facee3fb0df36c91f74eacf66bf29a136c391b6c5b5cec765cec768ff9dee0fa8dd98da16d1ba87d8eda86d4f6e5b98ea17d7b4d763b19757b4c6e3f6a5f7ceae7e37a6593fb57b52dc874efb35b52fd5f63ff1db85da26d13a85a3fe99f37ea17d7b6b9f42eb0ed03a95f94ea16d0bb31f5eda6ed4f6ddb (by decide +kernel)))
    (s 97 (k 7 11 0x317627b53f4bfd4f51741eddb69dd47fbee9bfc4eb9ec4e53dc67503e8d9abe6594feddb8cea97d1fb27f4fdb7754f657d7dfc4e4bdb174f3e8b94ba71f4edc67e0f6edb5ed9c75dbe8bf98ecef60f6d5d8bfd4f5bb7078af6bfb2bebee83cbf9f7a57f47da7ecf3abdf7de9ffd4b697b89ea375cb731f4deb76df346f47754edf3b17b53da16e4bb17f9bec4e7cda5e60ed3fcd7f4bdb9dcc764b66fd9ec63f89da9ecc7aa7f6edd2f63729fd2f54fccfb1b9bb19752fec1b9dec1ecc768b9db6a1b (by decide +kernel))
    (s 118 (k 7 10 0xb3d50fd5fcf7ac1d55dd1fcef699d4fc97b94ec1ed33a9794f44fd37669d3dd47fa4fc7e7decbee17b1db4eec67d83b53f4bdd4763351f4c7e9db62eb06cef73bb52dc976274674eff3bb4eea57e6b467d7b70bd52cab913e7d957afd913f53b60eaafe7742e3bd9cf62727ee3f6b9b (by decide +kernel))
    (k 8 12 0xa3ea97e1ba77d8eda97d536a5d4ddc7763bad5b8deb9754bf3bb6edcd6e27a91f89eb76dfb71fd8eeba6e37a77f9dfcef63b47edbb6abd98eaf7cef2f74ef4dee2f296d371fee176e9d31c7dd8bcabb6aecd7d3f709f9bed1e6afc4ee63b258efa77d8fc7db6ada96d8b713d52e8fed3fa5bb98ea47d4bae9b5eda0754369bd42cf9d5ed98e48eae6a9d9cf63742e9bfa7ecaf731d2febe74af6bdb55ea86e2f6a5d5eecef63f729a3371fd9dfcd6d8b41edabac98db2267cc99d31ea06cfb6bdd4cc81923671d5cdb174e30fe92ec4e8ffaaece7a71f2fd139f7f13d40c5bb35c63b52d9ded3b6b9d8ffb27d37a99b8be9efd734c75bb26ed7b6a7b (by decide +kernel)))))
    (s 125 (s 97 (k 8 13 0x8eec1f5db6edd8ecb7f83cbfb8ee91f523eedb4bdc1f5f3b07a4fad5b31dbe758bea1d2bebf768f6bdb76dc07543abdd48dbb6cc7697bb3d95f50ba6bb93edbf60f6bfb7ceca76b3b2fbbbec9e9ddbb6df3b77d94f9e75cb4eeddb657b3fc97b95da6753b51fd0bac9b5ffaf7603691d4bfcded1bb2fd86dd0f62bf0b9eb715d5bc9790b6e5b8bdcd757be7dd48ebb6d7be87d42db16ccfaedd5eda1f50b69db94e99fd97e85913663d7ed018e3b29b9aeade8afc0644db164eebf76373b6d7be71d44cc59fbb1b97beedb42dc7751332ee8f6b7d7eea76dfbabdf76dbe750bec5bb7d95edabb29f4efc0665fbd635db0765fe85d65c9df44cddb60ecbfd7beedb85dcef66fe85f6eec2fdeb6d5d93fc2f533b61f8adcdecfbb15f4bdb2ecff69fb (by decide +kernel))
    (s 101 (k 6 11 0x457663b1592f356d13af9b48ea27e6ba8193be7fd84fca6e5f1f7dbba9df44c91b6ada275f369fb31ea0757b2ae3efa463bda7757351fcafb3bf9bda4757b49ed3f70bb (by decide +kernel))
    (s 118 (k 7 11 0xa3e9dfd57f2fd4fdc2f62fa7bb8fea2f64f71d96f69bba3ec1e8ffce764fb47f93ece7e1771fb5ed75b93ecee3bfcaf68fa9fb8fdb06e27aa9d97ec66e43a85fa1dceedcb71dd33ea1762f663b16ec7e3bfaaee33b39d35c63f40d27b4fda76d4b67bd45eadeccfa7bf3cd3bd8afcd630da7f53b6bdb9aeaf7d3febdd55dd1fd57b39a77727d9cfc2ee3f6b9b (by decide +kernel))
    (k 8 13 0x8aec5fd13a9d90ba9df62eaf6e2f727d7aecefd6fb27ba4dcef523e9dd8afa96deb327cbf73dd8ecc5d52cc9b8eea97d3bebdb38dc2edd3717d93fca762fe73b7aec2fd4bb0bd8bd4fb9ecc5b52ec5fcc7ef5d55dccf53f69db85ea47dfba91f2eda475eb326d3bb19f62d0ba77f17d98fce685fbd6d4b75bb2fd9f75ebaa5b8eea47cefb0b9fb247e6baa5b8fda26cfbabd97bb35b84fb16d57a7d9eb2464eda56d57a97d8ad27f48dc7f62bb35f9dda96e03719d8aed1f5032469edbe6e5fafdfa3fa97513a91b5bdd76e276d5b (by decide +kernel)))))
    (k 3 4 0x173a9dd91fb26d4faddb (by decide +kernel)))))))))
    (s 147 (s 119 (s 97 (s 128 (k 8 12 0x26e9f63ee8d6d33a65b48eb07533705b8eebef5832f6dab691d62dd1f5f7a93b40d05d60dc1e82ecb7e476adb5eec5fd7baa5f67d1dba4ebee60ea765edb3f5ab32ed57ac5f96dc8ed27b379f7eaba47b1df6accbb19da6766bebdf62d23d3ccc19ab649bb3db3f61351f557f49a2b6bdd8afc5fdabb15f8edbeed83b35f5efb5757facbbadd1db95dc775373565ffa97d8341e99dce760f4d7e87b3d9aba99d5ccbdb97dc56d7bb2ff8afcbf54b69dd4cfaf7dab71db5eede765b705b91dd46daba93d82dc575abf15db5fc16d97eadd8afa9673dccee0bb2bb8eea77e2bf43d56d05b96ed1f63b707a5bb43b52dd0f527ecb9ab749d82ecb6d8b723b45dc7760b45f60b1cfcd74b649fd0f59772bb8eec1f6d3416e67725b (by decide +kernel))
    (s 98 (k 8 14 0x113d52ea276a3ea1a2b6cfa536d7d9efbf67eec4ed17b5bf55ea7ee0f723b52ecd694fcd76b7e87d49e947d3f723b33e9fe52dcb6d7bb35db1db57693f2db9aec8e5ed51b43eb57d43715b91ea865efbf6e57b15ab7b39d95dcd6e13717b52ea2750b5174d3286d3bb47d39f99ed7b72bb95ea1753b526d7b3f699ec96d3f685d5ec79f3efa9656da9768bea5d91d2b95bb43b8adcaf6934e67edd1f64b717b94ecf69aece6e97b47f99d25b84dd6f6634d691fc97657707b44ea9638eab6cffaadd43daf6d7ba51d56da16d4fb6bf43e99ed43713b7cda7f57fe6bd50d4bb84ea8645daf75272af55b693d50cd7b89ddcf6cb2b757be79b50ea2ed3faa194fa9fd35dd2ed3fb29d56daaecd3b7193fea5d56da2ee5b723b9eec97ccfb15d4ffdded17f2db9eea965edd3769ba93b9ad4ddb5fd669ad5bba6edafeb34d699da86e57705b (by decide +kernel))
    (s 83 (k 7 10 0x117d5ffc4e96ec575436a1d82dce760f69dd8ef9bfe8f3e6e47709d82cd795bb05a47eadda9d96ee976bdd25fcd7d034e762766fd6af9474f3216df3ef9d96fc16e4769bb8ae9bfe0bb4bb8aebe7d7bb51f8eed0fe5b705b91db6eeabb35f7eea875f3681b39ea4ee2babdd67d92ecd7aa1f8afc268bfcd75b7287e0b74bb7cece74e73e7e3b66ed43b05fa5d9bed3bb43a4bebdd7cd99f57b51f6ef1cfd13a818cf63bba3e9b7d7bacfb35da86d7f72bb (by decide +kernel))
    (s 103 (k 8 12 0x1676b3417e6bb5bf50eb9e47ed2edafa9fa2bf6bb9beafea1dc176d7f1dd82fbf697dd6ed176bdd8aea8766b6bdf84dbf684ea4fd27b35a5f27ee0b6cbb52ea8665d1df6bc9bb99dc67597b15f45da975fbb71b4ffa17673707b96ea2fe5babd9436bdda8fa2ebceaf75d3771b4fda875af751dadeb2eb0dd6f4df68bd9bdcf68edc16e476bdd92ec76e0f497693a7df50fa87543ac1b2eda7ea3ec5edab6dda8bad58bba9fa8fac1b8adaf6df3759d54ea4ee7bb25f33ea27e67286d1b725d52d9bf50bf09d33eccebcdc5650daf6e0b72bb (by decide +kernel))
    (s 138 (s 78 (k 7 13 0x26751351fd5badbb94fb5f5b748ed7bad5f60d17b94eb57d97476d5bad7a53ebdd40d17b6aeca7e3b6a1b4ceb57e3b4963cec6650dbf6c83b35a3b28757b71dd45fc9652dc26e0f35f4a3e93f2eea86d0b52766b5b7d2752767b2f6cc7b29da1dcb6e93a859431f6cfba8594b6d5b56eaf63eea86d83735d8bed26d27f49d9aca1ba4eaf6dfb753d56ed36e8fb17923749d96fa96e4b6f9b (by decide +kernel))
    (s 73 (k 7 11 0x35f517f05d3cea66d97afb8efecbd7dc6db43ebee44daa6dab691d30ea2e3eda1f523ef9d3ed976ccbadb9f74a7d03643f82e8e7cb7aa18bb709d43c81b36dbe74cf2175f3e7dd3eea16e0b68bb28dab6cf3b07db1dd0f60f56f6333eee5b709a13acbd7ddc1755bb09b36dd46df7a6d943667d91fa7f55b357df767dd56d2bb7cdaf6df3b29d7dd9af5b73eeb0fcd632f9be33dcaf5b7547df349684dd37647a9fa6f665f9be9bed176a5b (by decide +kernel))
    (k 7 11 0x17bacb8f336f65b6add60d9e75abb17f96dc5f5836fbb6dea97627699d60cdd95b3eed03aadd36faf6e3baddb56ea96e13751b92ce7d56fc4f65fb2db52dab74efb2df73ca5b84dbf645dcdf54beabd56fc9754beada5b677b99eab7dcf6add84fa16d83aa5af3e5dd39d2bfa1daf6df36cbd6dfc775af27e91dcb763b5c763b546d23b2df8eca1b7dd9f7543ef9ba4eb9ea4e99e45c7db45ec76dafb13f97fc1e92d2db52da475abf1d9bb689b (by decide +kernel))))
    (k 7 11 0x91ec7689cc1d8bdc7764befdd8ed17b9eed3692d13b7cda3f54bf4bda6fc96dbb50f64b297e3b709b83cfbd84ca5f96ea97e9ba8bf96ebeee276d5b7cec1e33fd9f65fea5f7debe6e0f4b6e6baa5a136bdb33ec2683ec8e65dc8761336ed97aadd8ed33b89d45d56fc8ed17705b8eec67d7bb13a33476a8dc6765b47642d35943731da6fb57e5bb1da2f6d5d49ea169edc4edf36add42fcd68eea96e1370793b729b (by decide +kernel)))))))
    (s 109 (s 92 (k 7 11 0x24f53fb35f8eccbb4ceb06e2bf3dd4efa67d0bb37d97c93b3eea4fd3f2d6d27aadba6dab7527e7f957715f7cdc774fba958cf65fd49fa46e3bb15d43c9fb52dc7f54bf1df6ecb5da6faae8adbe6e1373dd7cfb2e9eea26d4baf9f4feaae65da7f583226d7baabf60c7fb8adbe754f705b (by decide +kernel))
    (s 94 (k 8 13 0x25bb2fd8cdc568eeca7d23aa5a336d5da8ecb68edc56d2771dd94fc564edc7762ba9bb4bea0f4cf6cff48dc7762bb1d937633ba4ec668eebef523f17b6cda4f59f2676eb683d67fdd63cdb068ad97ed433f6e57a99f94ca1da8c79a3fb23d41da6f543b59b30fcf68edba6d23b47a5bae9f8edca6d9f715d8eebd6d4b17f543246d2771dd43fa6e50ca7b82da6f537b2bd43da86d9fea1d43fa9ecfba87d50db3fd4f45753b637f74e9f7d3717e28dc5f59fea78d3ea1d46dd875d3476e57659ba1ecf69eecb6b0dcf7633536d3ba73f74dcb766b23665eba68edcaece7a8793ba9bb4aec66d2bb2db9cd99ee8fb29da3c9db33ea1e8ecf5d42d39b74ecbe8cd3da97705d34fa368ed2bb67dcc75d326fd0f29ed0766fd97e9f6ccfb4b8bf20edebb059436cfd50fa76e8fb3990b24ed23709b (by decide +kernel))
    (s 96 (k 7 11 0x7dd52f9c765bea5fa3db775f7b2df52da7ed4ba69f65d2bba6ed1f69b177e874b6cbbafd903683d4ac5df4fdb5ed6bb09f52ea6f59773dd8fdd97507e8df50dc16dfb33edfbb1fd82dc7f657f05f4ddc7f50327e84da26df7a9fd96f9f75cf6a5f7cdc57d43b29f7dfc5ee57af9f3eea7f4ef6f9f41ea7e96fa96e2b6dda1369db (by decide +kernel))
    (k 8 12 0x127b15f7ed05a3bb51f8eed47d1771dd44fa76e2bf1dd8eea76d4be87d4ddc57df3693d7aec5e53dc5f59f717d67fdd6d4fa89927457d176d5d7cc89d8bda76debaf5d9edc6edfb71dd9aec7eb7db3f54f0ded27a9fb8eeb2fd9fb43d7cdc77e3f775b65ea4e65eb3eec76f9d26d15d3fda975cff1dd9bdc5763bf43b49dd4745be8194f681d55d439aff79d7cd1db44da2ee0b715d8aea7ee2f27754bf35b46ec7f5bb689f4feccfe3f276e4be9fda6fc56df368dd4fed36dafa9f93fb25a5773db82da975cfb87f7cdb2f723a89b4ed1bdaafa4ee2b67dd9ef9a7d97ea199f6a7a87a87d8afb3e33dd0f64b733da1d39b8fdc76e136b5b (by decide +kernel)))))
    (s 101 (s 115 (k 7 11 0x21f63becff5cec7ee3baf5f5cd33b8fed476b725ed0fa93fb1fc56d834a763ff1da3bb51b60ec96e87761d90cbdd4dfae6a8dc774fbe8f917723b80dcf762b24fd0333f63ba8fa6bea1b5edb3f527f35d4ffdef56be9f95b24ee0b76bd60cb595b206d9fa9fd47fa175076cffa8d87753b4774ff6a1b5edcced03ac193b40760bb1fb55da5f63beadd82da4ee87709b (by decide +kernel))
    (k 8 13 0x3d760fb37d9ad39f99fc26d7b767d5ef9f769b2f7d071e750f1f6b3faf7d3f763d7eecb69ad59a5bb2fb9cda46e0f6c1d8dea46d1fa9bb5efc06e476b5d91ed9e5eda1f51746e5afca75332f6e03733d9bc4b8cf24fe9bab5927e7dd48d35b5edc26e3b68dd4aeafed13af5927b1dd95dc26d6b751d91e9aed3ff01f50e99e7ad23d91ecb6e57ac1b4ddcd7727f1dd50dcafe136cfba3ea5f63bf51b84ea86e3bb51f4fec26e67687d3ee97fd3f753fa3d2bb96e97fd73f23b49daf6e6ba93a0328763f715d3fe9e750f65fb5cfd1edebacfbb5ea4e7afd1f57371fd95e967d5b24ee13743b2febd7d3fa5fa2beb9b91daaee0b715d8eea4fe7baada47691b4eec6e67fc5667ec565ad23b7edc6762bb47b4ceb3ed2facfa53693d8dfa5fe37acfb8ad2fb4eec6e48fa6e5ac97d4dcadb91dc06ccfa8b933abd9eb6bdd67fa6ee0b6d5b (by decide +kernel)))
    (s 95 (s 125 (k 7 8 0xb3b6bd48da5f6d7e6bf4fda474d7f4795771dd80d1dd48da9754ba77b8de9e64bda7ed27719da4ec4ed57b15f52d1db89eb17e9bea5d94ec4fd2369db97da97537a59b4eea77557691b2dea7652c6bf4fdc5edab71bd52fa4e4ffcb763b4a7e83a93f8ada46d23a93f5eea4e6afce64fdd1ed23ad5f52cd5d52c9db6cca5d4ffb16e5f6f9b (by decide +kernel))
    (s 137 (k 7 11 0x1ebafd8d3ac5f95f9ffd23a93b55fc16e0baa594ba91f49db1754ba91b8aea0e37fc5e95f9fed576abd3efb17d7be8bd3efb17d2769fb7cdc5f657e8bd97c93f8ae9f7d27eabb48dca74fba77927f31b39ebd7517e7db62da7edab715d82cabf99ea77517f47b48dca75b34e6d13a8bf49ecc6d3f6e7b (by decide +kernel))
    (k 8 13 0x253b5bd49d4b93ff15b8aebf6d8bb67a03691da4fa4e8afcf68eed6f523ea5923aa5927691d52cabb97da9762f701b6adc574e7b15f37dd2762bb19b97daf757bb15f52da27523f5bf55da5f663a77fadda7ed73aa5a87f1df52ea46c87b79d3bdc5765325ed3f693b8bdbe6d43b6ba6bf2bf8aebe7d7b27ed7bb1db8eead757b45ece771dd7ced06a9dc5e97cbdd4afb1697ec769ed019ab759b8beca692ebe6ed7699d49ea2ee4b41e84c9dd6cd31f6aea86df3735b48da576d73e7d2bb59f34dbf75aba6bf80da66d23af9f80c81b4dda7f63b41e80d2594b6cfb52ec77e4b4d7523e7dd52dc56e4bb1da5faa5f55eb3fd23a93bb1fcd6e2b729a136e7b (by decide +kernel))))
    (s 103 (k 8 14 0xdfa7ddb1d8dfdebe9d9abb2df82fc1f51bf29d27d05b7adcb7603ea5b62db57603e9f9ebec1b4fec0754b6d5a3fafdb91ec7637fa3f647e97b96ec7652da9763bb15b3eea7fe6b709b8aea6e8cecb68ed59f4afc5648dbe6e2bb09d4ddc5766bb15a0f735d84da46d436bdb8feb57e3b47f5fb717d3eea7fe2bef9b50ea7e73f9f7df3457ce7abdb9adaf754328757b4d6e9ba5da7bb39b9becf639da4ee3b709b8eea3f62f4df63b709b83ca5b5adcbf5fbe9fd92cf9f94c93d3efa3639eaf6e6b709b45ebf7d43b2591b6bd923729d94ec1ee13296d8b71bb (by decide +kernel))
    (k 8 14 0x2b768fe8993fa9db7cec57cfbe9f96b6d9d50ebe64edaf6db3ab9b5aeca689c91d8eea96e2b6f9f56ecd755b4765ada7757b71f93babdf94dc26e37729d96ebefdfb2b64fdbf753bb6df91da4f693b3db91fc57c93a6bf3bfc5edf769fd89daaecffafbf2cebefdeb27ed8371bd80fa8642ec7e4fdc7f5576b5b94eae696fd6758be79b91ea4fd3f22f573f09d49fc7e4bc9f98b6abb89dc16cfbaadf52cfbd2debee38da7ee13a97927f57d4ed35a13f179f7715d3cfc5753b723b55dcb75f7e6993fec1b8bec57e5f24fe9bb15f8fd13f4fdcbf527f1f9576b9b7cda9760ba89b7cea7fd3b6add4ffa264ec8bb84ec6ee3bb1bf52ec7e44fc17e276b5b8deae6dcf6d7b (by decide +kernel)))))))
    (s 115 (s 133 (s 143 (s 89 (k 7 12 0x2b766b4d761b216d13acfa0b731dc1d09d5edc7755b13f733749d56ecdee0360ee93abdbb0db56e5bb499ebab5a1b735d50ec37d43a8fa6b75bb5cebd65efcd69aeb567ad2db65eae68eddc6c7b69fd47cd99eba91b9ded06e53a99923f5bf47eceef47741da4d83b29dd2766b306e7367dd8ec9bf48d05d5cdcd770f735d44ecf6e3b52766fb4999fe9faa772db34dae75836f3b (by decide +kernel))
    (k 8 11 0x1d3b3bfb1d35f8deadf5eb691d6adcb6d73b39f76dae75573a756f70db65ea2eb5fc6ea4cedd9ed21b6aed269ed39d76da26e636c9d45cc9d3ffa6eea7a9faa3f39dadfa776ef73bb5fdd4f677e8fd89cbdf45daaede7abf973af5d35f8becef6d9d3bfd8ede7abda5bf49b5bda96eefaa18fbabff45daf75eb3b65feb2e96dd2682ee4fe83ebda6b69fba9e9fe43ea7ef27edbb60d9af4d7aa1b5aeb276b7b35b5edd8f4afe9bf4deb27ea7751b4aeaf7e6bea1b31dcd754ba6bf5efcb6e3b4369cebd7d97a87b29e99f57f695da4c6bb52dd46f2fa8ff8eec3652f9aee7769fb3eea7f4fbe53b48e8e754b6a5d29da3eccfa9f8fbe95d9afaf7d2368dd52d9aecdfa87d96ece7603657b5eda6ed176cfb (by decide +kernel)))
    (s 137 (k 7 11 0x9dd52eb6676cb7b3bed4650c83d3ee9dede72aed83aab9e757ecff689d76ed27d97747d3bcabb60ea1fd73297513ea5d4edacee63a89957751b45c43d41fce7487e77b48ecf6b8d4dfadece6ce7b21bbfda0f61ba77b44fd4f6a7ab9b76e9cec831aee9f6b7b4fdc376a3ea1913ac9a63f31d5bca1ac36d5b98ecc760bb71b4fdc57643436a3dd36e63b3d903af5b6ceacfe93ad5f98dcb6e9bb4dd52dc36e736bfb (by decide +kernel))
    (s 155 (s 134 (k 7 11 0x197a7d913b35d4efaced236b3d5cda3f567abfb5eeace67da6ed97a7d8dba8993bab3b48daf75932e6d1fa9dd44cbfb59eaf667da6ec4f67dd46c77d5adab629da3759723fd67a91f59ea265cdacf54b69fb4dec6f54b6cfbadda275b354759768bd4fed46dd36bfd44fa6f59f76bd4ffc8ee37669b4dead645ea9753f6b7b74eb27d4bb39b5fdba76732fff1fa7793f32ef2774dd65f99757b4e6ea767fb (by decide +kernel))
    (k 7 12 0x91d67eca667eacfde7f09daadc16d93a9ddaadc56ea76d5da6ea96e2bf49b46eaf64ffa0f5673ced1ba91b46eb6757b6a5b8deaf66cea96e3b735b94eba7d9327757fee9f6accbaab6bdd96c81fa6ed9698dce6ea7ec9d3ec81d64d399d3715d52eaff57b33ed0371baab69bd3ffcb645eadeaafd36e63749b67ea0763b6cfd64db2f60bf51d60ce9b4fdd576a76b7d8ecc9a47735b7ada2f4fbb3998320ed7bad5f60c81d45faf7e9368fb5bd39dc5ece647dafee0bb2dfa4c3dd34cc19e7ebdd6adcd6d67701b (by decide +kernel)))
    (s 167 (k 7 11 0x94ea576a36d9a6bead99fab7a9b6cfd9afc27d03b0599726ee7b735d9aea7ee3bb17b9aea0e59d9f766be67d8ec8dd41daced176a1973b35d65da26e83aa5f35fa97567e81b8aea074fb681d59da2ed43276deb69fd5bc6bdb6fbd7ddb476bcdc5f537a8bb67fd56e036bfd4dd87f3cfa2e9aea6e38fba6d73a8397fabdd67dad676ea96d37683d5cd69d5cd71b67ede6aceda6d37b5fbaddacee7370db (by decide +kernel))
    (k 8 13 0x3bee4f747e8dd4ecb3b47dcc7727ebfbabecc69cec36d67ab9f43d51b7aed27d83ef5d86d15b4eea3febf52753bb0dbc9dacee7769fb67eae757ba9193f77fb6dee4fe77457677e9fb3bda7f6ffecf923b49b80fdef53f436d1f6a9d33f9be84ea86cd7af5d37dceed9fe7dd52c6bf67fcefd07b0dd52ec06cd777fb9dec376dfeb7fa6dd7f56fa53d86dd6760376fb9cd9ded3f6d9d65d3da53a9197b4d7e2f56760b5bee7bb059abf75d9afce6d9f701b4eecefea326f54bb51b46dc36d1f6b3b65eaf7e93ab3937f3dba6eb3fd674e762f32f67b2f69adcc6d27abdd3efba7517e91b60cb3a6b69fd5cce9d41dd57e5ba81f9cda96e7bab3993749b7ada3f67bab3aabb3dad76d5bc8ed57d6755754ba8fb9aeacee9366bdaafaf7567753b9cdc06d7f75bb (by decide +kernel))))))
    (s 137 (s 63 (s 124 (k 6 11 0x2e755bac3b86eb0753ff15b82cd7b3bec7e79cc394ba9596ff25d5cdc575836d7ba5da7f5072e754b1ded87497673ebfb8ddb0f5dbb0dd8ad37b56ea5638daff54bac3b4edb5ed17679d56fafe4ddbb74fbaa58efeadb6cec7e92cf3ba0ec97e736abb (by decide +kernel))
    (k 8 14 0x26fb1ff65fa5f63feab93f6a5d3ec71fa3da975b3ef3b61ec97e373b75176d7b5eecb7e87aedb8fec56d6f4b75131f754b72fd8ada2ee036add82fadf65b701abfb2fa2b6add6bd29a3f709b55ec7fe5fa8bf45eaae5bdc06e53b39b7add1765b4b754bf4bd8fcc1b76db5762b701f94ece694ed0680dbd6e936a5d76fca6a0ebd6e43725d5afc0754bf5bf61da6ea5ebb7507725d50c77b5fcabb8bda17697537e9bb51f45d31b98ec56d3fa45f3cc89f98ec6eb7ed6f63f643ba6ecc63cda5ee8bb319dbf0194b705b8debb7e7349757baa58ef6adb55eadfd4ba8bb80dcbee03aeda2f70db (by decide +kernel)))
    (s 79 (k 8 13 0x5ee9c7de7b39997546e73ad596f715d60ccbf6bc8bb45ec968bd05f45ec97e373e6cefa7da7ba71b46d0db65ea3756f6abd65c8dd5bdd2ecdf19f5f3f05a4bf0dda0ed1e7cdc6ee3f66bb76dc1769350767b72dd9ed05f86da5754b2cf54bef5da4fcb6e7b176cfb29761b715ba4ec8767b68d8fb43680da2f62f55f60368dd86dd07517497e373e6ddb689b45e9c76b7e6bf5cda374efb5bb45cc1b5ae89f4d3256d731afd6f725d45c7dd8afc17e5ba7da5371bb5fdae74fba91917725997693b76eb5fd731af637296ce3ecbd59c63b39eae640e92f62fa4fb38da96c3b6a5d8dd15f86cf9b7aec3655ec5f63fb41b2dd98f63ff3d9afb4df99dd7edf3725b55ea275f31f7d7f637d2ded1f49f75bb38fb5ed1769db (by decide +kernel))
    (s 95 (k 8 12 0x2af52ba8bb6bfb2660ec06e37abdd21da6f567679d5eec6ed7ba43b7cdb66cc7a99f76fc6f54b6b7d6afc575db296d37ab3f80ec6e33fd4ec5f75bb76ec36a9face48e9f686ec06cfbaedb76e90ed17747b9eeace80fcced53aa5a0bf2df92ebe7e033b6e8fb05a1b71fb44dc6f5f3f47f55eccedebb53f8bcc3d48d099eb22ee4b49768fb15b7cd9c6d17b01f61eae664d98ed67a6ffadfbb7683f29a3f69bb4edbe76032074872ae4ae9ded97a8b993715d60cc1d6bfa2ee03663b13ec975f318ee97aabf8bdb5f523a7db45da4763fe59917ad7b3bda2f4df671b45ebd74d3ec392322fe371ded6f693b (by decide +kernel))
    (s 55 (k 7 10 0x6cece75e73cf517671d35fc975376d9ba0e96fc7be9db8fdbb76a7ad9badfc6f5ebab9d52d79b31e9dfddb677d6cdd6ee5f72dd52ec6e5aea964ddb66d37b25d4dfa2ed93b01923a63b3bdbb6e3f6b7b4eea2f4af69bf56ec068afd4753b22e52d9aed4ba93f45fb6753b26ee03b15fa9e9deadfa2e52d9aee5f6c3b (by decide +kernel))
    (k 8 11 0x123d65f91fe03ab7f41ccba9f6c1d5bfa3762f70dd5bfdefe3775bd8bfaaee67b01d4ec9dd84dd6ecd7a89f5bda2edaf6cbd21fd6f557f09d55fd0ec87a8bf86d9c6ddba89d76d0db45faaf5436a9b91ec376f7e85ab76b7b3bd8bf50f26f69bac9937f5bb8dc77ba3e98fcefe8b957697d92e98fd371ded97717d4ceb0e31daae50ec6edaf63fb92ea5fdaf26f54ba89d5cd9aed6f6d7d5ce9afcf3a51d2bda6ed6f663b8debd76b7ebdd5cfa468dda975b3eed9376b7b3bd98f5afb0196f677d31eade35dd2ee0bb298afab787b6d9da2da6ed0facbb59d92f52fa63bc5eddfd53a77f45daaeeefa97997741d43fa1f5e7697d43c4bb31cb3b27db2f62ba79937e6b8d7a89f79c77b5bdb2f56f3ce5aeade6bdb5f52fed7d35fbcf5376b7b31daaf4a7ab7b3bdd4ed57ab5d4dfcf7e0bb0db44fc6f593eedb5bda2ec7f71fb (by decide +kernel))))))
    (s 134 (s 145 (k 7 11 0x115d61fa6fdb3ab3b76ec065efd6f5b753ee03ab7f27fb5ed33a51d27da4f50f6a199772fb5eea9664d1bd9bfa26d2722f65feb5d35eaf6d97701b4dec6fcefe8b987e6bd5cccbb76da3ee6faa5f49cd9a6fab38d7ab3f6cdba6effad9d9bdc6ed0fabdf49d15daded5ee03697d76db2ed3f737d9eebd74fb72fd47d438bbb37b43dd4f51726ed9773bd6bfb2750fecbb5adcbf54ba8bf8edd47677297daf6c3b9ded0f5076f5d4eecefd17296eb777bd2dc8ba6f67dd40ecc643db2ed676cfb (by decide +kernel))
    (s 141 (s 103 (k 6 9 0x277b1796bf17d8efa3fe8769bd5acd7f50c8fd4dec7ee73b51f6bd9c6eb767fd5efcef4e7743d8efb0ee3ba9bb65dd0f557e9bd4dea96d7f6d7d52cb5b92dcf763bea1d54eaffc9f77bb5aea4f6ab4f68eda6f54b326d176b5d3efb5e5fea96d3f737b (by decide +kernel))
    (k 8 12 0x8fd5fea46d7fa9bb61eae64efa3756f35fd6b689b4bed6f47f4bee4bab999323ee4bac996f27ed0ba9baff2ae47fd0ecffa8d8efa9bb4bfb2eddb6a9d74d35f52fd6f54bab7b76dd6f677b25b64da974ffb73bb9ec96d7f691da3faf7e77ac9b4fec27d3bac9b9adaaf51fe9f923f2fd4ddbb6d9769fd5fee6e64dd7f593ead917e9f8ffec3da6fdbfc8773bb44eb27d6ba9dba8ecefe9b296eb7ac9d3fdaf6e6b737b8add1f53bb35ba8ecd7e2b6add48c9ba4babfb7cdd1f4a7b35ba9ed469afc56e2baa5fb0fc97d7fb37b92ecd65cdbe6c87759d96fc17df3b39fa3dd5751bb63ba9d35baddcd756bab799724ed1bac9d5ada26eebb69facd35facece6e7b3b6d2f71fb (by decide +kernel)))
    (k 7 11 0x33f65be8fd3fc8fd3fc6db4edc0764ba9dbb9fafedb3acf93bf43b4deaf676fcef56ba7fb59d5bf8adb6ee6fa89d5afade8eea6eeb7751d28cd9d59fd66eb7f39b8eed1e9dcb5d4deab6e13aa5d74dc2754b456c5f753b92d907593a7fb5bd5bf52fadf4cbeb9d48dbe6df3a9bb38ea1fc9fe4fd44d93f4df276d67743b59ea3f53bf05d76c97b64ec27d3733ee4bb15b9dda6f6a7a97b4eeb3e59dd0ed9771fb (by decide +kernel))))
    (s 128 (s 145 (k 7 9 0x22f56f23f66f6cfd49d21a3bed7b76eb5f66bf1db52fb5f65ff15b61dd6f68f22e90edbed17aad93b77fd17fcefe77b7ff9ceadf6ff75bb35da7ed37b5bda1d4bb3cec269dda0766fe8bb67dacee87a87d45dd4f67bab3ba1c47fa9ea1f4fbe8bba7db3ee43b4ff31fcd76a3657dbffb3ea8cb3b35eaf7cd3e39d35cbdf5ac81b45da3ee2bb8b8fbe6bd60cb991f6cfd9afc869dfaced3f6cbb (by decide +kernel))
    (k 8 12 0x2ff6a3f2fd52fc9682c8ff52ec5753b6d7b5eea976abb25a2b69db5fdceed9fab3aa7b51b82ec8692dc57683f1d973a91a6b733bb0ec96aced26d3bb6fdb5d87fadfd66e0b4d6d3bb21b9ddb2eedbb3da0b30759f476d17a9ff97cc1f4eecf6b4dc174fbeb5d9edcef63b6cfbc5dd0767bf69f8eec5e3ffa2f53f6c1bbfda7753fe8bf60fa3f633b6bb1dea3e84e9af58369fba5db3eea3b09f46ea2ed7becff4ddd3ec77a8f99fa83b82eb3fd67735d45cbdf67fdbf4ff49751babdf45db3eed769bbb9ea2fdafe6fd82ea2ed6774bb41eb07d3fab3bb7fcf76335cf7274d7e3b6cfb9ddcdeee7b49da9cb3b3beaaee6ba9df96cb3d5eeb3ecdfab7bb1da6ed1fa6bd47cabb67ed4fd3778bb5eeb3fe43b85d9adaced83aabb45eb3fe6bb35d96eddea0dd4ed6769bbb5dd6766babdf90dceee3f6f3b (by decide +kernel)))
    (s 132 (s 103 (k 7 12 0xadeb0fea7ac3a77749d8cea37517eb5f92de2ee8fb35af72cfe93ab3d92dd2ee93b6bd92daf64ddd3ed07b3d877a8bf47fb5f5afa8bb59dd2ed07a81d59dceee0bab3f5ec9bb9bdbcee7bb19a4b4976e773dd9eecd7d3bf25b8cd19d92d5bb65dd375abf31f8cd53dadfc96daf6a5d9dfc575f36a5d4feaf6dd3f51d9ed25b9adcdee93b15f5efcf68fdc6ed37abdf9deaced93a71917ecbfa7dd27543537debed5d5acbda6b72da6371dd8ad19b65ed37e9354754bb15b9adcd763b566e6f723b (by decide +kernel))
    (k 8 12 0x92e9dfd7ba9bb8eed4e65dc7fe8fac9a6f51f63f6b7da4ec5e4fdb5ee93b35ae771fda9da9766facb95b6c3b8ddb6f69bb1d96bb35f9edc6ed3faa5f7afc8ee5ba81d92ece67cdb6fe3b71fb44db5f65facbb82ec776e771dd52f9feaddc6fd7f695d5aeade5fcf5b94dae767b4b76a7ecbb60eae69ecb5d40edc6e3b6c1d5ccd7b43ec77d976dbb8fda4ee33b25a6f3cfe6baf5f91dcf764bb73b64eb2ece3aabf6bdcd766f71bf7aec6691dc56e2bb23a73ab3b94dd4f62bb53a534975f371bb60ebe68efa475934efd2bb259f3476debb5bf9cfca6d036cbd9dfca68dd9ff687b299572f638cf9d31d9ded3fab3ba3db6ee3f69db (by decide +kernel)))
    (s 130 (s 143 (k 8 13 0xa1ea7f5276c1d2dc67fa1fa26e77af9d52d43b44e91752b6719836b5a87ab9b3fdba75dba9fab7a93f56da975b3e898b7725b5ce96e7cfadf55bb51b96ca5b52e9ff68b6c1ba1d9decf3af9a4bac1a7b689f59dc775db1e7523b1d87f689b5cec77cff69bb92e8ef51f33f52be6bb92ea2659ddaeea7ab7d5cc79fbdd9bf513a67b59faf759fe8bbb5da6ecefb6b94baa9d3bfa3e44da4ec5dd4f6d71aed57679d9eea26e776f3ba5ed0ea5ed0e6bde1753fb8594bf51f5cea7feb372db49eab6df372dd45ed07eab791aabb2da87f5bbaaecb65cdbb755b50767757ee4b753b8aebb757b4f762b2f6b1dd4e4fdae76a7eb9d76dcdf59fe8f97b691b60eb3e9efcdf59febdb79dcd6e37689da1eceea9ed07d1f1ffe4b6b9b3feab7d376cbb (by decide +kernel))
    (k 6 10 0x4c764b1ff5b7725d90fbcedafb35f8aeb5f54b24667dcd7e6f6a1d67fd0edeb5a754baaddb4dae6d6bb5bf7cc93d52db66d4ba91987a9188b6bfd52fa4649db3ee4b71bb (by decide +kernel)))
    (k 6 10 0x4bf68fa9f97fb37b8ddaff543496d27b53d96da97d7bac995b297effb41f5eed26ce3ebdda4fa7771ba6df38dd06d7fb35b4ada46e3771fb6cea97d9fb5bf8aeafee376f3a4bf29d67ceda33717b (by decide +kernel))))))))
    (s 121 (s 91 (s 143 (s 125 (k 7 10 0x1ff5bbe77d76d9975bbeb5a3b685d6ef9e752be95d35dbb6d73735d98fcb760f707d3bdbb7d8b246e17a67f44ed8ee37377e43b63f60cbddaadca7653ac1ba2dbb6ee7a8b8d7a8bac76c1a3b70bd85ed67e93f39dacd35b6edb6e96da96d8badbaefb0ba3b477517a95b5cda474db21698f95eddb69bb (by decide +kernel))
    (s 85 (k 5 8 0x2d7b13f6dcd7ac7a23a0bb07ac7b8bb5cea968dddced4bb8bf1ff97e89d9decffa898bff6bf3bc6bb (by decide +kernel))
    (k 8 15 0x33f603e9bf5ce9afd6717f53776bb67eb7683c79f4de95fc7f27e45dceed37aa59bb4b652ebe682dcd7573e65fa9ed3e48dbf6e37691d8dfe2f5674ce1deace45da2f54ba51b3ced66ce3ab38bff63a5b69bba0ec975734d6e37705b83cd9d9df9af6376918d7ab3973e6bd52dacf66beedd90dbe64ddc16d53b3bf83da6f683b25f96d1bb89d9bee77ab3d48fc6ee7bb41ad7f3b9aff31d52cedb92fa9752b695d52cb9b82da2f677f07b2ddd7eea7ad7f48ed4ff1726ee774f766bf1bb7efa075aff75d9ad1dd96cd9bc5c9bb7eeb762dfceee37406ed7b33917adbab3f4194bb51b7cdacf53ff51d7cdcf7683735b90d05b0de9dfeafb538eff13b4dcfdd8ed2d94ba7ff6edacee17737b4fea9635fb775676a5d4ff9afd6746ed0baa59d3217603f059db6b3937697b (by decide +kernel))))
    (s 79 (k 8 11 0x6cebef637316df7ac5f7dec1f5af6edb3fdc6f5b3ec5d59dd4758beeda0f6edd62ebb754b72db80ea97d7b6fbb35dae758ba57f48fc9760bf0194b6b3b48ec6662fa0f5db6fbb60eb17ed3b01f9dd9a7ddbac590b679d59ec6edb36d7bb7dd2f58bb23b91ec274b7f4bb83d9afd8bb3ba133f7677f3bd83d9aee0fb3bd6bda2ed07719d84ceddc7c77b6eeb169ddaf67ddccece3a779732e760f729d48ea5e76dc4ed1baedd4ada2f4cbf09d38f96ed8b6d7b49dae7613aa5b2be9be89db1754b41ee27a89d98fa974d76fbb2fd9af4dfb13b48e9e7e1329757b53edf7677b4aeae7e0babda3b3a7e5ba6bf83d917487e5fa2772dd1cfc267dda96d07691d1ceb77653e8d8ff71dd34da96d6770bb (by decide +kernel))
    (s 103 (s 131 (k 6 11 0x4b757ba9394ba5f9271aee5bb09f92ca18d7e87d41d9bf56765bba5d96f54bf0bb59ec8e76ea0ee5bad9b5eeb7640db17507aedb6bf9a751bec1a13296cd773bb (by decide +kernel))
    (k 8 12 0x3cecefe03e91d52c83fa5d0bb8ceaf7e13683d6cc83d91d3bf80dca767beb5a1375fd80ec0750bf09b6cea868cda0ee03b23bc5dc27613b1d8b773dd91dc07e5bac5f84fcc6ce3a5ba132d75fb719bb9db5ee0baa1d42c87f84ddcf52ba3bb41c91ba4eb668cfc6f603735d82dc97543eb5f46ecb7d17ec5b84db5ed23b19a6bb05b52eb165ed09b98ec2ed67695d8cfcd760b765da9d2df62fa968ceaf6e13731d85dd2758bb49f45dcb757b2f75b3566ea7701b4ddd3ed2baa1b17f73a3bb1ba1346f74763bf43ea2fee76a7b7eeb1757b246dbbac590f73bd8dc69d1ee9fee1770bd82dc2652dacee0bb09aa7ab39afab3a3b701f84d3bb74eacfe176a5d7eecefcff35ed17691d6bd83dabfc8fe0b6dbb41dcf765b427d8bf3dd96fa167eda17543416e0badbb8dea17e37aa5b6cdc07617376d37737b (by decide +kernel)))
    (s 63 (k 7 13 0x10bd59fbb75dbb2db42cfbb83ca5f61cc1d59cc1d59cfdb52ec16e0f40754bb079db68bd8bcc5b7ddb5eddbab39b7e5fd98fc1e45ec5e62dbeedafeb3d8dc678cbafbf76d9a75f336751b6c5b52dc4f5f730eebf6e9d59ec6760341682ecc7d8310ed6741e41da175dbec58d3efbb6bda87627eabf50ebeecbfeddd62cb3b43daf762faedb32eaf634fd4ed0ba89d41cd9b46db67667476db3abd967b57b42eb77e53e738ef70bb52d9bf50ba85d3bdbeed8774fb (by decide +kernel))
    (s 55 (k 7 11 0x83d2febefe8f685d50d0bb85ebef68f657b60ec1e52c6bb76fdbf4b7e8df96fa6f51bebdb60ecc68bfd1f6171deddb6c5b4deacf60f1aed67a79d35ddbee8f21763719ea0ea17cf370bb6cdd5f543eedda4dc2fc97a6ba376e9dc9e9b7cbf4c6e17addb8bec8ed3769bd82d29d84db6ed4f707d35fc1f6df7479f7a57a0fafbda3d9aeddb69bd82ebee61c8bd52d9aee0fb6fb7dec4ea3db16cd7aeda37edba0bb37a2726ed4f75fb (by decide +kernel))
    (k 7 11 0x237a839f7eedf8dea9662dae7633b01d8dda6ecaf69bd6cf9aee37ac5d59da875dbf19d89d17d80db16b2dc4f6836fbba3daaf60fe8dd8ecfbb60ebf7e03467e0b40761369bb99dba760bb09a63b09f98ecded37633b7eec5e4dfa6f5fbb058ef6dbb91da9ed23b4bd7dc85b50d8bda5c77b5eeba6e0faed957366ea7b31d8bdc6f4ef6e994baed957366c83731d3cec1ecb7731d4afa6fd7319f637296dbb70bb (by decide +kernel)))))))
    (s 103 (s 131 (k 8 12 0x5bd47ed27e4765bd5eed7fe4763bb6beacef1fabdf99faf76a7683b52ea3fd7be9dd84cb5b52ea776132d6d07701d48fa966bcb3b5aeaceb2ea4eddbb2ff52ec96e135ced176a9d62fad642ea37d1babd98b6b39236f9d5acbda136b5d49faf65aea37d17709acfa8b927ec1b52d9aee976a5d52eb66e3fac597b4d6e5b297517a6bf5adb0e6edc2ed7bab59672f7507f6796712edbba8bb5eeace6cdb77507abdb41eb06d67206d1fb739876bdd96c8dd84d65d62dc96cf3ac1aa7e8dd60c8bb76da97587eddb35dceed4faedf62fbb76bfb1ff96daf6c67b49abff21aa3b51d5afd2ee4b6d7b6eea765afe67517e9da3fa8bd4fdc2e96ddded67b25d5ada36ebfb1ff60da96d4bb31d47f99f4f3a3bf47ddcf4cfe8df60c6bb23dd7ed43b83f47cedd9cfa9ed83a5df35fe6ecdf6a5d9cea9ee6f6c3b6becd7e1372bb (by decide +kernel))
    (s 132 (k 8 12 0x125d5eec66e4bb49a93a9bd53da6f63b406d7b685a9f693d5ed1df92d51d99d19b9bd91f57bf51d5efa6ed7bb01fa3c59f59daf763bec5d52ea26e6ff47a5b669b96ed4763b719b5eea6fd8372bb92ed2765b2cfe4bf4fb60ec17e93b49d9dc83b8cea9ed6b69bd8eecf7ea320ee6bb49b53cbdb95db6ee63b51f9ecc1d9eed27d7b723d46fc2f58bb19b5edb0653dcd76a3f47a7b2cee9f6c1d96eaf766b749b9eeacfe4b72bb61ea9760bb2bf2fdc1766b4ce9aecf6c776bdb8dec2e53da87583f3bd62ea5e3edd4752f296d7b683b3fec774d368dd52d51b96ecf6d67737b74d9f7567e93d95ecde41ca1b60dcdf50bea9f46ea17d532ced27ac1b6adcc7517b2b927f35b92d6df50ea3754f73db35ea6e49ecdf697ec191b68bb46ed1fe5772db62d9f766bf4da7b5375abf49b92ea86d6b6d7b (by decide +kernel))
    (s 133 (k 8 12 0x171d34d01f34ecc6d7baa7fa4d49d5eeace6edcc6ea7a8b937f01ba7dcd757be9bf42eaf659da6f50747754bb2db59db66e0ba91f9ae9ffe3ba69b52dacfe6bb05f8ec83b74da2f57be9bf37ea974ff6b3b6edcded8ba9bf35cb38d7ab3a5bac1f59ca5b96ed27dabaa7b4ddd7ed23a9f94bb1dd52fb6634daced83a638afa699676bdd6cda6ee6f71fb60eb1662ead647da87673b2db53dd4f65bec197ba9b8af68794fa9bf52cbdf5acc1b37683b82eb776eb6bdf62cddd5ecd5d60d9e6acecb7e9369bbaced27d1f4e74dfe8f94f6c3ba6ec169dec76d2bb499bb4b6d4b75fb5eeaf763b679d5ef9a64ad01da8da8754f306d67b05aabac591f29e61dcb6dab6bdd59c959bb751d59ec1696db66e6f72bb (by decide +kernel))
    (s 128 (k 8 13 0x12fd4fd2bd90de1f677ea7d9cea6ee9f6b3d6afcf7e5b35767bf8bb94ecb7d83a9bf6bd3dba7db57677e8bd53eacee83737ba4da5f68feb3d48fa5f66f26ee8372bb8dda97587f45d46fcf66afacecb7aa5f62d37d60ed26e5372db6ccedd53cb59afac1b49dd4f537f4ff9eecb69bdcae5edc66d4bad9f52ecefe6fad7f49db06e37a8fd52ecaed276b5b52ea9765b725d52fb66d6768fd48fa9752b22f537ed5b4cdd475333568cdbf7533366d7b71db1bea4635fcd76c7f21d9dda6ed0fb2bd25dad74e3e6bb43e9e759369bb4decaf4cfe9bd2bdacee77b1df52fb5e5ad96eee76c1da9fa975af5575fbf05da9fcb6d3776bb45eacfd7baddab3721a7771ba6f71bd48ec6f5376bdb35ea7fe57306d2f71fb (by decide +kernel))
    (s 130 (k 8 12 0x1afb35f59eaf6a8eb0f67b71bf9adb6f6a7737b50eb5fe434c6db3b53d6cec76e9f721d9eed468ddcdee4b735d92ed06d17b25a83eedb3eea37d2f2f75236a5a8f737dacfa4f57b725987a9bd6afb0eacda86e7b741d96d33927b57dacdc6fd6baa1f60dcf6e3b6eddabd75f90dcaed7baa5943a3392f2d66bdad763ba3392f2964dcc1bc8dcaf52326e46fb07657e919372d7537ac5d5ad2bbc0ddcec8f69bd37da47657e9b92f6a7b54ea976a736fd23aa5a376b3b5ad25b2fead74b76d7f45eb0645ee2ed3772dd60ecf6d67ab3d8ed9bf6f32f6ea76c1d4dfccedb76b3da0ebe6dafab393febdda0dbe69adc6ee6f71fb (by decide +kernel))
    (k 7 10 0x49ea775b32ced8b2d66bfacf57bac5b48dc975b34ee53cc3b59eb0640ecdfd4f277d7b6d5fa7ec7e5efa56cb7a87f53e9a6d3babdb62da6ee63a97d92fe2ee33b3dd45db27693f25ba7dcd767bf37b9ded6766fa8bfc1da9e9adaf75afb35f59da46e93b25a77ebdd9ada6ee3f71bb (by decide +kernel)))))))
    (s 107 (s 143 (s 131 (k 5 7 0x257ab9d76fceeee7eab8c7a999574d765b4aee4baadf46ebb6e7775fb2decee5cebb7e5b4aecefb8bf34ecaed5769fb (by decide +kernel))
    (k 8 13 0x55eb17ea7aabf92db57583b3bb95eb07e3b6b3d4feae642daaf58b6f9b9aeacea9ea7e9afda6d3fab99834c6e376f9d8dc9795751fe276fdb38ec4e52eb66d2fa8df53dd0766f25ea9fd0768fb4192f72bb8eed07d37adba6f753facecd6f0b6c1b56ebf7583671d60fcf7567f3dd60d8ceebf69fd6ceacedb3ab3fafd96ed574ef5fbf3d8d3ec1d46db0763727ed2f769b89ea27d4f2af593737d95ea5ed33aa7b60dc774c3e7dd42c8bf60d3db42ea9ee7ba89b5cdc9755be7dd9edb16df3753d89fd076a75ceebfa5bb92ea9e4ddaae55ed7f6bfb47b45dcdf6f354ee7bb41917f5ff9addaec67b379574df567f6bb6ddde7583eb3daffa5e53dcf75fb2e6e57731b82ddaf63725f5dbefdad3671d1fea7e9bdc6f67725ed83701b (by decide +kernel)))
    (s 79 (s 73 (k 6 8 0x3eec9760f6fbd89fc8ee0bb23f92ebe6d4b1c6ddbaa594ba65b54dc175b3f0193ba8b93ba958f36edb5cdab75f7a95b94f9ff5f7a73b62d9874e71afe036add80c97b3ccc1b (by decide +kernel))
    (k 8 13 0x3b755baa9a476a9d52dace82ec8fe53aa5b83ecbf63373bb76c69b92ea5662f9dee47af9a4bafdb7eec66e4bb07b82cd9ba0ed27c73afb9b37578d3b57d83f8eee77713d19eace7dc97a1378fb7de8cf50710edb3ab3ba7d9fedf3aa598beb9d3cfbb6d8baedd3fda16d5bac594bb23d40e93ece36b5d27fa36d3b671d5cface3cda2754b29758b725d52fad6e3765bd55cfb93beb3d3cda27637657b35ebee4ef9e68dc7fb6cde0ed13aa5d62dace60ebb652ea3754bec1b62dda7633ac5b9dd9a6e37ab3f80fb1642d96f54ba83b4eeda6dfbb05a9b717d7cda7755b2cfd03b17f7cd95ed4baf992f4a756767fb6cddbee13b2bf84eb17ea3aedf84eb16cef749b42ea77e47ac5b8cfcd76cf4be92fc1ee776b9d62d23d8cfcc765745ee0f276d2baedf5cf9e6db3733b (by decide +kernel)))
    (s 71 (k 7 16 0xefb07d8bd09927677d76fcb7cf3aa9f38c93b55d98750bec9f56f96f4efb3bb56e96fe57693b83ec1f55b6a5b33ec6e3bfa2e36e9b74d368dacbf09d6adbe683ec5e11ddb6cd3b238d3b6fa5b71bd6cd93ee2fb07a8374fd84ec1683c8db95daaed8b68dd52d2fd8eca5f6cda865adb675dbb1dd6cd98fe03a6387f6a5b7de9e6a0e98febfb2bb2dda97553e71957693b5cdcef60f4af6976d9d50cd9d53c63f05dcdee77aa5f7ddcaf57310f5b3f1bd3fda96d2f6c5d3bed1fe5b725d50da9751b366d576c3b (by decide +kernel))
    (s 63 (k 8 14 0x227b01d8cfb675db44ed0bb01f8dda5ed4ba83b62ea4fe33e8bd89dbeed67a93d45fcae9bdad7517adb9836fbb41c57bb4ed4fdb3b01f41db07583a43b7ddc5ed83a57f60ec06a3db0763b701d60e927d83aa1b7ddc5ecefaa1a2fac5b35ebee98eb063cdb0ec87705d94fb6659dc1ea7dc4f663af9a77adb8f36c19173f6e0b2675b3aa5b4ce95ed83a93b2fdace6ceb275db707b8becde99c8bd76ec5ecaf6c1d8bfa4ed8bab58bf7079f76c1d7dcfbd8bdc1662ead62fdc1e6deb6659d8cee5bb2bf99cb3d3ccd9b61ebb6d2f75fb (by decide +kernel))
    (k 8 13 0x123d55fb674af6abd60eb0e21dc8ea3d95f647aabb61d33b96ec6f5f72074ef2aedb3667b31eaae25eaae44db0f5733b6d6ba43a5b366d2f6b5d2bcc390bed994f68dd76fab7e47a93917a93f91cadb8cec2769371395ba899b3a8bd49da36e8fac9a53741b55db16e6badb94fa9d933669d52dd0751befbd6dc97b49db06ddbb3bf31ea96d5725f4c7ed9d76c71b48ea2f54f6fdb49dae6d4fa85f6cc89d55db6763bea5b5ad97ed4baab9b3ea5d55c5fb91ebee52fd0752bec5f55d9dee47b67d8dda9758baabb3bda0758ba77f91faaed9315ef07683d8debee52fae766bb5398b6abb3bdbb75b325ee8f701da8fb068cfc0762f6c5d50fd2684dcced5baa9d9dd49dabfc27cefeabb62dc074d736e2fe8eeeaff13da0db06e03a7dd3cfa7676dae6d2778bd4dfad75033264beb0ee37683d5afa4e6dda9ec7f72ff (by decide +kernel))))))
    (k 8 13 0x49765742664ecc7d233e757375ff5ceaf757322698dd576d7f53967737b8fda9fe27b2ba57b73b3feb07e9772bd19dcaf52f697d9afb676171af6cf6f994b6a5d47fcaedabaa5f89da7ece7ad9d76d39b35ed5ee57ea7f37fcd765b42fdf7b338e3a89d6edc4e85d9dee27b25a17a77f5ecd9a036c5d92eb66e03aa5d6cdb76e4bafba5758f65bf0bb76d8e6e5bb5ff95cdddaffceed7badd957757b84c6bb4fddcf60ba77b0742f677677d85faaecd76d9d55ec2fdbb6ed9f773bd35e9bfd5759ee0bb73da0dccf5d34d6edf72dd34fb67e83b05f64ec96ddb75fb95da3ee0f6c3b (by decide +kernel)))))
    (s 109 (s 139 (s 103 (k 8 13 0xbfb3997bf39d5adaf7617b0bd34da96d8369dd4ad05d52fa376133d7d13705d50dbd7513af5f82da56d6f693d7efc1638ea8641dc8e60dc6761b4efd2ba8993b4bf6136f5b82ea86d6b6d7b52e9c7e77f05d50da87647437e3353f4ffe6fdb3ed5fd4320ecaf743b84ec362cea9752b20ed8370bd9cdcaed7b683dadfd0e5eec9750b705d50c85af3745a9f6b7b4ddc8f4cfa3bb8dd1bd42dc8f52b68ddadecae34da3751ba6fb8aebd686ecae42da0ed376bdb95ec262fc8dd34c83f6bdad6d4f735dadfbf761317feb7f3bbb3ece692d41d2bea36f2772bb48ea962bfd0ed03af5f64fbf76134efeb7f43907787b8ee99f507efdd96ec17e4b74fb82ed0ec776fdda4ec174bf6fda9f71dd7ed19b36ec1692d9cee4bb2ba3774bb64ec37dfb416a1ebf69cd65ba1ed06e476b3b (by decide +kernel))
    (s 83 (k 7 11 0x8deacf6976edd8dc97b5ceace64cada476d5d7eece6e57f7fdc1d2bf8ddb6755bb23b2fee6fd673b768725ee4715ee93b318d3eb7d48daf76173b65cdc6ee9f66fb44eca756752ed2f4cf65757ed07b4b92f57e8ddcaf5fba83b64ea0e2fc9b9fbb2bf61da5eedf67fb7aec6fe9bf0bd98dd3fd07b93d86fc57e9775fd8cec364bdcceeb7709d4eeb6757b0fecff436e13ab9d86d95ee8772fb (by decide +kernel))
    (k 8 12 0x4cf447a93b8aebb6afeccedf7a93b3bdcef557b5bf94d0dd99da76ddb13eddbaadd94cb998324ecbf72ff7eed074bf4efe93ed5b94ceda77a8d89720edf7b2dd52fbb6e9f719d86cf5a67f2b927b15fa7d2b9ebb33b8aed6fe5756f5eb4cece7633b4eebb66aea4f583715b7ddd7ecff72ddb1ea0ed3736698ea27df7e83d59dc2ed23b0b9b31beedfafbf85cfbd3bfbef6b74ce85c5fb44db6697da974efe67f60ece7707f2db52fbb7573683b6ce99e5cebef54b6fbd85fd3ed076b3bb0ea167dfbd75f7f5fba7ea0fedfafbb76db5ecff6b7b (by decide +kernel))))
    (s 133 (s 91 (k 8 13 0x48f4bfaf5f52edbfcef72ff7ddcde96ebb652ee0fe6f71fb67ebd769f657d98ccff53fbeeb1da9f6b7f2dd9bdb3fdebb31a6f53eea76cfd5cca7f52ecb75eb737b7dd1bd7afd5f5b35275f7651bacd4fb9cda9f54fb0dba4ea27cbfe7f9f774ffa3da0ee1bb59d6ac79b44ec26ec7b239dba6db37dca754fe89d7ddcbed67a67f53ed6fe53b39f9bdcb6e0ba83d52da5674db3ee37b47a5bb0d9674e7e6f739d44cfbb8fda46df7abdd7acb3d6cdbd75db36637dbd7507eb3f7dc7fba7dcf76b7f59d86fbd6a7dc6f567f599534b69bdb3ee73a89d40de4fdd3a9bd39dd076ab586a9dd2ee73ad9da9dcdee3f71db7aea967ae94654c89b1fea0fe5bb29f52f9decffe85d94d29d4ccf5b44dbeed13b37f44ea67df771fb42ea9754bb29b82c7fb28e99e52fa26d6769fb (by decide +kernel))
    (s 103 (s 96 (k 5 8 0xa1d91ec26cb3b05f8efa6ee6fb37d52fc36d2ba7d94b41754b4deccf32f663ea1d82da1ee57683b (by decide +kernel))
    (s 90 (k 6 8 0xfdd2ed1fd39d99fcbba67f65f9f6d97a7df98eb2fe3f1cee13667d8ef97749328641dbf68fe94fcff4e6d0f737da8ece6d67b0d9174e7d076a5b (by decide +kernel))
    (k 8 13 0x377523a9db64ecae19d51d41db2763b59fe476f5b6ce99fe13297eb3ad9d52f99ed3b6e9b65e9e7e5b4df5034c6b3dbe67edcc751bef5f8fecb7debe81f42da175b3547d4b739b8fec7f523737d8fca5b8dda0748fa69f4ad99fe3ba7db84c69d23d37a57f1d90f695d33fa46e73b2b923a67f19db2763fb1dba5d9e750ff37b8eea1fecfa67b91dacecafb6f993e51f3ed0dd9cec7ec8fb37a6fb39b95dcb6d3768bd46d1ddb0d9a7d17ac9d45c81f96da6ed0f29ee1bb63d8afa5698dcc7567651d96c9bd7ad63b46e97fecf19ee5bb67d33daced37aa7badda875ebe87a1ba51b3ed4fb3eebf754bb39b86d9f75d3737b96e95fd0f4dea9f95f50f58ee0ba5ffd1fcf766f436dd372dda8fa869cdcaed076bdb (by decide +kernel))))
    (k 6 10 0xcbd96fd27e37a5ffa0dcc76976b5d5ecd5f65d37b5ced7fdf3f57d9bed26cff1bebbdb774dff5bbc1dcb76834c75f3327d5b4c75f34e6f176f9d19fb774df787b74ed2ef27687d2fd37f43ece664ec6ecdf6b3b (by decide +kernel))))
    (k 8 13 0x277a9ff5ce9fed57b09b7aea7f4ff276d83b19b94da9754bb49b86c93d8ccb9b76da07587217677e63a5351ed6bafda53ac1bafd9ff5274df4bf356d57b21d9ad3bb7eda7ee2b71fd3bea1642ed0fdfb256daf669d55ed87d4bf1db41da974efe859fba69b4fd9df5eb37642c5fd34d5fb7eea17daba699aba85b9dda2f6133d6d3f6ddda3ed4750371db94ed57503f1db84dc7ed136ddd3bfb5f50b75f8ffe91d8fdd2769be9fba4ecb6a7f99765ba91b97da7e9cec7ee8fb33d4bfd1e97da7e98ece7e3f657b42ea8632ecb7d4bf4bf42c77b4bea0fe77731d9cfc7ecff719ba3eaf7e774bfd3f4ef513683d9dfa863fdc36ddb6b7b (by decide +kernel))))
    (s 125 (s 107 (s 124 (s 151 (k 6 9 0x357557a9fd5fd29b4edcd7527f35d4fdaffd27b35f5cd9af68f5d7ea346762f4b6d6f6edb6cd17d49fa0f4cbf17da4fb6627de0ee831df69bab7b84eaaeeaf6c5b (by decide +kernel))
    (k 8 13 0x2e762bb61f60fae6a3dc5e9deae761bf13a8f6d5d62e9c7e73717b61ddaf6b7b17b5bdc5f727e71d3bfd6ed87ec9d42d17d31ca1b5bdd7ed83b5f92baa5d60dc1f593eb9b49d9c75732aee2ba51f31d37f60ec57d73707d76f9c6d8768fb42e8e74c724ed8ba9dda4fc56ec372dd4eeaaed8bb49f96cb7b49ea764eeb16d8374db60eb17e77f2d98ba59f76eb1642dc5ee93b13b96ec26e7378fd6cecd758b6c5dc7dceedb3ad9d86fd6eebf707b4fdadf62f24f627f19f83c95d5bdd2ed2ba9bb9ad4dd4fe9ff52769db8eca5d8cfc5ea4fc5f65b73b9db729b86eb66d27aa5f60fa7743b4f65bedce2fda4f68ff13b6adc56cd3a95d52c69d50dadecd7aabb9deb664fddbf53ff3bf9dec2767bf4da53747b60ece68bda4ed8b6bfb (by decide +kernel)))
    (s 106 (s 139 (k 7 11 0x5becee9dea7ece74b753fb3bb47daaf557b5bb2ffcbfd13aeda5f23ee6bac5d96dcee3bfbd642c9fb2bdb0f4efe57adfa4fb48ed6fcbf72ff34eb1644fb0fcc71dfd7f6c3d55c8fb21dd37493e95d5bdb0f62ba3f91b2ded0b747d5fcedf5fea76e9bb2ff5fc77d4fdb16e5b75bd62fc5696fc8f62b1e6d1ba9db9ddd27693a89daddca6d8bef5b35d8ef4bf527e2bf3bdbaec57e93663d50f866e9b74fda8c67f8ae9e6e37a85b34ec57cf3f3bb64da1753fe9db4feb17deb67fb (by decide +kernel))
    (k 8 12 0x113d96fa7fd57b1df35ea874ff729b5bdc7769baa1acbef5a5375fba6ec67d6fabff4fd15b9dda4f5eb4b689ed86e5bb09bbfed6fcaff338c7a93b42da7fe47695db2ea4fe3bb3bb80dca769bf4ddabda8696d13b97dd3762728750b51fc7fa8fd5fd43b9ddc56e03b2dda6fd8689da7754baedf4dfd36e33709a5f719d9efa3fd8bb4df55d2fb3cec57d6fb4df9dc85b8aed37e1369fb91dd3f67722f69b723acfb2fd5bda6ee974a6e936c9d91d3bf8dd1dd98d4d913e9fda3fcbe4bda77653eabd80dca7557316e47709badeadf5572a64ed49b96ec27e77ac9b8edd2760327fe9fa9fa7b723bade9df53ff63dbad4dba4d9f766f729b8adcd6e8fb49f8cfaff677abff5fecefd87749b8ada4f66f457e3b72bb (by decide +kernel)))
    (s 118 (s 66 (k 7 12 0x27f58be99d96fa7645c63d22dd0f4d372ff49fa4f4a7f3d93f6bfb28ea76b3e98e1fc49f50d4db40e936a4fc3760fb23a33671b9ddb0ee5fb3b93fa69f8adc5f54b65fd4fd1787702ee63b39987b13a9b72df2fea7e3cdc6e1fdcb768310fcffe4fd97dd0ed33b17a63f0791b6b7b (by decide +kernel))
    (k 8 12 0x2beadfd8715f62f24ed4324f62fa93f64ddff58768fb61ea8758745e3fdd3ed6fb29d61dcb762f6bfb8beaffd73a5ff8be9c7d8b2fee5f67fd3becbed8763bd8bed3ee9ba8bb17e77d45c3bb5fdcc768f62e8dd2fb5bdae7587367e53ac3f96dcbf653f179276bfd61cd9f97eca7e2f24ec0369fba5daaf53faa9b4ccabd8aecb7d1724ed7373bd34fa4e8aeaa6e93aa1b61db0f663b0796f68db98ec1e7eec56d7fe73d49fae6d3b693d8decb64ffa7f4fbb2fb49dae6d2fb17927a9fa2b70797f717d8dd31a0f46f62b6b7b4add376b7b0db49ec6e4bdc6f64773bd96d29a0f6c5b9ad9c754bb01b61f9e75172ffd6f69bb (by decide +kernel)))
    (k 8 11 0x27766be9dd4cda2758be8db94ecee44e9974ff6b7b8decee48ed6fe5beb7b9adaa76b3f5bf9dec06e1b71bd4fc7f96ff15b52dadf6771dfd83b3bf49da97e6fb4bf49fa97e5369dd9dea96e2b71dba6ec075fb691da0fa7766b6fdfb3eb1756b2dee9b715ba6eca7e83b5ba9bb1bb62dbd6e8fb35d52d5bb80d41da1cc5d56d4db3cfd0f53b715b9dda4f51fe77d62fcbee2bb09d62da1753b709d4ec93b4fdc8ecf3a8ba2bea5d44da76a8ec07cd36b7d4fed2f56f67fb7ada7754bf29da6dc8e47eafea1fcef53befdb8ada4ee3b6c9b (by decide +kernel)))))
    (s 95 (s 118 (k 8 12 0x197a89f61fa0756f5be4aea7655dd9ed57ab9f45db0f6d7aabbb3fadf557ab9b45dce6d7bb1fd8fe9bed4b71fda3cb9f55dd1f513b5189b67197bab9b61dcaed27ac3d33da5fd37ac1b97eade4ecc1acfec1d95dce76abb2ff94e997e7369db60c3db44ecae85ecbeb3d99ed4b701b49e91f527e65b44c9df39e997e6be99d32ea4ee2b69df3cea27c7fef9d8ad47b98c95b5cdc2f56f30e8afc7f57b3e6d0ba7fa2fa63f37c9db98da6ed93715d42d49da6fb56d17afdba4ecbed13a9df38e94e4ef94f4fb715b45ea264efd1747318e3ed996e17a7df3cc938fba7993b68992b6b9b42ea775f367dd9afa164bdd2f65bac5f4ed35b42c89b61dce762741e5ed39d8bdaf74d7b0ba97e6fa5b689d94d39f8fd99ed1fa8198372fdb7fd9fe97b2fd9cd49b30fb5767316ed27a53b7cda76d4b69fb (by decide +kernel))
    (s 108 (k 6 8 0x133b01d48d2dd48ecd6e37b15b1cdaf6d33a91d40c91d49dc5766b0e6e2bb07ae36bdb85db0f67319fce3a9fb8aeaf7d236f9b (by decide +kernel))
    (s 116 (k 7 10 0xa4ea4fd6f247e5ba9d93f715f8aea4631ea7ecbfab7b9dec868afb26d4bb15f61dc76d93ac3d1dfd37e8f721d64fa7eadda97523b5bf48ed26dab6c5d3cfc6e9dea7f69369db64dc56d7ba71f8deb5753b6f5f4fea4696dd6ed27a9d93bac9b49ea7648dd26e53717b33ea47503f47b1776f94bac9f40ea9648dd26cd7af5f4feceee6bb6f9ebe6bda3d3bbadda475abe9fd5edcc7593749b2fda975034f7513b1db5bda7754bf5bf34cbdba4eaf661d9c6d93a77d48da4fcefa93f8afa2661da7757b27ed9770bb (by decide +kernel))
    (s 128 (k 6 8 0xabd4fd3bf8efa276c725fd3bb1df8adb0ee2fa6f9872074d7efdd8ec89b5bda6ed6fb63d4bda0753bf17f8ada46cbfb77d9dd987503a5193376db9afc7f6aba4ddb6fddf6ab69dbaaed1660dceee3b6a5b (by decide +kernel))
    (s 79 (k 7 10 0x30f50baa5b8aebf6e3fac38d718edf3b13f61ca58bfafdb48eadece7a7d8c3aa5b31da4ecd7b1dd4eca5ba4eb2e52ec4ecfb6b3d96fc762efadee2fa91f7eda26d4ba89f32ea46e2bb19a67eabd3eeceecd7709d48ecf68adc6649d97ee8fa85da3fd36cfbb2fb3eebe6e2f44ece7a7d92b6c5b (by decide +kernel))
    (k 8 11 0x93d7ac7df49e9dfce76c3967b15927af5ab765fb61ec5665da4f6576a5d45eb0e4eda97557e6f98b6b7d4de9f645d98f56770bb99ecf68acb7d61c89b85ea964edc5751342f673f0993b735b8edd1f587ea5d8ffa57e8faa592bac5b44d49b85dcaeccf709d8ec99a17a95b3ffa6763baa5b49dcf763b3f750be9bb52c89b3beaafd13ac3b31e9be4dda4f513a73f37c85b9ded1fe631ded4b69db64da0748fa5df55dbe7543a8ba27677d85f97ecdf65fd3bfa97cdfec5b5be9af5576fdd8fd0ba17ac3b85eaaecd3689bafeca7e2bf098dba898eff0bf65daf758bf09f8ac8bd98e9dee17f93b8aea7623eb165bd09b99d97ecefb0bda3c8bb3beade7cdc4ed27691b (by decide +kernel)))))))
    (s 97 (s 91 (k 7 10 0x77d62d0bd35c91d76fa4758b677ba7da474dbe77f49fa474efe8d90b3b6d2fad598b6edd42ea474ef6c5b8dc6fb97d9a74cbaa5b3bf9fecafa69f44eb17d13a8db49da0751baedf96f9a6d1ba93b35db1758badd8cb66fd76fa47e5bf09d9dda96cffac5a73b2df76da16cef69fb (by decide +kernel))
    (k 8 13 0x48f677a97b33ec8f643276e73693d4bfa9697dbe758bf1594b46edb3ac5a3baa5f8debf696cc5b38dcb76276e9b4eeb1652ecb7d8bf13b60ecefe47abdb80db56eaba91f97fab759358f67742eee7b5ff7cfb275f3e4fbbddcdf477ea5d48fab66edbb754be91f64c71b3bdcd7573f5ff76fd476dfe71f8aecd65cdc2ee5768fb52eb67df3e97d3bca9d16daf644e98ed97abda6bf5ff55ec8ecaf75bf65ecd7e5fa53f91cddb35dcd74e3b1bacfe2db91eaf6d276edb96e9c7d8bf1594b56f69f4d7d97a85b76dbf74e3ee9b33ecb676fa974f3aedb35d9f75b3f35d65da164edca754bf55f95c89b6edc2ed3f707b (by decide +kernel)))
    (k 5 7 0x247b2fa97b1faefb35b91ea5f653723dbbfae6ccfa95f55da46ddbe9fb (by decide +kernel)))))
    (s 107 (s 137 (s 143 (k 6 9 0x173abfd7cfa2ed73ab592f46e82ea4fdf3aed97f68bb45eb5682fc6f64b2ff5176edba9da7eed7b05f8dcedd76ebf64afbe6e372fed6f749d8afc0686d419dbb09a53745da9fc16e97b8ba4bf41faffd0f53bb25fa0dd4edf36abb (by decide +kernel))
    (s 151 (k 8 12 0x41eadfd87a4fb61e8fed6fb05f5ceade7cdad756faf9a476d5bb0dc8f5abf23d61dc26cbfa85d4fdb0749f27eb5db0756ba85f4fdd7ecbfb05d4fdd27587ab9a5b69ffafd96ed3fa83b99ec17533b05a0ba4db21dbe760b17ed27677d50d2d9233e6a4d5bb49ea87d83b2dbb5dafed17753d82fb5699ebe6db3a9da03a91babd15ab7705d50d05d3cfb66e0bb01a2b4b6ed76f9d8afc067ceb66cb36d5d2bd5bf96f95f543715d46eadecefac9ba9e8fee2bb1797f693b84daaed7fa85f84c97d4ccedb9eec37e0b71bb (by decide +kernel))
    (s 79 (k 7 12 0x7ced87e1348f647a5bba5dc6e4eeccf697709957705d5febb7e5765b8c7ac3d95fa2eaffbe6e473b7657f17ba4da16e6fb09dabfd2691dd7f62f705d4eec8f6af659b6aec26d1ba798b735760f63e84eb06abdd2691dd2ecd774dda3fbb692ec16ddbac5d76d17ba4dcaee2ba639f3ec5d56c59f46d05b82ed4fed74a6ddbb29a9368bb49d98f527f2bd49ee175db701aa7705bafec176a7729bafed474e7b67b49fc175abe6bba5dae7587a57ab76abb91ddaf60bb51b94d25d82fbb6e2f72db (by decide +kernel))
    (k 7 11 0x11bd4bfd1fd87f17a57b93987e47f82eb0fd2f75fba6ec167ced9760bed5b45da574ef3175db4a6a4dc1765b705d8ddadeddbb29917eb7f5bedaedf3a7fd82dcafe2bb05f2cfc1f65368bbafd9ff51722f5db68bd94dd1ed876d9d94ecceebfb05da3dd1f657705d7ceb56e53a95d5bfbe6e97761aa7693b55dc97527ec3d52e9ffd8bf25d76da4ee576d9d50d33f82ed0682e9a6cbfa9df84cf9b49daaee2f6bfb (by decide +kernel)))))
    (s 145 (k 7 12 0x27ed9fd9ff67d47d9876a3eb78f309f58bf058b7671f76ec1680da7ee67b05d2dfb3ee976cfd74d5bd82dca74af69ff67ec37603b05b4fd9aecd7b3393fb0dd2bd9ae67dacee776c3da7d5bf4ffcb761b56f693b51fadc85b25ea86e6b6cfb8ddcb752bec396b19fc77a95d5bc63b2bda7751b24fd4324f477695d5bc63b31ed0697d97eddba95f38fa065cc63fafebb758b0e6e831ded1f66bd61fd6fd8bacfb5aeb1765b669badee0f4af6edd99d9ded6bb059933d6d3f6abb (by decide +kernel))
    (k 8 11 0x82ec7f677f0593f72fd67ecd676fcbfeb7735d67fc9650faaed0bb5ff55c8dd67dcd7d8bb5390bac59b331759f75fb7cdaff55733fea7f35da0d5fb82dcaee6babff4bea17e6b23ed57b29d62c9fb4feafedf36edd36fc37db3b5bd62d93692dc16cb7a85f9ad25d7cdca667dceed8769dd8afcb69dfa8766bec3dacfb3f5b3f1f94b741f55eb0e62fa8759f735ba9da7f57f14f5572de8fdceee0b741d8fea869ada0f697367d9faa1ba5ea5e4ffade33e95e2fcb9d4ff9ded432aee3f753b8fea2f557b53b67dceeddb71bb (by decide +kernel))))
    (s 131 (s 101 (s 118 (k 8 13 0x56ecbe4fcadd50dcbf57f2af4ffe8bd94d9274f32b6e53abfb4fd9f6d2fa9dd92c8dd23caba576bdd80db3ed7ba9d97bb39b80d31d64dafee63a7d8e348f503a7d88f68daefe43bb3ec368ad259bb731d44fb2646fd676631f64edcd6cefb29d3edc3642da7ed876a1d67fa8748be47d4afb26ccfecff8aea564fdaaecfba71f8fe9f638fa7ee47b67d4afa7ecc7e83d67f9c6e536bdb55ea1e4bfab6d23701d22ed4fe57b0bb55db0e4eecc752b6c9fafdd2f603b35b97d9f766bf53d2beaae43d3bb8fda5ee2ba9df8fd33d3fd23d99f9c63fc7db5feaae33fd4fe3f777b4eeb06d3f6b9b (by decide +kernel))
    (k 7 11 0x4ef6b3ec3d9adaf7653abdf4fdbd7587ac3d35dd9ef17b35f3edc06d0ba99a43a7d9431f75231afd8759ed7b739b91dcd7503e91f4eecafccb4d7e6bb29f4ff9f7e6ba91b4cdcaf66ba9fb46db0ed3fb29f91fc87653f35b5edc2ee0ba9dd5afa4ed67b23b94eace48dc8f533f298fba9ff46fc16d876d9b (by decide +kernel)))
    (s 97 (s 149 (k 6 10 0x283addd62d59b96ed5feb350652dcdf543addb9add6753bb35b6efbe6d43aa1d9bdaf754b366e0b777d25f9c766be6bb92ed269afb7633ecc766be8fb53c33bafd9af54f247e03b3bfa0d9bb37d9af6afea5d54c67dbbda7ed53b01b5fda475576edb (by decide +kernel))
    (k 8 12 0xabd52ec8eeb7f49da9faff51771bb45ec2ed57b5bd47fa2fd4fb53b8dda9758b2f645e9afddb73bb9decd75bbf67f45d5bb85da2f677f43f5fe93fecf4ef51fe8bbaddd276b7e67d37e98ed1742ee13a4ff2bea2691c8bb9dd9aeec771bd31fa2e9aea965fdd4f61729ed4baa1d45d5bb55d09d3cca5d45dceee171aee73691b6cea3fd1346f5dbf25bbceaf75fb3a6d4bb1bf6cfcdee4b4d76b7f1bf9dd55b9bec969cd8eec97b23f5fd5bfa0ec2e9dc53b85ecee35daf7617ebdd6cdc6f5db755b42eca757b6bdd42cedb6cd39b38dd6f693b2df86ca5f85d96f4a7e47d35dceecd7b5bf55d23f91ecd694ea96e77739b9decd74d7a5394b70bbaadb76d3f66bd3eca5f97e9f751f296e2b2f6e93b35d96ed46e6ba8f91775bb55d1ba4ba8bd92ed8ecb7725db3fcd638da97527ebd85f66fd34ea3ed2373bb76dc17647f2dd52fc2edb3701b (by decide +kernel)))
    (s 141 (k 7 11 0x135d6ec7df91ec975f36fdf4aeace5bd05b9decb760bef9b5edbf760b2cfd0ba93a0ba69b82ecd646db16dd3669d4fd53d91fa3653db17cdfa71f37eca6eb7b35d7cc95b80c8fb5edc7f54354fce7a6f94f6b7b76dce7617217683af9aef256d7b6ddb48daf766be9dd8adcd76b74de4ffb2686dca762bf25a57b05b6cdc8f653376cd7ac5d2ddaf74cf701f35ea46d83abd93f70da4bb1f97b306a0fcaeddb6a5b (by decide +kernel))
    (k 8 15 0x29765b3a682fce76a3b01d6cdd5ea5dd07653a9fb3cea766cdceed4baf5d80fa9756b6ddb55dc8ed7bac9f34fa7f663a6b91b669a47a87b5efb1633dcc7533e6997f723d9acbdf3eda374fbabdb5eeade39cbfd45eaf6cfb681b6edad753bab3a476b79b370dd95c9f97ba7df5eea7ed17715d5eea0fd0369db5eec17d7ba6bbb0fa57663ebdd35db16ccf72bd80c99f41ed57e034a6e57a5bf8fead6d3fb29f5edc074a722ecd76ddb82ea0f56f683d95cbdb6eed9f6a3176d6beddda6fd9fe5bebdb33da0f56b20757b69db6cda96d4babff5fec7ebadd37543b87f9adc163cd9f75ebf3ba9be99d7eda2ed3b45757bf31d8ac79b4ed05d52ec8e5eddc74d32ced67ab7b96db66d33aa5a6baa593f0e7d03735d9aec07e4766bf8ae96765b681b5edb76d2370bb (by decide +kernel)))))
    (s 108 (s 78 (k 7 13 0x52ecdf49f6a5d59dcc763f19f66bf2df7aeceed03ea597b556d23691d7acbffc3ecd7d7bb2db8fdcd757b24766bef5da8dca7523b35b9dda06d4b556e6bb1ff48fcd74bbef5bb8da7ee63b0da6babff59cf5fa7dba766f731d59fcd7523ea593f71fb9cdd5f6733a766f71bd9cd35f86dcd7673f1fb8edad75eba99b40d1dd74dcd7587f0df7ad2da7372bb (by decide +kernel))
    (k 8 13 0xcbd3eea7fdd36f5d9cd8f7cd3a9ff4de9a754b683b86ece7e03685bb3e98e7aea7ed6bb67f46ea06b3f98ed3f32ee93b3997fb35f5aece6d3f71fb61eb2fe734aec8baf58d3ae9f9cca5bc6f977673b4dd2efdaed6f3d6e73aa5b5add46ccf67dd42c99f7eea56d7feb7a57a91d8fdaf6e83b4db1be95d65fa7fe03216d0bab3f4ad1fd35cbdb7ede1ee9baf5d21fba6f1bf2bd61fbd642dd46cf3731d9bc8dd48ed669afa66ec3e8dda6db2eccbab3d3eeafedeb699f82eaf6df3a99a3fa9b97b695b7edc3760332e5eeaffe03f5bb97ddaf52bf5993fb2fb9cdcb6e1bb39d80dc77673407e1b53ed7ba9bf65c63f48eacee77af9923eb3d52da7ee6f705d80ea7e52da976a7557e6fabf92b2ae9ada46e3f71bb (by decide +kernel)))
    (s 116 (s 149 (k 7 12 0x183b1dd60fb0e47dbd763f55761bf3da3b4eee9bac9d9edd26e3babdf4addef52316e40facf5936cbbafdc3763b43760b566e93b5ba2f741d12fa0750f1f6ea3b09a2f6bdbc8ea37503296b4fbd7597f41b23dd6750f6c1b9dea97e674f7667ec1bcdda0ee7bb1dd1bfceee6bb1da3f75bf9eecd7d3b4d7503356d976c5d6acd5d64ca5a2b749b5fdb0757b22f66bb59d9edc26d4bac1b82d9a754bed597f4f7613ebdb3eea1e5eea0fd4b6c1b40daf757ba71b60e91fe6becbb9deafed87737b (by decide +kernel))
    (s 143 (k 6 10 0xbfd5bd3df9aed8fdebea5917f3dd9ac91b9cda9f60b417523667d7ada9757ff35b64da2f6b3b3dfa0ed4ee0b663d37eafe45d9aee3b687d52c47f60fcdf57b68fd65c8bd31c53997a47b62ea4633d9c6d7f69fb (by decide +kernel))
    (s 155 (k 7 10 0x20f57ba47b4ad23f7aec1640d9f757bebdda5da569adcf75fb2ff53b6cbda4ed67d676bdd9afcef54b6bfb4fdc27567b6fb28ca7d5fda0eeab6fdd98d71da6fd26eb3aa5f86dce6d7bb09f5bea46eb3b23f52d0da0b735d8dda9f54327f5976c3b8edaff6dfa85d4ecbfb48d94757bebf94b6c9b (by decide +kernel))
    (s 167 (k 7 11 0x9cecd75936bdf9aec5753fec9acf6c9d9afaf7ea36cbb53ee06adeacf54f74bfabdce7647abf93f691d64dd26d7fa91d91dc8f567685d8ad5193f6cbb9eda9f71ff51d60d35f91fd5ee1b667d60c5bd35cd591768fda5fc5ed0bb538e34e7693691d53d9afe6bb83aebb53bc5ece76a763fbaddafec97a8b897a8bb1f757d35d9bf6af56ee93477517b39b26d9cf5230f7d93b1d8d36a7b59dc8f647a9ff64d31bbaed5664d31f24c81b9aed46d976f5b (by decide +kernel))
    (k 8 11 0x193b75d64faff53f681b8eeb57d97ec9daac9fd5fdbd75ab3f665da06e7b6a7d7afa0f67773bd9ac9fd61da0665dc36d3fb49f7eec565febd6cd3abff48db2edeba9dd65da9753f2f6eab6f5d9aedd75eb6bdb64dcc6ef3a81fa6fce7d7bafda6b689da8c81d7afce6d03ab3f9ddc36e3bac3faceaa6bddbd7593abdb31da47693ef5917691dafedeedebb23f4fdb2ed87b7bf31d39d45dcd75eba67b4fdafed7fb0dd82da067afc774e326ed1bb1b90341648dacee7b69fd64cbdd9afbf6a4da0f6abf3993fb39aa7e5bd41dafed3ba83faafce63ceaf7d936a7b7adb2766bf51f48ea7757b556debac9bb3db2ee6375bb (by decide +kernel))))))
    (s 110 (s 149 (k 6 9 0x85d4ac99facfdd757bebfd55cc3ba6ecc6e6b6abd9af9e761bf59d96dd36d0369ddacfd7fe6fb49db7f99fd7f6a7d9beacee5bb1f97f6b58df75bb9becb76635afd7f695ba6eaffd576d5b (by decide +kernel))
    (s 142 (k 5 9 0x32f5eba8bf9dd21a6b356e1bb3bd9ed3dd8fdb56e47b59d9adb2ecd7735d9aecdedabb23ab3b35b65db0ee83b35f86d1bb (by decide +kernel))
    (k 8 13 0x427597f3dda4ea06d7f6a7db3eb2ee47b67f65faf6e6bacbfb3fd9f6a76bdd45dafee6371bd45d1bd5edc7ee6baf5f9aebd7df33f6d23ab5a3f691d48ea06d33ac3b8feda770ff35b35ed476cf4c6e476bdb65da7ed4faabdb3fb2eeb7b37b3cea07e77a99d40ca5acf64fb7aea2ed7f75bd59d9e75332f6dfba81fa4fd4f503f4fb52ec36d67ab3d5aed9ed67a99fb0db2edeba99f7edcbe98da0eeb3ac3d96fa769ada676534d65edcef567b57b40dbd766bebff59c99f7edaf761b4a766b5267adaff503f29d9acbdb65dcbed3f755b48ea2fd33eb7d4cecd6d7b73dd4cfa469deb5652dd5f4ffeb3b5eec27d33abd9236cbb33ed5f567691d47d99f533eb7d4dda965fdd6eeafb35d48fbf6e3f66bb5aed6f647759da8ed5eeafb3db6adadf56b3f6d23acbf53e93eecfea5d5ffa7ee5f681b97ecd75ab6bdf5eecbfd4b6c3ba0e9f765baa5ba4fca6e37701b (by decide +kernel))))
    (s 149 (k 8 13 0x8fd9bf9be96ecf69cda5759732f4b773dd9cecb6d872fee5ba47f61fcded2bacb96ba5bb9eece7e6f71fd61ecf7673e91b96dafed0373dd50fcf7583ef5b7cecf7e3f737d9eed36bddb0f53bec5a7b2475872fee7372db37ddaee7bb2d987b2df9ed05d9bda36d6ba47a0bb37b43da474f3e7d9576a1d4ccc3d9bd92ee7ba85a43b3da9373ddb5d57aa3a47ba4ea4767b77bb48ea476636c3a7372db98ece7e5bf1d923abf9574f6e3f66fb61eaff52369dfa8d2df3ce91fd67ab58df6c1d82c39abfebf91f6c1d4ad37b9eda06eb3709d48ea07677769b4aea07e13a91903e9bbadeb0ee5b67dd1cea46cf3acbf61daaee13ac18fba61b5eec06cf3a8ff5fc91b40faf757fa61b3ced6ed8330ee6f735b5fe9afd17a6bf35e97ed7fa95b33d9a758b21757f691b80ca5b (by decide +kernel))
    (k 8 15 0x5eea9e45faff567753da7dd2752b2ff4cfecbb4aeb2e5bea9eeb76bfd53faff4cfecbba7d9af693f4fa77b5bb5ffa6f4534ded7fab794f69dd3cd35f5efb2eeab735d31fd6f66b22ed8ba81da7eadf66f68bb5fdd4ee73691b9bed3652d29fa7e9afe7371db5feacfcf3a81a6b2ff52bea797facbbb1f93ed2364fd82d57d9eee17ecf6a5d31dace35dc76e3f787db5ed2ed0bf35f5aeb2fe6be7db35edd76a7f39b82c7fd9bfc27d23ac39174a7e6fb09bb5dc8f6736c1d94fc8f6b7f09bcedd2f673a8ba1356ee93b4bf3fdb06b6dcd6d7b787d5bd3bfb8ea676b3691d48ea26e93735b65ea47cf3ef5d59d4fa6f22ee736fdb91ea47457759d84c6bb4ceb2e61dd576b7f3bb9aed57613729ab34dee3b735d9bd51f31fc876abe8bb7aea6f66f6b3b45eca7ed32463cea2e48fa06eebabdf61dd9ee7b701b (by decide +kernel)))))))))))))
    (s 141 (s 119 (s 107 (s 103 (k 7 13 0x26765fa8db6ad2dd8ed1dd46da96e53b1f98371fd94ecb6d8b741d52fa175ab71d96b6d5d6ccc1da4ed2752368d9332dee5b6b7d4cfcc7503b59fa8fdf6a5e99fd6f71fb62ea274d3e69d42c91b5bdcb6dab72fb96ec7f56b759d98cb7b9adb6763b6fdba4ea87cfba67d2dd53957276dcf6b5f42ead7d8b236e4bb53d9edcd75436c5f94dcd75432d7e3b709b (by decide +kernel))
    (k 8 14 0x407653b2dd7ac6bf3bea5e8fdaaee5f69fdb3faaf5ebf01b91dd2754bb23a5b6a7da4fc06dfb45ed4fb2fa03b378ffb17b3ddbf763f277483ea58ef701d7ada7ed83701da4fc0750b47e4fdc7f5576b5ba4eaaf6b7b39a2f72db96eca6df7eabd8bcfdb96ec5fe2fa85b8eea86e2befbf8eed3762b45edfb685d7ed1f953689b8aed27e2fefdf53dc5f50bf49f44ea5767bf2fd9cd9aed4f3d6e3f406d6f73dd60ea76e67a8db44ea37d6ff29b53eaaf62b6b9a9baa7f5bdc76e13ee7b9aeb07d13a81f97ecce5bda9ed0bb35a93f15b8aea375136a5d96d1f98371dd5cdc06e53b15d5afc76e136dbb (by decide +kernel)))
    (s 137 (k 8 11 0xfbae5d35dc7e5cea4ed03a9df4fdc5756be93f4bdc7f5cbb15b5ecd9d8fcb5b5cc7fb8ee9df65f6a7abfac5d83daafe3ba67a2ba93f4bda4f54f72fb7cdc5762bb29b49ea2fe2baa1b97daf753babda53709b5aeca68efc7765ff15b7cda4762bf41f49ebd7e73f29b83db9ed7f689d7acd5f97fc7f63347f64b741d8adbe6e5fb1fd5eea4ed8b3e6d4bafb91bad5f8fdb57683b4d9f3693bb8da7ed27b29f7afcbf6cfaaba9bedda9baab9bbb29b97dbd6dab729d92fbe6e736a1d73cf99cfb33b9cebe7df3b33b6cdc575bbaa9d50d4db6adae68aeb57d23693b8aece7543733d7eda5769bab5b7cda9ee3b6b7b (by decide +kernel))
    (s 132 (s 124 (s 77 (k 5 6 0x14bb15f5efb2e8aed27e3f4775136b7b5eec768aeaf7d236cfb (by decide +kernel))
    (s 57 (k 7 10 0x24754ff4dd99d37f8efb9ed3ba4ba6fe91a3bb83f4fdb3ee3fb2bdc1db6eeabaadd8adcd685dcaf66f47f6b74e6e57ab7d9bdcaf63b4d6f0772bd8eecd6d7bac5d67d73b73d39ba9da2752fb0b9cf24ed97f39d53ec76d6f743bbbdce769bf49da9d53da6d33bb8ed27e6f715b67eccfe3f53692dcdf5b7b33b67d1db67ea77e3b2d7d3fa7df8eca5adbb4993b715b67eb16e6b763b (by decide +kernel))
    (k 8 13 0x5eec77e3bb83b67fb3f63be9fd97d15b65db6e5eec57d736dbd5bca5b5eea46eaba9dd67fa07db7456d3bb37d67dc76d9fb15f5afb169adadf56bb35b5cda7f56fac5b41ec5f53f689b52dc9753be89aabb35aa7b35a93715b48dd5756bb1db62ecd6d3fa4f93fabd8cf6cfd5afa4f5976bf92f715b4be9f7d0b24fd132e6d27a9fd8ec89b52daf757bb15b52ea26d2364bbb1dca763f24759f6b7d97eb3ee676b7d49fc774b3e9199f72bd95ec769adb2f673753bbbdaff5b727f5736b7d31dc57527ea596f45ee2fb5bf9aea4ed8b4c761771f957715d33d15d4fdcdf63b69dd48db3eec765fb (by decide +kernel))))
    (s 94 (s 77 (k 6 8 0x1ff54f1efe2faa7a17731d9cfcf763b6e7b31ea77e6bf0bf65d99f60347653faded6fb1df80d2fdbaf8d7d23691d80d15f5bea47e6b685b52ccfb (by decide +kernel))
    (k 8 13 0x273b4df8aec5ee73b4d9ebf15acfb3db94dd4f5434afd9fab999fb0b923739b9add0f5b7b43f8bdd0f6bf6b7d67d37b8edc5767bacff99cdbb6de9f7d73296a6fc2ee2f33f54f29759ff17b62eae69cdc2f58be7dd67da7ed8bb2fd67da46e6b6cfd5beae6e2ba91b95ecde52dc76ebfb4df8bcb7d52ea46e17edb9b7b5fb9bcb5d9cc93d67c9fb8bdcd6e7bb73a9bb39a6b50fe5745ee2bb43fafdcde8ed92eec7775d9efc575ebadbb94dc5756fb3df8ad29b4febd7e2b536e17729da6ec56e2f6ddd40eade8adb3f56b751d5bca5b8edd3ee73b75f80ea96e9bf33d8afc5ee73b4df7afb175b7b67b9ceadee7b72bd8adca6db7b2bfa1eddfe736cfd4fec57d3fa9199f717b6dcb7d4ffd5fd23b4ba93f43a2f70bbb1dcd6e9fb17f5ffdd767bedbba1ec574ffe939b76e799f5cfebf546d6bb35d8ada86e87aa5da6f9a6e87a93f55dadee3b673b (by decide +kernel)))
    (k 8 13 0x13dd8aea2f4fbf3db39ea4e85e9ce55da76dcf725d50ce7f98ea8660d15b4efa8762ba4bb73eb97cfba9fb39dad6d9f691d39cc5f92e9cfd6b6cff6dccfd62fb1766773d96f68db4de9cf537277d9f6bff6eeab660da6f5bbeb7b50ed5fe3f317d9fec5d8feb96e3faa1da6fbd6e176e5d73daded1b729b5aea27ec7e919374f756b456d13a93943a73b6ddaaf56be919372ded2bab7f85ea27e6fae7f5bfd0f5b7715baaecdfea3b3db3efb3ed6b669b92eb3fd9fae7b5aeb9fd432ded1b71db7aed37e3b3168eea26ce7b2fd49ea76affcd6e3b456d37b0bb5bd35d39ea3e9afc2ee3f2aedcf691d35fcd7693717d83f99e8bec7639dd2649dadf653f1fb9bed2766b7259234d757fee5b9bec76dcf6cfb73ed37d3fa9db41e9f769be9fb73ec76d6b70bda1fc7e44faded3fb15d4ffcd6e3b2e6db76a5b (by decide +kernel))))
    (s 142 (s 77 (k 7 11 0x1ff54f3e613e9ffd4f2f6e5bb0bb7aec5f54f42edabf39d97faf6cf770bd73dc2f53ba89a17ee7b65d9bf4fb357d2b25752f39e3dda969eebf652ec06d433e65edb3ed9fb159f74575b34c757becfb7edc8f6b3a69a47286e6ff55db0ea26b3f9aee7b6bdd90d23fb3ed4ed7fb53f5eec8ec4f6d5d5acd9d20d9a6e9fb1791333e4adcc6e1774dda0d2dda7da9757fe97aab66bf5eebeee036b7b (by decide +kernel))
    (s 92 (k 7 12 0xb1ed3e49e9efe03b63ba7d51b7ded3f4f7f01b5bdd8f4ffa73b8afa3f52b48ed7be93da6ec8e55c43b52db6edcf45f54beabd4fc89f39ea66d7fb37fb1ed0ed4b699d98ea96ea36e7b3ceb6f4f3e7391f68fd6ec7fbb0f9ff69b26698da3f54f23f46ff63b6de9ced4bb23a9f751b5edaaf52be93d44c95f96e9b66eda66d57a9994b695d49ea46d7b6b7b85da7766fab797bf67dabcbdd9bdb2ee6bb63db6eddeecff2dfa1dd46e2b6f9b (by decide +kernel))
    (s 82 (k 7 11 0x77d8bfc2fdb7f31d8bfcdea8ed0f6bf4c6e6f39eea3b25913a93b80db3ee17b29da8d29d47fca76a370bb6ddb9f533b01b67daf6e2fb2df5ed29d8bfd0fe6f457df366fda8eaf6cd7acfb80dd0f6cff31d27e8dea1dc5eec7f37db3eaf6e9f70bb5fdd0f62befb97ba43d34f9a7503a6989b647b34e9aee9ba998ef6d9b6ceb77ec3a35bb0eaa698db774d7689b85da274d7acfd94da26b1ed0fdb36a9db0d8df46b50fdf75dec87743d85f9afd9f1bee036b7b (by decide +kernel))
    (k 8 14 0x1b7b51d4ccbdb6dec56db3577687e69f5bfb57d2fb67da7fcbed6fa99b49ea5fe536bdb80da5769fedbf94fce655eaf665fa274d33776471cedb76b5b8aec5fe9f53f663a7bb34dc5f66f17ed7f699d36fa261bd63f4ae9efd1353ed1ba93a6fb5bf27fa4fcdb67ba53b35913673b2cecdf543693f50ea26d1baa1d44da0eeb7a99d8bd57ac7731d9cd4fb35d97ed6f70bb7ceca7d2faabb9aea5e7ee97f53bf35a17731b45ea4f597f2d9336a1a2b6dda4bb17d9bd0bb4aec06d9f731d67d43f73db3f62b277dbb3e6d7f699d85fca74f3a79d39c93bafea26cbb729d8afa268aea2636da4f513176d536d5b92ec2f5cb6a7d98fc2fdeb68db6aec2fcc7a37f7ce9a625da9ee87aa199f695b5bdce753324fe2bad9b80ea5fd27e49b21ec57cf3a95f67d9df5276b7b9cecc7617f29b50dd57647a9df4adbe6d7b691b (by decide +kernel)))))
    (s 122 (s 133 (k 8 13 0x44ea0f4ffe9f8e7699d52ea6ee9fb4fdb1c91b60ea67663739b9cecf680db56d57a9fa9bb31f9ac4bb53e9efd03f17d94fa96e9f67bd4ddaf6d7f68dd94ea66cdbad5b80ecd753f74fd83fca7efb6c1da8daf6d97735d52d51d50c7ff49ea46e63b39b91ea9680daf6d3fb4dd98dad6db768dd91ece7e03356ec7b2df98d4df48ecb7dab68dd96d35b8bd9ef603f4df96ea469eec06dab6e5d48d31a6b6abb9ceb675135e754be8da0372db36ea4fdcbe9fa2b69fd46ece6e6374df6eecd6d3369fda6ece7e6374dd9ed01b5eda4754ff2fd41de1f543b23b91ea0ecbf73ddb3ed66a1dc07e7339653ec8fe8755ec5d9cee7ba5fd9cdcf7647701d72d15a8774fb80ec074e7f3991354ee4726ee536b7b (by decide +kernel))
    (k 7 12 0x2df66b45757bedbb4feaffd8ba9fd8fdadee67b3da476c5d90d17b53eccfe3f4d6dab6b7da1eadfe5372dda6fa97e9bb2996f6a7d91fcf769ff2fba7eca6d7b6dbb92ea674fb26ea6fce7d0ba97f5beb06d83b55b9edcbed2facbf44e9afe874f7e9bb39b5bdc8ed97a97d97ed37d4b6bfb5eea1751bf4db4aecf6d6f729b6adc06e63b63d5bdcd754f2f769bf15b5eea7751bab7b39dca6dcf707b (by decide +kernel)))
    (s 152 (k 8 13 0xc5dacfd06beeb9f65babd96f741b8adaff56f4d6d6fabdf96fc5f56f45f57b4d6e2b69fb5aeaf757f6c5d5bd9cf5cf6bdd96d1593f649d96e97ed7ff35d5efcb65bda46eab6b7d62eadfeab6d9db1faf7e4b45edf36bdd8afc5fd6f3eed83abda6ba8ff5ada7fd232d75cb6cff94ebe68aeb9ece7ee7d5ed17f7ccbdd8ad0bbb1dafed17acff48fa47507556dcb2dee0f70bd6eebf64cdc2f53ff35d9aec2fd3f739acf70bd49fa7fe0fb39b5bdaf6cc3a9da5bf1fd7edc7f6ebefdd9ada9f6ab691b95cf9b5cdcb757b39e65ca7d5bdadf66bebdf5eea2756f6d5b65eade6afb57543eb797b755b48db9f67b54f6ebb4db4ced66e5b6d5f9cdc5762feb79f7755d67d239abefdb42ead653fcdf5b36fdd5bfae66aeb6753b3f6d7b6bdd67fca665eb66eab691b5eecb7e93abdd96dc968bdce6d3babd99ff2df8bfcaedf369bb (by decide +kernel))
    (k 5 6 0x1b7adbd52dcbf6832df55bb4db8afc2ee5bab7da6fc56e2f6bdb (by decide +kernel))))))))
    (s 115 (s 137 (s 79 (k 7 13 0x5e75532d7cfbaabb65cbdd20eb5eca3a3d8d71dedafa83b5bda4757faa5b8ee9afe8fb0db52fd7ed6fed5d2eed77d7fea5b54da3752bab991baa5b52ed47ccf69794bb49f82fa363fea97e1b75fb5bda375ab41757fea5b54dc7ed136b9d94eafee1ba6bd94da474ff1dfcd747ed6f693b55ea9748335edafb5f91b707d7cd4dd84fbe68ad9f757ba91b94dc66d3b719d5cfa5751b46665daa76c3e8dd54d4bb8fcabbb3eb5e83cd7d86c6bdb6dd1ed73a67d3bdd7ed4bad7a8fa67f3bdc7ed6f6edb (by decide +kernel))
    (s 143 (k 8 11 0x109d48ea4fd2fac9b65da9757f6add3ffab74fff77b27ea5eea7a97f54cabbade92f5176a5d86d2d9536bfbafdbe7593ead937eb9a77b5394bef3f45eaa664dafed17aa5d79dae755b6abb96ea97d83a8db82f9ff52f297e1b6d7ba8daa757feada83b3b9af6d7dc7c63b54e9efce3b099af6a5d6bc7fd56daaecef6d7d4bfb2768f3e6dafa3bb84eb5fcef753ba1d8ff4c7ef9d4dfa4645dc574a3ec18f7106d33af3913e89d44ea4698ee3ed37663b48e8bfe674f75db68ecef6a5d35fa474ef6a5d76c6fb5fc8bb33da9761343620ca99afea5d79d9fecc7ac9d76fa6ed2f6b7b (by decide +kernel))
    (s 151 (k 8 13 0x297513f0dd6bcedb6cca5d3ffb5e61ebb7db31ff6c7537e2b70db45dd67593aeda53536e9359ed87ac1d46dab7587e93b50dca7543f29d48fce6cd7a8bacff0d9936f9d94ed375f3767b3febd7df3286eb7b3df86dc76e7bb79fb0fd2646ec5754b70db8aec26c9fed7b82ec77673537deb729f86eb5eb3eca6d4bb0dfa0dcc68adc1756bb39f86db66e9bb47da6fc36dafb05b76de26d6f6a1d49fbb63bfca750bac3b53dc775e72afd4f32e3fdd4f6b3ac99176bfb4beb2fd43ac3f53da36e63b1d94fabf9936b7b53ea5f653ecbb45eafede7b1d8ff69bbafda6f56bf31d52dc77e2b29755be9dd4dfb26daf426d6fa9b937aa1b5aea976135265bdb5ee0b6c9dafed7f4b374dd8afca664dd9eecfb399436f5ba8dcf769babdf6ad15ba6ed6f6cf51ea6fa47d5b456df3719b (by decide +kernel))
    (s 95 (k 8 12 0x50f553b41f9dd15f6ccf3dc7fca6eaf6f9d7cee3fe8373ba6f6c9d79d5fb49e9ff48728698d15b9ceb5e6cdd37653e7ddbfdb5f60bb43b54ec36e8f693d98e9ff61b715b6cd5fb13dd4eef3aa1da1ca9bbfec26d43a7bda1dbe6e87a71f54d05f86d53b6bec368aeb66b6d9ff5b32a6d23a9d9f3ad9ba1de3ed6fa93fa9ca1d1df96eadda47633a93b6ccd9d33d9eeebf7a3db7edee49cf38876a9d49ca78f7737b3bdcc76a7f29da9fceebfda4754fe93a3ba91d53db0f52324ee2b70dd9dd1df6cdc2766775fb53ea47527715f82ecced23abdf5aec76e0faf9a0b6d9b9bdb6761b2dfd7bb09a2baf9b8cdb6754f2a6e8f68bb (by decide +kernel))
    (k 7 12 0x14bb51f20ca5d54dad7d33ab9b94ead7d73397d53aadb65dc77483aadb54ec6753bea9d8ad9f6d73166de72aec9facbd53f98ee4bb43f92ea9fe87f0dba3db2f4a729e8aea6e3bdc175b32a7e8fb15fa8da2ee6f6c3bb3ea2f54f715d3bf99ee2bb0da0bab5a2b3e6e53b159eb659b4dcc1d94fc576131dfd57697d94fc974c7ea7b55ea2e3bda2f5376c3b72da37653a93b3efa6e3be92f5976a59732aed37ae9dbddb075f332ee2bb0db61dab6e4bac3d82dbceebf67ff (by decide +kernel))))))
    (s 132 (s 103 (s 79 (k 6 9 0x22ba8dd54d1fb9dfa3f4fb35ece7a8ff60ea26cfba899afa8fb1ddcdee33a73d46da3fd7f496d4bac1f8aec7e94ec1eeb7a9d9afa6bb47dad6d4bb1d96ba73d52d9f6dafb19ab7276d7f671b5eecef57febd9236cbb (by decide +kernel))
    (s 139 (k 6 7 0x2f7553abfb6be9fedafb31bbaed569bfcdf6a3751d9bfb276a3ad7b9add6ee1b6c9d8afc5761b2a6dafb5bfa8cd7d50dc576674eee6b707b (by decide +kernel))
    (s 69 (k 7 10 0x2375832464dc9bd6bfcbfe0f26f6b347ecaf69bd8ff9bed97aa797f1c757fe4bb72ea465ffceed872774e3f199532366bd93ece3abff5fe92ed7fabdd83ccbb61d9c751b4d7e3f237693f19d38dcbedaf667b5eeb9683fa37593b0794b73bb4eeaffe6facb91f6c3b40eaffe5f297587ebda6f69bb46eca686ed265fec96d03a71ba3dc3756b4d760b526cf34dedaf67fb (by decide +kernel))
    (k 8 11 0x4d75afe9baafac393732edafb07a3fb0bb4dc49b8eeb2665faf751fec3b47ead7daf6bdd4ddd46dafad7d1dd49b6bea6e9bdce766fb1db65da86d97b35d6bdad7d83496d37a6f91f1bf537a9df61ead646da9ed6bb1ff37d0dd7cfa375436a7bc3d8ded87b35d64ecf6d9773dd47cd7b9aec1ed93a9bd6bca1b7cd37babdb0f66fe8ff83d49d1decdedaf67fb38eb27c77f5b8e7a6bb9beb265eeb5648db2ee8fb5bf37fb0fd3ba73b53da0757fe9dfa8fa866bd93eef76a7d9efcbe6bfa6f65fa9bf53dcc765fed7baddad7523abdb8fdb0f53bec3d5edc1ed87a91d64d7ff9dea6eafdc3765f6cbb4dec974d777ff46ead7e4ba6bf4bdd1ee5f35ed4bae59afad7dbadad6e0f627b4deb97593207effecbb64ec7eeebab5f3feceed8741ee6bab5f40fad764b28646db5ec77753b (by decide +kernel)))))
    (s 83 (k 8 13 0xbdd34fb275afebdd61da06dafb29d61da36d7baf3d42fadece7e9b8e3b43f98edf7c97f17d3ddd6ee87b25f94dc5f66bb0dfaddc56d876dbdb1fa4f4e769dd8cd43f8be92fc7712f4c775bb8bed6fcfff15b56ea3692fc5f60f729b61da3eebf695d4ec91f5cc4ff34e8deecfa77a0fa7bac7673b42eaf68be92fcffe6f93b6c3b9bea07d17f31d8afca694ed5ee2f69bb5fd8df523f3dd5cda37593eb7d79ecd6e7bf0db46eaf68cdb0ed93ab5d4ecc9f9adc37d93b31b64eaf7633735d24c8b96f436e7b729937663d5aea37cf755edabb31f46ecc7d6bb0db9adc664bdc67503e8d90ba8dd35dadec9f681d61e92f56b68db47db5ee5f715d97fb57e8fb25f8acf9b31fcf76732b65edab764beadd6bd3db82dd775eb58fd23e91d39da3757b4f698fbe64bc9bba9ed47e8735ee5371fb (by decide +kernel))
    (s 78 (k 8 13 0x4df65fb3794b6d791fad799730eee3b4df6bea16cffe71a77b53acff7fda9d4bb83dcd6d27aab9872ffe5fabff5fecd6d4b67fd5ffb56d4ba9fa9ba91b5edc66e33b2ffadfd6f4cf68ffabec5fd7f6bfd61d17f52ead661c51b5ec7fb4ddb2f49fb67f6dd43f5ee9ffd83ecbbafdcf766bad7a3372fb8aea966acc1d8bedb683dc1f62b715d8edcef677b07b8cd25a6bea5b38db5f54baabd83dceee2fac3b3fdafee676bfda1fcf68efa7f57bed5997e91d9bd35f52fafedeb75fd65fa975abe9fd9deccee6f456d7f719b85db5f6cfac3d3fdafeea3ad7f4ff9c749fe9f97f757b47eb075976c3d38c9b97f75fb92fb5f53fec3dafdbd76b377dd9afbe639eb5e3fdafee0f729bacea7fd7bea5d3ffb26d5bb51f8afb56d93a9bf8afd47d7bad5a3372fbaaecf685dc57687b25b7cdcf75afa91937496e5371fb (by decide +kernel))
    (s 73 (k 7 10 0x12fd4bea47d731068fdb2fd4ba8bd3ef91e85d9a756f71dd45e9f6ce36bfb8fe99e4ffb2fe3facb91f71fd85eadec3c37b4ae9b65bf93ed7f71fd47fca76bff29d8fdb2eeef64bb65ea7e65ea3eebfe7bda1ec1e94dafed57af9f9eea5fe0b73dd92fcf7597729b8fd9ced7faa5d56d37b83c8fd5fd2fa536c3b (by decide +kernel))
    (k 8 13 0x2f75571f7d4b41f63f45f593f0dd41dafed4beabd5fea96dababda336a5d55cbff9ad9f6e77729d8ed73f5fecced97a53d4ffc7eeef6abd83fd7fdcbaa5f52eb26cf72fed6fa6bd4fdc7ee77673b64ecdfcfb2df653e41b94ea7fd5371fd5fcbfd3dddcee3fb33b6bda2f57b32fd03a8bf52e9ee52eb26c1dc5ed7f69bb5fec5f54ba8bb47da974ef45e2efa6ee6febfd6bec37d3764db56ea17d976c3b47e9a757be819976c9d65ea7edcb32f57f457e3faabf60d9f6e63ab9b55e9ef57f6a5b9ddb2f63f1ced93ae991732e4ddc2edebb0da5fea5d47dc3760feb7f4fdaa7557a9fa6b6d5d5bdad752b206ebbb258fb47697ea0f4ff737f92d0db52dafed97a8ff4fc8fd60fa9757f6e9b85dc9751b4bf6a716e72c8dd4fdcf6d6fac1abbed5b55ead686fbe6e4bad5f72d5df27e9ee9edca6e3f689b (by decide +kernel))))))
    (s 131 (s 107 (s 103 (k 7 11 0x125da1ea97e9bf15d4ed9c6d03b43d52d907d1f1fee1bb5dd8ada97d536bff54edf76b34d6e0bb49b46ec96d1faa5f86fa3f60b671b61da9762bf2dd9ac8df82db06e53b49d45fa06d4b1f751faa5b9ddc5f687725d99d4394ba41a6b67fb86ec969aed2ee4bb05b46d9c762bf0d94be8d9536b5b (by decide +kernel))
    (k 8 12 0x4a756bf15d60dbd76b7a85f52daded6fab9b5beadf65368dd99ecd6e2f68dd31d906d33b29da9fadee1ba63b5be98e45daa6e0bb17a2fa71b25fa97d6bac1897e6391b705da1f9c7d1b30ed13ab9f76faaed1f67bd4bd47f8ceb6751b66bba9ec6676ecd68bfca620da675dbb29b45ca9b3fdbb752ff35dabdd6fd6fb29fb6fc8e44ea76b1daa766b55ed2f51ef1f69fb54ed7754beb7b64edff62fea5b3fdbd7653f7df40fa67653f43b52ecefe2bf35f94d19b8bec57d4be998ff69db82eb66d7f6edd5cebb7d57741d50ecd6d93277cffab9f76dceed2bab7f76fca6d1bb518efa7f96f759da8edfece3759d82fd0fd1bb2d96f749b3fea97d6feb9bbcdadf683f43d9adadf4eff43f94da7f6efe97a7765bb5ce9ffddbf3bd94cd9b55ea97d1b226d5371fb (by decide +kernel)))
    (s 97 (k 6 10 0x52eaf7663f35d5ef9bee0bb3194f691b67fbd74e3e71d8ae9c64ed9c7513296d2369dd64dafed7ba9d923ec9a77a91f64d35d7ac4fdb3cab9236c9a87671b31eaae38ea2ed23eada33717d92ea9fd936ad91b68fb (by decide +kernel))
    (s 122 (k 7 11 0x29f52732e49ea2ee17e93d5bdaffef3b53f94ed7ecfff15d4fda4f51ff33d47d15d41d9fed5775fda9ec7ed3fa83b5bda9f48f24f687e71ba8ea7fd1b32ee0ba91d94dadeec764bb54eaffd4fb29f5ffc7e5bdb2753f4a7d7ff1fd9bea7ed6f78bb64eb2766bb33b9aeaa699fca6d7f68f927a9d93f71fb3f673b64ea3f593b79b30da9757ff57dafc9fb64d51b5bea7fd934a6dcbab7d4fda175cb297d7feb7993715b65ec2fd97b0bfafdadf63f689b96eccf63f4d6d57a6dd5fdca6d3b73bb (by decide +kernel))
    (k 8 13 0x217a8bd3fda3fcffaabb5bcbfd5bc95d8ceafed6f12eec768fd4ffc9756b6b5d55dc5f4fff15d3ffa2654dafeebfaab9332dece769fd3bec7ee3fb1fd47daaee1bb51f64cc9d42eb96e2b673d42fb9768f4ceaed35b82ecb664ea7ec5dc2ee3f226e4ba47f8cfaaf62bae5a33671b8aedffcdfac9b8fec5672d9fed3b6bfb4aea574d76b5a67b15aa7f33d8bdafecffa6b8dfb43d5ee94ecd71feeefa4bf3ffc976af68fb8bd9bf66ba3bf35c7fba9db26d1fabdfa9ed0f62f6bfb48d93f66bac18e3e6b8ff6bfd30e9fe29d9ae39da7ed9f73bb4fed7fd7b1ff63f2aed6f4b7617ebff5bd51da6eaf68cdaf756f64bbb1db2756bee59f3ab7a3fa9fa976edb39db2f5b336768ff05d4ffcb755770bbafdc3749ff0dd4edb274ff70bfa3ec17db36bfba1eaafdb3a6fd4ed93fe4ba9dd72d9fed7f673d37cc9d4fc7fb65dc7ee776b9b (by decide +kernel)))))
    (s 134 (s 107 (s 91 (k 6 11 0xf5d44fcc6c5ed37d0bb4df98d57b76dd6f4f7366cc7b15b44ea97e2bebfb5aea975db6a5d9dfc8e8ada7ee6faa5f44eae676da375b36a797f4bed13aa5faeecefe2b71fb (by decide +kernel))
    (k 8 15 0x137d67fad65fd2fd52fa665fea0f65f71794ba99893767b97ed1f54b4dee6facfda3de2edcbab59134569eda2ee2bb2394bb41f9bfb3ee7775bda0ea97d136d9a2b4ef5db76db54d94f68fe8dd9bdd076b7f478ffb37b67da9755b237d1f71dd82ea06e7ba8fd67ca7f8eda36e6fb4199f47e52dad6d03b15d52dc7f62b297d37715d9bfa97d536bfb52eaa65cdd46d4bb7da2b29754fa8dfbfda3ed3bb5bda3c7fd9bda96d9f6cfdb3c8b99fa71b9bca7a5f6c3f8aea77e2baa5b52e9fee2baa5f54dafecffb1f917acfb91ecef5b7aa5fb0d6db8add1f4fbb7fbaad51d45d5bb67dcef6c7b5bb8fd9c6d3faa5d8fdd8f6771ff5176cfb64eaa75371fe52dc56e6f6d9d92da3f503e8fd97c9b8d3236d4f6b5b82eb265af9ff4f7e9db52cb9b9ada9f66f33fe6fb67d53dcbecffb37f52fafed33aa5973719b (by decide +kernel)))
    (s 157 (k 8 13 0x5cecc7db30ff6bb297e4b456e5fa7bf7cd35d5ad31b92ec56d93b15f4dfb3eee76f5d61d15f8aea76d73b15d61dcc76bf67ffafeae76ff68fb5cec67e5f6edb72ea6e67db2eec7b47fb7cb9d5ffd7e98dd7f4ffe7fdabd57d98dc8ec6ed5eb7dcc76bf68fb76dcc75f32ffe63aadd7cda3edb36c9dafd53f92ec5ed9f743b47ea97523ee58af74797fb6ff97c9bf8cc9db7aeb275cb1ee5bca5baeeaa7e83ee5f65eab6d8767fb22ea97d13a7bb5ffa9762b69fd64ea2f4f76bfb5bcb7d44dcc6e17715d4dea475876f9b97e90ee47366dcbacbf8bc85d44d17d3fdb274ffa8bb4fc8fb52daff57b3974ff6bdd64eb963fdc5ed376cfb9bdcdf64b2ff66ff25a6bb51da0fcd644da765cdbe6cf7acfa6feb7d92da97e2b71fb (by decide +kernel))
    (s 97 (k 8 13 0x135d8efb3fdb3a8f99f45ee2bb1dda9ccfb8eed2e47dd7ed5bb91a6baeda47567c9359ed3bb19a6ba3789f236d1baa9b50db9750be4fd46dadee5f731d48eb66d7f67fd67c85db3ea2e72dd7f5dbe8bd67dc76e8f715d19ca1a2bacf9176edd67cedd24dbb751f22ed9fa63f45ca1baddcd766baedbb3dcbed97753d8eec776b76d9b56ecd76cff5bb47fa3f6a733eddb6edd52ce5a73f4ddafc7ffa0ecd7d9f6a7f92eb962cfa374df6bdd55ccfa6b68fb5fd1dba3dc9763bf1dd47fd6ed4fb1df8eed46d9f717ba1dc776dff5bd8efa26debb23b44ea47d7bb25d4edc76db36c9d72ed8eaffd76a0fcc6e2b69bd45fcc7517ee5b47ea3f53745ed37a8f91771db72eb97663735d49c8bf8ed9fed9f737b (by decide +kernel))
    (k 8 12 0x32f57f18f66bf23d85dae6d4b2976bfb0b94fa63b5cdcc6e3faa7d31db2f4e368d9eb6cbd5fd5bd4bd23aa33e65cdcdf51fea9d5fda96d1fabf94bf0bd49ed4751f6a78c76a9973731b5fea268beaae52eaf6d3b717d40ea365ccbdb53dbd6c976d9d85ccbd76dadf62b33e9bfd0766b457d7f6a5b4feb2f6bf67bd5fdc2f597aedb48db3f66febf94b71db4fec2fd93b4da2b697d8ad1fb7ad9ceddbb2ff5bc8bd7ccbfb45eaf667daf762bebdd52cc9a2bebfb91ec5664ec7fd136b7b7ada3f57bb0ba2b1feebfa7ff9eec5697da9ee5fab7b45ed0f66f1ffe2f70bf64ec56d0babdf6cdafed4baa5d5edb3ee6369bb (by decide +kernel)))))
    (s 133 (k 8 12 0x2ff6cfaa5bb0e9ffd7fe9bb9eca1d39fcdee87b43d4ddaff57fb43b52db0757fb53f3bd43fa6ecd69bda96e33705d9afcd75dbb35a3366dd3dfc876ef705b52dc7ee7768fd67d37f9dea27d07ebfb52faff62be7fd5ffc5ed376b9d65ea6eebbb35a6f719b56e9de9bd35d44eb56ddb256d13b53d67dd0765bea7d76da2ecef26ee5bb67daafcd676dae6e3f731b64ea7e53ecc6d93b31937f5fb9aedffe2bb7ff9eda276abf1da77b7fb98fd7ed976bfd25c7fd98e9ffe2febfb4ddd6ed1fa9bdb1cb597ff17bb3e9ce60eceed3745f5374ee5fda7754bec18e3ab991368fbafdd0ed97a7ff65ea3ed0ba8ffaffa7e39db27597e7bd4ecbfb5fed0ee7767fd47cb5d3ffa2e5fda6ee6f6a9d5bfa7f533aaba5b6a5baded8fe5be9ff60dadf66f24f513327d2b691d53dcc6e3f6f5b (by decide +kernel))
    (s 130 (k 8 14 0xc3d60ea37e6bed7bb1ed1ed7faa5d60fb0e67db5fd43b1db9dd43b5fec57e77ea5f48eb3fd1baa1f8edc576776c3b9eea37d9fb43b3feb3e3efb3f51b735b6bdcdee43ab7d3dfcbe96da97d73307543eb7a87ea5d96fcf6a8dd66e6bb37a9750e9eead7d835f65fed0ed03a69f9aea96ea36b7ac765bb5aeade8afb062dfbb7683b35aabf41d90d79bbfc95b6cead756f226e6f6d9d7cc7fd5ecada2b749b52dc875dbb35b90eab76836f9873689d5aea27d8373db5cdceee3f68fd3fecb652fb66d1fa9f9db6a5d9ecbfd5ad7df6cdcd768f4a6d9f743d6bed0e96da97db3f21d52fda6a6cedb9ddd7f6a34f638eca6d4fea5d6cdbe7687b51a2f6cfb8edc96cf7ab7f4afcf758316ed6fa91b5ceade4fdadf6c7e9ff8ffa4ed37a6df48d3dd8eda3f65f4bf6536c1d8fdb5ed4f6f5b (by decide +kernel))
    (k 5 7 0x233b37f8cecdfd57a7d97f47ed4b71da6fb15d5fda6fe63b1dfadfb0f6634a6e87717b (by decide +kernel))))))))
    (s 107 (s 131 (s 130 (s 97 (k 6 8 0x247ad990ba8d9136edd5bd41f76ea7f6ffec5b9ada3f6df643b4fed0f6dff4fa4723ecd3a89f44ea96d0b2fecaf6c1d46f96f4fbea5b96fa169aec9662f97f523236d436cfb (by decide +kernel))
    (k 8 14 0x173ab9d4cdc5fe5bb35973f35da3fcb7e3f2ced3f67fda9c7ba2baed9fbeedd9adcb766b3d7d6ba69b62da7ed93691d96ecd65cdbb7e3fab9f8fea7f65bebf92b6b592babff47d43b38dbb763f3f6d1b226cd3a7bf45d3bd44daffcd3a69d46d9f76a3e89babfbd752f69fb21edbf57f4d6d1f6c5b55dad7567ab5a936b3d8aeca6a1fad6db3747d60eacebbdacf66b296a0dcb6d6bac1a5bac5ba3ecb7dfb72bd3dfd0eec7685d52fa97683e5bb50eb17cfbab5b60c8fba7dcd751bf2b8d3a8d92b4b6d2baa1b4aeb26d8ba9ffa1ecd695fd4ed23b41b5fda37517f5194bea19676a1d46ea374b772db60dd66d9f76fd52ea2e52ebd646dd1f53f715da8ecb6e77789d4fc8da53747d8bc89f9dd29a3fa85973741bbcdd0769ff1faefb4f89f74fd8bfdbecb76b7b (by decide +kernel)))
    (s 118 (k 8 13 0x14bd46c998f7f2dd25ea37533a85b41db66d2ba43f22ec5642dc5f5f7717da5dd3ed6f67ff3bea8655fa5f55751fd0bb4fb61da3ee8fb4f93345f50b51f64745e3bda1752fe77fa3fc8e3fec5ee9f723d4ceca634fdc7533216e8f78fb96dce76631ffecfb29b4cc79d59d299335fee47b57b1f6d9b4fdacf56f60f67716ed6fa91f50faaecd7a95f5bfcef6032cee77aa196ff01d59d96ec9bb2dd4aca1b55dd66d3fa89d3de99e50daaed8bed9d96ec06d43a9f8ff496d676d9d9aed1e45fc5e96dde74f7a8b89f67fa776b7ba5db3ee8fb53da0fd3ed57b3bbabeade2deb3ee83b3bbb9f97f68f25ed6fb3b973ab792b6a5953a71f8ce96f4f368dba3ea5ee6ba67d3bd43b95c95b62daaeeb3731da9fce76c7f47ba0eceee9771fb (by decide +kernel))
    (s 139 (k 8 13 0x8aead7677ea1a6b701d5be9af647685b9dfb6662ec8fd6f4b6eb3b2df94dd276db4eea8ea7659fb1642dc274f7b59b62fa86e6b68db4eec37eabaa9d92dcd67eda66e2ba8dd35fa17e7768dd35ea26eb3b51da5d9a6d6fabf90b72db5aed2e8afb66d4b671d4efcd7d1fb339fbb59d96fb16d9f68db4eebf7e53a89a6ba9db7ada66d9fb47d90d418cfa7b82f761b67e96fd1fa8db42dccf51b277e8fb5ba5bf3b98b65bd42fb3ee6b6a5b61dadf66b3f764b6b7d3fea7ed87456e03a95d67ea36c9f6c5d46fa3755368f8ff741d80fab753b457d3bacf9fb64fb47eaa63fda16e77689d46ea76d1ba8ff4aea4646c79b4aea26d8b691d67fb0f4ffa9fb8adcc7523316d0b685d7efcd752b456e83b59ac3b41a9f587647f59badda3769bf75da0dc96cdba95b62d9a6e5b69fd9dea7fcff6a5da6fc9751b701b3fed6fe03316deb6c9b (by decide +kernel))
    (k 7 12 0x175da9eaafd3b5d7cb7a7fdacfa86e6b73bdacd75dadeceeacdcd6d4bb21b96db16d4bb75f9aea97dd3715b4eed674e3e73a67f51d96f9a6e73a5ffadfc067adcc75eb53e9dc85b62da7fcd7b57f62fcb76a3e9ff62fd3ed1f6a1d9afdef4d3b4bf42ecd6e4327ee5b6c5f5bea17d4bf4df80eb1696fc0756fec590b741bbfed5fedbb57faddcd6dcb6b5da8ea3e9ddd1f683f35af7b51d4fdd6ee4b4b6db3436d9f723b (by decide +kernel)))))
    (s 137 (s 151 (k 8 13 0x11dd76cabd8fea96d8330e82dbb75b329e61fc075b35075db6f3b4febb7ea36a9b8feb27d6bec9d8edde767beabd8adaaf587366d93ac394f705b60ec7f57fa9fba4ec7fd57689b60eb0e55d49d99fc7e1cdcc751b69db5aeb0e53db56d33a9f973e97d61dbb6dfb70dd34ea4751373199375bd35d1fa3fb0db52da975f7ac3b50eaaee77af3af769fd79ec7e55dbf6dab6abd61cabda3da274d3ec9b96ebcfdb347e52dc16d4fb2dd50cfbb41c85d4bdbb6d8b66bd52fa8750b317e53b47a7b4b695d4dd8ada76d4f356d3fb33d53c97f61dae676dc66d2bb1594b4df69b4ee8feaa7dfb689b44e9a7d4318f69be85b62dcdf50729edabea7da6fd76a6ec36ecfb4df94ed3696dd9f69bea1b7dda7f5076edb41eaff6b76a7a5baa5f33ea2e8febb63bda86aeda17573e85d52dd26ef36c3a0b6b7b (by decide +kernel))
    (s 143 (k 7 11 0xaeec97e13e8dd6cd43f7ecabf96ea97e83f29da0d49b59ecf7e8f6a5d9ddaded2fac5f62edbf693715f4fea5ed5765bb82dd0f677b25aa7f53da1dae6d43b53f3de99e45db16d8bafd9fbb47b4fdcc762bb31a77a1fba5da2f6a755e55dadeddb6edd5bfa9758b70df6aecdfd2f4efdfb6a5d86fe27d6ba7df52d05fa8dd4f67bf479fb779b94ed066aecdfd2f4efdfb741d31c8b9dbb3bd3dfa96d3f6c5b2ddcb7663b25a77efdba0ec36d536f3b (by decide +kernel))
    (k 7 11 0x11dd45ea5e9dfbb6d1baa9f61c97d95f9ef567f3bb52ed26d0b699d50db6679da6752f41682ed26daba77f8efa176f3f05b9dda7ee77b3bd6cd1dba4ecee9dea76d43b2bf62dbceef3afdd95dc16d7f6a5d82fb5750b31645eb57e936d998ba9998715ede76d9d5bfd1f587416cffac59e76bfb52eb17e9bf4dd52fb17edfb49f80fa16cff6fdd80fcb7e3b685d3ffadf603759da4e95ea3c7fa77669f62dc16d3f737b (by decide +kernel))))
    (s 125 (s 151 (k 7 12 0xd5da6ea266afbf769b216e936a5d8efcb6d0bac3d96db57583b2df79dccedeba9ba334a6d3b76fd94e9a74bfe8bab372df52fbcee47b59fabd29d55ec8edeb6c9ba3ea4769bf59b84d59da6fd376af685b5bec8e48fa968ced66e5b691dacca1b84eaafe6bb17b41ed4694dbd6dab6c5bacecb7d4bec5f98ebf7e6ba8194b45ed876d9b61ec07513a99b5bda7f54bac3b34ec77d3faa5baced36d6f6a5d9ac99a2f2e6e5b695d44e97ed6fea1badea5753ff19d52dae6db36edb (by decide +kernel))
    (s 139 (s 63 (k 7 12 0x35769fa33ba3eb1766f741da1cd5fa7d98ee63a99d60da9679dadf62be85fb6ed2fe2bf2dba7eca7e6fb15b7ada975b36c3b4fec57debf83d4fd4fd31db56d8bac5da4da866ccf3b62ec563bed26ce3af5b52eb66e2ba4dfc7edfe8afa9758b72db80eb169aed47e2b749b44ea966cd82ed8775bb31edbf56f663d35dbcfecfb7fd7aecdeeb7643db7fd2ed8765fb4cea965beae676da87653af5b42ec77663286deb106dab6c5d8aea16e5be89d38d4ff7ada97473366d8767bb (by decide +kernel))
    (k 7 11 0xade9ce62ebcfcd766bd35ed6ec6f699d3dc99d6aeb663ddb57513a73b6ae9eec37747b61e9c7ce73175abe7bb2bdb27657b63d8ad47ba4fb56cd764fb5ffcd7693f6fd3beb0ee5b72dd6cc49f64eb560fd6fb5feade2dfbb75b36d5d7ad93ecd777fd60ea0fd13a6bb31c4fb95e97fdfbf37dbbc77d9bc5fb62ddbecaf69fb2fea2655ca593baa5d6cdb0edebac9b76c8fb (by decide +kernel)))
    (k 8 14 0xabdadeca6d3fb5bfb1d2ddb7e95fcff4a6debaa1a3b6c3bb5d9ff693b2dfb7dbf7543f2dd5bdd6eeefb59fa4ecf6e676a1d8eda9765bed99abb49b94dcb76573f7693741b79dd6f64352767bf51f44eb165bdc6767bf29dc4fb17e3359ed83a97aa36d5d96fadee6769fb91dcd76572ffde7e8fd5fca1b50edb766b69fd64d23b3febf67eecf6a7f9ffd57a7b9932965fdb16de7749b50eb176dbac5fb1fca6e9fb49fa6dc57d57aa1a3b48e4edb56d3faabf4fed6fcefb4ba036c3b61ea9753f74df5cda1769fe77d4cea16d3f6b7b76dd3769bad5dbdd5bba7d9ffd1f29768352769bed5b5fdbcee5b65fdadf9c656ec57d3fea5a9be9fd47cabb5cda974ffe8f9e76d9ba3dc0756fef5d50d019876b7da6ec57e673d6db327fe476fdda4fcb696ea76d4bb6d917b4dfa0d4fb3ffcb753f6c5b7eeb66de7737b (by decide +kernel))))
    (s 121 (s 132 (k 6 9 0x277553a8db46eb16e6bf5bd8cd7dfa6cd5b53ecf7e0b705d62fb17513b01a9bed5b53ec16d0b749b92ec5f58bf35b40eab68ed9ef4ff2de46c5dd9efa3667fc9662dadf503eb7d46da9ee0b6a1b (by decide +kernel))
    (s 130 (s 143 (k 7 12 0x141d9ded06c4db3f6b3f37f96cb9d9bed4e45fd66e7b6fdb42ecdfd5725e5fea0756767db4fecbe96fa96ea373dd46ed276df4deabc9fb9adda766bf3df44eb669afd46e5f735d1cecd7e836c5d9efd0766b757b9aebf65bca5d6cda2f53f316e6f759ba8ec37e83eb7da0fafed4baabba7da5f67bb6ff5fc6dd4bdda6e7765bba9ea87d17aa198b749d50cbff33ea97d576fda9f72bb (by decide +kernel))
    (k 8 14 0x53ed47e47b3dfb7eceee53ac9aa724758bec5d45d51987ab7b52dd26e5b701b62ecefebbe9fd6cd3dd48fd0667dd26e77aa5f61dcef6bbe91d67fa96a4da3ee4b759d9efb1759f506e5bf23d9ddc36d17a8bd96dd07e9baa5f92fa8662fd6fe53526e5772dd67fb165ffca765b407e5bb0dbbcdda76dbe97943b3592f33ecf7aa1f62fafed43ac5f5ffd3ee5772bd62fa37d1bacffa0da3ee8f74fd50ea3ec87b51fabfbf766b2976a372db5becd646ec96a8da86d9f67fda4ea97e5b6a5d86fd2642dd47e0367fd45f9ff53f749dacca5da8fd66a4c69b96dd2759fa7bfacdcafd436c5b61ea7f6a350692dba7693721a9bab38ffaa5bacecd7d9f72bb6cdcdee93b49d46dcb7523b51d45ca5b96fceea4db16e77ac5f86dc7765772fb (by decide +kernel)))
    (s 134 (s 143 (k 7 11 0xa9e97f66bf57fa0dd1e9aed4f66b5f75174bed4b77dda8c97bb4dce7603ea78bbb2fd9ada969bdb3ee83b37d5bd8ff54be45a6bf51baddcdf713ec5d2dd7df45cc9f76d2fb92eb2766f725d5ccc5d4ed37bb4ddf76a356ed1bb3ddabee26d3f73dd97d96ed17b25aa32a6e6b763b64eaae53ed6e64ea2ee5f725d5aeadeea34f758b741ba7da9752f5e654d3bb (by decide +kernel))
    (k 8 13 0xcfd4ece9d54d4191b699a9bb01fa6ea3765f4d6d9f6a5ba7ea7f58b741da7fadeddb6e9d92fb176c7f35b9aea66e8fb55f34eb16eb3ac5f9beb3ee6b6a5b46eb17e83f33d8bdcd754bf2fb98ed87d1bf59a6b317e6baa5b34db26e5b66dd52fa6f6c7f37f64ed1ed4bab598b4becd3669d3ed47d97c4ff74ca5b42dcf75132d7ea3a8994b6cffaeea97ddb68dd36ea96e7bb59fa0cc9b62d9a7523237e6fb2599ff0194b65bd41d4ff97cedb42dccf65feedd61ed1fe67296e9f677ba6dccf66bacff9bfd47e6755ee7b4c6d0bacfda3db3f56b5b764b69fd62dd3ee4773bb (by decide +kernel)))
    (s 126 (s 143 (k 7 10 0x12fb478b7b73f4bd3bb55e977ddb20627eb3feb3b2df9ecc1ba3dc8752fb59f60fcdf567731b9ddb56d9fa97ab3b55f90fcb697db5764b487e776c9b3eeace60d37daafcbf6a3783d9bfd26cb7639d44faa6d57a8bfa8cb796fb37d45dcdf6b7546cb768bd54dd66eb3a7bfb4fceed7fab9d55dcde97ed8fd73b51bbaed8fe936bfda9de06d3fb37f9beaded7318ed9fb53d60ed6ed13f2fb42eb064fda5ee63735b (by decide +kernel))
    (k 8 14 0x25faed9abac5b80eb27d6bb3df80fc662eeb17e636d5b80ea47d9fb31b46dcc758bed5f3bdcf74d3ed5f62ca1ba4ddb764b497603b2ba57b25ab76edd9ed31ba0dcc75dbb2bb8edb57693f2ba33406a6dd3ee03a97a9fabf983719d80d4db35ec976b775bd64ec96d0b6cfba3da17693ad5ba6fccf603476e6b4ded2bac59dbacfd34fb56e3372fb96dbb753319e97fa1758b3175734bfe6367bba7ecc7d6ff1dd5cda26e8fb3790beb7f67da17523b1da4b735d92c9ff8bdd0750be99f9bdacedb371dd67d4da67b19b67ec96e93b3daf7b3dacf20fe67731b67edbeb4ed57d2f6cfd60ed36b7db5756b33fddb25ee3373dd98dcbecd7b19da6fa0ed1facf92f747b92ead7583356d8b2cf5b376ffa7ea3751f747b6dead64fd19d98d49b5be9a756b721b48ecc69adb3ee6f73bb (by decide +kernel)))
    (k 8 12 0x4df6a3ab9a5f751d96dd4f59ff37d92dceed2faa5f97fc676bb53ee5bf4fdb3ed3fe9b77dda7fae765f6a5faadb3f5872df69f725b9ddacf64beb3d8cdd076772ae5bdc7eddb717d8eeaff583106d8721763f236e3ba85a3f23763b2168fd7bb59eb063bda6eea36bfd42ea97e936cfd59f8ff53b537d7f6c1a7771fa336d5b3eec7f64b723db3fc5e46e97ee5f476d6b685da4fa9750bb39b9ddd3f69bb67baed3bf2ded77e3f6edb8fed374d3b5dfa5da974d7a91bb3dceee4b6c9dbafa47593236a5dd375dbec9a53b75da7fd36d4b753b97eb26baed37eebb29b52dd26e5b6c5b (by decide +kernel))))))
    (k 8 13 0x46ead76131eee772cf64b23764bf2ba0b661da8c5ff3eca791bf0db96dadf583237e13286d9ff2bd61c89f5beb0e27dc075db17fcaf74dda4fc07e6bb55f86dcced6fab5a5b19fe5ba3fb7aea0e27da9ed2bb73f5bfad63dfb3ee5f695d56c8dd4efcdf64729ed8769dd46ecb7d4333ed83671d54cabd99da9e5cda3ed43b43f50e8ce5ad3bb94e927567f51b60eae6bcdc0755374fb25edcfd6ba1f90beb5d84ca1b67db07603b29b82ec3659fbb6e57b25a0333ee9f74bb60ec0756f5cfe8f45762bb49a03701d46f95fd67773f9dddbee87aa7db9dd3ed0767fb (by decide +kernel))))))
    (s 109 (k 8 12 0xdfa7fd41dcde59ebd7d53b4ff59e97fe87b4fb85dae6d67b3190ba89967ea7973743d98ecdee176b7b8fdaf756719f65fb1d96723ed4b697da3fcafe1369fd59fcdfd7bab794b476e3fb09b85db3ed1ba5ff33d25d8efcee52d97f61bb4fb84daf761bb2dd5ecbdda7fd2ee6b476d7ba85fa1fb2761b73bb52daf754b547e93b63f9adcafe1368fb85ecbfebfacf973a7ff79c91a4b4c7617ef5ba7daced6f697d41fb2695eaf7d1fabdd95dd8ee53b0bd98dc8ea7d92ed0ba8da9fb0196f733d46fc77d932d6cbf65fd59fbd7613b57a9f6b7b48da3f4ff3d76a372591fb63b7aecdfe572a7657f63b2fd93f4ff17ea7dae6e57b15daffcafd03b6fd4bd2391b771b5eebd7593e8db34da3eccfa53f9bfd5762bf4bf9bd0dd8afa5ee5772fb25ea374f772bfafed0e23ec36a1d15ba5dc375ebe85897abdb25eaf7e87697b3fdb0ed4f717b (by decide +kernel))
    (s 125 (s 95 (k 8 12 0x147d9eed6e98cb7ba3eb57e27ef3b89eb667cdc1e64e9df53bea5b8ecd9a03b1df5bed37e13701d5bfaaf667691d52cf3ba7dd5f69bf19f7ed47f7ced7f513691f52cb7b89da77633eb792fa89a03677d52f9df4fb27fd2f6c5b61db0f52ff2bf4ddb56e5f715d8eea4ed4ba9dab7f29f7ada9762bec5a5b6c3f49ec57d23b4df94fbd6d9375bd61fb0f4ff69bd4eddb757bb35f96d5bb61fb16d33a5fd8efa96d3bb1d993715b74dcc75873d63ffa6f53b4b74ff67fdadfc76d0bac3f3ff97fe63715b3fed27e5bb5bb4feb2694fbd6d8b6bdd8ed01b6adbe7603a57d62ea4ed3f699d7efb1648db0edb3717b (by decide +kernel))
    (k 8 11 0x31763ba89b3bf9c75fb2174ef316caf665d2bd01d3bd9df4a7e97b3fdcb75eb47765bef5a5365fd8adca758b56f5eb6e5b7cea96a6ea97deb7319b3693b3eebb7d3fe77d48fbb7cafac5fafed6e49dc5fcafb5fdadc93b7ccd9b9ce98f6cf7318dfa85a8ff59b76da7edbba93f8acf9d6cddb766bb6d8e36b9ab3eedb47db0ee0f739d8efcc676fd3fd37b31f9eed1fd23a95f90eb16aedd06ddbf13b8fdd6f58bef5d49fa7ecf3b4fda5ce5d3dd97ecff74fda3fa7fddbf07b6aeb76a4ca1d6afc5e7adbf75cb527e5b406e2fa8dfa6ece760318ee9bb49f94dc5e6adb16cc7b5fa83b13a27ab9ab3701d72c51bade9ff69f77bfa7ec4ea8ca5d8cdd9ee5372db76dcbed876b7b (by decide +kernel)))
    (s 121 (s 103 (s 155 (k 8 13 0x12dd8cecd6e17ee9d74ec2ed173a7567e9793f70db6aec3685d23da8eb56d4fad5f85dc3645db57693b359abefdb86d0bd86d59b90cb3b8ceacfd6f39761b6a5b98da6757b2f76c3ab3b91dc2f66b6b3d45cb7b80ecd752727ed7fa8f97b6b7a17b0bd50fa9e5bd5bb72e9a6d67691b95eb67d7b26e85eaced2f26f4bf2cfd6f6a5b8edcf76afb3b90b71dd34fa0650da97567ea7917a85a33b2b97b69bb6adaff4afa3bf5eda3fd3faa9d2bc91b59da9e74dc26cf7a7ff3dea5ed3f5bf53f1ff497f2bb3fecafd7be57b31ea5ed1f71ddb7fc0761b25ee77b0ddb7d9fe45dc375b3a7fba4e8fe50ed5ecaf709d8ec97b95da6ecf7a97d37dd67e1bb35b44ed5ed4f6c3b (by decide +kernel))
    (k 7 10 0x203b5bd86ed3fe5772bd4bdafed4f30fd67b3ddabfcd7633496a4da9ef03ad5da4dceea7da9f58730f69f526e93ad597b72bb84dd3f5874afe13b2bf5ffd1ed3fa7bd47cc3f44ec365ffd5fd3772bb4bda4f57f427db3abd97bb1db5eec26d3770dd31fafe4bed4ee9f5df47fe97dabdcaed876a7b97da5f517ab7917aa7f44e98e4bdbf6e6371fb (by decide +kernel)))
    (s 91 (k 7 10 0x131d8ed4fdadd0bf3bdace9eeb1672da47537a8db62fd67663f4ff76dc775db406d73b31967aa5f6cfc76e4b717bacea3753f416eefadd97b705dbbfa46e5baed8ffaddb9bebb67efa6ee63669d37eacf52f6edb31e9ffd2f4df6634b6abdcc75bba7fb4bcbdb52dcef6631be55c9fd59c4dda0face4dda5ed4ba67f82ed5edb3691b89dce7617b3db92ec1767b741b6eedde49e87ed67a9f92f73bb52ec16a0e99fd2f496e2773bdc5ecf69adbf7e174c6d7371fb (by decide +kernel))
    (s 95 (s 139 (k 6 10 0x4dec27d33b1db8eeaf7613f33f59ec06d37709da8ebe698db16e57701d92dc7763bb0db86ec2f58b2f6e6bf1da136e9b9aed6fe6328696eccfe1b6e5b (by decide +kernel))
    (k 8 13 0x297617efd94bac5b52ea5f587767d80fd37e13719b53ed1e89dd37603afdb80ea9e4ddd1f54f316e576a7d42fa9f47771dd8cec4ed27ebda576a5d5cd29d85d31b8eca5d80faa685d3bb80ec4ecef6ddb84ec668ceccee5342758b6e5b95ed9e86ea8695fd9e4deaf76136fd93b733b3fea6fd67ed5d8ced37d4b71d9bb701b9aec4e98ea46cefa89f33ecafcf769f987701d3bfa96d0ba57f2efb0e7ce9e695f9eed4b26ecf7ae5b5eecd7e0b3a6d8b677d9deaced37b3d987aa58ef731d4dfacee336c3d98ed26e6babdd4eec76e6373bb74dcef4ffa7ba5bac3fadd9ded3bb31f8ecb3b6edc2ee6f65bd3dc77f86eb77603697b9bea9f537699d3dc5d94fa6fb7edcc6df3b0ba83b4fb3bea5e9ddb965cdcf7567b47b9bca798be77d48fcdf4fb6a1f7edd2765bf05f54cc59cb6a5d7cebf6d53376e2771fb (by decide +kernel)))
    (k 5 8 0x257a8ff6cecafcbfa7f8f7f2bfa5dd1f5930ff65f68f9b3b5bf0ff9fee6f70dd94d5bf72ecaed2f6a7b (by decide +kernel)))))
    (s 103 (s 131 (s 132 (k 6 7 0x26fb3bf54ecefd4b737d9dfcd6d93b35967aa5fa4ed6e9add66e4772bd48cf9f94cddb5eecef58be8df5ed35b5eece7dcb4d7e476e9b (by decide +kernel))
    (s 97 (k 8 14 0x293abdd38daf74b372bfa4ea1766fa7db96d9c7653e8bf5eda7ed2343750bea58fbaa191be91d7efa365eda174bfe6fd47da96e0b6d9b9aec069cc85d47ea96f3766ff82ea9637f9f766b72bf38e96e42fa3f4fb4d6d3f6a1d48dd7ed23aa1f55dbb6d17b53dbef97f51f22ee0369f913aa7917a23b65ca5d8becdee4701ed97a91bb7dc5f54be8dd52fa26eb7aa9d44dcb6d433675434e753f45e50c8b97b68fb1dec5e53dc174fbea1997667b8bec061decdf55723ed9727eeaf74fb76eb2fd17aedd65dd56cb7b15d44ccbb76ed5fca7eedd3efb2eeab69fb62ec3692ceda736e9d3cea3662cedb95dcc6ce3a3bf3dea2ea1da2f51f673d45e9bed976a5d62ceddacdc06dfbb2597bb15b52d29dc5cc5d38d37aaff49d38c4fb29dba6d3f73bb (by decide +kernel))
    (k 8 14 0x13fabdf94ea77e2b68bd5bd25a2fb29a2b6d9b5bec8e72dc8f697eedb5ae94fcd722fcd7a7191b217d13a69b59da2765bea9da0fc56e2f759d99d23ba5edfe38fa5676dd2751bb39f76fd4ed1bb0ba2f74bf9ced06a6d39d72dd66e036b7d39e97f4d7647b76e9af5bba4b8e7729db8ddd6dd315ec77a6bd45d8ef57ba6bb8bda2f4afa6bb59d9cf51ba57f35da0751770bd46c6bf49d17bcfd8dee17abff2be96fd172374afe6bb59d93ee2fa6bd5edb162be9afd1f2ceeaf691ba1ecd6a4e9afd67f0bb91c9dd8afcdf61b6e9b64dc2f66b45fe4743766bb15b5eec8e8aeca6f136e9b5aeb66d3f73bb (by decide +kernel))))
    (s 155 (k 8 13 0x46769ff77aafa9ff5fc53f86ec5e4dde0ecd3a6ff64ec063fd9ce9aea6edcbb0196f22ee1bb17ba1dc7f6733269cece753f6c994b731b65ecee72fc0686eb6766b6ddb50ea37d3b2fe6cecd7dbb717d80da46d7ba9bd9afb66cd3b5d97fae9fa1da6f62fabfbc1dceed4b71db8fed2769f67dd3ffa4756f22ed23a7bb9ddc6769fe89937673d53f98f53f32ecdfab79cbb39b5bea26cff22fe2f26ef076e9d6ed33b5ee97eaceacfeaff4fb5eea2fd6726ee47709b53ec775976cbd47d6ff2bd8fba0e97fcd3a6faebf6fb3fca5d3ffa3ed1773bdabc53f5fc9ddb7e91ed9769fb2fe94f513a53f0fda3eedff01d25cbf9371fee2f6c3b (by decide +kernel))
    (k 7 9 0x137ab7f31eb0e45ca7b45e99f567eb7b98fd4f67bedddaafc1694ed6664d3db53d9a7567eb7b84dc7ee1bb31a3ba7fd53c7fd5ffa6ee0373bd52fb0e86dd3ee97aa5da5cb3b8eecefce3ebfb8eecd757f30ed4f73bd55c71f53d0db9ceb0fe77406e87717b (by decide +kernel))))
    (k 7 11 0x55eb0e8feb667cdbd74dfb3bf61d93fe1766fd91fc2e46ea4648e98fea76d9d50ecd76636edb95da8769f66ff5fcc3b53db0f557b05f72d9f74ef2afcffb2b957e7fda0fd7fd276b9b3ee9c7d1b1c751b53ed876edb4bda276272e7617ec9b4cea364cea17d13a8db82dbe66cdd4f69b4369aeb96acdc7f4c7e5fb8fed474fb71fd3ec5fba7da3766bf0df42ec169ac7dba7c85d9afa3764b759a636c3b99ed7e4beca7e63e93fa9da47567eabd99fa3765367dba3dc4eddb69fb (by decide +kernel)))))))))
    (s 153 (s 119 (s 97 (s 145 (s 39 (k 8 15 0x46ec0768fa8ff3bd0bb43eb2ed2768dd5ed5bd6dda6757b42ed3729ed7bacbf67dc1f597e6dd4cfa9635d997e17b07ab7286e0fb0b90baa7f62d5bb50fb3f597f0b8cb643ba8da3f69fa99f53dade6dec5fcefe878876cfd4ceb5646ca7b33dc2f68f751dadd31f8edb5e50eb2fd0fadbf4dca7b3deb16d5b6b7da6fa9f51ba67b4cda67693b4db3eeb1682daa6e9bb29b80dcb6cefaa5f32ea1656fa1fe0fae794be77b49d9df523ab7b1dea1ed8b71dd52ccfb45da3754bec5a6ba93b3bed1fd8ba9b96f70bb98ec5fe0b6e5b42ea3fc7bf1dd47f9c6dabb59d8ecf9b56d99f5aff07d8cfbe647da96ce7a99f40c99d35ea06c7b659d4cc6bd40d9c6d4f69db (by decide +kernel))
    (s 183 (s 27 (k 7 12 0x44ea9f4d774bd92ea37e9b68fbadeb16e03f21d85d39b85eb96e2facbd60ecd7e03ebdd7acc5a7375bb83dd07653b4db9bdcf6acdbf7683f3da5bafd8d3f47b8bed1e4fdbd7617f39b72d31b4fed8fe2f33f53fee5a0b6bdd9cfd6fd97247e0f745b85ecdf6e3705d80d5bba2d1db (by decide +kernel))
    (k 8 15 0x8bd4dea6f44f69f90f65bfb9eb2e23fc5f68be9fd34da1ecbf70bd28fb6f6b7e9b903af5b65cbd8f375bd4dca1b21fa4755b36f68f69f9bb2861dda9f517ac5b2dd9dedcfa8ff92ec1ea7d47f83ed6fe2f677b50ec0762ba9fb96db9e5bda476b7e4b94f66bb82ecf75b7677d53ca7d4ecdbb4eec07e0b41e45da87527e77f96ec17e3bf3994f67bbaddcf762f2df70fea7f82dce760f6f5d73cbd9cfa59bb3ecd6ec3406e0bab7ad774fd8bd05a976bdda7edc6d8342ecd7747d9bd05a8fb31ac3b37b85db3f527a2fd43d966d7bb61b43eaf7673735b83db2ed3baf9a2bf17d3efa3e80dcdf61769bb33dcf763b2df68f3f6ef3ac5a9fee7d96c7dd4cdaf68edc06eb7ab7f67eb167aeb2e21da169bdc16d97b31f5bd59d65d37b85dbd75b7b37b7ced6fe63717b67e9ae3bec2eeb3b41a032b696fb176733d6eb7667d67fb2ee0f61fb (by decide +kernel)))
    (s 51 (s 77 (k 5 8 0x25fab79ebb5bf8bdc775f345f51fed7a03687d5bd0bb44db5f50f276cf3a7bf96ec97d1b6a7b (by decide +kernel))
    (s 101 (k 6 11 0x6bd5ee9f6d27a77b5eea3ee2bb47f3eec1ed9f715d7efc2ea3fa4f60bf0ba6f7679ebaadd82dc1ecb36d5d7aeaf7e0f669d54c9d9ebf0bba3ecde8add86e03b15a8ff4bb60ec2fecff4fd50cfdda7ed4e5edd9ee0f735b (by decide +kernel))
    (k 8 13 0x9becbf54fe7bb80ea765eec175d36a7b6ddd3f6cf45f513e5fd4eda9e0fdc775cff67d7adc07df3b0594f751d1dfa3e7ecf993b6dbb49ea2756f705dafd87f8efc1f6736a7b3dda3f603e77d49da764fece683fb3ed1775bb7cec1f5bb57f62f456d2767bd40c6d933a6d9bb705db3d3997b707d82c8db53da0754fefdf9cec1ed3b6bdd83ec16e9bb17b3beb9e47eaf6cb3717d47fb5e8beaf6b3dcd6dcfad7da7dc5f70f73ddbfdd86e036f9d7eea76e73b0594f717db3cf5fa3ed66dcfb05a9f701ba5daf760b2f76bf6bdd80fd9eed7677d52e9dfd336a5d8acbdba3fbd74fb51f69f1ded7bb67f47dc1edbbaa58efea196f6bdd48ea66d27aa1d8aed1fd7b64bb1bc81b50eade46da9ee1766bb (by decide +kernel))))
    (k 8 12 0x107d47fb5e5bc9bd2fccbd49fa6f54f6c5887693d74ea9ed8b0eecef69dd6df9ced6fb4fd82fc77d4f67bb83e9cf51f29e32da9f617e59d47c9f83b679b85eb9757b406d8b42f60b31760f69fb83ec0647d9e769ff0bf83ca7b24da3f603ae7f3bda2edafa5fb35daf759f35753b719f7efcdf53fac5b53d05b45eb2e9aed169cdc1ed4fb07d3bdcbf7174de4ddd1f6cf32ee17633d39e97ed175074f374ddb4ee2ef0359f6db665b7afaf74bfea793ba79f5be996cd76f5d5ecc5bacdd8768f4de5eed9fe7bf2fb8edc06d7bb2ffb3d17a3ba8ff8bed2fd3735ee03e87d8ed0bb44da3f60ff1799f74bd85c6bf8aec1eaddb16ce7a9ff80ec1fd1f68bd43da76f3f637b (by decide +kernel)))))
    (s 137 (s 115 (k 7 10 0x397673ea7f8eeb968adbd754fe7f93b6e9da8ebd7ec371df97e927dcb6f5d9cdba755bee58bbae5d44dc56e13a7fd7cda76ed767bb5eebd682ce5d44f9fe8ada07653ef5a4baf9b4edd2ed0bb5bf43edbfd5ba67b52e99fd13747d3fdc56d43af9d3ffd1eebfb25f7cfb5ed3b68bb (by decide +kernel))
    (s 95 (k 6 7 0x14fae5f95d05f53ea6f537b05babdaf768f71db97ed3f56f6a1da4cbda8f747db7d07b85d86f527a5bb44eb9648c7bb4eed5f49f18e95fb16c77717b (by decide +kernel))
    (k 8 12 0xd7a6bdabfd7ed43abda8f6f9f53edae82da274efe77da3dd7f503f4794f747d5bdc2ecbfaa5d35db0751329ed4ba6bf4edcb7583ef994bb2ddb0dd0ea6dc2ee2f757d7cec87543747b7ced1fecf3d650d6bf45da9f4775be8bfbe76af35750f1ef54f6a1ba3dcaee0ba93f50d1dd45ca1f7ad6bb53e9de53e87ed43b47fb7dc2ee8faa593b29752765ff50ebe76c370994fe7bb95dd7ee0bb4dd8bdb9761770bd3bdc5f67341762f4aedeb6f9d7aec2fdfbb17b48d39b8bea9fe5768bd6bda86e97647b27ea875af56ed3724f4ef26e8bdd9f6af5aed3fb57f4fed5fecfb6fb85dd5f583af9adf69dd40dc5ee9767bd53fb5f5ebac5ab365db43ebd7513681b45ec2e33eb5fd13aa7badda4eebf65bb (by decide +kernel))))
    (s 131 (k 8 13 0xf9d82ecbed1faadd1ddc175231aedcf64fd48c9fa2febff9ceaf756f457eb3a5df44d17b80db9ece7b39a6fb09d27fafee2feb7d73dc06dcfa93f73ea9ed5b67bb74ec168afaff69fb4fd33dc57dcf72fb45dd6edebb15d5ed9f751b4e67afc5757b687d56db9edf32b7527e85aaba9ff9adc16d9776fda3cf5d82eb075eb759b8bdd4f6a7b05b31ec5754be73b5ee967d2324f53f66bb62e91feafe4f8f7717b5fdd4f60bef99f3b5198ba67f4ff90f4cfe8fb25d9ee8bdcdee57767da3ea4fc9f72fda1d29da0d67b98ed1eccf681d98ed26c7dcae65d2fda1d99f68f61fb94edc694e9a6edf6bffabeca7e0bedda8fb39adff31b95e9a7d833d6e33b1599753ee6f70bb (by decide +kernel))
    (s 133 (s 95 (k 7 11 0x96e99fd6fe81da4eadee9f701d8ed49d96d29f5bdd9ee2baa7f8eeb768ac67b6aecaf62b771b80e9ffd7ba27d3bdd3f4376cb8cf74dba3dd6769f35762b1ff63b74df6eec568eca784fa5f8c719ed7b747b4feba7523aa1f13fd8eeff78fd35fd1e95dd8f6571af613a77b48dd0ee2f61fb50ec774372f6c47ecb8ffb1df3bdd1fec7b49fb8ec77e87f2db5bddbec6faf5d2cf9fecbfab7b9cea476876cb8ef68bd96eb176e3669913731d94c7dd40d71b8cc9db98ec568aed0fd1732ea3d9feccf737b (by decide +kernel))
    (s 155 (k 8 12 0x55f583eddd23f9f7dbba8591f6d5b42eb97e3b3a6e53b1dd74dce6d27ab7f2dea1ed5ba93f44eae67ad9fee3bb71f67ed1e33d1ddb3fc5ecff729d8acc1b47da2f5f3b71b72eba634dbe75171fecef743b43edbf6f745eebfb39db7dc5fd1f6ddd52c93f8aec1660fa86d83af5b23dcaed1fa8dd3cd05d21dd864eec26cff747d2dc37f7ce91fcff687b50ec576c3709983a89d8efd86d13aadd49dc26f276add2dc9ff21d99ed5baf9f3bdb2ecbfae5d43da3f50f28756f689b33e99f517e87b4eda67497f6b9031e7cff69bb (by decide +kernel))
    (k 8 15 0x10faa799726f4c769bd0ff9a7687f57b3bda4f51329e4eea266dc8b91f689d65d99ee2fa9d91332e33f9de43c5fb52eb3ed0fa779b7a93da3d9cf527a67b8bda1e44e9dedb7aa7bc9da9f59f6a7d50fd675bb357e13aa198372db8beb07deb72bb8bea07523f93f53da97727e77b35dd8761332ec8f77fdbfec66e8755fce7b67b8cea6e39ee4fe87717b2ddd7fd6faa7d7ada86a7e9dee63b4fadf6b7d27fa7f6af6b7db7d96ed4bb57fa3d47d98dbd753f46757bf47ba3e9dee2f09f54f797b2fe9de53d4fb0fdd3f66359fe9fb35dacdd5ee13b29da7dc56eb3b57f90daf771fea583fe8fab322751fae5b7adc5ee87717d34ec0758376fb3fe9de98ed7fe9f29ed6f07ed3774bb (by decide +kernel))))
    (s 139 (s 149 (k 8 13 0x159d84d51d7cc7991b24edabafd9eb739daceb07e6b78ff1eca1b50ea767eea4ecbff05d96ebd633dc176af6a7f3ddc575fbaf5da0da4f513a4f94f74dbadd8ceebf745da6fbf74bff4dda8dbd6e13b2ddacdb1768b6c5d11de3fdf3a3db50daf75f3b059436cfdacd39da2de3ee0bb59fb0ecb7e8b74dbacece76b7426d3b743d3fea9e3ddd175ab74dd8acfdb7ad87ed43b47fa3e9ffc476cfd50ea07d1b29eccfe8fd46c7fbc7dbd7513f7dd8adb6ee6ba9df67c7f937633ba5db57603b59d7cdd36dcbb39b9bdaf767341662ec06e3bb159fb6bfb (by decide +kernel))
    (s 109 (k 7 11 0x29f57be91d52dc776934bfe73276e3baadd49d9fea1ec77d5b29ee0b6c1da4ec56dfb741d52c239afe7fd49c9daab6d5da8fa967aea26e9bf59d47f9ffd7bec1b2ded2ebefade8add0ee6fa9bb4eeaf7d1fe89d7af87ed1faadd49fa762edc77583226dcf689d33fd0fe9b4deeb7701b (by decide +kernel))
    (s 165 (k 8 13 0x5b74efb09b9afc6759ff59b27edbe6bf82ed03b35d5bd6dba6eb075fb745bb7eb3fdf3566eb769dd53c89d4ecc1d9afade53d87ed3ba67f9bdd0ee93b1983ff05d9bda375fbb47b05dc6766f17f54f12ee03b39a93f19a73b37b11dc26eabae59eb677d53cadf72cc5d80dd6ecffabf8cfaa7b3ee9dfd13e9d99f3d757f1fee0bae5da2dd3753b426d4f61fb33e99f58be77b5fd37ba1d9eeeb3abdd6adaf75fb75bf97ea7fdaf4e6b3d09d7ced66dfbb45baddd26df3b19b9ceb9652ec06e73b51d80dd376a3396c3f649d50cf9a73ae7b47dd0ecd76add2eebf7c6735ee13af9a7376fd44ea3ee036cfd47fc66dabab7a9bf39a6f69bb (by decide +kernel))
    (k 7 12 0x137db7f93e2df9ff6a7f3797f6b7da6fba684ec77e87719927abdf4ed57d98d05f72d8f74e7b15b44d01b44ea9624f9a7543691b5bea7ed7f709d8ed15a03b1df44dba673da9f513a77b3bea274cfea7bafdb97613f05a03b35da1fc16d83689d35c3b94fa4bb97dc275d36e7bace9ffd6f3a76c365ff5bed6649e99fe87677b9bdcc763b397d23b09b5becc7dcbe91d84dadf60377fb5fd9eed4fb01db7dc676bf65bfaced37e6f757d27d53a6f2fed3775bb (by decide +kernel)))))
    (k 8 12 0x105d84d09d5ecf9fcbdc275af69dda3eb5e43c93b2fdc77653427d97aa7a0b6cfb4feb3ea9fb3f6bf729d84ebe6e8f715d7ceca684db5ee53b25d82da9ee0baa7d7cd57b67eb2fe2baf5d94fc26daf729d6dec16d4f75fbabec27e53f19da2ec56df3747b19dd2ee03a9ffa2ec7762befdb80d25d74c93f67eca650dc26e8f6a7d4fd53fabfbe762bb25d7cfca684da86e63b15f65dd1ee976f9d7cec56e53b25d50fb2e7cdb5f63b709b4fe9c754f757f82dd7ec8f71dd84fc7764b177d4b416e03b09a3bf47ba3ebf7e3bf35d50fc976af705b53dafee13a8bd92d15d50eb2ee4b426e3b6c1da2fab7597f39a7bb25b84dbe6d0fb15d4dc67b3fec57d0fee9b67ec775f3757b50ea6e8efd36d83b1ddaafbe6e9b496e0b737b (by decide +kernel)))))))
    (s 101 (s 92 (k 7 10 0x73ebe68eec7e39fa275f342f69b673f6ddc16c93b05f56ebe6d13b1df56cf9f7cead755b50ee0b6dbb43db9f5b7b05b56ebe6d3f69dd32fbd7db7f1dd85fbd7e3bb1fa0b6e7b4cda7f60fadbd8adb9f57f42ecff65fd4ffa1e4ed99f52f1df57ff2dd3ef9f7473697b5fecbf52f78bb2fda5f4e76fbd3cd23d4bda1ed276bdb (by decide +kernel))
    (s 132 (k 7 12 0x22753b2d7e17ac1a3fa73f5adb3ed3ba67f5afbe76aba89d28dc76d6becfb43dc7760be73f72ec068ec87b39ea1e33fb6ee0baf9a4bb55f95d1db67d9cf59febfb56c93b67eb0643ea4f5f36adb4fdb9f59fb1fb9be99fe8bb2f927e97b80ecae3fdc56f0fa97f67ec7fdcf74dd9bdc76e3fa85d4fcadac7f35d95dc068adc5753ba9199f71db04dc074d3edba3ba8199f76bd2efcd64fd9f74ff17fce724eeb770bd40fb3fcfbacff4ed35f4fda474fbe7f8e724ed7f6bdb (by decide +kernel))
    (k 8 13 0xf9d43eb3fe0b6d5d8ad39a6ff0bb4feb9e67cad927a99d85fb3fdf3b15f6ac93b96da4f4ef17fd3b6bdb80eb9f647f159f34d6ce3a67f8cec06aadc7ed33a71a83a8df7ced4638da4e3fc67b4ecbdb7ced87dcfb05f49fa7764767fd6cd15b8fdab6d0f6bdd46eb3ed13a9da6fe67f44eb56d3babdb4eeab6d0f69bb8edb9f53bb3999fe99d67fc76e2b42ed0fb0b9b736f59f476d9fb1dda8db3f517705b5adc8f533f23d85d23d8aec2ed3370599f6c1b67e97f53b707d2fea7ecfbacff85d39b60ec1f53b701b91dca7617f51f4cec2fe17a5fb4edc76cf3b23d60da674bfb29b4edc56d7b6f5b (by decide +kernel))))
    (s 109 (s 92 (k 7 14 0x1975bb2f64eecb7cffb2df98ec5ee63b1fbabdb06e8baa5d6bdd3e49ea97dafb45a2b6f990f69dd96fc57e13a87f8fdb06dbbb0bd52cd9b52eb7644dadee876ddd84ec56e2bb4dba7ed1fd6f35ea6fc076135c6cc7665d5ad17b52fb7763b27f4a3f5fba6cf9b80ebd7d3367dd47c5f9374675f7b1dba7daf6e5f723d98d23d80db775cfb5bb84dbd7533739b (by decide +kernel))
    (s 96 (k 7 10 0x46ecd753b717f52ea77d133ef6db71fda2dc56e2fb1f9fb27754b456e03705d8bd2bf82ea7e52db5e98da7f54beb58cfb2bf5edaf762ff0b97ba9f9af456e9bb35d8acbdb80d9fed1321f5afe87d4fdbe7e03a77d4fda96e2bedd8cfa33d80daf6d3b709b (by decide +kernel))
    (s 91 (k 7 10 0xfdd8aebf7d4f68dda4fbf7e2fe85da6eb9eec7f15b44da2753ff0bd96ea575ab58ed2369bb7eeb5ee63691d6bd2dd5efa6ed37b05f50dad763faa5b50ca5d85ead6d376d9b52ead673cfbd33c9faa3687d54fa563cdb5f63fa9bb45da26d0fa91d43c5bb73d4fd6bc79d5ef94fd0f68dd8fead6d37723b53dc76e97a97937f53d4de87ed4f695d6ecb5937ab5f0ffa2edbbae7d46da96d13709b (by decide +kernel))
    (s 94 (k 7 13 0x157d8bc5fd33dcafe5ba9d9236a59b3b4fdb0ed57687687b4bea6ee5b6d9da3ec5e96d97ee47b01a173ee49eb662fea1ecf3743d7dd0192bacff43c9b9fb72db4ed67b30ec2f65372df9cea47e17e9db50dcc7663b55b82eb561bda1f52fe9bb97ea96ea371db8aea67e2bb01d8bdc2eb3dd2765342f673697d8efc0621dd46e0bb1dd9cfc2ee2b1e6e2fafdf39fa6e98ec5fe2b076e73a91a17ea1b4edbd6eb7ab5d33dd3754fa97fadda968edd374bba9ba9f406cbbb4f92372fbb9ec77e3ba09b8fed6ee73709b (by decide +kernel))
    (k 7 11 0x137a87d6cce7a3b6d7a3bb0ba0b3d6debaa5d52ed3ed3725f55be9f90f71db7deb5ed4bad7d40dc17663b1df85de26e2faf5d8ed0bbaadbd753f667ba8dbd769fb4fd52da6e91edbfd9fa67d49dcded0f71db6bc8bb8eebefec3af9b7aea6f673f1db85da6f63bafdb8bda76d03a8d90faf5a3f19ee57f25d49c73f4dd39d39fa1f63f687d73d99ec97476e9bb15903e8da3bed7b95ebe753be95a7372f93f709b (by decide +kernel))))))
    (s 125 (k 7 12 0x93d49ec4fe334bed27b23b8aecb7583715d5cdbe6ccfb47f89ec2fd3f25e6adafee53b19a2bb29f98da4f68ff39d62fca75bb24ee5f713b50ed7f63f689f89ea875af68792771db97ec27d6bb13d6adc56e27b15a4721f61344e84eca6e5f693ba2ec26afec5768f713b62dbe6ccfabdf52fc265eeae6e5bb29f8aea47e276c5b8eea97627e87a27b2df6eca5fa4d9dee53addd4cda16e3ba87923286d13709d5eeae6d33abd97bab9b89dc776cff37f43da4ee176b7b (by decide +kernel))
    (s 137 (s 91 (s 197 (k 7 11 0x27f60bab9f8efb5e73d98f68ff4bb62eb667cfd5f60b6e7a8fe97d73d2ffaddd0f5733e7e0b547d3fac1b4bea0e73c91d82dc26ed767bb49ea0e5fd4ba8ff67d43edaed0735757f72fb83ed3646ead638db9ed17667d97fd9f5bb477f0f71dd8eed9ed23b15f2cec76e8f6e7b97e93f58baa5f33dd1ed7f70bb (by decide +kernel))
    (k 8 12 0x35ec5fd73ad7a73b2dd8ed9eedcf6a5d33fd9e35e9eeabda4750770bb62ec7765b6c5d84dcb763f2275b36c594b71fd8fea4ee3bad9b53cb9b52eb566be947ebfe71d94dae769b6f9b38eba763f31652dae682da2ee53b05a53b0598b693d62cbdb5eea0fe0bb47f8ec89b41ed1e62da96d23abdf52cb9b85da4763b47fe0baa1f85dcbf5132f76176d9b8fed7eb3ec2ed4f69bb0fda7f62fe89d73fa0ea5da9f58b19fe73e9fa3bb17fadd9eee3bb1793773dd9cfa7e9eece7db3a67fa7fe6ee7bb43db3fb768ede1ed1bad9a8fb4da735e7d8b65fb83c83b5eead644eb56e3ba89f52db9ee17673b (by decide +kernel)))
    (k 8 17 0xc1d8bfa17517f2fb6afa1f65fa93b2dea7ed4b21f63fa9fb52ec57dcf6c1b4eea57d4b477d4bb15b5cdbe6cf7a8bd48fa4ed4fe81d52c7fd96eb16d4f1eecf7ac5f4fdc5ee3bb17f48ec2ed27ed5d8bfa9f617751d49fc76e13a91b2fea0ecf7751d98fc2f53b697d8bfb16d3f6bdb40eb976b762e8afa27db31f7e631f74ff29e6cd93b5cea9639ca5d98dd46e63b25b39e9f649ea46d4367bbb1ed1ea7d07da6d6fbc5cc1da1db5754b4c6e73b47b276a5d98fd46cfba7bd49c91b50dc2ed27b47d85fb57e63691f4eea07d3f13f617b47b4fc93b3eda2edcf6bfb (by decide +kernel)))
    (s 95 (k 8 12 0x14ba8bd67da2f4cfe7df5cca58c7717d97fce64fdc774d7aa5b5ccb7b8bea4fd9f42754b20fd6f667d5efae756f66bfa9dc1f5832e65bec76deb5bed6fa83f83ea46d3f2f7573705d9ceaf6dd3b67b5ced37e734dee3b747d3bfaf7e93abdf5cc77d3dc6b94b6b7b84de2ecbf6bdd4fd01a3b33f4efae797b69fda6ece6e2b4e763b6f5b3edce759ff15a0ba67d97fce65edc26d9facfd5bd9ef59febdac3739a3b691b5ee99fcef35763bf4da8739ed7badda13f1d96f6a5b52ea974c76e7d4fd99f4d72ded3fae7d52dc575731af54b6b7b21dd0f5cff3799f637b74ea97cf7e67f5efd1fe8faa5a6f71dd48fc2754b20ed7baa5f35dadecbf74fb3feaf63dea96d7bb67d67db576cfacfb40da9ecf7a7ff9cea97507e7b8ff659d31f8dee6f717b5eed3fecf07e9bd09f53eb6696ea9eb1cd5f48dce698d9af54f286a6ecb6db3476d6f69bb (by decide +kernel))
    (s 91 (s 142 (k 8 13 0x287b79f6ceba7d43616d4bb43f6eda9765bb43b9ed4db5aea9e5efb66aced37e874b6e63751da1c89f52c79da6fb67e9f6bdd9ed4fa2bf4daaf689d74ea97db365fb5eeb66b7ed8f687717b74ea6f543757b67de6ed07f43d5ec43fabed87663f67b39dce76c34c7d4bb4dba7db9ed07ae9dc5dcc7e63b3d9d3f67b4deba7d37ad9f73d4dba7dc8ee13a93f2cec2652c83bb3ee3f6e3709f96eb965cfe7ece7715dabfce652d09907f4fb84ea87ccf19757372dd5eeb5672c59bb8ed6696fd86edf687bb3ecb7663767d82c899b3286d37737b (by decide +kernel))
    (k 7 12 0x115d4cfcf760b6bd8d7f05d90fd0ee2ba8998b19f57bedd99fec5aab6e7db0fa2e44ea0fd1741fecbb47a8772db48dd5769be9fb52ed37e5bf159232e6e5bb6ff6cca794fb639d3246e7326ee6374dd82fd2751bf43d5edcd6e97b31a6f4b6d2bb3df82fa9682ed0fe0bb3db5ec91b35ea7edcfa71d45ce7d96faf652d99ed23a9ba0be71f67ed365eca5babda0ee2b68dd52cbda33743dabfcb698ed2ed7bb4ff39fb9edcfb2da9fb4fd39da6eabdcdee53709b (by decide +kernel)))
    (k 8 13 0x149d3cea768adb9f507f4ff21fd3f65fe9db94dce7523b2ba73206e73b23b40ea4695ce99eba9df9cda6ed07b2ddb3dba652dcc6e33ae9a734676733a69ada7754b71db9aece7e5faa5b84dcaf657b59f95ed26b1db9764772dba0ea97693715ba6ea964dec1e95da2f5ebf39b98dcc762fe8fdb8dcd760b3d652d57f95dce684db06e0baa5a97b2fa53e9df5edca766bf2394f6f5facec5f54f2f69adba765f296e136c5b33ea0757b45f61367db2ee99fd4b723d8ed07d41fa0f61367db3fe9a766f11fccf20ed4b74fb4fec7698ec1660d399eb717da6d1dd9cdc26ce7705d7ad2fd8cd09b84ecd69cfc76d0f6b5b (by decide +kernel)))))))))
    (s 115 (s 133 (s 103 (s 122 (k 8 12 0x4a76871cf66f6cbdacfd676cf6bdd64d35b91cbdd91d29ba7d9cf4d31e6b0edf6e9fe73d3cfcdee3bebdd41ea96e83ac9b4cec8fd930fee2b75db5feb0659d07f96fcb7647749d42ed2e83fd06e2b737db3ccbfb1ea176ab707bb3eb275cb126d4350eeabb53f55ed3fe874d6e73729b40daf7687f55fa1eaf76ab729babecdea1d1794b476e0b76fd94ec8ea7dcde53ed3fedfa8bf9bdc1f62b737d91dd76d7bacbdaadd8f597e9fb39ec8fe53326e6fb55d53d9f74e71fe65db2f68771dbb3dd0f69b4a7e6fb67a47749bbbed27d4f2ff52bea7acf737993b49db1dd0ee2f731b (by decide +kernel))
    (k 7 10 0x9aea1fdb3a91a3368bd9bfc669aeacfe9ff35d8cfcd7693f15b83dceed67abdd8cecb6c9b4dee87b05d83db274873cea4da2f49f1fe9bda0eca7b07f5fc2df41ebced2b731b52dcc7647b15a3b4decfbad5fa7ecd7d7b757d5fcb3dabfce6a7db5766f681b6aecc6e33709b (by decide +kernel)))
    (s 95 (s 137 (k 7 13 0x58f517b63fc7daae50ea4f523e8bbb7ddaf73f1f7517ea1adf737b76ec2769bf05ba6ea47d4b456e8f747d94d61a7353ed67b1df9dea2e4ce977d3ba81b33dc77d17a83b49ea764fd9f6cf3aa1d98c8bbb1fd37517f6ff45eade9bdd0f6bf72db40eb566ae8e6d3b691b8eed1f6730b6d67b47fa1ed3ec876a5baedc575ab3b645ea7e49da7762bf15d98c8bf6ada46d734c754b721b3becef6874276772976a3731b50c4fba6ecb7d0b5f7d73b51bbbeceec6f739d98fa0fcff717b (by decide +kernel))
    (k 8 10 0x30763baeda6375fa2ff43f82e99f54b74dd3ee9a694dc5e7adc1ed4fb1df8cebd63edc57633b01a3b735d8efc567ada46ecfb35a2b4869aece7e87466d4b681d4efc57513ab3a3b691b5eec67e63467603476d4b74dd90ca5d8cdae6d3bb29a2b3d6c6f74fb90ecf76ef731ac3e91d2bface98ec5641eacec9f657d60fa2e65edbfc8f07edeba9d913b09b27d88edabb19f7ac7df9ceacfd23683d3beace35da96c6f74fb4eeddfe03b63acf701d8ceaaf62f637b52dcc766bb19b5cd95f507e37f76ec66d83aa5f8adebee0f73bb (by decide +kernel)))
    (s 79 (k 8 11 0x197b37973a6bf9deae76af6b3ba3ecefdcbeaba73757d9ced5fddbb15a0b51ec93739d40fceed97713b65ec1fdebb07f39dd9f56fe6bf5ceacecd7a7df8af927d9767dd94eaceeaff57da3c59b59ed5fd0b707b7aecc763b739b89de3ed97a87d9bd91f66f55fd67f67d98cc1f35eaced97713bafdaf753bf159072afe0fec1d44fc1f6cf707db3fadee27715d8ccf5a77ab7a9b69dd72fc4fdeb4e6e43ab9f44eb97e2bb19f9dfa76c9f721d72f947e77a9df72c7dbabdd474cf707b59d9c74d7e95d44dc7763ba49b60ec07e2755ee2ba1df83dd9ee03aa9973e87aa3707d3ee8f7d03a4ff38da76cfba8d9530f7cd7a71b44dceed9774fb (by decide +kernel))
    (k 8 12 0x9bea2fd43b43f6ddb2e65ed8ee6fb2dd8eeb06e636e5d60ea26deb6a190f757d65d3bb74eb2eb3eca68bd1dd84d19ba1db2f63bab3b5eea968cf9cee3baf5a13b19b43dcdeebf681d43ccbf55d07d44ea2e72c69b76cb9db3ed76a8fd0ed0fa8d8a3aa5b9cdc66d676a1d9dcb3d45dbd7573396d83ae5d60c57b76fb6603dae7567ecb93bedbda1fae75676b9d65da26cefacbf35d87eedf6cbdb3fb0768736ee13a49f8cec767aeca6ea3683d65d3bb59dd5ed97b51f25ea2ed67e67ba7dcdf60f3d759773b9ebacbf43dd9f573a77b5eea0e3efa1e5cc59b72ecef4ef6cbb89dcc7593acb8e729f50f743b44e9ce44ea1ee6f689d3bfab76cfe6bf2ceb9656c77b55dc4eebf67fb (by decide +kernel)))))
    (s 137 (s 63 (s 143 (k 7 12 0x4775af3e7597759d49ccbf7aed87e3bb2fbafdaa6e5fb39a4ba9ff65fafeacc5db65ea1fdebb39b92c81b7aec77d0fb05b82ebe6d276e9d9cd17f33e9ded57ebf94b751b7ceafe6bc6394ba67957e77b5eea975731afccf6abf8bdd0ed4fb21d35dae7daf407557e77b90ea97d17695d35fc968eece6d3f6b7b (by decide +kernel))
    (k 8 13 0x197b57db3c6bf5bdb97677a59d55db06e0bae9f61dd6760bac3a8f6cbb45ec5f5d330ee0facbbbddae7677ecba77af9d43d9f660f9f757b659b65ea16e336cbd94fb2f66f78ffb5d6bd3eeb0e3bfb2ee8f743bb7dc5f64bb158efac1d5ccd7b4edbe6d4faabd33dbd6e2faad9cb29fdafa81d56dc565cec97d3b6f9b3beb0e65ce59eb659b7aea77d97af59cb685b5aed1fecfb4793f68ddadfbe75176d7b61eb2e72dc26ebf62fd49fa4f49fe4bb5ce9f63bfaaed6f547603b43b25eae768f6cbb3bea4fdebec3b5bd67da8cc3f5bc43bb0db5768bb17ba2ecb6b3dc07e4baabfa3dce6a1eae66aeb2ed4bb43f61db96e136b9d35eb97d87767d3bccbb42dcbedcbb018cf1dfcfbb09f2ccc1d7af967e93b09b3bda775cbe4f97b20e8bdaaed43b7b9dbae5f8bd9eed03a41f34cd7f8ce9f6d176bfb (by decide +kernel)))
    (s 79 (k 7 12 0x32f6cfeedd59dc9757b47ed83acb927ec1d82cedb59ea76ebf6cbd60ebb754b2fed136a9baded5fcb332f69f6b9d5fcbfd42d9ae76dd5f5f32cf69f6bf923ab3f6bd79b1b6c1d94ec1fe2b7258b36bfd3ef9c75f3296d0b6bdd92eb56e2f426d3b717d5ffa4ee33747d41e9de98dc7e3bea4ee3fa95f5cd5dd82fa96d1367bf49ea475abea591368bb5ced8763f296ccfb57a976a5d4bec7ef17693db3ec7e9dd9cecd76b7b (by decide +kernel))
    (s 95 (k 8 13 0x3deaae7ad17d72ed26e0b657dadf9efdb3aabbc9da4f5db397d071efd07ad7957717f94ec16a4dd46e53b05da4fc863ddc87557725b4ae98fc9fa678ef705d44fa97d67691d83d01abb72197baa58efeabb44eb57d6b2d7483731d6afaf648db0e45daded07ae5d82fc7fd2b68590ba8bf41cedf83fb66d57aabd48cb596f695d45cb7f83ea57cfb2aeddb72fd9dfd0f60f2cfe77a77b82f93f62f67bb3beaaed4b689b64ea9ed536e5d76faf62cd3bd52fb97d0b6abd72eb5642c8bb42e9ee45cb3b80dcef68f277dabebda13719b (by decide +kernel))
    (s 143 (k 7 13 0x121d7ccabf3bfa976efb1df55fc5fea3705d92da9763bf51d8efc16e4b3e6c9f6a7d59fb0650facf52b2d68efcf760b75dd8efc96df3689d59fb5e92eacfdaf29edafa97b33c97d59f8bed13a9794f497d67e4fbafda9f50fa37b6bea5eccf2cf45f6d7d9cec9659d93eea368db84ed7e6afb5752facbbb0dc77613ad7b65d2fb65ea5fd27eb3d52dacf543743b80ed07cef59e65ed0763b297d13705d6cdd46d4ba89f6cd3bb17daa6eb7a7bf5cea9655d9dfcf7ab3b4bd3bd48ea2fccf69787f6b7b (by decide +kernel))
    (k 8 12 0x35f51bea996f2df677f19d65dc1ed6bac9953f15b72ebe621cb5d6bfa9f5876bdd53ea8661dd0eebf236dcbb1594faf5b53ea2fdafb51bb3ed0ee036a9ba1ea2f62bf67b9decb7e2ba1fd38da2ee0f751d45cf9b5bdd86d4bae5f5cfad63bec5e7ad05987719d3beaa6d97701d96f9afd173e65bda16d3baabf4eeb0ed6baab94fac3b46da9f65bf1597bf19b50eae751368bd53daa6e5bb498efa93b80ec5644da9e5bdc26df3a59fb3fa8642ec266bdd1764b3d66bea16d4fb09bafd9ef4c759e8bd43b60eb57d7b427e3363fb (by decide +kernel))))))
    (s 145 (s 132 (k 8 12 0x23754fea9f53ed9f53b719b6dec5644fc97567b89b1ff9ae4edaf751b29ee6b6b5d6bfb2e6aeb07d6f45644d9c7503e8dd92eaced971aee6bf25d9dfacfd97466d3b6b3da5eb2e9ada2755378fb4fdc97567f73d53eaceea32a6e2bb39d8edc66e77abd96f71fb5aecd7e9747f56beb7d6bfd36d7b36ed7ba87f8cfb2edafb5bf80fcd756f496e0f537d4fabdb61dcbedafac3ab7f61d40ecd6d532ced87b1fa33a87d54dcc769f55e2ddacee7768dda7fd3f50f6b3f1becee98ea1ed67e4fb59e99ed17707d8cca99976cfb (by decide +kernel))
    (s 124 (k 4 6 0xedd8bd07d9adc5756f73bd43c9fa0fb1fb97d19b (by decide +kernel))
    (k 8 15 0x43ece764b4eed974ef59756ee6f32f457ad7b9afaa68ad67d92fc66e9f6b7dabec66e77f67f43ecded974df50ff1dfc7dd6f583ab58d7f1df79db5fdebb35d38daa68efb2ee9f69fb8aed4f6976b7d8ed4df4ccdbb35ed4e6dcd7f53dd9f57bb1df9adc6665dcbee5bad7f8ed3bd59fae7673abdb6ddc7756bf59d9dfacee3baf597b671b59ea975b35476b371db9ced67d67ef5b6deb5ed1b735b65ecbfd536b3d9afb5e5eecd7d7374fda8d1db8cdcd757bf2dd6bdaf7573767d35face5eeb6ee3b6b7b8fdcef4d7b1ff5bdae646ea77d5b497daf759d72fcd7db327fe33a9df72cb9a93f4f9ebb59b8fdc67507b4faaf16edeba8bb67dcefc9fa87913ac9a5becfd92da96debb25f67fbb753fecfa9f735b67eaa6d6f52ed67735d5efd6fecfb178e34ee8cea2ed1f6cf9876bddb3face9afc6755327fd73691d67fb0ed97707b (by decide +kernel))))
    (s 139 (s 97 (k 8 12 0x6cea3750f276dafea7a13b1d913e878ef407e33aa7b1fdce75834d7e03f6ffadec07687e89dadd9eeeb7b439b76a7b3fd9f74cfeabf7aed2fd4f6cfb9bec1760356ee0bb35d7ad01f97dd0edb7f5bd82e9c7d9ff07b44eb6652e9c7d9f743b55dc0768baaba0f719dadfd7ee03b5bd9dd07b97d9aed1f719d52ea2638d87f60b4063fddf750ba5df44d51b50c7bb7ae9ff4d7ea5fa8fc06e9767bdadfc0760fb35b80ec1e8cd9aee77705d4ee9ff57b735b83e9ff53bebda03681b47ec564ed39d9afc669dfa6751f2a747b751b80da96d576bfb (by decide +kernel))
    (k 7 11 0x15bd9df9feb0ecd768b21e6bd43b60ecefe6bf45a7371fb60ea9e9dc3fd60fb5ee5f731dadfb5fe63ad7f7aed0ed1f6a7d60ea07daf72fb53eaa7e3bebddc4d8ffe5fb39aa3f199eba87d6bd1dba1da06dafac9a734c6e3f709b9aed7e47f9ff583a8ff60eb0763bf51b50c87ba1dc7ee0b6c1d5aca5d5cfa376a3aa5b80fc1e5ad9aeea3b35fadfb5fcd7e7b97f68fd52fad7ce7a81a03ebfb72ec1eeabad7d35dae751feb9d5acd7baddc7ed576f3b (by decide +kernel)))
    (s 143 (s 121 (k 6 9 0x497677ea5f9aec965cdadf523f25da8faff6a3eb7a636b7d9dda96e77aaba6be77d4fcb7b5cdc16d17ad7d9dda2f5afb3bb5ceb5e55de2ec77ed7db5d25d83cb7d60dceecd7689da7ed9e3beadfe776a5b54eaf756f6b9ba8ec77eb3f35d97db5eeb7701b (by decide +kernel))
    (s 101 (k 7 12 0x125da1c7ffaceb6e46dc17d1bab3f8ad01b8aeace80fa46df3ab5d53eab6d7b2f74e76add7cfbe750fedbba1d9fee73ad5f97d1da33697d56d1df3eec16d53709b76eab760ff7dd7cd35a0b671b83eb97ef3b01b84ea1fc87b2df4ed0997bb35acf64bb27dcc763bb05b6ddc17683ebda6bb1990f6bdd8cd01da8dceed3f67fb49ec17d536b9b (by decide +kernel))
    (k 8 12 0x25fb1da4baf5933aab9af759da2d41b43eae65ceb0655dbd757b735b92eacfd835c7d0fea5d5bcc195774fd39cbdb8edadf62bac1b8aec67d6f3d757bb35b9cdc963bdb074a7e81d52fcd753beb9badda3ed6fb61f9aed2e9cdc9659dceee036b7d8efb57deba8fd3cfd475f371db50eb07df3477d0f6b9d52cc1a9f743bb8ea7fd5b297e5ba9f95b2e6d6fb51a3b725b82dc675afb6bb5beaafd7bb67b59eb074fff43b8ccb7ae3681b8efb07513e8ff53cb5d1fed7ee2baabb6bdcbed93b5b8ffa9fba4eaf74a7715d5ec4bfadd9ffd1f69dd59dceed3fb43da8ec97d4fa87fa7d43bb8dc76e0b709b (by decide +kernel))))
    (s 131 (k 8 13 0x13bd52fae753bb3bb9ada77573a9df9adb96e63b21b98ea97daf13f53f2b66bfad7d1b71996bb09d6bcb5f46daff57335f54b35f51b72fd84f9fed6b69db9adcb757ff2dd46c9fb5bdc96c87ad9f3bf9ae52ecd676d4fd9afc56e13a8bdbdfa86a7dc96eb7725d92ed268cdceee6bb15ab3b098cf4bfe33671d8cfd9fe5f4eed1ba89f3eea369afbb6d57671d4eebb753b4bee3368bb47dcd75eb45692cabd8cea2ed1f6a799f709d5bd25f8cca1d3ed77f27fdefcf7749d35fdde27fbb7633e6bfb3d91f633e9df35fd4ee7766bd4ee99fce3e898776edd5ec89d80fa76cc76abb8cea77cc7a8fb76ea7638ea77e0369189f69dd31faa68cd5bf33da2ed7f6c3b67e9cfe5fa87b49eb2661c8db5ce9f757bec3b90fa1f593277e2b427e43ab9b3fdacf64330e46dcd6d93af5f61c8dd9afbd7e436a9b48ea2f49ff2fb5eeafed87eb9a336cbb (by decide +kernel))
    (k 6 8 0xa9d5feb5eabed9f57f75bb9add9f64374fd82fad75afed7d46fd46ecfac3f5ffad75af735b84dc96d4babff60fa3f54bf5bb5feb07d9f53fdaf30f54f56ee13719b (by decide +kernel))))))))
    (s 125 (s 107 (s 151 (k 8 13 0x1f3b35d5cfbb6e5bf4dd96cf9d6acada5b316d6bab9a6be9db84dd9f6aff35fa7fa7f58ba83b5cd45b86dc8fddbb5bf9dfb275db53ee1bf21b46ea6e4efadf5cbef5d9afa76e1b69dd79eaffd6f197e6bb57b96ddc75fbf51a77701b8edadf54ba8593b665daaeceed276d9983aeda5bb3b94baed9f3646d8b683b7ceb5672ea96e1342758be4fb48ceddb3fd5ee9372ddb4ca5f5aec8ee93adb9ab306e0371dd6dc87d52fbce4eecd6ddb6a5d9ad35d4edbe6d73719b52eb1754be97d94fd3621dd276cf4eee5bab7f52fd86d3fab797fa97b52c85b76da2f6dfa9fb55eade45fadf53f74db96e90eb0c8594b663d4fd29da0fa4ed836d5ba4ed1649eb07d6f356d83b57a83316df3713b (by decide +kernel))
    (s 167 (k 8 12 0xf5d64faafd43ad996bf3bd5cdbced73a9dd60db6ee2bb199abed5d44fc77d0ba85d8addee76dadee5bad594bf19f95ec76de76bfb64e98e6aea2ee2bb67d9dfc76dabe63dafd3b8c7b7bb76daded83b31a0f467d6fb3dd9dda868edbcee1bab9a3bb0df4edc7765bea5f5bfb0680db6ecff6fdd9dfc1f64774dd42fb56e77ad5d9df9fee73afda1bf0993b6dbb8aea16a3eae66cdd1f6474b6ddb6a5d42d19f91ec1f51324652cb7b5fd1ddb6fcae60dcb6e1ba69d3bd1db5fe9dfd0b276d23b19f62dceee5baa5f8cfb66de769fb (by decide +kernel))
    (s 155 (k 7 10 0x50eca660fae66dfcb75eb3667aec8e96ebcecb7715d8ed2396fb39a536f392769fba6ec57e1b53762bf29ba5ecb68eda4fd83ab9a3bf4df94d29d4fdb6eeafb2da1bef3bb7dc8f5e74575b76d9d7ac8bd60cd99eb5bed3f6a1dabcb7f90ebcecff75fb (by decide +kernel))
    (s 163 (k 8 13 0xdbd3ceb26e77f2dd91ebe69dda16e2bb139b7a51b6dea5fe77739d94da4edf3ad9b49eb57df327fd27a85973e93d50cc1b6dda3ee33a77da5dc074c7f29983f19d5cdb6ed83ac5a3bac9b6ac8bd49fb57517f3bb64ed9fcc76b7b8cea7765b4a753b24f69b6c1b8adcef65b2dfe1b6dbb38ea7695ec36de767fb8aec767efc5762724f56ff1dba6dc776334e6d3f76fb91ebf76c3b6fb9ddbe75b36c1d7ceb07ce3743d7ed15f4ada175273665cda3edb7ab7d46c93f8cec564ad139436c1d98cf9a1b2df6276fdd8adceecbf67fbafda9767744f69bf49f9dd4dd96dcd766ba9fbb3d2b927f1db6adc575abf1d943f35d3bda1765b3f762bed9b4fdcef62ba71fa6c77b50ca5d34c63fa8eceed0b6b7b76da6754b3b7ecbf2bd6adc67de76bfb (by decide +kernel))
    (k 6 7 0x9aec67e431ff6df69fd9afc865cec36d7f6abd2bea7e79da2f66bb19f8cebe6d3f77fb9ddadf583a97b7aebb6a4db27643723b (by decide +kernel))))))
    (s 95 (k 8 12 0x8aed17d57a73b9aec6664d3bb5becc7e77296d4baf597baa59eb17ed93a91a7770bb8ce97fe33b3bb4eec67e136edd8cfc865cdbcee27b35aafb4fd4dd1396f71db89eb57d6fec9d9cdcd7603eb7d8cfce6e0f3b6e7774fda0ca5d5cd19f52ec06e77677d3de9c6d2324f53b256e63a979272765cda9752fad5b80dc76de771fba6e9df54b71dd4efa97d93a9dd52dd3ee33aa5f83d3bb79db66a3ea7fdcb2df5173268ec9bbb3ec6747b1dee17ac1f4ed01bb2ed9f503719f72dd776b7467e3b70dd8ece5a8ba679cb1dee8fab793f713b52dc4f6b7b1db4dec4ebddcef5e7b01a3f71dacf663f5bea2ed2fa5fa9ff61d8fd13b4fdae6ddb6a5d8cfa7f4bff1db89d47f31ea2f583691983ae58cf27e52dadee13afdd4ffc76d37b79f8cda5edab72fb (by decide +kernel))
    (k 7 10 0x23fa93d97dbb7e17af9a17abdf2ffcd762b4c6a2c87b76db275eb70993f64fd3bea97cff65fd9dca5f5cc9fb5cea1f57331645ecefd4bb1db76dc66d3fab9f52ed668edb7680dc7ee13a85d8eec869ddc06cefb3b90ba5ff5cd9fee77ab9f96ecee8edbb6de7b2fa5bec1a77a3ff98c57b80ec7750fa67b84da26e13b3bf9ce97fd7365fd55c87b3fdc7edb76b7b (by decide +kernel))))
    (s 121 (s 107 (s 131 (s 134 (k 7 12 0x109d92f9afe97f2fdaddb0757f1afd3ff4bf55d47d95da7f697f4dd9ad2bb42dd5ee6baa5a5fac9b62fcd765fb35fb2dd064edcb6e83ae9f97d45f55ed3ee3f6edd35faff53bebfd76ddb6d3bab9b43ecd7d3be8dd76da0eecfa9ffa7fb3e91da2f5db24758b691d9ac9db92da5f65fee9a3f73bb (by decide +kernel))
    (k 8 12 0xa0ecbfcd7a9ff91faff4d7b4bb55d17bacecaed4b71fd95d59dadfdb638fa568bdb26d93aa593bea5d96da7762f51ee57b1998776fdaced6ee5bf17fadecef6cf73bd4ffd3ee5f48ecd7735b62fd2f557b83b96eb6753bf2d94b73bd96c8dbb6da774d7e8b94bf2fd35fb26d2372b9b3aa5d36dd37d3fa9db27ea769dfc7e46dad6ea3ab99b31ff53b72fd96eb27e976c5b56dc96db3b29f55eb17d6f1976572fee5b6b9d3cecbf65b6c5b91da7766bec5d55fcbe55eafee5b71fb9decae95ee0ed6fad9faded26d17a9da77767b45ecee97db3f56fa7ff5beb3ee5babfb34daa758b4bedb3b2d89fe7f93f6c9da3eaded1b74bb92dadf57f2e7507e8bb5bea7635dd2ff17a3bfb6ed9e97ed9fec76bfd4ed9aed9fab9adbabfb41dceeedbb53d4fc9fd35dd5ed232aee336edb (by decide +kernel)))
    (s 132 (k 7 11 0x117d92eb2758bf0db97dca751beb594371dda3d2bf62eb3fd7f43765f66db46ecbf5f369db9aead763b6a1b9aec66adec3769f735f91da16eaf72fd92fb17d1bacff61ed1e46fb16e6b6c1d5fd25d97db176db4d646fd3642db56e936f9d64d2fd94ccfd91cc9b62db1751be7fd97cc9b56dcd764b5af5274dfe3b725d91dd2f6bfe9dd5fdc5ed8bac1d8cdcbedab72db (by decide +kernel))
    (s 128 (k 8 12 0x26fa9f93bb51a77f2da77a9df60d3bd96d0db5aeb069dfcb68eda7ee9f74fd52eb27e5b74dd92fceeddba9dd92fd276abeedb96ca5b9aecf691dbf7527f35d96db06e3374bd6dc65da8ed5ee7774dd52fae6a8ed6fd3fb51a476b5b6cda9f4cbb35d4bd57b52fb0ee6bb35dabdafee5b71db97dc8f4f3f2fda8db067eec766cdc5ee6fa4fd55da1756b35635fa065fdaff65ba639dba77b97dd4753f76992f6abdc5fd5f53770dd4eebb6ed36bfd9afb168eea7f57fe97a6b757b62ea46eb76a5b55ea7fd8ba9df5aeade8edd66d37adbb91dcd76afaa7a3b723d5fd5db3bea7e5ff9aee77a6bf4ffa5ed8371fb (by decide +kernel))
    (s 134 (k 8 13 0x14bd35fd6e8bfaaf717f5ba47b45b8ed2fba3ecafe6bb5bf8ed2fba7ecafe63ac5f3cdaff573276d0b757bbfeb3e4eeb3e60eb17d3b27ee9f75bdcce93e45dd0757fa93b8ce93ee33ac5aaf69db8ceb06e5f73bba2ea76a3ecbea2fb1646db3f5d34d6d3bb25f97eb3ea0ec8ee7bb31b62dc5f64bb2fb98d2194b6c9b56eb3e52ecee98c9db7cdcb6d03a6b903b23d7ccb9fa8ed4e92d9aed57691d92fa4754f69bba8ed6ed1bab7db2da2f6c7eedbb0eb6f6b7735b67eb6f6e368dd60fdbeeffb53b74ed6ee83745b4ee99692cbfda8fa76a8ea4fd7fa8d93b6c1b52da07513e9bd46c9db8ce9a6d6b71db52eb3e5febb6d9fb5fd3bea97d5775bb9adb3f6bfb5bb8eda9f6a3b5bbadea7ee4774fb91e9afdf3b23a4b697d7cfc8e5cd9ff467f5ffbfeb6fe47721d4bdd6ee7771fb (by decide +kernel))
    (k 7 10 0x4b75abeb9d8cfa4fdb34bf63f6a5f8edcdf63bec1da4cd5f7cd47baceaff63b6b9daffb0752f73bb8fdbb758bf1fd5ad9f763b306d73b59d62dbe6e5f72dd3fd5f8d7abfb97ec868fdd2757ff4db4eed2758b719f4deaaeacfc7edf369fd5fd49a57e9bd8fdb06e2f6fdb (by decide +kernel))))))
    (s 95 (s 132 (k 7 13 0x6bdb3fa9760f6a1a57b0da2fea5d8cd9df53bf19f52fc162ffa4ed03aa1babdd26b3ea97593b25b83dceed7ba7bf82ec2f63b72bf9bdd9f6772f7e6b467e0f6a5d8eead766b735d2cda17537e83b5edc5edd3719d4dec77eaff498bfb25a5b72bf9bdcd763bebdd8ed67f4fd19bb3ec96e5f735d4efd36a6ed26d4fa9da33f378bfb4bdbedcaee5b6a7d4bfd1f6a3aa7f4ec81b98daf6e2f6d5b (by decide +kernel))
    (s 92 (k 7 10 0x10baa7a0f19750b1e7e1773bd8ffc37e5fb0bb8cec9683da66e0fb0b937b0ba0f276d4b69dd52fb264eea97e0f69fd52c9394f416dcb725d52ea4e98fc975cb2769ddc66d7baa5d5efd3eeaba9df72d3bb9dec96e03b3bf8edcbeee3b49a63b57b49fc37663ebdb8bdcaf69fefdd72ec17553649b92cabd5bd9ceeb7b07d3dda5f56f1aee776b7d44f9e64bec5e3dda6ee3f6edb (by decide +kernel))
    (s 97 (k 7 10 0x2074f74b7d7ba9dd96d0dbafeb9682dca763b59fd37e7fd6eea6ee5770bb9bdc77603f0bda3da6f61729ee17b3b9bbe6bf85ec3631fa6eecf705d8ceaf7e3bf57d3bda5e80dd6ee5f6a5d98ecaee17f01a1bae9b72d17b8cec2f54f6bdf8cecb7d8b72dda2fcb753b4eee4be85d98d2dd92e8be4edceee336edbabe9afe5baa5f8cfaf6ddba71f31ec2ed6f216dbb707b (by decide +kernel))
    (s 142 (k 7 12 0x2cfb2ff8bd37d3dece7dbb71fbaded9e3bfa5e97fc5e9ae9ef5bbf51b4eeb0639fadf69f73ba3371fb80daa763ff1fd74dc16d7bb2d8bff37f85dc0765bea9f7ed2dda7d0bb5bec366eec06dfb47ee6baa9f86ec66dfb4bee17b01d39dd6f6c7717b48daf76f3b05f80d2db3cecb7e17757dabea9f69f663bb3d2fb8cebf69bf93e96ec07603b57b9bd53bb3c63b80ea5760325ed4f4aee3f72bd85fadf5fbec1d80dc7ed33ab79436bda2f69bb (by decide +kernel))
    (k 7 15 0x21bb0bacfe97a5fe97d5bd1fb3dedef4c7631d4fdb068cec2fc9fe7fa33b0bf1bda76e6bb19d82d1fb72dc1ee57a5ff8bfb7763320e9bdd8f62ff0dbbbeb176bf1eed3f47fe0b72bd39fd2f65745f63342ecbf66bd5bea0ee776e9913aa9f5bd2bd8feceecff6e5b83dcb7633ed5d60eb96bdd95f66fea79dba6dd4cfa9644d9f633fb9631dd4ed2fa95f53d2bb82fc7ee57aedf95ecb6d4fb67f86dc5ed37731b (by decide +kernel))))))
    (s 91 (k 8 12 0x213b1d91720fdb7b09d28dcc765bb1db85da6ee6ff37d8bdc27697f67f35f93fcefa83f9dce9d84d9fecb7a8b907e8bd41fc26d9f75bd5cec2641dd2f67742661c6bb4fdc1ecefac1d32f96e86ec168efd5fd57677f52daaf527aabf9beaaeabd9ded4f2e6eb7e8bd3cea5fe2f17ed2ba9fb82eba644fc8fd2f56fcefaabb91eba69dda96cd773bdade99fe2f476e1be8bd6dd57a0b65fd5cfa375f3417e63701d5aedae45f9c76cf5be6dd99ed4bb01f6dfd5ee3b723b96eb6fe0bf31f44ea975b3701dabd8ff513366b7dc76e6f695d3cfa5763bf2dba2ed6fcbfeedf8bda5ed3771fb (by decide +kernel))
    (s 103 (k 8 12 0x26fa61d2dc7df5edc976474eee57b37f91d31a13757d61dcdf4ffa8bf83d8efe0fb5bb4beaf7d7bb1db5aecdf57b709b9bea5e34fcb7e0fad9b9beaf6d8772bb47da2f60bf05d60da4640ed6fcc7f0b92fb47d40d37b83d2bb61dcdf50f22fdb70efdb7b5bb5eec9661ed7ed2f41ea3ea0649ce5a6f72bb84da9ee17b23a6ff0dd60ea1fe17f37b34eaf660faf750fac1b9ddc1ed4b681d50fb565afcdf617a69b50cc1b95e9cf66ff079d36bdb84da0ee3bb25d86d09babec776af29ee9f6c1d91fc1757bb1db53dc37583e97b8fda7765b43760b47e85d31b95ec26e0bb19d8fd0dd72dcc6d8b6dbdc4c97a1bb1fa0b70dd8fd31b95eaf684db06d4bb21a1b55f5cb426eafb67f45d1ddacfd5e3fd2bb85db0ee6f69bb (by decide +kernel))
    (k 7 10 0x2f7537ab5f8edab760322f60b6b9b5aec77e5fabdf84dc67537437d73717b86ed2fcf7a97baced2e4bc8ff95da6f6574b7df3b6fb4be8fe1dd2bf47dcded4bad9f95fa7ecf7aa7957a5fbadfa5fe5ff57d33ea97e6f6abd4bdb17557ec5d55fd6ecef677d5ecedf55f9aed3f6edd62cbdf62ea86eb7ac5d35d9dee8bb6ff95fcded2f23ee0f6c3b (by decide +kernel))))))
    (s 131 (s 101 (s 118 (k 8 12 0x48f49fb2fb95ec7fe57a7fb55dc7f66bb2fb49da67603ac9a77e93b3eecee9de8eece7b2bb55dafecfba87d3fdc17647b77b3efbf6cd3b15fa3fc176476fdf8cd05d60d0bb98d9ff53bab3b91e99fe3f6fdd8ae9feeeff45f3edd3ed3f719d97fcaf543aabf43c91b67dc976cff2fd82d23f8ac7db7eec3751b745baccadd46c85ab342f51b416e6369fb98ec967efa7f62bf0bb40ea77d0b466d7f6c3b3fecee8cecbee17ac39433974fb6bfb3eecc769f2af4ff67dd4be9fe98dbf6e3351ed7fb19a5f74fd6ec7dd5fdc2ed3f713b (by decide +kernel))
    (k 7 11 0x2f752327e61fa076134874cfa8db8ccc3b94dc576532f7d3fb13b97eb3e95eafecefa77dc7e9aeeaf6bdd27dcd757b3d751b667b4fdb0ee1769fd89fd67617abdd67da7ed876f9b3eea7fcfff13903b0bf84ccfb46eaa64ffc8fd57b15f89cb9a176c9b72dc8f56bebfa17ecff35eaffd33f0bf54ea0757ff0bb94dbe646ea2f553e9ff42dc16d876d9b (by decide +kernel)))
    (s 107 (s 97 (k 8 15 0x2feade8bfcbfe43a9ffa7fa6765f723b62eb1749f717f5fdcd765fecfd2ddcbf4c7f4df67cbfb7cccfd76ecbee4bb29d97d15b76fafeeb768bb9aebb7e9baedf94fbe64fec8ed4bacff97db3f4cff6fa2f75bda0fc568bfb17cd36c9d62fcd75db677b96da7f6cf4bea9cc5d4eea3647eb16d9f723b80e9afe875bf68766ecfbacff33fa2759f5beeb7717b7adc5751bae9f8ad15d26dd6ee5fb25b89ca1b55d9af62febff45eb3ee9fa8bd2ffb3ed8ba6bf94ced97f61fb6ceb3e46e8c6d3b5475dbf2dfa7ec8fd7f276cd76f9d67c5bf42ebb7d7f68bb27da7f57f27f57f16ed7fb4f99f2aeeaf72fd7cea7eddba79f97ecb6d57697b9dde1f65b25e92ea2f653f35d55ddded57b51f4ed2da8f6c5d35e93edfba9df62d9fb8bdafece3b25d76fa2ed7ff15d50fd9f62fb29b7ad97f673a67babdaaed9f72bb (by decide +kernel))
    (k 8 12 0x2a7aedd5ffc5ed17b4bd9af92fd17527ce36f9d94eafee4b6cfb4cec5e2dc9ffb3ed5e41fa7fccf33ed3fab7ab347fc9fb19fb3ed5e2dda0fd9f73bb86ed4fe83a77f97fa3ed53a97d92ea56abdb16d3f677d4fd4ff8feb176afe77f4fdd2eddb6c5dabeb17e97f1fb62ecbedf36f5d2fe98e5bfb1634dcc750345ff3f0ded53ab58cf753d38e96fd6ba5ff34da7eeaf6cfb55dc8ed8ba4bd4ffb17e5b717d49e9a7e77b41b5fdc5f53f6b7d42f96f5072fe45da1f573eb792f4eee5f6edb8beb1764b4efd3f6edd4beaae92dcbedf3713b (by decide +kernel)))
    (s 97 (k 7 10 0xbfd5fe9eee4bb239432aed4fb43f85daf75b3edd94f42f55715f57faab8cf68bb47da46debaabfabe91eb9cddf9dd96f57fa67f6efc2ec4767dd76c7dd62cbfb47d5bb4fdbb751f19f58bea997ba67d76dbb76eff05b45dd6f4d33175236bdd54cc58cf67bb34ec2ed7f745d48fb175f341685d57b9bdc975dbedd943f0bd74ecd6d1f3d6d5772bb (by decide +kernel))
    (k 8 13 0x107b63d43cf5b9aeba7e13709db3f93feaf39751be9fa9f637d2be9a74972a74af6e5b43db9750ff4bb45da7f6b3a57b64e95ea0c37b84e9c7c9f64fd72e95ed3f2976cff57907757d47d96ecafa4f90fe8df43ea965bda2ee776c9d8ff8df517ee5d48d41a2f73bb64ebf662cf5b5bea97d932df5bb6a5d74dc26d57723b5eea2f65b457db3729d48ed575bb669d41fb96d03731aabb2df8acd9b9ddc5f677ea5d9dfafee77b2997b6a5d9ad55f48dd37663f29a7373bd98ec5ff0f679fa8cc9b5eeb0660ecded574aee47ac9d8adad7697b41f9acc1b40db96d3fb29f5ffaf640fb76cd3a83fbeeca7d07aa5b91cb5b9ceca7677e81b5fdb66deb70bb (by decide +kernel)))))
    (s 133 (s 103 (s 155 (s 97 (k 6 9 0x23bb67a3bb67f4dd96f5cba87b4dfa2ecffaf5d72fa6ee2f67fd43ccbf4fdd675d3a69b9ce98fd83759db0fb2fe732975ebebd97f2075976e9b3fd95f6b318f5036a5aaf72bb (by decide +kernel))
    (k 8 14 0x4af5931a7ea3b43d91eb56d1775dd91ece7e57206d3b6bdb47ea9e94fce7e53b51f65dad6e73a9df96ca7a53f1797f683d6ad2bf52ec5754be81b72db06d17b29f8bcf5f96ea564eec5ec3da46d3f30769bef5f8bd19a73739d5eebd7dd36c9b98dd6769fec9dbbdbd756fb57ba7fd676dff77b48dd9f6dfed592badbb4ddcaf5abebdd45fa7648daf753bf0dd45de1fe47ac1b7ade26d23acb943b57f95db075eb743d4deb07eaf729b48e90e43fa6ea0dc16dfbabdfc7ea4770f6bdf5aeafe5aee1edeb68bb52eaffc9fa7f8bf22e5ed93f5976dbd50da76c6fa9bdb7d8774ffeb7d8bd6fb41da7e60da67687f539bbf2db98daff567a87fa1eba6b7dad770f68bb5aea964edbf765b6d9b8edba75abb57f95ebd6e7bb57d8edba6e0b6bfdabd2bf65eade72db5769b376d0fa83f72c919d3681b6eeba69ccc9a63709b (by decide +kernel)))
    (k 7 12 0x87d53cc3f65ec26e77b0db4feb2fd0fe87d27fafeb3fa0f69f6a7b7ada0f677a9df84ce9f41f93edd3a83f3fda0f63bf19f41eba7d7ff31b59dc67587aa5d61faf6d1faa5d41db66e3b6abd39e88e52fa9f4e7ebdf4efaf74ff69bb41dcc6d57a9b97f1c7d1fabf92b6a5d47f9ce46eaff6f369bb41dbd6e87657dcdd77f52ec175eb6e9d52faf6d6717ecffb6ff60fba757b69bb38ed4e4dfcb7537ec383f13ee93a7fb5fda3f507b3194babfb2fda974e32fe61daaee57717b (by decide +kernel)))
    (k 5 9 0x29fa9bfa1ecae8aecaf6874c6debab3baffa3ee13b2fb5bd17b (by decide +kernel)))
    (s 137 (s 124 (k 8 13 0x45eb0757324edfbb43987747f95ecde8bda87517a69d45fb0ee7775fbb7ec67653693d45dca7527f2bb8aedce7efa776336c59fbac58d7a97b60fdbec8fa9df3bfa2f50b75fb9ddd2758bb3bb8bdd5f653a8bfa6eca695ec5eedf693b9bda7ee83a99f38eaaecefa7ff45fd0755775fb62ece7e1bf1da97e91da0cabb8bdb5770fa8bf56eace2deae6d3b715d60dbf6dfbb51b60ea7fcff25ea8cc5b9ddc7ec9fb6fad753763316ed6fa9fabf683917e97d92ea77d73715dabc9df41cc5d4bdb06e7769dd8ffbf7d13ab9b2fea266ccb7b3eed664fee8ecb3f1fa13316d5772fb (by decide +kernel))
    (s 118 (k 7 10 0x16fb2bd4ccabf5fd9df53f6abd90ed36e5bb45f6acb3b8bdd87693247697eb3b8bfcc76cbb1db0f22ed3b4eee3f741d4bd4da2b4bed7fb3bf5feaff677717b8becee8fda0f52f16f507297d176c3d8bed2623da2652fa5e9ddcbee03751d9deaff677eb7d6cdd1ee4b73dda0d4dd46ed87e8357ed1773ba5f70db (by decide +kernel))
    (k 8 13 0x45ea4eafe9974d707fe97697927e9fb4eea965fdc3766f70dd97dc3765bb3b9cbec59136c1a3bb2dd3fed37d6fac5ae373bb86da96e2f73bdadd1fd59dd3758befdf96dc7f6b7ac5f9ddc36e5fb3bf8fcfdd5fd1fa5bb67f97dc06e3fa8bf4ed0db8edb26ecfb2b93fb3bb96ecdee3f277693b2db35ed0763b75bb96ea9fd3b2cee77ac1b8bdd27683b39ab7715a77b77f8fcc1b97da7f53fb1db33ed5e97da2f65fe85b5fea7fd27f1df4feafe8bdd5f583e69fa6ea16e5f73bb5bec77e3f701b8feb2756f4b6ecbb5ffa6ec5fe5b729ba4ed2765b68bfa6ec5655dcbee136d5b (by decide +kernel))))
    (s 103 (k 8 13 0xa1ea4766ff1db4aea6e6bd19b2deacfd67ac9b40eb5ed1fa85db3dd46a1dad766f6f5b97ec77dfbb3b967a73b64dd8f4cff35d64eceed1f6a5b98ea9763b6b3d64da6ed13ab7f5aca5d7ad3bda3dcef6c7206d3bb41f5bed47d03747adb671ba0ed3691fd6ed4f4b763f307d6b2de9bdb5ee1b691d64c9bf95eacfdeb6fdd60d77f9beacfec7751d3cd37d60da6ee3b705bb3eba7e57abdf9cda6f69bb4b9af6c1d5ece9f97c5fbaddaf756726f56f4e7567691b6bd49b60ea6e40eb5edd3b0dd9cdacece3691d5ae99fdaf67bd5efa6ed4f709b (by decide +kernel))
    (s 91 (k 6 9 0x2cf61bad7b86ecb7daff5fb6bed0684ec066ada2754f29f69772dd9bdc76e5ba37a13b6ba3bae9b80ec269cd99ecbf709d6bfd2fd571fee3f681d44f93fdaff09d6cc7fa3f72fb (by decide +kernel))
    (s 83 (k 8 12 0x46eb0fdfba71fb0fd8eeafac3d4bdaf750b25f66b763b3cda7638eaa650eace43eaf6d1b709b7aea5f587671d5efd175af3d646dc36d87b2df82da3753b2e65ed09bafdc37673a49b46e9c7cbf68dd9cc5fd50cfdb3cda8753b763f91eb5f5eb3f7e1b72dbb7dc2757bec3f4bfc3765be97adf72bd86ecb7d2fb5bf95cf5b64dd875ebefdd86d2db6bdd7ecff723d6aea1e4dd05b8eec36debb1da1b276d7bb57d6adcb6e97b1df5afc8f57b6d5f86ec769cdc26e3f743d7eec3680ed7f6b7f43a1b74db44dc7f697ac3d44dc06d93b09fa2ed2ee1b715b86ec0761b30fd7bb0df84dd0ed2f72fb (by decide +kernel))
    (k 8 11 0x3f7573a9df27dbf7687e93f33d9df53bef591bb099fb19fd2775fb9deb0e60c9dd2dd37a1b73bd80ddbed83a3ff40d35d9dfc7660ed17ea3b1db9cdc36d6ba81f8efc7753b356e1371fb60ea4fcbfe89d60ea4ed83aaba1ba93f0fda3eedf6add46ebd75136c3b7aea7761bf41f7eec37e03456d2768fb44eb0fd6b24f53b306c7f667b86ec564efbd761b2d7d73226c9f72fb80ea5756b6b9983b19a73b19a1b73bd50cc1f7edacf61bac1bb0eb57f2f63ff43eb0686ead6d0371fba5db57573427d73b41fadeb0ee1b6b9d74ece62fdc37d2bafdb23db575fb27761b6c1f46ead6d730ceebf67fb (by decide +kernel))))))))))))
    (s 171 (s 119 (s 137 (s 91 (s 133 (k 6 9 0x4bf63fb21a7bea5d8ad2db4cecf7e8f691b52ecbfdcf4b758bf4bb4fdd0f67b2575ab47f63fad9b52da6762b6bdd61ea965cc99b6edd0fe5b71db48eaafd57b51a5369bd5cd199836f9913ac39abf2dd44fd6f513ea1b7adcb7587316e9b739b (by decide +kernel))
    (k 8 14 0x22bb29d52ec56e0b6f59cfe93d4ffc17d2f6e7d41d39f73ec7e5eeb16d3f6d5d62cf9fb5ec16daf74bb73ed6ea3d2dda2d05f6bfa468fdb6682ed1fd1baf9f50ec16daf6c5b5cea463cfc17d2ba8da0be91a13693b55db7763bb15ba6ed6ed8bb4bb8eece65fed6eeb7a67ba8dcf762bb75ba6c718f36a1d53cc1b62eb9f6736d9d44ec7eeb7a67f53dc76deb729d7aeaf7e2f6ddd8ad25d9ecc5b7cdc26d3fb2fd73fb5fdcfb1dbaddd3768f671db5cd7f46ed1ee97f1dd18faaee3f68dd50cd7f32ed1ed8b673d6bfa375731ceadfc76d4f72dd48eb9ed23a97b1dedce73cd7f48d6bb49dc16cf76a7d8fce7d84d39b6cea9e8fca1d8fd6bd8afa9ee0b71db4ddd1f5f32475f347ee3ba91d8fda4edf3b1798b6fbb (by decide +kernel)))
    (s 97 (s 133 (k 6 9 0x5bdc9d17a57b07b96ec5fe97681d7aecb683daaee0ba9ff96ebeed7baf595774bd7dc67b3fda7f43fe99d7ddcb7533eabb97ed7f4dff5bd7dd9aed276d5d49c8194b226cef707d72e99fd03e9388fe47d37dd7ed03aa1a976a7b (by decide +kernel))
    (s 98 (k 6 8 0x25fb25da3fcaf57be93b3fe99f697a6bb4fda96e2f74bd2dedfe56da9752735ee93b2df46e9bfd27286e4b4aee0b747d44fd1f6d71efdf71bf4f7a9f97f72bb49d9bf50b6f9b (by decide +kernel))
    (k 8 12 0x23ba93d82dc2758350e92dcc76b7e7bf98e9ae95dbe6d5ba7bf98ec1e7cc6fb92eaf672c67d7ada06d43b25f50ec2750b725f83ebd6d03707d56ec97dab3e6cdf685d83ed2768719edeb6a5b4edc5f60bb2fb73ece6a3dc17673b09a8f76bb3df9ff54bad7b3dfc276bf6a1d35ca7fafc6fb72e9efd7f72bb49dca6cefa659cf297e5faa5fadda074efa9f94b66bb8eea97e9bf21a8f71dd52eca6e53b1da5f56edcfa5f9afebdd4fd9aedf3abd90b1bf5cf747b4edcbf5cfe9bd73f9bed3faf5d33db5e8eecbfdcf6a5b7aeb9fe3b4a76573e6d036fbda6ea767cdd1ecff691d23fd2f48fef5d7cc9df23fa7751367bb4dc81b53dd3760bf2ff92ebe7ef3b05f97ddaecf7ea7d3dfc176bf67bd4fc6fb53eafee57747d8efbeed27715b (by decide +kernel))))
    (k 8 15 0xd7a918fb277d5ba81d24ebe63eda4f573659b5aeaf68af9f757bf29b84d9fedb3a9392f707d96fc764deb1750ba97f49da9e95dc27d37b2db97f9ff5274bfe57b47a0f715f4fec1e62daaee0b715d53ea7694fbd6d8bb29a5be7dd4dd15b82db56d4bb53d31cd9d53c7bb8bd9ef4fbed5a57ed5d3cfc2648da4ed27a93d2dd9f7613f15927f09d4bec27d276c5b3dda7ee3ba838fff1dd48c93b55dbe6d3baa7907a91f3ece5d72ec26d27747d44fd1f4fbe7fb8eea4649dc56db32aed23b31d9efa9ed23b4bd52fcc6df3aa5f72ecbe98d47b97ea4ecfb715b6cc7bb6cec2766367fd50da6edcf6bfb97eb57d4ba93f2dea7ee13b2ff97ea5ed27eabb73eb17613aa58f7e9db4fdb06d4bb2ff8afae6df3715d97c7bf44ea7ee2ba9f9572d6e2bb1fd52ec56df36b9b52ea4fd27a9fba3ec97e13a93fbcfcbed3f1e7527e97b55db16e0b6d7b (by decide +kernel))))
    (s 133 (s 97 (s 142 (k 7 12 0x2af66bf399abafbf8beaaed57a6f94b6a5d9afbefebf167513f35d8bdaaee2b75fd53fcb76532dedbb66fd67dd0ed9fb9bfafd15da6cfbb47eb57d57b15fa1dc5ecdfad5f53dcaed57b4d927abda57b4db52dc675134b7dabeddba0ecd7df7f17d4ccfbf3fda2766bf43f9ec77f55dc56e8f72bd3ffcb7527e53f65d93f24f97e4fd8ff537a6fb50ed97cdf57e47db2f727e49f2fc9fb33da4f5134e6bdc5ff50c77b4ceb77cf3aa1d6eecd6a1dcb6e13226d6f737b (by decide +kernel))
    (s 167 (k 7 11 0x5eeb3fd83407e6bef5d3bea9e5bc85baaecbfe87276d4baa1983729b5eea97d833775432ae97dcde8cdd2f4cfe6fd53dd475cb226e6bb07b6aeb06e53e7dd6af9f75abe9dd5edcd6e33739ba6eaaf5cb2f7557e9fb72ec66e6b74bda1cc1da8eade72dcdee53719d3ce9dfd576c5d72fa6f6ab737b97d9ff53f2afe2ff37d33da9e95dc56d0baa5f9ad35d53fa17ecf685d5bdcaf60ba998cf58ee73b35f46fa76d43721b (by decide +kernel))
    (s 122 (k 7 9 0x9fd55fb0753bee5a97735f9aeaafe57e9ff96dd0754bb2fb62ecdfe5fe9fb40ecbf6a3ea5b4cd4df95dc56e0fb3597bb15d4edc2665e9bfcffb37b33dcaee73a9df44ea9633fc26d6fb43f9bd4bd9bc67b96dc06cbfab791be81d5bc99b3fe9ae23fa3f6cf226e5fea5b72d9bf5574afcdfb37d97fa96cbf6c5d9bfaded3f729b (by decide +kernel))
    (k 8 13 0x20bb35f62ed27d57b7ba5772dba4ecd7e6f24f54bec1d52fb96d9faa59cbead9ab72db8cdd9f5cbee5d9bdcdf68752ed83ac1d6adb169cdca6e93b4df96fbef4df24ed43b17943aa7b67dcb7687b2bf82dc1ee5bad5d52c9db94cddb90dcdf53ff43da6d4795b6c1d9acbdda3fcdf66b667b60ea9ee576abd95cc5d72d35d95dcdee5f6abda5d2dfadea7fd8bb5bf48cabba5ec06d7bb43b9add2762bf2d91fa33b4feab63ffaf7e6ba27f47fa86d5772bb8bdb97503ac1f9afd2f62b6bdb72ec5695d2fd5bc9ffb3eab6e9bf59a5b759d9bd99762beabd5edcd6d4b719ba5ed56bded6eb3d3db7cea9e9efd6f5cbf39b95dc5751ff5fd3fc67b9ced6755b6a7b52eab7cef6b7a8774bd65e9feca7a5b99727ed97b2bf56e86e65c7fb2dea4e5eccb93f647bacecd652c77b44eb165bdcdee53709b (by decide +kernel)))))
    (s 142 (k 8 12 0x9fd47d39da7ca1d49ea3ed07a7fb39dba767326ee73ab9b90eb57e9ba9ba736b5b6dda57673ee9d9cfcd6d4b4274fb4e7d6b6cfb73ec174efaabb5ada875cfab9ba6dcdf66babdf33db3ed27a73f3bfd0fd73b47b4cea4ea7c99d4ddcdee2b6cbba3edaf573b4db9cd37bbbd37da8ec1766ff2dbadd9ceee3b4df96fc169ed6ba6fe9bb6aece68cecf6a3dbd757324655fc7eec7747d8fcb9d5ce9ced374deea76a5d41fe2e37e9a754be83b55db5762be91f6eeca652da97507ed9f1bdd3ed07a91d44ea96ccf6d5d6ec79b52eb7684dcdf54bb21b9aecde84de06e6fb218f3297513b2986f6bdd5cd91f5b3f63b96dc26b3d9cee876b7b (by decide +kernel))
    (s 132 (s 77 (k 6 9 0xc7b17d5cd2bd46cb5b46ea3fea7a7fb53cbdb6dda0f54f4af5233a754b20ee2fe83d53daf6d9f72fd52fe3f543e85d80fdd7d7b683d52db3ee53b2da5f47e53dc075136b7b (by decide +kernel))
    (s 47 (k 6 9 0x2976c7e83f60fcaf54be83fb1faf6ec7a9fd60daf61bde4f4f7f3594b307e6baa597b667b2dea7fcef32ee03b01d52fdaef17e83d96ed1ed57b15fa7fa4f63372fb8fd63b67ecdfd8bb1f8a76f9d9bedd6e6fac5f52da0ee33b17a3f1aeea76b7b (by decide +kernel))
    (k 8 13 0x2df693f4399fb5ff53d2bbb4eaf6b3fcae97dd276874d7e73b2df6dd2bb8bdb2f54fab7b8cd9f75234f7e7329eaffb3fd6f47edebb39fafed6e9bdadf5b74b7e6b51ee57457633eb7d9cd37b9bec7ee5754ee53a83d5bfc06e6ff83b94e9dfd57ebd997f47d8fd2996f743b7dec7fe33b4bb95d49d9aec66e2f47e95d53b9eec7ff07729d73ccbf41ec7e94cb7ba1ddded83adbf8ceadee8ff4396fb43f9eec66d4babdf5bfd0fe2f735b65ed1ea1cf9d67ebe7eeb73db5eece6e3f717d6dfcaeec7673b60ea9f59ff01d55cb7b67eb97d570dee5f771d9aec66e534ded57ac1d41dd6e8aea0f583641b67eaae8afadf63368dd52d35f67ec16c4772fb67ecd7e57763b5eeadfe5732f56f4a6e8774fb (by decide +kernel))))
    (k 7 11 0x8ceaf756f456e4361f56faabb97fcaeb1dcaf64350ed83adba03f35fb1ea7f693ecff60dae64feadee5b75fda5c67f96ed8f6736a7b9cea6fdb7739d55d4b96f71fba7ea77e6ba5ff97ed46e736bdd2fea86d3bf39f96cc5ba1ed3fdcbebdd4ce967533536dcb739bb6eb7769b62ece7f6dd9bfd2e80eb96c1dd4e4ddcb6d6f729bb1ed0f56ff2db42eadfe9b72bd97d63d97eadf687763f96dd06d4b779d5cc9bd65cdba9bf2bb5edd47687a9db62c5dd96fa0e4fd2fda1ce5b5bdca6e2b6f5b (by decide +kernel)))))
    (s 125 (k 8 12 0xd7d49c93d6afcaee2bf31d8fda975af407e33ed5f97dd1f527ad7fa6fd176bfac3da6db5ee8f72bf8add2f5afec3f8fd19b7cdaaf5b7287513a93b50eb5ed876d7d49fb2f4ff709dafdd6f6bfa93b5bda4f5b7737ba6eb0fdb7a93d5bdcdedaba99fa7ecb7d4bebdbadfd9f51b36e52fb56a6dcbee036d5d55ca5d3bfaf7e8fe9b9b76a5d6af97fd33a9bb44fa475276b7b8fdc76e3fa9bf4dec7fd6bf1db8ee9ffd7372dd74ea275d34b6e03476df340765fa91b5edafee3fa89d98ca5b5cd1dd48fae76036c5a9f71fd44fa6ed6f6a5da2fa9763b693f9aeaf6d23ae593b2974ff74ff49eba74d7e9391f6f9d8ec7fb95da975d3f45a87b01da4fba6addba74ff74fb9adcb754bae9f49dc776431fecffac193b731b8adaa7513b49b7cd39a57b4df7cd59b52e9dfeb7e89d9afd3652eade8ad9aed4ba7fba7db16d87717b (by decide +kernel))
    (s 149 (s 101 (k 8 13 0x3e762be93f61fb0f587b1db5aeb3fe6b3e7d87a7fd3fea4ed7b715fa7eb0e67dc76d9faadd5ecc3b94dc26e3fb2dd5efc57d1fb4db5feb3ee3b6bdd44cc1a53701b61eb0f53fe89ba7ed3f5eb735d92ea37cdf6c3b67d9cf573e6fd80d29a6fb15b61da4ee0b667b5cec77e3bacff7acabd49d2fd39c93f8fdae6e0b6b9da9ea4e67fb6e8edc06d57a6fd40c9fa6badba2beabb3fdaf757bb15b8fed8fd7bb53b7cdad760b2d75b7673b49d9a74fbabd8df71dd48d29d8ec69ba7dc774dfebdf4ddb3ee13697b5eeb0fd7bb31f8afae7e6ba6f99ff15da9fa4ed87705b7cd07b (by decide +kernel))
    (s 97 (s 131 (k 6 9 0x20750b5d764b6a1d4efc86e53b75f7cda8759fb5f933aa1b90dca764b705b94ea9fd27a7dd49fa4f4d769fb23d98f4e72f7613a93bade8ded4f1aecbfb45d5efa4fc8f67bb5fda7f523a8fa8fa9fb35da3f53f33ed57717b (by decide +kernel))
    (s 128 (k 6 10 0x5feaff62f667d33ec5ebcd9f6ccfb1791f6dbd3fd4b8f7a9b8df6c5d5fdc7755b52f6870ced4f68dd4eed375ab236debf4bb5eeb165fdc5eefb6bfd8cd2ff3ceb1757f717ba1ed3653e9bed7f476ea3737d52fd0e7afa9748ff37f62d43927725b (by decide +kernel))
    (k 8 12 0x4df527f4bd50da875574d7ec7763d60d45b4eec76dababda8bf75f40ea96a5dd668bdb075eba67f6bece6d3f496d7bb51d4efaf7e2bf35b60ea9764b729b6dda87583ea7d31ecd69eda9f6bfe9dd67dd1ed27b37f4ed29b92dbe6e6bb35d7adcd757febdb97ed6fe6babdfa8db16d83af9f4eecd6e2b671d60ec57e6b276deb4a6e2f6a5dafca5d4ecbfb8bfcf765ff25a536a5d67da3f6873a65edc97653f1594371db84da4f543a89f9adc7650ecbfe436a1d9afc8662db175af33fce3aa7b53ec76e7b73ddb4fa167acf9d9bdb975f3abda6faa1b84dc76d5baa19cb486e53735d84fda642ed0f68b24eef3685d67fd7f4df2fe49dd8ee9b517527f21ba2eb57d833e6d9fa67d53c6fb9acd7d62cada6b26649da86e2b705b (by decide +kernel))))
    (k 7 12 0x23bb7d94347f62b47680dc7769fe7fd9af99ea7c9bb8feba6eb7b39b84da87537e8dda2fa27cd3b1fd82dc56daf671d8afb3e52f9a7d43407537acfb3fe9cfe2b6bdb33ea6e46ec17daf71fb84db06e3fb63a63b1ff60dc17e3bb51fa7fc775af6cff49ec5f4ff673f6bcbdd4ddc56e7bb3ddb9fc76dafe33d37c9bb8fdc26d6b689d8ffb07d27aa7a1365bd80db0757bac1a73426cdfb17f53d01b44eb0762b6a7a13f17d53d01b24ddf6d7bb1d8dff4fd9ccbdf84dd46e13b1ff49e9fe4ffa266bfc56df36b9b (by decide +kernel))))
    (k 8 14 0xb9d84d09d94eae680db3f6d7b5f9136c1d3dd9de5ced1fcff705ba8e99fd732275836b9d60d01b7aead684dd4ed4fb2df44ea96d13b518cfeb5b49eade5cdd17583705f9beae6aceb06e0372dd9ed05fb9eadf55771db94d09ba1dadf57b427e8fb09f7cdd6759fe89d29ea27ef3ed7ba3da276bf705b44e9dfe3bacff33da27583ed7b82fddf4b74a7697737a036d7d7cd25db9fcf7e3b6b7d6bd29b84dd4ece7793d5eec26d7bb09f94d9bf5afab7fb5d99f54f64fd5b57ee0b6add8ed2fd5becdee6fa6fb80dca7603f1da13753b4ddd1f53bac1973e79d3ffa9e92d55f29ea9eb3dd9f49349647db0ee03747d9cd15d8aeb076cff35b5edc06e13701d6cd47f67ccfd60eb3fc4774fb84ec57d27a89d3bc7fb53c93d53c3bb60ecd754f52ed1f701b61dd0ee2f6dbb (by decide +kernel))))))
    (s 115 (s 133 (s 103 (s 132 (k 7 11 0xadec67673f4fb8ceb57e03f4fa7bb01f52ecb7503a91b9adc66eb76b3fa9ea07e53ee9a7bf59d9ecb5d35fc76e03681d8cdb2ee77767dadc91d59fb06a7dcd76cff5ba9f406d7bb67d59dce68cdc8ed93a73d4dd35f5eda0f5abea5937b67f50d3b97b6a5d74faf754b466d6775db5eec0694fa876033a691da775abed5d60dcd757b719b40dba760b737b (by decide +kernel))
    (k 8 14 0x101d86d07d86fc5696da0f51f45766be6bb4decb74d76b3b9aeaf6e3374fd96eb66aed43b90dd3f53750fd83ab3933ac9a2b72dba1e99fd03a9db5efce756b735d39ea6e96ea37d374eecd7667d4cecb6e77b5b93b681b59dca6d3fb0193756765bb07fb3dd77c67743d96eb96bedd2fe53a7dd8adcb6b3d926d4348edeb679d34c9b92326f66f2364fc79d74fc661cda6f523326e6b6d9d35c4f93f48ed1fa9b94b6bdf5ee9f6a7ed0e9bc73b65ec1643da3f54b6c1b52ec5fd3fb37b9cea1e65da1f54f6b5b39eb97523701d4ddd3f467b67b50d4fd9bd3bb34e9ce9dea46d370feebb69dd5ad19d80ca5b6cda976a3e73f3ce9bfd376a18afa99d2bd4fb3ce9cecdfa9bb9dd9aed6771db (by decide +kernel)))
    (s 79 (s 157 (k 7 12 0x81d60ed1edd3ac1f41da076534d683d9ff54be7394ba7b973a69d39d2df52dd3e35dc4ed6f709d3ec63d48da9634ea97db3687d3eed1fd9318ed07226cc3a4f8fbe51d27c71b31d19d23da77d03b1dda3fb2672da075eb64fd52da26cf7719d52f907ebf59f487ab59cb5fee0367dd96e90f49f1a6d4b689b1fe8beafcb9d89d4fb39d9aed67713d83fb0659e9afd732074fb707d43da76e27ab9f96fd9f4d7eb9f43cc1b3eea1e8ad9fee8fac990fa53f35d6fa9f4d6d136cbb (by decide +kernel))
    (k 8 11 0x123da7fc1f5eba9df7aeb07cd76b3b39dacf5974b7e9bb2df65fcdee27717d9cec4ed67ea5f59ed3fe1bb47d59dc4ed736abd32e93fd03a59b30d09d35dacece7729d89ecb7e73b4fb59fc5ee8f53f50f5ef4d7f13b59fcd750f32ee47607ba8dc8f64320f69fb23d43db2ee3b687d65facf66f709b60ecb7ddbe6bf76ea9644da47513a87b96ed07e6f1e76fb747d9bd93b3edb2ee43a818fbb2df76daaee27649b39ea97447e6bd39daced13aa5d86ea97cff683b17ecb76cf747973b4bd96fce652ddfec7fa73fa7d9aee276b7b (by decide +kernel)))
    (s 71 (k 8 11 0x60ea6ebbecefe9ff7bb8aebd7e47b01ba7fd9ece7a81dbdc87b27db0762ff67d90eddfeff50fe2f73bba1eb0760f50fe2f687b55dc8f6434366aea2652d2dd60dc8f67b3a6d3baa5f86dc76e47b23d94cd5b8ed23d5efa0763b74fb80fc26d73af5b6ddbd7613b47f6cd51f7aec2624d9ced03b43d8efbb6db321754fea5d44dd0f63bf5fb5eec775b3f19b76d4fb19dbd7613126d0f6d5da8d01f7ad01dadfc6640ea26e136b993772dd84cd9d8bda97c7fa83da7dd7e39da275b321ed13a81f65dae769ff01dbfde0fe03b39a03aadba1da6ee776b3b (by decide +kernel))
    (k 7 10 0x91eb0653fb074d7f09d60d7bb46e907cd7eadd60ca7b31db2ed37b3798326f64357766bf09b91db6ed0fab99cbb21f72ec76ddb751d3ccd9b40ea1fd0b2368eeae633ecef5cb713b76da974cfe799b3641b43ed77d4fe67d6cdaa6d676cbd65ea6edebf15d5cccbf9ddcdf603a4fb35eae7507659f50ed4fde76abb89ddff627b07b64e93fef7ec1d90ec1ee0faadf89fcee13dd4ed9769bda1fb6eebf67fb (by decide +kernel)))))
    (s 145 (s 151 (k 7 10 0x26bb0dd80fcd7d9769bd6bfa6f62775bd6bfadf62766bf1dea5fd6f35fcf764fbbddd4751beb79afec3a13af590fec395332ee13b35f5bcd7f89ec2762756ed37715d48c87d80dab7603546d97663bb3dc2756fb7bf89da6fe03a9b9874d7ecff0dd9bda67527b13d76dc4f603663b37db2eea76b7da8d4dfb3eaf6e9baf5a6fb1db80fc56d37b51d4efd1e6aea9ee9bea7d5edc06e1369bd6bcb7da6fa9f51fb5bf53c9bb5edcd6e1b6dbb (by decide +kernel))
    (s 103 (s 77 (k 6 11 0x43761bb09b31fa17613e63f79dc5762f3a7477f17a136c3b92ec57dcbf2da43ae9a4b436d03a91d2dfc97eb33a646dc07633b01a736e994bb25b47db97603a2fb40e96f633277d1b659b37da9757b297503725d98da1ee136b3b (by decide +kernel))
    (k 8 14 0x42769fe73f33e9c7daf6b3f83ecc659faa6d7ba83f6beb0ee6fb31f9bec1e80d35f86c81b6bd37d8cecde40ddeed676d7d84cb3f4bcc38e3653d84ecdf6bb7319676a9b9ddacf6cfb09d86cb3b6bdc2762fb67b61da8764b2cf54f49680d9cf5af41ee4bb07a8774bb6beaf756b41fd3f717d47fb0ec3fa7394ba91a13a79a03e73b2bda9760ff01f37dacee77691d53fd2fd67b67d9adb5ecc7739db3ecd6daff67d61da9f5eb41e6bec07e0f126d87b25b61ed0ee9770dd83fa7fecfb07f61db5f5cbf7bd84dacee77671b35da7f53fb09f59da47d3fa7db9aea47e6ba7dbb1dcd76131f7d67a91b9ddc3756bac19932f684dc768eec66e3bb07a1b236e13a97a13a81b38da1ed1ba7da03f01d1ddd4fd876cbb (by decide +kernel)))
    (s 79 (k 7 11 0x79d9aec6676dd2f4dfa8df6ddcd7cf7acba3369db60e98f573735f3deaded13689d5bfb2f633747b3deb5f513eb7b9dec7680fc369bfa0fdb7719d54ea26e33a9db65d90eddbaa5fa7ecee6bdc576ffb01b46e9cee97b15d9ddbce5cead674ed3f43f6b3baddb5ee6b767d9dfc07e53ad9a77f4fb8aed3fe77ed7b48ec4fd97719b80eb5fe77aa5f86ed3feb7f01b89dadecd76d5d80fb07de7f13d5bdc4f597693b (by decide +kernel))
    (k 8 13 0x129d76cd9967f0dd6dd90eadfacf567ac39376dbd4dfb66d67acbab73b6caf6edd65fd9f603ecbf31dc5e86ea6fcfbb29b6ccadd76dacecd7701d61fd2fd53a63a03ecbbb3fc5e41ebce59dab75dbf0df8eeae661d43f86d01b6dda9ee4baa9d53dc27e1baedb86ea6e53ec3654dc668adc5f4a7a9ba73b3bfa1f95eeb7e71d44eaa6e8f68dd54ca7b6dda9f50ff09da5d5bf4ddacee036c1da1fb2e80fa7762beb3d61d35f4efd2eea3b35aa3b0d8af701f6ddd6ed87a6bb8be9afd87b67f80fb2ee1bacbd6beb0ea1dc06db76a7ba7dc8761b36f5976c1d80fd0f65be9d94f6dbf5ceb2ed0f69dd65ebb6eb3a57f65cadd9dfa77cafedbb80da6ec9fb178d7f01f8be9afe6bf1dda1dc07ce3717d4ddb0eedf68fb (by decide +kernel)))))
    (s 137 (s 79 (k 8 12 0x107d9dfbe66be9fea8dc6635ea575afe73d35dadfe976cb9276a5d52ed1ee93b09a5bea5f35dadf6b7ea5da3daa6e9bb47d94dd6f68f426df3276e33ad7d35cb7b49dc674f7e7bd5ada9752b52fe13aa5f6ad3bb6be9eed6f67dd41cabb43eb2ecff715b65ed6eade9aee77eb9d5ceb2ecff72dd8edb2f51baa59136cbd49daa6eb7acb94bae5a9bb15b4efc5f6cfec1d5ccd7b65c6bb9ddc66e9fab5d3cd21da3dd9f6b774fa7770dda3d5bf90ecb761b73bb3ddadee0375bd52eadfeb7e6bba7facf653eb7d98dd6f51ba6bd5bdcc6ea3a7bd5bdc96e8b701d90dd1ed83ab3a53ac19f3767d54db0765b4375afb05b3ddadee976edb (by decide +kernel))
    (s 151 (k 8 14 0x15bd6beadf57f6b7d35d9a74ffed796fa6bb9dda9f4ff2474fb3e637f9fe21db2ed43b01d76d0dba8eade50d0dab76b7d86fc56d376d7d5bfa976b7eb7f41cb7d86ecb7e0ba3bb5bfd6edaf67bb5bea0e35eb5ee776a9d50ec66d9764fbbddc6756f30f6b7b01f2bcb7b9dd9afe63ac3f54ccbb8ce967de72aed97ad7dadfaae4dcb7b6beadfd3762f4dfb63b65daaea8dadf4d7f3bf4dcaba33663bb3db974dfe87d17f9fed97e7fd5bc6bf4dd3bf21da6f52f6cbda3fc576032ae4dc7fb3fecee21dadf5570fe6bc97b1ddc176dfa9bd5bc7fb9dda376331f7653eed987b15b82e98e56dd9f633406cff6cbb13dd4ed4fb5bf9dd29d55dd37663e7bd55ca9b8cca7d94ecb6adda6ed7f717b (by decide +kernel))
    (s 95 (k 8 13 0x57f54356f5376d7d98cd9983b07afb705d3dea6e8edca650dc87653a9bb98fb5f583725ba1dd1f6b756f5376d7d55daded27acbf21ecb7d832df683f4dd92da874fb4a6eb7699d82cc1d9ddb5fde71fed6fa7f92767bb54ecee64ec0665dd0765329fcff1ff67775dda0fc963eeca6eb767bba1eca7ddbb25d86fa26e9b6e5d64d15b4dd98eef7743d8cd47f7ceca7e2b406bbdaa763341ee97b3b8b7731d44fa9fd3767fd72fb5e55daaf4872af75773bdb7da4e61ec1f557747b1ddd4ecdfb3bfaeecefeb76b7d44fb6754bab7f52eaa6d13747b9dec2644fa97db3a91b2bd9eecc7ad9d80ea97d136d5d31fa77d03657b33ed276dfe6fb31e90ecc7a9df40fc27513657badda6ed676d9d80ea6ecdfb01d5cea6e76d95edb3b018ff75bba1ed6fe971efe63a9bb53d9ef5571fe55ec66d27717b (by decide +kernel))
    (k 8 12 0x167b0dd76db6692ec1e76f9af5b36c3a77aedf65ddbed87b29d92ebb6e3bad9b59dd6ed97acbd31dc5e42eae7cd7e87db5ccbb39ea6757367bb59da9ed1ba81a77f19d4ec39da8dae7e2bac1b9de98ecf7663d8bea9eec3af3aa7ad7b9dfd1f68766bb9dec0762f69bb61dc175b3f15973af39076abba3edde43e8bee63b07b94ece617ecefe0377bf27d9f754fb079cb6b9da1e906d0fe7d95b73bd9decb6e53406cc76cbb79e9efd4ff4bf9bed1f54f6cbb53eab679ca7d35cadd72ccbb31ddeed37b299dbb3bb72fbb7597e6bd55dca75db32fe0faabb31d9f7597e27b56db675e7753b55ec5eebf67fb (by decide +kernel)))))
    (s 139 (k 7 12 0x2b7b01f67c57d67fa9753be8fb80fd3fd376e5d8cfd6fdf33668ad15d67d35d35fd9ee33b25ab7701b5fd9af69fa8fb9aec07d9f707b4ded6fd93ab394ff4fb4eebb6adedbea7c8ff59dceee63aa7f3fcedd43fc37ed3aa792730f66bf29a13f5bb80dc07663aa7ba7dc375dbf29abf68fba1db6ee53b2fdadfacf61b1af57feb3a6b74bba7ecbf6b772fda8da6ee036f3b (by decide +kernel))
    (k 7 12 0x15bd9afb5f6f7767a3bf01fbdeb3fe6bb01b9bed7fe4370dba9ea6fe3bad5a77767d72cc3fadfa6f677406d37b67fadfa6f57f4eed9f709b9dea6f57b6cff86dc66e97b4397facfa6bebdd35ea96e1b66bd52fb96e33f01db3faff653277d9f4d6d9fad7a0359feabb71d9add9fe736edb9beaff66ff53b8adce766be6bd5ffd4e5cea3696fa3f55b767b8cdc96d876c9d54fb275874d6e2beedd5ce9fed7fe8dd67fc06e6bf25b5eeb3f49fe6bd5ffb3ea9db0eddbab9b8cdb2ee77707b (by decide +kernel))))))
    (s 131 (s 107 (s 125 (k 5 9 0x247ac5f79fc8f58bef9b5feae695eb0fd53ac3f95fd1ee63abfd95dceee2b747d9dd19b91cedb (by decide +kernel))
    (s 149 (s 97 (k 7 9 0x48f58baf5d55d9aecd7aabfb7daaf553b47b82e9ce49db175ebaabb35dbd75b351e82ebb760b11fcd7693bafda7ed0bb25a6beedfa3f9ef58be93b82ec57ddbb05a4b66bb5fdaa7693f15f3dec96d7fe9fd82ec86d3fb39a4b6abb82e9f7d1f30751bea998b1aecbfaa1d47da875531c633daaee476cfb (by decide +kernel))
    (k 8 11 0x3e75db4a768f56e62fbb64fdcd74bff4bdafd9a753f653a3f6b5d8fe97ea9d96f4d327ed9f75fd5cfbb7d8ba7dd34ebe639da4fd576bfb3dea17cff3175f3eed927669d35f9fe49c53b4fdc4ee1baf9fa3ecb7d1bf2dd9ada7fddb69dd94fc8e91ea17db31ef4b7a53ba4d9c6ea3b23f33e9fe1bdc96d9f6b3b4be9efe47a93d3dc97b8fdd1fe27a3b9271ee3ffae7663f1fbafdaff6431ffd83a8db91ec8638db0756b237df356ed7fb0596b526d9f71fda8e9ffe3f57eddbaedd42d9af643366c8fa73a4324ee47b45f8fda7ef0f76dd94ebb64fda4fd3faf9d49fafed7fa7bb3fd9ff6b75476b3f459db67fd5ff9c6adccfb86dc865ced269ceae6a4d31b2fed46a2dc7ef476f3b (by decide +kernel)))
    (s 137 (k 6 9 0xf3d9dfcef52f67bf49ebcf697f47d76f9e7dcb4eecf7747d9dd19d2fda4fcc7eabb5fdb17647eaba33a7bd42fc1770be93b62dbcf57f6e5d98f9ff5274b6ddbf15abf74bb82ea4fe032d758b715a7769fb (by decide +kernel))
    (s 145 (k 8 13 0x67ed1766bf05f5acc593f767d67fc9760b41766b68df4eeab662db2755369fb61dc7f58ba9fb3ddd9f59fec5d24f9ee67ecd76b774fb4fdc075b31afe33a9ff43d1fb4fea7f4b76cfb59dd2ed8bae9ab7f5bd82fa4ede7ec5d49fd474d7705f61da7fd8bac393fee5d3cc718d7e879676cfb4feacf507ecfb9aed6febf53e79fb0e4ffad74e3ab3b61c9ff67d9aec3f735d4ffb3f6cf68df38c8fb9ddbd76dbb3bf94c69da3da374b7e27f1dc7bd3ec43baddb16eb7ac9d4aecb7cd7677b76da7fcc7a9f9f356f53f416d8be9fd82fcd7ddb68fb2fea774bf1efcef69dda0d4bfa9da2753b14f65bb25a9775b98b69fb8fdd4f697e6bd34fa4e1dfd9768356fd13a69f64d98ecbf709dbdcc5f31fa3ecbfb3b91fa5fd44d96ec77a438a731758765ff34da7ed9f6abb (by decide +kernel))
    (k 6 12 0x13babff76eb06a2dcb67cedef66b59e67ed9fe736edb8cdaa753baedf62ec16e6b715b62ecd63dfd1f66ba9fba8ed17ea76abb41ea4e3fed7fcf3a33b5fc83867abf96762ed9fb53b3ddbb75dbb7f8e36b5d41da7766bf01b35dc67e776f3b (by decide +kernel))))))
    (s 101 (k 8 14 0x427567b35f84ccfb95ea1f65bf23b96ec4e48fae664dc2ecfbb0bd55fae6e0b709d46eb0ed87b09a7768dd84ca1d90d6791bec3b91d9f7627f5dd95fb3feb3b35f91ea67deb66bf4ceaf63edc864cec56d3f6c3b85dc676b3b0bb84d45da8fc2e89dbe6dbb723d46fad76176cff91ea37dbbe9fd85fbd6d53a7df3eeaa7ccfaa1b46dc16d876d9b67eb2757f73bf8aec2e95dd3f65bf35f46ed17e0b723b43ed3f4e37198fbb3190fec3a6bf2bb85c9fd43ecafebfb3bb3fdcef633697b61ecd7e57f15d64ec57e4b4d6e334eed7f6b9b5fea4fdf3aabb3eec56a3fa7ed67ac3d53da1f4ff731d98ed16e5b27ed67aa7967b47f61cadd3eda7ee63ac38fb4b6ea368db48ed07647e9fb96fc2ee77b2d92ba9fda9fc56e77ae5b98dc66e276edb (by decide +kernel))
    (s 103 (s 97 (s 133 (k 6 9 0x67d7afc864fe9f7e2b761d46f9be96fbd7cf3b59d96dc16cdfb37a2b6d9b96ecefd23b23b55ed6764348ee6f27ed43aabf96e9aee2bb59d96dd76e576ddb (by decide +kernel))
    (k 8 14 0x273b09acff178cfac18bfa7db47d19d9ac71b76eaa6e13ac5b4fdc8fd23a69d46eb167ada7ed57759d96e9afecf659a53b1791f317487a5bb6eec26e2fa79b35da46eb7a7b97f13f6cfe6bb79daff4fba53f47cabb55ebd758b48ed7baa998b15ece3ac59ebaabb0bd9aed3f73bb3eeaa7e4b48638ea1fd53a8dd6ced46cfb667b54eb1653dcb74fbe8df54c5fb9aeba7d1be8fb91d9f750fea79d3b15d3ed97ed1ba8fb9bda2758bea997f743d38fbb758b689d76faa6d1bb7b8bbf21d9cd9beea3b4df2fea27d1f59ecdfa5f84f17f54319ecfb751d82eaf674fcd6d83b43b38dbb755373bdadfcb760b3b6d8b723b35da474af1afcbbf21d9cdcde38eaa662cbfb3ddc8f5233b7ccfaddb34c7dd3cea36ccfa8df6edbd6d5772bb (by decide +kernel)))
    (k 8 12 0x49769faabb79c7fd46cf3f2ffcaedcba8dd35da175cbe6bf46e9bfdcbe37f2ddb9768345fe572aee4769fd46c6bd2fc8791be9fa47731d60eb0751b396cd7719b79dc375cb4e7d0bae5f8ad9af507a699836b39bb4a74ff2f7db372db85dceee77b17f94ecef677a6bb72da37d8b59f69731751bae5fb3d4bba7da37653a8ddaddb16e776abb91dcd763febdd59ed46d03a9db94db1764747e59eca6eb36e5d9cec1691dc7ea5db2769b5076ebb43b33fa7694dc56d07b3bf53eb27d8b73bd35c9dd41e9ffd4b6d9b59d9af677a6bf52dd675036c1b96dc2edeb735d74f9af5cba8f8e73a751be57f4fc6bb9ddba767721e95da8766bee5f8bfd2f53f74ff74ecafd1baa5acb6f5d34c9fb9ddaaee47719d46fcd7cd7b3ba33ebdb59eaf691fcefd7baa5d9adcaee1b747d64fcd763374bd5afcdf677eb3b91db96de7709b (by decide +kernel)))
    (k 8 12 0x3b74e7f17d76f97ecf7b47da9e9bed3f1aee33f3bb8bebb7ddba73f8fdc675dbf31b98ebb7e33f3bb5cda975cb426d27addf98ecef4fbf29f42eb1698dd16e2fa7bf9ded96d27a9fb49e9efd27aab93f7418fb72db76dc4ee8fb41d8afc6649fc5759373bb8cecefd4b6abd7cdae76333b7d73b1fb79da574bf5df633e919934eeddba73d6ceaa6b1dcc6d2fa93f64cedf6cd3bb5cdbd68bdbeee57b4f94fe6ff62eaafcaf17feb7e85d9dd2bf2dcabab7a89d89d9dee17717d76e9bf5b368dd5edcaedd3a8df52ec2fe5be81b37fcb7617f5fb9dd9aed3f72dd8ccc5f4eec068cfb76e63aa7da6fcee96da1765b4efe336edb5fdcb762ff159f3ad9b64ec6676daffe2bb15d56ec66ddb72bd8afc8696ebd7edf715d90d4fb85da3edf76c3b (by decide +kernel)))))
    (s 121 (s 139 (s 95 (k 8 12 0x9dd96ec4f53b6f9a3f685d8fca5f61ca7d42ec7e31dc66cf7b51f52fb0e3fdc7f6fbebdd84fc76a8da6ee0372ddadfc0652ed16e6351f673f45a5b44ed7ba9dd98eaf6e6b69bd4dea96adfc66eb7b93a57b19ab7f7db24dcb6e136c5b8eea4fe57f29f4eeade9cea96e3bf69d86dc7edcb70dd5eecd7cd3abda5b709b74d9ef63b4c662ed37e8b4bee33b2ff2feb0756f731bafecb7697f39a3371db52dcbf4afe7ffa4ec4e8fda6ee73a97da2fc6756f24ee3b6b9b94ea6e4dec76e6bb45d9cdae6e0374dd9ad4dd97d9ff57351f627f5fb98dcbf66b52ed4fb1d927b4dd4eca5b5cdce6e1b6edb (by decide +kernel))
    (k 8 15 0x2d757321fd37437e53b09ba5ecaf6bf4af697697a5f72bdaffb0769769bd4bd9fecd7a81f80ed2fcd7f0b94b713f4fdb0ed4fb13f96ebefd87f2dd89fd7ecff76fdadeb07e4726fd4f6b9d42ea0e46d5bd8eda96cd7709d94cd9d60cb3a7370bb9aecc676fbefd5730f58bab3bb7dbb75dbb0db80d5bf35dd2f4dfb239376a7b72eb0684d4dd8ed39b94d0bb2fdc2762721fe17b13f42eb1765b6fbb52dbef58767fba7dbb761bf09d9cd0da1774ffaded2f617713b4fdbef6174b7e33aa5f4dd13d55c8db76fbe698dce75dbf35d9cd0db5cdd6f6174d7e833076fbb679b74b694d5bba2dae7627227567616d4ba99dacc95b98dbe69cdc76e3f6b7b (by decide +kernel)))
    (s 143 (s 162 (s 128 (k 7 10 0x18bb75ac72cf5933165fea5e6dcfb96f72db82ed976cf6c591ba9bf94faded8377bdc2fb6e5becb76fb75bbb1eb06b3fb076c72ded4bab59b371db76eadfeb7eb9b9adcb7567ec1acfaa5f5fdbef56f6b99af466db7ab5d67eb56d37697d96eadee5fa97a57ebfb52dd4f66f2dfe276b997fb7392fabfaefb63bbddb6e9aed6edaf751b (by decide +kernel))
    (k 8 13 0x153ac5aa324f63371dd62ec66d6f6c1d6bfdefdb72ff5537358bf48f59f2a65eed27e6b77db4deb07d57b5b96b735dbdd53d4ddb3ed4fb7bf98eaaee93b35ab76bfb5aed27e6f35fd6ba9bf53db6eea36bfd94ea97653f49b90d5194bab9a6b69fba0ec76a0ec8f54ff1db3bda6ed2baa59576a5d3bfaaff07b35f9bdb5f50f52766f56ed0fb2df4ddc8edb76b7b82db77657e9bd67db176334afd4ba9bb6bdcd75b772bd59eaf64ddb5e67f97ed73aa9d6edaffd37b35f4dec66d9f767b5cecaf70b2fee57aa5f4dccfb67ed0766b616e57aa7d6ddc8ed73aa5f62d41ab76d7ba8dbb766be97a4744f54fb23bc5cc9d59ecb6b2dd6ed376ddd91d67dadd9dfd57677d55fcdeadfcdf537eb9da8fa9ed83a89b91db6ed6f70db (by decide +kernel)))
    (s 144 (k 6 8 0x26bb05a1b4ae76ecd7d374b766beb7a0b69bd86dd8ed7faedd5eca1b4feadee0bf31b50eaa7d7feddd86d3ddb1ddd752b1e6d23b319dbb65b6eea56d7bb49f52dcb6d6f713b (by decide +kernel))
    (s 156 (k 7 12 0x119d4dcbff72ed07e172dee1beb7d80dd6f683f2f98bb41f7cecaeeb36f9dadecd6d3faf9dbddcbeec7751d9afa6ebdfcbfcb7b35dadfafee9f735dc2ec36e6bb6bd86d96eeb3701b6bdcc6b3e9cfeb7e93d5bda9f5b7f85d4ddb3f6c7751d6bfb9756b4d754b6cfb9beadeeb770db4fecf7567737d67dc2ee3b6a5d4dcc594bb0df55eb16daf70dd8eeb17583436c83751d52fa975f7677d55db76d6f713b (by decide +kernel))
    (k 8 13 0x5475b3f01f5bec2ee6ba95f80ed47eb7ab7b82daaf56ff0bba0dc07567ab7a1770bdaadcded6fa87aa3abff5bca5b60eb16a8ccff62ecdf543753da8dafee93ab7b4ddc17e63741d4ded7ed8b297693ec5fbedaa758b286d4baa5d6edd46df7aaba3ba85d8eea56ef375f93777bd4aede6ebf3175f76aba17246e6fb0bd76fd26d4b6b7b89da97557ea5da8fa6febfaa5d67d4fb7ced66e6b6bfb7cea5e4dc97d46fa6ea8da9766b6c1b52ea7fd37a9599fea79b76b7b4fe96fd93b5ff2dd5393769fd55da1f543f2bb62dc17d37aabaa3b5bb9eed6f557506e276c5d5bc91fa0fa9ea7dcdf54bead92faa7f91dd66e1b77dd8eeaded4bb51bbeecd7e6baa5f5ffacea8d9eeea7b53d9bdd26a0ecbea7dc1763b69bb52ec8fd6ff29d8edb6ee036d7b (by decide +kernel)))))
    (s 151 (s 95 (k 8 13 0x12bd54fcd694ecd767b72bf82d2bd7dd67f96e9ff52765fb84ede765b751b80dc76e43b2bf76fcef643b2b9db72dd80ed1e95ddeed53747d9ed01d9eca1d76dc76e6b69bd6bcc5b86daaf5f73b754b6edd3edcef65b3b7ef7b53f95d51b4ddc07677b51d7ddd476c3b3bba2dbb6d536abd1fee3e5eea963dd95f54f26ecc770dd6becf6e9bb319f3516f13b51a7372bb41ea4f5afe678f76ab93f6c5b89da9752f25f6cf6d7d61c47d2fed9f677739b52d9dee9bb31a576a5d6bd3ba27316df7f55d36e8e7e9b763d9adcd75236a5d76fae6e9fb1d8bff3ba9769dd76eb5ee9bb3bb90db5f4bfb13b9dcd7d48dcd763b72db80dcef68f4b767b6a7d72ed2e5cdbb6e1b71dd52cd7acfaa5f5ed67d4edd37ea3b4da6b476cfba7f8c7b2b9376cfb67eaf7ee3b5bfa4d2db62db56e13719b (by decide +kernel))
    (s 103 (k 7 12 0x67d3fc5ff5eea8750f74fb8cea5fe17b09d50cb5b43dcded6ba87f60e9ee95fc2e43fc26e57b05a33b1dd95dc26e1730ed4f72dd9dfcef69fea5f6ceb0ed6b476e97b2ba47f1da0b72bd5afa876bbe63f35d2bf62db0f56b476d43b2ba33709b4eec07507296d0bab5b9becafd8b70db6bdb5f65bb3bb52ecb7d4bac3b96eaf6e3b6a5d5efa175afec5b86db174f3f29d96fb06e0b72bd61fc2ee33b65f98cc1d43eb16daf6a7d5efb6ee1369bb (by decide +kernel))
    (s 79 (k 6 10 0x18ba69f62ea16d53b23d3dfaae62daa756bb35b17dd6ee03a89f61fbb7587e83d24fc076a36c5b96f9a6e33b01d54db163bdc7763348e80fb66cd7705d76ec676037a3b4aea7646d19d94db06e27a71953197d8b693b (by decide +kernel))
    (s 47 (k 7 9 0x6cebb682ebb691cb5d8edd46e3bac3f60cb59b3ac1d80d9c6e47ab5d8eda36e6b6add35fa9e52ec77d3bb4bf76dae6e77ad5f80fb06d4bad596b719b41ecefd27b7bf86ed9edf764fd55dc4fdf7a77a1baabf86ead67dddeed57b67b91da976f7e6b8d7b3bba3ea4e7ddc4f6932aee336c5b (by decide +kernel))
    (k 8 13 0x6ceb6766b62ff82ecafdb3e6bb62eae695fc27553edbb49db0754324f4c7466d93a6bf4ddc37583b3bf52fc06d5366bd64d49d98cabb82cf9d86dc8fe77b01f8cdb16cef6b9d76fc17627366ddbad9a8f67dd80fb07d4baeda33eb9b49da5ee57aa9d80e99e62da4ed0f74bd35f8ef5b3a63b4ddb5763b427d8bb05b49ec36e5770dd6dda9ee0ba67d54d13b5cead68edd47d3baed9b34d6ddbad98c73675536c5a77a85adf643b91eaae82ecaed57b51d4cd01d52fdbecc7697ba8eb0f537695d55fc8fd8b6c5d60cc5d84d927d8baf9bc1d9decd76c5d60d098673175f3719d89d51ba3da6f5b73e66cc83d91ea6e43da16d4f64fb (by decide +kernel))))))
    (s 155 (s 95 (k 7 11 0x24f567a93a77719d4feb16dafac5f3ffa4e9dd9eed67a57f3ff98f54f6b3d2bf9ffe7769bb9aedc766bf1db82ca5d6bfc37ea3713d49ea97daff73f86dcd76b76c5b82ea6f61b6a1d86ca7b82ea275aff0db62dcf6e7bac5fa8d05a7bb1da13729b4deacfe33ac5b89ec764dfacfea3b35f86db76e0372bb (by decide +kernel))
    (s 103 (k 8 12 0x53eb0fe5bb67d59d35b8edd7f543b21b82de375abf71f62ee26eb7f35f9eea4eadec66ebf2cf5273a757b771fadfcf69adc76e13697d72ec26e6bb21a13476e77ac5f9aca5da6fad758b217d8ba93b9add46e6bac190bab5b53eb16e7b6d7b86dacf49fa1bf59fadee5bf39d95fd67657ea7b61dcf750bea1a034d75cb53765b356e33709b50eaf661cb7a5bac1f5bc79b5beadf47f75df43ea97e5bed9b59dcb75b34d7db3a87b6ceacfd6f683b48ea87e5b29ee3b70bb95ecaf6a3f59b21eb6ed07aa5f6bd65daec9bb90dc37ea3b2b937397643705b62ea7fd6fab3b43eace9aecd76a37299af6a7d50eb5ec7772bb82ec7694ecc66ada6ee13723b (by decide +kernel))
    (k 7 11 0xc5d9dfc6761b317e576c5d17ca9d62d4f85f48eeb76c5d38eb17e7773bd62f9eecf7b23b82eb07d0baf9d39d9cf61bb09d96d05b38d96ee13b3588fe658f76c5b95da4ed3fe9fd4fea4e9ddca756b46761b297d8b6c3d64d5ff94d13d86ecf6e13b29b62d9eee1bb5fd82da6ee5771dd90d2b9f767fb (by decide +kernel))))
    (k 8 13 0x2a7b0df61d3bd41ea1ee6babd90fa5d96b356e33709b53eb57657723ba5e9efe431df567486afdd4f61bb45f76da77643709d62fc6655d29b5fdb0743f52fddbb0df4bdc675f76c3d86eb6662cf9bafdb57613ea7d5aea5ee1b6cfb3dea4fcf7a7fb62fc4fd13ac5f5ce8ee3dc85fa9db175f370db86eca676d49d62dc66d7f72bb86ec2659fa1756f437db770dd35eb1760b6d5b95dc8ecb7a3ba03ec5d86db0756b407e6beb785f6c5d9ad05f96e9a7d073b686db17697ed9dc1dc06cd76c5d98fcd760b74dd84fc17583e9ff82eade6ddcb6e03745d42facf5b71a6b2fb6f683701d4fdcb6e1b6cfb62ea87583ecfb8ed05f8eeb169aec76a8dca684dcb753fac5d24ebb6f13685b86dcaee9f6d7b (by decide +kernel))))))
    (s 125 (s 107 (k 8 12 0x3fe9dfddbf5ddafece762bb39a7766397f78fb8eda775b7f23b6aeb068afbe7583e7fb54ec3655ec66cc7b15f7cfb07cff76fb8ceb17d8baf9f60dafee576c3d8eedbee77b15a3b30fdb71fecd7b23ba7dd6f5abaa9f8afa4ed1fec9d61d3bdafc63f5bdd9f677f01b9ded7e7cd9fee6f6b7d9aeae6d7faa5d5bdcb766beb9b8cdcc76a3e85a77aa9f8ceafed7353756f72db89da4f693f35fa3d35d96cabfaddc27647af9b76d0dbafea1ea6ed6fccb687d27ddefe5ba85f84d5bd27dd9ee276f9da3ecf6a5cf99db526ddba93fb3d13b8cdb16e6bab9f8cfcb7627713d7cdb66cd7a77f9aea4ed27b1dd91db26e43b2da47b35d8edc4e8cec86bbfe8ecef693da8ca5d5bdadf53377bb91ecd7d7faa5d5bda16ecf6edba6eb1689fcd763b6bfd31ea4fef7709d49fd9ee336d5b86ec86a6ecee8edb6ee0372fb (by decide +kernel))
    (s 95 (s 151 (k 7 12 0x227ae5f8ceae7d87517627701b61ec67ccfb13b6adbe6adec07ddbec3d80fbb6b3dc76cc7f13d8ceb16e27b4df8ec91a33b1d987701b6afcef62759f633f3bf72d9ef4cf6a5f9deb97ccf467dcbb2df89db0eddb677b4debb7cbfaabb8eeb0eccff35d8cd19d9ddcef5373b7cf771dd61da5ee57749d89cd5f62ca5d49eae6d37ac9b76db666ae9e7e43a93da6db96d87b19fbbca5f4eda975ab306e036c9d76fc069dfe0fdcbb5bbcddb17527f4fd49eb0eea371fa57717b (by decide +kernel))
    (k 8 12 0x44f63ba77f89d2bd8efd1ed57701d89fcd64dfae69eec4fdf3767d89ec0659dc76d6f67bd8ecedf4cea77d33b1df4ddb0e6adc4f5abe9bd6afc56d87ab9a5771dd3fd1f937ed5f80d966d13b1598b36674ecd763fac5b6ad90ed6fa89f36e9efcdf316dabe79b62eb57d3b691b44eb57d87a9ba2b73997bae9f48ec57e3fa89b8efb56cf3663d9dfa469dec57e63216e63a9bf8fdb57e2bb1d9d369db64da4f663b43f52da6f687b3bf52dd0f54be7bb52ea6e98fc76e73669d4aec76d4bf1fd4ddaded13a5ff5bd39d80da97d87721d9ad15d98dc7762be5ff38ce9b8fecc7e736c9b9cecef503f2db8cfa97d374c752bf13a3f6a5d5bd3bd4ee937d8767fbadfc56e6bb3bf80db56dcb717b (by decide +kernel)))
    (k 8 12 0x42f63ba61a5f691d98c9bd43d1db4de95ee3f723d31f9e74c7e3fb4df99f6a3477613691d33c3fb43dc7fd13683d80ecbe9ddc275eb3775732e74b371db59edcfe0371ff43d9fee03b6fd62dcb76dfec5f80c6bb44ec869cd6ff85dcd762b1df69ff3bf72ec86e6352f62bac590b396e5b76fb3fdb775b7b2db49d67d8cfc4e76d9ff49f36ea6ecb68bdc2ecc7b67f72ed37e2f6c5b8bea27d7317fcef1ffd8ba77f62ec062fda4ed8bb2df80fb968cec869dd9df4ffe99b46ed37e2f70bb09d98f4bff09d89cedd8cdc763bdd1ee5f6c3b (by decide +kernel))))
    (s 133 (s 103 (s 139 (k 8 15 0xa1ec57e5b26f5cb6b7d72fadf57b20ed37eb3a5bac191f681b96ec566cdb07603f35fa6eb97dcba9db94db07657f4fd97dc56d67b5bfa5ec7ed83b2bb96dbd6d07b43fa1ecd7e7752ed67a91b8aee0fd3768dd4ac6ff4dfadfe57b1fa3fa95b37ea6fe3f2ded6758f4f32f6dd366fd52ea0ed67eb594ba9b96f6d5b35dc164eea97d7b47f54bf39b8cea0f54b71f96f6d9b8ede6f4dff1fd4dfcd76b774bb5eec76a7fd4e41dcd769b4bfe57b1fa7375bdc1ed3ed07aa7ab7f35da7dbd6eb7b4fa33683d5aeaaee5769bda5faae8fdb56e73b4fd9adacf57b4aedd366bba4ecb7e3ff35d95dc16e77aa7daddaf765f4076c774fba9ea0fd43a83f55dcaee73b2da97eaba3f681b84dc07687a9bb47ea37d3320653dd2fd1baa1f34e99fd4b6719576c3b (by decide +kernel))
    (s 151 (k 8 13 0x4af50fedbd95c9bbb3ea7e9bec56f0771fdb8ed57657729b55ec7fe5b72bda7d15bb1dcaf63f5074d7a9fa3ff2ba7365fba0ec57e9f6c1d62ca7f6deaded37767d4fd39d95da1ee47715db3fa7e95c83d4ffcdfec7a87f95da96e7774fd41ed9fe036a7d9efd7fd574aedbbb3df8fda7f66ff67d6dcc1d4fdc7ee6baa7f55d2bbc9dcdf63f21f4c7687d4dc81f9bfd9ee3fa9fbc1dcaf657a5fbb1ea3fea3a6bb5eecafccfa9fb2fdd3ed03b0597baddb43dcaf5b726ee47709b91ea6f69f6cbd4ffcdeca7acbf4dd37f91d2bb55e99ec9fb37d91d67b35eb7691fcaed4f6c3b (by decide +kernel))
    (s 143 (k 8 13 0x18bab7d48db57eb3ac1b94ecf696d4bba7eb664fe9aed6719feb3b01f60c87bb1e9e696c91d33c63b43eacf537326e6b396d4f6b3d5bdce6e0bac1a47a898d3eab923ed5ba5d2df80ed77dabb55b8cd2da6f6bdd82fb7694eb2672dba695eb06e7b755d6ded66aedd6756fabd9b772db38ecf6e7bae5b9cdc26d6baa7d46ead638dc16eb3b55abbf53d4fd05b9bdd676a3587657f05f4dec8fdb7743b43eade60d41ba1ed0f60b6d9a0bb53f3cc9bb9bdcb6d67aa796f59f653507ecfb3dba7dacf727eb7f4ddb5758321ee9769bdacc95d6dda6f5b7e95d6dfde76bf613baed93f57ba5ff4fda6f5abeb3b35dbd756fb3794b6cbd5adb66e7371db (by decide +kernel))
    (s 97 (k 6 9 0x197b67903a57b46ec675036a7b72ec769afb2fd97b599abf1dfb3d84ecafa8fd3eecd7e4730643db2ed3f6bdd54eb2ec87b7ff6afce64dd94f4a7a639cbec1b65f8b74f3a8d983ee5b4dda1ecdfb19d15d9bf50318ecdfaa1f6eda3f58b396d4f72bb (by decide +kernel))
    (s 132 (k 7 12 0x9de9ef53774fd4dca7b59ea0fd372ded97b2bf80eb7694dc664dea6f54f6b787f66fd65e97750f657b9ded6ec27759d50cd5d62dba653ecef507e9b937ab3b5bd8fed8bb35d5bd1dd9ddba6c27753ba6eb775ab1c652d59b91dd76cd3ac19abf2da6bacbd6adcaf507e919abb01b5edc66cfbacbf5bccbd6edca6d93ab7dacda6fdcbb59f3eeba6d0f723b40da1f4633e66afcafedbabda6bf23f5bec76dd3705b (by decide +kernel))
    (k 7 13 0x1cbb15f96cb3d5bfcb7d37ac1f72fc56d036b7d6cdcb765bb15b52ec5754f793b95fb2f56bee9d5bdb165bea9ec9dd07687729b72eb0672ed77603739b91dbd6d4fa9df6aecaf5b726ed836b7d47ca797ba83d59cb7b48dc5754f2cf62b1e65bda6ee47a87f72fb569aea6fd4fe89d3efb97dab21ed836e9d6dcbdb6dea9e72ea1fd67753d3cd159376b7b09dd76d43b2bf50ed2ed6fa87f96dc16d6fabdd50d39f4edaf754b2cfd4ba9bb5bfcb6db371db (by decide +kernel)))))))
    (k 7 12 0x123b23d5cda1757bf09f5ccb9d48dc7755b687b96ebd7d3bb67d96dd468edae7613723f4dda0f573ac3a9b689f95ed7fe57b2fb8adcb763fb4bf41d09b43facee2f673d41f9cf4df74ff8eed0f69f691d2ce99e37cb3f8eda1ee13b39f20ec76d3771dd96fc77613226ca7a87f28e9bfd376a7b91dcb765bac190fe9ba3b737b8fdd3f58753f587b37b37fe4f603f23f8fda6ee5f6b7b (by decide +kernel)))
    (s 137 (s 151 (s 85 (k 6 10 0x2efad5d7cfd4f6a3f05b2cdd4f6a3f0d9f347ed6fad5da9fca649dc7f5f3af9d31dcf76473e7e57693b7cea86d8b709b4eea4fec347e9cd49d4fcc5f8ffb17693b8baa7687d5fcc5f95da4ee13769b4eeb6682eadfe3f699b (by decide +kernel))
    (k 8 14 0x25f6df427613ac59f34ded6ff1fb8fecdfd4f685db7cc5d8fd93eef7f1fd7cec1642db0f593426ea775fd5bc85d42ed7ed27b29b62fbe6ddb27eecfac3f84ea7ee13b4df4cd09da8daa6d2fa93f31ea16d8b64fd4fc9fd46da0e5bda5f49fe4fdbdfaff5f3eed93f6c5ba4ea7e82fa1753fe83b7ceb674bf27e82fbe61ddafed6f67bbaddc676b72ff4c7ea9d7cec66d3f693b62eb1753ff5bb4bed8750b2fecc3a97f13d9de86eadfe0bec5d7cda7ed2767bb5bea17d3fa5bbaffb2758324fec3ac9f4fda5ecd773bb8cea4f53ff4df9cedded0b316eefac5f82daa750bac5b86d9af4f724fd8bf49d9ec93f62fb0ed8ba87d94d059276c9b35eb17d0b356e1372bb (by decide +kernel)))
    (s 143 (k 8 16 0x193a4ff43fa774e7ea9a0ba2ff39fb16d3f747d54fa4f703497df35466aec2764bec9b54da7ecbfb5ffb5cf9da9da7f60bf05d60dc2698ed1682fdefeb7723b5bd9aee13b5ff94cf9f76d5ba974175db54ed8be9ff27ead756bac1aa7687d6ae8df4bf6a7b59da36dabb5b89f52f6a76f9d6aec26d6b4a75abec1bb5fa7ed8b723bc4eca7e53b89fa3dad74eff29d38ec16d3f6f9d94fafeebf753d59c5fa5ba9fb91dde7653ea5d6aecdfcbfebfd23d8be3cdbe760b426ef7e63b6aea974bf723f33eafed67723d28fd7fd8bb09d24fa56d27f29b4fddaee53a9fad7ec9da2e97fd3f416e5348eeb76b7b3ddc975dbab7b7cfc2768f769d7cd09d5bfb5758b709d54f9dee97725d54cc5fa8d6bba9dc2746348fcd3317d3f6abb (by decide +kernel))
    (k 8 14 0xa5ea5f5ab24edf3ac3b3debb75874aeebf67fd60eb16e0352f52f1ffe2be97d91c6bf80dcefcef6c5d5aec67d5bac5b84ec3676cb7b3dda16d87ac5d8cd05dafdc0763bf29d7cdb1756f416e97e47b80ec27477e51b4eeceebff94ee476f9d4bd9aee97ab7f64ec8ee33ac59f3e97b3dda4ed3f69fd31eb0edab41758bf1998bac9b95e9ffd4bb19b3ce92753ff09b62dbe6d27e79d80d09987693d7cfa7f60b6c1f76e98fcf3729db5d09b5bd9eee1bb09d82daaed7f6c3d62cc5d5fda4fd3fa7fb9dea4fd8bb29d6aec8edf3ad5a77693b4fd96eebfab798bb2bb49fb175abaf998bf05d62fa575234174bf6d5b5bda4ed3f6c3daff8ff5f3b2bb61fadeb5db0f50fa9f9ab72bd4fc93b9dd9fecf7737b (by decide +kernel))))
    (s 91 (k 6 9 0x31e8de31e8fed2ba6fba7fb3fe77b31d84da0f613f4fb67fd3f507f3bd67fc26e031fed6771dd92cedda7fc36d9fb23b1ded0ed4f6b3d91fa47567f4fb48e9bf567f09d3fc3bb55d43b84ea47d7ba8da03723b43dc77697f2394fa6fb37eb3ed3771fb (by decide +kernel))
    (k 8 12 0x15f4e350f51b1fe9ddcef52b4ef687417523477deb1c6e13a8db5eda0f63bb05b94ecee80da9766bf09b60da3eccfaa5f9cc73d33ec8fd07296e1b751d8eea97e6b6a5da3ea97e6b739b84daceecfb4f907f2d94bb15a9f20fd3b6a5d9cfcaf66bf2fb84dc7753ba59b34ea97e1359fe13a69d86da97d43b05ba7da0ed8367fd46ec27663237caf723b7ae9bed6769bb48ed47603b39ba0ec37e0b496e4bb31d95d4ba1b72bda1d05b8edc8f573b25f95dbd6e57b238ffa49b94ea86e13687b95eaa747f6bdd38fc8f603e8db47dc976b7f15d80fd0ee2bb3997bb01b82d2bb3fdb0ed07b238f3a91daffc3766b709b1ddcb766bb23a13657b8eec37ebfb09b24dcc7663acfb8fd39d6ad09fa1ec36e57773d95fc7fcdfacfb91dd46e3fb15d8fc6fb67c57f8aeaf7d5bab9b8fead6e1b767b5aea6757371fd96ec16d73b0db2bdc96d376a7b (by decide +kernel))))))))))
    (s 63 (s 125 (s 91 (k 8 13 0x4275eb21fd6bab9a73e87f43e966e3b69fa8fa5ff9dd2fb33ec77d0745ee3fb13d8ff99fe3b6b9d64dafee77b21a0ff13d8bd8ef62fe87b79db17633aedb3beb263bea7ee1772ff33ea97e3bb139ab6c9d7afb5694da2754b35662db2753f456e2f6c3b9beb57de7b37d89fca6cd3af5913f2dd52db0fd07b2dd24dcb74cf0eecd7669d52fcb7e8f717b62da874f7b4df96ebe6e2f73bd3decb7e2f707b76dc775db4efe77b07ba6ecb6b5ecee8eda7f5f3737b40ed0fcf3aedd8ed51b60d2d8936b9d9bd6ffa6dc5ee2b6d7b (by decide +kernel))
    (s 107 (s 139 (k 8 12 0xc3d4aebb65cda1f62bed5f5ada4f5aba7bb5fdb0f6dfe93f50d29d7ada376935bfd27eb5d50dbd6a8d99ee9fb15f9dfc868aec869bda875dbed9a93b51a2b72bb3cdc5754bf13a2bab9f8aeafee3b6b9d3bd13d49dd26de7af9973aedb6cdb5756bebf943693d49e97ecf75bfe2bb07a9f73bb7ac9db6aebb677ed6e52fd3751b4a6e73aa5f6cdc5661ddbf69f3b7d73669d0dfc575f33e773f693b94ebcfddb51f5ab6d5d39d9eed7f72db52ecef5f367bd96fb56e77b1df80dd076a34efdf3aa5d8ecd5b96dbe7657715b8aea4fd27aa1b6aeb1662ed06e2b4b6e536c1b (by decide +kernel))
    (k 7 10 0x6ded275e76ef9dbb1d9fbf19d79dd1edabb159f34efe1baf9a636f3d9cd3bf6cd29ba3fc4ed17a87f9dfcef633ef9b4fecae79dc1edf3b9393fed5d89ebe6e3bb2df6ccc3ba3db0f5f327f627e7dd42c9ff8adb56e77687d95d13d39c4fdaddad7627ac5b3dda7ede7737b (by decide +kernel)))
    (k 7 10 0x4bf583b15a9f76fd97ecdecd71deadda1f5dbf07b6aeb2649fd474bf1dfd87f2fba3fcbf5e71ce64eceee0f6edd3cea766add1f627f019abe59b40ecb7d4bf13f39ec4e6afd2661dbced37ac3d5ccf58f371dd2ce9ce61ed1ee7769db64dc5ed7f6bfd39ed1fe13f09d5adc5f5736dbb7cec5e4fd0bd80fa7e34dc2f62bb0bf9bd9e753feada2f677b8be9dfe03f37d42ecbf6b7717b4fdd26df3b15f9bfb2ed876efb (by decide +kernel))))
    (s 121 (s 107 (s 149 (k 7 10 0x82ec1e67c99d8be9eed7f747d92ecd682fb3ee6bb09d49fc16e0fb25f44ec5ed936bfd89edc7d1fa6db34da96d8b713da3d4df98d05967abfa27f25a0f6edb96dcd767b4a69bfa9759356fe533b68bdc9762fb25967f25d5fdbb6e0f749b62ea8748772df82ec1e3dea4eafdad753f68bb3cd19d7efc1611ead759f707b19dacf43f6d9b (by decide +kernel))
    (k 8 16 0xf9d6cfbe767baf9f94dc867cec37663721917e7bd59dd7ed7f51ed7faa5967e93d4fd9efd8bb19f90cf9d50c9398ba65f53c1fb43dcb76a3ee7b34eb1752769fb45dcdeedbaedf96d5fd76fd1e3deb17ddb406e6b6edd62cb58d3f2dd6cea76d4b75ddb6ea769adc06d67a7bd59fd7fd17747b92dc1760327f54bf2df4fed77cf7b41aa7725b62dd27683b49f96dacf6bff47d3dfafee636edb89dc1ee13a79d5beafecef6a5d83cc5f46ea7e83fbb6e5b729d80ea77e6b707d96dcb74f30e6db3701d94d51fadea9683d35b73da4f627eadd50cb3f50eb06c836a5d62cc1af36d9d61ddbfe27ac5fafdc1f543b37b35cd9d76cb3ba7dacf69ff5f8676a5d61fb0f66b76ffafce7b49ec9766bee7b80fcd75abea598b72dd3ccedb5fd9eec97a83fb9fc37567f29a0353edb7717b (by decide +kernel)))
    (s 97 (k 7 11 0x213a7bd89ec2ed7ba7ba576bff9bdcaf57be49d92c6bf3bda7757be63f35e9ded7bb2bb53dd4f6574ded7ff2fb5eec07e1b2ffe6bb37b92ecde3deb66afdc4edcf6a5d80d25a272ffd7ba8998329ed8ba9fd52fd2685dba6d4fad9b52ec07e03aa7ab773790ba8194b44edcf717b (by decide +kernel))
    (k 8 13 0x50ec2fe2f53f567eb7a2fee794f66fd5ed17d49da8752741f57b64bb8beaaecefb31d85fafedcf6e7d43dc4ed6fab3a6ff0bf76eafe41ea2fd6f75dd62ed1f56f6cfd59da2ed67a9db92dc1ee1bb4fd41eace67fafe59eb7757f6b7a53737b85db9f633b259b3683d9dedb6e33f259db707b98daff57fa83b5feacee0babfa57737f82ecdfdcf43757f72fba7eacfd6ff4fd73ecb640dafee2f71db76eacf4dff3bfafdd3e55ec2ea7fd7e8bdc2f65be73d44d31b76fc3768f43750372dd6adc5ee5bb0bf98ec2fcf7356e6f6bfb8beaf74ef6b7a63b0da17ebfb73dc4ed4b68fd41d0bf9bf9ef4fb4dfe33b13a2f6bfb83ec5e62fc7754bf37f85db1762fb0b94b6b7ba7ecafe6ff35d83db3edd372fd8bcdbb8beaffd17aa797f4ded1bb4d99ff25f83d9df56f2a74f7ea5a17a7db5fdc4edcf709b (by decide +kernel))))
    (s 133 (s 115 (k 8 13 0x2975732e751745e5ffe4eca7e8fd5fec27cfb68fd9cea3fddfa49f9adc5ee43296e3bb21973743b5bebbf60f306e0fb1f8d771dd84d43fbbd9ced83a95d5cd31b8ffb076abb31a3f1b6e5bb019eb707b8eec364ffa97e3ff07d5cfa674dfe4b94b6bfb29dceec93b0995b29e9cea9e29da1ed93b09f98d1d993b1fd8edad6e63b1ff5cdcc762b207ddfb39da1d17b52dc5762faa5b37dbbf4f76bfb80ec5f63b717d8ecc997b6cfb4dda6754b437603717d94eb56d4baa5d20dce6e3b67dd52d09d3eea9645dad6e77ab9b3bf9f754b3b74fbea5983751d60ec269ddad6d731aecfba8bd33dc77d4bb01b5fdaaee3fb37d52e9dfe3f71db5eeae639c6bf29e9475736738e7a6bb3bda7ed6f713b (by decide +kernel))
    (s 103 (k 8 13 0x16fb39d64c23f64ec57e776c9d7adc1ee9fb0797bb0593bab3f6cdc6753771db9cec768cfd4f603709bbbed0fe53e41d47d35b96d43d59d35f84eca6e0372fda8eaf76536e9b64dd6f66ba5fd41cb3ba7db6753be9dd9add0ee3b6f5b94ecd646eaf6e03e6bd4fdbbfd33af5fadfd9f6b7406d7f709d3cd01f4ddb0ee2f6bdd7aeadee9bb07f52fbd756f715b5aeaf677fc167afc268bdc275eb4e6d87b35d5efc26e13a87a536f5d9aec26d7bf17b80dc27567f3bd52fa0ed3f729d52cc9b2fecee82ea3757b30ed3ba43a5b366c4f6c1d7ece9967aa1facdb67483e8f907ea5b23dbf766be9f9abb35f25c9bb43d907507e87d59dadee3b737b (by decide +kernel))
    (k 8 12 0xddd43f99e4fc77a03a87f98ea6ed4f71ff86ebd641fd3fd67b1df8fdbd7593f1fa9f457587e8fb53dc5ee3faa1a63407613f01d9ccf5b5edc275eb20fe13a9fb5adc5f5ebe9f973731d5efbd696e9f754b4d754bf09b5edb0753b4d7e6fb2ff52fca6deb701b38ea97df3b09f40dcbf4c3ea5f40d49b4eec2689ecb6d0b72dd52ed3ee87b2df52fc16a1ec56e136bdb56d9df50bf39d96da3748ba65b1fc53f8aea968bf9aed0ba77b5eda7ed876f5d6afca757b6f5da3ca5f7aed3e89cabb41dca75ebed597bb55f6aca5f61dc06d7f6efb (by decide +kernel))))
    (s 137 (s 119 (k 6 10 0xbdd55ea0ee2ff25d94e97754b316cf7ed5b8febe7d3f6d7b5eebe7d3fb2baeff05b7aea77df3b479ebaa5b62dc5ed8767bd8ffd1f62b69ff94ec5694e9de55dab6d83b15f7cfae7583eb9d3dfa37497747f60ea06d4f747d8adc16daf6e7b (by decide +kernel))
    (s 115 (s 175 (k 8 13 0x14bac3987b3b96f677f94eb0fe2f66bf96ed0f583b2db8fdca63ddc9751bb1ff44d05f8acc1b76eb565fd9ef50f2d6e63b298e341f6436b7b45dc575db297d731afcef2e76a3a77b55dae759773dd65ec5760f72db94d71b96ea97d13f09d4ada975ab2364ecc1b5cc7dd8afad6daf69fb9eec1f50fe9da5b6f9d65fd0fe536f9d94f9af4ef2aed27a77f61ddfed97b25d5cda9692eca661dd1ec6fa8bf3cc8d8bbaa5d8af9e646c9fb60dc174f7e799736d5d46cb5b6bdab6e4bb4d983ad9a2f73ddadfa975dbed9a6370dba0ecb6adfc7fd6fb4da536e9d8adbd6e63ab7d5fcd993b1eee4bf4da3fa79f60d65d76d29f4edd0edf371db (by decide +kernel))
    (s 143 (k 7 10 0x1abae9a6fa8bf82fcee8aedae3bebe751778fb8ed8bf71faf9a131aecef27ee3bb37da4cd7b7ccc1d9dd1df7ada3757b426f136b7b8eead7d4b3d68eeca692daaf56f3d652fba6e1baa5f6bfba7e83b39bbcda975d3ea9ba8dd07557e77f31d5bfbce9de7cdc17583f79d7cddaee4bab598336763bebfb80ee3eadfaaee2f743b (by decide +kernel))
    (k 8 13 0x32f557a8bf45ec57d87705d80ccbb8eed9fd83715d61fab759772df56ec7694cc1bbddaa6e03b01d9cd37b9cebe7e4bb0dba3da6f50f4c7d732b7e0332ee03a77fa3d31d83dae74eff17f83c59b55dce76f32a640ea965ada976f345fcf7eb9b4cecde52e9afe03b298f7717b61db5eea3729d83d43b8aeae65ad2ddbcdae7597707d55dc97573eab9f3ab996b2d76f36d7bb7da2f55732e54dc1f4d7ea5f4ae8f7d17a73a6f176daf715f82ec36a6ecc7e0f6edb94ec266bec57e6f78fb5bda7ee2fab7d4aeaa628da6645dcdf52bb519177178f76d7fa8ed4761b715db6fd0e9bdbb75f3ad9b8bdc76d53b4dd9cfc36e036bfb (by decide +kernel))))
    (s 107 (s 97 (k 7 10 0x2975db2676533e6db3ef9d4ffbe7517f6fb4fe9a74bfb5fb86ec86b7da2ec3f6d5d7cfa2fd7f73bb6ceca64ee9ae62eb6649c7bbb7da3765bad98d769dd96ec864ec6bbb7d87ed4bac5f3ce9eed7f717b8aec16bbfdae7ced1ee574e758be7bf8bd90f4cbf29f82c69917e9fb6aecae3dec5ed7f737b (by decide +kernel))
    (k 8 11 0x60ec5fcf7f3bda3c8df45f87ee53b1fa2bb45b4fda7f5b3a9391b68bfafdc7f633b3bf80dd1f6774b756fb1fb84dca6e77b1fdafeceeea751eea7b098fb4ef68b737b82dc0763f2df4d76b7d59ea87583747d60fa9662d91ed43b018f3f099032fecf7717b6ad97758be5dd40d3bf43dc7f583b47d5fdceed276bfd43cb9d60ea36d33b47f8fec5ed7f693b52db6752bb17f49da675176d9dafda2f52ba65f46c1fb7eec5fd172fee3f6b7b45e9e692eca7e2ff49b49eb07c3fac1fa6ebf69bdc56cd3aad98b73bbb5ed1fe2f4df62f3f7573647b8fda7edf364bdb5fd4e94ea665fdadfd8ba87f45eadee4be93d5cf87e7edceeebfab7f5bea4f6bf73bb83dae75672e743f677d46eb66d7fafda3f68bf5bda7ea3ddb753fa6bb59ecb7d3fefdd83cbff49dcaed3fab3f3ceae6e5ba95d4cc79b5fd9eee2f6edb (by decide +kernel)))
    (k 4 7 0x2af663a7dfa9fc5764b21f4fb5ce98dd1ed3f6edf (by decide +kernel)))))
    (s 131 (k 6 8 0xf7b1fd4fdc5f5b3a71b4ee99fcf7e23f92db5fd9f6efd55f9cfe2baf99dfef5a1321ed57aedf73cc9d8afc26d93b15f73fbd6e776cbb (by decide +kernel))
    (s 119 (s 149 (k 8 12 0x115d8bfc27df3b15d92ecdee2bb17b82dc5760bef990b72db9aea9e9bd05f7cd15f94ec56bcec06e9fb01f55ec16e73ae9a1377dba7ec07dd3b35f84dd46e13b599f3717b5edc8760bf51da1fd376a3ebdd4ec8d87ba87d23c59b55ddf6e5f735d7edb5f69fb69fa1dc96e2f6f5b7cec1661fcdfe6bb15f67ecded57b47b82fc2768bf15f7cda1ed976bdd84fc5757bec3b61ec265cec2655dd1fd0f71fd9cfa6fdebb2fd84dad6d7ba89a2be89d8afd46debb25b61dc0757bf2ff5cda9ee0bb15f96fca769f6b5d74fc17e3f6d7b7aeaf7e2beb5d7ad1fa2b416e5fb1fda1cb9b46eaf7d87701b46edb69cecb6dd3b3993bb35f8ad2fb5edc26e2f6dbb (by decide +kernel))
    (k 7 12 0x43eb9fe13eb9d5acf9f94d09f9eed165afae65cead692ea1ed3f705b4dec57e13ebdf8aea1ea2fc2660dc06e9babdf84fcd7583ab9a5b68dd5afc567edad751bf35f94d09b6bdad7653abdf7adcbf56bebda13683b43e99fd3b4576f3f39a87426e8bae7f8fcbdd9afc57e136c1ba6ebd7debb1597b72ff5cda976132768ae9e6d4ba8db7afa3757b743d9afce67aec5697da7764b6e7b61dc06e2f6dbb (by decide +kernel)))
    (s 139 (s 109 (s 103 (k 7 10 0x6dd92fc666bfaf75b3477d03ab3f64dadf56b35edeb667d5ef9a750be8d8cf1e659daf75afb47f38db06e03743d95faf75376b5d60d2bf6bdadf65bee9f6be99fe5b496deb705b9aeba7e3bae9f9ccb3f74ece66bda27537b2fb9cd2bbb9db5f477b2bb95ece6f07709b (by decide +kernel))
    (s 83 (k 7 10 0x1fbab5d5ccc3d6cdc36e53b09b86ea6f65f71dfadecaea8fbd6e132f7537f2ffb7c7bba6da37603b0990370dd20c3bf34dc2760b35fd1be5fb64eca75aff4ff1dd8ef4870ff65bb098776438b368dd64d87ed0f6b3bafecbf5fbf77f7add1695ed0f603f2fb80ec7ee3b72bda1d1f937ac3d47dcbee13715b (by decide +kernel))
    (k 8 12 0x4076b72e659d73f80ed6e8aecaed876c1dadd73f41dd275eb42765b729a5bab99db75fb4eea97d734ef583701f40ec1686cb3f76dd3ee2bb15d5cd9c753b20765bb05b1dd92763317e80ec16c9d9ced83719da8ec17e3bb43b60fa074bfa8db59d8eed3bab9a33b2bd8cd45b276c1b39d8ced0fa7193b437683ea5d8cd1db5cdb57503e33a3bb15d6ada3643dacec3f71fb6ceb076f7f5ba0372ff61fc0753768ff84ec7644fd6fd6bb15b4dfc7ee73ac3f80fc07673f0db92ebb694d5fbadec565cd1dd84d0598371fb6bdb9ee3fa67f8efbb769fe83b59fc7761b49760b43676dbd76bff3bd8fdc56daf6b7b (by decide +kernel))))
    (k 4 5 0x7bdb9fc0759f6d7f64eb3f66b496d37f37b (by decide +kernel)))
    (k 7 11 0x56f573a9bb82ed6fe8bad7f82fa9f613789b5bd8ef593a9bb1ded6fd4f4975934e64dd9eed6fb5b93727e82fa9751b4e75eb73ba1b793bafdc5754ff81d4dda6f6b76d7d29faa7593e9bba9da3765b35fe3b417d7bb1da2bac1a77701b9dec36f27751b7aec26aeeb27e0bab5badda97df326fe53b09fa2ec16daf743b43ed7f6a74c76a3b1dbc9da6edf3b05d98da6fe03ab9bc9fceee03ac1f82ebe6e3bf09a876cbb (by decide +kernel)))))))))
    (s 51 (s 115 (s 133 (s 137 (k 7 11 0x263b61f50fb07687687d44fde7e7371ff35ea975136a5d43d51b4fda7f56beabb50e9efdabed5d48dd1f5db3b753371dd40db57cfb699d8eec3679d927d4b689f48ec1f5ab207cfb68bf48eaafd4369db5fda9753fea5d5fda4769ba69f52da9753f737b39eaa7e9f6e9d4cfbd7533416bcdc1755371fba1ec7fddb705d4ffc7fd276b7b (by decide +kernel))
    (s 132 (k 7 9 0x27bb4fa872cf57f477e6f75bd59fd3fe6f3d6e8fa9fd8eea6fd7f737b5fed3ee0374dd9aeb3e8bdadf67350e94dbbed2ba95d98da77537f37b96ecdf6a7f31bb0dc17663f7fd82fc769edba6d5bb2df59eca6dd3b51b50c93d5bdd0ee5bac9927ab3d5bc89b29d9f75836aba7371fb (by decide +kernel))
    (k 8 13 0x167acff24eb57e5bf05a3f6bfd29fc8691d07f39ebb682d1fb4ada47523a89b77dadf56fac9b5aece6d13e9bb8fed3fd67f1fd5fdc7f57f246dabb39a3fe9bb4eea6fe3febfa6f6a5d35fc16a1fcde9bec7ed7ba9bd5adaae5bc79d44fa7659dc36ce375dd6dd17ad745f52326ea1d9af51f26e74da56e47b1ff47d05da1face43fb06e7bb379ab737d79dc06e3b6bfd4dfd3e43ec7fd1f24ed03a8ff59fce76a7aef923b05bbcea66e3f6b7b44da3f673ab5b55d01d59d8df49726e5fda76d7ba7397f4a7503f17ba7edbf69fe7397b6b5a3fac1d43da3ed7f3bee87ea5d50c8ba47eb5d8bfaf756b3bec93e73b35d9af63fa8bb39ea1e80daced9f6f5b (by decide +kernel))))
    (s 137 (k 8 14 0x143d4fc7bd46fc97523b43b8ffa6ee8bb31fa3fd7f68747ed3fb05b5bdd0f517a95d46c2fb5bdadf53f66bb76dacf69f26fd533b7567f0785ff5bb86ea2e86ebb6d4baa9ba3daa7523aa596f6a9d5bc43b28ebb65ccb7f35da7ed6fa7bf6bf90eadfadf54b35fcd76bfd61d47b77da374b721e3dcb5f3dec275037239836edd4dfb575536b3b4dea364fccbb25ea9764bb15f3dc99b4ddaa65fda67687b29b7aea67debb29bb5ea7e82dde6e53b6bd45d05b54da7f497ed5da9eb26e3b26ed67aa5d74da2edebab3d17fc16e0ba95f5ac8d8a364dd8ec95f31d9eeebf6b7b8fda26e2fa9995747fdafacb91b6bfd65ed0e5fed7ee3f69bba3eca7d7ff09d7ad29f61dbbed3b68dd65eaa6d23a6396f71ff35eadfd3f693b (by decide +kernel))
    (s 145 (k 8 14 0x1afb25f92eb0fe2f72fdbcfb3f65fef5ba7ecbfdaf751da6fc969afd6fd9fb43ba1ec97d87f4fb8bdd67567ed7f5eeacea1fbd6e3f72fdb6ed0692ed3ea1dd76e4335f537ad7a5f735b8edc06d6fb25f9aec97d3bf4ff94dd6f64b5466ded0ee5fe6bd65fd3ee036cbd92e9c659dd3fe6bf31d54db3ee2bb39d8edc96a8fc9751336fe3ba89f4ecb3ba1dc7ee1374fd6bd25da7fcbe9ac9db49d47d6ded0fe5f68dd92fc5fd1fe6bf61fd3ee036d7da1d2ff76dba764b2b7537e87d65da1f4d7b01d56da6ed67743b8fdc36d17acffb7e9ae67e9afe6b671f45eb3fd536b3b77eaf769f731d67fcd7ddf21ed97707b (by decide +kernel))
    (k 8 13 0x417553ab3f8edacf613705d4dfade82ed17e1bb1dba1dc37573ab3a1b3d6e2ba9bfadebe7537f0dba1dc76df3aa597b3bfd1b2f76a3b1db94cb9d5acf9b4ddc26d3b6e9d6bfc17df3b05f86d51faeea1f61b679d82dd0ee3b6b9d8eead7efbe79a0b687da1fd4686dbd6e0bb299afa73b46eca76f3f39dafdaded3773dd82fc765aeca6d0f709b44dab750fec1d6bfa36d97a879af2a6d276a9d4dca5da6fb5fe9bb15b9cec07d3b6efb8eed16a1fbd763b56763b547e1b751d84da76d0fa9bab7b15aa371df8eeca69cd09b44dc7ed87b29a2b47e47fa4ee2f6dbb83ead76a7b35b92dc97613f29b8eed6f51748684ec96e6b701b97fb5f51f2a659ea7f4f723753b75bb49d09dadec1e46d9aee6b701d9afca6e2f6f3b (by decide +kernel)))))
    (s 119 (s 103 (s 133 (k 7 14 0x99d5efa47e5fa69aab6a1d40ea2635d87bb3ca7faded0e9afce754375bd96fd66e2f6c3b5eec07583717f9ceaded7f47f69f247d8747f4e76a7b5bea474fbec1a9f6c3a47ab7adf6b7d3df9ced7f41f6cfb17b47dd0ee2fb1f96fb29fa7db0e39ec1e94eca75332f7e6b717b80dd8f65ff0797bebf92371fd91ee5ed1ba7396f707a7366bb91ecbe53c5bd52ec56e0f72dd9ad43dc3f9cee0fb35f94d4fb8bda0edeb66bd8ffba765f53f6c7ebdf61c8fa5febdd9cd9aece7b39da7da0ee2f709b (by decide +kernel))
    (k 8 13 0x35ec175ebb2ff84db5edf3b09f50fc0753fb15b5edd1edebb2df48ea065ed9774fb51f71f0e7d7b68fb19ca1d44ea667ad9f7473a81b5ed87ed7baf583fb6fd1fde3fc8f66bbacedcfe8f2776df709d82ca1f5ed73d84ee3edeb61fb3ddc5ecd7abdf35e96e8bfcb62ded47e2fe6bf5edc06d43a8d8d7aa5b46ea9ed1fb8ffb7c8dd95ea87d4b63ecd7735dadf96ee2f705b91da375aff05d52c69b4aea9682fc7edeba8dd82d0992baf5b8bd917513af5b4afb5fe0bea5d44fc26e3f6b7b92eb5fe0bef9d82d09b8fec9695d05f7adad6e2bb1fa5fafdd46fcbe9add8fe2f6f5fa3ecafe57b63f8bdc26d7b6dbb8aec0691fd1fd13b0596be7dd24ea1ed0fa5fb5edc8fe0f6cbb (by decide +kernel)))
    (s 83 (k 8 13 0x91eafe8fec5fe73af5b38ea86a3d05b5bdbd757b41751344fd23f1fd4dda4763fb17937753b6ae937dbb2f639dadee17701d40e8cfe2bb09ab774dd07ea07e2b78fd40f8fe22ebd625d87ecf7717b92eca762b286e0b6f5d94fc5fe2ba89a9f416e27739d8cec567edc06a6ebf7e2babdf5eea364ecf5b80dc5ee5ba6da53b01a5be8db50ec065eda3755b705b91da07627a6ba8f681db1d17b9cea07e9f53f51345ee5bb47baddc1757b3d67aece7f2f787da8d4fb5eed1ee47691d44c73ba3ea0635d39d50faf6adde3f64768fb85db0ecdbabdf48cb9a2bb23a3f47f56b6b99af71fd7afa37debb05d8fda56e3fa8df5adae637e9efe17ab7f46da0e5eda6ee17b65f9cd0bd6bec5e82dc8ee5bf15d8bed96e2fb39b82ecc6a2d23b5edc175aff23f47ec07e2f709d8acbdd8afcbed1fb17b95dbd6d876dbb (by decide +kernel))
    (s 98 (k 8 12 0x87d43ec5fe27296df3a7bd6afd3f6532f6e176bfbb7ecb7df31efcd745fe132f765b47ea1eaf7e53b31b8beaf6a7ca5ba9ea1ee53b1f8e7709ba7e9b7e3fb05a2f58ed23ee5a9bb29f9cdbd6e1770bd4afbe761747fcd3705d85ece6deb739d85d4dd96cd5f94da1f5f366bdadd05b50dc4ed6f677d9bfa3765be89da6ea36d6ff6fb21dca754bb2db0fc6bb8bfb5f62f35f62f1eee8fa2fba3ea3f57bf17b35dcaedafb05fadec5edeb45f6dfef9d94d47b35ca1b89dc5f66f3e7673aada936a1b97ec57e532f6e53b01f9ccf5b34ec264ffcbfdebb2ff6ad39913669d54c89a9b709d89d15b4fece698dcb6e176c3b (by decide +kernel))
    (s 68 (k 8 16 0x89ec2660fc2757f6dbd89ea975f33d691dd7fdebb2fb9bcc3b7de8cfcf735fd6f69fd8beb56e2fab7b50ebd695fba769b3eee2fec3b6bec5fd973d66ddcaf56fb67a476dbd97db6f69fafbf96f9774fb27650dbd661dc5eeb7643b7dedcfd87f09d61fcb6df3ac3997747b4fe9df5433ee5bdb5f597b47b96ea867ad17b61d9aee2b66bda7fcde82fc97647e6b9ebf17b61fcbf4fbf21adf2e67afb2e6ddc06cf7b2396b357d974c76133e760b2e6d0fad5d82fb5ed6b6dbb7aea1f4f7ed5d48da7e82d9c750f3e6e7ba8dda2dbd682fbe760b426db7715d94ec4fdab72fd9ccf9b7ddadee3f6b5d9becc766f21ecb7aa58d3677a5bea18cbb41a03f399eb6c3b96e97760be879abb05a8f691b3bea7ee63ad5f8fea6694d4d9eb739b5bdb57543ea5d89eb76dab4b6d7f70bb (by decide +kernel))
    (k 8 12 0x5fea7e82ecbfe47f67a17b47b4ce9dfd1f3d7c93a8dd4fda3e5edc5ed87687d91ea9643cb99f3713d7cfa974dfad5b48ea7fd7b70bb5fdb2e98ec069becbe91d15b94ec4ee27aa1d89ea87e8f6fbd9bdc56df3735d91faf6a7ebefd37b23b8ada875eb53f57b729b21fa3f4d7717b98ed669bfa0757fe87d3cc8dd3cd09b47daf6df3b39f48cd5f6aea0656fc56d43715d9bfa3f62f6f5b85db0edafaf9d9bfdbfc87747a132f765baf5a132f7603729887717b9ceaf7debeb9d92ebe7d6b717d5edc26e3f6b5d43ed9f5376bdb4de9cf53723ed0f2f7e1368fd43cb59eb709d47faf7e73af5b61dc2edb769db (by decide +kernel))))))
    (s 131 (k 8 13 0x213b41d85d13b76ec4fe131a6d73b0997b713d50dbcf617a7bf2fdbcf4e76fbb95ebcfe172a75db4b7d7b4e760b527e4b47ee4768dd5afb267eeacee47f31d97d2dd72ecd6e2f68bd59d53d2fe9afd1765bb91dcb76734c68fdc2edeb725d79fa4f56bebda6bab5f64cabb4fed3fe3f2cee47709b67d9c759fea5da1ca9a3fa93f5cdcaf63fecff5adaa759feb3b91dc4e8cebb7d93a5fd76dc5edf772bd5ffbb7edfaabd35fce7557ebfa5775bb62db17657ec5d95f9a6d9f72df76ec5f58b66bd8bfcae55fb17d1f6c1d67da4edf3b0598bf19d5ffbb6d436f3b6bda375ebecfd64da7f627f05b7cc93d7efc67663723d8cd1ff43dc7f647f4fb5fd25d95d19d98dd1fd73a93b4ffc4eddb6cbb (by decide +kernel))
    (s 121 (s 139 (k 7 10 0x3f758ba89d85dcb6d7b2e74bfa8f913f2fd60db0ed4f6b5d62cc5d53cc3b49e9aed27aa9d5aec66e536ed87f6c5d34d2df27dcbfd6ba93d80db0f557a77f97ea97df324ecd76c5b47db5eddbaedd35da9ea4ea87d7b42ed03a6fba7fc2f587ac5b35ebb6d3f6b7b (by decide +kernel))
    (k 8 14 0x20babdd92d09b59ed6fe57427e47705d59fa3e84ec6686ed6fddb41759f72db95db5ed43b478c7aa7b50e8be5eea9ee5772dd84cb3d2fd1dba4ec27e5359763b74fbb2ec765efcb661da2754bad5a5b6a1a2770bb5ffcded07ac3d5efd1ed27a81d35faf7e57ec3b53dc275dbac58d770dd3deaae92d97f583edbb52eb17d8346759f68bb46ec27ddbb09a33749b49dbf7603e99d52c6bf82d01f8ceca6d8374fd45f9de61dc374d7a93fa9d19b62dcb6ddbafb91bac5a0b6b5d1bec97d8b709b50db5ee33b0ba1bb0b8f7a63b9bec6761b35eea769dd3dd0b93f72db8cec3695fb0fe6f207533eb994f6bdb44ebb7d87f09d6bda86d7f72fb (by decide +kernel)))
    (s 125 (k 8 11 0x34ecb7d3babdb46ecb662ec5674da4ed13aadd40f94ecbf24fcb76e9d52ecbedabb4ff52ecbef27689d49fa9751b24fd7b0e6cbf66bb97ea6f673a87b8fdc275eb4275ebb39f8ec9bb84ebd69cfa1ee3f689b8aeb17d8bb2df46ea4ed3f69fd8bc89d85db6f53f3b6d3fa89f52cc5b97db0ed6f6eddb1fbb75f344ee1751fcc7b4fd85da275db44eebfb13f59fc2f51769bb5bdb5758bea5d61c9ff45cedb8eed6fd7ba9fb50ecaed87f47b97dafed27ac391ff37f61e9ae60ec56affa4ed1ff17b86eb1762f6c3f96ebb75436bf8f7709d94eb6ee03aed98b45ecefb2df80f8beeb76c3d8be9eeddba7bf8beb0ee5b6c3d3dd17f62fbd6cd76b7d84d198d7a7bd61dc5fd8b6b7d61cedb35ea9762f30ee03717d54fc6661eae676daa7583b49a2f701b1fda3755345fe3336f587b49a2f701b47da4ee5f6d7b (by decide +kernel))
    (s 133 (k 7 11 0x84ebd647fbd766ff2fb98ec77673b31b5ed9df56b71fb53fa47687ec3d9bdcbfe3ba87d8eea6ed13739d8eca7b8fdadee73abdd39dc27eaba73f59cfdd35da47567e8bdb1dce7567e73bc3dbd6d4fe91d53f9ae6dc91d8ef9cf69f669d43daced6f6b7d6dea9ee5f777d6dd2ff7afc67613e8fd46fcd7d0330ee6bb2f8d7f35da7f9af4e775bb7ada9ee33b35d96d01a1374fda1fd3f47b4d6e5b3d6d676a7db1fcb7e0baa5da1fcb69cc6bb8edba74d7f43f5eed0697d9af6c7f2db7adc7ee2f6cfb (by decide +kernel))
    (s 137 (k 7 12 0x97ac9d35c93b6aead751b64fd62d9eed6bab5d8bda37d5348edf3afd993a93f54db175f3e8bbaffb174f7f31f3debe6e4754edf3a4996bb39d7cfb16cbf717b55dbe7673ec9d59c479570fed8baed97f705d82ecb6df3ac1b1bed46d8baabb49e9aedf3b21993ab3a47693d55d8fed8babfbc0dbb75673175fbaedb45db175276abdc7fd4fcf7ad5d49daaf5db75fb3bd8bed6f71ff (by decide +kernel))
    (k 8 12 0x2075875be46eb0fd5b3f75530fed03b299fbaa9a2b68fb49dc27673b1db43ea364eda375276a9d9cec9691faa61fdd7ee13aa9f54eae7d6b13ee876c1d49fc66e3f70dda8ecdf68771db82ec262fdc7fd13eb7b95ebd7d3718f5afb67b24c8dd49c5fb7aeb5e61d29abf68fb5eec276536ed96ba93f46eca67ada26e3bb0997bf0dd96db5f61b23e7adc56e5f709d5bfaa659ee0f71f48ef03719a13b43f8afc1771ff6fa4769bb8fda9ed83a93f8fec06e57ac1d49dd1763f705ba3ec67e4b35f63ff19d48cbdb80dcaf65b416e3b6bdd92c95d4cfaf65aeadeb9fb5fc7f72dd64ec96d036fdb9aea3765750fd6bf25b4aeba7d1ba89b5bdc16deb6bddbafcd7dd3f1dd5afce6c7fab7d40dcbee136cfb (by decide +kernel)))))))))
    (s 39 (s 119 (s 137 (k 8 12 0x27755b24754ba7bb43dd1f60fa91b85fcb7673f0bfa3cd5f9cecb7d7b717b52ea27d57a9db48fb9ed7f70bd5eed1ed0fe6fd73f94f57bb47b48ec2ed0f69db34eaf74d3216d43a6ff46d9df5cba6bb40dc5f5eb48f60b76fb7aeca7e0b16f523a6bb91de2ed4f6c3b3bea27e7342fd37aa7b85ec2f673643b52ec2fe17ac5b53d09b85eb5754f70bd9cdb9f68f68bb5bdbe75f3ae7b91cc5d94f9ef6b76d9d55eb0e5bcc5b35da2764729ee2f72bda6ec5682d29b7ced96d6fad9b3bec9760be4bd45da9edcf747b8beb5750f6c5d82fbe655da7754f41756b739d5cdb9ee3f6d7b (by decide +kernel))
    (s 133 (s 65 (k 6 9 0x87d5efd5768f08ed7fa77b53eb0759f6bf9376b5d52ea9e5edd2762ff8399f6a5d9ceaf6d7f709b39e96e52ec56e0fea5d8afcdecbfa4794f45ee13a9d96b36ed4bb2997bb29d6adc5ed7f6f5b (by decide +kernel))
    (s 72 (k 7 13 0x17ba9dd50fd276334bfe734b6d7bb2fd45c9da9374fb61dd676872df57f2e683db17673743d83d3988772dd62fd3e44d55a47ac3a8f72dd6afce6d176dbd55eafed43aa798769db98dadf6872e757f1cf4a726e91fcbf60fa53b8bdadeec76a5d5ffae694ede7d532dec87729d62fa9e5bfb96daba9bd67f97ee73b29f5efa86d3b743d94faffe2ba4b8bba87b4dd2df4deb9765368db5bda2edeb729d8bccfda3ed0f6c76b7b2eed268ced26a1d65b61dcbed8bb31d7ccbdb9cdc5f63f417dd3709b (by decide +kernel))
    (k 7 13 0x39f673a99d52d1598b2d667db1765fb63a2f72fd35fa9e4cfc56d8bb29b5bdbd6d6bacff46ec5fe3339f6536b7b84dadf54f29f4ef749d96dcbf54fb2ff94da1f6476b7d94fcd6a1fc5edeb6c3b5eec8f57bf4ff61dd67693307d1bac18b3ac1f83c9dbc0dc1f53bf4daa3735f97ed0f60f77df43ec1fd176a7d43ca7d61db9eb3dc8ee5bb63d9cdc7ed4fac3f97ecb6cbfa9db2fea2eacd97f53bebfd45dd3ee536f5b52ebd647ea2ea1da97587ea7d67dcbed6bac3d94fa36d9fb7d99fa4bb5edce6e13701b (by decide +kernel))))
    (s 125 (k 6 9 0x52766f4668fc9dd8cfcbee53b47d95dcbe97ec7edb76b7d96ed1fd87f2bb8fd15f97ec66df367bd4eead66dd9af5f3317d6f69dd5efae6d23a5dd3bfa3756f76fb62fa8766bb15fa7da76d87717b (by decide +kernel))
    (s 145 (k 7 11 0xcfd83ca7d82fa6ed7bab5907a5fac7ecff72eaded57705d5aeb3fe03abdb83db2edeb72dd5ad15d80fc7f60b69dd28db06dabaf9a93b59a534b7e0b6c5d67d05f5bdb57603eb5b55db5edebb1993ba91f5eeab6e2f715d4eec5fd8b6f9b53ea67debf4797bae7fa7dd3f57becba33735da7cbdf9ceb969afc5692ce7b60ea767adc5ee03717d3bed6fe2fb2dd6bd9aed8b717d67da1f5afaad91baa9f34c73d4cd8f6ce34b6d8329ee0b6c3b (by decide +kernel))
    (k 8 13 0x26baa7f4eec5ee0ba8dd5fd17b53ebe667e8c769f316e2f669b96dc5f61341684ec57503b17b7cda76e8fb15f43fa1f62f6c5b84e9cf4d7416d4f6a1b67ec5765fed7b94ec1653da7751fa6bbbdeb3ed03acfd9ada9ee2f6f5b43ec27d6ba87d84fb3fe6f707a576cbbbbed1e5aeb3ed0ff15d4efb3e6bdc2756beb994f701d4efb6673ed37cefaf59cf1f6e0340754b1be84eaf65cc418ef69db6cc43b5cebd765b3d753b6bdd84dc56d4f6a1d5bea37d1bac1f82dcb6d23ab5907a9d97b6f5b82eade97ead6e33b0197b709b67dc5edd3b2fd60fc06e8bf05d7ad9c764b4e6a3fce762f69bd6bd2fb84dbe75abec1d6bfab692de0ee03af5f8bec26e13a7790fa8ba132d6e0bab9b6bdd0ee3f6dbb (by decide +kernel))))))
    (s 115 (s 133 (s 137 (k 8 11 0x4a75dbad988368dd79eb66d536a7d9bfaded0fa99d94d23f8eecc6dab723db8fb9765bf0dab76c18c7a3df60c41b9cdd6f50f2aee3f66bd5ceaaece7b5f93bf5fd43c89b4eea263ddcef4fbe69d52f9f646d927677246cfba7dd1fd9a644d9aed6769fb60ea9fe87b0d92bab5a636b9b9dea7e4ecd5d96fd37613677913689d1ced46d276a5b4ee98f543e93b2deb57d1769dd9dfb57517659b6aea4fd4ba9da776f3b37ec264eeceed1727ecfb6b7d3bfc7f56f24ec872275eba93b84da8753b6bdd83fc57513b31b6ada2ed236bfb (by decide +kernel))
    (s 92 (k 6 10 0x2ff55329758341e47dcb6a1ed6f5673cecd7b3194bf4ddadcb3f72dd376b7276e1b705d35cf5b8edd3f68741e90dcef6c7b5bb98d39f98ea1f51f1ee9ddacfe0f71fb (by decide +kernel))
    (k 8 13 0xc9d8fcb7d45cf3993136e3fa8b983256d7fb07d8ffbce35dcdf66353f6436d5da4ece6e3f6b3b9ddaf755739753b437ce3f0196770dda8ed37677701b5fdcc767353fe73b3197ff63b9dd1fb9bed0f53b68fd59f9c7d4f436dabb39a3f6b3d5feb56e03691b9beb074e323fd4f50ec97aa7f9cec36e3fb01b59da1ee3b691d4ef9df4df08ee3fa6bf94ec1f63ff01b59dceed4fb1ff67c73b29eace43daaf51fe378d7b01d59dceee77a73b72ead7d8321ec5f687d80fa1f63bb4ff53dacfe47695d80c91d5ffa474c7e8fbbbda1ea1d92ee73b1ff25faffe3fa53b4aea465ffc0752b23ee87763b7adadf66bb2997feb7a73246e73ac9b4fed0f62f6f3d59fcdfd23abffa1dc76e9fb23b74dd6f66f2ffd67b37f67da9763bebff35fd0ea7dc06e5bb31a63b6bb8eeba6d67b318a7b23badd39b5feaf659d1dd50dd0ee3f709b (by decide +kernel))))
    (s 91 (k 6 11 0x5aec8683f9af54f32760fa89b6cc91daffa275db6d7d48c8bf6cdd1ed4f2476f74a7cf7e8b9276bfb3dea2eadca5d35da4762b24ee8faa5d44fa2eebfb4f877e738d76edb4fdc4ee1bb07d6cdbcf54f74ff6bec57e5f723b (by decide +kernel))
    (s 70 (k 8 13 0x407567b5fb9cec7764b6e9d92ca7d43c63bb9dd46d1faf9d8efa1ee0ba87f6bdd0ed4fb1fd47dc5edb7ed7d8ed51f7aec76a1dc7fe4bacffa7d51d43ed0ee3f709b92ebb7e9ff25d8fdc36ddbaa5da8fd0e8fdc074e335fcd3a73b35fa1f5176cfb83dc9761be87d80dc7fe87a87f6bdc7f68fe9df47dbd75af3d75af436e9fa91d6bc87a3f709b53db6ecd7b25d35fd0ee03e8ff8bec97ca3b0dba1eb3e84da9ed87723b86ead7603aa7a13701d86dd3ed4fb25d45cd7b97db5f54f45ee77b3bd80cb3b72ead764b6cff84dcd760b36667cd7b83dbcee4bb438f7ec1d44facecd3a71897e638d7f5fd92fa2ed67ea7b76ea1f54f751d3ded0ee3f6a5d53cc3b37dc7f55309f4d7eabb8fe96ea7ec7e35dc7f53ba6bbafdaced3f713b (by decide +kernel))
    (s 84 (k 7 12 0x1d3b1dda1dd0f6036b3d44fb5754f709b9de9f639d09f49eae6d97693d47fad751329edb7f17b67ec1ee1bb1df45ec86e5fe93d80fd6fe2f6f3b60eb5fe2bac3b53ea4e7adb5f6874bfe87b1fb65eb0f55b16ec8f72dd45c65b8eda4f63fac9f53dd6f66347e67dc26d4fac3f59c93d65dc36d13a8bd67da9e59fb2e83dc8ee3fa8ba3fa43b65ec7fd3f24ed57a7bd59fb57d0f6a5d5fd9c74fb27ed13699d24fd47e53b1f8d3b51b61ea86d9768b94f713b (by decide +kernel))
    (k 8 12 0xa7d6deb07603ebff79dc5ed9faf3f83da1f65feb3d59e9aed0fa8ff53dd3fd0fb15a5f6cfa136cbd5efa9f69feb3b7adc8ed9fb5ba3bf01f86ccfd8aea9fdb76c1d4ee9ae84dd6fe03ef3b8bdc9764335f53bf2199f6f3f83db0f54f33f5af75bf97fbcf6b7e6b9afeb3d35fc26de7ac3d59d25b53ecbee1b74fb5eebb65eeb3ed9fa87d65da06e0f723b7ceae684ca7d92ebd76135a6ed3b25f7cc87b4ee9275f3226cefef9d43db5ee3f6dbb35ea9e6ced6fd4f2feeb7b17fa8fd6f5333b753b296e4b689d3be9be4edbe6e3f713b76ec0635fb0f63b29ecd7b01f47dd3fdafaadd43dad762fea5b4ccf5d8ecbdb8fdc9761bf09987ebdd6ddcbed9f48ee87671b (by decide +kernel))))))
    (s 131 (s 101 (k 5 6 0x8cebb7523aedf91da9ed0fb09a0bb3bb49ebb7e27f23b4fd9c75fb48fd93af9a136cfb (by decide +kernel))
    (s 107 (k 8 15 0xa4e9c7e4b33fcd3ad98d7f47d46f9afe5ba6bf9dfe1ed9f719d39f93764b40643dc676871c6d5347ee4773bda3fadfe77a69f80ed6e42da7ee276c5d4ecf990fb19d97f9af48745ecf76bfd43c6bd5bdceeddb6fbb5be9afcf7b23da7fd474d369fb4feaded93a43badda9757fec9d97dd1ed93b05a03751d82d25d8bcbff5bd5bb34eaffe8f6edb95ec0765f16fe476cfb5bec17e0bb01b42ea2e5feade96dbb6e936edd5ffa7766bb25f34ec66ddb6cfb9ddbb7633aedf5aeab676d25b45db1764be9db52eace46eb165bdcb6db36f3b (by decide +kernel))
    (k 8 13 0x1cbaedf8fed1fdf3f0ba636c9d76fceed93b17f7adc26adea9e8cec2ecd7aa7a5bb3bd76dcb7517366e33b31a1774fb37db675db4b7627f4fa1769fb8beaf7e13f13a27addf85da9760370bd40fcb7d27b0ba5bf25d9ddc674f7f0b97ba69873731b52da4f5736edb5fdbceddbaa9d8ffd27d1baedf92dc8ee5fb49d8cd25aa3719d59ea36e47eedb79dc7f62bad9b85dd7756f507d3f4675cbe87d76da36e5bb4dd98d67f72ed46a4d9af6cbf35b8cda37567e8bf92dbcee2bad9d8cdaf75e73074e766d8d76d9d8cfacee1773bb34ed97ce7a73d2ddbf767771fa83723f9ae9af5cbf2db52ea47d4bae5b96eb26e2b739db1f87fd83ab38e771fb5be9af4bfa83b64ecc635fd9eec7687a4770bb7add975935374d3ea5ba3ea97dd3723f44ec8fd4bb49ba2ed474d3723f8cd3bb9deadf5cbea5f5ed23b74dbcee136cfb (by decide +kernel))))
    (s 121 (s 139 (k 7 12 0x48f627b0bf2ffa3e7ce9aed4f30edfbaed98bb09b84e9afcef6a7d76d4fd47fc8f69fe698d7e9fb92ed6fcd7ea7a5f6c5b96dad765fec5d96da7f4d7a8fa9f689d52cf9a5f69db6cdb5ee27ac1d91d0bd7dd23d53d97ee9f689d96f9afcd7b13b7cea267dda7ed6f66bd8efc2689c9dd8eecdfe6b426d7b6a5da7fc2660d49b85ec275f7a6bfb0dc9644fd6ee17afbd8ec93d53c81a27709913693d85d13f6bec4ea8dc963ddd36c7fad7da3dc4f6a3eb79036c1b94ebe6e5b6bfb (by decide +kernel))
    (k 8 12 0x109d59fb5750ff09f95dcb760bf09a4bb09f6cd2bb91ea3ee4bb19f9dcbfb8ced6f5db4b6e33ad9b62e9af4d377fd5be8becb772df96ec17db375bf47d23ba7db5ecd3b2bdadda7fd1f427613ad9d9dfaf7613719b2fea1e2feceee3b6b3b84ecef57bb09b8cdb6750ff1db41dad75b3f1df9aec6696fc26e576cfba3ea4e53ccfd53d49a576a7d44ea0fe77eb3da7da77693af9873ed5b89d9dee176bfb9bda2f6132a758b4276b7677b7eec07d5b4674d7f01f52fb0ecf7aa7a03ec1b92eb2764b426ef7b23f86dc3754bec1a336c5b96d9a753fb4df35dc07ddb4eed53aa5f5cd23d9afad6d17ac5d96dc16e3bb31d7edbee8cdb66d0fb2bd43fc26d8729fe5bac5d96fb667edc67db3b25d96dc16e33b2df84db5ed9f72fb (by decide +kernel)))
    (s 125 (k 8 13 0x17f5f330639ec4e49fd1fcb3a6bd4fea4ed43a43b96db575cb6b9d76fb26adc89b8eea77dcba9d993ee9b8eec07dab715b89ec7753bf2da736f9b4febb7e27af59ab6c1b8bdafed3fadb923a91d44db0f527693d48c89d76fae6c776bfb8bfa2f523eedf35eb774cb28694da474eff6f9db6c598772fb5bdbb765feb7f3bea3e61db275873b756f72ff3dd9ef57fe8fa2fe7bd3deb0eddbab7b97dcdf533b09d94dcbec5f75bb9dea17db330f5b32df6776c3d95d9cf4f71ef487717b5fda3750fa8dd5ccdbb44db0f5b368fb50ec77df3b73f50cd9a3372fba3dcef68fe8fd7cfade6aeaffcf772dd7ec69f76ea766cda7ee2f6d9d9dd6bd62fadeddbab7f64edbecf76d9d98fb0661dcbecd76d7b (by decide +kernel))
    (s 133 (k 8 12 0x173b2fd8adacf51f2cf647b09d59dce6d0f723d4ddc7ed4fe9bd3bea9e97dadee87a87fb1c87d91fd876c3b87b91fd8eecf77bd84eacee3bb23fb3d9ced4fea7d97dc074d7ac3b74ecd75d3f1994f75bb8ce9cf57b6d9a3bf29d4eecd65fdbd6e8773bd39c6bf4dc37903a73f53dc7ee2f71dd5bfb576635bf63f357dfb476d0f669d7eec77db36e9d34fadf633731b9dda474e729fe77b39d84da87677476d67673d23eceee3bb1dd98fb668cda1ed07717d62ebd7e13b31a3f719a93687d38eadee3ba47b72eadfce7715b6cec5e97da6ef076b7d6ec8397f3d7e2fa739373676cfe83f53c23f8fc87b8edd0ee6f6cfb (by decide +kernel))
    (s 137 (k 7 11 0x43d76d37913b3bb34fc5f53bb47b42d8ef4f7f379f3b2bd76fbf6ddbb65b4eeaafd6f3e7517ec3b6cdbe753f2de45f9ee45ea1617dceee8f6bfb62eaff58b3b6d83afdf62cd5b8bfb074bfa4bb62ebe7cf76f9d54cc9d44eb07dab6fdb9ddb175dbf39d64dc8ed0f6f9d44eaa6df3a85f8eece67cfc5ed13ad5d28ee067cda76cb7f3bb7ed9a74b7a7bf8bd9cf45fb25f9cc5bf3ddc8ed8b69fb8bed0fe63af9993a8dd45fd1ec5f6fdb76ea2fd3bb25f9cc69a4767bd8bdb16d5771fb (by decide +kernel))
    (k 7 10 0x11ba9d96bac3ab7e77f97f90eeb7ab9a13e8dd46ec36d83689f4dead751b21ed3b71fb97e90fd6f709d47d1fd5cea76e1356ee3baf5a3f43765b701d8eebd6a8dc964edcaf63f23f65f709b8adb0f587b2db50ec967afa76e57b4f97bb1fb84dc8ed4f6bdd6beb06debae9d7afa9ed6faf5f4ddad75832de6bdbf6e87b1df6bce9d6bfadfe5b69bd50ea37daf6c1b82dd276333d754f56ed7ba9bf53d1fb50ecd7d83f39d5adcaee136cfb (by decide +kernel)))))))))
    (s 183 (s 27 (s 114 (k 8 14 0xedd6aec06d3fa8df82dae762f2274f757ea6eb5654d9df54f1af4df6bf9376a7d59f9be5fd43b89dc7f597ab9da8fc96e5f26763ff43b86dae754ba77f35fc7fd676c3a03723b73dc5f653ec3faceb0fe47f01b65eb9f597ea5d80cc3b44dcaf64733ed87b13f53dc16ddf6edd8feb3e73fc8edcfb23f9aeb3fe47ef5b65dc175933b689dc1ed8bb13fa4cf596f1ef63bb3b8f7e3fb82ea1ed3ba6fba3ea27d3f687d4fcabb5bce7b9decdfd87f1d8d7ab7d35f97fd0f3becd7a8fb5bea6ecd7ab3b7adb3ee176edd61eb16dcfb2bd67dc16d67ae7f89fb9f59f4dee17713d83dbced8bb3b8bfa93b4ff9df617f17987eefb5fd2fd5ffa4fe5fa9fb5feb56ddbb2fd8edce7603ac5a5f717b61db5edebac398bed7d61d3dd42f9ee2fda4ed6f6fbb (by decide +kernel))
    (s 78 (s 107 (k 7 12 0x60767745fd87ef9d4febbe8fda3f62f6dbba6ea97603f19b2fea7eb8d0db7cec37e57693d2dfcaf4d7ef9d49da7e2fd96f5f3e8fb8bdb1751b23751f707b79da4f4ef3e74e3e8d927e8fb97e9ae3dfcbf633ab9b61c93b2fd94743751fd73b19f97fcde46ec5763b73ba2f693b4fdbeed27a5fd61fbbedcfabfb7cebce7ce896e77b15f7cec5e2dfc7ee333be7ceb16cb367dd49fa4f6336efa5368d93f713b (by decide +kernel))
    (k 8 12 0xfbd53cf3d5fdc2f5e732e83da6f51f3ce6cec77deb53fe2ff19d59facf62f687a6f70bb91ea37647f0b923ef5b83db3ee17adbf8aeb6fd7f45761726edf3adb973731b6dec5f5ab6bfd83c8bd2fd39b85dbd6e2729f627ef9d56ea06d0ff0bb7eea1f627725d47fc07deb717b61dbbee1bb01d86d23b8bcf5d83dc1f62f27f647701d91fc1e8eeaffe27743b38dacf4df47f54f66fd59fa96cdfac3b97ea9fd0f68db7cea9659ec06e2b32e43e9be6dfc5ee3fb2fd8efc36e87b2ff5cec76a1d1fb80dc8ed0faa78b7ac38df681d31fc7f4df6bfb89da6ee0fac394fa87a47f01f7adc1f5f344eddf69fd5fe96fcdf71dd2de9bfd376bfd5cda1e37ec7f57f6b9f7ac1dba8dacf5374dfe3f247503a7db5ffc4ecd7a59f9cec1e80daff567246deb68bb37ec4e35cbff20e89eb8fbb659dceee176e7b (by decide +kernel)))
    (s 60 (s 186 (k 8 12 0x54756f457d6faf9b6dfb6752726f567af5b6bccfb6dfc5edafb05f7cd199b7b1fb80ec569ceb3edb745eddf6d7d8bfb3fd9741ed9fb1ddadfbe66bdbf7603ecfd7ccd7f8cdb5f61b72fba9ecae56ec97e332e6e0f6b7d4fea3758be8fb6bdbe751fec3b8bdbcee3badbd86d2fb5bf90f62ba93b7cec67e3b3cedaf6d7d76fbce83dadf5eb2df53f30ed5baefd76d1596f6d7b8bdbeed93acfd8cdc7e5beafe5feace73dc5f66f33ed9fb1fd80cd5f73da6ed67ae7f5eecdfd9f687b8edbbf63f2f7d934c7e3fa89d59ce7b8edae6db7aef927a899cf6c9d8afaf756745ed9f6f5b67ebbe8eccfd7dcf5d77dc5ed8770bb7dea9e79ec1fd7f677d59facf63fe6fb59ea27d2727ecdfa9bf54cd9d98d0bb5fdb9eebfae797fea9d46c89f5cea4ed3f6d7b2eea9f5036d7d5eeb9e61dd1eddf713b (by decide +kernel))
    (s 168 (s 138 (k 6 9 0x39f5cfa87f89dbb7663ecfd6dcd5d73dc76d376c9d20edb6ddfb0bf7dd31b8beb9e8edb0ee0faedf34fb6f5936b9b6deaf75cf6c9f7adcef62fec3f6dc81d3dcc3d3dc6bb49d17f7dda7f60beaba276d7b (by decide +kernel))
    (k 8 13 0xf3d73cbfd46ec17dcfecbf43dc4ee4bac5a63eb7d7deb56e3b69bb85ed6762f6efd89dc4f62fee7a3b6c3b53ea67d1bf05f89ec9751b67d9db6ad9f7b059ab68dd25f9f748b74dd64d07f67c69b62db5ed7ba65f5eea56d7368dd6ac8dda0da37567f1dd67d9a6d2ba81b83ec2e59fa37e0facf92b6c59936f5b85eb9f597ebfa276b7d22e906e0bb13f7dd31b22e9f6d7faedd86cb7b79eb16cd36d7b82ec5fdf3aefd82dc4eddfb23f89d0bb61dc2f69baf3a1b6bdf5cda37587b05b8beb56d8bacf9134f749b65d99fab3f46db26deb685b61eadf60f2fedf7eb7d9beafede7717d6ddbd75e753f66f45fe1770799f6b9d61cf5a273bed9fb17f6dfbe7633e9fd47d17b8eecaede774dd83d17fa6ebcedf76c3d77fafe44ea4e4fdc4edaf6fdb (by decide +kernel)))
    (s 195 (s 126 (k 6 10 0x2df663ab7f83cbfb7dfadf66fabfb79dc5f5b771dd79fcdf61770799f6b9d8bebd6e03acfa2fec3b89cefb67ec5fdb7f2bd79dc5f4f7537e6341e7ddbe75dfebfa276d7b (by decide +kernel))
    (s 66 (k 7 10 0x193b0bf73eb2fd37abfb89db3f62fedbf95ea3f62f6f3b3dea4e89daff5dbab7b7ddb5edf3b13a2fb13a27b31b34d05bace907cd33bf66370bb61dbcf5b3ea7d9bdaf7e03ac9b5cda0f62fb059af6bfd62ccff54eafe5cce7b5feb56e03689d62d1fd85d3d89b6c5d2edb3f553236d936f5b (by decide +kernel))
    (s 162 (k 6 9 0x19fb43d8ffc7f62f6e7b67ec8fe3f417ddf719d91ec16d8bb0db6bec37df345ede766fd5fce7f5feb5ee0baf99df713b6dec5fddfebf9f3a93f3dcd7b76eadedf76bfd5fe9f6d7bb39d91fb3ee03ae7b7adadf63fabdb73eade76dae6df7af39af707b (by decide +kernel))
    (s 150 (k 7 12 0x85eb6757bf37d85fafed6f42f57beb790f6e7d6ac9bb8edacf4dfeef9cff37d83d0bf5fdc4ecfbaedf5ec65f5eec975db695b5bebbfd6fae7b82dae6df7b17f89d43d9afc4f5f7356d13aeff67cc5b85db9f657b31f89cefb82db0edb7ac39dff01d59c899cf717d83d1dd8bd0bb67dbd6e3fadbf83e9afebff17d83d19b79dbcf5dbb17b7ddaff6276d7b (by decide +kernel))
    (k 8 11 0x10bd5ffaf68beadedcfac5d6acbfb49eaffcfb713b85eadf63b6e7d89da6ee4ba95993ab7a0b6edd67cd5b55ebee25eafe67cf3b62db5ed97b3b9abf0bd9afcf662dc4f66ff4dd8bdc16d87725d5eecc760f256e0b6b9b35e9be29e97e46da3767337759f356eb366fd47ea9e67c8db64da375bb33e40daaf5cfa6ff59da9f51bec58bf66fd67d9a6deb651d6ed43d64fa26de7ae797ff0bb9dec9661eb262fdc8f5cfb43993689b80dc4f4bfb25a03723d73fb6e8fda9edcfae7d85db5f617abfb8fdc1f57fb1fb49dc7f4bf29eddb6f3d7aec8fd87eefb98ec1e7ccd7b62dc6760bb0ba0f48ed6faf9a7745ed9f625b (by decide +kernel))))))
    (s 150 (k 8 13 0x1f7ab7d4afc5662d0bb5bec2e5febeed7fb37f8bcf3b85ec7fe0339ed9fb17d5bcf3b59ec0673da1ed9fb0bf85eb9edf726ee3b66fd4fcb3f73fd0f5cfecbb79eaf75cf707d76eb9ecfb6d5d73fa6ed7f713b85ec1e67fa1f4df26759f6e7b59fc2f59fec5b67ec2fe17ae7b5fdbd6d7faedf7dfc5f5b76a7d5efbbed93ac9db6d3597fa9f8c7e6f83b767b82ec7685faded93aeda4b6e7b5cdcbf63bb1dd9bfc2ed9f715d95fc8e89cadda6d43a7342eddf6efd89fb9ed13a93d8ada375b36add77fb16ddfacfb8bdb0ee2fac3f77ec7fe0bacff8bdb6eddfb1dd5fda2762ba93b4fdc4ed07ab7987aa7d64daa65bd5fb59ebe6a6ccf9fb6bfd5bd19ba6ee1760f6cf98b6f3b28ecefcf7ab7d35da4e8bdadf58b3cedf76d7b (by decide +kernel))
    (s 177 (s 138 (k 6 10 0x217acff6bd37d6bccff8bfb6ee2fb3599744e8beb6ed87b13a83af5b91daf7663f0bb77dcc769348f5d34f7683356ec370bd67ebbe91dd36e17b07bafecd697db9ef07b4d93fab78c76b7d83cbdb9dd4dda4ed869bdc1f6c34aee2f6fbb (by decide +kernel))
    (s 126 (k 6 9 0x247b0bd67da7f627ed7b5becdf5af3d667dc2e6ddaff62fad7b9dec5fe3f2dedf76b7d5fccfa4bb17f67e9efe6f719d97db5ede76d5d91fb1760f2266deb3ee2f6c5d67d05b6ceb3e89eb16df36efb (by decide +kernel))
    (k 8 13 0x1dfac5d6adc8f5cfb0bb98ed1fe83586dd370bda3fc8f6273bee6bb17ba6da2760bef99dff25b8feb9f6276e7d85dd0edcfb35d8bdc6766b4dede7725d3ecb7d82fc965cdcaf5af6bdd98eb26deb707b85ecd7e834d76ff3cee47b3df74ecc6edbb31d85dc76ec3755d86d31f83dc5f66bf13d98db9f5df41e91dd36e6baa1f5bd43b55ec4fdaff1fd62fc0677db17527ed7d50dbcee4b625b67ec5f66bb0df91db9ee03b23d67fc16ddf70dd91cb3d6bd17b79dd7f68739fd7fa9f9af6d7d5fcefb89dbcf5afeefa3f3e7673f4da2f6fbb5feb3f5cf3d6e3fabdf76cb9b97ebcfdaf707ba2dadf617f1fd73eb2ee63b0bf5fdc4edabab3f76eafede7aa7d3ddb16df7ab7b6bdc5f6631a682fbbf64745e85db0ee1baa7d9bdaf7d736cfd41cdbd61cd7b62eaff5336bfd40dc06dcfb3df37e97e46db26deb685b (by decide +kernel))))
    (k 7 10 0x82eb9f60baa7b67d3db4aea26dcfa899cfaa7b7aeb3ee036a7d32fb5676db5757b28757b3b6d27abda0baf5b46d97677ec362ec69b62db9f597ebfa27f07d79fc675f7693d4fd13b6bdbbf643f0bf34ec16d876d9d5efb265cda37683f05a03ad5b46eb26deb685ba3ecbf5b7e6fd4dfc4ed53ab7a476e7b91eb0f627f05b89ebe6ddf6efd67ce9da6ce7b85dadf5af3eedcfb13d82db5f6273b6e0f715b (by decide +kernel)))))))
    (s 69 (s 131 (k 6 10 0xe7d46ed0e85fb3eddfacb973687d2cfa465eea47e031a6ddfacfd65dc16e47ab7f77f9af62b33ee1771fd67ead7567406e476e7b7adbbf5cfb0bf5fdc4edf7ac5d67c5ff2cea3ede76d7b (by decide +kernel))
    (k 8 13 0x46ea4fdabb3bf4ffcded93af9da9c9fb8fdc7f63ba9bf9bfb3ee176e9d44eb6e97dadfe2bb13a6fb2fa77689d8cecbfd27651b6bdbeee0baa7f9bfb3fd1fb13a9f3174f7ab992769ff23fcdee9bb1dd82da9759f1ef69bef99f7719b62ea4fd3f5c686dcbedaf6f3b6bea9fe2baa7f49cdbf8fdc7763ff4fd8afc776a3f1fb80dd4754fb35f97dc074d7e938df69fa1b723b43e9be4fd5f93fabf953677d31eafee03ab3f35f9bed37713b5eebd65ac77f5bce98d7ab3d74d1fb37da7e52ea1e43ea6ed9f695db1ec5698c9bb7ac89d44ece6e276bfb85db9edb7b2dd61fb5fe2bef9f43ecde61fc16e576c3d80fadf54f2e768f705b91da9f5b7f1fba1eba69ccb9d4fda6f507731fa1ece64fd31f9bed26d87691da1ec8e6adc7f6736f5b85db9f5afe9fd73fafee17a87d62db0ee276efb (by decide +kernel)))
    (s 150 (s 24 (s 48 (k 8 12 0x4feaf757f6bdd73fc1f5976bdd8eda1ed5bae7f76ebe698dc764ddacf51be95d34ea0ed6f66bd46fb26deb6b7d46eacfd7f286e27abff4adbef60faf3b62db275672b6daf6f3d44cc9d67eb67cd32f6d1b71dd79fb5e50db2755b6c3b76e9c7cf7a9598bac5d9dd9f6db3665d59f9f7d6fa7bf94da26d1fa4bf95e9ee6bd8ef53f669b38ec1f6576e7d3ddaf664dc2f57fb0bf49dce764b366d3fad79db6f9b52dbb753fad9f53cbdf76c5fb4aeadecfbab7d4ad946d0babdd4adc2f5df22756f6a5b34dc2f54bf0bd80c85b64da17663a89b85d25d52fbb6df36b9b (by decide +kernel))
    (s 36 (k 7 12 0x1774fbaa5b2fe9764cdc8f66b2de83eaf7d93406cd7687d42eaa756f256d736add7dfb9e61dab75f3f1fd76d07b3dcd7b6bec2f57f6a5b49da4f587a6fb7aeb0e6bc6bb6beb0e3dda174dfe658d321edafa9b967f0bd5fd9f6d9f68fd4ac77f37eb27ca335f4d3685b77eb5e41db5f5e7b0b99f67db62dc7f647af3a1b723d89dbd757341ed4f6f9d6ee9f64ac99b4aeb1662e9f6cbfe39d62e916ccb6edb32e9de35cd5b5fe9c66beadfcf765ff31cfbd6ceb9e3dd996d4b689b (by decide +kernel))
    (k 8 14 0x143aa59331a74e3256d7bac593facf98771dd6bcf396f68db5feae626f9ae6beb3e5fc93b3edb0f57331646ea5662d35b4aea4ecfba959db6b3d61ca5b44dc1760bad5ab36c3da0dd8758bb4db6ac69b46e9c664da7f62fe7dd44cabbb3dcc763b47f60bacfb3eebb6eb36fbd82d29b50dbbf59fb17f6bdb2e4ceba6e17b17d7ddcbed93acfa0f65fb8beb3fe27b4df98cd7b44ec0759f6e7b9ddb3f60ff01d61fbbed87ad79e7725b3deb6754f20ed4fa8df52c87b5bdaa6dafac9f52eade64ca5d64d01b89e97f49b69b9db6efd5bfafe79eb0ee17689b73eae7e2736f5af741d5ecbfd26daff51370bb61eca6d4bac39af3b6d2771fd91ebbed73b07b49ebb673fbbf647713b61ebced4f6c3d79cc3d77dd376633cf60f6d7b62dbcf5dfb23b95ebcf643723a0f6d7d82fb6fd8745ee63af598742ed9f685b (by decide +kernel))))
    (s 33 (s 48 (k 8 13 0x83eacf5dfa859371ded7f39ed4bad7b83ebee73cb7d7ceafed733bede7ad7f77ca5d73dc06dcfab3f5fcb7a3f6f3d7aeb0e5fcefb55eade5fce7b85da26e6ba71f83ec66d6f3ef62730f56f2f68bdca6db7ae7a176d7d5beab74df6bf9cf71fb49dc7f5b7ef38efab7a3fe71d85c77f37db9ed27a5ff6bdbcf617ab3f65d139cf6b7d6bda7ede7ac3a632feddb6bfd61ebcedebab7f4fec5fd876efb7aeb0fe2fe59d83cf3b6bdb16e03b23f6dfbbfd1bab7a47b2fb1ffafe91ec8f6276efb73dcbf587ed79e76a7b90ec17d4bb23b77fc77603f23d95d05b79dc8f5cf4175b7717b6bec1ee87abfd98eacee6f707a176cfb (by decide +kernel))
    (s 36 (k 7 12 0x41f5af19757f1c76171bedcf6cbd6bc87d47c9f96769fd6bfb9e6ae977dbb3bed876fbd97ebefddb64dd9cebd6ddff0bb85ebee8fdadedabae7d85fa96d6fb43a173b6d7f689b38eb5fd5bacbf37fa7e73da7f63f2ded6fb0bd98db0e5fda4edcfaf3d73c85f4acc3d5ec65b80dab757fabdb73fcf75e770db73ec1ed4f6bfd89ebee6bdc5f587f0dd44fd3683cd7b79dcd764730fcd3a4df5bdbbed8b721d82fc8e77fc7760b3cee47adb9f345ed97ad7a0f707d3dea6fd674dee176cfb (by decide +kernel))
    (s 66 (k 7 12 0x35f573acbf37fafe73da3f4c7a9fb5ccefd3bfa3e77ea7ed876e7d6bea7ee17ac3b5fdbcf5dfb17f8afc7e7dd97f5e7a6bb3dd0bb5bda26cfba6ff65fb9fd87ab99af65fd38c7b9afeb7b85ecc7d872fed27701d91fb6fddff13d8ffc8f6273bed7f39ee57ac3f79da9ed6fac3d79da7f647ec3f5bcefb61ec5fe9bb079e76d7b62dbbf5e7b23a0b6efd61fc175b7717b6bec1ee63ac396fb019933d6e176cfb (by decide +kernel))
    (k 8 13 0x20fad78dfabf9cf669d32cd5f55e9f6d73b0bd77faded7f256e6bae7d85daff5df71dd43e9ee26daded4b689b6beb5f56f47ed73a9fb5ee9dfe63a7db5fda4edabab3d46da5661eab6d4f717d61fbcfd6fa71d32d25d34db0eddf73bd61ec5ee2fa9f9e76d7b62da9f5671be43fc2f663f0bd5bfbd6d87206cbfa59f59fc1f6172fecfb6abd5bc7bb67d9af4df33f51be65d61fb166ad9775db68dd61fafe62c69b50dbb75b71f759f65fb4feb5fde7b0b99f6cfd73dceee0fb17d82cefb5feb0fdaf3cee4b64dd67ca5f67eb56d2b2dee17ac3d91db5f5cf296e0bad7d61dbb6d13eb9d5bcc39276e7d83cc3d82fbbed4f6f3d61ebbed1fa9fa2fed7b62da9758729f4d3e87b3dd0bd5ffb163edb3ecb76a9b (by decide +kernel)))))
    (s 36 (k 8 13 0x1df50f42f507665d3ec4d99f6a5d52eca6d931bf50be778a3683d34f936d07a69f5feb5e38daff4f7acfb3ed8e6d8b6cbd3de98e7dda3f4ef2af5872de2fdb0f6573bfdf751ec5f6a5d6beafe6ada1f57f39edf7ab7b8fd9ef5eb4876272fecefac3b77facf56f2fe73dc2ecc7b0bd3ddb3ed136bfd67cfbd6dc7d9b7a71b2ff9de6bdb5f627acbb31eafedcf693b77eb3f62f6cfd7afc4e83daaf5dfef3d3bcbfb61e98fce347f58733e4dd9bedcf6f5d67ed3e94d9a7cb3b29953ec3d77d976c9735ecd76efd91fb9f63f723d79d0db6bebbe89db2f647ef3a0f6a7b (by decide +kernel))
    (s 66 (k 7 11 0x1bf5dba51d6adb2667ea1fce3a6f91b64db62daff5af1bf57f39edafac5b83e9bf5cf6f3d6bdb3ecd76cfd47eb9f5af27ed676c9d73fae6ddfa77f47c69d4fdb0edabb07d85cc9b61ebb6d4b2fedf7a63f7aec2fdf720ee77b0bf7dcc38f76b7b44db3f57f3ef56f6fbd2ffcd749716ecd3e53d38d97751f2fe35db5edafb13d65dafe73da4ee47b1ff95eb0f6476efb79d23d5cd07b61ec975cf6f3a276a7b (by decide +kernel))
    (s 45 (k 8 12 0x6fd61eb9e44dadf57f2df58b6c3d44dc2ecdfa879133168fdc07503e59d37f936d4ba89b67dc1f54bad7b59eb0e37fb9ecd76d7d9bc7dd6bfc5ed7fae7b49dc8f5cfee7d89dc8f60f6a7b85ea3754b23f4bb68dd34fa374e36c5b1cda1f63feb7d5fd0bb46ea1e62db3e26db2754b47fe47b07f67daff58733e85da26d9fb17f7aeb3fe0f6c3d6bd9df59fa6fb73d9aed7fb35d6bdb5f57f39ed276efd73ec4ee4bab7a47f07b53da46dcfae7d6dd1fb3beadf64770da1770bd17cc5bafebef65f6e79cfb1fb5feb0e85da26cdfa7b8bfa7df26d9674f7226d9f66fd3dc89d6bf9c6d27723d91ebbeddfae7a276cfd91fc1ed4f717d67ec1ecd3acfd2edb5ecd76a9b (by decide +kernel))
    (k 7 12 0xa5d5bfafe41f97f4ef71fd43da3f5371bfcf72ff4fb64d99f71fd34eb3ecefa8789b663d82ceff17db16e0fa77d77d9df5cf72bd77fbee77ebee0ddd1ed4bafbd5bdc7ecf7acfb5feb9fd87ab79df67bd67dc2ed136efd85eb3fe2f6cfd67ebd6e2741eccba77d5fdb3f4df6e7b67e977d87a69b6bd9aed7facf8fba3bd2ff9aecef35ee4bb35d7cdade73da4eca7a71f43ea0e3bc65b6de9a6e0bb23d73dbce92fa8635da4f4bf6a7b (by decide +kernel)))))))
    (s 66 (k 7 11 0xe7d77cfba47ae7f77d0bd67fc5f66fe89d8fdb9ee776a5b4deb2e3eeafee276a5d91ea9fd7b725d73fc4edcfb31b5cdbef653b49f85dc2f61bb37f8bdd66e6fafba77747d77fc4ed876dbd41fb3f51bae7b6dd01b9eeb9f617acfb46db3f5b73f6d936f5b4cea7f507e6b897665d53f9afcef206d7fa7dd64ebb6cb76fdd67e9f6cd76b7d79ec4e4fda0ecd3743d77ea9ecf76d7b (by decide +kernel))
    (s 48 (k 7 11 0x35f57f2075932ff617659d6bd3dd8ecc9b8fda26d7fae791bab7a3f6dbd5fd0bb49dbcf5e7b0db91ec16ddfae7f89dc1e53dbbf5af316e77b0bf52fc1f653b1da176f5b6bccfb5febefd7faf3b8beb6ede7b37d85dc1e67dcc757bf23f8becd6d3faf9b82cefb3bea4e53e9eed2baf5d3ed9a6e03acf8fbe9595b206daf6fdb67eb6fd9fb0bb67eb2e83db5f60bb0ba63713a53af5b77d9ef50f41f64b206dabb1dd86ca5b44db9ed87a8f9dfe8fd6bdafe6beadedf7715b (by decide +kernel))
    (s 36 (k 7 12 0x77d3ec7bd35e976dbb647f98ec1763b681f6be9a6d9fa7db50dbcf4fbad7f77d17b83d07d94ebbee176abb1fe9a626f9163ec83b9aeb9f617ea5b8feaded13ec9d53d9f759f65dd62d996dafae79f7adb95bae7b34e9c66bda4ee3ba5df3ecd5f5bea56e3bae7f52da26ddfb13a0f29ee47aeff6bec5fdf76c5b91ebbfd97b07b64ec2ed9f715b4aea075cfaa5b32e98e6ada26d7facb9b71a75cf693b5eec07d03abda1b70794f6d7d62da3f617ea5f83ea3f50f42edeb6a1d3efb5ed9f6b5b (by decide +kernel))
    (k 7 11 0x157ae7d5fcd79136bfd6dce792768dd89fc8e73fbbf5b76a7b6beb16e17aa5f3eea1e7adb5e67d9bf5afae79136f3d5ffb6e73c93b46eb9fddfadbb53dbbf5af316e17aa5f2ceb267adb5e67d896cdfadbd73c93b77ec1e89ca7b6beb16d1ba879ebed78d3aa5b67db2f63faef97f39edaf226c636d7d38ea4ee0faa7b9deb0e83ebced8b6d5d9afb9f5e7296d13671d43c7d99f6e7d52fa27d6fae79b729edb7a93b62ca5d6bccfb5ad9ef4cbe87d41c69b3dea3e38da9763bad5b44dbb759f1f6e2b6a9b (by decide +kernel))))))))))
    (s 15 (s 107 (s 125 (k 7 11 0x227583f2bd77c5ff44eb1677fc5fe83a5ff97d9decefb01f7ed29d8bcefb47db0ed7fb15f77e8be62daded0ba77f23ea27d0765bd3bc2fb8beb1765fec5d79dd6ee2bb2fa5709ecd769fb5bedcfdb3ac59876d9d62d0db5cebce8cda2f4bfb2bb95ec67e5f6bfba3ec4fe53b2f8a7b17b3bdcaf65f56f62f66bb5cec67e77b13d94dbce9bdb0758745ecb769fb8aeae75932a6db7ac99e71c6d1f693b (by decide +kernel))
    (s 137 (k 7 10 0x11bab3f59ec56c97e87f7cecef5936c1d64d17f49db1755765fb49e9c755768bf7cea4fe8fe5fb55ed1fcef6bfb5ceaafe2fb2df35f97fcef30eddf68bd42f90f4b7677a77a77d17dbb7553eef887689b41e9c642fc5f5e7b37b34db16e2fa27d8bd3bb34fbbf53b4ef62ff01b3bdc075df39ecd76f9d82d3bd82d29d62c47b9bfc5e2dd8f74f309fe8ff178d767792769fb (by decide +kernel))
    (k 8 13 0x26bb2dda3dbe7cbfa6ba2f715d9afc16e0f4afd4fa8ff3ceb064ecb7d4dc77b3bebbee3f68dd36fb074e36efd60ea57c73ac191b6fdf46ecdfe0b6cfb41da1e38ea4fd3baefb3bd96f55ba5fb5cd3bd8afa4fd27a69a0b33ed735ceddfa8d94fa4bb46ea4fcbf6c3b47dc5edb765bd7ceace35da7fd3ba93d62fc36cd7ac5f7cda3ecd7ac5d47d9af53fe8f9f3b19b7edc1686d2bbafec375536b9d8cdc1758bb0db52fbe648dc37683749d62fb6667cc1a5772fb55e9afd8be8ff62ea3fe2fe4bd55c8791f22ee5f65fd47ccfd43dcaee0f6f3b (by decide +kernel))))
    (s 119 (k 8 14 0x10bd91eaff523a8fba7ea7ee1764bb91ec1fec7b0bf7dcb7da3fc8ed076e58bf723d7dd1597fab790742ed376b7d95ec8e65dc5f60b23f62fea793b2f6db76b7d5eea3ee53a83f5bfd0f5b723eeef723d5fec1fe0fb35a2fe83f5bdd8ecbf723d9cc7797f53ecefa89d5bda6ee176f5b44eadfe17edb88fa8f913ea7aef6dbd3bfade2fdbe75cf48e3beade85da6ed7baa7d6ddc5f64739ee9f6b9b94ec17643b25a0bea7b95dbe75eb39f69f72bd92ed3ed4ff05b91da7f653f29d62d31da3d9decd3b2df3bfb17d6f70bb96ed87dfb4df69b72bd72eb169bdce6db7acfd47fb3f4d723fc4f645d53dcaed3fab798befbba2d96f57b1afd3ff01d80ec8fcd76a7b96ec2f58b723d85c6bb91ea9ecef74fb3be9af51f68fd92fcaee4bae5b7adc5ed876b9d56c9fa47abd8d7f47da3ec2ecef723d82fa9ed876e7d73ea7ea3fbe6e8fa5fd83dc2ed7f713b (by decide +kernel))
    (s 115 (s 133 (k 8 12 0x10dd9bd1fa87acfd8fc9b89b731b3bed3fd23b1ff4ddacf59f2fea1ec7ee6f66fda1fadf53fa8f96770db59ed3f53756edcbb23b8fd9c6e87ab3d79dcef52321e90ecd64ddb56e0371db3beb274df687d67fafea4db3f537e87a6f69dd72cc9a3bb05b55ea3fd7f1aece3685d3ed05a53b239036bfd40fa76ca7a8ff59fb0644dc8f67726e35dc06deb71fd7ad1fd83d31b44ed3ed67a87f59ec7768774fb4dd4fd4dc1dbb3daff57ba8ff5fd77b44ea97683ebd91f74fb47eace43dd6f63ff39f4ddd46d37ab7b8eebcfe776b9b35e9efe73ad587f67bd60fa27d0f63dd4ec7bf8ff9bed03b39d74c7bf44d9f7673b5bb60c6bb4fda1f573a6bf4fdaaed37a938c7e9bd48c8bb52ea465cea4f5236a5a73677b52ece7de727ed7f713b (by decide +kernel))
    (k 8 13 0x167ab9f5ceab7e87b1db82fcb76bf4776a371dd46fbd753774fa8770db97ecef6a7f51badeda76a3743b80db6ed67a6ff4eea3754f69391f6dbf8bdc1e86eaffcd7ab3f80ea9ee2f7079e76b7d92fc5e61ed3fd87a77f6dea3ee87f67d47eb6fe8774fb8edcef6b72cfe2f725d5cfc76a8fc776e3f43b8fdc06d73b43f61ca7f6ce9afd4f2cee87b47987b4ff80dc97597456d1f74fd65c9fb76eb66a1fcbed6fb519cbb459eb5175eb21eea3ab3a9f743b8fdc36debab98dff1fd67c8fb59fb3f517eb3f65c87b83dc8ed37a7bf50e9461fdaa75576c1d44fb2e55c2ff43d9ef4d7a91b59fa6e53dc976a3ef9d94ca7d91dd0ed73a93f45cb399766bd4dfaa64eeaa7573ea7ba1dc375d3aa9b3bfa2e61dc8f56729fd9774fb37da1f5dbb5fb65eaa6d3f6d9d52ea27d4f2a6e3fa8bd53da6ed7f713b (by decide +kernel)))
    (k 8 14 0x22fac9d5eecc7db3476c7fa83f59c478dfa4793768bd7afcd763b687ba1da1f537ec3b9bda6f663ab3d4dd1db8fdbd7687b1db9bfadfd9f6c1d46fa0fcdf2f7677aa5b95eaf7d673d6d1f65fd7afd8fd9fef5d67faced67b1df8fdadee2bb1fd21faf74f36b3b43fa1f5532366aea37cbfafdb5edcb756f6f5b9ceae6e47a8f9876a7b8bdb6ee6bb01f8efb67567f2998720f69fab3b8edc2ee57aa7f5fdcdfd0fa83a6febfa5f6f9d47fa47567eb998729ed6f45ede770bd89d51d9dd01b3bfb0f65febfb85ea7e97fc5e61f97f65fabfb3bec2fe5ff17987689b7aeca761b4bfe2f30ed8b6b7b7ddc4f5e7ed9d43d25d2dfc8ed67a5bf91fcb766b32765f4c68adacf507a8bf2ddc8ee176f5b67da1f583a87f91fb3ed97707b (by decide +kernel)))))
    (s 119 (s 137 (k 6 11 0x113a878b7ad5f3beb07d8b5af5f369fb62ec17d73af9b55db0753b1afd3fef9d43db9edaf66bd6bfd1e4fec8f5f3f29fa3c5fdbae94ee17687b4eda2f62fa9fba3eaf74a748ed0f6c5b40ece74d7b2bb91da9ed87747d7cfc1f6176bfb (by decide +kernel))
    (s 97 (k 7 12 0x4a766fb47d47fa7f653b358bf6d7b3ceaae43da9e8adcaed8baf9f7ace7d80fd3ed8bab7f80e9af6576a7b82dc8ee6bb61da7db97603516a7f9afdd3b67937725b4fe91f647ea7b35fb9758be9dd2fdaafd0f72bb43e9de80fa7691eb5f62b687f3bca7b6ddadf54b4b7d13e77f21fa9754bb2df62fadecd76fbb8bdb07537e7ddbaf94ed0fe9dfa3ecde3bfbe7673f23da1da1ed1ba9fd96daded8b717d4dea1ed9f70bb (by decide +kernel))
    (k 8 13 0x33f60bedbf45ea76aaecb756fad9ba3da0ee9fae9f4fdc2ed7fab79f7723d7dd1596fa91f85da6ee0facff43d2bf2fea1e91db2fe03aa7d82dc8fe03b1fb7eead641eadee2f6dbb83eca76c353f687707aab6b7d8fd23d94dce6e0fb17a9fb43f94fcb756ff17baadb3f6534e6d0772dd60fb3fd0fac596f6e5b83ea3e43ccff6dcbfa0370bb7ad9874f329e5efadf513ea7a0b6f9997b05d6dda776176f5b7eec7fd4f417e73a9ff85dcc6dcfb17a87adbf91da1f687f0bba7dae6e03a9df21fc5754f68dd5accff2fdad753be77b43eaae53ea3e2ddcaee7baa7a0bf01a3f717d8beadee2fb17d44db6edf76d7b (by decide +kernel))))
    (s 115 (s 133 (k 7 15 0x207497e7b8f7b13f4dce9d83cd592368bb45ea2f47f66bd1ffc7ed6f713d4dc9bd67daff603af5b45eaffd23643d96fb9626e9ae45dacfd4b685d59fafe5cdd0757f1afd4bad9b5feb3ed37779b59eb67cd71af5b347ed67a91d45dafec97aa5967e9b99f641b48ea2fd7fe6b99fa9bb2dd9bed73b71f5ffae76e3b3bb59dc8f4d7eb3f49e8e76e36bfb89da7ecdfaf3d30db67d9f5e659ebb745f661d59f9bed9f26ed0f6b3d48fc77deb2cf6776dbda1face43db6f5672ff56733ed3768fb (by decide +kernel))
    (k 8 13 0x137d86ed3fe476c3d67ea7e59dc5ede7a6ff83dc77603e87d86dc1e4fec5ede7ec3d53ed3fd676cba0f48ee47a6fd89d98fe47a7dd43cbfa276b3ba1d9c6e03b0d9afae9da8dc77687737d53d0db8eed0e80db2e8fdacf587b5991f687d61ca7b8efa7f567ef5d53da7f51f4eed97a87b53ea3e61dc36e476d7d4fea1e35ea7fd9f4d6d676f5d37ebced87b23b53dc5ee47af5f6bd07b46dce763bb43b86fa3f6b7f43f80db2e43e9be6dfc5ee4bb79a8753fd73b1da8747ee03f43d59ec96c5faa7967a6fba1fc7ee03b25d43ed0ee3f68fb86dc8ec5facb94f1af567f0df92eb2e5eeacfe8771fb37d91f4f749768747fd67e8b8df6bfb89da6edafb05f31e8ffd13e6fd53dc36e0f3ce8feb0e8fea6ee1bf07a476b7b (by decide +kernel)))
    (s 131 (k 6 12 0x62ea465beae6de7eabd48ea9ed9770bd2fec8ee17a69d91fcd762ff23a1766ff25dc8f647b17907f0bb2fdbd6d9f68dd62cc5d5cea4fec7719b97fb174db1afd8ba93b8bd97fe57a8fb79f9af65fe5ff5cecaf48febfb47c93b5bcfbb79ed1fe276d7b (by decide +kernel))
    (s 121 (k 8 11 0x96eaffcd7a8fb95fc676eff4fb6bfcd763bf059b3b19f59fb0e52ea1e59fc76e176cff59eae758729fe576bfb9bda1f66fe87d82ecafd876a7b5cec375876a7f5fdc97603477e6ba8dd76dbe7657316e1b627d4ffa3e53cc1d96fa166cd01b76ec36cf7ab9d49d97fd1f2975ab1afd3f6fbb8cdb5ee5f6c3d61eb1755beb9d6cda4ed1bb63d62db6765766d8d76c5d86cc3d23db0f69f6a7b2fda1f5b3ab9ba7fadfcdf681d41f9ae5ceb174f7e39b49db674d7e938f7a93f1cd97ed0f21f5afad99ab1aed8766bd6bfaded3f717b (by decide +kernel))
    (s 125 (k 7 10 0x2975270e6bbc47d3bdb0f65febfb48ea268feacf57f69bb4feca7e17f17a5fec3b5bdcbf5dbb2ff3ddca74f7f2bb49ec376334becef6c3d8cea4fd43a7bb95ec37d8bb17b61dcbecbf71dd94d3bf95d2bdb8d0df7ceb5649e8e7dab5cee3372fb23eb0f587a47b5be9dec8fa77f6ad9aee93b13f23fb174f7e3bd3bdb0f4bf639b49dc5ed3f719d9bd1dd9dfb0f4e3719d46d946d1f6d7b (by decide +kernel))
    (s 133 (k 7 11 0x23bb1ff5cea0e8eec7fc9b6d9b5bfc67677b5ba3ba83d7add3ed67717f2fea6f583ac3f4df98ee3ba9bf8ce9a652dacec8f647d37c49d34da0fdebe6fd52dcc7663af5d37fd0ec7f6479376b7b25ec0672c9bf8cec77d6771dd98c4bda1dc6763beb3b41da1ee6f6cfb (by decide +kernel))
    (k 8 13 0x11bb23d4dfcbe46e9e659fa464dcb5d43eacedeb72fd4dcb9b37dc8f5fbb05f97eb0ec876c3d3dea362ddc575671bedebac3a47679b2fda9ee3bab9db1e9e68eda9fcf3ad9b37dadee3bb37f41fa6f54f6d7d8cfcb74f33d6dfbab3f3cfb0680db5f583e8df7ed05b2fda6f54fafdf4deadedeb66fb67dbf7677e87f43e9ef58be5fb55d9df6bfefdd55c938bfa93f8cebf63dd91ee4baab9fb1dee8f6bfb7cec167cea4f53b4067edbe760b316e7772dd9dec06e03aeda33643d96f9a7d0b10f48f24ed8b717b2decefe2f3e7d3bec9d44d8975db669db5ebe7e0b4efc8fa87a2f65bb62dc7ed3f713b (by decide +kernel))))))))))
    (s 27 (s 195 (s 103 (s 133 (k 8 11 0x43ea2e9cec67e6ff31b34ec5e9aeaf7e33737f9cec7ee13723d83f97f54f1a68fdbd6e13a6f96f1bf57f737d7ecb7a0f17edeba7ba3fa73b53dd6ed93ab7d37ea1e6ee9ced676bf9eb6a7d8eda9f587743b45ecee7ad1fd61d3b893b1fd9dd9bedfbb5bfaaecefe0f71f8bf717b9deb9edcba5ff39d09a77aa5b5bda17503e73f84fc7f647b4fb8fe9cedeb6c394f66bb97ea2f4d7e5f8e747ed4fe87a73a6fd74dd3fd0fabfab7ab3b8fdb9ee3fa5fd5ecb78e7753a2f71fd8bc87d53c79bc9eb0e7ec5fb9ce98f4bf406d934bee6f69bb (by decide +kernel))
    (k 8 15 0x109d5acdbf8fec07d4faabd2fc6b9af705b91dc1761330f677af5967f1fb74ec96a7fd4763f6c3967a9fa9ff1f997709b91db9ed37b8fd1fe97ecd76c3f73d23f9aec8e64d1d8fbb2df3cc5ff6bdb2756fab3a5be7bd3cd97fd1f35ed6fa9b97ba8fb8edc16cdfaf5d59f9e6e03735dadfce76032f7d6b3bee5fb1fb84db6ee2f701d37fa1754bf018dfea78d7701d52f9bfd1765fd46eadfcd7717f6bfd274d7f3bb55dbbf66317fd67a6fb91fc8f6136cbb83dc2763bb73f9bda9fd7f42754ff4ff84eade35fb5ee4768fd45f9af5671af517466cdfa8bf92dceee4ba6fd46fa9f5cf66bf91dacfe4bb53b84dd4f51f1ee9dfb5ee0f6f3b (by decide +kernel)))
    (s 115 (s 79 (k 5 9 0x32f64bb01a13751da3fc36e2f1bf53beb3f54cef9b7e89d54fbbe65dc7ee9fabf913b1f97f14ee13b01fa7eae6d6770bb (by decide +kernel))
    (s 55 (k 7 12 0x40759354f4876bdd3dc79b61ecef6272fe83da6f57b26f57f6b3b5fec2f627aadd85dc7ed9730e0fdc7f7176edb35da1f603ab9d56da16c93a99d61c6bb4ae9264ae986c636b3d43f98635ea46c8772db5fe9474ef74dd56c5989b72dd80ca5f35da2ee8fb1f97fb0bb8fec2e30dacf4876b3d35d9e6db375bd72ec8fe47b43b8fdbe76b73ce5fda6f5f350f56771ff6ddbcf4d7ebfd85d89ee27b2f98769db80ec1e89e94665fc7ece3b0b97f693b (by decide +kernel))
    (k 8 13 0x21f687b0dfa1ec06e47ea7b39ed0fe77a7b82744ecb3a5d93bedbb54c49da1fb2755be9bf72e8e6e736dba176bdd91fc2f5af237cd7eb3b86e9efea3eb9da1dc8ff176a7b3de92f4f7236d1bb39f91dce7617661d85ca99b76cb90f6d5d4dfa6622e98fc3fe7bb59fbb7603a9bfa1fc8ee172cf597687b17dc7ee27b47f8bed1e21dc074d769dd6dfc7edb3b21d5ec99d44cb9b55dc2ed6f44f61741756fb29b82ecc6e17226e17b07b83eb0f603723b53dc8f63f2976632afe17687b77dc2f527b1f923af3d5cc919136a5a17677b98ec4fe1742f62741ed4f6bfb (by decide +kernel))))
    (s 119 (s 133 (k 7 11 0x14faa7d84dbd756b6bdd4fea76d4f4bfd7bb39b5cdb1750fea7a5fa69b42ea9644fa275bb29ecd3a8bf52fb16cef685d62f9dfd0f29e5edd0f513f23a87a89d9cdb96deb6c3b98ec4e97eb97687669bb3ed0fe5badda5f729f8bcf5b41ea9e5edbd75bb4b66cdb774d3af59136bdda1eb76e73af5b6cd8fed6f6ddd94eb77e7b277663f09a33f29a6b6bdb48eb7765fb3997b709b98cd5d9cd13b96da4766bb01b83d17f48ec0652fca6deb6bfb (by decide +kernel))
    (k 7 12 0xd7d6bed9ee0f48fe57a7bd6bdb17d3fb2b9af366d87a898efb49f44fb56e0f406e2f6d9daffb0f603ed9a4762fb6deaf7dafb17f7ceadfe276d9b6cea266bec8ee03691d3dc8bf89fbe7d8bb05b17dd1ee03ab7d94fc4edafafba272f691e9dfd13aabb47cc5f44eaf751fe77a47701b61dc5ee4ba77f91fc4e6bfb2f587406e0b66bb7aebd757bb09b4edb6fd0facbb8fdc8f5afab7f82dc17627f01d3cecafe5f416e476c3b84eb77e03a7bd82dc8edb76a7b (by decide +kernel)))
    (s 107 (k 7 10 0x1af6bfb7fda3dc8ee6fafbb52ebcfd4bb23927717b49ed6fde7ef3d6cdd7fe0f68ff8becde3dfcaf66f0bee2fa93b79fcef68ff1dd9bfd3762f693b7dda7ecefaf385f4e754beb7ab7ac5dadfcb6de7717f76e9a7de7f07b35dbef5dbb5bb79ebefd4b72bd89fbb7d8b3e6e6f4af4d33b7ebfeedd34fbb758b3e6e2f707b49dafed27a5ff6dfa9f51bec5a47f47d7eeaa63bdc8f4f7af9b8bda4ee2771fb (by decide +kernel))
    (k 8 14 0x227aedf97ea9ee5fa73d44d2f92769fd97faded97467527f0b96fe93d80fd0f653f1dfaddb575235df677e9db80ebb649fc7e72da96e3fb0b96771dd4ffb669dec4e6adbe6e2f70bd5bc8fd39d0bdb9c5fb49dc1ed7f6fbb32eb7766f65fa3ff179b7707d8beadec7fac3a03ac3fadfc07587f5bf52dace35dc4f61342769b66bd52dbe649daf7627b2db85dae7683e93d52fae634dbb7e0344f67742ee0f693dbbea96df324f61741ed27ab9f40e9afd876a7b97d98f54fe4bf6aec4fdabadda77677d89f98ee5bad5f37d92e85dcded7f6f3b (by decide +kernel))))))
    (s 132 (s 103 (k 7 11 0x47f69f47f69f21ed3f48fe5fab5d6dfa9ee73b2f987ed7b5aeb5fdb7f1fb77da7f65ff399dfe9bd46eaf674daf756b4e6d37ab7b59ea6e37db6ee2f64bd43fa3751f68bd47f9f754bec98bf6abb91fbe7597707b96ed1fd67b2ba3341edafb01f6bead7ecbb5da57316e4b6c5d96fc775436bda3372fba3eacfd1fa5f8d735ed17a8791ba8fb83dc8ede771fd53fd4f537ba7b8ffaded57b4ff34ec7edcf719d59eaaea7dd8f6a747ee2f70bb (by decide +kernel))
    (s 83 (k 6 8 0xb7d5feb9fe27767da3d1ff74ece65fce7b85dc1e19eb5fcbff2ff44ec1e47dcdf513f0797f6f3b5beadf60b713f47eb0fea7ab7b85dad751babd8f76dd9b76efb (by decide +kernel))
    (s 73 (k 6 9 0x3cf66ff37d73dc8f62735f62f6f3d83db5f627ee7bafd9c762baa9b2febcfd8b6d7f7deb5fd6f6e7a5f6e7d2fec5f5172dedb735ee3f6f3da1c71f8bebee9be9af62f6f3b62dc1f653af3f8bdc7e5bda2754b39fe176bfb (by decide +kernel))
    (k 8 14 0x59e9bfdcff1fd77cc9d2fdb5ee0fa8fb8feb9fe0f42f62f6bfb46ebbe77ed7ede7b2fb6bfc1e4fea3e6bfa3765bed7f17dd1ed57ad7f77cbfd89e9bedcf72fd6bfc1e97e9bfdcf66fd5fd83b47ed1ee036efd7aeb5ecdfb25d7cdb9ee5366bb65ecbfdcfed79afa8db6ded0ee332f75b7eefb8fda7f62f22f50f6c3f77fbcf62febfb59ea7e59ecdfd3f56ed2b2ae73dc2ed3b707d5ffc2f62febff8beadede76f9d9bd0bf8be9afd0fb17f85db0ed07aaba17eb7b77da3f5e7a2fb96fd1fd87a3bd5bdbd75576efd3dd9aee2fab7f3dfc7edaf6c5b3becb75e7f35b79ec8edaff079f7af3d17dcb7dafee7a8f6a5d77fade61ed1f56f65fb83ebcf72ff17b5fdaaf5afb079e768fb35db2f50febfaa3eef9cfe7bd6bfc4fdf72dee3f717d43cbf93fb1f96f6eff79d5bd34c7bf59fa7fcd7ab7b31e9ae5fdb9ee17689b (by decide +kernel)))))
    (s 114 (k 8 14 0x7aea6fe73ab3b5bfc7fd37b17b26ed0659fc8fe17b3bb98e97fd1f2ce91fcd762fb2db97ec56e176f5b65d07b67eaafe47f17d49fa4f57f6d5d8fdc4edaf705d5bc6ba0bad7fa0ea064cd07f7adb3edebb2399fb23f82db0ee0ba87d83d23b65da9f60bf13b8bea9e5ac9bd53cc59ebeb7b62ec4e96fca758bf43a5ff49d97fcde9cdbd6d8770bb77dc7f58745f567b1fba8ec7fd3f497e5f436d9fb07b91da4f53fe6fa3bad5927a9ff5fd4db83ca9ba8ec7fd3771fd53cefb89dacf63ff1df5bed36d9fb07b55ec7f56f723da7ecde8edda7627b79b8fdacee7370bb73db5f63fb17f5fda4f63f45fd7fec9b8fea4e8bfaffcf7abfd8bfa4edaf6edb62ec5f5afe93b5bdca75afeedd8cfc7685c9ddbbd17b52dcdf62f587e2fb43b8adb7661dbeee2fb1df67ec4e50dc7754fb13b97ec5e61dcb6d7fb07d67dceed9fb0b9cf6f3b (by decide +kernel))
    (s 150 (s 78 (k 8 12 0x45f6c3af9d9cdc5fe17b0bd8bdbced7f713d79fb2e83dce7523ad5b85fb2e5eecc7617f179736dbbb3ecde56ea7e85fc5ee17b2facf29ed876efb5eec7f617ea7b6dec7f617717b85ecee9aea47deb707b67da7f62bf17987eeff55ec8fe0f719d97d17a2fa39b8beb0fd67236d27abff38db27513aa5b86f9ef54b23683db16de76c3d5fcf3f7ceaffd27f17b7dda4f57feefa3f44edaf6a7d6bea9659db3f53f57ed9faf5d91d1fb8fec37e2f71fd89da6ee1bb23f8bd07a6b6b9d61d23f89cefb83eaff61b6cfd3ed39f83d1fb20e89eadd07d76dacee176e7b (by decide +kernel))
    (s 69 (s 108 (k 8 15 0x5fd16c7d873ea7d46f97e1ad9c7d8baa585ba95b34db1751be59b34ea0653f98f4df1aed13196d4ba93f6beb9e35d8b746b226cbb63fd8ff97e6deb9e77dadf59f6bf89b6bdd82fadf51bef5b5cea8656c65b46eb16cd3a8395b44f5af695b79ec17e3fb23a0f699d32ea26d27a398d370bb52d8c6e0baf5d4ac99b5cea57ddb683d5bfb0e46dc1756fb0bb67ec8fe0f74df83ebbf507eb7b61c99b82ebcf60f725b52daa6d1babda0bef5987a6b933eddf56c6bd5ed996d33abff5cd13d5eda56de7ab7f61c8df5ecc5b3cdc175eb21f5eba99f6edab625eab65ed996d8b20f55b35e4adc7f56fee7a17ecfd73cf3a0b68fd79f997d0741ed4b649b (by decide +kernel))
    (s 3 (k 8 12 0x187a6fd73da975cfee7dc5dbb6e8fa6b8fbaa59db6b7d8fda26dcfab7a5fed7d73c9fb83eafed276f3d5beb0e77dca760b4c75e76d7b62db5f617ae7b3ee97e47fc1ed9f68dd34fa075376f3d89cd7b5cca7b61ebce73ced8fbaf59ab29649dc0753faedb7dea965bfc7ed136b7d61ceff82ea4f5e76d7b62dcaf5e7f0b91fb07b67d9a7503197d2b2b68feacfe0f236d4f691b61eb9f717eedb73ec1e76fadf63f689b4aec1f5db6bfd85da4ed7ba8df3dec1e82fab6ccb35f627eb7f5ec95b53dbbf633af3b83cb7d73d07a176cfb79ec2e67fa375ab3bed9faf3f6bdb16cf3659d6acc991bb0bd67d936d67ae7d80db9f617ae7fa9dbb6cd7707d35fc3760f51ed9f39f56f47ed136c5d86fc2e73ec4ecbfb07b49dc2f5eb2e679eb5ed27ad7d5bdc4ed4f685b (by decide +kernel))
    (s 198 (k 6 10 0x21bafb93fb13b6bfaff6bfe93f53d13f89ed1e9bd0bb73dc675cfaa7f89da9f6cff37a176efb91ebbfdf74375b744e5bebbedcf687d89d39f77ed0ee1771fb8fea3e85ebbee17b13d73dafee77ad7a47b23d85dbd6d9f707b (by decide +kernel))
    (s 84 (k 6 8 0x77ec775e771fd82dc368cec367ddb9f5df47e89dcbf63f2dfde7ae7b5cebd653dc2ed33b0bd79ca5b7aec16d9fabf9db707b (by decide +kernel))
    (k 8 13 0x3cf54bae7b5becbfd7f3b6cbfa9f9afeb78bfabfb49d9975bbe5dd64c95b80eb9f6176a5b44dbef5df23f66335fde76c5b85ebcf5af705d85ce7b47ec1ed9f68dd34fc2f663f1393772bd79fc4e6bdae653d96749b4bf57f3b7cdfb01b83eb3ecd76b7d89eb5ed5babf9cf65fd67cbfa0f693b59eae673eb5664cbfb38e9a632c7b96f689b5cea0f5eb6d79dbaf3d5bdc4ed4f685b73eb0e97eafe76dc7f5bbe7b927695d64fa26e27a9bf7acb99e7ad7b53dbd75af47fdabb19b73ec2e8edb3edafacf91bec3d86eb5ecd36c5b3cd9bf5874bf57f3b6ce3abfd85d9ef56f693b80ea975cff1fb77eb9e85da26e47b1fa0beb7d73d0bb6bebd683db3ee3fb0da0f4775eb42ed6fac997b44ed4f729d64c95d50d07d52d9a6d8b649b (by decide +kernel))))))
    (s 24 (s 48 (k 8 13 0x5b760bb79b6bfc1e6beca680db5f60f3b6e2fa9ff7dec1e47dcbf653afbb6bfa3f60f62fba3dadf51be95d5edb5f5cf45f57f6edb79eb5e34fb5f5936c5b73eca683ee0ed1fb47b80d9aee0bb05d4ada9683ea7f57f45eddb717d89d29b91ec1e73cbfa03693ba8eb9fddfa89da8fbbe73dc4edf73bf60f39e65daf75dfeb79afaedb49cdbb8fdaff54babff79dc7f56fedbb9cea7fd5b40677dadf5df3bf4df6b3d4fdaf757f6e7b85db5f65f3cfe3f41e7aec2ed6fa8dd64dc4ed4f673d6bfc668fd23d73dc0763bf199e7723d77fc175b7717b91ebce64ebd6e47ad7b83dcc75873275eb6b7d8ffc76e176cfb (by decide +kernel))
    (s 66 (s 18 (k 7 10 0xe7d4ceb5ed7bb01b83eb0f62f6f5d61d0bb46eb0e37eafed6f136d9f68dd64e94617db0f4dfe6399fa5f8d366bb62da675afac393f669d7afd07d6f6bfd61d41f95ca5b44daff617b1798770bd5cdc1f57feb79cf44ee3fb2bd76dbef683f2b98b6d7b49db5f657ef3f83cdbd8fdc676176f3d5bf9a76033b6e276a7b (by decide +kernel))
    (s 3 (k 7 10 0x59e9efd2ba73b77eb3e46fa375931f74a362fb62db9f52ba999af6c3d2fface62db2760366bb83ebb7d7faedf80c6bb4fed1ecf7ae79afab7b8fdc1760f45e67da26d7fb17d85cc3b5cd0dd91d179af69fd98eb7683cbfb89da4ee57af3f8fd07987af5a17701d6bebbfd6f693a276a7b (by decide +kernel))
    (k 8 12 0x33f51be4d98bee7d61f97f57f35eddbe6fd67ea36d87acfd6bd9a6d8b6bdd5ee9a6dafae7993701b35daff677eb9a17b3b9876b7d3cfa3f51b6f3d7dcbfb6bdaff56fa7bb5beb76e27693b64e9f7573266cf7a5ff79e98ed4b6b9d5fec36cfb1a6d1370dd6bfcafde7f1fa0f4c75eb42ed6faeda276a7ba2ebd752b65fd6bd9474b3ad5993136d8b6c9d2fface5bec7fd7f35fddb6e7d80dc1f5cfb0bb64eb5e8bdb3ecd76bfd8beb0ee17b019736bfd73d13b5bec5f53f707d47d9af5f72fedaf693b47ed1fcd3aeda031aee27b1791f45f57f693b91ec1fd87b17b67db9f603ec9a27ad7b8fda26dafaf3f83cdbd8fdcc75eb42ede7a939db44ed4f78db (by decide +kernel))))
    (s 36 (s 108 (k 5 8 0x105d6debd6cfbeedd5cc95b62cad95ba9992b2f6e3fb3b9eb47685fb9f5e7416d5bad78cbe83a0f6a5b (by decide +kernel))
    (k 8 12 0x4aeb5f52bf01b22eb5f52b65ff6bea57d6fe7bb94ec7e5fec2ed4b693b4ce9975ab70bd8fca5b44dc2f52be7d8bba6597ba7db1cdadf5276ddd3ec89b67dadf52bebd993aadb53dbd7653e95d35fa5754b24ecd36c5b4aea575db6b7d80cb3d5fcd7d5bdc7ed13743d38fa575dbeb7b6deb9e85da4ee0fa7df4cfc1f5436b7d49da575331efd4ba87b26dc1760341e44db3ed7baf5d6bc95b64eab6d4f6bfd5beb0e79dbcf61733ed4bac39df72bda3f9af54f63ed1fa899e7e93d89dd7edaf6c5b03db9f533a5fd4adbb6d5bb07d5cfadf5af695b3deb56e53aed97fb0bb52da4ee03b35d4ffd0f57f6edb73eb5ea1cefa3f689b5eebd75af256d7bad595b6a7b52eb0e79f9a75df689d61fa275ab6d7b62dc7f5dfb23f8fd05b4aea267cd17b7aeb5e83dc7763fe95d8bdc2ed9f78db (by decide +kernel)))
    (s 60 (s 108 (k 5 9 0x26757f2e63efa363eec17ccb2f6e9ba7191bec5b5fea0fd3f417573aedb6bda56d7baadb (by decide +kernel))
    (s 18 (k 6 9 0x1f3add8bf2376036c9d7deadfe3f6bfd4afc2ed136ddd28cddd4ae946ddb741d79eb6e5edc2ed27699d4afab65ecb3d46da9ede7ac3d77d97f5131a74a36d7b62dacf647edba33af3b6bfb5f4b33267ada7f5876cfb (by decide +kernel))
    (k 8 12 0x5fd6bfb9e41eafed1ba69f56ea5664dc06d93af5d73d0bb6aeade4aeb26e3f689b8febb622fae7513ad7b4adb5649db5f5e7f07a1726757b4168fdadf63fac9b76d13b53da5760b3566bf9174cb30ed93af5b67d9f75eb32646e9afd271a6d8b6bfd73c95d6bdb276036c9d83ea7f68f6bfd35dbb6d1ba879f7ab7b8fda26e0fb13d22fa568bdc065cea57e17693b6bebcfe0f4075db44edcfadba3f71fd77ec4ee176a7b64ebd7db7a7b92ba5fb6bda3757b30ed9f713d67ebd6d8724f4d7a8db46e9a6daf6c5b03db5f5cf1f757f6f3d6bfb9e80d9af53fabf9db6c9d89ebee5bdc7ed1371fd76d07d5cfc1763fe51d76db5ed2b71fd85cd5b49dbbf60f42e89cedd6deb2e82dc4f5eb42ee3f6a7b6dea57dab35fdcfb47a2f30ed2bac9f7adb3edebacfd61d9074fb24fd1fa8db4aea3634db5ed8b78db (by decide +kernel))))
    (s 45 (k 8 13 0xbfd5bcd7d83c89b89eb5fe27ae7b83ce7dc1dbb75e765ecd768fd8bea7ed87ab7a5f6fbd5fda4ee27aa7b91ec17e2f2975af41ed9f659d82ec06e27ad7b56d1fb6deb0e67ce7d83cbfb52ea0f5336b7b85dc7f57fb0bb8feb16e0fa8dd6bdade35db9f4e3a89f6bda4eddfb07a2736f6176a7b97ec7e8eec16e3fb0bb6bec1ed9f6fbdb3ecee89fb9ee17aefb49ec2e9bdc175d3f439dfb25b8fdc7f59f497e0bb37d85dd36e2f6edd67d77f89ec5f5e733e76cd7ba0db3f5cf717d77d0bb83de36e0ba95d4cda575db6cfd61fbd756f68db83ec2ea6fa668bec1e92da96db36a9b (by decide +kernel))
    (k 7 10 0xbfd76fa3f51ba9fb5bec7ed276d7d46ec06ce3a519db6d5da6d29b44da5755b29ede7ad5d77dbb75e735ed8b71fd83d07d8fd0bb6beb6fe0b41e85d17b67db275db23f51ba9fb5bec7ed27741d6aeca6d136d5d4acad94f6efd34eb5ed8b717d82fc8f5aff07b73ec2ed9f751b73e9bfd1f39f62f3164fdc1f5cf2fedcfa6bf53d0b9df659d5eec06d5b2df5af71fb82ec7e59ec1ee2f45f60f42ed9f6d9b (by decide +kernel)))))))
    (s 60 (k 8 13 0x36f63fefb923ab7f77dc8f673b0bb73dc2f5f745f5e770bd8ffc0673dbcf59f42f63fee7b43dc76d7faf3f65d0bd5bfbbecf7ab7f5fec2ed13aefb73dbcf5db2ffcdfab3f5fce7b3edb57523eb7f77fa57523eb7f59eafedcf69bb89dc2f58bf17d83ccff4ceb3fdcf6b3b8bec2fd9ff0bd67fb9ed7f6f5b8beb2e7dec7fd6ff179b766bd53ca7d82dbbeddbab7f64ebb65ed51b4fed7eddf44fddbb23b7aece7e0f42edcf6b9b7decbfe17acfb79eaffd9f45ee03b23d62fa2685dc5f59f70bd97d6794f6efbb3ec175d36e7b61dadf5b3ebfd76da3f5e7efba8f6edd5bc5fd47d23b34ebcfd6fe99d55dadf4f7797b3bea3ea3d9aed73a7bd5bda7fdf7b0791f707d62ec5ed13ebfb49da4f5b7eb7d73ea66e2f44ee3f6dbd77fcbf5e7753d8ffc4ed4f701d59ec1ee47f05d5bec5edb7719d83ec0691dbced9f6d7b (by decide +kernel))
    (s 36 (s 108 (k 6 10 0x3d7533e9bd4cfbb757f6b98fb6edd76eae6d2b6b9d3efc7753369597b663d37c9ff41cfbd6bdb0f553e6396f3ced4b67dd5efa9656dbcf57b35f60b6c5b (by decide +kernel))
    (s 138 (k 7 13 0x59eb9fdcfaabd6bdbb6cefaeff83cd7d83ce79afb97b35db9f5f751ed67abfa27afb96f71fb5feb9fe17689b8feadfd8750f5abefbb55e9afe3f35ed8b6bfd6dcfbd6bdadf587a6fb5fce7b49dc975cff1ff73ec4ee0f42e53db5f5dff23d73dc1ea1ea9759341ee176cfb (by decide +kernel))
    (k 8 12 0x6be9df4f7eb39cf66fd6bd17d5fdbb6dcfae7d5bd1fb8febbfd4bad59cf70bb44da2757fa71b6bfb2f4dfebf9cf689d2fc7b96f693b61ea975873ceddf1a74cbf2b9af6c5b91ec7e8bd05f6bec7f5cf701b73ec5e85db275ebe6bd6bdc1ed9f71fd86c7bd73fbce89dbcf60f735d8eeb56deb42ed4f67bd59ce7f6beafe76dd1f5dbeb7da1cefa3f689b9beb5fe27b0b93febf9cf6f9d85cbff8bdadf68742e8fda4ed7fb17dbbfbcee17ab7f61cefb3beb0fdab35ed8b70dd73ebce89db9f5df42edcfb07b53dc7f5dfb23f8fd05bb0ec967cd17ba1ece68ffc2ed33aa59933d7d67a6bf6bdc1ed9f78db (by decide +kernel))))
    (s 66 (s 138 (k 6 9 0x217afb923ee7d67ca5b9dfb2f5f750f5cfaefa0f70bb98dc07603a99a9b72999fb0b9cfec9b7ada7f56feeff5bec2e35d01d53da4e73dc4ed53a69d5bdb0f4d7ecf94b689d67c9fb73ec176276fb9276d7b (by decide +kernel))
    (s 18 (k 7 9 0x5beb27ce7e6f9cfae7d61eafeddb707d85ec5ed9f66bb85eadf6476b7d83dace77ec2fd9f6c5b5fea67d93abff4fdb0f683ebfd61c91b52dc2f4e7f13d77fc2fd076b7b44dbef56fefbd89cd7b5feb175db35ed9f45ed6fab7d85c91b74ce7b49dbcf60f36f63f6f5d8ffc2ed27a69d76dbbf5372dee276a7b (by decide +kernel))
    (k 8 12 0x2fea1e83eacfd372dece7eb7d7afb0e37dbb74b3a519ab6f3d64d9bf5abe59d46d936d8b6d7d6beb9e80db0f57feedb77ea3fe0ff0bd8bdb3ecd76f3d8fd07a63b1fd7adc2ee3faedf77eadee276a7b9bec2f5cf6fbd85d1fb8fea7e5fccfa2f693b8beb3f59741ed97b139df6b7d91fd7f5df44edcf729d77ec5edf7689b8feb3e26cd7d8beaffddb6d7d73d01b5fec1fdafb17b67d9aed7fab797fae7b98ebe6a0ea96cd3acfb6bda4ee17acff85ea7fe033bedabafbb80ea7e73dc8f60bb13b7dcd7b44dbcf63f41e98ebd685dbb756f44ed4f751b (by decide +kernel))))
    (s 72 (s 138 (k 6 10 0x44f603aa1dc7ec7e5bdc16d9fb6d9f36efb8fec97683b0db92ec06e47761da6d25a276e7ba6eab75dff43b67ebd7e5f70bb85ec5eb0fd0e7ddb2f5f739f6276e7d7aeb3ee17707b (by decide +kernel))
    (k 8 13 0x35f4efa6f9cf6ed93faedf8beb9e7deadee3f689b5febcfe17ab7f61cefb5beb0e79cd7b62db9f62f27fdafb1fb8fea9762f6bfb49da57513ec5d59db7673ebce83da9ee0bb23f8fd1fd85dd27647aefb35ebd695dc1ee47ac39b72cf617717b67dc1f5e7ad7b59eb9ee03eb7d8ffbbf54bad59cf70bb44db0f4d3a4da17e6b9e76b7d61cefb35e9a7daf6c5b5fea2762fb35f2fdb5ed13ae7b49da2758bab3b6ecf3d83da9ec8baf59dfee79e7417dcfaf3a036abd91fbce65d07b91edde83fadf65f7179ebb1da3f70bb67d896d7baa58fb41754ba39b62dd1f5dfabfa17719d39fadfd0f47ecbfa73f43ccfb26d997423297e83ea5d7cda9758b1a6d136cfd8bfc1e55eb0e6bd9bf5cf66bb97ec4f5cf6d7d97fa7e5fccfa2f693b8fec1e79ec4ed4f6d9b (by decide +kernel)))
    (s 45 (k 8 12 0x61ebe7587226dafb079cf3b75e765ecd76e7d6dd1fb61ec1f57f6a5d62cb7b85dc5f5e7b91fb9da7f62ff85b8bec1ebbdb3ee5fabfd73dadf5afed7d5fdc5ed27693d89fa9edabb1ff85d1fd62dc1f557ac38d3ed7b35db9f5af24ee0fb139dfb0bb53dcbf63f45f65f416e3fb0bb6bec1ed9f71fd85ce7d8ffa26e0fa5fd55fb0e6bd9aee2fb1f927713d83cdbd85da9ee4bb05f8fec2ee2fb2bd6bdc1ed9f78db97ec7e85d1fd85cc5b6beaafd871aee3fb07a2742e53da275afee7927669d8eeb5e3edb3ee2b705d4aea66cfbaedb7aeadfd4fb05f7acc3b46dc5746b1ef46bf0bd83c5dba6dadf5336f3d92da96db36a9b (by decide +kernel))
    (s 84 (k 7 11 0x73eade8ffa7f5afec5b5febce61c6bb91ea266bfb9e49da6756f197d5b25653dc7f60bb17b6bec1ecd3b0bb67dbb75cfaa59ab226cbba9ff5bec7ed27669d6bfb16d2baad933a65b53dc5f60bf07a1733eea3699d85eb57ec3729d91d0b9dff43b73ec4fd6faada1774db92cfbd65d41f73d0ba0f715b4aec17d331f75db689d5bfb0e46dd0f60f3ce79ec96d4b6d9b (by decide +kernel))
    (s 30 (k 8 13 0x3b757fab79f3ad7b52e9ee73da4edcfb01f5febb6dcfab7a3f689b79ebbe55ec1679cd7b62dc4f6173ce53dc1763f36f62f71fd85dbd75af41ed9f6e7d76cbfd5bc7dd2ffb5ecf7ae7b49dc175cf407d6fb1fb85c89b89ebee82ebbee0faf3b62dc4f6173ce53dc1763f36f62f7079ebb07f8fd0bb67dd46dcfaed987ae7a3f42e44dc5f57b45f5db70b9afb1fb49dbcf56faefb83ec8e6bdb16e0bb1fa1736f61745edafa89d85fbd6e0f6cfb4ceaf74d36add40da9ec4b6a7d62d23d85cd7dafdbbfe8775fd65cd59d3586e47b179dfb13b6aeab685dd36ddfae7a4b6cbda0fb9e85d07b8ada3f5afa93f4fdbef60f39e5fd9af54f42e77dc775cfb01b56cd7a3f6ddd4acb3d5bca5ba6eaf6d9f6d9b (by decide +kernel))
    (k 7 12 0x217ad7d7cdc2f5cf693d6ddd4f68f58fe87b67b92ebcf6c375fb95ec4e83d8bbb6db9f60f2fe77d39d8fdc4f68fa8fdb3dce6ecfb61bb3ed36f0b6f3d73ec37e1744e9cdcaf69b78fbb8dc4f6a7f3ba3fa9399f45eee770bd73d65d7aea96a0da5754b3b6e73689d2cd59d38dd86e47aeff5fcc5d98fbd6afdd36e17b43bbcdb9f6bff0bd53cefb53eafee2facfbbbdc1f647af39af6efa9ba7d9cf77fb (by decide +kernel))))))))))))
    (s 78 (s 204 (k 8 12 0x35f587edb99f39f5cfb1fb6bec7f5cf70db37eb9fd3f33e8bdc9759fee79ebeb5d47cd7b83da36db7b17a3facfa476c9d8ffc4edcff1fd7dda6ee3fb17d49fa7ee27ed7fb8ec5fd7ff29d6bdbeedafb13f4fec97e2f70d9e76c5b67eb2e83fb675afeedd5fdb3e79da9763f45fd7fe7bd6ced1edaf6fbb8cdc575f741e8aec0689d29b73e9afe3f407e0f48ecefb8399f44f63f717b9eec5667cd7d8fdb3f63f11ed9fb1f8a36f9b77dce760f2ffe2fabff79dca766f4a75ebec3b77da6f51f45e7aec5677db6ee3faa7f7aec1ee2baf5a3b45ed9f70dd9eece691dca635e90744f3b659dc76dcf70bb (by decide +kernel))
    (s 177 (k 7 12 0x10bd37ec7ee2ff0bd49d17f79daffde7acba0f6a7d85fa6f617f17b98ec8f683e91f7adc1ed9f70bd5efcbf62bf0794fb07a17731b6dec5f6176f5b85ec4ee2fb01d7adb0eddf6cfd8bfc6765f68dd48fd668bec9760f6b9d8beafee27693bb2dcbf5e7f19f67ec1ef2fa6bf49ccfa2f7139b3723d7dd13a0f2ff52717f4fbecfb8bdd26d27acfa2fef5b8bea4e89fc7edaf69fd37d5fa27b1ff4ddc5f6474d6e3fb15f77dc4f63fb0dd8ffce6dd326ee176e7b (by decide +kernel))
    (k 8 12 0x87d8bd0bd49d17f44eace7cd17f7ddafee77af3f65d07b79ed0f63f45fe176f5d83db3edb7b17d61dc2f54b20fd3f4c6e17b17a03f0bd41dbd6d87b13b77dd67587f17d91d1fa77ea5b76ec9676ec36e9feb5d86fc9689dae6e47b1fd86fc9760368db89ec368fd0bb8edc2f573a89967a898b3701b7adb9ee0faefd8ffc5e6ddb575033bfdcf407dcfb25f86daaf60f723b86ec1e8bec1e50dc07633e9fd8bdc9760f6d9b52ea3673dbcee8fb19f8ed19d94dd1f53fabf927717b7dd9ef527e39d62c93f5fdbbe73ec7ee276d7b (by decide +kernel))))
    (s 69 (s 204 (s 66 (k 8 13 0x3ef633f1fd82dc8f5e73ee86db3f5733cf5af6f5a0f6b9d61cb9d7ad1fb82ed3694da9f63370bb4deb0e73fbcf60b35ed6faefb89d8b74773262ceb56e0fb5399fe4db6be9bf6036e7d85eb9fea76edb35dd6f68f47e89fc7f5dff05b5bec1ede7a9fd73dc36d136fbd86fb9f62770b8bfb07b49dae7507af5b79eb5ed27af3d5bdc4ed4f607b8cebefdcfb23b73ebd75cff37a53719a17737d6bfa2753febf9cf6efa27713d5ccf5a27ad7b8fdcef54beb994bb059eb6f3d6bdc1ef1b6fbd8cfc1686d25d98d2bd92fbcfdaf6b9a0baf5b83dcc763f3b76336f5d82d29b85dadf5aff1ff5fcefa276d9b (by decide +kernel))
    (s 90 (k 8 13 0x37eadf57f24ed4ba81a03ec9d8fdaff51f42ed136f3d83cdbd77cf5f5cd0bb5beb265ed13b53dbbf5e7ad7b62d92f5cfb05a1741e52dc1f4b3b0bb7adc1f5af6cfb37ea874d3a95b8feacfe0f236dafa81b53dbcf56feefd80dc7e44dadf57fb0bb49dbbf5af316e0bb0ba0f297e5fb0bf2cec1edeb71fd82fbcf60f6d7b67d81ed4bae7f79ec4fdcfaefa1770794f6bfd46eadea1d0ba3f693b82eca7dcfb01b5bec7ed136efd6bcc5b8fec7f60b6f5d52d0bb7aeb5e83db3ef1b713d6efcc76533d6df3b25b86c7dd2cfa0685e9a6e0b705d79fc4e79ec2ee3b6f9d5ec51d44fa96cbfaab8b3e8db8ee9c7e0fb4db52ec96d03601b34ec17cfbaf9b4aeaf6ce3af5d6bc69b46dc1f61742f63b6a5b18db7763b297e1bb0dd85d1db46dc974d3e39d2edc16d536d9b (by decide +kernel))
    (s 174 (s 108 (k 7 10 0x92ec1f63bb0bb52da5689ea6fcdfa8dd32dadee27b1da17705b52ec7685ec16deb6d7d79fb16dbba99f92ec1fe17296e3b2575db6f3d97eb9ee4bb07b82daa6ddbb259dba95b85ea96dafaf9f92eb5fde76c5b52ec767adb3f60fb5fb79ec2e97dc0765fb1db6bd1fb82d8c6ddbb25a27b1d97bf05b7acedd5ec95b82ec8f64b3e6d8b679b (by decide +kernel))
    (s 168 (k 7 9 0x247b05d77dc375e7719d86cfbb6beb9e91ebbee276c3d73ea96deb42ee1baedd98dc6682ec96e0f699d6aebb6cf7add9276d5d44dc174cb35f52b6a7b82ec7fe3347f617f1db67dc1f5df3ee79cc5b3cdc3763fb05b8cec367ddc175db44ed87aa59eb42ee17aa5f76d05a0f6a9b (by decide +kernel))
    (s 3 (k 7 11 0x1dbb43d5bd0b9276edd8fcb7f77c89b77ec0673ec2ed1fb07b67da3755b25653db5f59f3ce9bc65f25ea3757b13634d8eed1f316cdfb2fd6afbb6e87ab797fb0bb49dc1f61753fe1b32e53dc8f5e7b01b73ec2ee03aeda0f6cfb4dea5756f705d77da26e0facff8febd677db5e62d8f6cdfad5d76dcbf56feedf85c93b80ebef56feedb44dbd75bbabd8cb6efd83d139dfb0bb4ada9ee7bb31a03b05a4770bd8edc6667db3f617ab7d91dbbee8faa1d79db5ed8b679b (by decide +kernel))
    (k 7 12 0xd7d89eafe9bdadf627f13da6fc2edcf6a7d89fc2e77ddff5d3f13d9bec2ee876efd92dc7ee1bb31a334175f3496e0f713d6bfca7653b31a277239cf713d85cefb53ec2e9bdc2f687ee99dfb25b8fda6754b41676d07b54db5f5e7ad7f9bddb76bf48e74e9af5e774da176e7b89ec2e77dc776ffee9f91ec7756ff37a17743b77ec96e3f70dd76ecc6e3341758baf9b92dc1ec7b705d32faf74fb3d6e0bb43f74d19d83dc1764b695b92ec2f5af33e8edb56d9faf5d77dc175e735ed8b679b (by decide +kernel)))))
    (k 6 10 0x6bebef5aff37b4fec8e4deb3f5eb6a5a176e7b8cec4e73ec2eddf695d62cbdd8ecf5b9cfb3f617ef5f62d059d36efd62eadfe6f42ee8777fda8fb9fe83b239df725b8fdc37657ea5d67ebd6e476f5d86fc168fdb175dbf19b65ebb76276f3a4b707b (by decide +kernel)))))
    (s 168 (s 126 (k 5 7 0xa3eb3f6176d7d7dda87633b139b36d7f79dc8f5f3467e0b29f60bf13b77dadf57faedb67d07b (by decide +kernel))
    (s 90 (k 6 10 0x10dd6dfc37647723d82fbbee5fb1df5cd2fd6bdbcee33b0d9f7689d4feb2667eceed4b6b99cfac9f64eca6deb71fd8edc2ee0bad7f5cccfd91fb3f603f0bb6becee79da96e0f6c9d37ea6edcff05d77dc7f68f1ef56f6c99af713b (by decide +kernel))
    (s 66 (k 6 10 0xfbd8cfbbf63ff05b91ebce7dd0db77eb9e5bea97d873d694dbbf63370dd52ec16d93af5b8fdc2ed6faf3d6bdbcf5f32e6dcfaf5b83da6f58739fde7b1fd82db5ee47ab79df713b (by decide +kernel))
    (k 8 12 0x44f5afebfd89fd3f6476e7b89ec2e77dc7758bb0db9cfd0e82eba6dcfb53d82fc4ee4b71fb79eb5fdeb3b757371fd67ecefe476a5b83dc8f5df4175e770dd7ddb5f5cf3be89db9f54bab7b85dcc761b46682ec96e0f723d82ebbee0bb0d9e76c5d8cfc367ddb3f63bec3a3baf5b85dbcf5eb2e683dbb763b4968ee9f682dbd677eb5e62dc4ecf3723d82ebbee1baf3b8cec367ddb5f56fa9b9cf723d77dc4edebaa7f44ea97d6f701d4dfa9673dc2ee77aa5f82ebd6de7ad7b5cd07b1edc8f60baefb8cec1686cf3b62ec67e1b3eee3fad7f73d23d77dc4edebaa7f8fecbe5bdca75abf4df74cf39cf70bb56eb166bfc175eb6b9a47b0b927af3b52dc1ec9371dd8fd01f8fec16dcfb0db79ec1676d13b43eb0f63faa5b5bdd375d33ce73dc2ed33af3d52dc4f60b6bfd76dc1ed5375db (by decide +kernel)))))
    (s 3 (s 66 (k 6 9 0x95eb9f6476fbd8fdb5f5eb3cf573707b91ed1e79ce7a276f3d89ec7e73dd4ed27ad7f2ffb5f53f6bf897aefb1ddc7f58b2ff5136939e7aa7b9bd9af53fa89b53c8fb (by decide +kernel))
    (s 30 (k 7 12 0x10bd8fd0bd26d9ef5dfa6fb31c2fb73ed1fe3f226dafa6fd5bd9aedafa9ff83eafed276e7d80d0b8bfa8ff83db3ede7b13f76ec1ee1736f5cf436d4f6efd91ebcee6fb1f9f76d7d73d1fd77dc4ed13af9d62dc7f5db6f3d73d01b83dd16e63b13f91ce7f91ec4e85cefb89ecdedcfacf9d3f25a8747ee3faf9f73d1fd1ddcde47d07bc6db3f617efb9afaf3b89ec7e77dbbf56fecfa0f6fdb (by decide +kernel))
    (k 8 14 0x1dfaf39f735f5cf3be89dadf5cf42ee63b379f3af39cf0eed1f41ede7b1fd7ddadf5af3cf5736f5a0f71fd5fcefa27745b46ec17d1baf5b5ee996e0babd98b705d6dd0b92b6fdb16e9761cea2745be65b5be997cb36a5d61ea26cd7176c8f659d1cc939dfa89b5ce9c7cd32e7627196d4f64bb55eb5fdcf4175cf3beca767dd49fb5f4d7681d83ea36d4f641b6be97fd33b059df65fd67dc2f5cf2fec9b6efd97ebcee3fafbb6beadf5cf6efa276efd67cbfa0baf387773791f41ee8b6cfd85fbee97ec4e6bfb3e79dc4f60b3beddbaefd5bdc8f59f707b7eda46e0baeff91ebcee3fafbb6beadf5cf6e7d91cefb89dbbf557e8fa1767dd67eaf67ada4f5e735ed7bab9b83db9f647af3b8febeedafab7d73dc8f5df713b3eeb9f5eb6f3d6bdaf7573707ba2db3f617ed7d7ddc6765ff139afef3b53ec67e2747e77db5f56ff23d67dc1edfb679b (by decide +kernel))))
    (k 8 12 0xbfd9bfbe7653ebfd98dc4fd9fb23b73dc4f647b0bb77dd4f56ff0b97fafbb91ec2e77dcf7617ee9f73dc7ee83b0dfa3ec4f61773bda3d1fb98dbcf5f32ff5db719b76eb3e79d25b83dbbf5e747f5f76d7d73cefa276efd5bfaff5cf70bb86ebd698fbb76336f3d82ca5d7cdc96e0f6f3d8febeed97afba4bb199e7707b8feafe7cebbee27745b77ec175e771fd7ddb2f5f735f64bef3b83daaf51f42ecdfae7f6beadee276b5b8cec1686cb9d7ad07b4fec0679d0bb76eb9e6bebce5bdc4ee57b239cfb0bb73eaffddf44edd3b43a4b47ee1bb31f8ccedd34f9ee7cd25b83de36e33b0d99fab79af2e67ad07b6beadfde724f5cf713ba2dbef633f19d76ebe692dc1edf7b0db98eb0e76fc367ad0bb79eb9e89dce6d0b6edd82cb7d67fc2edf735f5e76f9d77daff5dbeb799f41edfb6d9b (by decide +kernel)))))
    (s 168 (s 138 (k 6 8 0x1dbb0bd64db3f5cf476dcfa9bf89ddb762fae7a3b6c3b5eec1f5dbe69b6deb26d736dbd5eeb9ed93ef5b3dec7e5fea7e49dc5fe3fb13f91d05ba3eb9f4d7689d49daaed2badbf80ec8ed9f6d7b (by decide +kernel))
    (s 126 (k 6 8 0x20fabff7dfc5f5b76b7d5fd17f79dc7f62ff0bf79d0799f6b9d61d17d7adadf6276efb8bebbfe0f4bf6cbf2bd49ec5edb36f3b79ebeed27a93d5fdbbe89dc4f63f6d7b (by decide +kernel))
    (k 8 14 0x85eb9e89c9bf8cec4e34fc676b36cfd8bfb9e8edb0ed1baad92b41751bec5b6cfc5f647526d2bad59cf779d82fc4fee7adbb8fdb5ee4bab9b9ceb56acfa3f52723634daf7503725d8bfa37d7b44f6733568edb26deb713d5bec77593689f8eeb6f60b6a7b8fdb77567add94f70bb83ec8f593226d1baa7b80dbe75afee792babff83dbb6d87abff79cc3d77da374bfaf98d36d7b62dc5f587ed5d76d059af717d7adb6f62ff17d85dc76d9f625b6dec376476d7d91fc17ddf6d7d91fc17e47b0db79dc375dbb2ff8cdbeee1bb05a4b3b75736f5a0f6cfd8efb0e5eeb27e3b3d6e176e7d4ffb9f66f3b760f6bfb92eb9fe3f6c5d91fbbee2775db7dec2e77ecc7cfb44eeb3a41f7ce9a6d8770dd86e906e27aedf86cb3d82dcc6e1baa9d80c458d7a939936edb34da4f4fb6d7b2feb7686faf7d7368dd61ec16dab4f759fab3f46db26deb685b (by decide +kernel))))
    (s 138 (k 6 11 0xd7d67fc8f6276cfd85db3f59741ee2fb8ff65cd7d7aeb3ed9745f59f30ee476cfd53cdbb7cec8e89dcc7693ef5a176efb8be9afe8f5276874d7e2ff07a17717d5bd1fb7ddc2f663f37d65ecc6ec3741d91fd36e17b31f83dbbf65f6e7b (by decide +kernel))
    (s 198 (k 7 10 0x10bd8bfadfde7ae78df707d47db9f62f24f5cf45e76dc2e4fda4f61745fe17ae7b98ebcf64b707b5fdbe758b40635fa9e89ecc7e0fb23b85dbbee17b079cfb1db77ebf76b33d6e6bf43d95d1db8bdb3ed73acbf3deb5fd6faefb89dba760f39fddf42ecdfabff77eadedf771fb (by decide +kernel))
    (s 66 (s 48 (k 7 12 0x1f7627ef9d8cfc9679ecf6ddbb05a636d7b9aec6661db5751bac9b7adbbf57bec99736cfd4ffa4e20e9eedaff17d8ccc3b40eb267adc5f61b29e8fcbdf64cb9ba6ec7f64771fda3d97f57f27e1ddcaf63fb31ba9dd1f66f713ba2daf74fbf13f49ec5fd9f2875e76d7b85ec6661db575033267adae69cdcf7647b1fa0b6f9d9ed0db62eb57ddb466cd3ab9993af5b92db1757b3e7d9fb05b56ebb6e63799b (by decide +kernel))
    (s 108 (k 6 8 0xf3d6bfa4f57beb9b6debd6e2fac3b79eb9e6bebce5bdc4ed37b13f79eaf7d736cfd7adc5f5876b7d89fbee7debcedaf6fdb9eec17e1b3b7633669d5ccf5a4b76dd46cbd91bac59f36eda63799b (by decide +kernel))
    (k 8 11 0x20fb35d8bdb3fdafaef9f730f5af3ced8b69fd6bfb0e5beb5fd3744eddb6dbd8bfa4f4f735ee3fb13b5cd01b67ecf66aea26deba8df7ae976d8b6d7d61cedb62eb5fd33af5b5cd01b9cdbcf62facfb26fbcf52729e67d01b5fe9af4e72dedafec39db663d76fb5664cbd98b693d4fcb9d5bda26dfb70bd82eb3ec9bebfd6bfaff5eb6b9a0376dd98fb274d367d9db695d5cc89b61eb5e6aebd6d8b799b44ec7fe3fb07a2f33ede7b13d77db5e62db0f48bad7b4feb5fe276edb19e97e9dd25a0369fd3efc4fe2fad5f67eb26deb6b9a17b179876cfd4fc6bd49db5edfb723d8fd2bda0dc17e47b41f86dc1761748fe3f317627731b79eb5e62fbb754f719b4fec4fdafedba3faefb8cebcee4b799b73eaf74fb713f67ea7e5feade49db5ee17ac3b64ec075336f5b64eae6e73625b (by decide +kernel))))
    (s 126 (k 7 11 0x6beb5f5db6edd64eade8fda26d7fb17d83cedb85c93b5bebcfeb7b1f9df6abd3dc8fd49db5ed8b6dbd85d2fd79da9ee0fb23f8fcd7d77cdbf91d17b67db5f5afaedb55eadf63f70b91370bd28ebb6d276b7d79fbbe44ea4fdaf6c5b6dec2e97ebced4f707d8ed1f8bfaf5f61d17b67d896e2fabff7dfc5f5b76bdd8bfbcee03b1f9df6a1d49cf5a3f35ee3faf5d9afc5ee17af3a3b6cfb30dc5f617ecff8beb6eddbabff7ddb3f5e76dbd7ccefb5beaae89fbee8bebcedaf6d9b (by decide +kernel))
    (s 162 (k 8 11 0x16faa7a3fed7d64ea26d2739f5e729ee03735d46c9b96f3b6e47b1fa3fb01b83d05d80ecd6e3b45ed9f6d7d89ebbee8fb1f9f76bdd9dcf3b62da9f5aba89b8ffc1f5bbaa7ba3eb2644dc06dafa7dd49da9e76daff5df4ef5e7651d6bdb16e47b1fa0bf1fd83dc0760b4768bdb3ec4b699d5feae63eda364ad1dd41cf38cbf35d8fec4e5bdc16d7b6bdd76cadb79eaf66bebe6d8b6d9b5ce9f7d8b4975ebad5b6debce92fc5f627356d9368db74eb175eb237ce36bdb4debd65ccd792b6c5da3f9ae8fca795b661b (by decide +kernel))
    (k 8 12 0x3cf5afeed993aed9dfab7f8fda26e0faedf73ec2ed276ddd76eaf6ccbee7d89fb6f617695b53dcc760ff31d8fdc2f63b6cfb83eaffde747f59f713d77db3f4efaf3b6bdb16de7ad7f83ced9cfb05d5bfc7eddfae7a17689b76eb9f617693b6ee997d7baf5b6eec2fe0f256d4f6c3d79fb0f5df72bd91cabf6bdb16e0fb05a63b1fb79ec2e8edb3ec4b725d9ac65f67e937e0fa93b5efc16cfbaf5b76eaffd732f64adbbf5af1df5afef3b62db66e47b01a17b35b85ec4e98db17663436d73b49a3fb31b92db3f66bb0b9cf71db32ea566beb16e33661b (by decide +kernel))))))))))))))
    (s 103 (s 133 (k 8 13 0x56f6334de60ea0fd671cfcdf66bd9aea9637d9af4bff19b9dfc1eddfb1f9dfaefd48fd9f63f406cd76bfb8cea7eddfa83d96e9aee776bdd41c7bd5fdbd6e0f64bd4dfa97567e83b9dea0fd3f737b23d9c7683b01b59fd3f603b3bb35face4fdb9ed37b37f39fa6f4df709d9cf97fd07a9ba3b737fb1ec5ef1f679d9bfa6fc7f647d41f8e7507f19b83fc5f4e7ef394bab3b8eecbf63369bb9bdceed6f6c5d41ed56e7332673ec7e4dfc76d37b2da6fee9d77ece6e3f709b4dea6f727f29bc0ee4fd17b63b8fdc7f5dfb1f937731db0fcd760f74fb91dbd6dcbb4f9876a7b97ebd75eba23b9dd3bd3cc9bf5eeb0641dc76d07a9ff4fea6e59d3bb8cdcded17adb937eb3a3f687b (by decide +kernel))
    (k 8 14 0x35f5b7ea7d80fb0f5832de61ea9ee0b723b80ec269dea6f5eb6b3f8ecc3d92ed4763f6b3b84dc8edcf78fd61ebf7683ef5b55d9af613ee7b91faf7613f37907e83d59da7763f2f7d67427d07ab39eb68fb41ea0f66f6bdf59c8fd25dbd76131cee6fb3bb13dc274bfeb3f7aebbf613683b5bdc274d3b0988f673a13a8dd5bea16dfb6f5d39db0752765fb49e97fce7307d1f6d7b6ddc5ece7a8f8df2f766bae7b4ff9aed1720f4d717fcdf11751b507c636f5f39ecb75af71f96fafd907ed7d35dceecd36abb5eec8fe33b23a136cbb83db674d3297daf2df57f317603725b9dec97613737ba3eacf4d7f09f60ec2682cd7ba7daf75cfe8bd37eaf753f66bb9ddc1ee47687d9bfc97677e9fd84dc1ee5f6f3b (by decide +kernel)))
    (s 83 (k 8 12 0x3de92e85fcaea7ec8fe2735ed1baa9a9fabfb54ea6e84ea6f61b6dbb59ca9d94ec26e7bb0db47dd3fe47673d5ccb3fa7eafee176e7b39ea3e5fce7f65d07b45eca751bec9d3ddacee27ea9d4dd51f92eacfe87723b98e9dfd23a878e7a878df6b3b85db9fd1baa9967f1dda8fc97687743d86daf7613723b6eebd757beb9a4774fd9cfacee176dbb8fdc1756fef5d94fc1673dbd7653f31db2c89a9f416e27ef5d89fd476a3b4fb82dc8ed876b9d80fe0769ff47a0b66fd82ec263ddb0fe0bab9b95dae763f6dbb3dea475cb44f60f713da3dadee13a99d5ecb9b6ddcb75234b75cb6f5d50d4fb96eaf6a3db0ee176efb (by decide +kernel))
    (s 143 (s 107 (k 6 10 0x4dea1e3bebbe55dc8fd93b47f8bc5ff73ea2fcef693f77ec8e3bf9cf67345f59365fb55dd07513ab3b8beaaeccba8df3becefdf373bd62eaaecbf68bb43dc4ed53b17f44ebbfcef68dd60fa4fcbf6dbb (by decide +kernel))
    (k 8 14 0x7cec5f4f7f07b52ec2e89ea27627f17b3dd9cf5fbb13b49d9dedf7ebff6dea27573a73b4dc77b77db5757b26fcc7e2fd31fa7747f67bb59faff673ab9b3dcabb31e8bfe87e9bf54d23b89ec4f55b743f90ea6fc274e6e77ab98f7ec9d6ac63b17dc1f573eabb9ced6fe73ab9a636bfb85d967537e9bd77db6ed37a8dd4ed94751b48f51b18ed73ac1993226d2736ecd7a8dd49c73b65da3ee4bb51f80ea76a1da6f603e9bd76d43b35fb57537b43b4dea3ed3b723b64ece754b741f4ee9eee176b3d5eec27d37723d64c4bd46da3ed3be939b7713d76d05d39c93b65d9bee87b2391feb9d92ece63dcb9f5ed23b4dda3f557723da1fd17dcbb05d85d01983689b59da374e7f43d91face31db2ed0f6e7b (by decide +kernel)))
    (s 133 (k 8 12 0x25fb07a0fa9fd7aea27db772fb5bda27527ac3a036c9927a6bf23e9e7cf7691b4fd17f4fec67e77f07b4fea4f4f7f07d35d91eeb7b13f97c93d89fa4f4f7737b3bdbced7f66bd8bfc5f4dfb37f45fb16e83a91a5bf41d7ada26cef709d4efaf7e87ab9b3bfb6ecf7abdf35e9ee23dc5fc47b07b61eb0f643713913ac3f7aec4ee2f74fd61d37b3bdafee5ba9fd6edce765ba91b7adde75ebef5d36eb56d2369f91366fd4fc83a87b5b97bb29a636e593f44f6f3e83bc7dbd761342762faf5bb1dbd76131cec87a8b987677b62dadeddf69dd6ccdb913aabf55eaf6cefe77d44fadeddf74fd44eae7e0f673da7cefb4fd9af54bf3bf4ffcef65bb5bf6aecc7e8f6b3d52d4fb89d9ded7f6e7b (by decide +kernel))
    (s 73 (k 7 13 0x61eb0f633eb7b79cbff5fecafe33afbb2fea2fcbfb2bb7ee9dee27713d5ffcdedaf6fdd2ffcafcbfaf9f55d91f4a71ae4ffb0751f35edd3afd9dba5fd5cc7bba6dcd75dbb19b62ca5b95eb06d6faedf62cf9b5fdbeed1fac1d31d2fd8cdbf635eb5fe27316d7f6f9d4fcb7b79db6e8bdcbf65fb09b91fc4e6ded0fd1febfa2f6e7b (by decide +kernel))
    (s 53 (k 8 11 0x39f5afb13da7ec8edcf709b6bec5e7ddc1f53fed7f79fa3f5e7ec3a2f723d86fc1f60b6e7b6cdbef587aefb8bfaff60f717d47ebbf647eefd24fcd6e2f6abb91ebcf60b366e9baf3d38db2634da7edaf6c5b8bec1e5ffaaf57ff23d59ec5edb3b07b4fdb5ed5ba6ff4fd23f82d079cf6edb4fec8fe27b5fd82fc8eddf6d7f94eacfe9fe6ff94eacf66bef3ba7fc8edcf69fd65d23f62eb1753f6bf9e7723d73dc1ed53a3ff94e92f5e7ec5b47db5febff01d6becd7df76f3d13ecd7d87efbbc7dafedabab997f23f53f1de62fc0661dbbee2f75bb65ebefeb7aa5f95eb1771f6a1daddbeed7ff17b91ec4e89ebee62fc0661fc5eddf6c3d7dfbb76576c5d82ebbee476bfd9ddb5ee27b239cf747b (by decide +kernel))
    (k 8 11 0x27f5e7ac3d9afbeedcfa7bd7dde3ee2febfb6bea3f647ee7b73ec1ee9f723d7de9dfe2f6f5d6ad17f5fec5f587729b4edb9f62f366df7b13a2ff17d61fc8ed8b6efb83e97f53f35ed37b4ff77d23f89ce7b80ebbfe47aedf83da3f647f139cf689b91ecde77cf3d83dbbf4dff13f77ea7e91db9edb362fb5febef65bed7b73cc3d6bcefb9aeb5f633709d89cefb94dc5f57feedb77eb5f5df44f5cf701b73ebee5ffcbe76da26d7ba7bf3bfb9fd87a7bf8bfbeed7ff2fa2fab7d7cfb9e89dbbedb36c5d5fcfbf95ebee89cabd6cfc4fd7f6d7b89ec4f5ab6d7d62d05b77db2f647e6fd89db9ec5f747b (by decide +kernel))))))))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H1 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H1 :=
  Colour216.excluded
