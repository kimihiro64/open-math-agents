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

def initR : Nat := 0x40100000200000000000000000000
def initB : Nat := 0x209228248208000000000000000000000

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
    (h120 : c 120 = false)
    (h114 : c 114 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 81 ∨ i.val = 114 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h104
    · exact h81
    · exact h114
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 120 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h120

-- 49621 leaves in 410 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 107 (s 125 (s 153 (s 115 (s 96 (k 5 6 0xd9d97eca7633701b8eea07d03a7ff3eea4edab749d5bd4df3feceed4b715b (by decide +kernel))
    (s 91 (k 6 8 0x49eac691fa1750ba6bf80da96d57ab9d90fac6e0f66bd49cb1d3be99e94fa4eddf76fd41fac7d2727ee9ba63f9dd29adff29dadfd7ecff715b (by decide +kernel))
    (k 8 14 0x17768ff65d44fcd6e33aa99db695d19e9ffd3b6ab903735d35f9c7d3be51f4aebb7553689b4fdca74a31af4e7147ce3651d3fd9ff60fae1b4adc574c7f15d3fda86d27671d8cfce755348ee97aa18e7a9db36dc77603547543426d1368db97ecfe4fd19d8ac5bd35c9fb24da7f4ffb39f3bdd9ee7fb01d4ec9fb4eece7cef67fa776a5b52ebb64fec8ee47a87d8cdcbf4c7b19ba0ecd690dc8e33dcde8ec89d32fa2760f27ec6777db83e93763b24ed2baabb4fec8ee0fb21d8ec93b39eaa655da7f64761db32e96e39c9ff27c33bb3da67633ed9d4efc86e97b23d9cd9b6e13b4bd90dc7644dd46d53b31a33f3ff8cece7e0f27ee776b9b4eeaa691ece756366db91eac69cfaa644da07513f21d52dc4ed63aa99eb48fe6bb21b83dce7647f3bd52fc4ee036b5b (by decide +kernel))))
    (s 106 (k 7 12 0x1ff517eb1d55dd2f5532a756f456d0f6b1da6ebb7d632ded6fb0dd58dd37677f15b43dcef56feedf4fecefe5fb23b58d96ee5b689d5cd15d9cea96cafb3bf35fbb6cff3bf507eb1b5bda16e2ba89f4ec87a9fb15f76fc575636b7b50d9cf65f23e4fea27e47b15d9ddcb62fd996e77a8fd8aebbed13679b52ed2e46ecbfe27f3bd52fc66dc3b09f8cd23b42dd974dba89a8f73dd9ffc8ece769dd31d19f3fd15b5fd9b7603a85f36d23b3feafe50ca1d77f97ecdb456d6f68dd8aece691d9cf62b536d83693b (by decide +kernel))
    (s 118 (k 8 10 0x2c7677f0df2fecbfe1be93b58ec1e44c9fb90eaa64cea269ada275636938bfb3ff87ca1b55dc6767327766be77b8ced1fe0f286e2bb07f9dfc8e9aed2e4eec3642dcbed27685d8aeb66e0fb2dba3fc8e52ecfe97da7ed7f699d91ecbe4fd23da3e9f7d0f669b96da9765fb35d91da7ece7b4fa7f53643cabb6cdcff673abff54e9fee776b1d9cfc8ece3b4bf54d2fb49dae6d53b2df3beceee37a85b96ec6e86ca9da3fd4750f437e77719b83dcef49ff3bd8dc85b98dae755755eb6ec6ea4d2bd96da86a3dc37573b4db1feca69cdceee2b6b7b (by decide +kernel))
    (k 7 12 0x273b31d5bda7f53bf07f89c9fd8ddc67637b2db94dc37527f31f8edd1ed53ab9da3d07f52ca5d7ac9fb5bd83b44eb165cea1fd3f2c6cc76a9d52ece6d5772fb54ecbf57f4e6cd3b3590321767f41e8cece6d4b69fb8cecc69cfa1760f693b3fec37563731a0f2dee7770dd5bfcbf65fa89b83d07d39da4f61bab7b42dd76e5fa8996324e54db175272875eb5068ded9ee5f719da4fbbee73723b (by decide +kernel)))))
    (s 135 (k 8 13 0x62ec563de9ffe87f01d58c6bf97dceed63b6ff96dc575ebf1db5bed6fdfbb3bf8cecefd13b35d4bdcb6e6fb2df5cf9efd0f2de42dcbee0372ddaeea5f5531dfe776c5da0eac6e5b72fb94db86e5fb3bd8edadf56fa77f8edc7765b729b58fcbf697a97a97a978ef719d97c85b9ddc06e6ba7ffa1fd0754375bda0fdae96da8756fa79f54fd06e3b719d3bd17db5d2db94dc56dab6b7d94fdbe97fac7563b07b58ecafd0fb17a3b73597374bd8aecd6e33ed5ba5ecff66b74bd97dca6d57b07f35ec56d53a9798b735d5fd9dee7772fd8dc87d5cfbf6d2fab9f4cdca76b7a87b6adac765ff15d5bdc5eadf96ed0fb21d8bcabb3deaae5fdc5756f677b96da1f65fea5d52e9eed8b45ee5bb1bd9adcbe8aecafdaba7ff9fdceed87719d8ad15d83d3bf86dc1f65bf1bb5bda16e0faabf8bec5f5576bfb8aeaded436edb (by decide +kernel))
    (s 159 (s 73 (s 96 (k 5 7 0x129d8ac6dd94fa37e2f705d80cb9f8ceaa63fd2fd24dca6dcf723d82ec56d53b0df8ad19a536d5b (by decide +kernel))
    (s 95 (k 7 11 0x3fea9646ca5d46d239cf75fd42eceee77b23b73e997d8ba7bb90e9ffe2b717b76dbb76c3b01b8beca6dc368dd73fcd75db6e7d94ec67d8bb0db76dd2ee0ba71d46c57f73da7753ba8df86dbb6d0b729d62ebb6d2f72fb70ecbf633f2fd89dc5e76dbf6cffb15f73fb863fec57e97b43a33779d9cf997e87a7bb3fec56e2f6edb83d9cf557f19d36ea97c5fe9da47701b82eae761b697d8cdca6d3ba7fa2b6d5b (by decide +kernel))
    (s 92 (k 8 11 0x4874d3f21d6aeda6ccb701d90ec36e8374bd76fcbf50fed5b8cdc4f66bed5d4fd23b28e96fddba7bb97dc1f66bf2f8476efd3fc9f8a7767b86ec26a5e9ef62fb07b39d9c761b2a6ddb6b1d76d4ba0ba85b86ebb7d536d9b42ebbf4ff266e03717d9cfc1e76f9ff60ff05b95ec8e6adc56c93747d8cecbee474bf673b23b4cdc1e3efc1765fe99d91da16ce7a87d70ec86cfb6abb83ebf682fcbf633f73d8bdc8e76dcaf647356ccb65fb6ae9c67eca98fbaabb38e8ee3efb576470efc8f697b2ffb5760fa97b6aeb863cda7ed0ba57f83d13da4d0792f671d34d138f71e6cff73bb (by decide +kernel))
    (k 7 9 0xf7a65d2bd9ff4e3197e53e6db36ea1646fb5752f6a5b6cec5686f9ff653729d8acd5fa4dca75336a9b94ec57613277e53237553436e7369dd94c5fd54d0db97dac6e53ab1f42ea36d3fb29d2feaaee73717d83db86e53a69d58f9e755372ff86dc5f5fb41e2ffaaeddb6c5b (by decide +kernel)))))
    (s 163 (s 80 (k 6 8 0xabd8af9ef48717fd2b45ee63b5b92b45fec76d5d3df9ef4ef2ffddba73aa32ffcaf6abb89dcbf62bad5b97ed16cf7aab873527e37723b (by decide +kernel))
    (s 157 (k 6 8 0x76ec16cdeb9fe2bb05fb9dc66cd7a87973b19a2b30ee57739dacec66eebb35bacedd698dc5edfbb39a333f7673b0db42eb66b0dcc6e2767bd2ff9de60c9bd70cc1a9b719d8aec4ee73723b (by decide +kernel))
    (s 168 (k 6 8 0x91ea1fe33ac3b76ec4fdabb39f91dc6760bad5f91da16e93739d7ec65d55d17d55cbfb9cec67d876edb58ec16db3719d97d4dd9cd2fa476e7b (by decide +kernel))
    (k 8 12 0x43eb0e3deafee0bb19a133b750b749bb6ec1f6c76b1d76c77b70eaffd0b72db8ceaaf60b67fd5ff99676db66d7faabd83dc67587e77f97dcf76476e7b76e9dea4f90f5b36fdd43fb1748741756374dd32ea1ee5b677b96ea1f5dbf2fb8bec6765b3b6cf76edd8cfc5691da16d1bb23d76dc166cde16e47b29963b2db3bfb665ad97ee1bab1f76d15a0fb39d9edc668dec8ea4d9dee33b1bd16e90e5fdbb6e97b15a0b6d9b44eaffd3fa73b83ecbeb1ecbf6e7723b3bdc1f4ff6e7b19dc376332af4bfa7bb5cdca75572fecefb23f94d19d91d29a47a85b70dce7633f15a47f299db749b95ebb7dc3b0db8ad0dd91dcb6e5fb09d8cd1bb70ed3691dcb7653b1bb61e9dfe5f64fd4fca9d70c77b91d926d7fa9fd39dc1f65f4675c348ecef71bd3fd8cedcf767b (by decide +kernel)))))
    (s 63 (k 8 13 0x105d8afcdfe53b67f8ddca760b41766f685d98fcd689dd7ecf7a95d61dcd771f0cee53b67b40ebb650dc576bfe7bf83dc57637b21a83721d8ad35b19eca6e6f6e7b8aea975abb5bf8addaed4baa5da0daff67ba81b2feaffd4b715b61dc075db39f5435beddbb51d80d927587eed9b36a1a736c1d73fa9752bb6db98c338bf366deb2868ad99754babfb24fa975db17ed43216cf7717ba8ec1762b685d7ece19fbb05b62ed265cd0590f72bb3bed7fd7fa798af705d4fdae75fb41643dc4eeabb0d9dbb79fa8eb67d87797bbaec86bcfb0eb7db5760fad5af36c39dbb01ad756ebcece7dfbad5b2763bbb7c7bb40ea96a0da16d4bab9dacfd06d3fb6fb54dc17643456e2f73bb (by decide +kernel))
    (s 173 (s 43 (k 6 11 0xe7d97d1bf76ecefe2767bd89fcbfe5bb01f89fceedc3f1bd3bfbb6d43b1bf73dce6e43b29abfeb1db7d17b39d9c7627b1797f6edf8beb576776e1d5cdc06e6bb41d86fcd670dcbf6373b6d8b685b76eb9e62d15b (by decide +kernel))
    (s 53 (k 7 10 0x5af54b437627f2db8debd6e53b13d80dcd75fb366e0b713d8dc7bf86eb0eddb72ff8dec6f4936e7b9ae9c7587a85f52eaa6e5f6abd83d926deba859c3eed9b3aabb9aebf661d97ee2f6e1d76d17ae7ae7bb8ea7ed87b07d55dbb7e27a81bb0faaf553f39a0f2c6e0fb35b07db875872ae97f9dfd7f3876e327ef2f73bb (by decide +kernel))
    (k 8 12 0x46f57f66e9aec37563eedb27ead6d7f1efd3bb1bf90cabb82ebb644ec36bedbb75c359ee37f35d82ceda43687d54c49f43e97ee276c3b97da87563e4ff5fc7bf6ae99f5db6a9f55dbd758bad9bbefc6fc9fb35d62fa16d534bedfb30ee2f677d41e9c7553ec3d76fbf6d0f67789f683d55fae7557ac5f5cebf6ddbeedd82cd5a6b60fb43d97ee77735d8afa87637767d8dfdaee6bb13f90d15d73fca6ebf741d54fb8676e9c75dba5fbbedc275fb59ee376a5d70cc3d76dc86ddbb51d82fb66db3aabb6cea175636b1d70da175db67bb89dcbed53ae19c3b21b8acd9d58d05f96eb86dfbb2dd3dfcb750f72fb76dc4ee7762fb (by decide +kernel))))
    (k 8 12 0x44f587eeda1bad9f91dcb75c359eddbad9f6ceae7d7f3b7debae1b3dd9df673b17a0b366d57729d8bfce7ddbb29a5f6d9f7acc3b24daaf5dbb138ef64ff61eb0f5572e6d7f6d9d8ad23d6cfac682db864fdceedebaefd4ece7b33fa076771ded4ba5fb9dea8673cabb50ea07cd3a678ef3b6ddf3b765febfb3ddb0f4bfe5fd4fd3bb8becbec9fa7f67776bb42eaae4fce1d97fa7e55d05b4fe92767764edcf6efd61da96d83a7bf61ce7f5fea6753f73bb40d9aee2fa7bf62eb0ecbff01d9cfcbf5b3216e77719d8ceb16bedcbf5cf416c9fb0e9dddaedc3ae7a53a5fd9dd01b1edb9f677467573701f42db9f633e9ba2b6a5b7aecbf6532ffdcf67bd50dc07587abfb42ea7ee77681bb0eac634ce79cfa7bd97dcbf4f7f3bb5fdc37563f178f7eb1d3bfaaed8b739d86fc5696edde3bd3bf89dc6e61dbb6caf76fb (by decide +kernel))))))
    (s 141 (s 63 (s 139 (k 7 11 0x6cecdfe2bae7f60fc774bbe65f61da97587ea5d9cc7bb5fdb075cfb35d6cdce6d7fb15b39ecd64dca9b19da9756be7b91babf8f730ecbf77db44eb0652cc3f70eb56b1f9efcbbaa598772db94ecf75c36f5b9eec87d53b29b6cec569bdb9eecf715d2ceac6a3c77b76ed8e8aeb1661da16d63b159eb6b7b9bea074c7747d40ced8f76b1d76d1596f6a1b (by decide +kernel))
    (k 7 11 0x27f6cf27f6cf4ded0bb73fadfc7769fb15f82dcded6f6edd42cd98cbae1d5fd9decefb49f76ed37e571974ef72dbb3da17563a85a5b6d993f685d9ac95d8aea86e57b05f42dd26dfbb45d3ddc174c7e85d95c7bba1da1758772db5bdd1ec67a7b9dbb07b9aeaa66cfbbf65bb31adf6edbb5ed368eed06e6330f66b715babddf75171c7d3b0cf4c718f483b29b9af9eef1f69ff6ce9efe87ec3a9ba63f76ea66dc34e6d17b15d5bdca6edf705d82ec56e2ba7ba536bfba3da9767b4175b371dd9ad4da0b456e6f6e7b (by decide +kernel)))
    (s 163 (s 71 (k 6 10 0x2ff56b27fd7faabb5fe99670eaaed87715d2bfa27563277563526cef6edd6cdaaf5631de27ea7edcf633b58ea17ddbad9b2fda7f4afab5d44daaed176b1d55ca1b (by decide +kernel))
    (k 8 13 0x10bb23fa4fcb654ed2765b406d13723d34fade8eea87e5b2aedc3ec5b61ea37653ee7b4eda2f513a8df8aec16d57657d46cc3b6cdaffdc3ac5f58ca9d6afa475c3767bb7eadee47b0590b657d76fb16a5cc5dc7ebb6e6b689d58dbb76cfac5b61ed2ed7fb35b4beac6cef6b7da6ebb7dc3316d7fac39136edd3ce9dfd6f6b1b42dcb6cafa77f58ec16cafac3f76db66ce3a7bf24f9cf4f759ed6f59f513e9d837719dc1ec8ebdd67b45cb78d76e7b4fda57543e77d4fcb7963a9f96f356e0b526db330756f0fe5fce7b1de90e3bf8ce44ed2642cd98cba63f3bf90ecbf677d2fe93fcf7767b3deac7d6f6c3babeddfdcfb57a9b767d50d6bb3dea2fd4322f53b5a6e93b5df4bd7dbaddc4ed0bac3d5bc77f54d57baeeb17d531dfd53ac1d5bd81b5bed76ecf6d9d4fd93ecf7b49d62ed9e96d97ed4325ee4772fb (by decide +kernel)))
    (s 53 (k 8 13 0x54ea7feaf13f53ff4fb6aebb697daaf5dbec5f5fd17b6ceca639d19d60d9c757f6e7b3dec8fccf25f65f701d6acd9d73dafee5fad5d73d23bc1d6f93f6c1d62eaa61fd9dfe5fed5d8ceb9ed7f723d73ed6fc9f76f93f649bb3d93f67bb35f52cabb7aec0750b7059db1eeddbaa5d42eaae3dd2ffadddbf6c772db3debd6e2f73dd6aced9dbb2ffabda7f57f27f57f45ed2faf5d54d93eb3e9eed2fa9fb97dc075db3165ad2df6ccefbaddc8ecbf64fd73c8bb7aea5627c85a0bb2fd91ecbe42dd26e47b23d97dcbf60b72db80dc8f693ee79dfe4fd4fd97f53f4174bfa9f94b729d98de0ee5bb39f54d01f9ed23b97dac6f07b2ff97ea7f6d758ee5b64fd97fb9eddb6b7b (by decide +kernel))
    (s 43 (k 7 11 0xacecdec7e93fe6fe9fbacea57e87f17f5fdcf7647ec1a73f5d883b39faed6bb27fcbee9fa9ff91fc5e42fa7f62f1cee9fac5d5fd87ec77a83a5bef5a9fac191f717d42ea7661fadea7dafed6fac1d20fce6e5bb5db97d93ec9fb39f47cbf8cf75bb5becde5beb0fe6f5aeddba8bd9bda3fdcf65fd50c8ff4fd17b70ed87e63ab1b5be93ed8bb0196fe85ba6e93f4f7a85b20dc4ee5f76fb (by decide +kernel))
    (s 173 (k 8 11 0x3dee0f47767796fb4fdb3d15b91da174f713e3bfa9756f19ee2f6eff4eeb9fcf7b17b5fdaaf517b37d6cfaaeccbaa19636e7b9aebf6befb0ed1f6b1d54fa9753323f5636e7b5fea664beac6cf764fd4bc8f9ebad9d62d37b54daaeef7aedd32faae76ea5ecc76a9d19ca9d8bfdefd2fa63b2fddf6c9fb7bd3bdd9ed8764fd60d39d91d98f50717fc9f2c6d6f72fb3bea8673fb0f5db6abd4cc43b76eaa7627731d98ea7eddfa7bb91daff5dfa5bf3dfd9ed7faa1b73db8766b4bfd3fb35d97db8769f77db3decbfecf6c3b44dc8f6df41e4ffb0f53f53ecefae7f8aec8eddf677d3dc9fd0ec7bfb3da17587a89b5cc5fb50d23d42f9dfd0ba7bb5bdcbed636abd4fc9fd55d2fb4febd7d87667d3bc9fd3ddb9ed3b62fb (by decide +kernel))
    (k 6 8 0x253abf9dba9d943ab1b47db9fd8bb2df9beb9eddfe9dd42e97ed4323ee2f6b7d54eb163bea0e5bdac6cf7ac393bab1acf729b5beb8765b6a5d5bfa16e0372dd73cc3f98eadeddb72fb (by decide +kernel)))))))
    (s 171 (s 138 (k 8 12 0x49eae7e8fb239ebb37b9cda0758368bd77ca5f55eb0f53b69dd5be9fee6f71db77ecdf56f6b1b73d9ff5834dfd63a9dab7ea1d73c7fb50eb9f68f1ffe936a9d77d39b89da87543b47b47ed3fddf24ee5771db36ea2636ed37d6fe6392769bd4edaffe476d5b6aedafebf2df63b775d5cfceed87abf9abe6bd3fcb7ba3dd1f633f31fa3eceea1dc4ed1fa93d4ed19f4dcd5f5fdc8ecffb3bf86ecefd27e63d95d3b9576bfb83dbb6e57b07d4aea4fd6f6abbb5ecafedfa7ff9ddcef62711ee6bb07f44dc77657f23b5cd9ff5df4c7e5b51f5632c766346677fa4ee5772bd47d2bda7dc8edab6d9dadfa97587f09d5bd9fee6f705b (by decide +kernel))
    (s 144 (k 7 12 0x16fac3a1bab798756edcfac3987ab7a5ff05b3becbfe7766bb97ebb75c32fee0ba8fb49db0f56f2df65ff5bb73ebb75876b78d764fb86ecde5bfbb760323f6132df61b6e1d5fcb785f75bb4cec07d6fb0df76dd4760b66bb26ec37e0b1675cf693b97db9f60f685b82ecef603e8f9cfec1b83d0dd55cedd17dd6fd63ab9f3dfc1755766bbade8ffd8bf01d5cdaae49dcbed2f67fd52fa776cb68bd58d4dd4cdc06e7b39fe7bae1b8ced6f58be3ff97fc36ddb739b (by decide +kernel))
    (k 8 12 0x1abba5f4bfcaf557356aedc17d1fabf963b2fb86dc8fe5fa8fd9ded87d332e6ddbf07b8edd0f517b3bb6aeafeddf1ef603ad9973ab1b17fd6ed57b49f80c6bb77ea1677eaa6d2772fb89dcc760f4d689ec1e62d1db43ed3fe57b0797f73bb76eb6652fb0697dc66d57ac5facea3fcff31655eb9fdcfa93b5fdbb6e3bf2fd76fa4f5abe8ddadfcbfddb71db86da775c3f2ff6aec36cefaa1d77dcf64eeb0e62dc76e276d5d60d2ff4eedb66afc8ee03ee1d62da1754be85d97fcc6d73b3bf83da7757fed5f91dbb6e33739b9eed9f67ba81baddb875ab51ee0bad592772ff89fa4f65ff31a0f466dabb49f97fd2760bed9b97ece6adfcbf68f6c5b58eb869ced1e49d35d97ea6f4dbebfb9cdd36dab701b91db5752fa93b50d37da6d3db4eec8fe73e97987316e3b709b (by decide +kernel))))
    (s 73 (k 8 14 0x1df5c3a5f9abae78ef747b45ec1eedfac3abfee1da3dcaeec3b9fa3bb43a2bf079dbb07fc3d8dee2f6bffb7ed475c3b39fb3ddbfdc3b39f7ed4df4bdc77e8f73bd83d9cf63bf5fab7b5ff4eec77e73f15fcfd8ded8bafdd61ed36e3b76fb8bda7ed87a37f94ec16b7dd1fe57f5fd1bcc3d61e8deedf6b9d38ea3661d99ee2f68fb94ec17553476e2f22f4ef0ef4efe6b93f671d47daff5872e676f97ec87a53963a6bb45ebb7ccbac3b2fd87ee3bafdd98dc1e3de9e7ed36e786f731d90cedd6ad19b46e94f53f68fa2f685b32e9c7deb2a6edf665d61fbb67ee87fc7f671d80c8fb6aeb9e94fb9f6036ed953667b9debb75ab2fecbf3b7693ad5b50d05d5cebb6cbf72bb82e96f6536edd38eae7e0b65fb5ceac682fb569dda7ed2f72fb (by decide +kernel))
    (s 53 (k 8 12 0x45f5dfb17f97d6bb5feceedb3a4fd8bdd1f523b39d52dc568bddbf52fac1aa372fbb5db574a3ac19036a5da3c97b58ea07f0f25e34ea5fe27f7ffa3d87edcfb77d8bddcf65f76fb9dda7ed63ac5adf4bfe5fb6bb98ecbfd6313fe5fac5adf73bb5bd9df68faefba3ecaeedfb4df9cfa97d4bb1dd40dce7e2b717b52e9b758313ed03b5bf0ff9df603e8fb33db9f60b487d8bb1db52ec5eedf72fb61dc1f73fb17b5ff99f4bf2e7d6f45fddf667d5bea37d0713ed2f20f4cf3b752f793b97d8efd6fb4589f45fd7f30f68fb17a27717d95dbbedb3a4ff40fa0f52f2e6dcfb39f27ec5fd87771b3beafe36dcbeedf67bb (by decide +kernel))
    (k 8 12 0xefac5d97fceecbfaefd4ece7f8bebd6ccf6efd47d17f0decbecef6c3b7eea07dcfaa1d3bcb7a2f6efb86ecbfd7f67bb6aeb1676e99e8bda1f51fa33b73d9df49fec596f64fd62e99ee2febfa6fb17d40da765be8fe86dcbecf76e7d9bfa3f53b487d8ba77f8edcbed1fa5f8cbabf89f69dd62c67b8bdb0ecefb15d3ddd7fdcff13fa1ea7f66bb15b4eec76dcf737b84eb8658eb6670ceda43677d3dfac7e1baedb8edcbec5f75bb6aec57e6fe7bd8eecbee7760ee6fb2bd8ecd9d8cdcbed876c3d3dce7f3beafe9ddc4ed6fae789ff2fd8bd17da6fcdf67372fa5b677d73db0ee7728749ff19d4ee8fe8edcbed13abfb3dd90eccba7bf4ffa3e9decdf71f717d47d9df627e7bdc7d17b5fdcb762ff17d9bdbbed6faa1a33ec5d3bfc76e5f64fb3de9de61e9ee4ed9cf51fe7793f2ff53fe7bb44ddbee3bb3b93ff37f8eea8697da5ec37747b (by decide +kernel)))))))))
    (s 137 (s 128 (s 141 (s 85 (k 6 10 0x84eac697fca7503b4da6f386e0b4675c33b682c77b9ddca762bb2fb70fc1644ec1667ca5b3becef60f6edb96db6696e9ef66f72fd5fc97d46fa6662d966e5bb37963711b (by decide +kernel))
    (k 8 12 0x31757fa77f5fea16c83711adff2dd87d5bb70fb17573a97b76dac7503abfb4aead6ef7a7bd59dd4e9becbed4d97ee5bb59a5bb29b96ecbee1f681d96eca62cec66d1b6a7d5ada1761fe8df5ad39d9ffb87d7f67bb9bea1761f659d42cbfb3fdd4f633b3fb4bdceed9f6b5d9deb87e5ff45da6eafee23737b97ec47eafb37f2beae69decded4b6e1b97ebb6e5b67dd4eca5f46d3bd94d1199f6bfd42fc466ada0f52f2cfd733b6e33749da6ec47cffb3bb9bda976234de96dd4f68f22e60eae69be9fed634eee87697da5c85a33705b4fda2f677ea9a1ff39da5ec3e27daa646dc674efb29fa5dc3f67746768f64fb44ec4754b6a9b97ec168adafecfba77a0bb19d9bcb1d2dd2fd86d398f773bb88d9e7633317ddb665b87ecee5cdc6761f206d2f6c3b (by decide +kernel)))
    (s 165 (k 8 14 0xa1ec7fe1f23762f66dd52ca9a53b35d39da36dcf735d46e9efe0b743d94dca765be8df9beca6a1d9ced9f73bd5fec5ee67f45d55ccff3dea2e5fdc8f61f6e7fa9ed16b6fb3f67f59ee776bfd55fc3f4d7e9dba4dcd6dcfab9f9dec8e55dcb6e0f735d61ccfd9fd3ba5bee1b4eec87e6b2ffe67b19b9decb6ddb6fdb8fea37527aa5b5fdac757fa81b49eaaeea7aabf91da4f6536cfb40eaffd3bab5f96c9fb9afa27533537e8741f6dbabfb44ea7ee6b68db4ced37d63b35b94ca9b73dcb7653ec3d40daae42ea3758b67bd2fea2ee2f24ed7f69dd38fa5f5672e635db9fd8bab190b729dabfa5e49da7ed27aabd91d6dd9adcb6e7f6e1b9cdc3f677eb5d9afc5ecf3a89f49cbff91dcef47b2d694dc7f677b17b7edcd753ff23f7eea1753febfa7f4d6e77735d87dc3f51768dba3e9ae3bfa7f5732fe42daff67f24ee336d5b (by decide +kernel))
    (s 135 (k 7 11 0x115d42d45da1c77b67e9deb3dc8f573abf90b753b60ecbf62b68bb8feca670ecf769333ed03b15ad71eed53a7bd43c85b45dcbedabb43f3dfc8eeb7735da1fc5752faa9b97db9fe93b43953aa5b9ad37d4cde6f66be99a0f691d9afbf6e5b6abb91ecd7dfb41e97e9c7d833568adb9f687267503e6bd58ca5b76d2fb83ce1d7eda5ee0fb35f73fd875634bfd57afdb76dcb760f587dfb16fdfbb37b70daa6dababfd70fbb697dbb75ab21ec4fb53f86ecbfe7bb19f9acd5b59db9ee5fad5a7fed5d59db3ed0b73bb (by decide +kernel))
    (s 159 (k 7 11 0x59f5c3eb9f97f97f65fb51b82dd1f65bb2fb88ec8edb3b51ba8ecd7673f2df88ce1b88e9f75c36ed98b689d44e9f667daa6c93711d6cc7bd11c778af673d49dce765bf11a5baedb62dd6f60ba6bb5ad97ed576abd7eeafe7eeaaeddb6bfd5acb9faeed3655db86d57ab9d76ddbf6a7386e73b159ab719b9cec665fea4fdc36d5fa6ec47e1b723b96e96f567467573685b5cec47633b2fb40dad7557697b6aec56e0b73bb (by decide +kernel))
    (s 153 (k 8 14 0xb3ecd7e73b2ffa8db9fe6fb47f70eb0e5ffb0756b2175076bfa3372fb94eb0f5272fee8f4d753f2fe8fc9dd70fcbeed76e7b45dd77673ea99abb35d4edce7e53236e53b39d8aee269cfa7ed13abfba6ecf697db86d53b51bb4daff5c3ebfd8fd35b9cfb87673ed5a2b77db83eb0f57fea9d94ce7b97dcb6d83ae7f41ed5f67339eedfe9fb41ed474b36b3d41eae6d0b72fbacecf76af715da8edfed176bfb8cdceee2bb6ff5aea27e2b59f62b0fee0fb15a336d9d52eb0ee87b4da2b72db97dcbf553b17ba6fcb69bc4fd54d17f52da27553f19a5b41ee77ac5d97db87dab456d7f6abb (by decide +kernel))
    (k 8 12 0x20bb51f76ecbfe2bb2ff82db8765fee7b9cec575c3a5fba8c3bb91dc5765fea7d9bfcbe5fec265ceafe42dc66dc3aed98b649b97eb87673751bb5d9eecffb11f73fb07553a85a9b6e1d82d15b97daff60b4bfd7fb2ff73dd6ed7fa9fa6ff85d9cfc5670ec26d67a9f97f216e5f6edd8fddaed17737d8ce98fd6bac1acf1eed83a8bb73dc6765b267cd7ab3f52eb06d076e7fb0ea1662eb174ff67bb9bda5f66f48e4cfb1682ec8e83ddfecffb37f91d8fb4fdb9f58ba7bfa3da2f50b39fcf7e7fb62ec1e49dafed27aed8cbeb9973a85b73ec3641eae6d536e7d70d2df8cd39b40ed6f54b6e1f82d19d6adc56e5f73bb (by decide +kernel)))))))
    (s 126 (s 135 (k 7 12 0x61eb0f50b6a7f9fec7697d2df70eceed9f6d5d97fb0f63ff1db44ecc667fc16e0bae1d9dfc7699dcc760be85d61ea17e0b6a9d8edcb6dc3b3bb67dd66cbb6c3d42fa9fdc3acfb9dfb3f63b47ed0373dd53fb0f63f749d54fc7e5fea16d9f735b9decfe96fd46a5ec7fd0fae1d4bfb0ed73673d42c9db8eecd650c77957749b43ea17e5feb3db2fceee336edb (by decide +kernel))
    (s 165 (k 8 12 0x2af64b2ffd1bf35f5fecd7d876cfd4ee9ef54f6a1b5aec8667ec66e776d5b9aec7e60eb66d272af527e99b98ed6639d47d8ddc5f68f17662ea4ed57669b67eb6767f6abf67ed1fe8fb3fb8cda7757f6c3b5aecefd9fe93d50fc7ed43b1ff4edb56e3b6a7d5feb568bfcb7cf3a7bd34dad7e776cfb70dd67637ec3d9dcb9b59ea86ddfa9f8d7b3ff61dcaf58b6abb8decef68fec3b77ecb752727ed7369fd9dcb3b8cda4f5174c7513f31d6cdaaed27ad9d44ea86ebfb3ff8bc93b55ddb6e7fb5fd39fccfd57679d55ed7fe7f71792772bb6aea87557717d49fa265cd9eed7f6edb77ecef557b3ff61dace76daaf5b3731d59d3bd6adbb75aba93b61dc7ed6ba39d60e996d031efe6f6aba6fa5dd60fc7f56b67bf49c73b4aead655d97ed9f705b (by decide +kernel))
    (s 141 (k 7 10 0x1dbaabf67ec1ee3f4ef5db517623685d67eb669add26e5f71fd44fc7f67b6eda8faa18e76cfdc3f96fd0733f57f685b61eaae88ebb7e776a192f705b4eea7f52fe9fd61c85b76dcbf6bbb45a7f747a23685d9efcbfe0b719b9dea7670c9ff55d47d39fa16befb1756b27fd674eed9f737b (by decide +kernel))
    (k 8 11 0x20f50bb3997f753d86ecbed2f72fd4bf9aedaba5ff6aea86cd7416e23aa9d76db6650ec1667ecdeddbb379b3b05bc5ddded2fad9f82fc26e6faedd5feab66cdcb6e6b6abb84ec47ebfac3b55ec17e8f6abd50fd1f6a3466e5f72bb5aeaaf6cb711d62dc3755730fdb3731d5cfcd75532aeddb65bd41cab90b4c75dbe819b3aabb4bdc16ea3a979abaa9fc6db0f5ab166ddbad590b719b9ddcaf60fb1785bf359576a1d42da9f59f357d27ad5f50db0f57f731d67ec1e0bfd86d9fb35b55daa6d87aa9d5cfa1676da4f59fb3d9db2a6d67acfa73731d59c85b6adc66ec3b1df6cec2688daafe6f733b (by decide +kernel)))))
    (s 130 (s 119 (k 7 11 0x157ab1f74fb9f573b49b50ed1edabb3df8fdc56d9fae9db0dc7f583f31f53eb3e74dd36d9faa78f7acfa47f1fba1dcb6d73a85f5cea5ee3faed92fb4ba5372db52eaafd4fa7bd41db06d27aab8f7b5ff49fa0655c8bb5cdc56eaf6c3d96d23a47b3df98fd676474a6dab6e992fac3d8ada27d33ac394f6c1b87da5f59fb2f8b766b987b43f5cfac758748e3dfb56e976b5d50ccff53c3dd58dd1f68b67fd43cb5a1f2e6e57693d76ccfa8fa9787b2c6d5773fb (by decide +kernel))
    (s 118 (k 7 10 0xb9d5feaaea1eae6eaf6b9d83fca7633aadda1dae6eaf715ba5eaae40ecd75576b38ffb5da77eb9b83dd474d7f19d95dc37573ab9d61db86e334eee5f745d5ffa07dc3b0db55d11b9fdaaf66bab9ba4fab7693f43badecd64bfd27e534bee1f735d96d43d88da6755b457687729b4fecef5736c3a3371bb (by decide +kernel))
    (s 116 (k 7 10 0x59ea7f637acfb58db0e9de92e49ca58f7a8ba6fac3a93b37fa3db0f67771bba1d9fed03ad5963a65f67ec3ed2f70dd58fa16e3bb2da37b3bb8fea2ed9fb0fba1dac74cbf31f96eaaee97a93f86dc7f6af48f61f729ba8da36e6fb49da8fa8696da37e5bacfd46da7ed43acff9ded27e2bf37b67ea7ea3db3f58747ee3771bd3ffd4759faab9436b5d58cabf9dda36e7f735b49ec57d3feabd8ad3fb50ea87637751d88d23d50dcfed9f719b (by decide +kernel))
    (k 8 12 0x21f4e34b760ff51b3dea86e5bb43d46dc7ee5bab1a2b4a76a350fce3691d46da7ed0ba7ff53f9ff5b36c1d4bd29b98ea17d2f426d57a89f61ce1f49ea965ffb068cdc56eaf74bda4fca658e9cfebb1fecc7a7fa6b715da4eac6dc36cfd6cd19ba5ec7f52f715a93f1fd9afca6db3aa7a3373bb60e98fe6fe7dd60ea36e6b749d9afc66a2dcd763fa89b58d11b50d93f50b467513a7f97f67fd61dc56d1771bb67ed0fe87a8dda1e976d4f759b94ed4646fb863bed4ea1da06d67acff58d1594b74bd94eda7ea7707a7bb43b55ecf7e2b4bee6b70fb (by decide +kernel)))))
    (k 8 15 0x22fa9dd55d29d92dd2fd43b2ff8dda375c3f35a4beadd46eca7cdb749a73711da5e9b76b7729babda2f53be8bd32ea2f51b74bb94dcced87735d92d4bf8dccff39ecd7d1375fda5fc7f637697b5ad997513e85f0eea5ed63eb9b73db9f587a8db4eea8756b6e1b8cdb9f653f0fb84faa7543b19f3dfc6761f6a5da2da06cfbb4bd4ada368eed2fd1b4d644da87633683d2bfd8762bf49f88c89b54daaecffb25d46dc57557f19b4edaffe4bb25da5fa2698dd4f66b466d3fb11b55fd1f677467e376c5b95ec3f51ba99f92dc56a9ec66d3b72dd8ce9efd4369fa376b3b32ed276631e6db3b2fdb0fa664bdd27e634b6d27b3bd97d2db87d15b4aeaa7e6b1e75c3725b9dea4f71b69dd8bea5e38fc5f53f693ba5da1f4e324f4fb6e7d4edcd6e336b9b9aec7687ec464eec8ed676abd91d1dd87dac6dd3707b (by decide +kernel)))))
    (s 141 (s 131 (s 118 (k 8 12 0x7bd96ea0fe5ba97b4fd96f65beabb3fec77e4baadf9ada975572a6ce3a7ff4ed19b73dae7e4bb1991be9f95be9fd91fac6d13b41d54daa766b407563677b96f9e7553e739436abb62dcef6472174ff67bd34ca1b67fcb764be8df96ed1fe4725ed3f6b3b54ec97697ecfb42ea66d1bb3ff9dfa0ee57a7dd42fc07e5b65bda5c8db9dea0ee0b6cfda0fd0765b679d42ed76e3fb4bba5eae76b36a9b9ddc3ed53b0ff67ec3e96daaecbfb41f3fea0ed57aa9fa0fcc64adcc765baaba836b3d8cdc96d43699d9cf9ce8fc79d54c6b90bab1bb7ed67cd7466e1f747d27fcfe4fd9b750b1ee4ad83d8fc63f98d9fedcf6b7b (by decide +kernel))
    (s 130 (k 7 12 0xe3b4987bb4bf39c85ab7735da9fd765ad21d60dbf757fa85b73c8b94351ed136e9dadfd2f51be85a93735d9ded27dcf689b8fdb9f5cfab7bbeeb9e73eadec7b74bd96fb9eb8ed26a5fcaea5eb9ed6f673b5ceace7eeaded0b6d9b52ed07e47b49b42eab646d35b9aeadf66b50fe5b68dd9afd176c74b6e93747da1fcb7e436e7b58dd27693b3bba4ecd6e93b19a93b3ba6b6e9b8adc8f63fb3bba3ea3764773bd91d49d91fdb6e8facfdaedc56a1dadee5b701b (by decide +kernel))
    (k 7 11 0x16baa1a6bb01d5ac6bfa5da3751bb39b80fd06e77699d58ecd7dd372db54ec668ced06d43b21943b33b9ada175634b749fb39b46fd36db3a5bd42da37edbab3a97f2dba0dc06e4777bd5feb67e93a95943743b58ed2749b68df50fcd6d53a69a8f4b7db33f6e3b73bd67fd07673b4dba4fd0764be9ddb3c97d9cd59b3bdc3f683b25d46dafee33216e77701b5fec5fe2bab7b9dec3ed1fb39f80faaf667723b7adb86d7faa9d58dc7e54eac763b2dee2b6e7b (by decide +kernel))))
    (s 119 (s 132 (k 7 11 0x87ea27553537623f1ff4bda2766beb1d87fa06d73729d53fa3765ff298dbeb1b5bdb9ed43b1ddaddaafe23f15d88fc476b3f4dd88d17b50d9974f30cfd13a63d8ae99ee736a1b94ec96dcf6b1b3dea87e332dee73b1dd98ec7766f71fa236a9b73ec9650c97b5adb3ed1bb5bd88fcdfd576e7d50ed66d43b35b58db3f543b11953711d62fac75cff3db80c97b5ada17563f3fd8ac6bb50ecdfe3333ed6f6e1b (by decide +kernel))
    (s 126 (k 6 8 0xf7a9fa2fb2df55da7f5572e6d13b2ff8bd2fd4bfaae5cda7f5572d6dab717d53fa9f603e99d62db6688d9b767ff19d55d31b76dadee5fa69d92c97bb0ec47d2ba6bd88c7db5bdaaedabaa9d8edc7e8feaa7d2f446d6b6cfb (by decide +kernel))
    (k 8 15 0xb1d4ceccee3f4c7647f339c3699d8acb5a47aabf62fb86e1fb5bd8ad23b46eac6e53b0f94f6b7b88dad7633b2ff4beae74d7723b3dda375dbb19973b19f97dc4758baedb91da5edc3ab5b4fdd07693eb5f5ae9f751f3b662dc4762f5bec876edd96fc4765f237673f49a234e75334b6eb7f23b91ed4f65b6edb62d8e76833565ad9aed57685da4fc7e3eecbf65b6b190bb23fa4fc8f557b2fb96d9aedc3739d97d23daed9afea7aa7d97dcb6e53b2da2f4bea4ecbf67375bf91d9afe3f29e46dc46d57b3ff52cedb5bdb0756fb2fb96fc7f653f39d97fadee336c1d58e96ee4b25ecfba99d91ec8697d2db62dac655db8765bf1fa232d6d9f701b (by decide +kernel))))
    (s 115 (k 8 13 0x9bebb6a3cb1d70db674f7e99d58ca5b5bda974f7ac18e773dd84fd8e8ada7f4dbaa590b749daed09a7fe73b84ecef693715bc4dd07677e89d84fa6646e9cea4dd76e8bab7d94fd06c7dd2ed87aa7d5adcef623296a4d9ef533697ba1dcdf54f487677226e532d7677ab9b4bfc56a4dcd6e3f6a7da4eb3ecdbacf91bac1b39dbb74db30f67bab9f6cda96d0b67bd86ca7f9dfa864bda9766fb6394beb7ba4eab661dab7507306e2b719b82fc37613227563e9994f68dd54fd0f6636a5a23ac1d9ada9ee13a9db99da3753be97d58dd37623729b94eac65bfcdf563f11fa1dcdf54f43e9adc7ed1fabf94baa9b3fec47d87ee1b8eecee94c7ff84ea9658dadee2b6f5b (by decide +kernel))
    (s 122 (k 6 10 0x11bb49f80fa6767747ee03b43d58dccf66b723da2c89d54d3bf46ea66e3f6fdd44ea36d53f5da67711b98ecc766771db61da5f647eabf5bca9d46fd17e47b25b9ded6f693f2fb96dc06d6bac5d39ca99576a9d44fb0ee676e1b (by decide +kernel))
    (s 128 (s 66 (k 7 12 0x6aecef64b48f65b6e1b96ea97dab2fee5fab3b3dfa5f51b26751b2cedc3a97a47b25f96c8db58dc47553a9ba47e8db40ca9d70ca5b5fdb3edfbb2d8bbf1192bad5b82ca9d90c5bd54d3dba9e95fe5b6a5b6aebb64cc7bd82dacfe77b3df5cfc666af9675dbae1953657b52da0ed17b2df2bed67693576d53506cd7a57f53db3fdc3b2392beb18f766bd3bca7967679b8beac6a0f9e7693566e5bb23a5f70591b6b7b (by decide +kernel))
    (k 8 12 0xb3d9dfc4752beabf82ea36d9f73fd59cb1db3cb3a5b6abd3bda6f533567687eb1b88dc8ee7ba6b97feabd3bdcefe77acff8fdb3f59fa6b8bf6abd3bdd4f68bf3b99ff1fb1edd2ed6fb23f76eacfe83ecfdaefca6dc3b3399f50f703723b96dd0f60bec3d67eaceb7cb7b94dc7ed9fa89d59ccf99fb6df5bfb86adeb3ea1dc8eebb737da9ea574f372dbc0dc46ce7729da0eac697d679db68bd70db3f5c3eb1d76dc8f65333fe6facff70da0f5db73bb34d9e75572c7513e5dd2dfa96dc3677b3cebb7e3f669d46ea37563783b60ec8e61fd9ed9facfdbbdcb768b166d634bee236a9b53e9df4d7f23b32ea06b3c3bd17f9ff4e364df88f98f4d3753b61dcb762356fc5fa77f31c6bb55daaf63f577693446e3fa278d3f53b60eac68fcedd88dcfed9f697b (by decide +kernel)))
    (k 7 13 0x12dd91d1f8ffb3dba1fb87677eb7dacfca6acecb6d67ab7ab3f298db6a1d5bfa66e576cfd9ac99d42fa674e76b7b8fdbb6e0bf2fd2eea27e5b73fd8ed49913f11b88ec4756f6c5b67eb1696fd2698eb3e88da2759f22758b246d0b711d67fc4759fe89b62d5db96eb3fd57a89b55eb0e88fb16d53733b9aecb753b29e97fb56e5fb2bf53fc16e7b741d88fd67683f25b67ecb7edbacfd53dc46e9fb3bb8cdbb6e9fb4bf9ecc3d5bd49f82dbb756bb5df44d9efddbac59876c5d5bdc46e3f6fdb (by decide +kernel)))))))
    (s 145 (s 89 (k 8 14 0x35ed1f677b0d91ba9f93b66bb5fd8bf613a6bbadfcbed37b3bd4dcd5b67d95f63f4df5ab2de88ec96d37715d6afc7f63fad5b92d0db54ece694dceee7f715d9fec7e9ddccecfba9d9aba73d94e9afd3f69db46db3f537f15badec9765f1aee1b751d6aed8ed1bad5fa8fceee3f74bb80fc47613a9db46ec27e9bb5bf88dca6d07b0db7adae7573b39b74ec37d734ced3bacff95dbb753ff25d76fc7ecb7acfb4febb768b69db4fec7fd736edd76ed1eddbb33b5cec968fdc36e97707ba1ec07d3ba99f44cedb58ea764ddc0756f69bd9ac9bd83ee5fe6b67bb17ed4767b41761beb99ab44770f75bb80dadecd76e7d7afd0f50fb4bba1eceee036b1d9ace7da1dbb6e3f73bd73fca76b7f3b937ab1b80fadee6775dd80eaa6eb3b51adb407e1baf5b5bdbd769763fd5bf92e43d0dd6ac6bb9ddd2764b4aee4ba8df94d0d93b26ed9f70fb (by decide +kernel))
    (s 85 (s 131 (k 8 12 0x19f70fab7b58d17d46eac6a2dac74cf717d39fd96deb6cffa9ebd751bf17f4fd5399f705a03693d54eb1696dbb6e73aa9953ab1b95ea7f6cb517e736f5b67faff527f11a3bac5f54c97da5eaa6e8b72db76dd5ed07b2f97f54fdebee1f5fea7e76dc475c3af5b74d11d76d9b759ff53dabd8aee736cfd5fed4f62f33ec6f663d67f99ece7767d8bcb1d76ccffc3daff57faedb76eb3eccf677d4ffc36a9cedfabdaa6e67733da9fcae3bd2bd31ecaec7de3f6b7e77b39d9af603f118b7b0199f725d5cf96fd0f3b6d536edd62c6b92f70fb (by decide +kernel))
    (k 7 11 0xe1d67d7df6ad15f50ed1f65fa6bb94ed2641ccfb96dc16db3b37d8add676b3ab1b88da4f4bfab9f5bd2dba2ec46e9bb2df5bec46d27296e0b73fb67ea8756f711d76dc17e23a6bf77dcbf49fb5bd3bdb574afe77fa1dceee5fab9d70f9df5db725b96da5f64ba5bda1d966d63446e0372fd88c6bd92faa76a7701b92ec368adc47563b25b99db87e23b15fb3e9afe23e6bd92dcced87681d41c83da2cb7d74fc5f507f25b1edd2ee6bab1a4bb5db35ec97e97673b86ec56ecfa8dd62d2bb4bdb3edeb70fb (by decide +kernel)))
    (k 8 14 0x10ba6bda4eab7d9f72db96e8dfe3f71fd5ce9c6e7f66bda5f93f537733f80fc7f56f4ffe0b68db3decff53772fd88ecdfe7f70db40ea775636b1d92fade46dc26e5fa4fd92d997673f39d8bfc5633dca749f677d4bd9b6e53b49b3bebbf63fe7bb4dc99bb3e9af59fe9bfa9dd5ee73b159c3ab9f94c6bfa5dcee99dc06dcf711d76fc17deb25f4e745692ecf6debef5d35fa6e9dd01b67dc174f7b6b937705d84ebd6e7f69bd92ed0ea5dbbee87aeff7ad2bb8fdbd7653497effb2fb88eceedebb4bf42cbf91fa9d8f368fd7afc0688da6ee6770fb (by decide +kernel))))
    (s 97 (s 135 (s 157 (k 8 12 0x2df663f2ffa1d29d8afc4767f743d8fdc3676da9752fac1b88eb568ad9af54bac1953743d34fb0697cabdb4fb0688da5eea772fd60d4bf88eb0688ea1f65f6cfb54dcbf5831e75ab689d55fc46e2b68bb8aecf76e766bf40ea1e73dcbfe2bb43b46ec46e2f701b40eb07e87f21d80ca9957b49b5beaa68bfc07667386eb372fbb6ec76acea06e67aa9d2cfac68adaaee236f5b4aeaa754f719d40da9f603436d9fa85f4ed97f5abaa9b98eb3e42d9e6d9fb4b99faa9b55db3f6a7ec5d76d4fd86d1fb9fdb175db4aed2f6fdb (by decide +kernel))
    (k 8 12 0x56767ff2f957b29a23685d39d1ff53ed7fe2b729d39ec7ed1b66bd88faaee0bb29d88dcc684dbbed8baa9d88fbb6ebfa8594ff05f88d1fb7edd074f323697fc57557f11b8aeb3f51b715d8aedbed9f2aee2f6f5b7aeb3fe03ac1f52ccf953711d98fc4750f15e67da16e5fa79f8adc476ef3f759ff6bb67ea9642fa36e23b1da23b1db17679b4ddbb7517b1df8fdd4f663a8bb8efb0765f26f687717b7addcf603ec1d35fc96e8739ee976edd98ebf6e23af5b8bebd75fb446cf36bfa576a9da1ec5e8adc07e63b11f7edd2f4e72a7623f31b88ea96e57b11f8adbd6d57733b (by decide +kernel)))
    (k 7 12 0xcfd40ea9636dc07e0b41767f743d55ec46e77a8f8d7b4bf88cbfbaded6f4d774bf52eaa762b6abb27eceee5f701b99dd07603f05a73ab7d82dcfee23b09fa5ea9766b4eee2fe81d4ec8bb80dccee3f71dd80d09a3ff5bd35d4bf9aed8ea2d1fb35ed2fe9bb178d7f1da3f709b73db076131a752757fe93b2fa23f37b42cb1d67d37f9fdc7f5dba85ba5dd2f5dba73d94daded17236e0b6cfd82fa3f693457e135f764b4fee236cfd8aea3ee5b52e7adaaee576efb (by decide +kernel)))
    (k 6 9 0x1abafdd76da875dbea7f4eea8653fbb7cf772fb8febf7e23eb1d50ecf7d4f705b97eb575733f6ddb6b7b74ec17deb33ed3bb0fd5fcfd97fae999fe9dfa4d9c6ddbaedd86db3f53b725b5cd07b (by decide +kernel)))))))
    (s 115 (s 141 (s 97 (s 125 (s 91 (k 5 6 0x21766fa95b3bf9ff5db6bfd76d67f3febb765f71f8ef693b8fea1765fe4fb98e9fecefeb1b (by decide +kernel))
    (s 179 (k 7 10 0x1cf4ffe53d4dc6fb3fed1feaf36676c27b8fe94e65cedd4bda674a7e95da6f91ecff6bf89f6d9d8bdc67527f1f9b326f537a7bf13dc674af24e27d9bed2bb578f737752bac1b4aeafe3dd93ee87b29f8bd9fed83aa9d3dd997563729f9aec7ee9bb29f9acd9b60ed36a2d1d9db677b24dc7f563b47f49d2fa3f13ee3fa778cbb39f8cd39d70da4ed7f71fd27fbcf5c351fe3f4fecdf695d4dc278e7a39f4ae996cef6c1d27dd6f58345ecff633b (by decide +kernel))
    (k 7 11 0x135d8fe9bedbbb43ab7a53b3fd9ff6b7b2fbbddcbf63f4d766f57fdb3aeda5f77bb9aeafe1bfaa749f715d4af9fef1f677b58ea4e27fc7e3bea4e8fc6fb4eeb6644cbfb38eb7638ea6fd93673d32d19a2b256cff73fb9ceaa649fb668eec56e2f721db7fcbe47f95f65b14f4ff71fd3fc6fbc7d98fe6fb15d5fdc6765f735d8fdaff563a7fa6ff5fb60eaa7e5f77bb84ec7e8acd99db63ecef6f5da5ed6e4eeafedc3a93b84dbb7553f45b9fdc77687a9db8acd9a2f649b (by decide +kernel))))
    (s 130 (k 8 12 0x13bd99d3d8e7f21d9ed3b90b6b7d9ad15b58ecdf517759da1d5b9b3721d76dc3f65f33f66f741f9edc36ddbb0dd53dcefd1fa7d97fe93d5fc49b5bd2fd47d2fdafcbfb45dd6ee77b5ff4aeb86a2d0dd53fadee7f743b53e9cf553366d1fb15b9bdc66ea7aabd8af9ffe77737d4aeafed1770fa6fabf927a77bc5d93f66fa85bafecde3ffceeea7b0fba1dcdf623f0db89da6f5971cf56f1ded37b0ffa9dd0f61b4fee33b5fab757f69770dd49eb2ed5368bba4eca6a1fcd69aea5f6a7f49b87daa762b4a6a9eca7d4bb15a93735b45dc4edbbaada33f43d87dc8754b1ff527693d65fc66d17685d54c5df53e9de39dadee13743d4bc73f8aed27e6be89b39ea5fd2faedf8aea5e9ad98eea7689d5ffa2762b26ee2ba7ff65da2ee33b55d9adcfee7771fb (by decide +kernel))
    (s 122 (k 8 12 0x277537f17d87fcde47daa761fa6dd86daded3bb35b53ddbf687e8ff52ed0e52e9fec8fa6591b6bffa1ea3ed3b70fd98fcdf51f6a7b99d94f527e9d93bacbb9aecc7eb768dd6ec9dabfe6dd9ccbff49fcfee87735d6efb2f693731dadd9ef57ff3ffa1dc46e5fabfd44e9ffebf743b4ee9f6e27729b3be9df527663d3bca7b9deac765ff4db44ec4fe5375fb99ed37e772df6274ff56f446e53743b44eca7e731cf54baddf4ec57ba6eccee23721d98ca7f87dcd6e3f711d86d37d47dc9763fb3bbafdc374fb44f69bb0db9ddcbf61be7dd3ffafebdda2ed536bfdadfcde3eec4edc36a7d3fec3754f737ba6ecefe2347ed6f715b (by decide +kernel))
    (k 7 10 0x159daffc97e13f2fd92eb3ee7b436d4fa8fd92fa77633f11baddafee63a8f90be9dd52fb3e8cda17537f35a33446dc3a8ff45ecfe67dcf686dcdec77a8ff44ea5ec8ec66d37755d8cfa9f6cff35baeee2f633739d9add16e2369ddaffc6653e9de1dfc6753773bb86dc7eea7a7bd42c7bd44ccf953663d4bda6ed03a6f89f49761f47f61b25fd3777b8c76a7ba3ecbe58fcbf53729ed17b35f8fd9dee276f3f (by decide +kernel)))))
    (s 91 (s 77 (k 7 11 0x69d52fa0646cefd9cda9760b4de36ec7ece770fd94ebbee0ba6dd3cd41b8fda5ecd3aa5f8fec275df66db8ad9cf503ab9f4cd29f42dbd7617b39b58ea07d231ced73af5d4cdca7d0b66db31ec168ff98f4efb3fa0b73db31ece67afc7f60b729b3ddd6f4bba95b7afc7f533aefbb1dc56d4f673d31d09f98ec47d0baeff8fca5b79d9cf54bb1ffa5d9cf62b705b6cdcef66347fe3faa5f87dbef5df6edb (by decide +kernel))
    (s 157 (k 7 12 0x21bb0ba6ff0bd86ca5a3f71fd3bc838d7b5f9c3b3fb83fcc769320fe6f71fa2b71fd39ecf6d33a91993f1da2b66bd9fedcee17b1fb94da9ed4ba83f9bfc5760f6b9da1ca5d3bda9e8fdac6deb6ddd8cd43f6cec365fcddd5cfa9ee6f6b9d52cd9f58d19d52ed26e2b707b8ce9fe3fe9f6d231ff4eff07d4bc9fbaaed866eed26e7f6b9b42eac7ceff49da0f9ee8ac6bb52dc7ee0b6b9d3bec2fcefaa5b8fda475331f64acb9f87ec374ef731d37c83b4ac77d5cda96e0f6edb (by decide +kernel))
    (s 57 (s 177 (k 6 9 0x83ecde2df9eeb9d07d49fb6757f707d2dcab8ef71dd85cb9f84ceff53dd0ee2bb07d8fdc2762bb07b49fbbee0fa93f3fcbfb83ebd7de7a85f84da9ec77731d4fd07f99ec1fe6f416e6fb15f58ca79eb6abd4cea9eddf683b (by decide +kernel))
    (s 197 (k 7 12 0x5fea9e9bfc3766347ee3fb07927e7df52d37d9bec1ee3b677d35ca7a3ff1fd6cd19b84dac75c3705b98ec7fe3bab9d31fcc6e0f6edb94ec4766ff15b8aec1e94ec7ed2771fd52e9ded072c6e7bb1fa6ff29d9fda9edeb71fdb3ec2685dd0f613b4bb76c6bb84ec1e84ec275b3eeda0f787ba1fc27653eeda2bb09a0f06ee7f707d8aec26e67693b98ec1fe3beb9f94ed2fdeb745d40fc26d4f6efb (by decide +kernel))
    (k 7 10 0xffb09daffd0f66ff05f9fda9ee0bb318d7aa7a67426e3f731d4cec76db3b43f8efac75c3705b83dc7750747e5ce93f61371dd5ccedb35dc2761742f5db41ed2fb1dd9fdc27ddbb43f83d86ed27731d83fae7d03b09b53dbbed4faf5f5fea9e9bdc1e83ea4fe63b1ff1df9dee0bad9f5fda47653af5b53ddcedebb31d9febd6e3f729d8fcf5f76ec3ee7fa81f53fbd7e176efb8eebd670d07b35da9f6173bfdebb15f85d3ff98eb8699dc1ed63aa7a0bb15d85cf5b3fdcded0779fb (by decide +kernel))))
    (k 7 10 0x93d5cea4fc776b9da1ee2eddbab9f36dae752f50fe3b731d82ec26cdbaf5b8fd9f754b41ecd773fda1c6bfa1ec2ed0bb33d8adc1ee7fad9a2ba7fb9bda0ed27a85f36e91fcdba838bb691b53d9bf4c7ab1b77fb876bf1ffe0ff1dd84cb19df683b70eca74fbb15b49dc175b36bfb83ea17e0fa5dd8ada46d4f693d42e98fc776e1d4afca7543a91a2b693b82eb66d7f715d36c6f923ea7b83ecdf4fba9fb82dcdf62beb194f3d6d57ae1d58da9e77da0ec97763b (by decide +kernel)))))
    (s 85 (s 157 (k 6 9 0x4fecdf60f1fee53ae197ff09d9acbff3fdc56e27a95d46cbfb6cda5f627f07973eb1bafec1fd03b3599767ff3fec56d3fa73f46eafed3b677d5ccb1b7adc1762725f69bb0b973e7fb3feb3ee0f6edb (by decide +kernel))
    (s 137 (k 7 13 0x457653b15a0b691d94d199db69fd4bcedd77fc3e87ea5eeafa65a2b1fecfb67fd4bd0fd3bda96deb306dc3a6bf77cb1b3eea7fddfb29d45d9f7e7366bd3ec7ff4fc77d11dcd74ffeef8cb67b8e767dd3ffa7e32e9ee3bdaa6cefab1f7aec3e94da5ed6b69fd90ec1e7ac7fb4febb74ff61db77ed5e58fc3ed3fa7fa4b6b9b94ebbfebbb05f7ad43b9cec567ddb6766bb15b77f94f4f71ded436f5d83ecc6cefaef94370da4b65bd3efaa7e67e89f3eea76cfbb15f3fda4749fe7fd3efa468ada4ed176bfb (by decide +kernel))
    (s 57 (k 8 11 0x52ec77e83aeff8efbbf4d7a95ba1ed063bdb86e0fafb93fa49b77ec96d97b0fb84dad6e4ba83a13eb1b7dec1e92ccbd83d0fb5cda0f53f3efe7bab5f77d9ef59f2fee6fb37d7afd56dc3af5a876bfd5fe9fedf7649b8bebefe8fafbf4fd9ef68fefbf5fdbef62bf35d7afd0fd3f42eddf767b60e9ffe8fad9d3ddafed436edd5accfd65dc3eec76fbd86c91a6fb0df7dce1b8bec1e3fecdedeb707db1ecde7ddb863ee9ffdeb649b7dec57527ef5d4edb665fdae753b2c64fdc77563ae1b9bed4e77d9af57f32e9bc9fd99dbd6cff767b34ebd7cffe93d82eb86e2baf5b5fda86ddfaa9d99fc1ee1f79fb (by decide +kernel))
    (k 7 13 0x32f51f57fdebed9d27ecf6d23b29b8acefb36ecf7d73eed99743ee33b05b76eae7deb52e58ebd7583715b83dae7653b0b9eb6efd3bfafea5da0f5971ffca7a8399727ecef33f57f70dd5cfa969cdaff69764fb58ea974ffef5f60dc2766be938fbe9194b2fee2b6fbdb3fa5ee0baf596bab98fff37b58ecde41dc6766f417deb32ee2baf5f6ceaa7d27b19f8adc16d7f6c1d7afc3e9beac66cc4fd9edac749fa7f97f715b84dbbec97763b (by decide +kernel)))))
    (s 95 (s 157 (k 7 9 0x27f543b25f8cc9db3bea9eedfb19f9efb3f5534668fdc36cdfae1d3ddb8754b68bd3dfca751b6a7b8fecd7d4bea5d9cfc7e6eeca6d1b69db7adcff653f29da4d3fadf67fd9ed09a532a6e2fa73f3dfa3653da17627aa9bb7eaa64fdb66e33a81f4fc7dd8ced56d53b1fbbcec7f4fff49b44da96e2b705b (by decide +kernel))
    (s 77 (k 7 11 0x20751b45754b737d9efcf750bb25b9fdb3fe7fb25f94dcf7627b1fb86dcff543f1faafb3f913b67b94dc46de76a5d3deca751b6a7b8fea37d3b6f5b8bec57d13ef3d8bc9db6ccfbb8feca68fea97d53719d52fc56daba81873b3fd44db3fcffb19f8ada96c6768dd8aecdfd1ba3bb9fdc5e50da37517705b (by decide +kernel))
    (s 137 (k 7 13 0x3ded7fdf7f49d82d9df4ff75ddbcfa9682fd0e8aebeee33689d5aeca6e2b386e23b5fd94dd2f697b49bc5dc1f687729d97cfbb77dca75eb3bf6af41e98dd0f653f29d9adbd7e3f70da4b6f5da9fa274f7f1dd6cd9ef5034e74e724ee676e1d49fcd763b206e2b6efb3de90f47745749f1eed27677b50da274f7f33d77da4f51b51f62be5bd27c93f44c7bb7ddbd694da2762ba93b82d9f7e6baefa53e8dd77d29faedc6762b705d54da46d13b318ffa91d49dc56dc368bb (by decide +kernel))
    (s 57 (s 177 (k 7 11 0x4575dfa91b82ebbe84dca75eb6a9d3ffc57ddfacfb70dbbf59fee1d9cfe074e3eefb0f637ba3ec7e70ebbe49dbbf59f719d7dc9db27dbbf497ee1d2aeb87e0f63bb8be9eecff633b70ebbe53ce1d44d93fd4fa4bf1bdca74f7b17b3fdbef53bafbf79da4f5ab4ce8bda4f5c361db91ec7f49765b913a4ff8be9fecf7633bb3dc57503e4bd46d92f51becbd49dc1ed27b15f6cd23b8aec5fcf76a1b (by decide +kernel))
    (k 8 13 0x115d52fbbe52eaa7ebfaefb8eda4f653ef5b9eeca677ea97e2b6e1b83ea4f60bef3a33719d9ffa7e67faa6e6faefb9aeb3f67fe9f9536a5d77dc76deb4ff67b3be67fcff6bf51e8adb86c6771dd84d23da6fbeed13a7bf79da4f5c36a5d8afbbfe13a93d7adca6d4fa899e76efd8afb86c9374dd52ea4fe673bed53b09f8ecfbf7ad29b7dea4f4ff456dc36f3867767b8cebcf4ff6c9a67b1f91b709f7acf5d36c95927ee1b50da976bfeef913b29a2b386d4fae1d49dbd6e1bacff8aca9d48dc5761baef99f6e1b49ea767ad8cee3baf3a93b15f8efbeecf7aa78ffb15f70fa4edeb71fd70ec57deb6f5d86dc7762f38683dbd763b3867dd876d27a9d9ebef5d86dccf62bed9a0f73fda3d19d8ad33b7dd8ceecf6f5d86d25b46eb869eeb874dbac9b8adbd6d4379fb (by decide +kernel)))
    (k 8 14 0xa5e95f4f7ea9b7aec1e70ec16cf7af5d45d87eedf717d86ca7d86c8dd52d05b54da4f4dbea9a13a95b70fbd75c3b17acf6a5b8ad9fed13aa5f8afcf7527b37d52dc56e136efd86cf3b98eb868afd7f6536f5b70ea27d2745e50d1fd84fb8645dc16c9f6f5d4eeb667ddae761b707d86d4bb9bec17667735d8fdc7f67b75fd94da0754b2e64efccfe3f4f684eca6e7373dd94d1fa9764fb7aeb863be9fe7aeb862dd8cecefa6f9973cf4efa33b2ddd9ecdfaa1b83ec3667fb87d17685b4aea867acefd8cc91b82e8cfe13f17db3da96e13b07d49fbd6cdfaa1f82db86e2b637b (by decide +kernel))))))
    (s 103 (k 8 14 0x13dd50ed8ed37427e77b13a0feedb50ecf7e3fb63f4dd09b94ed2fe53b0fb8ae98fe2bb53b50dc4ee0b6a5d52ea7f4e76a7a2768bd52fc2f6132a7d53a7fb84ea5ee87b0bf70fa5e1bdd8ee93b41a17e9dd83ce1bb6e9969ce926e13735d8ed09f92d9cee13a73f50d25a276efb8fec1eb1fb8746747f60f43ece7743db7f9ee39fde74d7ea7aa7e9fa1f697d50dc4ee0b6b5b8ae9ce83fc1f677aedf83fc6760b691b89dc1f61f3b763b66bd4ffc3fe276f3d83d3bb52db06d4bb0dd98ca9d45f9ff67f737b8fd7bd31fa9fe2769bb25ec1f627715d47ec26d13a8bb52dc57617e8fd8bca9a1369bb77d9cf53726f51fa4bf39d07b70db87513e6bf4dc9bd53fc3ed4344ee0b6b1b (by decide +kernel))
    (s 90 (k 6 8 0x25f613a89f39dc1f673a81b85fbee64d9cf617ef5f38ea5fd3b42f5ebf0591369bb46dc7f4e7a8ff4eda96deba978ffaef9dfb63b25dc7f4dfe97d3fdc4ed1fa7f8ffa65f7ddc27613aa1b82d98f62f42fe23b09f8fdbbece7693b (by decide +kernel))
    (k 8 13 0x4bd89d0b933b1fbb1ece7ddb693d47ec2fd13693d3fc9f93b69bd8efcc676d876c9fa93d4bdc7f51fb29a3f24ecefa9db39da3f53b26ec67673d52ed26e7b5275eb705d8fda27d4ba9993b70fb47ea27e17e9dabfb0bf76dc96cd7a89f52ece753f69db4fec7fd13f05b8fece68cfa976831bf4ef5669cdc2ed4bb05b76dceee2ba97d84fa4ed3b45765324fe27efbb89ec57e13aa1d25dc57627693b53d05b9cede763366ff52fcefd4bb07f98d98f54bb05b9aecc7e0f713b76dab6e3bb15d85c99f7adc1766347688ea4fd4b3d6e63b1d9eb58ec976fbd4aea4fd7370bd9bec47e2b70bd88ec2fe2b693b7ad9bf5f75f649fa96ce76a5d85fa6763faa5b82dce7617ef5b9dd9ff53f2e74ffe9f9276fbf49ea97e0b6f5a276c1b (by decide +kernel))))))))
    (s 135 (s 97 (s 101 (k 8 13 0x7fd4ef9e751325ee3bb43f39dcbf517b3bba4ed2f557e89ba1dd46ce3aa5f89ea9ee7b68fd3fc9df46e9af53b68f94f733b4dec3753b2ae70dc37677f51b8adcbf583b35d6edd0ee53a99da1da5f647386cfbaa9b38ea5fe5ff43a671feecf6c1d92fa5f6eb4bfe23b25bb4da5f4d7a8fb91dcd754ff3bb60ed0fd1ff33b8bdca74dfe8f99fb35f27dd2fe2b22761b2a6d17701b55ea97e47b61d99dc5fd4be9db91ec5f6534ced13729d91f9bed33b29a67e7fb77dd6761beaba87f21d44ec7ecffb33b77dc0754ff0dd67dcee99d17b37e95e47d0d917705b (by decide +kernel))
    (s 157 (k 6 9 0x22bacf8dff15d3fdc574ffe8bb9aeadf4fbe85b9fe9cee8747ed2fb43fa1e8ee67fc5635dcbf67f681d9ad01fa1fc5ed4f68bd54ed3ed17aa9d9fdc7ed5bb17a8769bb (by decide +kernel))
    (k 8 13 0x153b4ff54ecc7e8fecfd4bd53b8fda7751f3bfe9faefa4b6cfda0fcfea1dc8ee4bb13fa7ed0e67d1fa476f3d9fd8efd13b1ff92ec4ee4bb23b77dd7763f48f6bba9b94f50ee7f6a9d42d43f5cfccf647497e87276ddf67bb4eec8f61b723d4ddbcf51f71ff8fec8e8aec97e676efb4eea7755bf15d3fd9aee4ba9bb89da2eed76efd3fec5635fc4ed57725da3fa9eb9fc97663aa7f9eda77663ac194f729b35dbbfe2fb43937f1fa3fb01a3fb53daceca6e03725b8fed0eddf723b58edcf50f6effb9ec5f653b25b35dbbfe2fab1d55dd0ed1f679d77ecc6a1db8764beefdb9dbbf45f50ecf7673d8aceffb3ea1677e9ced03a8da63729d8ad93ed1ba8dd13d98e47d9aed4f733b94ecc653fcd76472b7e8771dda1ecd6debf25b37e9afe63ac19dfa7bb53dbcee2774bb (by decide +kernel))))
    (s 101 (s 130 (k 7 11 0x4a755bf35f86e9a7d1bf49d34fa669dda96dc34cf52fae1b90eace42fc2ed73743d99d77967a73b8bea6eccfb07a974c76876b3a3fb1fda1dc1e4fdc4ed9f721d4fd3bf70c99d3bf9c689dc1f59f715a3fb0bb3fdc4f4fbe9b8efaabf52dad7e13aa5967721d94eaa765f73dbbfecb6cfbaa9f9decb7e0370bb52ea6652ee6640ed2fe3ba95b32da7ee3f6b9b44dca751beb5937ea7b (by decide +kernel))
    (s 119 (k 6 10 0x2d752fab9fa7f92ed2fb3fda1fa96d6b1cee3fb43f4bfc8f6c723ec97b33f36e9f647d0bb85ead6ce76b9d4dda26e8fa73d9fdaaf533ab9b39fd0ece7b33b3fda37537ea5d19e947d332e6ce769db (by decide +kernel))
    (s 122 (k 7 10 0x11ba8f933b0bf39ea36d3b68dd86db3f61742f617ac9b40d9cf53bf0d94b6c9d8ed1191b6b5b47eb06d53a89f4ce9fecfbe8dd4efc4754b406e77a73a176b5b55da9763ba99b4dea97d37a99bb4ea17d4be7faffa89b96fb86e0372dd96ecfed671af65bea5f3fea2696fa66d0b6a9a176b9b (by decide +kernel))
    (k 8 12 0x47d83c8b903a6fb39d0dd38f9cf61766bb55ea26d37a9f93b6a9d9ffd0fe33b2fa97b2f84773bb34eaa686fa6edc36add56eb8655dd2f50b1cf56b681bc1ea5f677f57b39ecefd6769bd9de9aed5b6a5b84da67567b3bf23d92f51fa73b85d96f54ba85f85db86cbba77d42da97d3fa99b4ed95751f21654c9ba4bb29a5b386d1373bd9fe9cfeffeabb90ecefd3f77fd2eec1e39da6e4cd9fed7369bd97ec66e5bab9f70dd17567b19f9edb56e97aadf40fa4755bed5b67f9af4ef277d4be9dd40da7f4af5876676d5b9ddae75c3767d35fd0e11ea074cb691a2b1f6d57735b60ea47dc333f5c3f2fb8ced5ee53713b (by decide +kernel)))))
    (s 137 (s 85 (k 7 11 0x70ec57d07f2dd3dd0dd3bf977d53e89b32ea5f4f767fb52ed0fe4b1ff4fbf07b76dbbf4d7a97fabdac6d736cfd54e9f762b791b80e9afe9f731d48e9aed3f68dd27fa1f4fb2a6ddba7df4bdaa750f25e3fc7df8ada26d83667d44c53f4feb3f5eba9dabb64fb83ea7fc9faef913e7fb39da975ebf21d80dac64bd9aed13a81d27f9963fda9753b6b18ef6b5b (by decide +kernel))
    (s 89 (s 157 (k 7 13 0xa9d48fcd648ea9fe33687d1dfb276bf69b963a87d67daa6e1b6b1d35e9ee53dae6ebba4ff1eec6642da76d33ab9f60da67613a9d95b743bbfeaa75634cfce3a5b8f729ed73715db0ed168edc664edc1ed13aa9a335b7553f45d80fd0ee1b719d5cdca7633217e2b276e5f67dd43c7dd39ca79e7b35f43da36de7b57d42ed97e5f701b8cdc7f59f21fde7f059536d5b (by decide +kernel))
    (k 8 13 0x48f53fb33f53c91d35dc1f5aba87f53d9eed73a9d973b43b92c9dd79d9c6e6b731d94d29da8da776ebb49a53ef3b92d35b8eecd62dd5fd8ecd5d82d92ed33acfa476cfd53c7bba1da36e3facf8c7b29da9da9edabab9d43c3994f707d76ea9ed1367bb43ea9fd176a9b86ebd764b69bba5fa77603f0dd4ed43abfaa7d86dd0f64be91f4ed8f6a5dca76a321fd0b66bd32fa5ed1b6a7dafea1fdaba77b44f98f57329ecf772fd6ac8bb54d9ef54fe85d4edbcfe5fb2fd94dc06e3369dd58eae64ecf3b4bebcfdeb496d3775bb (by decide +kernel)))
    (k 7 11 0x3fe9cfcd7e9fd9dfa6e8ad9cf4d7e5bda5fa6e31da9ed63f5bd3dfbd766bb29903e69d6add4f653207dab0f6e97665d4bdb8753fb6db53c97d53d77d83fa7ee77673b35dad6d53b05a2bb01b4fec17e33206e0bb31f2dea0e9decd7e331aed2367da536c1b (by decide +kernel))))
    (s 133 (s 89 (k 7 11 0x143db4edbea5d25b76fd2f60b721da1fa775e7f5ba6bb01a87719b3eeaa679fc0760b50ee3f6b1d79c9d9e7b19f90ec7e80db56d4b73bb4eed0769350fe2347ed73a9da93b4bf39dc96d23aa7f8ffc96a7ed076b774bb54cf3b54ed0e6ad05b8edd6f697e51d42dcef63373dda1fc16eafb3bda1dd1f66b64fd0fa8dd94da3ee4b701b84dc9750bf1dd44dac765ba99b2addbf687f25d8ecf3b4dec764cd9aee5ba8d973a89b58e956d1f725dc3f8f7e3fb23a4b56ed3b6f5b (by decide +kernel))
    (k 7 14 0x277563f25d7ad01da1da9ee53ad5a77e4fd94ea7ed631cee0ba91a132775eb6a7b53eac7d3771fb39ea67e1329f63f4eecefb1ff9dfb56cd7b5ba03b05a87705da1fa17687e77b4ddbb750bb559bba99fa1da9ed633bed37a77d53c7dd3fc6bb4cfa4652ea6ece76a7d77cd5d52cdd8e7e77b42d9ff54f2a6e3f6b9b54ecf7e9ff1fd53fc76d4faefa23b3ff8fdc26e536b7b60ea974efea5d3eea26cefe7f8d7a7ff9ffad6d4bab7b39dd4f4a7b4bb79ec469fda1eddf6abb (by decide +kernel)))
    (s 145 (k 7 12 0x83d8fc9ba3fa73f4dcb7b88ed1f59f59fe4b699da0eb3ee87691d79d298dfacfb52eae6a1ec9680d9ef4d7267e8bb35f67dbd6ce768793bacff92ec7edebf0193774bb97ebcea8fd0e45ed47d0f731dacd3db13f1192faf3f80d51f8eea66b6dc96e1ba9d93333ea1da6eeb7677d9efd6f4eff0dd3bd47b58fd3ee3f4a759f47ebfdd5e86eccf63f2e6e97eb1d67d01ab3707b42ec7e67c9dd4deac7d736b9d52cd5b80dae7603a77b76dd0ee776b3b (by decide +kernel))
    (k 8 13 0x12f517b33a0f6a5d9deae6e3f697d4ddc1f4abeddd42fae7d0bb4bf39d9aed172176b7b3bf94fa17dbb69bb53dcc76a35bf52fea9a7771fd43f9efd23b31d9ac87b9ed4bb8feca694ea46d0fb19d4cf9aecf72e6e776a7b46ea3769764ff25ea6e42da76d37b47d8fcb9b4deca6d1bab9d25fa1ea5d9a750beb9f46ca9a7769baa36b9d52d3bf4dd5fb58daced0fb29f5cfccf60f6b1f55d9ef50fe9b9aba87fa5fa1f61bea9f54ec66d3756ed6768dd4ef9cea5fc37633307567476e77707b7ae9af6b771dd8cd19d9edc869dd9bf567f5fd96faa658da6ee3f6cfb (by decide +kernel)))))))
    (s 153 (s 138 (s 125 (k 7 10 0xffb37f94cd5d9dea7fd2744ed4b2b6cffa8fdafebd69dea96cff6c1b55da1f5eb2a75abe87f8fd9cf6532b753b73bd6afa476134a6e6b707d8cda7ee73a89a13af590f68fb59dd87673b29b8ceb56deb4e7503f19d6adbd650ecd7d57b19d6add5ed3bb19d4efa06e73713b3edb2750335648d9cf6272af673a77f55f8ceefb6abdb3dce74eff6fd9fdaafe7fa7ff6adceed4b6bfb3febbf63be93f48dbb7503ab1ba7fc074fbe839574eed4b6b7b (by decide +kernel))
    (s 133 (k 7 11 0xfbb29943a9da73b09b89cb1b65d1dd5bdd27627f13d60fa1f613ea595becbbabdc27567b49f89dd36e6fb49f89fb8683dc16e3bab3d58ea7e55dc4eddb725d4eed07e9341ed9feb1fa0ea3f693739acfa8f99774fd88f9f7d1faa5b55db06d13b298d3ec19676f5b (by decide +kernel))
    (s 137 (k 7 11 0x131d61cb1a53ebfd8cec675576edb83dcd766bb19b83ecc6eafb3df8cfdf6e93b4dfa4ed3683dcdeddfb47db8fd5ee63eefda4dd276d7b2fa7b719b6ada7f633eefa5f4a6e0b69ddb0d37a73f2dd64d29b8eeaff5634a6ddf729d54dbd6e7bb57f9ced1ee5f357d57aa9ba3ece76cfaabb59eafe6adceee7ba9d967f67a5f6e1bb3e9ff4fb6bfd9ceaff63376fba4ed3f673f7dbb0da76e73b3bf4ef9e7efbe7bd8cdb56e6b701b (by decide +kernel))
    (k 8 10 0x2fbabfd44da97ce7f09d8cfcef55377dd9dfb86d57719d77ec26deb27f567ee1b4edaff603e9df9dfc768cebbe84dc7edebaa9f77eb8680ec7766b6e1aef673b77eb8643daaf553f3bb8bdc074ffb09d9ad61b47dc775dff09f9decd7e0369dbadec775df719a6f737d82fbd684edb680dd6f59747fdc3a9df80d99f597e33bbedc7f66bf01f9ddc5ed876a9d5fec67d7fab79ab6a9d7ad9af57fab3b70dcd75c32ff5dfabff4edbbf51f753b5feaa769f22ee6f6c3b80da3f567ea5d65dd3766f673d3cfacfdab6f5a13723b (by decide +kernel)))))
    (s 66 (s 97 (k 8 12 0x243b25dacf9ff643f35b4edcde3decd764b59e2cd9ff4d767da53731d8ffa7754fb29b53e9de3bea9e47c6bba5da7764bb29b3dd9df57f23e45dbd6e2374dd58fcd7573f47d9ad29b89d9af73ff4bf65d17b52ec67eb7e6bd45ea3ee5f6f3b31ea77e6be93d94fa7766b6efb53ea3e46d9df53ba9dd31dcd6d3bb35f77dc8f65fe8ff46dd2eddfa11a5f47f4ff739b54cf5b84dd4762facbb45d17d79ecc7e134f765ff09fbedb674f7eb7b9ae9ff54b6b7a7771fb8cecc69dd13b5cdd0f62329756f44698dd2f59745ee23ab9a27737b8ced47e87f79a6344fe53705b (by decide +kernel))
    (s 91 (k 7 11 0x173af3f3fec2685d9af4f7ae1f94dbb754bf19f84cfbf84ec2edab6fbd41c4fd59c6bb7debbf617763b5cd8dedabb09f3fe9af5df6b9b77ec7e5cfbcec9766bd9dfbbf6771afde773bd3fd29d35cefb5cfa7f633aa9d80dcfed4fa9394ba6bb77dc26e17673b (by decide +kernel))
    (s 89 (k 7 11 0x80ea37617407ce3b19b4edbef66fb05b98dc2f5f747e82ecc647dae6e3faa5f9fec2ee5fb35f4feb57cf7f39b54d23b8cec2fe0b6bfd4fc69d8cc73b64e93fccb2c7d0f6fbb84dac760ff099f73ef51f27646da3f563ea79536b1d92fa3fe5314fd13ab9a531a6e176f5b4ee9efc9fea7a33ab99ab21ed73b378efe87d1fca7b8fd9cf60ba65f9bd05d6ada1ed9f73bd52fa37553a89b3ddafed63a65f21ea2658c73a53719d6ada974fb276d3f713b (by decide +kernel))
    (s 95 (k 8 11 0x9dd80ec1683c81b46cf3927b1fa03b01d84dc8ee13b01d82d1fba7da9754bb01f82cd5b94d3bb4eecefd13b23d88d4bb9dc6bb79dc1f5130cf4ef296d3fa89f52d4fb52eb57e534eedf7637b41ec7f677e7bb8bea4fcafb3bb35da97677f01f27ec16e2f13f503a33b84ea77e0bb79973693b83db2ed73b05f83d4dd9cd07a47709d4efb5649ea965cdc7ed3bae194b357e531b7527a7df3dda965cdc66df7673b3bea7f4c7681d38fb8649d9df507b17f3bca5b4fd3bb3bea7e3beceed2732ecc7b51d49da27d4b3eed13a69f49e9f6d17731d7dc7d923ac9b9dea2e54dc1765ba7d9c3701d52db265cdbb75f7e5dd44fca682dc7f6036d5b4aea9e3fca5d6ac89fb5fc16e034decf7713b (by decide +kernel))
    (k 6 9 0x107a5bd89dc1f4e7a83b70ea0f5eb635a87687d50d9a74ff3d7d1f70bb58fcef603ae1b80ec26e13a87d82da07e7b4dee13b0599fedda53709d3ed19d84ce1b4ed95f5df3bf6f3ea593b21ed3ba6d91323ed33a43f44c87d36d9fed736cbb (by decide +kernel))))))
    (s 84 (s 85 (k 7 11 0x20baed9dbad9927466df7ecbd76ec66e0f709d7dfc067ad29f88e9567afb7753fac1b7ddc76cffa7bd8efb06d3fb47d3fda3e5cdc66e17683d47ea97e6ff3bd83dc2ee03ac3b80ea27d2732ee2f689d3bfc5f4cfecb99f6a1d6cd05d8bfb3ec9fa73f41d17f3ee93e45d93f4ef689b5fd9df46b4c67dc5dd5fc7db44fac64fd9a74d3aa5b5ad01d76c7db44e9a62eea27f3364fb5fea0eabdbef4fbb05b45eb0ed63b49a0bf31b5fe9f7507717b32dbb7513e8dd8bfa2e5fd9eecff713b (by decide +kernel))
    (s 106 (k 6 8 0x113d76fc6756bab7a3b6efb85fc265cec7fde74a763beb9d8cdc2ed43acba3fa87d50fb3ed67713b82dc77573e89f8fea3e58cb3b9de9ffd6f6fbb (by decide +kernel))
    (s 92 (k 7 13 0x3ef5b3b0bb4feb0e34d19d8ed19d80c69b98ea27e6b30fd13acbf49de4ec9365dd44eb2eeb3a7dd9adb0ee77695d3fea57cbb6b7b82d9a752b1df58724ecfba69a03f0b8ff6cbd7dd3bb13b3bf82faffcf771ff3beace85d9574bb406d136a5b3febbf4efa7f8bb695f3cc93b26e97680f97752b701d3eda26dc371fd80fc1e83ec4ee27a4fd8ff96fe03707a7773bd89fc8f57fb13b80d9f756744fe0f67bb44ea97d1fab3b3feadedf771dd47eacee176edb (by decide +kernel))
    (s 71 (k 6 8 0xcbd8cec675eb476e17709d85fc2760344769fa67b85dacee0bb1df59ec26e53b179eb6cbb25dc275ebab3b85fac7567efbb46e977613ef598324ed97673b85ea3749347761342ed67687b (by decide +kernel))
    (s 148 (k 7 12 0x109d67fb3f4ff69fd5fea36d1367df77e9f7d9fe8992367bd33eb2ee2ff09d91d9f74f7ecb8ffa8bb64eceee276c3b7aec47d7fb09b91fb0f59745ec93b01d7ac49f65dacf663a7fb45db3f567f31a77713b7aeb2f59fe59b59d0bb2bda9f56742fccba99a17a8db65dc075ebb11b79d23d89c7bb59ec2edf733f533e93997649b85ebee49ea6665d8cee13b0bf5bda675e7407603b47f89dce6e77673b (by decide +kernel))
    (k 7 12 0xb3d19d67f5bd13d59d7d893ef3db3dade27dd1f62f2ffe27eb3d49ca7a9767bb9cebce8ffbcf60f6cfd83fce689dceed1bb05f67fa6754f68dd3ffb7751b24ee036cbb5fe9ffdf76a1d46fa27cfbf1dd8ee977d930dec9717759344ed23689d65f9ff59f22ee0ba8dd3ffc06cbba7da0beefd46da26cf76c3b88ea8689fbd653ec06d7faf389fea7d4aeb0644d9eee97705d53f9ff54f477d6f705d67cb3b85da97613e7fd53c8dd44dc16d4faf5b65dc7f5973eece7737b (by decide +kernel)))))))
    (s 156 (s 57 (s 63 (k 7 10 0x227b01f80ec1e7aec4ed57725d8fd07f61d67d5fcf5a2773bb7aec7eb7eb3e1dfcd756beb989f693d3bdbbe83db2eeefb17d89dbd756fb01b77d37ba1ec9650ccb96f3be7aeb3ee0f70bb9bec775434eeb7dca7643477613719abf707d60cb9d60c93b9dcab9976e1d49fb876bf18ee63aabb77ee4eecfaef8f770797f6fbb (by decide +kernel))
    (s 51 (k 8 13 0x4feade35d0bf5febeee2fa93d77db2ed0fab3f5bebbed3bafbf4feaaed7f6d5d8bec1f6173bed976ab99f66bd76d1fd61eafee03783b1cdaff6dfaefb35eacfd6f42ed43a819576b3d85fc5e83eb3e40fbbed9767dd59fbeed13ab3f61d01d89faaed6fab3a176cfd52cb5d77c89b8bea97ce367d997689d5ffaae59cfbbccdb0f5e72ae83eb2edc3b09a17783b27dbbf56f2df617707d5fcabb4eea1fe0fadd92768d997689d5cfc265aea4f513699893689d4cc8daa3693d64ca1b7dd996df7b19f80d0bd5fec2e7ddc76e0fafb97fb01b70dcdf63f33f53b21edeb701d61dd06d87ab79dfeb7d8ffb3e59da3751bafbd77da26d7f67bb (by decide +kernel))
    (s 39 (k 8 14 0x44f5ebb13f59db0f5ebaefa2771fd84ed3e5bec1ede7717d80fbbf63f426d877138d7771d49ed16ddb2ffe27ab3b3ddd2edabb1ff8feb0ee03f25d5feae68cdbcfe0f71fd3deafee93b35f70cf5b89dceee03b3bd9bcf5f89daaed03af591faa5f8bfc675df47ee03681d43cbfd52fbb68cdaff5c36efa0f6cbb52ec776133d659dbd759f683d47d1dd76faced3f6cfd5cd09d5bdbbee176edd43fd1f6471769dfa77d6327ed13a4991f71fd43fa3e65daae5ce9f7d4327752723eddbb23973b19f83da06ddbaab913671da8fa275eba9db64d3bb89eb5650da36d7f6fbb (by decide +kernel))
    (s 27 (k 7 12 0xd9d59f9de1fc77d80edded67277473f4194f41ed7f6cbd44fbd75676b3d43da7754f6cfb61ec2e3bcc3d43dade77dc7f5e753f5df42ed7faab8471963dcfbb4fdacf5971de5be8fed0fac396f3bee03a8dd7dda7756342ed572de4fdc0760f4ee55d07d65dc6753be238cb24f6836fbb5fd9f7597b07f59ec2ee4b70bd9ddb3eedf6b7d89ebd7e47b13987aa5f91d17b80dcef55732e83dacf647a77b7ddafecc7ab39ebecfb80ec4e59ec2ed3bab19572fe7dda7ee03acb97fafbb5bec2eddf79fb (by decide +kernel))
    (k 8 14 0x117d5ffaff47beed99fa9f957761b59eb3e77d45b67e95fdf7a7df4fdb56cb3a559dfa45b2bcfbd8cfc5e49ecee89dd16d97afb967b5ff85dd86c47677d49eade77dacf597e8fb58eacfd3f68dd5bcbfb4fea1e91ec5e35ea4e3bdd1e89d45b5fedf7dab71dd79d5fa2f586edb665b89e9ae67ec7e9ddc7f60f32eddfb0bb53dc2f677b1ff80da7f573af590368fa0f741b83eb3fd0fb1fb59fa274afebfb77ea9ecf767bd7dd01d25fb2ee6bb29a033874f7eab94fb35f65dc1eeabb4393facf96776df3dd0bb92db87627a9ff5fea9e8cd1fb80dc675f76fbd59ccfa1773bb89eb867dec1fd7faa7a2770b9eb6a1b83ec2e5bd99754f44fdebea7d47d4bf67e95fd4f32ee0f6e1d3dfa7f57f44ee2fac3b77ea9e5fc8f997701b5beacf50f33ed67a9fb7aea3ee17689d49c57943b41f47daff557127d63b3bb4fdbeec0f76fb (by decide +kernel))))))
    (s 21 (s 97 (k 6 9 0x287b1ff94e9ff5bbe9db65eb3ed4f44edebe7bd97c7ff5fcbfd52fa3f4ff306e2f745d5ccb9d60db768fdaff677b739df47e35da3f4afa8fa8f6cbb91dc06ecfb2ff8fd23d8fcf5b70ea77dc3aadb58cefb79d09b (by decide +kernel))
    (s 67 (k 7 12 0x7bd53fa0e77ec1e41d0bb85ebbfe27649d80ebbe84db2627ebbe3bc2fb9aeb3f4e3f61b25d9c754b44e67eb574db6a5a136adb38e96f60fe51b38ea96cffa6db5cdc0746f1c74db5bee3fa7fb60db2ee27afb87fe5dd4fdbef54bb07a1768fb5ce9b759767fb55dca765fb21b6cccfd7ad9b751b4d76172c6db3406e3bab99db6b3b (by decide +kernel))
    (s 137 (k 6 10 0x7bd4ee9c6d4feb5d58c7fb83eace53f9ef59f655b9eec065af9e7d0327627ec07ddf1dfcff266d7364fd6cc81d4edc1f543207dc324fddfaa1d59f93ed33677b4cea2f527ebfb5fecbf603e65b55d9fecfb6b3d27fb3e41e9de4efafed7facf8ff6a5b (by decide +kernel))
    (k 8 11 0x11baad93babfd59c9df84daff4ff2767ad9f6e3baabd19d9ff5f7e99d49ccbbb3dab7503e998e3a9dba8d9ff4fbeb7b5cd9ff59f2fe38fbef57fe8b8ef6a5b3debce84ec7e70e9ffe0f6cbb60eb3ea1fc1e85d92ecf3ad5f40c99d1ffa7e70eadecfb6fbd8cebcee3bb19a176a5b47ea9e79ea7f473e65a1776fb79ec1f5dbab3b85d93ec9766bd46fab659e9c7c9769dd70cbfd7ad9f6cefabf94f2df5bb2ce27dae6d07a6b89fa8b8ef6a5b1bdd3ee0faa7f58ccfa0facb897701d3feb2f57f276e1369dd3fcf5b3ed9c74fb3674fbead90369d983b23a03f0b9336b9b79ec064fec5fe03f0b9976bfd80fc5fd9fb53fa2d19b83da2f5e7b3593f6edd8edc863fea2fd3ba9fb1bdbeed4b73bb (by decide +kernel)))))
    (s 39 (s 97 (k 6 10 0x8fec8f6cfe8ba8b277e5329f59f3bf4cff73b9aea77e9bb29bb4dc4edeb755d8fd45d8ffb76cefa7ff5fc99d9dd1fba6ed47e7745ed4b6e1d77d29a47701ba6ecd652fc5fecfb2fb8fd1fd91cf5b79c81d56fac751b68dd2cfb3fdbb276ddf709b (by decide +kernel))
    (s 67 (k 6 10 0xefd76ecc6e0fa678e342f6276efd3bdad6e0fa51f36ca595b70bdaefa07de7357613a81b77dab685eac6d9f70bd89ecbfe3f23e80dca75eb701dafc55d9adc2e44fb6691ec27d636fbb59da275f7f19d70c7f97370bd98c6df3fea26d976abb (by decide +kernel))
    (s 62 (k 7 11 0x85eacfce3b0ba6bb0b8876cbb4feafe5bcfbf85ccbac3acbf25dd8ed6fabfd5bc37b7dfacf617707d4efa4e70fc2e65dd3ed73b19f79ec26e3fb17d70fb2ee0369dd44c9ff4feb2ed3ba9ffb7cbfb76eadedf774fd83d0bb9ddbbf54ba81a03aadb80eae6d97677d3dea0f5f7126debb67d8fd01b9dda7ed67729d83c93d9deca6b7dbeed27a81d4edbd6d7f713b (by decide +kernel))
    (k 8 12 0x2bba8df6afaae80ea9e9eeb3ed03683d59ea36cd7b01f56fb2fd03681d59ea76ce364bb3fec1fd97f0b967add8cbead927acbf4eda7f60fecbf85c4bbb1da0f50335753fa9db44db2f567b0bb25dd3ed3ba65d2ec99b41fa0644c89d3bc9fd41db2f4ff623b4fea77d07e818ffa89b25dceed3baf5d85d1dd80cef9ab689b32ea4fd07aab8bb699b36ec1e98c81b89dae6e0faf3f85c55d40ea7fd1f1c6d976cbd38faaf4671ded97a71f36c4bbb1db874ef41fde746753ff0bba7dd17633f07f8feb57d3fa77997701b83ec2ee7766bd3ffae753fecbb8fea2753f6b3b9deafee5fab3f5fd3bd5cd9df6cfeabb46e9c640d61ba1ec7e9bdbd6e276a5b (by decide +kernel)))))
    (s 97 (k 6 10 0x8fecd763feb9d52c8d8c7acff52c9db89dbd6e33a7bd97c7ff5fd13b3bebbfd1f2fe5feaaee8bacbb52eaffe77717ba0ea9e5cea3e5bebbe0fddbee9bb4b9974ee1bd9ef69bf17a771fee3f701b (by decide +kernel))
    (s 82 (k 7 12 0x167b3dd65da3f4fbf1dd40dd3ecfba8bd40dc4ed67a81d5bd9dedf7ab9d4ffa3e65dade35dc4766f23e5cc6db59e9f64fea06e2723f4ff1b6d97ab78d7757b8cec76a2d01d8bc6dd3bd17a436abb8ced3fdebb13b2de9663bda76e0fb0199fb0bb33fc2f6031ae85e9deec70decffa89d5ff9fe55e9dec6f73bbc1dc77507a7da33713a27a6db80ecefe27357e2faabb35dd5ec7366ddb1f9ff5031ff4db6abd1bf9dee77741b25ea7760f42e5fec06e776abd80eafee2767bb (by decide +kernel))
    (k 7 12 0x79eacf5eb6efd3de9fee0371dd40fad7d5b20754ff29d80c7bb46d956e17ab3d85fcf6e532cf53b6efd3fd01b85ec77d03e8d9eb70bd94ea4fd57a89b4ed35d90dc667dda275971ffe036a1d40fa367adc4ecfb67fd65fc063fec2ed27b07f65f9ff5f76efd85d9ff60327f56f42ec97763b83ec0685c9fd25dc2f54f74fb7dec2fd3fe89d8fec1ecff73bb4feacf6434667dfbd64ffa07557e7fb7ded0fddf2feccb6a7a276b9b (by decide +kernel)))))))
    (s 57 (s 165 (s 51 (s 91 (k 1 1 0x10bd (by decide +kernel))
    (s 80 (k 3 4 0x8fea3e28ea37d3bebfb (by decide +kernel))
    (s 146 (k 5 9 0x84ed3fd97b1fb5febbe67ed3ed6747e77ec26e276edd77d55d67eacee6b68dd70dc1ed83a8f95723f56770bb (by decide +kernel))
    (k 8 13 0x42f55730e8feb3f66b6e18b3ab5d27da27ddf6cbb48ea0638fa674fb6abd2efa668feb77d036efd85cedb35da5754b4f7653476dc3a5db76c93b3ce94e40eb06d6ba81f4cca587b655d40fa666edbb644da3f51facfb85fac6c67a93997efb963a9fa0facfb31d35b84eaae4ffb3e85daff5c36edd43eb0e5fc89b5fe9efe0facbb67dbbef27649b44e8e7d2ba63b4ae9c6d57a95f38ea076db67b96b629b83ec2e82c7bd6eda97d13a81f49cb5b23daaf59f2675db3bece3196d2ba8996be29f44ead7d27a71f6efbb626c95b23da675dfe93d6efbb638d996e3facbf61ea3ee13a89d80dafed1b607b5fea6646fbb667ccbd61eae647da4ed33b21f84c9db34ea3fea7ad599f68dd3dea96d7f689b0edaaf58747f5c322754ba9db77db2ec67751b (by decide +kernel)))))
    (s 39 (k 7 13 0x3d769fb23f80dacf68ff07b89ec1e89ec1ea3dbeecd7a6bd88dc1e7dcf3b9bec1e59fa5753b447debef3d84dbb75e741ed7f63dda2d35f83eb86e87ab3a176a7b67dbef60fafba871c6d67ac391b689d34f92fe1768fb5fe9de25cb5d61c7bdafea1ed6764b91b71fb80ec4fcd7af3b7dcbff4eea375231aee6bb23b4ee9f74f768dd48c6bb85dc1f5f76b3b85ed3f60f6b7b4fdc2f5972e67de98fe27acff84ec4fd1367bb5fdc27587707d84ec2ed6f6efb (by decide +kernel))
    (k 8 13 0x2cf57f30f4f7eefb53fadf63f2df5df677b76eacfd97b1fb43dc1f60fab3f91dacf6176b3d7dda7ecd7abff79fb2e7dd438e3ecbd8be88eb6da36d87aefb47dc2f51ff01d53dacf50f701d4fdc8f5e7447e033d75734d7dc341ed3fa8f967f0bb92d91f51f41fd7fea1b82ec7fe9bb13f4ffc07e0b4d6d3fae1b59eb3e85dceee17ab7b3deacfddf42f47feb7b77ebce77e8bed4f6b3d67fbbe43db2f5f742e47daff4fba6596768fa47b01d59d9aed3f607bb7da9f56ff0bd59fbbe59ea9ed9f689d6afacfddf1de53d1fb3bec1f54f6bfb85ebee4fdb0f617ab7ba1ebbe5bd1fb83eacfe0faa7b67da9f7373ce5fdcef567b13f80dbce92eacfe176fb93f76fb59eb8761729ed9fec3d82eadeddf711d89ec06cd7b11f79dafee63b37d85facedf727ef3f637b (by decide +kernel))))
    (s 174 (s 133 (k 6 9 0x2e3acf93f2cfe4bab1b70fadf557ab39f7735d60ebcee336efd92dc76d3fa9fd65cefd67dad6d634a76a34a753b27ed67713ba9ecde9beb06d4fb25d47dac6d4baef96b32ed3bab3b92ecdfcefa8399757ed83a9fb27eb2fd0733ed576f5b (by decide +kernel))
    (k 8 12 0x29f5ebab3f80fc8ed7fad5d67d1f967f05b7ad13b7ae98fedbac1d32faff6635b6cff677b5fe9de98c49d3edb0760f1aed3f713f55dd076933cfe0bf05d92d23a0f6d5d8feb57e036f59c3a4ff3fd07b89dceed87b4fdbed3b97371d9bbac1973406d1bacff59fcef4ef71fd80dc476bfe7ff7adc4ee6bb3ba6344fe6baf5f16ec06e4b735d8fdd1f627ee1a3fab9b8cdc1ed976c1d3ffa7f63b6c1d8cda375df467687731d94d1df89ec06e3fb05b6addd753b467de7723dbaeb065cfc66e0f6bfb46ec4f6c36d5f8cec1ed676bfd6ee93fcff71dd70eddee87b5fba1ed7fccf71dda3da4ee3ba7fd8fdceed976fbb (by decide +kernel)))
    (s 157 (k 6 10 0xb3d67d4d997f29d58ed67e43735f70d25bb0ed3689fb2f62f745d90d35f8fdc06e3fab9d65fcd7e3ff59da4ce1a2774db9ae9afde7705b92ebd7e9feabd43ccfa9fecbb65ea7ea7eb3ee2770bb85ec2f59773fd55ea7fe1774db52ea77de76fbb (by decide +kernel))
    (s 125 (k 7 12 0x147d59d1dd55f9fede7abfb5fec765fedd6d63a9ff6ee9fecb3abfb49e967dbb32ee87705d59ec2ee53ad5a2774db8ced3e7ace1a0f69fd3beae63fdd0f5ab41e79cbfb85eacecefaabf17ea4ed97793b59ec1f4ef6c1d49eaae65d9fedb3b19f80cbfbb3d926ec3abffa1faff63be91b8eeb86e43b319eb6a1b (by decide +kernel))
    (s 133 (k 8 14 0x121d4fec07e5b44ee5bae1b8ed11db0ed0e96dd9763b6f5ba6ead74db2cf4fb76db9bec76e3bb75f7add7f6e34d6b0fd9769371dda3da7f59f2cea6dc4ee87a9fa27eb9d83db07507ab5d77dd0ed63af5f47db3ee87b2df2cfcb766b6dd9976e1d94ea7e89dbd659ddf6e27b35f80ed27627761d94ed0edeb72db58eaae94fbd7dbb6abd8edd9ec936edd36f9965cf9dfcf71af53f68fd3bfbbe65dad763b38644ed0e58ea3edeb6cfb4eec7751f701963acf8abe6b9eb6b3b92dbd762732e59ca1b59ea7fcd7aefb3fecdfe53a6b8f7ab9f49dbbee3b6b7b (by decide +kernel))
    (k 7 12 0x2cf57faa1b89faff627f01b83ecc7623ea19eb467603701d80ec47e6f707b17735d8bfa7f6036f5ad7713b55db3f5c3e7f893f5fd92dc4fe2faddd8fdd3f6632cf627717b276b3d89fa86e0b753d77eb0ee2730f45b71ff9fe927e2f701b5cec4f56b6cfa6bf11d80d41d77fae7527eaba6b72db6ecefd9ad7d9db649b88eae75c34d6e4b6a1a0f6cbb (by decide +kernel)))))))
    (s 165 (s 30 (k 8 13 0x47eae7e17acff7adc47617b1db33ec2fde742f6536f5b90ea77e0fe67d59fc2edc3705d77d0bd8edc1754fab7a0f6b3d85db86d4fab1f59c9dd80cbfb7adc8764740649ebce5bfc16e172e6c6f6f5d5be93ecd7ab9d47cb3b79d23adb70bd53d92ee9f69fd82fc0683ea276036bff40eadecd7ebfd3dd9de52dc1756f42e35f9de5cdb3f51ba9db5fea07d7329ee17a77b7adceed67ab5d58c3b9df677967aedf77ec1ed6bab39abaab9c36a5a17b3bf5cdc16c4fb3b913b4df59dbeed3f67bd94fa4fd3b477d73a9da436edd83dcd7513ae1b80da374f7e7dd5cc81f49da9753b6f5b5fd9ef59fe81d2adae653dc4ed3bb1dd5cdc87d9fb67d92dca6d63a8fd46daff5c3745d8bfc4e9adbd7e236c1d44e9deddfebfa8ba3391f717f3bec5ea1fd175df71fb80dc4f5dfb37b55c89d77fae6ddfb17f27e8be8fda3ee0b6c3b (by decide +kernel))
    (s 97 (k 7 11 0x19fadddb3ec7e67dc96e2fa9df58c9dd47c8db70d17d9adbd7e236b1d32ea77e6b671d4efaffd03aa7bb0eaae47da36debea7d58c81d3dc9dba3ec4fe3f62ed4ba9df58c8fb77dc26e3fa8dd8bebbed4b743d8ffb76ddfb29f91dc06e3fa49d5bcefb5cfaae5cec7fd1f705b (by decide +kernel))
    (k 8 14 0xcfd85eacfd1f69fd56fafe59c7dd34c9fd38da2fd7fa8bd38daff4fb663b52eadfd13b119e7ebfb35d9de1bdc2f55723f617eb3b25dd3ed6baa79dbb2ff83d51f50cd5d44f9eedf7f25d5cfb3e34ea3ee176b3b91eab7573386e5ba89f4eeab6c67a9d973709d44eae6d3ba53d44dad6c5f6efb65daae43dc1f60345f60f41f53fe8b9c36cbb35ec97e0fef3b4eec1757371dabfb1fb7dddbf567ecfa1773bb46ebbe44eae7cd3aad95727755be71b65da375dbeedd9bcedd3ecb9b76eb56d13745d3eea3676da76d6769fb38eab7d0faa7f85ea1fddf6b5b9bea8760bed5b4ecb3b67db3f503e7bf5ce9ef4fb6b9d4ec71b9ad99f603ad5f3ddc1f523e7d91768db7dea27567406dc368dd31fc975733563ddbbed7f713b (by decide +kernel))))
    (s 137 (k 7 12 0xfbd80c89d3fe9aecffa77b53eb575df6cfb34e9ffd976b5b4fea27603e7fb34e9ae97c77d8cdcc760f1fed976b9b6eedd7e9b28759fed5b3eea9688dbb7687b1df98fb2e44dbeee6bb1ff80dd275733d6d73a7bf65c9fd9ddc1ed7f67dd3eea463ddcef5abafbb43da9f60bf019abea7d5cdc476b7f2f93b6e1b94eb67573705f5fec06df7466e53ad5a0bebfd8fd01b7dc8db94ec6753b6f5d67dc2ed6771fda7eb2e6edca75bbb3b973705b67ea964ceb76deb6c3b (by decide +kernel))
    (k 7 12 0x91ed17633e9ddb5dc7fde76e1d61ec66e47a7bfa2eb76d87f1fb80d9ef6772ffe33b1df77e9fe24fcee5cdb2ed97a7bd65d7db9dcb9f61dc7fe0b74dd9afc7760b74fd59ea1ee336fbb92ec8e9dfc7f69fa87973f19b7ddc67647b37b7aec47567b19b70da76e77b35f70ec96e3fb2fd9adc66d736cbb83dac75abb19d4edacedc3efbd43ec96d6beb793bafbf59dc76d3bb25d58d37b5aeaaedeb70bb (by decide +kernel)))))))))
    (s 159 (s 145 (s 125 (k 8 12 0x50ed5ea1d63ab3b67ab3b47b8fd3bb44ecf763f6b5d5cc93b43db8741ff09d8ad29d70f95ecdb1bee2baefb3be9bea1f92765f717a2b5bee73a77f77d29d9de946d63ae1b37dd1ee73b1fb61db875e74be8ad39d97d19b43ea0f6732c7d3b1bed83b3993f70bb70ec2f5c330684ece6ce768dd4efac64ddd2761b4668ced9ee77747b8cecefe9bb39a136f5a7b47ed6772fda6ec7ed3beb9d70cd5f49ec7e79dcbea7ec7e70ea6ea3ddae6afcbec5d95ee2bab9d94fce6d87f15d4efa264ddbcf5874576031aee1bb15a9bf39a8f739d8cfc7ecafa8d9df38649d9cecdb6e1d8aeceed734a68cec5649dd4763347ee936bfb (by decide +kernel))
    (s 133 (k 7 11 0x54ed3763fe9b96f6b1d6aeb576a36b3bb3ea97d976d5d49e95fe536b7b84d9bf57332fe23a73f43d67d9bd51b59db86d53a99d90fd0fce7b21fa6dadee83ab9f4de9bfd0f2c643e9ae5adb3edc3687d9beb5667dae65bd1db77dacf4e7b0dd43dacfe3b6edb35ebbf543a83b4dcb1b41ecdfd83649d54eaa75736c1acf6cbbaeeac74936b9d94d67b50cb3b42ea3658fa4e4cfd3f6933775672c6d274a6d6f6f5b (by decide +kernel))
    (s 128 (k 8 12 0x9bd90ea1ed27a49d94fb565cd4fb54ec27cd7a6ff70d92ee6bab9d70da1eecf699da1fd5e86ea97d9fa9bf6adc26e1babfa1bab9b70dd46d5ba93d5cdb87e23b43f7adb87613725b5feca6a8eb8686dd375c3f0df8cea375c3729b35db87653e89b46ea0e41ea7ecbba818ef68793b73bb43ed4764b237cdbf49a97767d52fb2ee53a87913ad5f92ccfb4ddaff537f77d5bede6edf66bf4deb2ea3db2f64ba9bb67db86d33b1ff4ec6bda5fb2e46e9a6e536f5ba4ec9761bebff35ec86ee7747db7cb9fb7ed376f351ecb7a73f67db56e5359ed63b39d92d7bb8ccb9d5beb56e5359edabb51fa5dc7ee776b3b (by decide +kernel))
    (k 7 11 0x3bf693ac3f70c9df67e9f7d974dee2b74bda1cb3a3f78bd67eb7692cb3b3dea5f56774bb4eec5665dca6e9faf5f94fd2fdc3b1dd8ffdeed376f3b59ed2fd9fb1dd8ffdeed37729d67d1fa776a9da0ec56b6dc876b3b3dbc3eca6dc371fda7eadf6b3729ba1dbd6e1b6b1db6fc57d27b35f49ed0ee53743d8fdca7653b67fa7d0db94ed1e59fd47623b67f94dafee4b7379e7709b (by decide +kernel)))))
    (s 133 (s 91 (s 122 (k 7 10 0x41f6734efe9b4b7697b41b9cca7d9bdcef677a4db9ed0db8eda375635076cbb3da736f3b5cec369ddc4767bb39b5ced0696fce680da66e3f6a7d41ea6e3dec37e2329ed0374fd39c93f58cefb36eacea6ed06d37b1fda1c73bbee93ea0d6fb42da37567e93a23aa7ba5dc7f69f1ef527739b9cea67d63456cd7729b (by decide +kernel))
    (k 8 14 0x53ed0f5574d6d53b3da0bf3dd82fbce1fd9af53f71fb49ebbe86ea175bb743d3ecddfb4dc16e034a6d37b6fda6fca6a1dbbfe1bb29d58cddb82dc86e03b21a73b35d83dc66e03b05a0baddb6aec36c9baedb8fdc1f60fb35b8cfacf69ff21ba0eae7ddbab1a1b6b1d4fd9af4ef1fee3f6a5b9dda9f553e7fd35d3bf83face4dd93b8ceca68ffd8ed4fa37daec4fb3bec1e49f9bf6bb29ece7695d3deace48d9ff54b6a9ba1dd2f61bb39b5cfc1f673b1fb6ad1fdc9fc36e776ab9db69bd54ea4f523aa7b39dca7653b05ba7dd0ed33ab9f49eaaeec76efb54ec7f6df6ab923b1ff94ddaf507a4bb4dd37b8fe9afd27737d3fdbcee3b737da1fc67e33a7f8dba85ba6eca76876a9b8fdbce58eca7d03f39d8ef9b65cdbcf4e7e93f55dbbed57b35f42ec86e9bb1fb9beca6e03709b (by decide +kernel)))
    (s 85 (k 8 11 0x4676a3b21b43fce766bf19fa5ed4690d926d0facbdbeda1f5dfefbacf72df4aebefcefaefb58d4bd9cd51893eb9b90db2f4934a6dc369fd83fc1f4e7a59d9aed0fd4b677b43cefb5adb6753fe7f8ffb35aa3707da7eaa649e9cee6ba73f3fd9f750f6efb24dae6e3b6efd5afa1f5f732ee73a7fd43c93b77fca76433eedf7acb997afb90f793b24da974efeb5d11dbbf5f72c644e9ffd3f2e6ce76efd65cf3dadcfbb43dd46d63aa1b84dcd761b487643b61b90ece6e036b9d84e9deecfa83f5aec57597647bb6ece7d971decff647d70d09a73e9fb52ec2753f739d40fa9639f91ee43b39f5af9def276fbb70ec768cea97d4bb2db2cecd68ed9fee0f73bb (by decide +kernel))
    (s 89 (s 157 (k 8 12 0x203b39d8cdcb7513b2d94baa9bc5d07b9cebb7e3371db9cec674a36edd80dde75bb1f6cdfaa9b8fd8f75db47fedfb1ff9ced6fdeb71db7dec869cfcd76a741ee3369db8ced875f7f4fa436a9d79d6dda5fbb7e7374ff9ced6ee3b67ddb0eaa6e83f19a0fef3aebb5bf3eec06bcdd874dfeedd43daa6e7371fb86dc0753bacbb3dd5dd44cb190f719d80ca7b58eae763b3b6d37b83f54ea27d3b1eecef673d3dcb9f53dc7ee43b1fa03ecfb6adce75e71df54f3d759f6f5d4fdce754fe4bb65eb075e77398df759b84ebd69adbcf4d7f19993729b (by decide +kernel))
    (k 8 12 0xf5d9eec26e0bb09f8cd9b7697427e97a699c3721b43eb67e97b21f79ea1f5db739b86dc7f633356e3b719d43eb67e436f3d6cedbeec347edebb1ff76ec86d3b6a7d67d19f84ec768fdb56e33b09f43eb67dbbf1db9bdd9ee1bac9d8cdc868cec17643721d7deca6e9f701d35ea9e39fc66eef6e1b64eca7e53a9b9abb21a93e87b29dc7f66bb11a53669babed0e9cd19b84da674d7f0d93b47fca7a69a536f5b24dbd766f29753b6a7d25e99edc3a99f52ce1d52c23b8fc77b4eec267ac83f34ebd642d9bee9f685d3bfb3f53b1f7cdf69bb8eec775eb3d7623e57b94db87553b1dfa8dc36c9faa7d37dc675632b7e13689d82d19d76dc76dab687b19dcdf613ef593ba6fd82dcdfddba99f88d39a1b6a7d8febceddb356e3b6a1b (by decide +kernel)))
    (k 8 12 0x24f50ba6db96fca670fca74dbaa59df6d5d8cfc06e13687d37d21d88eb568fdca76736a9a13687d44ea769bdc76c93a9dd86dc77dbbb29b7adad6d3faa790fa7fb9bfbd7d8369fd3fd1fd77cad90f67fd8ef9ff50fe85fa3d21bb3dbd75c31bf4f3aad90f66fd3fea7656c87bc9da16e3fb0dd9bd1db76e9b74dba8989f751b9edcf769f47690dce6d13ae1d49daa6c9369dd43f9be8fec863fdc8763f47f6c7586edf66dd3ff9bfd0b70dd8ffdb761bf1db94d59a434e6d13aa9b9ddae6e3fb29a13f09d9dd01b9dec376831cee73a87f84fca7673f1dd94c73b7adb2ee23b39a1347fe43277623a498e7737fb6ea1fdab71db77da375033d7677207ce7681d39f97629fa1ed4f6b5b80ec7fcd7b01fadea9fe3f709b80ea776533bedc371fd9aea1762ba49b94dc46deb6b1b8fec17e3bf11d8febbe39da069bfbd6d836cfb (by decide +kernel)))))
    (s 125 (s 143 (k 7 11 0x3cf563ac9d37cf591b63fd2ecc98f7a6fb4ddd46de7ab9d98d75b3decee5cfc1ee6b671d5cfb664ed19b79ec1752baf5b54eae6e0bb399e726eea36f5d80d05d83d3bf5cdcd6e63b3ba832e7677f07b5ceae762f739b8cdafee63b09a97a73f3fe93fd73e87b49dc27643aa5a6b6a5d90d19b9ddb2ee2ba7fd9acef91baef98374dbb1ec87d73b5baa3751d9ad05b79dc67653b09b8ced06ddfb6fa6f456e736c3b (by decide +kernel))
    (k 8 13 0x85d96ecef4df73bd9adae6d67ad9b8cfd0765bb3bb90ea76cffb3bf84cabb8ada47613b318936e1dadfd9fd0f67fd70d3bb55ea4fea3b29a13f65d65ebb6e53436d876e1d98d0dadff3bb90db2f56724e86ecc698eb66e63b29b61dca75b3b09987a8df80cd9987aa9a53685badddbe9ddc66e5f687d4fd5bfb1e9ee3fdb6760bf39d65d29d61ec16edf67fb90dbd758730f6bfea1a0bb6bb7ac7fb9aea7f69f6cbd59c87b58ea1e9ce9fed8775bb8adcdee77a87d39c73d9dd9ae5cda875dbb018e76b9d42cd9a034eee03a9bb5fda574efec3b8ae9afe77f3bd3ffae7d5764fd4aecde3fdb0eedf73bd5cd3bd4fecefcd76cbb50e9ffec7f15d9ddafedb3a77f27fc5757f649d6cfc563bfc5757f67fb61dd6ecafae1d7ac23ba1eb874db7079c3a4ff4becc637db2ecffab9f55d9ced73a6fd65da1ecefa6dd38e95ed7f677d3fdb0ed27717b (by decide +kernel)))
    (s 121 (k 8 12 0x9ded3f697f25d9ddadfdb3731d94ebbfe3b687da5ecc7d87725d94cbfb9dec97d67709b5fec36db3b07b97dc3761bb25f49daffe53ed9a2f705d9afd0750beb7b82ec3686ece6e9fb29d98da16d876bfd82ecd6e0bab3f43dd4757f277493e89d82dbbed8767bbadfc776f7e81d4ed41b40edbf63be8593b75bf3ddae756f5efe9fb1dad7f5ba83a7bb48d51b86dadf63b35766f477683695d48ddaed6babfa3bb51b50cd5d8efa5ee63a85baddc16d3769dda2fc77e83b75d5bd7bb48eb776e7ab9b90dd46e1b69bd43eca659dcd766bb29f54da26d6fb41f58dc16e7771fb (by decide +kernel))
    (k 7 13 0x127a89f61ec37d9f6f5f11ed3fd4facf8e769bd97d51b7aeb8692dc06e53b09fa8ec9690ed16e53b09b80dc7ed53b0dfa2ea9fcff2468ce9bfd2fa73a8f67ff5cdc6754b6edba9ed168cfcd764b701b4eec57eb7aa79db68dd8cd21f54ed16aadc9761b701b8bda976ebf358ffa87f4fc99973e9fd35f9af4df681d5ac7d95b21f53b719d35d91ed0fa6f9376a5b80dc7eed7b0df9cfcd67afae761b4376a373596ff05b97ec268fecbe82dc5ed8773bb (by decide +kernel))))))
    (s 165 (s 138 (s 125 (k 7 14 0x3bf653a87d4eda4e56dc4f50fa8ff21dcdf563ad5b47ea769bec06a8fc4f6bf6d5b4ddc7ee6fb13a6fb09f24eac64ed13b9dd39f83c9fb8eecdfd1f70bb59dbbf55323f513f29d54db06cefb17937f1fd54dca7627b09afb7519df739b61dcd765356fe3bb29913f29d4edd1ee73a93b89fa775ab26fe3f707d61e93ed27b57b8bdafec77b3bd52fa17587681d77eb56d376b1b49cb7b (by decide +kernel))
    (s 133 (k 6 10 0x7aeb57537e27b56e9afdeba8fd77fd5ed37669b58fca74fbf07dbcf99fcd7681d53dc4fd8366bd77e9ae47cc1b55da6f53f2c7653b09b77dadee9fa6ff6afc4fe3bb49f47d07b89ea7e76da77623a69f4eccfba7ea3edeb6b3b (by decide +kernel))
    (s 145 (k 6 10 0x2a75b34d764b54766b4bee136b1d6acd5da8dbbe4aeaffd632c753b2cedc366db89eb8659fc37587699b9deb57e93701f59eb87ddf2ff5671b7eafb49b92ec7e9cec4ed036b1d77facf5c369dba9da5753b1b7ddfa99ba4d29b65ed076434bee1b6f5b (by decide +kernel))
    (k 8 14 0x10dd54fc3756f737d5fd0dd4dd1fb8bdb3f54f43757feab9c36abd9bd35b9ae9afe5faa7b52ec07ce7ecfb4de9cfd9fe13b82ea7ee2f69dd52fc07d4fb0195371fb65dcdf6bf4e6a4ec069bfa763eeaffd57707b80ece659ecdfd3b41ece369dd9cfc97643f53d9cdceee5bac9a53701933ad5f59fc16dc3709da8eb3fe0f707d60c65b94ccfd55dacf4bbead9ab705f55eb3fd4bf3bf55ecd6e3f406e3fb1d927b29b7adaa6e3fb39f92c95d64fca6d3bacba3b6f5f6aecb68fd49d9adc06cdfa67f59fb57e0b69bb9ceca7d0fa97983e89db7fafed57f35f83dbd683eb0e54eca660dc16ddf713b (by decide +kernel)))))
    (s 156 (s 125 (k 8 14 0x8eec5fe272e7513e9db64ee0e4ed09d54fa4ee3f673d89cadd70fcd69dda6769324ed73aa5f4edd275832e644dc06e3bb35fa7ec5fddf6b9f76dc4f65fb2fd4edc77e2751ed1fa87d97d90ee43b13d94ec76a8ddc75834eed3f747d47dc2ecc7b01d4eea776d766fb4ded1ed63ac9ba8da376bf68fd94ec77d93a3fbc4dd1e5cecefe2742658da769dec4e6cdc2ee3f6b3ba8ea4f6bff29d77dc7fe1371dd54fdbf4f72c74ef737b86dd9f63fe9dd90fbbee27689d49cc1f77ea3f4d768dd47fa4ecefa97ac747ee9b717b61daa761bf3bd6cd07ba3ea4fd27b01b6cd13b27ed37e0f47769f44ea6eb0ed27717b8bec265cec77d13ea9b4dd5ff61ea2755369baa371fb5fd8ef573b09a53ec3d42eae6e1bf21b58dca74fbec39276b7b (by decide +kernel))
    (s 121 (k 8 13 0x4a761bf25dadfc27e476efd5fcaba1ba6bb8bdbbf5dfac19674d74fb6739ebf51dadd1dd3ed9ce84dd176af27763bf2191b6a994b6cfb5ceacf553eb7a3b6d9b83d9df663aeff9eda9f567a9fb53eafed17a6bd53fb0fecf6efb94dbbf5b366bd77faa75dfa7df59c5bb6ae9aeedb673d35fa9ed43abff59c7df61d47d54cefa8b6c18f76cfb89da874efaabb89edc658d79d60dc1f56f707da7c9fd89daaecd7677d43ea3eef3b3799f6b7ab7713db7ed3fd1bb4ff89dcde8ef9f744f771b4eecdea7ec4fd3f68fab76c196770bb (by decide +kernel))
    (s 133 (k 8 12 0xadec2643ec4e9dc9fb94ed36adec26e8faa5a7771fb89ea9f5c3f29b59ea9e6ada6f5ab50761323eeb76c199f6e1d33fc1fd9f38749fb37f43da3ed57771d35fc8f6b775bd90cb1b50eb07643713b94ed6fe13721d5afa2f65be87d90dc4ee4bab5f84dc276432065cdaaee13ab7b77dca74d7f71a6fb5bb40ea3e60da9f6532764cfa3f63faa7b67c55b4eeb3e1ee9dfd4f2775735c6d4ba6f94f436e3f66bb59dc7f5272dee53b259dfe8f9576f5b8feacf64b701d59f9bf56f296e3ff3bb59ec1fd0fab3f4fda2f50fa9ba4b73b96f47ee3b6edb (by decide +kernel))
    (s 145 (k 7 13 0x21f68becff70cd9da3d21ba2ec77d4bea9d92cb9b76dc2665ec4e5fead688dd4e4eea07533277ecb73da8b707d77ea76e7ba93f4ed45b8fdd5f687b09b4eed97e9b446e3faefa9bb11b4cdca6deb69bd5fcefd76d2fa2fae19df2e6ddfb53bace94f6b7386ddfb77facd43b94db0ee83aa5d27dd07573741d89cd5b32ed06a9db2ee13a8dfa8fd0eaded1fe5f386d676e1d59eb2e43eb2fedf6b9baaec96a9dc1ed3bb41f5cfb2fe5facfa27b7bf8fdaced3bb179dff1f987699bbeec27e27357e93701b (by decide +kernel))
    (k 8 15 0xa5d5ffa77553427d4bb41f80dc7ee43ac3f56eb0fd8366dd94ea66eef6c3dbafda6e03f65da2fc2680fc7ed0fb359dbf01da3d25b4deb86b3ed3e4cdc9768bb35b83dc07e2f741da8fc07e3f73bb65db5755becffb3eddee9b1ef59feabf67ed9fe8b76fa0f745d67fd0fe87aa7f56fcf756b6cff45d75ba1ea66e53729da1fa9f563e8bd46dcd6e436abdb6fb8624fdb75c322ed17ae1f4cd29bb6edbe55fc1fe6b74fd4cfb3f557f35f83dceee5b729d88c99da8dc5f6fbb29ba1dc7ed4fab3f94fd17603693d53cbfbb3eace53d45da9d07b27ed9fe6f6cfb86ed37d4bac9a77751f92ea87623785d59edc7d831eee3b743b8fdbd6e5bb319b3b47a4371fd88fdb768bf2599ff35b32ea3632eb7692ea36cdb729b84dd2766bf4dd88fa67d7f2e694dbd6ddf713b (by decide +kernel))))))
    (s 144 (s 75 (k 7 13 0x4dec7fe53b4dd4cd01b61ebbf61371fb80ea6f63f73bb65db3f613f17a0f3cee0fab1f9debb756f66bb8beb0f56f4bed276b1d49cefa5ba93973eb7b8fdbeece3aefabfb35a7771fd52e9c7d4fac1b58ccfb35ea7fe3f2cede7af3d9ddca6ce7747d59fa7fd37b43a3f70db53ea7e8fcc3a3fae1927f019976b9ba3ebd752b1afd9f709d4accff77daaee276b1d89ea7f677701f97ea7e59dca75b32decd76b3d76d01a8f6b9d97c9f997e93b7aec47e1335751f406d9f723b (by decide +kernel))
    (s 66 (s 171 (k 6 10 0x7deb0f5dff13b89ecde59eca758768fb58ec36e13a959932c66ada9f5dfab1b5cd9b6e17b43d8bd93f527ea797feb3d4fdc4eebf6a5d65ec8ed3fb2f96770bd67da66d4fa69d43dcb7573f37a27707b (by decide +kernel))
    (s 39 (k 7 13 0x113d8fd43a23277587669d46facee03aa5f5cdc2f52bb2f84f376d27a9d8f770bd85e9a689dacece3a9df34eb56d9f687d3bfae7567ecf96367bd49dae754b1c7d3b615b52eaffd672e64efa3754f641bafdc4f593eb1a13aa1a13a699132c6e1b6cfd53d2fd7dcb1b9bdc5f5e744e59cb7a13a49f34cb1b6ada9f4dfa53987b2fb24f9c634cb1b5cd9b6d73af5d34ec4fdf742ed676c3a5faf594b48e5bda66debae1ac3277debab3f5bcbfa1b773d84eacede7efb967b13b9bdc2f56f44f57f6cb973707b (by decide +kernel))
    (s 183 (k 8 12 0x14fafb967ab9a0369dd3be9be35dc36d87b11b49eac658eca6d63a89b89ebcfe17afbb64da9f4dfac3f58dae6cdb6b7d70cb3d7ad9bf4832e6ddfa77f53cc3b4cdc5f62744f5e76edd89facfe17677d4fcb79f775fb7decc7deb42f5c370bd79c4bb34ea1ed43a6594fb35f4ac9db5feae6e27707b59e9bfcd7f0df77eb8689daff623693d58cb1d94dac751370bd47ebeed936a7d61eac6d7366db79e90685facfdebaa5a472ded9faa7f43cc3b4cdb0f6efef5d89fc2e67dbcf57fafbb3ddd7ed7fa8f927a6fb34fa5653ec2f5e71bec9770bd3dc918dfea7a27707b03d9af61bed5d46d13b4eeb0fe236b9d80ebd64dd13d3cd0bb59dbbf647eb7b7aec1661da66e23af5f89f9a7627ef3b8feacfe176b7d7ddd7edeba65f58e9bfd7f436cd7aef9ebee193b665d34c418dfeef97f2e6e0f637b (by decide +kernel))
    (k 8 13 0xf7b2fd59da9753b30ed4bab9b3de9ef663693d53cddb85ec7f54f6b3b59eb3ecf7ac3dbbca5b61eade6edae76272ced67acfb0adb3f567a9db59ec4fe1729ec8375fb49ea3fd73a65f58fa4e37da4f50f6efd89fc2e53dcbf5e74a7d63b0db34eac66add07563eb1d53dae6ea3689d64cc3d5bce1d64dac694d9a757378db36db87537ab196f3d6d6fb2fd59dae6cefaa7987699ba9ec3685eae6de7ae1d85d92ed73b13b83dbbf63f44f54f713d89eafed3bac3b67db774f744f63feb3b85ea9f6276cfb61e9ee38ea96d6fafbdc2db76e27ab3b5feace67d856d9fabfd59cc393b6b3d89fc2e53d906ebf689d5bea96e03af5a9b47fd676b3d88cef93f4be91da6f627e65d35cb1b88eb0ed9f699b53ed4fd97ab38ef42f54f6b9b8fec36e0f637b (by decide +kernel)))))
    (s 57 (s 51 (k 7 11 0x19fb13d85dca7623b23ba7dcde85ebee67ec46c9ed4694dc4ee3f6edd4aeb3ee47a7bda3fc4ed9fb1fb67ec4f61751ed8757ee23b25a9369db20dacf62fa93b49ec5e76d9af5673d7e27ecfb79ec4fdf742ee3b69dd89eacfcd769ff5bebbee03afba17f13f5bd1fb58ec2f63f6c3d77dc2f5676cfb4cdc4f6fbb65b4eeaaea8db3fea3b35f65d35d91dc06e3f477567eaba17707b (by decide +kernel))
    (s 39 (k 8 13 0xcfd61fb0f613aefb8fdcee65fbce48ebd763b7079b3a6b99fb35b38db3f5232afd9fa93a2fe7bb5ffa1f513f1ff3deb3ecd72ced1b66bd67fbd7dc36a7d35ead6d2bacff3dfafee8faf5d67daaeddf713b4febbf63f6e1d60eb0e46da4edf76b3d2dcb7d89ebbee27a93b3ddacf51f40757f6b3d83ea37d7f6c3d47d9c6d7fae1b5bc8dd5ffade80eb0eddf66bb91da3f51fb5fb76ed27df753ed4bb3bfbeed2676fbee89d9a761371fb8fed0e53fa9f5ab1aed0fad5f34faced9f677d5cec4f50f6efb55dd27567f4ff84ebbed6f70bb (by decide +kernel))
    (s 183 (s 27 (k 7 11 0x3d763fb01b35ec36e27af3f7ad11b53eb3fe27eb7d59fc7edbbab393bea799f106ebf6fbd8ffb3f59fb61f92d3bb88d13b59ec4fddfae1b92eceee17749b44ec2f63f296debb13f92ec4fddbf0bb59da7f5df48ee23b13d80dacf6176cfb4cdb5762329f57f3cee3b687d65cb79dfeb3d65c6fb59ecdf557546e4b33ecd7b13d55db3fe3f3ef4df6a797f707b (by decide +kernel))
    (k 8 13 0x2af583f1fd6adaff683e6591f68fd43dc4f54f699d59f9bed1faa79dfea7d58cb9a2f723d85d01f7dcb3bb3dc4766b3d7e27f13d79dacf57338685dc96e6bb0ba2facff65dcd7617407e0b356e03b0ba4b6bfd79dceed0fab3d37dc1f57f6efa27eb3d83eafee3b71fd7ada86e3faa79272dee0fb239dff07d7dca599fa7bb59dbbf47f2deddfb17a3f3bf45f6a7b85ec2f567ecfb77c87b4deb3fcc7f1793ba7df4eeb3e46db2f61721ed6766fb83ec7e61ea6e91dacf61768fb80ec076476efd89cf3b35ec175db2cee176fb93f607b (by decide +kernel)))
    (k 7 11 0x10facffaffa1f59fe93d53dd3ed9fb09d77dd1ed4fb13f83da3f6bf24fe27acfb8bdd1f5273bf587eb196733ee4774fd59fa7fd6faefba1ea6e35cb399f70bb82eb0e84d3b997e6fd46fca75376efa276fba77b09abfb13b59fc2ee3f6bfd77cf5d59fa9f6bf6b3d53fd1ed9f74fd59eb3e4cda1f53f2cf59f75fb85dd1f56faf5d77d11ba7dc8ed27aefd85db3e8bdd0f5f7b5fb46fa6e9dec4f53370bb59fb2f603b13b85ccfb8fdc2f5dff1dd4cea76e27f1f94f70bd79eafed971bee0f637b (by decide +kernel)))))
    (s 30 (s 51 (k 7 12 0x48f61740763f40756748ed7fa6bd49c37b7ddaaf567387e1774fb52eb8645fa77573226ddfa7db32c89d3ec8ba4b27fe8fabfbabdacf57f437d13aa5f3ec9db67eaaeedb70bd59f9f7d57aa5b85eb3e70d9eee2768fd76ec2fdf747ed3bb01d91dbee5fdac756f689d65da6eddba99d80dcde7df9af51ba93b47fb3e8bdd1f57fe6f99f44ee53af5f5ce9b7d33406e476c3b (by decide +kernel))
    (s 39 (k 7 11 0x47f5c3afbb70ec2ee63aa5d49e9a6deb671d3dc7d9c36cbd49f9f7e17a77b5cdc7f6c3a93b7dfacf573ee1a176b3d49d0ba4774fb1bdae75c35cf5673bf61745ebbdbcedebae1967f23b25dc2f4fba89a17eb9b86ebd6e17b05a17afbb70dceed1bb0dd55c9d9c3669d46fc07d571bf4d71de4eda96d83ad9d70ea4eddfa9db5fd9df533a6fb76ea7ed6767db35ea9f4ef689f70ea7f6af67db5cdc4edb3acf94f1c753b677d3dd0dd20dd7ee53af5f82c9dd76cfbb8eda37527aa791f66db53e9dfd336c3b (by decide +kernel))
    (s 171 (k 7 10 0x7deb8761766fd49fbefe03b23b59eb87cd7a7df5bfae6e17637b80ec8fdf753f567efba1773bb80ebee8bfc0764768fd59eb3ed6f42ed3767bda3fc5f687ee19276efd53dcf76172cfddf51f51baa7b49cbfb37d9af567f0bf85ebbeddb27ee27689d37e9f6d4fa6f93b6ab9f7b2391f6c3b (by decide +kernel))
    (s 195 (k 8 14 0x1ef63fa9bb1ffa9fc97a9fb4dea6f4c765391f68fd3ec7b933a7bf49eacf53b67db24dc4f603a9bf61cb985369fd5fd9e6e83a9bf1ffa6f49768bb37dbd753fa6f927a77b5cd9df4efab3d37da76cdfa7df85e9ded7374fd9dc6bf47c93d85c77b5ceb3f53b66fb11dc2f573e65bb6d9bf63ff07997f07d91dbbf60f3cee9fb3b93742ee8369bd61d1ff77cbf8efee1d4fda574d7e93967a9db37d9eee0fa9dd70fa6e5cd13b70ec2ed4f61fb59ed4e59eae667eace5cc23bb6dc1f53ba8bf14dd06d37b1fd59d9eeccb1bfe27aeff61ebbfd371aece3a93b59eb0e8fda27573f3bd37cb3b85d9dedabb1fda7ec2ed736b3d85fb86d3f69dd89ec2e4ddc4f53bec3b44eae6d4f637b (by decide +kernel))
    (s 27 (k 7 12 0x4aeadf52bac3b3dd9af573a77b44d9df4df2ce32eafed6f1f6c93a6fd4df9bf4ef296cfb30e4edc8f61744e6ad9ef4ef2aed3ba7df32da2ed7fa77d55da674f7a8db3ecd5b3eeae6deba89d5cd996cab6b3d7ac6fd59cb197fb0db6ac9bb86eac7df7b0da7b69fd85db86d4fa6f93bec3b49eb7659c89973679b (by decide +kernel))
    (k 8 13 0x22f4f7eedd6ccbff35ebbedb3a6bf1fdadee27a9dd61dae68beb2fcf7b13b4dda9ede7b13da4dc765ceacf4fb663b70ea963dda7ece3aef8a747f4c76c3fa0ea6ed1f6b9d4ccb3d32c7bf3ec6db4dea67cf7ec3d49facf53b67db24d9f7533e8f937ae19ab6b3d4df9f661c9db83eacea0fa9e5cd9e6d4ba9b91f267537a59b4ed99645d9bedebb0bd5bcb9b35ec4f5871decfba9ff3bc7dd59f9bed3b67dd85e9ded7370bd8bc9ff35fbef58742e3bdc2f567ac393b70bd59fae6cdf623b85eae7ccb76db44eaffd6724f53b2ff5576a5b85eb3e70dacf56f26ed57a9d98767bb85ec8f69fb0bb25db3f5c3f25d85dceeddbb0bf4ddc7f60be9dd86db0ee83707d65fbce70ec075eb26ed7344ed4f61fb (by decide +kernel)))))))
    (k 8 15 0x23fac1d67eb0ee13b4ff3eeb0ee3f73b997735d59fa7667fcc760b2cf60b4369bda7759fe87f83dcbed57ac3d35dc5ede773bd61d07d47ec5e61dadf65ff3bb35dadf65fe87d61d17b49dacf58723f53b57ed87aefb8fdbeee8bb29f7afd0f653ef5f84da5768b277e0f6f5d61d29a13ad5b80dc1f56f386b3eb0fe8770db91dca75f7b1db76d51f76e9af54b649b92cd5d48fbb753b6edd3eda774e3735b4feafe48e9f667eb06e53b4599fea79db2ceccb6f3d80cd5b52eaffcd7aa59676a7d61dbb64ed9ef57feabb46dc8f527ea7a53ecf9c369dd46fa9660eb3ed1baed92b277d87709d3bfd1fd9f2aeddf713ba3eae7d3b59fd1f277627f3b90fa8fbafdb0753bad59db74fb84ecb767b3b7e2774dd92d3bb8fda1f54fab39ab69d99f6b9db7fd3fe9fb3bb5bdc0769fa879df677d60c9fd5cdc4ed5770bb (by decide +kernel))))))
    (s 132 (s 75 (k 7 10 0x1df5375474db407d4bb01f77d1fb67ec5fd53b1fb9ddb2ee4bb2ff83ea9e8bdbcee3bb1dd49eca6d23f51f44eade77dc7edf7701da2fd0f6afaf3a77729b4febcf59f6b5d67fbbee6375fd4dd43997f11a3f6cfd4fd1fd7adaaf557ab5b77dc96e276d9d59fc7f4dbb29b7adc1f6a7f49d6adcd7cdbb29ba1e9c6a9cb3d86d9b7e0f496e03723b (by decide +kernel))
    (s 39 (s 125 (k 6 9 0x53f567b43abf4bede7b5bf5feb56a3d9b7527713b85d29f94eca758757ed27ab19536cbd77dc2e8fd97750347fd87b0ba5fb3da3f693b44ec1ea3eaced3b71db (by decide +kernel))
    (k 8 14 0xa9d8ffa27603aefa3f6a7d67d17f8fd3bb65db5768733f57f41ed97b35a9fb43b94dc7e67ed7e64ea2f623729b9eecd7653725b92ec7edeb751d67fcc7ebfa6da53751d54fd4754350ee3f705b67ed17e6bf45d88fcc6d17abfa23f29b9aecc757ff29b92dbbee276cfda4fcd7dc3a6df86dc9763fb43ba6ed0e36dca6e3fb0da87a8dd5bc6db94dbd6e476a7d35c6bd58dc7f4dbb25b8fec16e53a6dda4d25b7adacee4baeff43ea3ed9fab1b92eae6d5769fd94ebbed6f70bb97eacfd1bab3f59eac6d4f106d6fb25d59ea3e5fd0db70dc4f62f3becdb72fd92d1db94fb87527ea7a6bb17b9edc4f51b41f56f68fd5bcefb6cdcd766ff37d8edd4767751fe6f2b74d7eb3a4b6efd54c6bda2c8db98dc4ed53b35a47735d59fcbed9f6a7d9bfb3fddf4df5dfb3db36dca7e3b22759f23f51fa69b59dc96e176f3b (by decide +kernel)))
    (s 66 (s 171 (k 7 11 0x3ef677a87d92dc2ed4fabff77d13b52eb3e8bdcbf54fed9a17b29f98ec4ed676dd967b25a17f1799f6fbd98ebbfd3f44ef17641b6eea9f663725a27ea5d8bdd7ee8fab1f98fac764b6f3da1ec8eddfabfa2768fd59fb3e85dca6d63b31f89ed67617725b79ed0f6476bfd89dacf617729bd5db3f647b0b91ff5bb61ebbfd27abfb29daff59f1a6e53ac3f43d2fb21d9b6e6bb31a47b13a4b707b (by decide +kernel))
    (k 8 12 0x2cf617b4389373ba53e8dd6cfcc6e53abfd77dc2e92dd0f64bed5d9adb6766376db37eb3fd4ba9f91366fd4fc93b43eb3fd7fb01f49da7f513607b83eb66d236d9d49d07d44dacf53b67bb92ec2fcd7acff59ccfd59d25b77ecc6e27743d98cefd59c53b61ea56e3f6a7b77eb0fca3e7bd35fbcee3fb2fa53ed599f70dd7dc5bd67f906ebf6a7d67cefa0f687d26fb3fd6333f4f724ed9fb31a27f2f967b1fb53dadf4efa93d5fda26d4b4175f7376ddfb1ff67db7754fa7bb77eafe4dccfb15dd7edabacff59eac6d23a7b8d7725d98d13f97c5dd94fb568fda9ed6faa7d88cddb4fe9ce67dd7ecf7b1fd53c51b13ec7e97c9f8df33ef17641b3de9963bd13d53dc1ef0f637b (by decide +kernel)))
    (s 57 (k 8 13 0x92eca7e87aefa636a9d85d3bb83eb3e8eccfd91dacf617f23a4b6cfd89fc8e98ddb6e0fad9fa3c93a27b17967b23b67dadf6176bfd61cb3a3f691b59ea77d1324e3ddbcf64ba9bd77d31b89d94f6176b3d89f94e4ad1fb53db7764bf25d98d13b8bcb3d2eea3634fb3ee3f67bd4dec7fd9f75fb53ec4763feb3b6ed47d89fc5e8fccfb67ed1fe4733f63f78bb98ea9f5bb71fd67dd7ec83731d91d3bd91d11a3f749b7dec76e27b1f94fe7dd49d1f8df707b1bda07647b47f8fcdddafda76d6332f563a49b79ed46d3bb25b67dcf7617497e63b23b5bec47e7bb05b8fdd26e3faf3a3fafbb8edc8f603e49da2faaea8ecc6d9f71fa0f667b (by decide +kernel))
    (s 51 (k 5 8 0x113acf9632275436b78f7b1ff85d01d86ec77e5371f92776dd47fb5655ccfb46edb7d63751b (by decide +kernel))
    (s 171 (k 7 12 0x8fd4fc87f85ea4e45dc2f647a87db3dcee67dac75271a6d9fa7db47ea4e38d96ecfba89f67ca7d9ddade31dc2f54fecfd58c55f45c65b58eb3e6ad9bee53acfd8bdc5f64733fce3ab1b20dc5f6bf747d80d07b53eb3e8edeaee17aefd89dca7d9fb17b8beac667c41b80ec8fe93747d80d07b49ebcf54f6cfa3b643b (by decide +kernel))
    (k 8 13 0xdfa71d3bc89b58d1dd9dec7ed4f73bd67edb6e3faa7b2ddb3f63faa7b3cd9ef4e321f51333ed634a763b47e53da275274c759ff6db44ea4e3ddcef63feb9d89da9ecb7751b58ebcf65f33ee53b17d97c41bafdc7f623eb9d8ffcbee9374dd8ffbce49ebeee3b6efd67d07b53e8768feac667cd5d53dceed6f28697ed9e5bca7d9dda3750f19763facf8f7689b58c77d44e9eed4f655b6ae9df4cb689d3dda9e3cda9f557a93b6aee2fd57477d13691bd5d9ef50facfb58cd5d3df9c644d9df4cb5b638ea9ed4fa93967a89b3dd96edabb1ff67ca7957a93b48dd46f0f637b (by decide +kernel))))))))
    (s 133 (k 8 14 0x137d6ac8fd54d9a7687ef5d4af9a635d9ced6be9bd53d3b9c31af54fe9b8d3a8fb7adac6e23a67d35d93f523ea7b89fc7f51f417e3b66bd47fbd6d8364fd39c89f53d5dd7adae7513e87d53dc76d1fe8fd6ac8df70ecdfdab5c7c7b68fd9bd5bb43ec468ed37f8eec17e6fe73b82eb56d13a8fb34db3ed0fb1dfafec37583a85a53665b1eeae6d63a6b8e7713b80ebcf653725a53b37a3b73bb4fd9bf54b417e4baedb60ec06d63b41f89cf5b94ed0e43eae7e0f633da4fb56e3b71fb59dae747bf178d7f1ddabec4ee0f707d67da274d744fd73a77b43cefb8bebbf49f68fb55da6765347fd33b29db1d9cf53771ff8edc776776b7b (by decide +kernel))
    (s 125 (k 7 11 0xaced3e58eb87d676dda5feb1d6ceaffeb769fd65f9aed3fb49d5fda4ee276c1d60ea47e27749dabc93d5cfc1eddb71db58eb6676e9aee5fa99a53e8fd61dca763bebfb49dc5ee2fb61d97d07893693d45da6f56f713d98d47d40c73d43d13a2fac3b49dc76d03b29d49dac67adc06a8db0f513f05f61ec06ddf71fb (by decide +kernel))
    (s 121 (k 6 9 0x10ddadeb87e53f0df97dd6f61bf17b7aea3f63b6cffa4eadf66f71df6cdc1ed4fab1d59ea9ee536d9a53aeff9dcb5d61c49f77f9aeea3b37f6acb3b9becc6d9f713b (by decide +kernel))
    (k 8 15 0x56f693f45fc2ed6f493e89fa8d49b8edc17e5fb45f80dc9762f4eed97e93d4ceac6e1beb9d76fc7f573eedf59dc1ee0fb11d70dbd69dc89d35d11a3faf5b9dcb3b94ecbf64b4a768774fa3f6bfd35fca74db699a1b6c3b80dc8ee23b77a87ac1fafec46eb7729f67eddfd63ad5ab7749b4febb753ff5bbb2ed86a4cefd98dc7eec3b29fb0ed7f63ff37a87749b67de4ee53aabda6da4763b53fe9baa5a6f743ba8da9f5dfecbd4fdd3763f68bb9dd05fa4eaaf6a3705f5fec166cdd976fb4ee92c818fbab3a93f319736efda1cefd98dd2655dbb6e0f6c9da8fcf69aed47e7b526d23b43f67fca6deb743d8ffc7f537acfba1fca7dc3ab9b36dd3f6a3b23da1dc7ee47b43fa6ec1694ca9b60da7f6cfb37f67dc46d33729dabcc1d67fcd7d9fb7dd8fdca6e87749b67ed0fe77b05dbcfd36d53737d55c9fd5fcb9b9beab7557749b9adc1ee03713b (by decide +kernel)))))))))
    (s 138 (s 145 (k 7 11 0xadd52fc27d4bae1b43ea6e5fea6fd0f426e43a9bd6ada769ddaceea7abfd4dea3ee6f6c3b65ea775ab2cee5feb3d4fdb875672fee27701f9bec7766fb13b6adc77643e8fb4dece7e2fa6dd9ddb56e1b2fedf776fd59eb3ed4ba8199fea5d4edafed63aa9b61ec3756768993b4bf5636e1b4fecbe58fadee6fb29d60ea7658d41b4decdeecf6b3d4ffc4ee176f5b (by decide +kernel))
    (s 137 (k 8 13 0x1ebb2ff35ea7edbba7fb6aeca655ecc760beed90f67fb8ce9b7e0bf2fb52e9f64fdab7cffaabf94cc1b65dd3f603a7ff9bfcee9bebbec5d9f6cffaef9f7709d97eca645ea969bdc16e636c3b9dec2e94e9a67adcef5db729d54fbd7e5bae1f4ed3dd8cfb56e0372fb4eec67e53a9d9db42ed3f6b3b9cec77debb39f94dca7557a81f52d05b9bdaaf5f7f39f7ded7f5573b6dabb63f82dcc6e0bb29ba3da9f4ff247527693d3ee9eeeb7753d86cf5d45fbbeaddaaeef7a63d21db2ee5f6a5d59f95f6bb56ecdfaa5f59fa7753f747b4de98fcf7a8bb53da0755327661fc27557753d52d9fee776bfb (by decide +kernel))
    (k 8 11 0x27f72733f6a76abf98ec169bdbb761b6d5d83eaffe1b70dd43d93b86ecc7dc3b67b55ec9683dd4ee03a9df55cc3b8bdaff597b2da1b6abd8eea97deb26e5fddf766bb5bfb0db0ed37ad5f86cbff9ddc5ed6fa8fa3ba9bf61d3badf6b3d8eebbfd8768ffadda1f597f5fd5bda3f63bb7daa33bed8767fb9bdbeee53b09f70cc1d59d1db67eb2fd670dee13b1da13b53b82fcb74aba7df9ccc1b7ada1eddfb5b917b05b58eade59d83b82ec27deb54ed37739d9ad39d67fe0ed4bb3dd7adc26a9dc5edf7afbd84db868eea6ee8f69bd45fadfe53aa9f4ee9f6d6769bd5bebeed9757e3fdb2f53bab3b65ec16d3f6b1d40cb1d64db2f67bf41f9cd2df52db3ee7770bb (by decide +kernel))))
    (s 156 (s 137 (k 8 14 0x217aa7f52eb66eb7b3ba5f74fda7ed46d4bb3bb85fa7ecfbb0bd5cdc2f53fab9b41daaedc3b4fa1330eea3b3ba53ebfb54ec27e5ff0dda3dc87563ed9b8bec6690ccb8fff0bb7ddd3765ff1dac7b519c3437593b2ff96faced4f729b59ebcf5971fed03b11a77b25997723d4efaced3f70bb7adc6768b1bf5031fec8fb4fa53b63fb3dc3697d9f75c32e753374993f697d9dea9edc3b2dd8cd8fed4bab98afe6badfee1db5f91fe8f683d9dfa9ecdf6b9d83c7df8cea76d1325e8cea16d3f6b3b43eae7e2350f64373bda1fca6e93b4fba7ecde65e9ff5f7767b97db0edc3b4dda4da37537f3bd52dc36d1ba9bf9dea96d676bfb80d9f7513a93d24dae6cfbb0bf54c9fb4bd11d6cfd0f6536bfb84ebee84ecf6d63e8bd4ced1eaddca6d876efb (by decide +kernel))
    (s 133 (k 8 13 0x92ec1f64bea5a776b3d70dca7603f25a13751d5bd1df94d43f92ed7f5ebacfba1db3f5df33f4ff737b4ddacf60ff23f59eb3fd17f83d86fa7edebacffa9dcded0f743d94fb3f687eb9d83dc96e7773bdc2eaaeb0d1dfb8fd0760f4a69ddb3f62f783b5cec97eefb7ddc1dc76ed3b29ba1dd3eeb370dd5bfd3f5e73ee7ded0e59ebefe9f6a5b9dd8ff677a9b8d76fbf77d1dba3ed0f5df6e1b90dd6f5dfb43b8eeca667ed0ff0745ee6f45f56754762ff1dd9bda96ddfb85f8efca69bfa8762f67db11dd3ed67b01f67fb87d6fa8fd59dc76d67b379eb6b7d53c85b59eb3e54da6ee9fb0dda4ec07d5b77bd40dbd76a76cfd79dcded0f73db (by decide +kernel))
    (s 145 (k 7 10 0x33f567eb3daddbee83ec265feb3e80db2ecd7a1ff5ff9f7e03acbf65e9ae5fdae6d9fabfd67c7db80ed164efc0757fe6bf6ada96c6f73bb3deae7d1f15fd9f2cfe5fb35f56eb86e0fb2db65da1ed97af5d7aec26ecbab3f80db3ee53af39ebacff84dc5f5b33eed1fa6dd59dd275f7701b5fda6ed37b299f733f5ebf09b97e94f65f427d1fabfa2f66db9bed26e036c3b (by decide +kernel))
    (k 7 12 0x23d4dc99d61dc07d4ba6f93721e60ea66d83b4fadfec1d5fccfb41da9759fa81f52c6db61dc07e1bb259c3b25f80dae7633aa5b76dc1ee776b9d94faa7e7bb19b54ec37e3bf5bd9dccff8cdc26d4bacff67ec76e77f07b94ea6fe13abfa0f2aee2f6f3baded9f677f07b9beae7677f01b83d21bb3ecefdb34c750fe85d9ddb5769fed5d90d3bb80dcc75b372fb8cdb275274ef54b69b90fb3b973eabb52edbf677693d43db2eddbea5d8ceb0edb3687d52e9afcdff3bb9dea6e5fdd3754bab1a43e6db61dc06e2f6fbb (by decide +kernel)))))
    (s 144 (s 75 (k 7 11 0x13bd59cc39db53756f2e7e1bb3bb80dbefed3b01f80eb2fe776f3a03a8f9dba939576fbb8bdc1e6cecc7e3bb3dba8fc9658eb6652ec06e776cbd80ea7f72773bb94dae7677a9ff59dc36cd7a9f973a93f77daaee27717d80fbb665face86ebefecfb65f80fb2ee5f6b3d9dfc0759769fba3eb0fd1f6b5d80fb2fd9f723b (by decide +kernel))
    (k 8 14 0x287b3ba17ebfd91dac75e7afba172ced0f701d46ea9ed3fb3bfa3daffd4fabfa8fb0bf4fdacee27705d6cfbef51f6f5da3ec26ddbafbb4edbd75dfb13b94db0ee03b23f5feade7ddadf5c342edf7b01a03ad5b91eacf5f770dbacec8fe2f3d6d6fabf9c360fa776b9d83ecef6176b3b43dc47677b01b80ea3ed67acfb91fc5e3febbe5cfc2ed3767fd7debb7db3357677f01ba8ea2e91eceee536bfb80ed1fd7ff0bd4fdacee2768fd9eea77e53af5b89dcdf5e7f11b7dec16d8776fb79ec07647ecbb7dce1d85dc07647e93d5ffcbf56f6fbb53eade5cfc2ee9f69fd59fafe79ec8e85d0db91ec2e80fb56d4bf47d70daff573acbb07dceee77b0bf58fc2f54f6b3f43dc07573f17f9de9a7e03e8f967acfb91da3f567eb7a1769bb3febb760332767b6bfb8cec2e5fd01d92c9fb59dc4eddbb23f82eb67d736f5d2bed7e84db67627aedb7dda76d87781b (by decide +kernel)))
    (s 132 (s 84 (k 7 13 0x32f62746765ff07da8ecbe8cdceee77abf93748ed9f73dd9eecbee27f179f7b47f91dac6e33afbd77c89f9ed51d9ed19b9bdc5f6334d6e6fa8ff7ad23b85dcf754bf19f58ec4fe5f6b1d67d37f9afc8ee0368bd9dd0df44ea6f5573cee2f6add6ed0dab7b31aebe83ae7eefdafda9f66f68bb9bed7e9ddc4ed97b4d913eb7d6edc0766fecfb47eb3e59dc2ee03a8dd58fa0ee47729b (by decide +kernel))
    (s 66 (k 8 13 0x2c75b32375df4c7e234beddfb3df67eb6698db5766b717b9bec2fe6fafbd85d35b6cdc1f66bf01b8cdd57633eb1d6cd31b83ed96a9ecde80dd376b3f0bb9adc8ee17b0bd7adc37647eb1d70d0bb80dc96d1bb0ba332cfd1fb37fa1d29f92d0bf89d01d5ffaff59f723b4dda776034176536b9997ea7d67d07967687b67ee2f5f7b5fb6cdc4f597b17b94db0ef27705d6cec67de772ff8cec1ed67b37fa1ed4fd63ab3f80fd0e9bdc96e03ab7d79eacee6f729b85dcbf59f4ef49fe9dd31dafed3fb5bf85d01d5ffb3e9dda6e41db3f677ecfd43dc1ee47729d5ccd9d80ce1d94dafee8fab1d82d3db94cc3b4fec2fe332cee2775db (by decide +kernel))
    (k 8 13 0x3ef61750e7ded0ea1ec2ed67ab7a53abfb91d8ded67b5bf79fdaf5f72cf617737b58eca759feb3b91da1edf7b29d91db0ee03b0bf4eebd7e17f25b67ec1fdf7476d6fb5ba03abfb70eb3ee4773bb80ec075dfae1a536bfb77eae6db3b019dfb29b61dc2f633a9df4fdd6f57f719d97dacee27717d86ec4ee5fb258dbeada27f13d91d47b58db3e7dec4e91cabd79facf5f7679b6cdc5f5f7b13a5f725973a9bd9dcd5b86d23b80dbbf5b3b19f7ddcef60f729d9dccbf47eb0ee2f6cbd4dcc3a4775bda3cc3d59cd9b80d2fd53dc4ef276c3d9dcf3f83d47d9ed2ff92d25d94dc4ee5fad9f94c8fd65ea7ee036cbd67dc8eebb697b (by decide +kernel))))
    (s 66 (k 8 14 0x4a7563b0db8bebce85ce1b3fec0665fae6d97afb963ab9a17afb9c3729d77d319eb6a9b91ebd76b7ef3b80ebb67ddd3ee2fa81f54eca6e83ab7d91d29b86dac760345e8cd0df79ec666ada96e2faf3997b0bb7dce1b9dd8ded1fab1f70ec8f617a7fb5cdb2edebb0bf58fbd7617ea7b59da1ee53af5f5ceb86e17eb9d5fd17b67ec0757f723b4ddc17587729d3fecbe80dca754bb01b56dae75abf05d53d29b52e9f676da975f7406d7f6edd35e9f694db0ecdfabfd85ea7ed1366fd85ea7ed636edd48fae697fa9ed67713b (by decide +kernel))
    (s 75 (k 7 11 0x87d61c6fd59d3bb8cfc6761b3cede7ad9d76cd9d65ebb6ea372fd37ed3ee776fbb8bdc67603ecbf9dfc1edb3afbf83d59f7aec37597f01b86ebeeecf687d86fcbee47707d76fc8f603717d3fc9f9f7ac3b4feaceddfb43f97cabb4deacfdf7a99d80db2ed97b0db76eaaec3b751b59e9afd4f1bf567f5bda7db2f5dbab3b80fd9ed23ab9967ea7b97da07603eb9d60cedb65faae3fd9ff533a6bb91eacee03e9fb9ddcc75673b7e0fef5a4b713b (by decide +kernel))
    (s 84 (s 137 (k 8 12 0x59ed0e91d49f53eacf563729b52ec8e85eaae88db66e1bb11f91d01b26ea97d2b5275571f6ddb6efd6cc99d5ceb86e036d5d55cedb55ebee53cefa5fac39971bed87acb8ff69f893767b32ea975db2e6d97b0db44e99655dbd7687eb3a53eedd70cb9b52ea4e76cabb82ec36c936b9d85edae49ced957705d86d876ea374ddb5d45f94ecf6d3fabfa476b3d6acab9c3b69fadd3df86dcbed63a6fd2bdac76031fee1729e9bda2ef0bab3fb3ee16adda9e65e95fd67aa7b76eacfcafe8dd59fa9ee5f66fb6cebb6adc57f46ea9ed7f6b1d4fdc676f3b31a7b416e0fa6fb60ec07cdf5aed7faab94b647d60ebeecfb3b6cff73bb (by decide +kernel))
    (k 7 12 0x19facbf8bfcefe77af5d94fc37e5f7179e76d9d97fc67e0fad9f5febb6e2f6fbb77ec1677eb86deb50fe0bae1a8f6f5d47ea9667cb391fab3a9b71db9bfa1ee23b17997af5bb3eacfe3b69bb41eaae65d5f8ffe83d44eb2ed3f6cfa7770bb7aec2fe233b7573f07b52ec1fd73ee1d88fca6e036b1d6cd079b3a93963266e1b723b (by decide +kernel)))
    (k 7 13 0x1f7b43a1bb23b7debef5ebb1d9ebb1dad770bb9bdd0765348ed0f6fbd92ec1ee87b67f32eacfd9727ed3fb5fb94ec7667dc2ed9fae1f86fc8ee77723d61da7f5df4066cceda53b0b9c32cfe93b0bf4fdbbe77ecbe85ec8ee93e6fdb5d37b80ebb637fd0eefb67fdb0d4dd6edb8758732e37dd9ec93723d86ed6fe9f70bdb5fcded1773dd92dc07687e9fdafd0bb53eb86e77713b (by decide +kernel))))))))))))))
    (s 119 (s 101 (s 97 (s 67 (k 6 9 0x82e9f7557f15d7dda76d57b47d55fc57e47717d33fbeed13673d85fc2766fb758e7a7fb8ae9f7d3b70bb55dc874bfb19b84d1fd49d479abb37b8adbeee7f689db5ec8e9bdb0760b1cfd1b733b (by decide +kernel))
    (s 59 (k 7 11 0x80e9afe0ba93b49ec07513f7dd94d15f49dafee67747d8beccee03f01d9beccfe0b689b82ea4ee476add19c5f927a6fb4aea964ce9feea3b43f54d35d96daa762b4ded1366dd4cf9ffe6fa89b9fdaaee17739d96ca5d44eaafe2b743b80ecd7557f15b44fa4e8bdc07557b0bb8eed1ee5f70bd3fd37b8bec5f51374bb76ec2691ec56e8fa79d44dcdf69ff09893689d4cfa962fdc2ee7f6fbb (by decide +kernel))
    (s 139 (k 8 11 0x8fd33c67d1cfd0ed1fa47f33c6db4ccfdd82d43f36ea7f533701b35da7f557e37d36eb3fcd713ed7f715d7dda76cd7a8d91fe79d4ffa7f533637b36e99ed13667d82e9af557f0bb4fda3760be5fd3cfa1751b6fbb8ae9afd4bb15f44daaed1f715d49f98f59fe89d8ef9aec6f6bfbabdc57573a99a47777d8afa3647fc5751fe67b44dc5748f1afcf3a67a2be9fb46ea3ed3b70fb4feab74cf66bd4ffa2758323eefb669d67fa262fdaa74d7e89d4ec8fb87dd9f617b058bf745d9cc89d3efb5654da164fd9cf643e5ff44ec3ed13ac1b47da36cd3a8da73b1592765ff4ee93f5276cfd52f8dece770fdbfe93ee2ba91f46c93a47b39a2b276c8f6a5d1bd9aed7f733b (by decide +kernel))
    (k 7 11 0x5bf4f3a3df31fa3e4ed9bf583b35b8af9bf4f3457e1f705d82ea36e6767fbafea3f687705fafea3f6876fbb85fca7613ebffafeafe54ec5649f9bed53acffaffa2ee0b72bbafeaa762b42ee1f6bfd56eb3fd5356762babff99dc06e4770ba53b23f80f9e761770fb8eecfe8aec8ee3bb1ddb0fca6e1f6fbba3d9e757f42e44eaa7df7a7df5cfab656e9f654dc56cff739d70e9e7d4b456ce7276e6f667b (by decide +kernel)))))
    (s 112 (s 86 (k 7 11 0x2af68735755721750fe81b50dce7557e4bd37fa06e0fe8dd40eaa6a7d99ee37a97b21da87557a7db43c87d94e8f6e17aa1f9cda06c7366dd82c73d3bfce74b3a73b43daaee0bb0793f236e0fa73d39ecced0f6a1b91ebb765354f4bfb23b8bd01b8dda5ed27673d55fa8685f92f4e72a74cf68dd85e9bed0f6cfb40eaae46eaaf617659b9bec3e90ec16cfb733d8dced957b33d9bdc6e85da86e0f6cfd8dfa5ecff66dd43fc2f4e7681f4febef633e87b41dc2f613e87d39c858db466d4369db (by decide +kernel))
    (s 92 (k 7 13 0x46f62ff33d82dc2e39e9dfe2f1f74dfe9f92f701b3eec57d3ff35d3bf9df4e71b643daaeeefb15f91fcbe35f9f753f68792f72bd3eebb64fdc5750f679b44dc574d3e6df43ecafe371f6d57f33d8dc7df4fd96751320636f9774b3e7db43ec57e0ba7df83d9becbfaa98dfa69a2b679b85d9fee03a6fd8bd0bb95c5ff80ec8fe0f1df4b3a87b7dd0bb9fd9f751f45f5f7717d91d17d96dd9ed1746ecfbb07fc5f97fe2fa73bafec8e5fcfb8f3733b49da76 (by decide +kernel))
    (k 7 12 0x1abb07d55dc0760f48fe874df613eabd45ec6ee6f41ecfb709d83ca1b26da874e7b07f4ad9c74b3e83f24ea06e13a7db52d8e6e7fb23f8aec1fe3770fd8cfa4761f4a6e131cf51bea9b80da07503aab9436edb35da975aba8d8e7a67f50ea5ed036cfb39e9de55d9f75f758e8aec6fc976d5d52f97ed3f689b4aea07d1ba8dd8dd07f50daaecff649d8dfb5699ec6e38fb5646c73b25e91f60fe778e7695b8bec6f4bff33d39dc1ed43693b (by decide +kernel))))
    (s 118 (k 8 11 0x45f647b17aa3b2fd91c5fb4bdcff4f3b33b43dbeed2fb23f49ecb7eaff17b96ece765325fecf71bb2deaaf6176abd83dca7683416e2b67db91ec5e85d0bd82c77f24da4f62f45f5fbb3fa4766dd8dda5ecbf66bb99ece7e2fefdf97ea5e8ffccf62f701b96ec1ed3fa93a2f4a7647705ba2dccf513a5ff7dd9a7493a89b83dc5f53768dd8aeca760b70794b6c1b6aece68cfc56a3ec67dfb749d43ecced17416e67b33d4fdccf57ff05927693da0c9f957707b5cdcc6e0fa9b957a97a83b23a37b31b83dc8f6834f767370bb9cece769ff17f8adce762ff31d2ffa5ee37687d99dbeed7371db (by decide +kernel))
    (s 106 (k 8 13 0x67d52e9ce3bda7f4df25ee6bb29a2fb93b95d01f36eaaf493e658f34a760b67db8ada26e5fb47d97d15b44eaafe7fb1590f70bb3fdc2f4fbe5ff99e99ee53afbd8ada5ee2bafbf99fa1ed27705d4bec17d2771ff3fe907d13a87f99dcbf4db701ba2d92753bf15a67ab5a0be9bb3eec17e0bb05d8ada26dfbb33d82da4ed73731b49ebefd23f29d44ec56d4b689d3be9ced5342fd13a9bb39ec2fe17a89a73f33b43dad6df7a7df43e9f7e2bf0bb9ae9f760b69fd99ea1ee3f735d55f9dfd0f42ed13723d8afbf68aea5f657e5ffabdc16e2ba87f85da4ed7371db (by decide +kernel))
    (s 103 (k 8 12 0x107b21d5add5e41eafe39ead6e6772dd39ea36d3bb55f3ed33da8dccf6cf6bfb88ea0f63372196b707b88ec8f62ba87a676bfa0b69bba7e9ce8bfc5f6af72dda5fc5fe7fb23b4bda6f667f17f2fec1fe2f17f60ff33b9becfee476bfb8bec2ea5ec0762f673d96fc2ed4b72fd34d2fda0d0ba574fee236b5b7adcaf623b29aef65fd52fc6fd3f67dd98c97d8ddcce97d9cf617f4fd97f9a654ec2ed4b72fd8dfc6f617711b4becf7697673d54fccee0b6b5b88eaaf4d3f11d55d39d9aca1b40da969bda8766baa5b8cdaaf5034afeafb53f97d4bb8bea7f66f733b82dab6e13763d83fa4f4fbaa5b84dcafe57b3fb9bea6f62f733b8becde7efd8f7171f7d431f762b707b8ddc174e71cf51bef5b83ed77ce7f3dd85ecdf4bb7118e31f6d53705d84c97b52dcaf4e7b0bb39ece699da1ed6b71db (by decide +kernel))
    (k 6 12 0x99d3efcc63bea3e2fca5fa3ec8e87dc76cd7b09b47ed0e87d01b3bec3fd73a77d87dc76cefa77d87dc26e17689f8aec2f4bf6b9f8aec2fe1f67fb95eca63beaa65cfc2ecbfe93b (by decide +kernel)))))))
    (s 97 (s 135 (s 66 (k 7 9 0x13ba9dd27d9afd03a6bd46da3edf7afbd98c8db3fdb87653e73d39eca6d8b73dd7ecb9f35fac6d6f64dd17e9ced1f48f57317fd1f2c6d03ab1973276dfbafbf7de94ed371fed0f6bfd4cea36ed7b5fd95dc1762767bb44c7bd5ffc474df23e3cdc56e0bb13a53b29d99dc4e4ddca75e7f4bb82e9ef60bf5fb88ec5ee57731b4eea1fd33237663f09a53743d94ec26e63416dbb6a7b (by decide +kernel))
    (s 122 (k 7 12 0x99d4efc2fed7abfb55cb1d43ea9ed3babfb2ce9a647f94f68b276d1b687d55dc5f51fea794fb0bf8becceeb3679f5cd11d8bfbcf54f689b1edd2ee87b3dda0fc96e87b25f8bec8ed33b37d2eea76cf36aba57711b8ad9ef603b23f8ad17f35daae92ec5fe47b49da9fc56e3f446e5769dd92fa9f56f52f56fb43b95d37b88dc2ece7711d8ecc5d44d37f39dae688e9fe3efa1fd576a9b (by decide +kernel))
    (s 136 (k 8 15 0x55eaa76d767bd94ed1e53d73b58ebb654ed1e8bcc5d58cb7b46ea9ee5366bba5d9ff553b37b53ca9d9bfa1ed6fac1a53addb82ed3e8add4ee53b1f96ff1fd3fc87bbbdc575571b7d8b45ecb3a79d8ada1fd6fa6bb70eaa639d77f33d37f4dec576abec5a6f687b8ae9e7e2f67fb98eadfe3f63fb8beaafe2be87f94eadfcd7777d23fcdfd53b05d8adc5ec8fa9b90f67fb5bec7ecd372bb4dea1fd6f1b7d8b52fd1fb97a87b01f5bd9aed57b4ba97b4bd7ed9a6e8f747da5fc165bd1fb91da3f53b2774cfab787b74bb3eec768ada774b70fe39d99f56f5bf51f277647296aed93ed8bab7f39dca74e7ed595368db53e9cfd4fb15b4ef9cf5534775c3456e6f687d6ad9e6e57ac5d62ea26ca768f95770bb (by decide +kernel))
    (k 8 13 0x10bd5bfc9750f66bd95fbeeacec2ece76b7d43ea976036a5d85d9fed8b2a6e27b0bd3ffa266adcd7687725a2b6b7d62c87d44dc2fd73b43f85fa9ecb76fbd7de9a6e17a8fb8aebef55369fb39eaa685ec96d73a73f54cfdba3ec57e171ee4eca9d44db56d13a73d54cf3b9febb7d8b2c67edc2f51f26e85ea36e4b669b91ee2fe972a629e9cee53b41877e9ba7ff53aef69dd54ebcee17b25b9bd96ed0f68bd4dd1da13b01b4deac6ce7ac5b5bdb776cbe87d44dcaf5bbb0bb39ddaf56ff05f94ed2fdabb05fb5dc4ee7fb1df85d96ed4f71fb (by decide +kernel)))))
    (s 153 (s 110 (k 7 10 0x77d7ed1fd8efc26e47ab7d39fd5f62b693b5beca756ff2bf53da16d17aa7a2ba7df42c93f5cfaded0bab7d3ddadf6b7753da5dcdee3f705ba1ed2e49ea9e4eddf762bf7dda5da175272dede7b4bd89ec56e5f677b5cdbd7697f15a97b5f8ef647daffd0f6b3f4bb53dd6761352fe472dee5371dd96fd0f4e7f159eb685a6f70bb (by decide +kernel))
    (s 95 (k 7 12 0x2e766f277663b4db94db5754fab9b82db5762ba8597372bd8afc5f6334e6e136c5d95fc06e2fab9f42fa7762bf19d9cdc26d3bafdbb2da4ed1ba2fd3dda9fd0ba5ff5cfc8e95ea9ed27705d91fc17573f13b3bdd26d73b19d5ccd5b98ebcf50b1f6dd34c762fe6bb45cb9d4ddae76aff17a6f4aee0b747d91fc06e5b6a7d89fc574ffb15f35da6e79ed2ee2f6f5b (by decide +kernel))
    (k 8 14 0xd5d5ceb56afd9775abea9b3beade5cfb569bc85b2dec8e91ecdfd5bab9f54dc2f4e7677b2feaa753f6a7d56da16e93723d5bd31d60e9a628e9f6d5b456cbba93d4af946cbfa69b54da2750b6b9b49e9a65cfcde8afc2750b68fb43ea4f56f6d5b91e9afd6fb31a1352ed4fab7a57673b8fdadf62f51751f6b7d6adc8f617a6bd91de9ed6ff79d98d4df97d17b85ed7fe17a5bb44ebb65bd4bbabdae6e17ab7a6f72db6aea4e39ed17dab45ece7aa5f9bdb574cbb37b45dcdf527ad5b39cb7b80ea97e17acfb85eb3fd4f16eddbb1d94faeda0b701a3bb09b8fda774e74c7673673d8feb56d53693b84ecc652c85b8cdc5f63fb01b6aebf68fed37e6f693d5bdc16e5bb59f6acb7f96ebd64ddc2ee4768db (by decide +kernel))))
    (s 159 (s 91 (k 7 10 0x129d79cedd8cfbf6d27b199bb426d0bab1a97ad5d88d9ef5ab1cf653685b53d9ef4f7b6bb42e9ef52b65fb5ffa4ee0b72bf46eb17d2747f623efdb8fed0f63f45768bb1fb88ec87687729b95da4ee0b723b6aea9769f3d694dc6636ea9fd6352763b4de6ac79b8eeca7ce735646dc16d03a8596321750bb23b49dd776bba6fb42ea67ce7ea7fa5dc4752748ee537379bb70bb (by decide +kernel))
    (s 83 (k 6 10 0x54f623b4bf3dda6e5ffc1688eaffe13eddd5fd09f49ea166aea4e13dc16c676bfda8db77623afd97f725b95dc7f563b8ba43b11d4ef9aee97b11f47dd86d83a8ffa1d5ffa5d2dd84d1d893729b6edca750bad5b94eca7523ad5b37dd46e0b70bb (by decide +kernel))
    (s 67 (s 155 (k 7 11 0x2d7b05f82ec5760bb29fadedafe2b6ddd67ddf6e53b25b88dcaedbbacfd82dc8ee3fb05f9cea0655ec46d636ddd55c9db8eec47e5b2afd8b67fd82ea36de7ac1d88db76e73b2dfadec8f65b566d3ba8dd54dc76e236abbb2dd8767345762371fd4ed1fd58d94ee2ba9bba5dc2ee0bb298eff2da63b09a3f6fbb (by decide +kernel))
    (k 8 12 0x85ec2f653f23b47ec2fd0bb13a4726edbb65bd85fc8f5e7227553e89d29da3e85dc46d57729d39d0bf84edfeb2c93b8cec8e85d2db91ec4fe1347edf7713d8ffc2e84e97f653f0bb8cdac74e7127d13a7f8bf6d5d47c8db3fea6fcdf705b91ecafcffa9bb2dea3f53770bb6edbcf617f2df55dac7513ab18ef6f3d54fa27e5b685d54cfda2ba658f3aa9b6ada4ee93aedf84d29d98dd774e7ea9a8b71fb7ddddee27b0ba4748f537e9dd49ea1647dc2edbb6b1d44d0bf44e9dfe17f2db8aeaa74fb623f62e88fcd370bd24d258ef711b55dc6762b1bf4cb1a644e9ded27126e13b2da3f4b763f1a6d13aabf3bda174dfe6592765fb94ecb684ec7ed2759ee33add957357653b49b32dd46df7747b (by decide +kernel)))
    (s 59 (k 8 12 0x4275f75df5e73efe3f693d8fcfbd76dd375f7eab8bf725a2766fd6ece1d44eb56df777dd36cdd92bb15f2eeaa6d136abb70ebefebf37765366fd7dcd5b1fea67d634574bbaa9b44daaec676b9d7deb56df7a89f4afaaecbf70bb8cec567dfb57513b2df55dc2edbbaaba17ebfd84dc4f613f19d47ea26a4daafe17793b24dc27613b29f8aeb56d13b13d3fdaaedf7749d44faafe1767fd89fc8e3fea568aeba644dc2ed57f93b2fdc7f5e7e999c3a6fb85e9be6edbef57f67fd47c89a17eabba8daaf627f25ba3dc7f63fb09b9aea27cff417e2b6fbf7dec7fe47705d42fac7d57ac5b8ae8de55fa26d0bab1f44d51bbbea176972c6e13b11d91c6d9576c5b96ec4655fa26c93685d58f99752baabb62dc8f6ef4b76bf6abf44d97ee17737b (by decide +kernel))
    (k 6 9 0xdfafbd47dafe89ebef6176f5d49c4fb9cdc1757f44e6eed7fe17693d7ddc56e17afbd3ffb56deba7ff5cdaa6d8ba8df44c9bd35c9db5ff9ff617ec5d5ffc46cd3713d85d23a57a8fd85db76cbfb15d47dbeed27747b7aec2febfefbd47ec2ecdf737b (by decide +kernel))))))
    (s 171 (s 125 (k 8 12 0x98ec26b1c8fa3fe93d8ae99762be69a3f6a9d8ad31d8ad39fb7da4eedfa85b3fdc57663a85b46ec5763be47b49da3ee2f69bd5cd35d37d15b44cc58b747762ff15f47fa4eccf701d62d01d58cc5a3f6b9d58f9ae42dc77663edda87b2bd8bd4fb9cd15b5cfcc760bb15b6ada4ed6f67fd42eac6e2bb37f40dc675dbf0b933aa9a3313f603739b80ea674ff689a3fb39d8ef9ae85da4ee2b6d5b6eeac74cb737d8afa1637fac7673e65ba8db0763bb37963649b47dc67673f1dd8ada3e89ecde8afa26d8ba4ff44ec2fd53689d22fc5fe6f42e8adcb6d57677b (by decide +kernel))
    (s 137 (k 7 10 0x85ec2f4ff6edd3fd4bd3efd2f513f43b85d9decefb17ab7f09da3dcc76fb3d764b6a7b62eb1754f3d6e5b6bfb52e9dfd57f0bf84d19b88ec2e9cc4fa17b1df8adc77533b29f88d9f7573b1fb85d9dedbb731d8fe99f5176b9b3beaaed4bac18efa77d44da9ea5d97f617b0bd3bda2ee17aabfa8daa6d4fad5f45eae6d0b72db97ecf62ffd27557f51b85ea2ee5ba938cf6a7a2b705b (by decide +kernel))
    (s 149 (k 8 12 0x243b39a17ea9da4fa6680da4f50b426cd3a89f3eecb61ef9fee2bf0bf96ec5ed57681d55d49d62d39b4eec86e6baa5d4eea07d4f6b7a5377dd4efa9f50be9dfaadd6f66f711b88ece762f719927709b88ea7758b701b5fdd576932169cfc7f69fb29b4ceca7e73737d4cfa676536aba2b6f5b96ea674cf2de94ed56ebfaaba87715b85daaf623f1d8dbb11fa5fc5636ec47e73729b84db76d37a7ff34fa4e33fd2f5572fe8bdaff4d3e938cfebfd55d17b2fda274ff24e8bfa4f4dfa85b53d8cee2bb0b8d7a8fd6accfb88da4e33fa2ecf7ab190bebfd49dcdf663b37a5b665b3de9ef50b6a7f98ec5649db56d6f705b (by decide +kernel))
    (s 133 (k 8 14 0x4a766f4b7e53b3794b74bd54d2dfa7cc1b8aec5754f2de60ecb7d0b456c5dae6e2bac1a87f2ddc5db56d0baa7da5da3ee2bab1f9bdcbf5834bf687456e5fa89d42dd7fec3b4bb47dd2765bed5b96ecb750b456e6f679b84ecde96eb56d1f236e0b715d44ea2751f653b7aea774ff27ee2bf43b52ea3f4d756e96dc5ee5bb37dc9d927d33ac5d4adc96d17267517f37d88fa56d8bab1b4ce9fecbf6b1d58ed0ed17e95a23a99b36dcd7623f4dd8ed11f9cdc168aecb6c7bf2dd88ec163eecb6cbb6a9b44da676132a7e6bb09a2b67ff45e8f7e2bf2dd2efaa6d136a5b3bdaaeecbb2da53b79dacdcb7eb3b2df94eca76cb709b27dd2ee53b2df9beadf527729da1dc26d0b711d7ac8ffaad2ff4ce9ffd13b5bb4dcf5d47da6750323e88fde6e53b09f94ea6ea7dd56e6f6f5d3eeab647c67b5cecd76536a7b94ecde5bdd0ee2b6ddb (by decide +kernel))
    (k 5 6 0x25ba85d8ed19a1369dd9cfb77eb7b2df82dc7ed8babff98ec6694faaee97b19a13717b (by decide +kernel))))))
    (s 51 (k 7 11 0x217b13d85ca7b84ec57e17f37b47eb1640e9ce5fc89ba9ecde1ef9e7513aa791b6b7d94fcde32dae654d96ed8ba5fd5bc5fd5bd05b3cda9f5bb723d89cbfb3bdcb6e93a7dd39c9d933739d4cd19b91ecbfe6f237513197d1f1b6e53a99b82dcaf65f3f762b0feb7da77d4fb2fa27b23acf72bd84fd1ee53709d8afc2fe6f6ddb40ea77ce7b37d44fa96d3b526d1ba69a57f1398b6bfb88dc0759f45fe13b1394fb15a47b2fa53711b39ea67d4b4b7e6fb15b85db76e27b2397f6f5b (by decide +kernel))
    (s 39 (k 8 13 0x5febee36ebb6d7fb71d91fc47d576c5b6eec47d636b1d67d25dadece6e176b1d55ec4e91c43b9aec869cd0bba7daaf4872af51fefba176cfa5f6cfdb7caba27f39d94fb7647eaaee47767b8cec8e46fb7691eac753b376d8ba8f8ef2aee236fbd55cc5f96dd1ed0f68dd40ebef60b2e6d6370bd46fc574cb729f62daded53ad5f5cc85f42e9965cd8bba1e96fce768da0bf11d95fafee3fa6bf95fc7f65ba73f84ea3eec3765d47f9ce94dc2edbb6a7b43ec167dd6ff91eb3fce76c1d8fec8ed1f68df67ea7662d23d35fbd6d8bb2db7aeca7eebef5d36d9ced7f68dd4ec438efa77d47d9aed03acfb8aebf6a0f9df6476f5b4cea3662fcb6d57717b (by decide +kernel))
    (s 183 (s 3 (k 7 12 0x10bd35d37d85f9ae2fdade96ed2635eb56d1f22eecfab79f770bd44e9af4e70fee236858d7afba171ded4fa89d39e8fee236a7d7ad9de23dbcf6174c763fb49b82dac751feb1d40da1f54f276e23679b6edadf56fb11b7dec8e98d1fb7ac87d5bc73b85ea2f60b687d5bd23b7dc85b46dc4762b42e47fc974d7a47f88da7fe2f731d88fbd68af97f503a69b29d9ce43db1762ff47a2745758bf0bb3bdaaee47b23d7dd15b89cbfb (by decide +kernel))
    (k 8 12 0x69d6ecfb91fefbd4fdaaf623e8dd7adc47513e69f95eaafdeb68fb92e9af62369fb39edce92ea37d5723ec4f717b55ec9765b70bf6eec2fe6f6fbd7aec97e271afe172aee2f677b4dea075f7e77b7aec2e9bc7398b6b7b35ec47e57f11d8fcddb82ca7b4cec17e2fb13b7dec1698db3f6bfe89d4cdc575f7aaba176c5b34dc2f54f57fd13aa79336c58ef6b7d9bd37d8ad0ba27216e6fa77ba4d8ff50ff23f44e937e27a77b55fbcf617376e8f68fdacea1ed8bb2dfacfc2ee6f705d67ea67cd3e6bd3bdaaee2f711b43eade44e9ce9bd15d8bfa3ee17b17f3bdc97513e87b55dc4f66fa89d96dc2edbb6bf9eb69fd43cb7a27ab7d98dadf51b705b5bebeee87a99d91fc46e17376e3f637b (by decide +kernel)))
    (s 27 (k 8 12 0xcfd94ecbfcd7eb7b95ed9f6276a7b89ea9fcef72fd91cfbd97fc66e2f31759f29e89dd0f4e7aab8d775fa47aabf62dc2ee5b747d8be9aee8faa7b95f97f59ff17fa3d13ba3e9df56f1aecbfaabf8bfb3ee47687d96ed37d4b33e9bdaafd33addb85dc46e17a8799fb17b43e997653f0bf9bd92751f21f61767bd39c8f99f717b55dc4f57f729d88fc4e4cecb7e176ddb7adc2f58bb45f8bfc8ed1bb3794f416e73aa59dbaa5a8bf4db98cfbba2ec2f65b7439bb71fb88eade5bec7ee47b67b8feac69bdb3f627a8fd85da9ed6fb43f47cf5bafdca756ff17d9bcbfb7dc89d43eb86e73a8db67ec5fe17b37b88dc2f50ff15d85fcdee2f4b6d576c5b85ea375c36cfd8bfc4ed9fb17f9bcabd70dc4e88dc7e94e9af4efeabb85ecb750b743d8adb76deb699b95ecbe91ed9ed0feddd97ec7e95daff6276a7b85eb176476b7b8aea1e85fcdee9379fb (by decide +kernel))
    (k 7 12 0x447617e9ff89ec8e85d0bd2fdc4f61722ee23e73d3ccdda3f6fbd97ec17e3f689d85dcdecef705d67f9af53f42ed13a5ff89fb3fe23723d85cf5b46ea3e8fd96f6b7b23f39d9af57f72bd2ff9afd1f627b7deaaf513f0bb5fed3747baabf91d926cd7677b8bdd6f58b42e5bdcb768ff05d8cc7bda3fc46e57751d89dc4f6a3f05f85eb76e3f6a7b (by decide +kernel))))))))))
    (s 95 (s 137 (s 106 (k 6 10 0x1bf59f1f7503715d67c7bb9fec46c9faedf79fa7eabdbb765f1fe8aea4ec8ba9d8e7a7fb76f9f7543e45f55ea76ebfb4da0b715ba3d9dee5facf923acff5cea4648ea86d27705b42ec3fd433ced4f75fd50fbb754f55ed43b05a67717b (by decide +kernel))
    (s 103 (k 7 11 0x88ea07e4bb29b94eddee23a81f7aeca6cf7ea7b3dec47cf7aa7ba3da3762327758be8dd9cfa86e13637d55f9a7d1b13f52f1eedeb717b76e9efe23b258fbaa1b9aec57ea7681b2dea76e2fa7b88fe69d50ea263ddc47447e078bf76fb34e97e37c37b55dc1ed03a7bf50ea07d2f67bd4ded17d0369d94f73fb76e9efe97b3990372bd8bea6ed3b67bd4dd4794ff17a53733b84ea87d23a9b94f743d96fc77e0f71bb (by decide +kernel))
    (k 8 11 0x3be9ffe0fa93b8afce76971a7623e73d46dc1ecf7b5bf49c9fb62fa776afa93f8bcabb8bec5f58b69393f729b79daaf53f1f7543e77957e7fb9ced5fe2f25e83e9eea3ea7ee2b693b83ec6fce7a959131ff5436abb62da374f724fd4f6e1b3dea8750366fd83fa274f71dec5f51fd3ba7df50fc5e22e9decff6abb4ee8beadfa1762351ed0bb47f8bd33b4fd9a76a7b2fa2be7db97ec57d73707d55fa0752ff15d55fc1ecfb719da8fae6e7f717d99da4ee0bb2dd83da4f50ba938f76abb1776bda5ec1ee5bb07f55dd0ecf7b17a0f227557e9d8bf693d8cc93d82dd46e63717d79eaae97ea76cbf747d87dbeed4b6edb (by decide +kernel))))
    (s 125 (s 77 (k 5 7 0x43f53b25e6ae9efe7f25e91dc6f4e7b1d9dbf2db3decc68afa86e2f709d52fa17e03eb7b (by decide +kernel))
    (k 8 13 0x105d55ec57e3be91b49ecfe49ea5edc3701d3fd2df35ea16e2fb15f4bc93b52dc5f6afe63f55cb7adf2af4c7b83f8bdaaf56f4fe91dd2f67f3b7d13ac5b79d9aede7aa5d1df98fd5746e8bd9fecefa9fa37a6bf5bdcced2fa6bd5bd9df5dbaa1a3be6bb52e8efcc7eaba371fee2f763b1bdc1760ba97d82d15d4efb56e3b691b55ea5756f2ae96da5f673b1df8bda4eddbe85d97ea1766773fd4bdc5f52f53ed27705b8aea1648e96f4fb731d42dc5763b25ed276d5b5cdd375ab40655e9ffd3b1ded6faf39dba9da6370990b747d8bc859e7ad592f693b52daaf693a85fa3ed3764772db80daaf58b677d2dd39a2fa85b91ea5ed276abd3bea5e44daaf4ff67bd27fc8f637216cef25e49de2ed13a939574ff603ed5bbbdb86cbf689d6cca19c3a93f4fd33f79eb876c7f4395770fb3bdbb753fb23b4bdb575c327f4d7f4bba3ebb7d4343ee2f673b (by decide +kernel)))
    (s 141 (s 77 (k 6 7 0x203b01d70dc5fe23aa5f53cf3b39ec9640ea86e3baa7b50ec27e2f6cfb70ec5eaacfdd80d1dd84db3edb34276cf2e756b1aedeba81f6ac8dd88dcc6d4f6b7b (by decide +kernel))
    (s 167 (k 7 12 0xd3a8dd80dc56a6eb17d2729e46fca6e2bb09b52c73d34fc77d0bad9a53ea5d88dd7f52faa1d8bdcdee3b709b67db3f667477e9baa1d8edbd75eba8dfaadca6e136b7d8efcf696ec77e67709da4d2da5370fb9cec77e63ac19eb6c5f4eecc76bba9fb84da7754b2375bb6f5b94dc46de76fdd8efbf765fb17a036b9b6ada5f69bb29b49ec56c93a93d94dbced3faaba1f729d42fcbf53f456d9fa9fd50ecbee2b681b5becde55dc26e2fa93d91ecbf65b697a2f1aeecf6c5a036e1b (by decide +kernel))
    (s 177 (k 7 9 0x237613aa5bade9a68aea4fd4b673d34fbf6d43b37f84dc76e5fb37a13eb7d46d1df62da0758ba9ff1dda7f56f1aee67697d84d1df52d3db79dc576032e7e67afdf8edb56c9fa97a7b42759f6f5d84d15b46ecbe7afadf65ff2db80da0759ff4dda4ccfd99d15943709ba4ecb635fd9fd8b406c6f6b7d84d23d83dc2759f709d8ada1756fe6fa2f406ce76e1b (by decide +kernel))
    (k 8 11 0xd5d96eb1680fcbfcd7ac5927407e476e1b3dec0642ecbfe13eb7b1cec2749b66fa6f6d9da0fe0fe3bf23a0f6cfb5beb3fe13b0fa6769dd70d11fa5ec4698fc26e536f3b5ced6f68733f523efdb9bec3fe233cee3b701d53cddd49dc3f66fb29a236f3b7ad9ef58bf29d79d9b756ff0fb5bec8fe7bb17bb3fc8f58b701b4fec767afc07693707b70dc575c3f29927e93d6ad33d62fa4e5bf9be70dc8ed4fb07a6f5f7e03b0990b36688cb7b67dc4756fab7d98dcde62dadf66f5276cf733ba5ec47d6fb0fb94dbcef17673b (by decide +kernel)))))
    (s 121 (s 77 (k 6 9 0x90ea87613729d9cfa7688dbb753b447e2f709d67fc8e9fda37573ab7b8bd31d50d21a3b48e82da8762f426e67717d33cf5d1ffa76d4beb9d42ea9ed6f70fb (by decide +kernel))
    (s 149 (k 7 11 0x253b11f84fc47503acff84dcfeeabb09f94fc1f5db707d76fb3e35ec5ee97705d76fcfee13b11a53f11d76dc475dbecfa97705dabec26e0f4cef1765fb84ea87dc3b11ba3fb87623f079dbf09d5bfb16cd76d5d53da4f56ff11d76fa5edc3b11fcfdcfee63b09a63b19ba3fc5f73f733b39da4f573e93d5cfccfe47287553f33f8edc16e6fb1df9ffadf653a81b70dc46e6facff9ceaa694da37623f29f67d4bb67ec4765373fb35ea37e3b4cee1374fb (by decide +kernel))
    (k 8 14 0xc5d4ffd3f667711d84ccfb8beccfcc7eb7a13b57f91d17a9f697d9fc4bb76eae7d1ba938cf27f60f69db2fdca769fe9fd76fb1691d9df47fe8dd5bdd1ed73b49f96cb7f99dadf56fb07b9fd9ced73b29d98fd5ed0bea198baf5b87fbd75eba81b4ed07b94ea77e2fb29f7adb17707aa7a536a5d76fa06dc3711b88ed17d733d753bb17a23729b84dd2ecd772fd3beccef17e5ff33ea4f54f73f943aa7a1f673b4bec1e8bca7973a5fbbbec3f447f8bb39dd2ecf7707d9cfa37e6fb1df8bed1e88dc26e23a8dd9cf9ce83dd2f513a77f39dc3edc36b7d3bd0ff91ecff63b74bd44fcc6d4b693d5cdbb6e7fb11f97d09da5fc5ee23ab78bfb23da5c73b3bdc3ee536abb (by decide +kernel))))
    (k 6 11 0x33f6bfe73f83fc5ec7c779fbb47d3bd9cf4bff07bb7d9df62f3d7c9f673d67f93f4bf24ed6feb9da3c73f49f9dee7f707d62eadecb3a89f44e9aecef70fb (by decide +kernel))))))
    (s 91 (s 141 (s 77 (k 8 14 0x88ebb676eccee23b1fb39ea37e3bb37f79d9f763f4a6e17681d31c8dd94d90ee13a97f6ecdddc5db6751be959fbf09a63709d4bfc7ee17a81d84da86e3bb0ba0325f613639b40ec2698fc7e40ec27d43643b67dd4f543b87ba5e9bece7a97b4bed3fe7f0fe91dd2f56bb4bf37da675ebf1da83acf9fb731d88dc8edb36fbd8ec79d3cea5ed73669d50fa5e87c73b76dad7647e85d39d0fb8bed276476fbb8fed264bdc06cd7681d46cf5f85ec468efce6dbba81d50dc47673e8db27d9e74dba799ab739d8eec47deb48ed03697b7dea97df7a6db8adac6cdfaf3d39ec46e636fdd84d31f8cdad646e93fcbba85b4ceb77cf71cee1f6a7b (by decide +kernel))
    (s 57 (s 83 (k 5 8 0x42f5bbeb9f36eb77e3bec1d85da67d6bb1df3dd29d6efa865ad0bb40dbd6e17b1d903f09b (by decide +kernel))
    (s 73 (k 7 10 0x17f543f21d83d0ba5b707d55ec2ee4771dd6eeaaff17b29f8eeca6a7dc8ee176a1d79c85a73b29933eddb88dbd6ddbb29a53b159eb719da6ecf691dca763348eb3dc5e80dd2758bb01a47719a0f6e1b8eec4650ecd7e33709b85ecd765b67df96e9f7d2f631d4cfc2fdbb6b9b (by decide +kernel))
    (k 8 13 0x2875c3ea1d4cfca74f720f4bf68db7afc2685dca761347ee13ad9f3efb3ee13aeda23b1fb3eea86a1f9f75432876b765fba1e9ded4baddd2cc7d9eb70990770bb70ec2763f68dd48ec76e1342ed8b711d55fe2e8eeb86a1da474bf697d8eec7f61368db1dd9f7d9f64db76e917e1f41e3becb7e1faedf88db7755748e6cdc76e93ac5933b29d46dc8fe47b01b88dd9f65bf3591bac1a7368dd91fb7694daaf543267e47a6d91b6c5b55ead646d01b85dbd6e33b11f91ea5f61f70798b6cf85ba5990b406dc3699d6eea16e3fa7992f6b9b85ec7e95d0bd67cddb83ea5e80d0fb9aec66e1366bb (by decide +kernel))))
    (s 47 (s 177 (k 7 10 0x3bed2762b6cfd49ca9b4bd11d48d11d48cabb84dc57563efbf83c85d35eaaee136cfd67ec2e88d9f75b3677a3b6a5b42e93e84c8dd35c9398baddd58dc7ed63a93a2b737d80dc46d33addf91ea87d07196cefb57d3ef9aee73ad9f91eb16d076abb85dbd6d2faedf8fcd98d3b1fd4ad9e6d0b1afdf7a85f58d9df4d7b0bf6edc0750b25ed276b9b (by decide +kernel))
    (s 197 (k 7 10 0x223aa1d8efa46e47ab58d7e7df84e9afe1720ed4b693d5afbb760f46762bf09b50dac750ba43b49cfbb70daa75fbecfd83da87617665b52ed774fbf01f70db56dc3a6f90be85d3dc93b80ebf750beb1b2cec7e79c3df97ec8e2ddb875e7216d27697b49ec2fdbb6b9b (by decide +kernel))
    (s 167 (k 8 13 0x88ea8763be91b35e9f7d53a858d7e83b52da4f56beedd83d09943731d27ea17e6fb01f54dc8edf76e1b6cec8f62b70b943eb1d6edbd6dfbb2df91cf3d49fbeed63aa1d46e92e62dd6ec87ea1d1dfb766cebf7de7693b91ea87d0742edeb665b67e9675bb477d33e97f3bc93b35ec57e23b3fb35eb8761324ecfbe97ba9dc2f697e4f9e767dd7dc97d3efd6ec9faf3b85ed2f4d7683b91daaed27b1dd52da4f67be7da03ee1b6adbef50beb1f80eb663cc97d42d9aee13b15f55fb7696ebb76e772392f6779bbad5d4bda16d276b9b (by decide +kernel))
    (k 7 11 0x1f7b0792bb0bd41da468eda0f54be85f27d09b91ead66ed39d4cfa87e176b1d49d09a173cedeb693d5afbb760fb09a2b6a1b62ea17c87f01d35da875276fbb70db6752736754b71df46ea9684dbb762b287d07ac5a03f2db70dc8f65f407e13af3b49eb17507739d96fa5762b13e91d9aee176f5b55dbb75b33f7ddbb07b85c99d21ec7e58da4e58ea4e6cebf6de7739d50fa0e85dbd6ccb693d52d1df70cd5b8eea57e3fa99b6cea16cd7e85d91ea17d2f6b1b3eeb7642ea5ed33a7bd8edbeed276b9b (by decide +kernel)))))
    (s 167 (s 27 (k 7 12 0x107d67fb87dbbab9b83eae694ec2fd4bef5ba5d8ef54f1be5ceb07d57aa5b35d93ed2bacff62c3b943aabd4ad9aecfbf2bd55fb3fcdfeb1d53c67b8ee9f7543266cd7681b6eebee45dbef6472968efb766ceb163edc2f5ebe6bd70d8f6dc3a7d9f7aa5b03da0ee2b6cfd53cddf7dc8bf67e9bed63b09d70d33b84ec2ed4f20ee47a8dd52fc66e47a83f52fbeecd7685b1de98feb71f74c70ee67dd6f71fb5bfb7d17ba1d19d96d53b70eae62dfc8ecd7697b (by decide +kernel))
    (k 8 12 0x111d88eaaecd7a939e730749342ee53a99d4bfb17d27446cfb6f5b55ec57d9fa97b8efa46c77ad5d1feaaecd767df4beac7f1fa49d9ffc3e1fd9aed076a5b42ea1761f66bf4fec1f61f683b88eb56d53a93d4bdc5765b1e6cd7e839576e1b3ee9afd57e93d85fb76d0ba6bf42e9af4fb693b4bdae6d9fad9d94dca762b446de7b0b9bbb29f4beb17d27446cfb6f5b84ea8759fea9f41eaafdf7456e13acff4bdc76d23737d99c81d85f9f6e67a7788766fd67d99f66742e3bcb1b6aeaae54fa07557f15b4bc3fd6ad15d55d976d2fab5b35da96cfbaa9f45f9e63eea4fd43669d58fcc7563f33b1fe9aed076cfd3bea4ed07a7985fa99d2dda5fcfb66bb55dcf766fa7db80fb56cd3a93f8cecb667da06dc3623b (by decide +kernel)))
    (s 177 (k 8 12 0x5ced2e53ea4e8cf9375bb685b67eaa6d07a9ff55ea0e55e81ec8f76fb70ec0754f2c654d9775c327e42dc3ed73a69f49f9f7cf3a63b1dcf3d8ffae7cf3e31d26ebb746366db90ebd61eda875eba23b8fc55b3ed91f67338642d9aecd7a83b4bda2f50ba93d4bf9afcfb739b50ea17d2fa3bb70d93ed0ba43f2de92f4fbaabb37db3ee3fa71d3ec8bb7de98ed8b71fd27ea2ed03a97f31d8eed23aa7b62ecd75633166eec57e3b709a17681d23fcced4f20ee23af3d96fe5f61748edbbb0bf8efb1762367db7ada5f50b2174bb697d5adc8e52da175f7e85d85fb76e03aed92f6b9ba0ebee80ecb6d9fa6ff55e9a7d2f623b8becbe2ddb86cd7637b (by decide +kernel))
    (k 7 11 0x44755743f56b12622ea4e79d91f507a49b85dad758be939bba93f79da6762ba47f79d298cb70bb3edbd6e17b09a0faa1d6cd37b87ccfd54fc3f52f72db8eda46c8facff6aeaae35d97753f1afd2b70bd55eb5635da0ed4b72dd55d1fd87dc3f66347765b6d5b84ec3e79dc2763b377e176b9b (by decide +kernel)))))))
    (s 125 (k 7 13 0xf7a9bf4dec7ed73f15d6afa5f4f722e5cd8eed575774fbf33d96dc7f68b72dd70dc2680dc7762bed5f6aeae670e9974dbeb9babda16edfa6bf8bea1ed0fafdd42d97ed73f17d6ac9bb34ec57e1fa97b5cfc5f667ad5b4ddc76e1347eccba65d8efb56d436b1b2fea1e4bec3fe53709d55db16e13a7df8eec57d23715d90ea5ecfbed5a2fb01a3ba5ba3f697f8aca9d32f9eed2fadd90b6b9b2fdb875abf05d94c7bf94ea17e9f64fd3efa166edae6cbff15d98ec7762b64fbc5fa1ee67693b (by decide +kernel))
    (s 133 (s 132 (k 7 11 0x27ec776676a5d6cfccfca3a4da7f6cfb88e9a7d8b6a5d8fec16e1f4a6d0bb87f9cea1641d19b39eb769eecd7e3374bb53eac750b70fb6eeb7754b683d4dca5f43ea6e50db3ed0fa9b963737b82ea1752b376e53681b53ecf750bf49d8adc17cf3693d42fc7750bb29b40d9cf50b296dbb6b9b2ceba63eca199ff3fd46fb16cfba95953a4fd87d3f8e768db35d9f74bfed9d6efcfed276abb (by decide +kernel))
    (s 142 (s 153 (k 6 9 0x91ea075436d5d40ea6ed43f57b95ece7653a83b8cdc8e40eb1749b1ceedfe9fa9bab9b9bdb66e33b4dd67fb169bdca766f59fe431cfe8772db (by decide +kernel))
    (s 135 (k 5 7 0x7bd52eb7754f6c58e76a7d58c7bf58ea96d5373dda9fae76876a7fa7eba650cb1b62d15b (by decide +kernel))
    (k 8 13 0x4af53737759f51f69bb2bb9bd59f82c5fb54dc864deb3e9cdc17507f41d82ecf6a3fcb765765fba1ee2f72b5f773778bdcad9b86f743fa0dd3ed5774fd4dd37b8ad90f58b2c694ca1d43faaee93b299ab72dd49c95d94d37d4cfca640dd0f5736ddb3dea569bea06eb7ae99ab6a1b41ea675731aed33aa592317ed4ba93d48dd3ed43a93f43daaee2b6a1dadea87e6fea1d55d93ecfbaa1f15dca750fa81b7ad9b7543ad5b4ddb6747ba7df2ffa4ed73739b48eca6a7e9afcef24f52364dd49c87b55ddd7523ea59ab693d82f9af5576b9b54da374a7f11d7ac83b52ea6ed23b1f953136d07b29f35db3fe53a8dd26f937543f59f83dcded8b687da1d3dda1d9b8df729d41da9edabb298bfa6da5ba879bb765d88d4fb55dcaf4e3b43b88ec4768774fb91da4ece773fb (by decide +kernel))))
    (k 8 16 0x247b3ff4cec1e55dc175bb24eabdaaf6cf3cf67feabf49f9f6e93733d58d29f8afc8655cd9b50ea17cbfaa9b9bea67e5320754372fda0fddf533e5df2fdca758bb37b37eb76a0dd3ed57715b67ecdfec7b2fb9ed39b5ced07e2350f687b4fb94d9cf4fbf29d4ac6bb35e9f64ce9ced076a5d6cdb1655dc47533aabfa0da86e6bb49f6ced0f69b48fe2f52758b50f5b3763b43cabb55eae6e8372fdbdd2398bb37facdca6e5b73dd96c6d98bb3d8fb6abf4cfb3f56b53766bb2db50da06e53b2df8fed36d1b739ba5dcb75b3b59a7348ecd3ac5f46fc4762b2c6d1ba69da4ece6b7c39b67d9cee47a99d9cdac68aea1fd37366d03737b4cec57d73687da6fb174d724e35ea4e36daa639dce7503699d2fc85d8aeac6d0f687d42cb9ba7ecf765b216e87b15b40da9752744754f673b6edca6e7f6abd4ceb16d73aa7b5ceac6e1f6f5b (by decide +kernel))))
    (s 121 (s 85 (k 6 9 0x46ecff67fb0fb8eda3763bb11b8be9afe136d9b2fec5e88ec2691d1dd95d07b9fda4ee1fb4bd88dc5f647a8df9cfc46d33b0fb7adcff60ff1db95ecc639ec1ee136c5b (by decide +kernel))
    (k 8 13 0x117b29d54ea2ed2368dd58d5bf67ecaed8bad990f22ed1badda536f5b52ea5fdeba8db88ec8fd9fecfd76c97f6cec27d8baf5b46d9aee9768dd5accfd52da6eddbaedd62c8db53d09d82cd9da5dcced8bb3fb95da9763b4cfe67a39f4dfb3ed8b4dedebae191bb3fb8eec16e1329758b29e87dca6ce7709d83ec266cdbd750feb1b49e9cfd27a7df43dcff52fe87f67fa0ed4fa37f53ec275eb2c6d9fa93a7f687b39c3bb95da17647b2ba8bb17db1dd2ec6f70fd53ec275b374bb84ecce6cfa9e95d9cecd7733db1c7dd9cdc27657f29b58ed2fe1f4e74fb687b45dc17653a69f88dc2684eb66e67b0f94f723d9cfac6d37681b8febb7d632c761f679f8fea9fe47b1fd91d2bb49dc17cfbb07b8eed2f56370fb6edc7f4b7a93b95fac763fe9bb36eb674fb693d42d9aed2f6b9b (by decide +kernel)))
    (k 6 10 0x97ec17dc3f4fd8ae9f7d0717ed1ba838e76f5b6cc8dd35ed6fd1bf11ba6ec47e0fee1b62dc77673b2df96ec46dc3f01b67ea4e82dcfee3ba6bd39fb86d8bf0fb (by decide +kernel))))))
    (s 90 (s 141 (k 6 9 0x41f53fa69913447d43a97b8ee9274bf446ce7709b88ea876234e6cbfb37a03b17b83ca9b80ecb7e231cee7bb25d80da5edc3693d47c898e7f09d80c89f54dc7760fb4bb39fc1f553709d34dc876bb2a683fa4eefb65fd83faa7d176a5b (by decide +kernel))
    (s 137 (k 8 13 0x82ea36b6ea97cbfb2591b66bb9cea8766b67dd9af996c9faa78b71f76634aecd3ab1943711d92dd16d0364fd43f9cf54fa3db33c4f8b7735d41ec469cdd4e85da76e3fb1190fb2df24dc963eecb767342fd0f6a1b6ad8f751ba73b4ae9bec6fe9fd37ed0fc6f66fd27dc5edebb51f7aec96d2f6abb84ebf692cabf4bfc1766b54fdab1cf617687b98ea8654cd5f43fa4f553a87ba3dcaed03b0bd54c87b35ea07617673b53dcfee0ba4fd8bdd2f62ff19d8bfc764edc5f5ab72bb8cea87633e83a97749d43ea9696db56e17733b (by decide +kernel))
    (k 8 12 0x1c3a5fd2dfc1fe4bb63f4bed3ee2f6f5b80eb87e7f721d92d3fd91fd576cb4dfe5772bd9ffc7ee23733d45fcff67fa8fb83d3fd88dcaee3b74bd27ea2fe97f37b43ecde90d4dd9ad25ba5fcbed0fa9df43ecdee23b39b9becffd0fe8ff54dcff503a87b4bdcaee136f3ba9ecdeaafb1691ea0634d93f50ff19f50dce769ff4dd9cfa0f707e87f9bfcb6e976a7d9bea9f4b7687b9fdc46d57aabd43ecdec9ff4bba6ea97dc349766771fd9bfc47e7f673b46ec97dc3f11a736f5b9ce9f7673f4fb39ecdfd4f4df53bf39d6adcdf5ab16fce772bd9bfa3fdab2a6d0f73fba7ecb75b31cee4bb67f6aec969cd37b43dccee3b725d54d39aa7f4fd9cf9ce8bd55d41f93fe23b2bd9cdcfedebb33b43dcdee1370bb (by decide +kernel))))
    (s 88 (k 8 12 0x44761341f5c3f1bb2fe97f4dfee1b4dd09d27fcce8eec7e9fda1ee1771dd37f9b7d3b457e0ff11d4ed15f89cf5b55da274cbf0bd27dc5688ec7644ec569ffc7685dd6f68b45762ba81b9fdc4ed0f71bd8eec2ed43a97a2769bb8fecff617f139eb70bd89d67f9ffc6e88da96dbb71dd8eec7fd3772bd8ffc4640ca5b47ec26a4ec27e3b286e3bb1fb85dca755747f5fb731d50fc7e8ada0750fe49f4bebce50dcfee8fad5f94d33b89dc16e2ba81f4ed15d52da1f52f26ee27f21d70ddb7557b41b94ec4f53b6fdd2ffc5fd2f2aee43717d8adbd6e8faf5d83da7766ff1df9bec1e7adc2ee67713d8eebd6b3da5fe17a9bab3b0bf7adbd75c3737b4becae55d73b43ea6e7ac87d8ad13b8fdcfedbba9794be9ba37723b (by decide +kernel))
    (k 8 14 0x267b19f82c95d88dbcfce7af3f82fa075e7f1ba0f6a5b85ec6e85ea37623b6ff85da7e8dd07b55da076a3a7df55dcfe8dcfdf4bdd676534d699eca7db36a1a37b1bd6cd9f76f3f1ba53711b8cdaaf6a3f259fbf0b8b7b45f55d07b43ebf752f73fb91dba76634a75d3f318d3731d2ffcfe88dccf4bff51a3f6abd50dc16e27723d4cea86e17b23a5bb0bf47d6fb83f9cf617a8fadf6a5d27dc5ee27a97b8aec5eabdaaedeb729d92ec6ee23b1dd43fc2ee3bae1a37709d25ec5f6b7e838bf73fd47fa1ee176e1d8ddcded43725d9bca1d83dd3f657f5ba23f09ba9ece7623f15da5cf5b83dd2f5ebf17b85dd475eb5375ebf17bb7ec2fe23e8dd7adc77637707b89daaee53b13f46ec2e9fec4ed5b6a98d3a9fd85d11b9fd11d83fb86ce7b41dbee8def0fe5bb4bc69d46d17b7adaaee476c5b (by decide +kernel))))))))
    (s 121 (s 91 (s 135 (s 57 (s 143 (k 7 10 0xefb0bf58e9dfe0fb3f897677d53d1bb1dd8ef63746f637a63b53db17553a9f9636a5d8ddae75bbea5a17677baddc1f59f5276173a7ccfaf5d42c3fb3fc3bb9fda9750be77b58ebb64fd9aed23aa78ef29747754ed2fa3fd1dfb3eeb7b25f58e9c6dd366dd62fa46e7f69bb (by decide +kernel))
    (k 8 12 0x9bd98ed1e9de8eee7f691d7ac3bfa9dae76abaa5b67d259db669d48fc77deb33fdc3b31d7ad9b6d8b71ddc7fe0762f6f5da9fb3ee67b29d85c77f43ed4ee77677dcbdb76d4f683d46e9b6eabb0d94beedb8bed4f5bb6a7b9fed8f6636a7d6edba7563ea5b4ddd3eeb7b3ffade8ff523e3bb67dba754bf09d98c97a3bb0bf74fa96d6373fd98fb16ebbb3bf2dfe1f6bbf3bf1ddbd7617f3fb67da0ed23b53a5bb419234fed1bacfd86e9b6e836b1b98ebd6bafac767b73fdc0ecc6cdb6c5b4dda6f6a7acfb50ec2fd371dfd43b0bf4dd53b6eda9ee6f73fd88eccedc3f3fd7ada374d7ec5f67c5bfa5dd4f54ff1dd53fcfe1ddcff507683d62d1dd67d96ee3baedd52da9f6136f5a8bf3fd8eed4ed8ba9fb86d9aee7774bd9ff9de3beb16d57707b (by decide +kernel)))
    (s 66 (k 8 14 0xa4eb2662fac661cc9d67ea9e9edb275c344662dbd765beb1b61eb8676dbb75c3f3bd25c91b61d3dd46e9b7d8b6ed937657b98ec4662fac661c65b8ddd6f697b3da9f719f61ec6766371fb48ebeedbba9f8cb6c5d4beb7661dc2636eb86caf729ba0eb16a7ea0f4d3ea5f61d3bb76da9754bb4fb7aed06d07eb1b22eb0e43eac6d4f699d36ec1e70d9ff51bf09f35e9a7d1bf31b94dbb646eb0e3bc6b94f6a1d83ebd6a0f9a6d43a87b61cb1b1dda2f497e83d38c69f25ce1f36ebb653c91b9ddb0e36ea8667ea66d37657bacea1e58fa9f587665b86dcc763f13f4d7e6397f69bf67fcf75bba99a536a7b53eac6d0371fd82fb8682ecf6d67a81da8ed67d336ddb94dcef61be79d86fd3ed67f07a3fb3df7ecc9f9dec37cbbab3f9eda0ec777179636b9b (by decide +kernel))
    (s 75 (k 6 8 0x31ea6fd03f29d32c81ab7683d2bea6ee6f681d4df98fe3f683d8fe9b7d73683d91ed0764746ed37681b7aea1fcdbab9b61c65b58d9ff507b29f4ada3686ea1fd87196e83b29f86fa7f63f6b9b55cedb (by decide +kernel))
    (k 8 13 0x3b756343757ff37a0f33ed33ab3d67d1df74dc9698ec7659ebee83cedb67ec1e8eeaced8b69bd59cb1b2ddcb6d0fb41d83ec76dc34b6d4faed9634eecef6a5d53d1bd59fb16e77b0df9dea6e9bdb3ee4baabab3b49f8ddc2edeb729d76c65d59fac7d67aedb98eace53dd3eddbabff59c77d59ca7baddc1e88dac754f23751729f5876abd62fb3e85ea9ed0f6f5b3eea2e5feb0ed4fab390f711b7dec1e7de9dfd1bab3b58dacf59f687d59ebd6cef29ee7770dd41ec37dc36a7d5cdae75c3b11b50c95d41fc1f56729e45da367ad92ecd7abff7dcc3b1edd2ecefaa5d41d9975676e1d46d6591bb51b3beca6d4f6a5d84c6fd48fa969dda9f50f6cfb61ea37d67ab3d3fdb3e3edc3763fab9b46e9afd576a5b76da97507ab5893f0db2bc659636a9b (by decide +kernel)))))
    (s 139 (s 159 (k 7 12 0x1d3b0bf43e90ee37aab8bff0b90f316e17a5ff58db67637ec1d39faa67afc2ee9fe7fb98ed3f61b67dd46c8dd7afb0e1edc374d7e65da7fc6ed0b6c3d9cdb16e97b4ff86fbb6d7f74fd6cea4ea7ec37cd774bb8eeb1655dd6f65bef5f96ed4f6b74dee3b70bb83da1757f25e85d1fb9cec37e47b0ba6f2e752fe97d1fdc7ed6369bb (by decide +kernel))
    (s 153 (k 5 8 0xa7d55d07d41dd7e35ec1f4d7f63b35eb1661dc475376bfb88ed6e35faffe0f27ee47b2ba3bb3993771fb (by decide +kernel))
    (s 141 (k 7 13 0xa7d35ec2e52fc8e27ca5d46e93ee7369bd35fa4e53c73b9eece658ea96d63a9b8d7f29dadc93b91da16d4bb2bd6cdb27663ea7b37dd3ed07b37f53d09d39fb0e53f97f5873eeebf73dd9cd39d2fdcf758370bd41fcdfe53a49f41fac7df76a5ba7d9fece7b29dacec8e41eb169edd3fe5b6fbb4fdc7763bb31f94ca7b7aed3f64774fd98c85b91ece6d8b6bfb (by decide +kernel))
    (k 8 14 0xfbd52d23a5bafbf39e9aee0f6f5d49ca794b48e33da974d7a6bdb9dd6f64b1afe1beab97324ee0f637b7dec2fedfb07f35dc1f54f66fba7fc2751be6df60ec76cd7b23f1bfc8f63baabac76c389f6c5b39e9a65cd2dd5cea4ee3b6edb83ea9ed7f693d4be9aed7fe6bd4bc4fd35f9cee0f6e1d61d2df7dda7ed0bb0bf98ecae88da07e9fafbf5fcabb98eb0698eb86d07aa5b53ed3fe3f21ed37436d73aaba436b1d8eea4ed73f2bd40faae88dae769fb1f94b70bba7ea9f543b1fa9b71db5cecaf537ea7b98dc36e73729db3c3bd55d4fb42ea5e9eeb27e334c6e474aee13757b (by decide +kernel)))))
    (s 143 (s 153 (k 7 11 0x257a5bf49e9aecc7a9bb4ded7ecd7a77d9fc9bb91dcc75374ded3fa6bf52ea6ed7ff37a475bed7fb05da4fa9f5b3466d736a5d5fea2e9fcb9b9ddcff573e9bd7dd37b7eec1e8dec46ebb731b42dd1766f447dbbaddda2dc476636c3b91eafe88fcde5fecde86dc76d2ba85903ee9d95c73b52dc775fbf37d76eafee1b745db7fc1ed73739b86ea476631ced7faa5f61dc8f623ea7d6ed05b9bd23d48eafee1b71db9bebee4fcbf9736a9b (by decide +kernel))
    (s 159 (k 8 13 0x88ec1e5cecefdeb47686dae75ebac9f6ed0db15dc4760f327d9fab9d35fa4ecffacf8df6ddb5ceae761bf3bb98d05b42da97637eb98cfb05d5cf9bed6773bd8dc77b54dcd7657b3bbaafcb692ec37ddbab9b15da4761bb0791b705d46fa4667dbb695eca75eb707d82f9f7d73693b39da4754ba959db6a9b62eae64dec6e7adc6f663741d83cddd86dc169dda16d7f735d82fbf761b21760b75bb4dea1f53754e9ceacfcef56ee3b70bb58ec47d53b45b98d1bb9bdc375ebeb1d39fc76e3bb0dfb5dca764bae9f86da4f563416e77729d88cddd5feac65cdc36e57723b2beacfd7fad9d58cb3b25da1f573e87d58f95e59d9ff573a93b5fda4f57fe73f2ddcaed67b1bb8dea174af6b1d39dbb74fbea5b4fec763efa1682fcef61b6b9b35da9749be73f96e95fe57705d6cdc374f3a1b8cf70dd96dac6d37697b (by decide +kernel))
    (k 8 14 0x9bd9bc97d8efca6e0bf3dd8ed0bb9eeca7e9fa97a8370db88ecc686ec374cb705d86cb9b4bdc86e3bb31a3ba93b5cfac766f51766bb4df7adca6e2371dd9bfc2ed93abfa8b27f583b5ba8370b9eb6b3d53ea6ee1756e8edc36e7367dd60fa9661f9f761bf0b973711d85cf5b3eea96a0ece67deafeb7dd0760bb29babdae6e33ab9f6efa96b7f9fe9ddd37653f11f88ece659da967add6f5271ff5fb6c5d5fc9bd40d29d76cb1abb757b61ea96baf9fee23731b42db0f477e7fd3bda976df26edfbb29a23ac5badfb3e5fdcef54baf5f4dec47e63667b1de9dfd3f1fee6f673b3eeb776776b3f60c4bd9dc49f39ca5b94ec17ddb2e6d7faa5f61daa6d73a6bf42e95fd9f2c64ddac75272e7e6ba73f7efa6f623731b88ea36a6eac6deb72bb2fecde7dfae74e71aed3f685d5cfbd658faced2f71bb (by decide +kernel))))
    (s 131 (s 159 (k 7 12 0xb1d85d33927eabd50face3fd9ff6236a5d41f9ffe17ab1baced07e0b54676db1686fceee57ed9d85cd9d99ec2e58da1ee436c9d84fae699c73d5ccedb9dec469ded06d93f39a97b3bf86faaea8d33a136c5b84ea07d73366e4b66bd40fc1757373bd5ad0df9bd39d43ca1da8daaed8b693d5ce9ff50feabba0d96f50f2afe5b6edb41ed2ea5ed075bb705a1b74bd40facf60b6b9b49e9cfcbfe87d3fdaaee97a83f59ed2eb7e97fe73a77baddd3eedfa5fd3bd5bb43dcdee1771db (by decide +kernel))
    (k 8 13 0x70ec3655ec47e47731d76eb665cdb868cdac75b32e7db3af5b92ddc76bf437d2fa7df49fa9e5cda9f573596d73aaba476d9dadccfdb2dcdee3b673d67fcef6572066ce9cf59f70ba6f6ab923681d6cfcc7503ecfb40ec3658da96e57b37ab7ac5bafec968eecdedb370b9eb72db95ecde39fae66cfa7f563721b5cea9f677ecfb58ea4f63b70df55d37d6cdcdf503ecfba8daff68ba4ff40fb3ee8f709b91ec66a9ec67d036b1d91fbb763370db41e9af523a83f9ddcae39dac75036aba63663d27cab927b59d55ec96e9f67fb86ec3754f6abd86cedb5fdcef61be9fb70da0753fa6bf95c819575175032aebeda36cd7b4bf35ecdf647681b55d4dba5ec8f64b4eee1b709b27ec674fbeedf49fafee17a73f2feafe27da7ed73733b (by decide +kernel)))
    (s 103 (s 159 (k 8 12 0x223b0da77f1dd8eec26e9ff73d9ddc6ee53b11d54ec76d53a7fd42dc26e9f725d84fceee5770dd8efa1e85fcdfcafb29f7aec267aec2642d95f653e85d86d92ee9f709d94fa9761b73bb26ea0625e997d2f687b95da0ee57b0b9ebb0bf2bd29b7aea9695fc2e3eec8f54b73bb95ec2e43dc36d23a49d52dc9769ff3bb8ddacee13b05a53b11f40dce752f4e750b4e7477729d46f96f563681b26da176dfa81b35dce752f237cd3a85b2bdc36e13b2bf4bf9ce84ecafe6f6f5d58fc1692ed17657709b94db076cff6dd92c97f42d2bba7d2bd7afa1758b737b86dc8ee9fa83fa7ec37f0f6c9d86fcafe534269ce9ce8edcdee1773dd98ed6ee3bb2bb5ffcc750bf59d9dfc4639dd3ecdfb11d39dcdee3769bb (by decide +kernel))
    (k 8 15 0x4b7657f33a37437e1bb0dd4dd23b98dc9763359f57feb3a47685d54e8efe1b6bfd4dfa6f64b6a790372bb84dd4f673e87d53dcb75376f5f8ecf5d8ed11b82d0dda8c69d94dc26e57ab38bf427503f21d86da6ee4773dd7ad1dab3b0df95fdc7503f29b8ed39b4dea07e1370bb82ea0f503673d45c83f59d0bba5dc4751726fd7faa9f4dec2fe97aa9a5776fb90d1db41ea6e85fa17503f2bb84dccee57b1dd53c7dd59dc26c93ab3f52dc2f61b1f7617f09b86ec2eb7fa3749f739f39c97a3b6b3d8eea17517733b98da6ee37737b (by decide +kernel)))
    (k 6 8 0x263ab39fb4676236c9d8ed478e7a83f4dd33b86dc27613a8df59dc4758372bb55eaaf477b1bb39dc77613ec1d39fc46ce7a5fd46fa16e1b69bb91dca761bec198bb1dd60fcf6e376a7b (by decide +kernel)))))))
    (s 95 (s 153 (s 84 (k 7 12 0x173b35d88cc3ba4eae766f4c6e1fb1db9cec36e3bb0da236a5b8bea3e48c9ff3becdfd2ba69b3dfa27587e73d61c69b55db0f51fa858d369fb88d97766fafdb48ea0e86d9efd936c5b61ecaf68f67bd48fa17537719d88fb0ee6f73bd39ecee84dc1ed9f685d62fa2686e977e53217e0b729d42fb86cbbacfb94ea57d9373bd83f9af5236f5d42c7bf32fb0ed1b6a7b82ec3670ec47d434bf4af747b52ecee86eb0ee5fe7bd61fa968fd9ded73b3bd92f9cf6236e1b83d9af5c3b1d8e770fd52fa6ee2f6edb (by decide +kernel))
    (s 156 (s 131 (k 7 10 0x59f5f72e75c33d64fea77d27ab9b27da9753beb990b685d50d19dabda975c3446f176a5db1d97ee33b31d9acb9b64ea86a4d35d88dc26eb7a7bf31e95ed1ba9df8fd35f62c9fb7add1f53f317e4bb49f98eb1688dbb6dc3673b7ded1761b1eee5f1ff4f7f7bb5cec676cbf35b70d67b5cea968cfbb75c3f25ba9dc6753bec5a33a9dfb3ec7ec9f6c5d8cfd5ed3f73bb (by decide +kernel))
    (k 8 14 0x55f69ff3b9fb1df5eb1df633723d91ebeee33216e136a7d62d4ff53ebd6cffa6b8efb67b53fceee1b72ff7de9ef663b2bb4dd9af573ec5a1bf19d62d11b7ed578ef693d8eea06debab999370df64ea6fe6bb41f4eec66d87711b53dc7ed73af5d8deb1753771fb86dc77543f29d7add2684da6f587a89f60c8dfb7e9eed3f316cbfaa593730e27c9bd55c73b4eda7f4bbecff55ec2639fb0e4dc9db2bd9ef53f317d57aa593b677b44ea6fd13ac1937e81b4deb274e76c5d61d9eed4f711b9bdcaf5fb4c761b437657757ba2ecc761b69bd98fc37e6f709d98d2bb88ddef537f2ba3f717b (by decide +kernel)))
    (s 66 (k 8 15 0x49ecafdf754f6776c3d8bdcef65ba9bf7ed31b49d09d67dc1f61b387ddb695d46ea6ed03ac3b5cc9db2bdbef4e7ec5d86fae69ddc1fe2f11ee77afb9734de3bda7753bac3f88da6f5bba6bb40d9af5276e1d4acb992bae1d5cda26dc3a9bd46fc36d8b67bb53dcbf5ebaf5d86c9db9bda9753bf0dd76d9dee23a81f6efb3e9dec37e234af4ff753d3bd0fb3dda9ee33ab993bb35f62cfb9eb6c5d86ebb6dc36edd4ed0d9734eee0f75db97ebd759fef5d4edcdee5fa7bf8feb0fc7769bd35c4fbacec7f5736e1a576a7b7de97f5f7b47f39db86e0f76fbb6eb87e132e684ebd64efae6bbdd1f59f11fce76edd7aea76d3fb0db5cd3bb83fbd75731afd27a6bf49e91ece774ddade9afe572264edb0ee2f6c9d52ea7fd3b6ed8ef717d1ffa0649c6bf61ebd64ae9674e7316dc3719d5cd9eed4f74bb (by decide +kernel))
    (s 165 (k 8 13 0x46eb8649ea4f55768dd4edbd6e0fb499eb2e6e23a9df44ea869bec1e55db86e33b4997378bb53ec37d57a9f94f43ee57b37ba7dc3f54f1ef6a7f2fd35fd4fcc769fa0f73bb4aebd686d0f93bb17f88db0ecb7aa5d88fbd64edc6762f24fd736fdd8bfc3e55da27557ae1f67c69b88fa774d7e7ba0fe93b3bd8bbbbed9fe6f53ed03aa7f87fbd754bf17b61db3f53ba9fb83fceec9f711d4fed1e3bda9e87fb174efea7a574decf7aaba57b67d27da4ee5ba23d88dcee88ed9e27fa4ee8f737d84f9efd9f69dd90ebefd27623d88f99ed3f707b88ecafe23ae1f83dbb7d43ac3d88dc1f5873d6d3b6a7a2f673b (by decide +kernel))
    (k 8 11 0x67e95e3dec3fcc7ab9d3dda27573e93b3deb0ee3f6a7b50ea6f5eb71f93bec1d70ea275876fda1b1eed8b6cfd88ebd68fc9db2bd98f5c3b1f9431eed4f737b8cebd649ea4f693446a3db86e0f69fd62fc7762330e4eea96e3f767d88ed9e8fda9ee4bb23f52ccfa8f6c9d55e9ded3facfb7aec7e8fec36d3b69bd4aebd7d431eed4f737b9aecc64fecd7deb731d8ffc67d7373bd7ad0dd53dc6752bb11b76db86e0f69dd61ea9649d1fb4deb0f4ef71ffabda37537a81f61ea07d1b376e3f6a7b88ed9fdf744767733ee8f705d86d2df8decc753771fb8eec3fe1b3d6e6f6e1d70eae639f9eed27b19f2eec67dc36f59f7777d70e9cee576e1d9ddc1ec9f75db (by decide +kernel))))))
    (s 135 (s 98 (k 8 13 0x123b81d2bfd2e39c89b9bec47d9f713d9bd678afe89d33dc5e98d9ff4ffae9d96d9a6deba9d91f30f59faf5b27dd2ed13b11d70d9c74d3ea1913ecf8cf66dd44c63937e89d33dcdee77a6bf7dd07b39d98f4b317fcdb23f66348e83ce1b4dec1e67dcc74a323f4db6fbd83dc8f66345ec8f707d67ca7b42da36d9fb35d8fec46e77729d88fcb760fe73faddd6f60ff3bb35d9df62fa47b8ddca75dbf359f769fb91ecff53f19fcef1df49f74bb3eeaa6e27b3ff88ecffd13f37b33d078dbb31f91ce1d44d9dece76abb (by decide +kernel))
    (s 118 (k 8 11 0x8fed5e3feaafcef6abd8cd07b4bc8dd8fea9fcafa97fa9face64dc4ed3773bd54d3bd83c7bd59d0da27751b9eed2765b44ee1ba27d4bda774ef73bb8cda96d53b47d92ec46ccf6a9d42ca7b9febf74d3acfa33695b54c9bd47ec87ce31a7cff6a5b4bdb0ee27aa9d9ffc674ef73bb9eebef683f07d4ffd26e6b73dd8efcee8cdc7ed736a1d9de9ff65ba89b54da863eda8750b729d2becfed87f25d94c81b2bea7ee47aa1f2bfaaed2b73bd83eaa688dca74f7aa9b42d99f553f07d8bc73b86ea16d4368db90ec3683c71d96f9df677719b90ec4e86d0791370dd3dfa17cef1fed4b6e1b (by decide +kernel))
    (s 83 (k 7 10 0x63d2efaa74bbae192b6c3b8ceb864afb26d2baa18bba85b6ada574afe6da5325f63f691d8ffb56e33addf26fb77537b17a63685b61d98f543b19b9ae937d0b26ed9f681b4de93fc9baa18c76ddd42ccfab7a4ff35fa46d03a97f42c9bb8fda5f537e97d48dc275c3446d37b09953216e5368db (by decide +kernel))
    (s 103 (k 8 14 0x39ea7f67769fd8ddc6f63fa73f46fdaed93a8d90356fce7b35f46fdaeecf64ff42ea07cc769bb2bfd9f587f09dadfd7755347fe27f1bb50ec4fd871eee8f667b39ed17e5bb45f9bc7bb3dea7e89f9cea5dc3753b547553ea9d8cdd2f6af4d6d3f71dd39eaa68cdd4ee77707b61ecd763ff29d91da37eb7a4ba6b206d377538f7a91d91ec6f4d7ec9b4dda36ccb20f5ab689d9ed29d42fceea8ddd75074d6d03735d40f89ee97b35d9dda6e09dcfecf7a6b8e7a9bb61e9cf627a81b4ddd4ecc76a5d2df8e74e71eeeefa57d39d9aed3f697b (by decide +kernel))
    (k 7 12 0x3576df4f7593e57f52e9fed0b69bd64ea6f49b68db4bda3760fb07d3bd1db52daa6d87a57fa9ea97e77a9fb61d49b98cc9d2bfc1e90dc469beb0f4af711d54fa7ee3b735b42ea365ceb26e27a9fb7edd774efa8dd4dfdbf677657b42dcc7613b25b98eb0fcefb5df52dc66e23691dadec1f4ef1feea3707d3bd19b6ee9df54b719d52fc1ee0fb6fb39dbd757315fe0f216e3f69db (by decide +kernel))))))
    (s 159 (s 143 (k 8 13 0x7bd82ea7ed73b13d3deceed4b6edb98ec4e67db0f60bf11953a8df89dc4f643f31d89d37f6ed11b6eeca676ca1d15dc16eeb741d9bd11f8edd1753b2e69dfc1ee6b6c9d4dfcdfe73b1df7ad5bd76c9da3ba89bb3d8ced93aeda3b496e73a89f3dfbd7593713d7ac93b50dbf6d73ab9d8ecd5b83ec7760f1eed4b705d9decae86db0edf7b71d83fceed3f76bd6eed5e98ecdeeb770da77b37d3ddc4ed9f6fbdabec4ed1bb45f3fd0db8eecefe0f69db83ec1f63b729d86ec1e52dc1f5eb745d3dfbee89da36e57a7b94be7fb7ded6f4f772b9fb693ba8da6f63be8dd8deb26ce7b3b8e375bd8dd37b7ada7f68f4e762f737a276edd64c4d8f7e89d34daa766bf11f9bd9ef5f745ecd3a89f8dec363dd9ded876c5b (by decide +kernel))
    (s 118 (k 7 10 0x41758bb11f61dcafd03b0da57a7bd4bdd1ee27729d70ea5ee77f3bd5cd0dd61dc16eb7afbf42fd1fd03a93d5cda5ee2772fb88ed2f63ba93fa5fd3ee1b673d3dfc376db6e1d70e97ed4b75fd5cdbeecffa8da63e97da2fc86df7f4bd54cabb88ed1fdf7a7fb42eae752f74b92767bb89dc5ee3bb1dd96db87623749d5cd25f70ed07e1bae1f49fd2ee3b763b46ea0686ce1d49fae6e23b1d94b73bbb7ea4fd57b3ba93496e8fa8dd49daafd3b446e97e81d52ca5d55dcb6d43a7fd98dc16e27707b (by decide +kernel))
    (s 148 (k 6 9 0x263b2598baddd84d51b95dbd76cfb25f84da5fe4772bd70c97f7dd0598bae1a1b72fb84eb0f6236c5d95eb3ee47737b88eb0fe8f56f64b1aee5bb11a73751d92ca9b61ec469cc9db70ed46a5ed2f5ebefbb86c5fb88ec96d27717b (by decide +kernel))
    (s 103 (k 7 10 0x61ed9f64b59f58bb25b88f9a6e1baa9f89fa86e8f757dabea869edc6fe93b09f50ec4ee23b09f4ddaa74f7a85babcc3b95dcdee57b13a13b0da57ea1d89dd1ed1bb23d39dcaf61b356ecb725d97d11d84d2bb98ec4ed1fa739ab596ce7a93f4dea06e8f689b8eea27e1bf2bf9dec8ed03aa1d9bdc3689dd46e27b35f8eec6f613737d86da074b7f13b4ddd4764b3f6e7b697b (by decide +kernel))
    (k 8 12 0x2afb1dd7ecc3dbeeba6e23711d95dcdee5bb3bd84fc96ec7b3ba3b709d88cabf89dc1ee6fb2dd24dc968eed67d87b11b1edc475932a6e4bb1bf3dea7e46d37b42dc5edebb17f9cebf7e276fdd37ea4e4edc26e6fb17da2d37993709f86c8db91e9f6b6fd8766f576e13f09d49ec8e44dc36dc3693d89d3ba0ff5bd49d17b83ed06e47476ea3713d84d37f8ded2e9cd17b84ecdf61b6e1b84ec36a5e9a6e3b73db86e9df587f09b91ec4ee77ac9f92fc469dec97e23386e8bb4dd88dc4ee0f6c9d4dfc3755744ee1bb2df89ec9688db0ee2f747b (by decide +kernel))))))
    (s 141 (s 143 (k 7 12 0x3bea9e82ec46a2db176276b3d64fa967ad9df68bef58676c3d9aecc6dabf45d8cfc8664dbf7dbbad598bb21a9b70dba9ea7e4eea97d4fa8df4eca5937731b44e95f53b737d3dcc5b61dc46ecf737d7ad47d46e95f4f76b3b3bd13b50dcd7643327dfbf39d6ad4da83436e4b737d6aeacf52fec9b9bea5e4beae6e8370db61e9efd87b47b54e9dfe6f6cfd53dd775bbb35b8cc8dd6ed29b44c97b88dcdf52f2a7cefa9f92fe93b4bea9ee0b73bb (by decide +kernel))
    (k 8 13 0x4d763330fe57a779ab685d61ec66d43afdb97dcd75fb45ee5bb41a9fe89d61dd2fd13ac3f88fb2654dc775fb3a766b4775874aed87a9bfb3dd07543711b9bdce74f7ac9f54dc5f5ebb0991b709d70da16e5f67bd55c9f9c3f4dda0cc9b70ea1697dd37587f4bf9cd17b9edd9f4f7f11fa6fb0fe9bac3f46ec8fdc3717b89eb0e64fa175c372fba3db16d8bb4bf70eb1696daa75ebf09b98ed57587b4db95dc46dc3b2dd53ec16e33717d7dfc2662dcbee5369fd95c97f84ecafd23ea7b46eaa7e27ea1f4dec27d874afd4f64fd50ec9695da5ee8f67bd9ec91a13aa9dbefb0fe23709d42fcd7e7b685d4dfa9ed13a7bd89fa86e4b25ee5769fa6f6cfb (by decide +kernel)))
    (s 165 (s 139 (k 7 11 0x187a7bfabfb574f7e97b46ea0fe6bf198e7a97f70f9b7dc3b19a3b693b61e9ef4bf757f86e97e92c97b53dca6e0fa93913a93fb3ed6f73f226e0f1aec6f6e1d46ec3670fb0e88dc8f647afdb7adaaf63bf41d61cc9ba8e9afdebec391b6e1a5b64fb89ec1e86eca7e4770dda6ec47d87eabb96da375c330e9cdd5ed8b747d60ea0650ea5ed27693d49ec76d4b6a1d9cec46e53b2db39fcb75036e1b8ced5e83fd4753b3f6d736edb (by decide +kernel))
    (s 155 (k 7 9 0x135d8ccc3d83c67d84fcbfe0f56ed43a67f89eb0e3df99fc37747b62dc27623b2bba8ecc7d4344ed1fb19d40da77673e4fdb2d9bfc2f65bd47d21d40d53b47ecaec6f707b67dc27503f2fd94fa36d8bb0d87f207543681d1ddcaedaba77f62eb87543713f86ec4661dcaed2fb07d70c3bb3bd97babec4fe0fb57d4bd13ba9db174e7aa1b95d98ecf76a7b (by decide +kernel))
    (k 8 14 0x109d2feb0e84fcaee23a3ba13f2bf9dec27e4bab3a53446cf7713b9ae9af51b669d35ea36ef3735d46c89ba6ec67513516d0372bd44fa3ecc7b3bda2f96fe3368d93b72bdb0d2bdadfb8762351ee8b70d8fbac9943b3ba233d639fc2763b4467ac7db46d9e751be8f91baabb70dce6d1faabd89dbd696db16d03aab8bfb47d9dda96dc3a8da57e93b86ea97d0b681d55cabd52dcb6ddb707ba4eae7d73a9d98b25f6536fbb95ea9fe57a97ba2eaae62dc97653709b70eb87573b4fa774e6ddb74fd9dd57fa3c93d95fa9ee5370db44ea067aecee4edd176eff53db7f8deb1dcee62da4f65b3b6e0f72fb (by decide +kernel))))
    (s 156 (k 8 12 0x109d4eeae662cc9d91cc5f7afc4ee8bacfa47f19a136edd54fcc7573eedf8cdb1686dcbee9fa9b93ba95fa2cc3b4dea5e49c67d4edae6e3bb2bd5cda6fe1b72bd52fd6f65730eccfaa793bf29a1b26ee236c9d50cc5f94ebd7e1b546e2771fbb5ec7f537ec5d55dc4f65770dbacecafd9fea7d70fca6e3bb5bd59da6fe3f711b8cec4763b316d93acfaa374dd8ed3db53eb87e9bb51b94dc26e6f723d62fc8f65374fd54cb9fa7ec4e52da9f5db47f54b6a1d64da6ee1b71fd41d13d70cc3a1ba9d9376c5b88dae7643eb9d8eda575733b6e9bb2398b6fbb8bdc7f5f7e8dd91ebd6dc3317d3baa5f95eae6ddb65fb3eeaafe27681d3efc7746fea5b3eec3662dae76cbf5bab33b6e77707b (by decide +kernel))
    (s 144 (k 7 11 0x49e9b7ddba8dba8e97f65fb3bbb7dca6e6ba8d8cb6a7d53ecdee53b09b94ec7e82db56d27aa797372bd7dcd5d5cc9bb5ceb0eccba93d5cfd46d4344ed37af5937ac9da8dc4ee3ff11d86d3bf61d23d8fc9bb67dc4f61beedbc9dcf75db357ecfb1ff5cdbb751be9bf8febb68cda6f5f74d6d3b781b76ecefe1bf2ff4decf7deb47ecafaa78f7f29d88fa6ee6f707adf685b (by decide +kernel))
    (k 8 12 0x11fd83d37a0facfd9bd97ed8baeda3fb29bbedc3759ff37f9ddc1762341762344f677e65b94db0f623ec9a57a7df8bcedb55db3f717b51f91d29b64eb16e1b6a9b8fea6f59f705d86d51f4de97ee5fb3bb94da4f653ea9d67dca751b6ed8cb6c3d95c9b94faed867751f86ecbfe53eed99f4eee6fb4df3cca1b40da975dbf19f8fea6fe0b731d70d0db6ada5eddbb11d67ea06e6f6a5d76fd4763fe9bf82db56d4fb51d89fc16e6fb11b94dc7f54baf599f723d54d29b94ea37d8b70db42dc8f677ac5a0f73dd94d37b4dea07e5fb29b35eb0e4dd0dd9dfcdee8fa9bf91dcef6a3b19a77f2bb97db3ed2f75bd64ea76e1b317e23a9bd91db3ee5fb35d70d37b94da16d57b0da6fb3bf97ed376634ded4f729b61ed468ee95e94dd47653f37f86db3ed53709b (by decide +kernel)))))))))
    (s 97 (s 103 (k 8 11 0x87d47ea1fe27b29f9bdcb6cd3f13d84d2f91fb09a6f6d9b8decdf61bf33b8fda6f53bb4bf4dc87f89d9af553ef590b29ec77a9b953a6394ff1fb54e9ef54f216e27679b87da17537e8f90fe6fdabfd4751be8fd9adcbee3fb0fb53dc674d342f633566e232a766b673da4c5df9afa9646da175aba95d2bda6ecafa8fba9ecae53d9bee6f705b4eed2fe6fb1bb35c57d42d37f9cea1643da6ece7a87d42dcdfd1f6f5d43e97761b206c9f72bd88fce6e3fb1fd85ebd6c6366bd1dc4db39da37657e85b53db76d0ba81a374afc97f5bd8dec3e89d96766ff39dabdc6e95d9eee6fb2dd84d0590b4aee1bb05a3f711d42d1fd7eeb56cd3256caf71bd9fd3bf96eac7e4b663d58ea9686d98f51370fb40da6ee33b2bf8dea6ed1f697b (by decide +kernel))
    (s 135 (k 7 10 0x9fa858bff13f2fec7f553f0bd2fdcdee5bb17b7ddbef62f21753be85d44dcded1f717d98fcdeb3eb77ce72a68fdd2f4e72a7583759d54d67f8bd31b7adc5f51ba51f35ec67d1ba3bba9db76d0b6a7b47ea075f769ba93a5ba5be85a7fb2d90b44ee37b19d23cfbb47c63d4ddc7eddb665d8bea27d13a5fb7dda2761b207d03aa5b27ea36d3769bd8ffd0762f3eed1f6b1b98eca7d23b459bb63e4de93ee3f695d31ec7edeb67bd89c4fa2f216d4f697b (by decide +kernel))
    (k 7 10 0x257b35ad7b53fa8dc17e174df4bba6fb6aea5ee43767d94ecaee23f0ba73767d98ebd695dd9f4ef1efcbfb2bd3ddd7ecdf705db3d37b31e97f657677d95c7bb37ec663bc95d1ffd4ecdfa638bff2bb4dda5ee37681d6efb2686fcd7467f05b64ec1654ec46e6f733b42e97fe73a6da73b11d95f9ffce7689b64dc7f633a7bb3ded2ee53b11a57a9ba4b4b6e37697b89ea9751f69798ba89f96ecffe9744ed57691d54e8e6d13e97a6be89d24c81b8fec2e2ffa5e52dbeed3f717b (by decide +kernel))))
    (s 122 (s 96 (k 5 7 0x34ea5e4cca5d88ec4766f697b39da274bb447e1fa97933697d52dc36e23b35d87da0f5374efe27aa793743ed2f681b (by decide +kernel))
    (s 89 (k 6 9 0x1f753329f61fe9db97ea9f51bb2fa0f69db3eec1fe0fa8fb1edd2ecfbb07f83ea3ee17b0bd8fdc1e4efa874dba798936c9f86dd5ed0fb3fb9cdb7751f43f49b436e5baa7b4eec8f61f436e0f685b (by decide +kernel))
    (s 88 (k 7 13 0x41ea1fd6ba81f53da9f477b6ff38f99641dcdee6fa81d4ed07b40ea9ee6fa9dd2fea77ccf68dd85c8fb83dc2f51fea7b1edd2eecfa81da9dc3fd4fec5d2dfa0f51f29e85dc3f70326ed07a8ff85fc3761f4fe4dddbed03b0ff4fc8fd4dd3fb1ddc4f6a7a9bf99fcfe85dcef63b43ee5b737b9dea0f667767d35ec2ea9dd2ee0f673b64ec3761f681d53fd6761b729907a81d50da0f51f326e6f72db42dcaf4d7b13b89ec3f6274b6d1b70dd84ea06d1b4b750b6fdb38ea0687ea36d37697b (by decide +kernel))
    (k 8 13 0x1cf61ba658bb266e1ba8fa73e8db46ea7646e8f6d0b286ce7aa1993e9990ba8db87d9674d344750373fd9bc8dd4ed91f617b2f8fb683f35c81b41ea3e9bfa9e8eec4690d07b1edd2ed93b23d46d9575b342f4bbb2fa17e83b40da1ecd7b0dd9bfc3760f683b52da27593f13d91f9c759368db8eea37cfb713d46fc1f66f42ed4b63db85ea97cbfa59f46da77d93a8df3fed47e17296e1b707d85fa0fd07a7db85ecef65fefd907687b40d93ee736c5daad3ff86ea1fd3f70bf41fa0f617e8fb9bfc2f677b0fbbdec9763b54ee97707b3ceb27e17a81b53d9cecd7b13f95c73d35fa36e3fb0fa1be7bd9bdbf6d2f6b5b (by decide +kernel)))))
    (s 132 (s 89 (k 7 11 0x21fac9a173664eec46e7bb19f85cb5d6cda274fb197d4ba9db88dd2ee17ac99434e6d37a7ff83cd5d43dc8f4af689d8dfb2761b6a1b56e9963eea3ee236a9b85ea3f55370fd9dfb56d63b0d9ab22f4d310ee1fa7fb3fe9c6ca3a65f82eb56c9b687b82ec3761f69194f70fd3eed46e6ff0da0f685b (by decide +kernel))
    (k 8 13 0x9cea5e41fc364bea07d43667d99d3fa57e8fb35ec1fe73a9790768f94b687d23ea0fe6f713f4eec1ee0fa81d88dce6d1faa9b9decef61b72b8f7a81f89da0fd1f25ecfb70bd87eceed07e93d53d99f52fa6bb87ecfe41da4f54f713b54ed9fcd3b0fb9df9f74d7517ecff538cfa6bf4fdd2ee0f673b5af9cf543aa9b3ee9f75536b5f50eaa74e72d6cd3711b39ea4f54329ee33b138d3a93f50d0db54db26e0fa73f49fab653c8db62dc3758bf13a8bad994320760bf0f90b6a7b40eb175b313ed2f20ed53a8fb42ea36a8fa3f553687d9fea3fe6f72bf89d0bb52dc4f60bec9d3ffc1f5d3a83b34dceee53b0ff92fc9766f767d8decdee7f44ee0f446e17b0bd99dc6e9bfb66ce7739d53e9ced93a73f9cc6dd4bdd66dab3276232a6d376b1b (by decide +kernel)))
    (s 142 (s 88 (k 7 9 0x8fd50cd9a8ba8dd47faa6e1fb0d98b737d7edc8ed8bb5dd9beb66e176b5d8ffbf6e2371bd50ea769fdc3e2eca1d39c978dbe9da23757d62ecdee3fb87f96ea36d2f723b4dd93f4bfe8fd46ea6eebf2d74d3f0bb9bda0f51b1cf4db16ee17ad9b43da0f51b23f5b3673d5ac69b83da6f4e7e8f92f6a5b (by decide +kernel))
    (s 89 (k 7 10 0x157d9fc83f94ec1f4b773bd76e996d33b23f2bd9a6d1b6a5d2cfb574fbe87f34dad6db3b37f43fb67533e91b85e9a7dab711d4edcdf60f297c7b74bb15ea1fc57aa1f9bfa6ee17a87a17b11d23dcded1bad9d5ada77d1f41ed4b739b4cea6fcf7a8d923669d3ffcdfd1fb07b52da8761ff11d9ffc8e2bdc37cd3ad5ba5ec2fcd323ed0f6a9b (by decide +kernel))
    (k 8 11 0x11baa7d4bea5f51bf13f4dd95ee3768dd1dea37d37739d3cea6fd5363bf3eda0f553a8df1dda96e1b695d3cc69d41da864dea0e53c97b6adcdf60f367617a83f9bda0f66ff33b8cdb6765b4ff63f705b9decdfe3f25ece774bd46ecdfd37e57f9cdc4766ff33a33e73b2aea3e43fa6fcd3ea1f54da4f51be8dd87da475436a7b62da2753f23639ea0ed27a73f4ed0fa0f673d41c97b89ec1f49f6a1d82ea4ed4f6d9d27d0dd39da5e41dd076174cf60bb3fb95dc2f4e768fb43da1f66fe73d83dcd766fe73d83da26d2fb0dd83d9aedb3a6b8b3ad9f88c698fb711d86da0ee0fa71d54fa5e95da3ed4b6b5b (by decide +kernel))))
    (s 137 (s 159 (k 7 10 0x41ec175abe9d937723d6ce93ee47b118e770fd59db0761bf23f87c9bbb3da875274376cf75bd8fdcaf4f71f7d53a91b59dc17677b0dbb6ec8fe1f4efe0bb23a5769bb43dd1ecafb0d8fbae9a0bac1f48d9cedfba81f43ebf7e1b683b82e9cfe1fa81b60fa0763fb0db8dce9f40e9eed03b2bb58da6ed2f67fd48c57a3fb0bf3de9fea2d2bb43da5f637f21d50fc37e0b28758be81d50fc2ee2372bb4dda4750fe9792fa878f774bd50fc2ed6ba878af4e74afa85ba7dcaed07737b (by decide +kernel))
    (s 135 (k 8 12 0x16bac9a6ff07a6fb0784f721d58f97f66ff29b4fdc376bbe4ff83ec3750f6a9b59dac7567ab1d39dd76e77a9bf9bfaa6e6fa9ff4bdd4f677eb3d5ac73967aa9b9bdcef60f753d9bc97b34dcb6d0faa7967f49d5ada9f56352756b735d58cb5b03673b48e9afcf3a9bb2dd37d43c69b54da7f54f0ff6a7e9bb4bdc7ed23a9ba0f1ef53721ed23aa7b59faa7593f35937a87f46ea9ee536c5b2de9ee43fac6d0b67dd48c5bf4deaa7c77753f62eb0648f9f640ea5fd37685d53ea6e54de3ecc767bd43fa6e42fa9f637ed5a8fb31f86daa6d676a1b (by decide +kernel))
    (k 8 13 0x27f633b11a736b5d9afc86d3fab1a73517d03745d92d35d8cdd1755b4c690da76d3bb11a43b258fbac5d58dc46e73767da9cfdba3dd4f5abab3b43f92f5232cfd4f67bd6afa1fdabab3f48ca7b1bda1f4cbeb3f4fd2df85fd9f5aba9190fa7db59d8df53f67bb9cecaeedf67dd37f9374d3ad5b43dad74fbe5fb6cea37dab42e85ec1ee0bab3a23ad996b647b41da9e27dc676a7a9f9fb683f4bdcdee0bb05d97da6ebbed4fc9f27e50ea9e97da5ee97a6fa0ba9b94f6a1d95fa5ee8f68dd50c7fd3ef9ce5ad95e3fea462bcb3b53d3bd6afaa74af6b3f2fe9ff4af2c752f6a1b95da6ee6f71bb (by decide +kernel))))
    (s 82 (k 8 12 0x111d44ec36d67f1bf2dea7fe1ba69d41fb56d6770fb42ec37d0bb0df46fb264ddc3f66fb0db6cd37d27f9ce85fc46d07687b41e9ce88f93766fec1f95eac6d37f0fd9bfa0ee1b697b40ea7641edd756b7379b3a83f5ac81b41eace4edc66e5ba83d99dc6761f70db83da0751bf07f9dec3e87ed26d2b43766f697f4ddcaf61fa69d86dcded03ad9d8cfd2fce7707b41db07d0bb0df42ec17e1b43750bb05bafda36e6fadd91fea9bb6ea1e40e9375071a6d2f69bb58db27697a83b34fa6f4df70dd2fcddda4d47b33dc4761f21761b687b44ea0f61f436d3b41ed67731b (by decide +kernel))
    (k 7 9 0x37766ff1fd4bdcdf637f19b90ecdf6476a1d4bfa2f5432a6e3f705b9cec7f63fab1d9cdcdee67697d3ded0658d37b8ddcdf65746e9fdc46d4faa9f95fcce43eaa7e4355fe23b2d917f33f8ddcded2fa83963addb8dd3fb86da176bbb1bd96d9f68deaa6e3f767d62faa758373bda8f9cf55321e7edac6e6f70dd54ea169bfa1ed6770fb (by decide +kernel))))))))))
    (s 125 (s 95 (s 139 (s 135 (k 7 11 0xabd61e9c64dd15f4edae75db6c5a03aedd36ddde52fcc66aedc7ddb456dc3b01f52fb8754be8998b25ed3bac5987f2bda1cc9b8ad95ef076a9db0f9ef55725e35fb175db2e77276edd4bdc562bd97ed57aa5d64c9df7eebb6caf673badd9c76ebaa5d8ad1db7eed0e2bdbb6ce3b01fa1ec7766b715b44db87587316e77a9ff9feb0edabb15b4edd1ed4bac5a033b760364ed0bec5d39ea6e3dfade76da5ed53307653ae9b44e92642fa97d73356e2b67fb (by decide +kernel))
    (s 141 (k 8 13 0x13fa6bf37eb874f767fb3fec57d93ee1927701d19e9bed5756e7aeb17d93f29d70da4ee8fa7fda3cabb7aecfe64fca75c3693ba1db1752ff15953a6fbc0ea4fd27a95b5bed6ed0b723ba7dc7762baa1f62ebd6d9367fd8afc066adc075c3763b4ee9fe80eb563ddb1756f69bb4bea5f707657f6ce9fee73b4ba53f61da5d01b8ac93b62ea17cdb48fd97b39f3feaa6d13681d42fa6e4afc56d2fb479b3a95f4ece1dadc97dc1da26caf72dd8aebd6d1bad9b3fd997593237e6baa5b39ed2fd0b256ce3a5193b693b2fdd1f653ae1a53ac5b49db676736c5d7aea6ee2b677d21fa1754be7fb54d926efb6f5d80c97aafb4bf54ca598bb3dd80da5eeb7747d62ed17e3b24ee97ed9d96d39ba6da5f67be97da3da5f6b3b39b49dc8eecf72dda3cf5d96c7fb80ecc762b729d8efa3758b72db94ec567ada4ed6f6c3b (by decide +kernel))
    (s 159 (k 8 12 0x22baabd2bec7e4ffd7f65fb3bf83da4ed73713d8cee4ed27b5ffabec66cbf70dd8cfceed4b6edbb5e9cf67766bd7ad3ba47b3ba3f69fb5cea9655dd7f4ffb19a77f07b5cfc6765345652dcc76533d6d276c9b3fe9a761ba8db49da9764727e2bec1e49ddb6d27a97d54d45b86c7bb62d0dda2d01b97ece694db86e3fb15a73ac5a77ad9997456d5768dd82d75d36d1fb3fe97e52fc56d8b586e3fac592ff1fd62ca9ba2da37627317d93b15b86dcbf52becb953b15867739d97ca5d74dce7527ee9daddea6cbf739d4efd0f69b6cbd86dd46e536c3b46ea97c9fb5f997a6d887715d2bdd8f603f15ab765dd46cfd8afe6da3f689b46e9bf4efa738df06ed0baa18af747b36ec7ed3b713d89ebb6cbfb15b52eae68afb26cdfa85d61da76cff6d5b (by decide +kernel))
    (s 165 (k 8 12 0x29754bac3b89e9eed87ac3da7fa5eec76c5d4ec7bd4fc89b83ece7e8bb35b61ecb6eaf69fd31eb0ed13e97b46e9ee61cd98dfac393b643ba3dadf573e97fbbea97e1bb07b5cebb7e2b63bb37ea6fd8723ee8bae1d4fccbb5beae6f2f6a5d36d2ddd7d4db52ebb7e0f73bd8add1eec7a9dd2fd98fcf712744f0de8ae93eeaf30eeb766bb9dea974f72367ec89b4fe9be4edadf537f5fd8cca5bafec6652f92753f6b79736edbb5ec4f53718ed6fb07a776c9b4eea97e5fb2dab7689d32fbf76d36fdd62d01ba6dce76c33568adb0ee3f68dd8cca5f9dec1fce7aa58e3e9da3b6b9b5cecef573ef5a0f71fd52dcef53ff39d94d1db8adb26e03afdf39eda64bda5f4dbea5b39ece7ddbf07b70d94f5c3a1ff62da976af45749f6978db721d94fa9758bb87d94d996e9b6b7d8adc76d87693b (by decide +kernel))
    (s 138 (k 7 11 0x1475034e7d27ab7b8eece7ddb741d36eb0fe3b4e6d9367bda0d4fd5cdbd6baed07d73b39b76d05a3b6cbd61daaee77ab98ff4d7d0ba7ff5bda17603e9bb44e9fe52fa765cc7fd4dd75a776cbd5cd41f5cece6e3b77db6adaaf4f7b31f5cec76ddb66dd5cecc6eb7acb973476dab739da0fa97d73b05b96ece753b67fd4ed31b6ad97f5d3f5bf65d05d90cb9b8edb0eec367bd98eb26d73b3bf5cecc6dab70db (by decide +kernel))
    (k 7 12 0xeddb0d0da33ad5b49eb6662c7bd5ceadeddb793b62ea275abaedb62d93b42dc1f58b2a6db3ac3d64ea76d73586e3fab9f4bdc86d93a85d76da176036d99dbaa5f61c3bf61ea3ed1fa7fb6ceb87587406caf783b5ceb868eeb268cebb7d4b701d5cfb86e7771391bad9f80cc3b49db0f593ee198bf59d9dfa6e76dc6766b406e8f71dda7ea6e5cec77d9371dd98fb0eec374fd4dcb7d47c8df91ed7fd4b6c3b98ec8e64dd16d3bb01997a89d5cdc4e8edb56e3f739b (by decide +kernel)))))))
    (s 131 (k 8 14 0xedd52fade91fa4f6bff15f91d23d49fcbf697f338c7693d55d9bf63bf19d98da96ddb6edd98fc7682dc8f527e95d50da4f65fb23a1b6a9d55dbb6dc36edd76ec16d6f32754baedb91dd8edb3a89d70ea4eddb6edd8eed1fe2b6abb91ea4fd573b7d3b777b2fdb875db2975dbee18c7f05d8eeb86d276e1d82ca1d76daaee8f735d7afb87db332766bab9f76dd2758b386e67723b39dbd75232e763f70fd9aeade9cedf6d73715b91c7fd5bf9ff56f466a1eade16dc576974ce31da4ed27aabb42eaa7e47b1da83b15bafdd97673f2bf87d43b42ec37d57466d4b6edb59eccfe33b3fb76fc5652fa4f6fb457d3fab7d45dcceddbb19f9fdae6e0b735d3fea4e9ceaaee33693d5cea4fe9768bd87dc76e9bab9f9feb2ee1b693d2fea5650ea569cdaaee1b316dc373bb (by decide +kernel))
    (s 151 (s 75 (k 7 12 0x5cec07e372df677e898d3a7b8ff6b7d94fc3662db86d3fa81d4ffade70dc3751f43f5036a5b87ec3761f16ed2ba6da9b693d89ea7ee27a2df8fca5b87eadfcdb671b5cdbb6e37b1ff76d23d8dd4dba6ea4fc4769fd76c63a13b01f9feca6d2765fb8cea97e1fb01b4fc5bda6c93b9ddb56e27b49f82c63d34d1d903a2fbadfbb75c3e63a8f735d8fda26ef7b478c7f1dd47ec16e5771ba1f29750bf359dbf3fb3fdca7653b05b3eebb6e57a7df8edb574db2e763b6a5b49da27523a89d76d996d8b6c3b (by decide +kernel))
    (s 91 (k 6 10 0x183a93f70ecce55eb87d8b65bd3bcedb49eae7dc32cf54b53ee33ae1d80dceee03aa5f91cc3b1edce6cffb0dd76daa6e47a4df98eca6e47ae1f62da976134ee52eccf54bf3bb82d9ff54bf4fd38d23b70dc06e63ae1a1fad5fabec0686da96ddb685b (by decide +kernel))
    (k 8 11 0x29fae1d89db0ea5ce1d62eb26d5717fddbaa5f64c7bf55d13b46e9c75136c3b54dc6754bec3a33aa5f70cd5d4afa9661dd3f633b3bb55eb874f7613b15dce6ddbac9893ac3b6ceaaed5365fd52fc4f5dbec98f76c5d8fc7f987685b70ed3fd4bae1a77693d8dec7ed2bea59876a5d6afd3f667b3fa776e1b15db27637ac3b32cc9d55daa6d4bad5d44eb86d3f657d86eb87e7767bb8ceb2f61b73ff8dcc3b42dd9ecef6d9d70ea86e972af593b13b61ca9b49ec6e48e90766b2a652daaf5c365fb64eb8670e907d0b6a9a276c5d8fc95f52d51da5dca74e3ea9b62e98e9feb5694db8642db0ecef6b9d46eb86c47b33fa7daaf573357dc344ed3baed9c3107e7fb23f95d97fcf7aedd70c41b89da16caf747b (by decide +kernel))))
    (s 135 (k 7 13 0x94ecae4dc97d95eca7e632dee6ba89d76eadedabf29bbbdb0ed8bae9d5beb56d87456e6baa1f76daafe2bacbf61fbb63fecd64eec66e27a8df4beb0ed6f47eddbb6bf96db56e53749d96d3fd9adcb75fbeedb94ea7f52f73fa37ec5b70dd1ecffac3f9ff9cf5abee193f6a5d74fb5670ca5d39ec564ef9ffdab6ed9c33b75dbb15babdaaecef775d9ff9ffd13357e3ba89f6afa7ed2f6b3d6afc7762b67ff62cb9d45eae7e33aa5b6ada1754be85d4dd15ba1dbb6d6f73bb (by decide +kernel))
    (k 8 14 0x76e9cfea3a8ba2773fd39fc4e3bec4fd93693b82ecffe8ff3fd6afa5ee33a77f9aec664bdb57d3f73bb5ceae752774ddafecc7677466e736a5b84ec17537f199fb51ee33b3bf49fa5ee6758f52744e8ae99fd13e7bf4ddd5edab73bd62ea6fe2751ed73b13d6adc4f527757b64dc8edfbaedd9ddca69ffcff493e95d6afd46d8bb1dd62ca98a371dd31dd7f4c74a619d98f6a36d5d76d3ff9ddd1ed8ba3ffa6fa97633ed5f9ddc7752bf1bd8cdb57603729bb3d9deca3a63d94d3fd82dd46d3fb47a73f1df6ad19d9cfcd7633356e7f73bb4bdb0ee53ab9d82db0f49bab9b5cec76d73ac3a0bf01b3fdc7758b72bd5cfcce91fa4744771dd5ceccee7774dd4beae7e0b72bf8aec77e97697d4bec16e376c3b49da97693ea5da4fa568cdc0694ca9d8ad4ddafd39b1decef62be93ba5da6f517b3bb99dae6ddb6b7b (by decide +kernel))))))
    (s 97 (s 91 (s 135 (k 6 11 0x131d62ec7e8edc6f5db695d6ad95f4d7306a4eca6bafc869dfc56ddbf77d4ce9afd836dda77a859eb456e1772bb62eb1763fa7fb29da57583ea5a9fe95d6afc7ecd769fb85e9a7d37eb1f3fc95da1fc57cd7717b (by decide +kernel))
    (s 143 (k 8 16 0x42ec57e5fb39b6afc8f6c7f67b8aec064ac7ff6af9b7643ab1f58ea4f56325ed3372db58ed6f52771db5cdc5ed2ba2bd54c85a9f1769cc7fb3cea5fd0b2c6d2ba65d1eea5ecfb705d98d0990b693b36eac7d376b1d54d15933b39b35dae7e03a6bf5cea1feefb7387f693b6adcaed0bb37d40dcb765bb2bb35ea9750b17ee2f6b9b58fae74bfe7bf35c97d4cfa5f63b65ff5cfc5edabb578ef697d4fda4ed2fb15d9bdb16e97677d80ec2694fa4eebfa97d80fc56a6da5758b467d2ff29b7eec07e8b677da6ecbfe53256d734c6ddb693d8aecafd27e5db31e9374bfe9ba5774fb3fea7ee0b71bb (by decide +kernel))
    (s 151 (k 8 12 0x81d96ec67ddbe93d80dd37673f2bf85dae6e73b19f84d31d96d19f76dc066adb075abb51b32eb7695cb9d8bd99763bb2bf4cec5ed7365fb90e99752fa91b8eda7ee5369fd4be94ecfbab9f95f97eccba77b35cedb8ee98fe1ba6bf95dc5e42ec37673e65b40c77b58dc3763bb1792f665f62dd2ed2ba69d3dd9a74b71f6e53a5bf4fda4fe53a85f42ea5fc87ec5b76ea17deb2e750be7bb3fdcc74db0cf4e3685f76ea5fe43ef58fb67dd2ddcaf62f1eed2765fb24e9e632d5ba8f217d63eddd42f997cff701d91fcc63ccb1d6eda4ecef71bb (by decide +kernel))
    (k 7 10 0x2374cbe39d32fc2ed73a77ab7e85d2cc69b85cb1b3ceb56abf9aee2ba7df3eec76d2fb6fa976b9d7ad57af7e3bf8dda4ee2ba97d96ec77e77456d27729d34eb16e2baf5b49fc6ed3f677d8aed37d0bb39b29c85d8aece6cd76b9f98ea17e2bed5bb7da5f4c7e85faded3ee5bf31d8afbd6e5bb5f8f7737d8afcb7d53a4390ba0bb32d9dee3767fb (by decide +kernel)))))
    (s 135 (k 8 13 0x71d85ca9d8eec56d97673d44e9fe65fc56e53aa5f42d95ed13a7ff54f9ff687a7ff8edd0f617715b4eec5751370bf65eaa63fd99ee6bad5f4aea3ec9d1dfa1d9ce85ea97d0b657b9bdc5753bf15d8efa26d13ac5a5b70bd7adaa74f3acbf3fed0ee2b647b9aed0fe2bea5d42d95ee2f715d44d1ff7ed0bd97da1ee37afd9133168aeac662d3bd42cedb9aec5f51feb1b62d83b2bdcef4bfa9bd9ad2db44dac68aeb2eddbb17d47dac7d0b747b6aea1fd8bad5a53719d7efceeddbec5d44c9ff8edc7eea3b35a53f2fd31cc5d4fdcc642ed1fd8b4fedc365fd31fbf75eb19748f665d8accbb4fdc76e77a87d31d47b5cea3e36d2ff36ed26a3db57653f1fb6aed1e9dd9a6d4ba85b76dac7563b35d52c5fb7eea6ee77715d7ad9c7563e81a2baa5b42dc5ecff697b (by decide +kernel))
    (s 141 (k 7 9 0x2976c3f5bd9ad9cf593f15d62c7df4bda4ed53b2388faa9f44dd87697306cafa9df32ea4edb33175574b6c93689d42c8dd46eb06e2bb1df54da4ecbf77db44ea5e62e9e75b3657b3bea5e3fd9df54b25e33ea5e23d1dd62c5fb2ddb874aff4bd8edb2ed27767b (by decide +kernel))
    (k 8 12 0x49ec7e8accbd54fa26d1ba2d9836a5d2be9afe6beabb8aecb644ec7eccb685d9ccd9d82da1761b677d9cedd7d536c5a6bb5fd54dcc6e2b793b24dc57553b1fb42d47d49d61f8fcc1b49ec7fca7e97ba8da9758b29753b715d42c89b85eb164eebd6d2fa99d3cdb66caf6d9d4cfb163ce95ecd7715d62c5792776fda7ecc6b9dd8e3be83eec7b0bb8fd97ee17ae992fafdb42ecd69aeb66e6bb15b4eeb57e3f775b4eec7fcffb15b8fec366cda66d0bb0df9aeaaed8b73bb4bea3f67f689d8eec57e73e89f96dd7f54be799b370bb62ea97553f1dd9fd0bb62c89b85ec6652fa76e3f6c9d8ed3b8bf177553e89b46ea7763b6a5b35dc575b348768bf6ff8fdb1697ea37617297e4368dd52fd36d1fa8df60d91f58b2a68adc76d2774bb (by decide +kernel)))))
    (k 8 12 0x3876c3b2db7eed36cdfa8394b71fdb5fcee49c97b49ec7e8efcee8ada0f52fe49d9dca5b56da4f627ec1b41ee4f44770bd8fc87b44ec2f6bfe89d4cd926e276c1db9ec8e5cd97ed57b1fd6adb869ddcfedc3a93fb3fd9f573e5792730763be93f91d4fb2fdc6ee87b15f44faaf53b6b9da3fcde85daaf513f17b5cec57cffeadd59c9db59ec574cf45e5cda26dab6a5d9aeae7d136e1b5cec5755767ff3fe9ae2fd3bf5cfc5766beabb44dcef53fe2fd55db86d2f70fb76eab7d5ba9db60ecdee1faabb4eeae7d93f0bd70da4753bab9b64fc2f5c360fb9dda0f5132274cba93b3eda674c73b7dc3276d73ea5d76fb06cbf71fd33d0bd32eaced5b42f49f19ec9fb39f85ec56d0b1fee676b9d76fc2f5c373fb43daaf527a87d55dc5ee5f53f637f23b55ea1e5ced2e8fd19da0fa369fdde6e7fb45b9ddbb7d2f707b (by decide +kernel))))
    (s 131 (s 101 (s 118 (s 92 (k 8 11 0x83d64d2f8fbafdf98ec66cbfe93d99d13b1edd2fe63a79d4acc9b4ae9f615faaee736e1da5f9e7e3fa95b41ec66d67b1fa67b31b82da5761b1f655dc56d07b25da5ebf69ac35b44d93f4e757fcb749762be6fd39d8d6d2b695d8cfd8fce7257633f3bb8fda77507436d27afdf9de93ee6bae1a77f1df9cda4f6efee1f49ea7e9adc56cc7a45db8da4fce767db5fdc6753feabd44d9c755bf79db3ed26d0fb2bd38dbf6ce7ae1b3eda4edc3a87f95d5dd9ddcef657456e77ac1d9adc6696dd5ecffa87f3feaaece3a45d39dab652c93b21eacf633e7fb3eea4ee276fdd95dcfed3fb25d4ff9fece3aa5a83a71f3eda4ee37697b (by decide +kernel))
    (s 82 (k 7 10 0x85d39eab75b3216e0b6ab91bf1bd9cea0751b46ecdf68dd8fd9c751be83967719b40ec6f6632ce8cfa0ed67b19f9cfacf50b68db4fd9a74d3b3bf86f97f51bb3bb8ddc67d5b697b44e9c763fb39f44da36ec7b0dd41da17677e6bb99ec37cd371fd42ec7e4ed9c6e336bfb (by decide +kernel))
    (s 142 (k 6 9 0x25f4dbe97d4fc95b39ea7e4bc91b43c8dd44ea664bf9f6e5be6dd48c6fd4bf9f6e476c1b4cea3751bb19b9fdc37d1bb239c3e9fd48dc6ee47a9db59daaf65becfd38ea7649dd2ee1bb77d9fe9cecfb32751b6a1b55ea56dc36bfb (by decide +kernel))
    (k 8 13 0x3fe99e44e95ecf3a9fb41ec57ce725e36d95f52f27e4ada0762faabd86c9fb99dc375574fece7b53f38e97fd3f669d49fa7e4bdc6ee33eadb4feccfe33b3fb86f9cf51be9793f46ed9fa9fa33e8df4edacee63b19a1b15f527e89d55da0692ecae99c93f39d96f4fb68590bb2bd39da36d43733d39fcef513b2bf39daaed2b6bfb50ea4fd5b4ffd5ba9db4feb3f663a9fb8cfab6e37715d4aea365ffa86d2babff8afa5e2bfa368aea7ee636abb46e9cfd3b27f5432aed0f715d4ffb0667ee2fc47ea1a33eadb46eb3fd3ba9fb59da46e37b0bd55f9e7d5b69fd98fc8ee5fa97f59d2db67ea37d13a81b2dea27d5769fd4edafecfb713b (by decide +kernel)))))
    (s 128 (k 7 11 0x14dd39f9af52f6b98fbb13b9aed1fea72376234eeedfa679ebb09aaf739d9df95f51b2d6e33b09f3eec4ed5b745b40dc4f51ba37f9dda374cf19f51be59bb3dc4751babff1bdcefeab65fd46fc4fdeb1f6ecfa6b8b7a7db87daaee47b05a3342e52fc6ed9f66bd2cecefcd7eabb39c8df8de9af4db693d44c59f54ece7cb3aa9a836918d768db52dc5f557aabd4bdc8ee73a81f1cf9a68cdc3f52fb23bb3da5f647e9dd87dc163edab6e83a93a1fb058b7a97b3edae6e37b1bd56f9cf51b69da337239676e1b (by decide +kernel))
    (s 122 (k 8 13 0x45f527a89967aa7b85dc7762f2a7d2baabf53d0bb8ada1f54ff39d55fa9e85dcef52feb9f87c77d4fd3bf4bfaaed4ba959734efd73b17b49fafee2b6e1b9bed8f617a87b95d97f673f4fa73a4ff42c87b91dcb750bee1d70ed9ee47b59b9cdaaf617eabd70dc56e77681d5ffc7762b24752b2fed57723d70c69d44cabf8edbf6d3bb23f8eed46cfba9dacb735b8eec5e89c59d98c9df91daffcd7b1d913a679032761ed9ce5adace46dd2ee3bb2fa573f76b7f79d8efd46ebbf4b957ae1f8adceed3bafd8bfb3bab7723b87d9cf52b22642eb2691fbf7ce7b61aab1f69ad9f752bf31d40ca5b70dafed93b17f7ef9cf67342ed6b67dd5aca5f88c7dd9adb06e1fa67d91da77d1baa5d34da6686dacee676cfb (by decide +kernel))
    (k 8 12 0x29f553a91b40d2dda4fa274d3b51b98d9a74bf21ee0b70fd5ad09b4aea1e43eb674e7b1bd6cdaa6d2368db9be9cfe63a7d957731d9bfc3ecfbb31a37669b8edb3fe17b1f90f2cf50f44ee3ba9dfb2c9dd87d51ba9ea7e4eec8ee67681d4bcb5f48d1fb84dc2f52fb53f85c85f49fce763bf3b91369da3f6b9b64da0753b247523b13f91dcee55dcd753bb35a8f731d9bdc7767768bd91dc3ee6fb41d9adde7d3bb0db9aecdf66b1f6e1b56ee3768dd3efaa7d57aadbb2c81d9cc25aa3673d5fface44dab756721753f69db40ea1e49ca7b99dcdf6772cf5574cee67b05f9ceaaed3f6a7a176e1b (by decide +kernel)))))
    (s 141 (s 118 (k 7 12 0xd9d64c71d64fc56eb3ab3d9ddb6639da874fb25646ca9b6ce9cf6b3731b5be97fd6fa95ba0e97f553f59b2fed2ee4b65fd49c93d8ceab6d8b691d59dd5eef3b1df8acc9d92dd07d67b15f9ad53d9cdc66d8ba3ba2fa8b8d76a1d59dd2ee1fb19aa7e8dd49f8ee45cb3a83759b9ddb86d8bab3d9dda4f5434b761fb3bb62db069dea37cf7aa1b59da46d57b2df8eecb7d8368dd46ea668cfa86d6767db89daa7697b3bf80fc4e59d95f567a73b5bda37cfbaa9f5bc939576a5b (by decide +kernel))
    (s 128 (k 6 9 0x537697f59a97aabda0dce7e2f741da6d2da476b1da6ea3750beb1b91dc26e5bb13b5fea0764bb47b91d4bb89c8fd92fc97647506e57b39a93723d62fa37e93a73d46fb16d7f73bb42dcaf6afec5d5ac8bd55fa3757f741b8cc8dd91dceed276e1b (by decide +kernel))
    (k 8 12 0x8eeccf5b32c76abf55d99dcefe2f75bd8edc774fb709b8bec3f6276c9d44fb664ed5da17ab7d34dcb7e5bb5b9276b7d46fb66ce7669d96fa4e45eaffd1bed9b54dc76d236bfd44fa7664ecd751369d90b735da1fc36a3faa766773bb70dcef5272afd1bac1b82d23d40e9f7e6b6c5da4ecefd1be73b8edc26d8ba8191baa1f89d9a756712664ea76d27a9ff64ea26ebb68bd4ffc56ec3ac9f46d3bf39db675332a6e3b691b85ec164cd49f47ed3fe2bac997f17ee9324ee3bab1d46db66e3f32762beabd64d19b9aeaffd9345ed3fb19f86d0dd54fccee476abd9aeb27e97a93f6cc8dba3d9ff593f15b8edceed4b6e9b (by decide +kernel))))
    (s 137 (s 153 (k 8 13 0x2575db3f75bb6b1d59ebb6e1f747d8bd4bf88ec5e59ed27ddbf35b95dd2f61776fb5aed97ecff11db7edf76c3aa1bc3da0f6cf717b41e99fedf5976cf74bf54d5bb3ddbb762f4aedfbb17f96ebb6e77745bacecb75d31eee8f417dd3af58f7f17b42ec5fdebf2bb8aec6688d2dd7add2765befdb85dcded8bb15d50db87623576e23a2bd9cdcef697b17b39dc562adc5753f45f53f20ed3fb1797f681b82ec2eb3d2dd7ac9fb3eec5edfb735d82c99d34ec46d8b68dd7afac6d83a7df33f94eccfb4bf9cd17f9aec2e95da0edd367bd3efa7f697f11b54ea4ee8fb2bf3de9f6d23286ddb6abb (by decide +kernel))
    (s 135 (k 7 12 0x2b7a9fd91facf4dfeb18d3f1db9ddd2f66bf25d9aca1b76ecd7e776b5d7aed2ee77a73ba2da06ecbb1dfa9fc175ebb1db3ddcc74e727fdfba69f7ac73f8edceee0bb2bb9bdb876bbf59d91fa06cfbb3bd9de96ecf71ef69764fb8cebb7ecbee1a2b6a1b9debb7657f31d9dd96ecf7216d3b715d35ecde2bdb2763b27f657416cfbac597f517e6f2a7e2b16ee5b66fd9aec8e9ded768ed98e9bec77e474ee4fd9ced93aa5a3bf15b7ad9f75233b7d53ef5d70fc56d436abb (by decide +kernel))
    (s 85 (k 8 12 0x2dea0f5d36918d7ab1d41d9bee5bac191baf5f1efac6cf7b17f5fd91ee57b05d96fc5fcf7b2bb62ecae0bdce76a751eb9dcc76a7ea1d98c63f70ecaef4772dd3efbd61efa575d3e73b8bd81ecbf67dd3dead74fb617b3ee89ee2fb2b9076bf98ba2383f66fbb7da476ebea9f4ae8f6cfba63fa1ec5fce7695d3efa468efcaf4d366fb5fdbd75273a744f693d31da875eb5bee23b6ff96e9f7deb66ee2f6e1d8aca99eba7bf54ead6d7f67ee5765fb1bd9f74e72fea9ea0ee23b1dd9cec77ea763dd96fc5edeb683da8ed4f6737159eb6a1bb9d9ef49ba9d8fb699d54e976cfbe3dd40d9aed03abfb2ddc5f41fb2b98ba8df8bd9aed27667b (by decide +kernel))
    (k 8 13 0x6fd46fc5f64b0dee5bb65f91d67d8bd93ed27ab5f8bfa7f527f23b33eb667ad53b35dcb766b59ea4ec467ad17d9cdc5f65b7318bf6edd92d9eedd3b65f80cb3d8bd9f86f6b5db3faff56b23659d93ee776b3d85fc2f4f7637f42ea863ef9efcbfb17f59d0bbb7dc7753f12fe2fa9fa7769fd59d0bb27da9f4f7b0b8bf709d9ddc5f6a3e7bf59ece685ddff677637b3ded1e85ce9d7ed3bb43ea7ed83ae9fa1d17b27dd1f62f3a75b3ab3b11fc2eedf673b9bdcd76634c75fb723d52ea9e8bdc2e9cdad75072fe37fce754f787b60ecd7debf15d50d99ee0bb3bd46dcd7677407d6b63dd35e9ced63701d76cbfba2da8765721eb7fa7f56bec189f6a1d85f9cf4f76a7b5fd37b40dac757fa93b42cb3d8cfb2674dc776435876b768dd58d45b40eafe4adbd6d7fb19d5ffc56ddb69db (by decide +kernel)))))
    (s 133 (s 153 (k 7 12 0x86ec67dc348f61bf378a7a73d41daaee2ba67d29fc5f507673b55fb2765b48e86dc97557efdf9cec36f13723d55ea66e1ba83d55db26d83ab5a2375db2adac7683ab1f91da966cdcef4e7447697b39b5ada0f50b22f4e7b17b41fd2ee83b15b58d9cf56b306d036f5b (by decide +kernel))
    (k 8 12 0x115d40eaae80dcdf6c32ae6cecdfec348648da77693b37b39ecee55dcdf60be87b7edc76e6fb49a23f25d9dfbf6dc36abd9dfd2766f68fd9dd67f8fcb3a4b737d9de9ce55dcd6e2fa73f55fc5f66f72db11eb27557586e87a8bf9bdc8f567b25ba9dce6e2fb43adff37f9beb26e5fa9d963eddb40e99e41fc5f62fa23b9dc6bb55dc56deb6c9d8afc1766f247697f21b6ceac7543e87b9cdc76d03ae1f80d8f7697e6bd40cb1f42da97557aa599371df55ea87557316d672cf513b3bd15daaed93759b8eea77d93b61b9bd1dda9dd2ee736b3d86eac6d63b37f9bec3664da86d3baddba7ea0751714fd3fb17903a27b60cb1907725d4ae8f6cd773bb55dc56deb757b (by decide +kernel)))
    (s 145 (k 8 12 0x3874abb5bf2ffd9e96ed6fe2f6f5ba7fa2f543a47d80cf5b41da7f4d7747d92ea0e99dd16e77733d1beac74af1e7d17e37f99dd2f5dbf65d7afba6a2dd5ee77739b52ec47e2fb4ba671ae84ec07613f4bb3eeccecbf74fb45e97fc6fa6bb3eea2fe676a5d8eebb6eaf657d2ffc3ee776a9b31e97f4cf1afdebf09a2f69f907af5f58ebd7d2719f57f75bf31dbd76b7a37f9ddc5ee4ba5f8cfef5f4fdccecd7a5fd31dcd75ebf49d80d3bf84da7ee1f673b54ece6abf92e74ea1686fa1ed6fb65d27c9f8df16ee4bb45f44f92f51768fb92ec3e39f8df69f43f4e7745b37e92e45da76e976c5d4eeaa751ba8ff9cdd5ec6f70fd86fa2fd0f72bb54ec3fdd3f49d92c37d35da3753f1be2ddd2edfbb39d74d96f53fe8bd2dc6fba5da76d53b59daefba74e376db92d0db80ecdee776b3b (by decide +kernel))
    (k 6 10 0x63d4ee9eee97b1df82d53b8eecdfcd3ee1d8ecedb4eec3febf68fdb7fc3e97dbb753bef5d82ea16d1f777b25dc3f5d320f5eb70df47c87b8aed5696d0df88e96e74fcded3baeda1f73bb (by decide +kernel)))))))
    (s 128 (s 165 (k 8 12 0x81d39c83f39eacfd376fdd47c65b59eacf4e76c1d59c4fb48dc4f507e39d59dcef53f713d59c6f8bf67bb9bfbd7707a27f9ddcef5b3aabf2fdad75eb4e756bf19a77683b89db6766faab9eb68fb9debd64dd9b75eba8fb5afc7ee2f729d6acb3f9ffb57567e8fa3f713d87ecbe59dddedabab3f9cec27e3f757b4fecfe47fa0751f26ed0ba91d84fa3ee33ae1a3fad9a1373b8e76b3b8cec4f4cbeb1d40d93ee33a91da9dc9763360ece7683b9bda1ed87a81d5afb86dc3b37d89da476131bfe3f713d5aeb86e2365bb82eb166eec4e59da16d63ab3907b37fc6eca6d6b683d9bfc3edeb6a7b (by decide +kernel))
    (s 135 (k 7 11 0xb1d5aca7d61dd0f5573d6d63b09b59ec7fd6ff67d2dfa0753332ed4f73bd96ec967adcdee23b1fa43b1fa776d5f8fec5e53d1bb70eb875eb556d0fa83f4fdcb76b34f69ddcdef036f5da1c9b96732eb7d9ced0fab3f58cd5d40cb3d4dd37d41d9ced6f6a7d62f91f66fea79636e1b5beac640d37f7ada975c346fdab3574f3e81d56c8dbc9dab75aba83f46cb1baedc26d0b73fd65fddfdc3aa5a5feb5d39faae52fcf6e7768dd94f9968fecdfecff3d8e76aba136a9b (by decide +kernel))
    (s 159 (k 8 12 0x7aec4e89ebd761344e5adb769bdca750fe8fd9bdc8ed5748f65b3866acababbb09a3faadf6acb3b84ebd684eab6d4f737bb6ea1fe6bad5923729d39fad7deb711d55ce1b84c49b91ead655d29d9bcf5b94ecde84d8ceecf719d8cee6fdebb13907723a47b19a13f1fd86d13b9bdacee6faabf7acc1b39eaa682ea9689db867acb5ba8da175bbeddd42fce691dca7ce7addf40ea9ed6ba83b9bdd5754bf19a57b29d8fdc8ed03b67d8fdb666eea16e6f709b5bdca761b2d7d4fb29f6ed9cf65bf29d6edc6641daa754bea5d86fca696ddb7653b2db8cda9f553a578f3ab3f58c99b36c6fb86eca641db76f0f741d65fc5fd5773bb (by decide +kernel))
    (k 7 10 0x4df6efb0dd32d37f9ddaa6d03ab7d6efbd6e0bae1b42dc8697ee0758bb59faedcded6faa5f6eda17d1baddf32d23d42ecded1f6a9b84dd375b3b5dbacfcdfe6fb219c3b09907719b9bebd670d4ff8beceed67a83f91d1fa3faf5f84d37b43dad6e736abd8bfacf66f673d47fcdfcfba8f953b59a0b717b53cc3b4fec5e47fc47567737f70dcbf633f239b3addd42dcdee1371bb (by decide +kernel)))))
    (s 122 (s 165 (k 8 11 0xd7b41f8bfc27627713d43ec5e4eddbed4fab3a4bb2f9bb71fdabecbfdbb6a7d58ec5ed9368fb89eaaeec3725d6ced47e5b717f89fc9765b547e1349765b506e3f753b4aec76b8cb5f9cfa9f567ab7b96d9cf63f26fcd3ab3b5bfb7756f1afe5b29ee7f665d5acd9f59fa1fd93ab3f5bdc7f54f72fb9eec9697cb1f39ea6f5036b7b89eaaee9fb2ff92cb5b8bdca6c9fa87a2f30750fe99d5bddc76b72c7d3b717d60cc5d64f91f687e7d9bb6b7b39da6ed6fa5bf58eade55fd0f56b6d9b58e9a7563ec188f715d74e8ffe87a47b39dadecfbab5f50c87b40da0ed83b17da1dad767fe47f9fea1ed0768fb8eeb0f507a99a73f1fd94da06e5b685d87eceec83e8f98745ed4f737b (by decide +kernel))
    (s 135 (k 7 10 0x53ea1f6df6ab94fb59d92d2da6769bda1dcded87b3dd91fadfd63206d87ab1967276d0b6b1d61cb7d4dfd0fd93b37b40d9e7587f37d4dcb1b59c9db2fecde8beb2ed57715b53ec7e99ed4e33fa9fe2f276e87aabb53eb2e74ec96a9dd076b31f696d33b5ae91fd6f50ed93b0996bea7d8bea0ed6f711da1ce9907eb1b40d95f48f29e65fb0ee6f673b (by decide +kernel))
    (s 159 (s 155 (k 7 11 0x44f6dff39f5afa17563ea1b43ec47647b55b39da1750fe7394f709d84ec56eb7b39b6eeb2639fce6b7d9ef4db26642da6ed6f6a7d58fa174e7ea7a572ded4fab7f6ed9f74fba6990366596fe99d60da86e73a87fa4ea07673713b27fc37493ab7a3b739d96d9ced6b75db58ea874e3aa1d6ec6fb4ddaded07b29d1ee9bee736b5b6cd9cf62b447dbbec3b (by decide +kernel))
    (k 7 11 0x86ed575bb71dd94f9cf61b6b5ac3b299bb741b95ed07e1bf3bd94dcb6e3bb0da53e73d5add07e2bb41f94fb76e83b0dfb3eb2fe874a6e5b66fb86e9cf673437e1bb39d8edca6d67acba9f4a763f6b5ba0dc7f53bf3dd42fca6dbb739da0d0df6eedbe39ead7e73729b96de1ee1bb398e72d7eafb29db3dcbf51f6ddb43fb2761bec9d6ec67ba9ed07657b39b86dca696da9eebf6c3d65ec37e5328762b437c9fea1d42dd5ed0f711da7fa0fe1be83d35eaceeafb43f35e95fd034aed2bb1fb4ddca6d6f723b (by decide +kernel)))
    (s 153 (k 7 12 0x32f647e87f9ce99f6cfeb3abf72dd89fa0ed4f649daae9f6bbd39b5afa9f50bf43d8adac6e73ac1b41ea3eb7fa1e9cead6e83b15f8eece6d836d9b8aeb77d97a7fd52e95ecffaa5d2bdce6d1f6abb61dd2763bb41bbbeaafe7374dd92fbf7593ae9b9cd1dbacdba762bf39dacfc76d0f1f6d3fac3d60d59d92dce76c35376b371db2bdd0eea3b59da4dcb6ebb737b89ecde58eb2642dcdf543e8fd61eb2665daaee2b717b (by decide +kernel))
    (k 8 12 0xfbb37f3eec5e42dc7f693b37b47eb0e40c87f97eb7653dca7533e81f5bdd9f65ff37adf741da4d5db42dcb6e9fb43907ec9f37eb2fe83f2d95773dd6efc8e95fb7755748ea7dcbed2ba8ff6ecc3f43d29d4dfadecbfaa19372dfcfb71dda4fca696db2f53730e45eb2754359fd376b7ba1dcdee2b6c3da1cb7d3edadf69f2d750f723db7fd96aeda1f457e87d31d97e6cda3f557ec3bacdda753f2df4fb759d96dcf6d6faa19934b766f4f6e3f75fd86ed3febfb1fba0dd7f63ff2db4eea3e91dadf543eb590ff4f9874dee5f739b (by decide +kernel))))))
    (s 126 (s 155 (k 8 12 0x4d7557b35f8ddc8e65ec17e23376d5bb4d8d3b2f963b4db9edd6f67ff39b8fdce7553f1bd34ed2fe77759b64f9cf5b3ea9a6b725b55eb27e1fa89a7b43f70371bdacfcb6d67b59da5dceee4b6e1b55ea3fe0baab9076d9f64ea47d0f32ee93b5df43ea6ea5dd77693f39a7f71fbacea768dfb2fe97b1fb6cd25b8edd4759337659edfe9dfa7755717ec6f63dd6cd2df8fd51f32ea7655c5fb41ead7d832ce9dd93ed03a39d6cdc5e43d2df6cec76edf749d8fd49d56db6691eb2762fe7da3f751b9fdd875b3b59b96fd26aced2fe5bf51b6ced2765b6abd88d97ee67713b (by decide +kernel))
    (k 7 13 0x13bb0dac3b0da7feddb6aec369ffd2f63f6b5b87cd5d97fc174ffaddb9fdc3ebbdc27637a73d6afd9ee9771fd86d1ba5f687d44fc366ed0dd64db2f5abad5da5dc7eea36d5d8ffc3619dcb75abed5da5fc7ecabae1a1b73bb9fda17613a9b98742772f71bb6ad0fb53dc9754fad5f97ec6ee3f71fd8edaded37aabd61dcef67b6e1d86da6f503acbf55fb0ed97ae1b92daaf6dbb39f62d3fba8ec16d93b39d55fcb6cd7a5ff55fb66e97713ba8ecee84e9b7e3b42756b753d64dd2ee3f717b (by decide +kernel)))
    (k 8 11 0x135d65ea9eabfcdedb3aa79974dfe37723d99d9c751fe9b937aa786775bd8fc8ff4dc6fd53dd46e7f77dd45d37f95ea3f6472ae9bdccedb3b37d6cfd46e7f759b56e9f69bfccf6ffb57a6f751f8cdcaf507b57a9bb49b56c7da6f735b58ecaf6b3b37f8ddd26d63ab79436a5d52e9b7e6feb3b65de1f6f7aa1963e69b5bec66e3f73db84da6f69f2dfe2f1bf4fbaa5b47f9cf49be7d94be83b9bdccf62ba89d8dddf7e6f69bda1f9cf66f70fb65dcff667e5fd43d37b9bed2ed67ab795373ddb0d2bd48ea1e9bdd26e2b6a1b9eecdfd53f37da5dd2f653f37a1f6b7d39ea9ebddb0f56f1cfd53246e7f71fb8ed93f54f4269bfb5761b547597f59da8cd9b52eca7e93737b99dc7f6934375b3f1faa3717d8ae94642d61d43facee6f687d53da86e7f713b (by decide +kernel)))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H2 :=
  Colour216.excluded
