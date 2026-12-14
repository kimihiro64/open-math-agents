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

def initR : Nat := 0x40000100000200000000000000000000
def initB : Nat := 0x209268248208000000000000000000000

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
    (h114 : c 114 = false)
    (h126 : c 126 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 81 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl
    · exact h104
    · exact h81
    · exact h126
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 120 ∨ i.val = 114 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h114

-- 34522 leaves in 275 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 119 (s 141 (s 107 (s 91 (s 103 (k 6 8 0x97eb5766bb1fb54ea3634ea17d13356e5b689d42e96fe6f1a6e2ba81b88dad6cd3a7bf1be9cfcbfe7bd89d9f6cbfb37f8fe9cfcbff5bb3dec4ed1372fd27d83d88fcfecd76abb (by decide +kernel))
    (s 118 (k 6 9 0x10ba95f6cea86e23b19f36fcfed0ba9f8e721769beab8f76f3da7fc668fd11d8ed2db36dcc6cd7a65d90f9975ab536e2fb1f95772db3bea16a0ecc650d9af6b7446df7711d55fc4762f73fa1f689b7decbf633715b (by decide +kernel))
    (k 8 11 0xb5d44fb0754f28763f29e44db075b3ea7943b35f6cfa26e8368db6ceb175836c5d44dd0754f4c7657689f9ada66d8ba6da6fb41d9bc73fb7d997603a73b54da26e3b699d50ea26e67f2dd40ca7b6dda9f58ba8990bb15a9be63b4aeb17cefa6bf8fc89b55dcbed4faa1fa6fd6f62b40655dc76cd7b63f9beccee03227e97a89d50fa16e93ec5ba4ecb65afc3e53dc5edab685d96d8fd9bfc56cd3b17d9bfc57d136c5ba4ecdf5f7456cd3a77d44db16db34df65f4566cc2fbaddd4f65f3ef533217cd3a77d44da66b7db16d07a8dd55db66d57afba2b66bb32ecbe9bfc3e8fdb07507a89b44ea8696dd3769ba5bb41d19badec3ed4f711b (by decide +kernel))))
    (s 92 (k 6 9 0x4776234df513f11f80fb6655daaf533733d97ebce4bda668ee90fe1fa6bb88fa5769bb17b96dc7e55dbb6d33ab592fa99f79dc3f4f3f17f3dda5f65bf11a9bb2fa5fb51b8fda7ee23b2dd35fbb6e5bb11a5bb35da8dc3e8fda26d576d5b (by decide +kernel))
    (s 90 (k 7 10 0x25f51bb01f8fc89f55da2762bf11f55fa369eea9fd13b11f8ada06db76a7d39ecf7e6b4b7e8368df55e976a8eb6ecd3f1db4fec5764f4dfd13a69f55d97ee6faa9f8afa3e93e97fcd3eabb8aea06d17711b67da2f59fe89da4fccf623b15b6ddc7f5e774bd97fc7fe23a8bb67da06e3fa79d88dc57507715d8fc77b4fd9af4fba8999fa89f9adc46e6ba97a5b689da4fc7ed576d5b (by decide +kernel))
    (k 8 12 0x101d46c83f88fc07543257d43aa7a836d9d50fcd6d33711d4bfb3ed33b2df80ec5688db6ed03b4192fb2df6dd35b88d35d46c819b725f59f65bd67fa5fd3f72fb88e9ffe93b15f50dc0761f717b6ada875e7f11d50d17b53cd5f67ec47623ad5b76cfbb4fdb6f65fecfd93d17b7dea8639fc46e1facfd6dc97b54da174e71efd9fad5d97da5ee1f29ed33689d44edae2edb3e4aeb3fdb7749d8fc69d44fc7f4bb759b4beb6edab72fd67cf399fa5db6dc99b34ea0fd3ff27d54d4dd8bfa7e34da6679d987513f1f9ab72dd54ea3fe13b1f91377dba1ed0696c8bb67dc46de7b3f9f743e44fa6688fa8752faa9b2fed6fe3ba6bb67c89ba5ebce4cdcb6e3f3b6d576c5b (by decide +kernel)))))
    (s 91 (s 92 (s 110 (k 5 7 0x47f563a99d97d96688dc2763fef9b44ec7f623e99b87dc475b344f63fef9b58cf3b (by decide +kernel))
    (k 8 12 0x1dba85d79d9af6ab45ed7b357533abdf99dc475b3693d42e966eabf33d4cc85f35dc06e2fb11a23af9b4cc6bdaafcc65edc56d7f699d8feb56d0babdb8cec7fcfba7dda6dcb6e9bb19f8fed37cb74b6cd76edb3ee9cf65b47edf3b1ff96f9a6d33a6390b689b88e9afd13217d6366bd5efb574fb6f9d8ffa47e0344f5e7685b49da5ed27b2dd3efc7765be89b35dc7f5f3eeda3bb2df76f9f6d23b019ab65fb8fec7f5ab6bd9e7a93a03b1da9bef58d779fb39da2752736766371fab7e93d8fc5ff95dcb763faf3b9eed1680dc0761f66bbb1d9f7513f2dd76fb6635da4765be93b44ec3fe3f713b55dd175e7b33b88ed174f3f11f8adc4763f689b3dea266afa67603f11f42d97fe2bb13b49dc7f623a85b58dc576bff31fa2ecbee63b4df98e9f7e8b71fba6ecbfe5b66bd3cfaf6ddb6fbb (by decide +kernel)))
    (s 122 (k 8 13 0x155d4cec56d8b2f752fa83f58fd36d13b21933f1ff42ea6751b6d9b9add6f663e89933a89aabb37f49ecfed2f701b49e9cfd1ba89b6cdc76de76b1d25ea0fd13715da5ed3fd0369194f6dbb8fea27d27267d83ac5f49d2fd60c89b46c7db95ec3ea5fa67513f1fb60ea9f5272a6e03723d54ead6e2b669b8eea27d6be8597b24f5bbe69a3b1af53f699b44ea5f52722680da36ce7689d44e8f6e7bb23f4ceb16d33b23d34da4ee3bb3dd80d1fa2b1a6e03a8db44dd8ee272aee1faa7f80d3dd87fc7eeb3f15d44fc57583749b53ecf7657e9fa3f709b40dc46d2ba8da6fb01f42eb16e93669f96ec77e23aab90bb1dd49da5eeb773da23b1fb46ec06d136a7d97ec7ed536d5b (by decide +kernel))
    (s 132 (k 6 8 0x4dea5fd9fb35d4dec46e7b691d7cfc7ee976c5da5ca992f47f5236abb8becc769bb1fb62ee0699dbe6d9fad9a6b6b5d5aea06d1b4af6a743fd3f47ee23733d49ead768b4cee6f70fa3b673b (by decide +kernel))
    (s 137 (s 77 (k 5 7 0x12dda6faf695fd2762bf1db8feb3ea9fc7f61fea7daeda5e79d9cee97b0fd39fb3f62352ee2b58ee3baf3a9b681b (by decide +kernel))
    (s 72 (k 7 13 0x56f50b56f5536f3da5ee1ec6f6d9d62c67b8fea27d8b43ed9faedf7cc85d62cf3b8ae9e7d9f356d27b1f9576cfd49eaaec5f779b6aed2ec0fc7758bea7a3f43ed0baf3d32dc66e33a93f8fc3bb99ec7e7dda4f63f2aee3fb159e7aa9b67eaffd071cee1fad5b44ebeed27b1f87767dd49fc7e55d916d7ba89d9adcbe76fbef62bea9a3b6d9d5ed1f9f362fbb1db176f3f5ff96fbce8fea375333cee6b6a9da4d5fda4cd5d54dcb6e3b721b (by decide +kernel))
    (k 8 14 0x23fac5d67d5bd9ed11b33eb66e1fb1fb35dbcf6b713f52770fd8fd8eee6baf3f41cabba4ec7eaffb3e96ec77d8bb1f9e771fd87daaed13aed96ba85f76c5db42eb17e2b22766b699b49ea36d63b1fdafdb3e6adc7f4ef3667cec56d03637d87cabbb1d8bee1fb11933ecfaa7f15d62ecd616dd7ed53b45f62cf3b95ec3e28fd7fd9f356ddbb2df8fcabb62ea168fed2ed1bad9f42c9595371dd6cd1fa2b763b54ebcf70f0dede7addf33dbb766747e87de3ec8b667d58ea4eb8dbe7633b2df76dd7f6b7f11b95dd3f65beedf54ea2634cb19dbec5ab773fd49dd3f65becfb96ec7ede775bd98d33a67afbb62ecb6e3b74db76ec47e57f2ddaffb1676ea4ee67476e23a6bfadfa4e58d1f9e7721b (by decide +kernel))))
    (k 8 13 0x29f513247e9babda57645d44cf9f48fc7f657753f67ea47e1f48ed7ba8dd53ee062adcd6d1ba45d5edc96c9fb0f94fb5db42dbcece76ddd4bcf3f7cec3fcdf23641c83da6da9ee3fab1b87ea5f5e7689b40dc3f52faa9a5b6cfd5ecd5b49eaaede7b37f54ec565fda27543f0fb8aeaffe1f356c8faabb33ea0e5eebeeaed987db3abda2b637bb1db175534b7d8bb49b8aeb66d9fb59f54d2df37ed26dab6d9d8ac81ba7dbb759f4b7d2bf15d34fa6662da4f603ea9d6cda36d43a93ae345762f6cf9ab6cfd96fb66adeb3e49d63b55d97ed2fa97d25da0fd7f3674fbe8999f72dd1dea26d2feab957b2dd9bca1bbadaf757ba6998b6bfb6aea6758b721b49db1754f673b50ed2762b749d3cc69d44da5ed2bb01d4bda8762b681b6cea27d33acfb5aea9ecd3a97f87c45d1ffdbfd7ff0faa76bddacfc86b3d23b35d9ced3771db (by decide +kernel))))))
    (s 103 (s 77 (k 7 10 0x48f55baddb97ec8e80c8dd4cd1db5fdc9764fe91f4eeba757be37b8edaffe2f723d58cdd8d7b1dd98d9bf53b67397f6a7b91ea2684cb1d8edc8f57bef3f79ec4ed63b09b96ec76ea3669d4aea465edcb763becbb44cf9b80ea07597eeddc7fcc763f4ded7b673b79ea3ee4b697b (by decide +kernel))
    (s 72 (k 8 11 0x283a9dd9afaffd33749d5ffb56d57af39b3af3a6b6c1d55faf757f717b92ddc765ba69b9aeb67d3ba93bb1fafee87b63f5ffaf6df36abd62cd5d65fc8fe2baf9b5fda2ed57aa7d93cf3b96ea5f5e7735b53e97e97daf754fb41d93db67d7b2fedf3713b6eeafe7cfb2f5b3a8df5ecbfb9adc26d7ba73d5efbb76efe93f5ecf9a5b697b46e9bf68767d957709d9ac69d62fd06e2bb37b4aea7639ea77d1b6cbb45eaa7e4fa9db6cdbe753bb25b5edcdf5f3f37db7da5e53ea2fd53749d80c95da4ecd6eb7ef9b93dcb6d7f71db (by decide +kernel))
    (k 7 10 0x27f56bb1995b707a23b1f92f71dda6d1fa5bb1df83dd46d0baa9953a39f5afac6d63b1daa36bfd42c5bd5fc67b93fc7760f68bb56ea7e8fec9fd2fb4bb5adbcf6a32fedbb3e6e63b51f8bc85d6ccb5d40dcdf57b735b4fe97fe23737d5fd25d4eecd6d5b735d8fd4bfb1e94fe6f69fb7cdc9f51ba97a03aabb80eaa64bcb5b9bdc76ce7709b (by decide +kernel))))
    (s 95 (s 121 (k 7 11 0x2cfb49faae88f4d7ef5fb3dcc64cda4f50b5be5eea6f57ba73b3ddc5f4e7e93b53dcceeb3b3da6fb1db8eec4689c7db88eb565ec65d89c7bf88ea17cbf699b7adaf7667b37f8efc8ed4fa93b48db16eabb67d9edd9f67b266d7b31766ff11b9bed2639f9cf553697a47b3f923717d35fbee4ddc76e9ba7bf4bcbdf84dc775332f69bec46ecfe6bd8ed19d5edd46d73701b (by decide +kernel))
    (s 94 (k 7 11 0x24fb27d55da4754fa6ff4ddcdf603eb9b91dc77603f33973b15b97dc976b7a95b48f9cf4f748fd376d9f97ea4fe4fb1da47715b7cdc8f50ba7bf87d01faaebe68adae6cd7aa78dff23f4ddc46d2fb27d4beccfe93b15b39dbd6e67b45d8ed15ba5ebe762b763b80ec56a7dc075f349ed736f5d91fb176031afe97eabd49c4ff8add8eeb7b15a9f701d9aea4e8adc9ed23755d50c7ff8af9af5f7407d4fb01d8ec7fb8ad9eed37717b (by decide +kernel))
    (k 7 11 0x9fd99ec9f52772ff4fec069bec9e8ed94691dd36e4fb33da7ea5fe03b27b49dcbee67b3d98bb21b42ea5e90fc06debe4bd37ea6ed4ff27a5b723b4cda4f66fe6bd4ffa4f523715f7aec8f65f246e03727b55dc0762b29f603516d4fab9f4ccc5d55ecdf4f7701ba5db1760326e4fc97b7add8f693f35f8afc76e03b01d4cdc075232aed3f49ee2f693d88c7df8be8df6df49ed23f6fd4fdb66d27b2bf8eec5fd3ba93f93da47d5771dd88ec9ecd7f17d49da7ee2b6f9b (by decide +kernel))))
    (s 101 (k 8 12 0x46752feb9f6ccedd4bfc7ee0faf9d84d2dd8eda5ee3bad5f48ebb6e4f727d5eebb7d73e97b96fc664fdd4ee67b0ff99e9cee6fb2dd8edaaf66b6f5b49eaafd27abdb48db6ed7baa1d55faf693daaf5abf59d5edbd6d2fa93f7dea5e4fda7f5dbe9392febdb80ebb64bfbb760fef9d76c97b2fdd8e2fec9ed576b9b4dd23b47eac7e9fa6fb48ea5e93faaedaba9df47eac6debf41dadec8ee4f76fb92ec9fe03e97f8ee92fddbb27b47dac751fe63b80ea5fd2fa5fb4bed3ecdf6f5d93cb1d2ffe0ed3f66bb99cedd4bfc775dbf5bfa9c5fb3be93fd73b0992f6bdd7afe7ece769fd5eebb64bdd3eeb7b2594349ed27717b (by decide +kernel))
    (k 7 11 0x58ec3fe23f3df80c93a674f75b340649d338e772fd4cfa6764774dd34eac68edccfd436f3d96c93f4ce9fed57723da6ca9d3fe97fe5769f917b3db88dcc7527b49b91d15f99d1db5adcdf6471ff647b33b39daf6deb6edd99c93d76fa7f527356e4fb0f9336c5b3bea874efe97a67677d50fa4ed7b691b (by decide +kernel)))))))
    (s 135 (s 101 (k 8 11 0x8bea37e2fab59ab6bdd55cdb8cfb27f61daf7557447e0367fb6dec1762bb17b8aebe6d73e9fb8eec167ccb9f7ad77d6ad5ff8fdae74dbaf5b6afc06d57689b46ec77d57b27f8aec5ee23711d8ecdbb46ecd7cffa6791b2e762be9fb88ddbf6475174c348e99d9e753ff15b8bdcdf58727e8fd15a3b6bdb91ece7e3b2f753feab9eb6bdd8aec8e93dce7673b15b8bdb0edab69db5eeaaf62bf27b61fc8f64fe59d61fb0f62bef988f717b4deb6fe2babdfa3fb0ed37a51d7cd15987717b33da3ee6fb07d30c6ff8aec8f4cf7078f36b9b93ec8fcd7b33907b15b8bdbd6d3f67dd8aeaae5cda775ab3d7cdfaab97365fb91e98f50323e6dda6ecef6b1b (by decide +kernel))
    (s 109 (s 63 (k 7 12 0x22bb3fd88f9974a3e699436c5b3cea7662faf6d8ba5fd93cabfa9dc0757be83d3bfaafd2fabdb62d9ced83abd8d3abd8bf2afd0baf9f5ec9db62dc0643dc26d3ba87d5add17503e8fa2bae9aa7b09b4edaf6d376d5d4cc81d4eea66c8bad5f4ed17b50ea1ed83715d40fad6daf727d80c99d8adb575536b1a23eb1d42da3762bb17f47f9e6d7b6c3b (by decide +kernel))
    (s 153 (k 8 13 0x13bb17d6bfc2662db5f58bac3b3cfc2603fa16dabab7f61eb06dabac19136d5d39fadfd53a73f84e9a7d1f6d5a57af9fa4da1ed33316d2fa77903e8f9636f9d7dcad983b17fa4da3e40eac63bda76d436d7d6acc1953aa9d3cdd27633286d87687d54fbb7e6f1cfe0baed8d3aa1b43fa7e47dd87663ea9f6adb16df3ad7d5ada375afec1f8eeb5e5adb0e30da164edcb6d87b45f34ea1e8eecdece7e79d9cfb56e13a8fb62da6f5636c1d46fc5fcf3a91f50ea6ecef68dd3cd45f76cc1937a59d3bd90ee8bb1df3bfa6e17da1ed3b6bdb (by decide +kernel))
    (s 163 (k 7 10 0x13bb61d8efc775f3426d8b6b5d4efb07613a6db43fb0764fe77b62dcb6d0fac3f44ebe643fc1f63bef9a13687d47cc3b62da86d87a6dd43fa4662d9b762ba8fb46ea3fcef18ed3b6bdb5eec7661c81d55d49f44da17537a8397b69f8c7ab597b1ded3b677d5ecb1b21db0f513a3bf3ccf9d39fa0ed8b709d41fc5753769df8ee967e13316d7b6b1d62cbd96f6bdd4efa7758b35757b691b93fc1758baabb2ceb17d632f6e3b6f9d80cbdd58dc26cef62fb (by decide +kernel))
    (k 8 13 0x13fac5f60ecb757b4e7d8b753d6bfc47d136b19ab6c3d60faf688ec065bfad644daf75872c6d03753d62fa1fe3bf15d95fa1fd2f317daf6abb50ead763b1e755bec3b88d98f50b71dd41fa6e5eda1fcfba87f4fdb0756b49f56b5c6d0feb1d8bdc9f63ba87b4dcbdb3bda76d8bb01d5bfad644fa6f563681b48ea8757ba79f56dc77d8be4bd88fa26d0f6add44d11f3cea86d0fec5f6bdaaed8bac5d48d1db50ea8756f6a1d55db17d6ba87f3bd11f44db5edab6add60cf9d8acb5b4deaf6d0ff09d5aec76d0febdd4ddb0756b1f6d631ded3b711d95fc765bfaf650eb575aff019db457657ed7f8ecb7b6aecc7cefb1db5adc46d13687d88fc7750ff11f5ada6f63bb15f3bdaf6d3b69dd4dfac6c5f75bb (by decide +kernel)))))
    (s 97 (s 125 (k 8 14 0x283b1d96fb15f8bdc9f5abb2df60dcfe80ec7764ff3590b45f54371dd3ee88ea5edd643dcc6e23715b4edc9f62bec5b5eece7543715f42cb9d55cb785f6b1ba3db174cfeedda4da87d33ad7a57ab7b2fed8fe6bf17b88dcff623b01b62d2db35dac757be8ff8aecc75e7715d76fcd6ed7b3ffb2edae95d3ffbbdcf7563b31b98edaed63b31fa5dd1ee23739d93d31a3b687b35eb166afa1f5833b7d0bab1b5cdadee3f717d8bea1ed73b31fa3fa1fdaf58f66bf15f8bdcc75574f762bf4b8e7747f43fc7ec9b73fd76fbb766b21fe3f6d7d9aec5edafb1788b671a8fb31a7fb15b43dc46cd3665d46c7390ff1790b67fb (by decide +kernel))
    (s 149 (s 139 (k 7 12 0xabd88fccf53b6a796fb09d88dcf7d0bab794fab7943733b7cdc1766b3d6a4ecd7d7b6b1d4ee9aed3fb27a9f1feea7f35a2369dd88faf65fd9f750fe6b90fa7fb55dc47693a9df9adce76676f5d4ec6bb88ed2f56f446b2dd7e3de9e753b735b53da86e2b6c5d46eadfd7f31753b0fecd7781da2eac6d4f723b (by decide +kernel))
    (s 145 (k 6 10 0x283a6df55eb16d1fa87a0f6d5d80c3ff5bf9aee7bab9d45fadee3f66fd39d2dd17d79b38c73da2eae683e9eed371bed43b1f8f7f5fb5edaff573f5fd6ada66f0fb1f8f7eadd8ffa6ed0f6a7b (by decide +kernel))
    (s 136 (k 7 11 0x297ac5d6bdae763f2ded0bb8f93bb4fb46e9e64dda774f773dd4efa6eb0d49f9fd1fb3dea6e37e9e65cd9fed0f73fdbaed3fedf6abdb7f9ffe87e9ddbaea7ed0f5bfe9f727b5cedd7ddbec59af6d5d5efae760b66ff9fed2768763ed0f6a7bb5da8762bf09d8fd9eea7ea6eccfa8faf3b15f3fda3f4ff3e7e032e766b456edf735dbaed27df3add9834d6d0f71fb93daaf58bed7b4cebd761347ed6f753b (by decide +kernel))
    (k 8 12 0x4976732a683f9c74ffa87b43e8fee7f661d5bcabd5ed27ba4f9e768babd8f3f45d5ee9a6d43749b8add276a7b27ba9ed16e0f735b3cec7fd63a87f4cc85b55ed8fd63aa790f75fd43fc7f55769db50dd8f543ebdd3fdce758b6bdd6afe3fd4f741b1fea3fe4fed7903a87b42ebb754366bb76ec9fd7be7fb96ec9f57b6dd8cfb63f5bfa0758b207563687b50dccee6baa1f84cd7f76edd7e5b4d693dc7eea76f9b54ebb7dabb6bb6bed27ec7b07a93eedb58d4fd55d6bb9adc7f4dfa69d3cda9fd632e6cf7aa7f6add7ee93b27ad7ac5b9aeac6e67b07fa4fbb6ea7705b (by decide +kernel)))))
    (s 165 (k 8 12 0x1bbb25f9fec97e4f5cee23a23f88ed1fd63727d93ecc6d8b6ed8d76bdda3fac7e63ac5b93ed07e6b507583725d8fd3fb76da7768fea1f93eaf6d6fb53d43dd1fe3f6f9b8fec7f57371fd6bfaaee0b713b80ebb646c9dd50dbb76032f751b661d4efa86f27749da3d41aebaa1d60dc5ee93b05b8adcd74d7f059bb727d82fcc6d3bb27da9fc7ed7b3765be96fd8ba81d58da1ed1fb13db2fd1fe6b21ed3b6a1b7cdccee6bb43d92d41ba2ece6e83b01acf26f62f66dd4dea1fc3778ffa3da8750ff33b4de99f53be8dd6adae62dda9ed7b687d5bc6df4dfb1756fe6bbb7fd074d7e87d5eea77d3778fba3db574dfa71b93c5bf98ed0ea2e9eed3763ed4f711b62eadf4d776ff8becced73a99f88fa774d7e9ba2f6a7b7adcc762714f71fa8dd50d8bb4ddd1ed7bad5d4cdaf753351ed4f705d4ccc5d45dadee3f723b (by decide +kernel))
    (s 181 (k 8 14 0x1e74ffa6fb53fa1756f715d8ffa163cfb7643da1f5733e75f3b33b8aebe689dce6d63aa790ff23b40da375e7e6f94fed794faedd8ed13b8eebb699da9f66749fe47687b4edbb7627a6d9bb21fd63713d8af8ef64f6d7d88ed1ee27b15b88ec9ee8b69db5beb5e38c85d43d9e7d0faddb8ffd1f647446d0faf5b5cdb176cbf11a67af5b6ada2ed0faa1f53fd0fe6baedb76ea87d0fe87d5edce76e7747b6bed0fecb4d7e633e75f3b43b9cdc7ed7fabdf50ebb7e8fe87b4ce9e757b687d2efb576a3e9da63ea1d7cdce6e3b687d5cd05b53dbb7503287dabb1df82c47f82ea1ee3f6b7b99d9e7563e8bd4edadea1ed4638cbf973f79d82fd4762b57fd336d5b38ea76d4f723b3dd8ef4ffb47d9afce68afc7768ff31b8fdc4ece3a53fb3fc7fe47731d43fc7fdaf6abb (by decide +kernel))
    (k 7 13 0x165da7c87da9dd1fe63af9acfe87f5bc81d7cfa1f5af6b7aa768dd5efa3751fa9d943775b47ece753b739d42c9df76c87b8eea9eecf747b99da3f533aa7b82eae7d6f6add6ec8191f27643dc8ed3fa8fa8fb67d8ffd9f68f723b9fed1ea9ece767ff53acf6a9d9cd47b8ffd1f55b1fecbf713b43dd4f63fec5d4ec87b6bda1f543b1dfa3fc4ef376abb (by decide +kernel))))))
    (s 107 (k 7 12 0xffab5a2ba7ff43dae74f76d5f5cec0662d11f62ebb6d5772dd95ec5fe034df657316e23733da5d15f76dadeddbb2df35fd6f63bf1fb44ead662d1ffa9da17667aa1b99ec77e6b47ee3fb1fd42ea9ee3bac5b7cdcc76b7f1ff43ea8623e9efdabe85b53db1682dc7754fb35f7cdae7693f1fa2b741d6afae68feaaed136edbafdaaf67b3167cfcd75f3eedb8ffd4ed6f713b (by decide +kernel))
    (s 91 (s 137 (k 8 13 0x8fea9e8ce9aed7bac5aeb705d84dd2fe0ba89f53cbdd4ddbb751be6bbaddcae79ec7fdf3af394f687d3eebce8fdbd658dbcf63fe87d79cb1ba9da06debb1dd7cc85d82dc7edf3b1fd5eda9ed0baf5963753d96f9ef667b15ba4fc7ed7b3b6d73691d3dea3682d8bf50f54f66bf3dabf6f9b8ffc9768fea1d35dcb750fa99da9fc57e6be7dba4dbe68fdbb6deba6bfa3c7dd25ea1fc7771fb62daaeccfb31d7cc91b5ed3dd7de9be98dc7ed7baabd44fc7ee2bb31fb1f9f6e3fabd92362fb9eea474cf58fd834fe98dce696cbd88b73fd99fa874f7ec597b67bd53fcb6d13aaba3b56f5573e6e7347ed0f6c5d9eed06deb6d5b (by decide +kernel))
    (k 7 11 0x4b75ebe89f62cc5d43db17613b4bf4dc73b45ecc763f26ed4fe8bd43fc17623f4ff4ddac6d03665d39c8b93746763b22752f477e3f6edb42ec7653dc7f4fbe859636b9b7aebd74d7e65b48d1fd8fecfee3beedb3eea274fb1ced43a4fd1dfd1f507689b43db16d576f3b48ed1f62bb33b62eac655ebb7d1375bb8ef9f768fb47d88dac6cd3a67d36fc46d136b9b43da2752baedf8eea26d632e6d376fbb (by decide +kernel)))
    (k 7 9 0xedd5ceaf7e8fea7b5ce9efe2f727d99d47973a99f76fae762bebdb35ec5edf769fba3ea37d3327e4de9efcf7a9dd6ac99b9eda9ee23afb9eba4b9336fbd4fdb16d2fa7df89fc4757b2e6ddb6f3b11e96e2ffbd75e7e7fb5eed1fd3fb23b83da77627f47d7dcedd79d9fed13afbd93d9aecef6abb (by decide +kernel)))))))
    (s 153 (s 101 (s 139 (k 8 13 0xbdd5feb3fd7bab9b8edb6f57ba93b7ada7f63feedf5ecd592fe89d6dcbd9f3ab1b84db575f32d7e7327762b673d50eaf6e5bab9b5ac55a1325ee3b723d5acf5b43d9df52f20751ba839eb6b1d46d1db67db57513ebdd6ad1f93b6f9d76ec56e472c6d0f69bb4fecaf5276b9d58dd7f68bf19fbefd2768bf1da3bb4bdafd45b8cdd67673a9dfa2dc8ecbf68db58ea474cf276e47a9dd40cb1b49c87b50da7f53be37f4eea4fc9f6bfb61da776c34676f3ecfd76cb1aab745b58e9e7d3b557dab6bdd6ad23d8cd05af3687d49c87d4edba6f276edd4ffd4fea7b4bfa0cb5b60ed57d3bb61d6ac9d99faed98368fb9edc8eecf6b1d61fa7757fe97927681d6ad23d49da1ed43727b (by decide +kernel))
    (s 103 (k 8 11 0x28fa9bd9bdbd768f4ff53b22e8efcdee2b691d8efa074e32fe61fd1751fe9d90f747b43ec77e6f719b5aeb57537f09db3da5ed0fa9fa0bf09f43ead7ce7abdf91cb5d84f9cfd27697b8edcdee3f723d91ea4ed7feb5a6fb1df84da6f64b277d1751fd23a9df6aea2ee4774fd45fac75ab51ed07a87f48d09923b71b0ff25ba9dc76e33719da9fa3fdab21f66fed5917719d84d31a13a81b2eed4fe6f725b82dc9ee2bb55a8fb378e7705d92fd4f663466debac3a47681b8cea2f51bebdd46fac67ad97f4cfabfb61dc8ed3b707b (by decide +kernel))
    (k 8 12 0xb5d56c81f84ed37d63677d58f9fe5edcdf71fb27b5ce9ae47cd5d83c5fb1fec9ee476bdd58d05f5cfd1ed2768fd91fa3f64763ec7ff27f5fec1ee3babffafd27d8cfc5633f9de91fa7751bf1df5fdaf6e8f6c3b61ec2661ebe7573ec38a374db61ec5768f2e6e2bb1db8cebe6e4fa9dd46cc3b4eece7deb697d3bfc675ab1e6d73723b5eda27663ab1f3cdafe83ec9f72765ffa9d9e757bf21d8adc8ed73f23d92c93d83db0ee0b69fb44ecd7563705f8aebee5cfbef63b6a1d8aebeedf345756bab1f8edc16d27747ba3ecde4eeaf7e8faad96b71df7ddc5755bec1a2babdb93db6ee8baf9f8ed19f50fd2f60f416d876d9d6dfaf67cec1658ec7760b705d83dd16db3ab1a6f681b8fec17587146e3baf9b58fa375832d644dad74cfe93b47db6f68bb27f61d1d9db69db32ec564ffc764bfbb7d13a9396b3e6d27aadf82dae6e47687b (by decide +kernel))))
    (s 97 (s 95 (k 7 11 0x46ec5f5276b7d3ddd2e8bea3756f727da3cedb95dc5757bec5d50dd9f63ba85d8cdd46cf7aa1b53dce7633287d6f68bd50d27b9aeb3fd43a79f8adc8e8bdb56d33a8bfa3ec5e3fd9b7533e91a2fa5dd48d9ef5e7685b53db574aba918dba918d76bdb80dcb752bf05d96f9f6ddb6b9b42ec5f4d72176576edd45da7ee0fb2bd8bda4ee63aa1a2fb07d95fc96d0baa1b35d9af4bf19e4ddc9f60f22ed1b693d2fd17da5d9afd27a5dd8bea4ecd772bb6aea2ed3369db (by decide +kernel))
    (s 110 (k 6 11 0x127db5fae7537ad5b97dbcf4bbe9dd4fda17d73ad5a7371fd50d27bc3d96fe3fb6bf6dca7d49eb57d6f72bb5bee5f67f29ee57e33bafdcb768feb7a0bb2bf82ec7ed4f6a1d8fcc1d39dd868fed4ee4f74bb67ea66a3ea9f63f719b83ca1d53ec7ee0b723b (by decide +kernel))
    (s 80 (k 8 13 0xafec9f5db71dd5efa9ee97b1dda5ea1ee8b68fb43eade8feadfd276c1d43ea167cd99f5e74763dda9edab6d5d2eea16cf7aa9bb7eb5755372fd4eec5ecb7773b7ced4f6136f9d7ce986edf6d7d79cadab7edb867216e2fb17d89d2198bb13a636d5b54dd7ee63ac5f79e9efdabac1b53da07613f17d7cda76e9772db47ea7695f96eaffac75dba9dba5d98f50f2dfcd735f63fe93b2cea1fd83276e5faf99831a7683b31b8fecfe8ed9eed4f6d5b8bec7fee7b5fa2fb4bb53da3f56375fda3fa4f62f71d93b745b8cda07563ebdd6aca7b9aea76d6fb27a0be87d47fa3751feb1fa2da9f5ab6bdd93fcbf4b369db8cdc76e97adb94fad5b90ea1e47dbe76b7e87f4eda46d0ba81f7ced1763f466d3b693d40f9ded17a87d58fa764dda3ed5b723b (by decide +kernel))
    (k 7 10 0x49f5dbe95d49da1755b1a7e4fabdb53dd2f65bb23ba5ea7e96eb6f57b723ba2da3ee57a9b8bf25750b2decd3ab19176b9b93e9af527eb7b6ad96f6bff41d60fcc6a5d8cf57beb1d5efd06e2fe93d67fc76e8b747d79fa2f57bac1b97db3f62f6d5b5bec9751f6cfd95ea9edab705b9cebb7d6fb17d9cfa9f57bf19ba2da06e97aa7d6ddba757b26ed1f69fd53ec5ed3fb19b8bec7fd83abdb80db56cdbabdf2cfa1fdb7a59f5efce7d7ba9bf8cda3ee73a858e3f25f53da76e4768db (by decide +kernel)))))
    (s 109 (s 132 (k 6 9 0xa1d6ed1da57b2df8bfc765edc775f72f7d1f72dd47ec66e5badda3353e8ced1ee576c1d5ad19d58dbe757bb35b6ed4bf4edc9eea76f9d6ec97d82cfba3b705d4beaf7e3b719b60ea5e67ea5f583719b67ec16e2f745b (by decide +kernel))
    (k 8 13 0xbdd91fbb768fb2db5bebb65ec8f9b3719b82ec56e0bb19d6cfc6750fea1b60d97f633aa1b5eda77543207633366d83eb1d46ed26d6b6a1d46cc1f67ecded1bac1f40dac75ab69d97b69bb93dbef55ba97ba6ec5fd43673d33ea06d3b2775436f3d8bd19a5b6b5b39ea066cfa5f4e720653eb56e5b6b7b6aecdf5f728753b636cb3739db0dbef6474d6d7b6d5d4bfb574d3286ec3a7390335696f9cf54fad5b50dadece7ac5f8cd05f4ae9de47c97b46ca197b691b96eb575436b7f50ead6d63b19f74ea3eb9fc8edf72d650d37d43ecde40db5647c97b5eda6ee3b6b5d6aec5ed6bb19ba4fcdf503ab5fa6db068bfa86dabab7f5ad19f5aea6751b306e2f72db6bdaf752fe9bd6ed23d9bec76d6b715b6aea8691eac6e03b23f5eda1f57b1ce40d49d4edad6e2f6f5b (by decide +kernel)))
    (s 125 (k 8 12 0x44f66bf2ff5cfae7527f13f8cd2ff6adc77583b19b79db6765fa97b93cb9f4ffa7f4f72e7d73b05b5edc7764f46763b2f7647a97927727b97da4f513a9bf4fc67ba3db56ecfa9dd98fc67e8f6f3b5fdbcf4bff31d8ff9a75e7687b6bd15d91d2fd8cfb5ee83b1983ff4dd76fa4ea3db5f6735375bb24ee5f713b91ed3696d4dd43ed7ee5f47ee33abdb8edb56d0fa87d44da6f6bfb93b9bdcb763bf1dd8fdc0768b6f3b6bed1f65f44ed2fb19a3fb39b8edb56d0371fd8aeaf7e8f74dd49eaf6e47693d58c93d58c1fb97dc7757b407d633ced0fb5fd89d9e768f2574cfe8bb8add27663b498f7b1390f24ed0b47ed1371fd42cb1b82dd3765fe95db7ed7ee9bb2fb8fdc7f6bff4dd97da4ed23a79f5edbb6d736b7b (by decide +kernel))
    (s 137 (s 91 (k 7 12 0x56f4f72ff657ebdd82fd2ee8f719da3ec16e97ebf91ba93d5eda5ee2f687d8cfc5fe9baddf7cdac74db1ce4dd4df43d05b40da3760bedd937aa1b9fe9f74f768b917b19d49fd97e5b4aeebf74dd8bfcb7cf7b1fb48e9efd4374bb23dce750b62f487e37b9fcbdd0ffdaee8fb3fb17f21d50fcff50b61fb3dda0ee93b3188bf21943a7db49ea4645d9ef68ff2f8e726ed7f6d5b4fea2f69711ee0baddb90ec67d7bb17f96dde76634afe3b416d2f663dc5fc17717e7bb49ed1fdabe9fa0bf47d8edcc6d7f6b9b (by decide +kernel))
    (k 7 11 0x87d41fa076ff27656dc5f673739da3d4bf92eaf7697f47b9cc81b5eea0fdbb276dbbb05da3fc5e2fdd1f6332f7df36d5b3dda0f673aadb5ee9ee39da0f5bb276d7bb19f3ec83f6ada6ed83ad5f7cea875ab6b9a3372fd96ea86a5fa1f53b4aee2f6d5f5adb5ee57abdf4debb6d7ba9bd76da76cf7a8b93feedf5cda7f65ff27f3dea2f54ff2bf49dd1ed8ba7bd50dc5edab6bfb (by decide +kernel)))
    (s 95 (k 6 8 0x2e74e753eb3ecbfce7aa9a2f75bb35faf75db2e7cbff17dadf9cecf7737d9bed2757b2e6e131cee13b1da9f72bb46eaf7d6ff37a47b19a63ea1d4cd23d5edc76dab6f5d76ea1754f6bdb5cd9775db237d3b69bb (by decide +kernel))
    (k 8 12 0x4cea6752f4b7d37b1ff50cd5f8cdb06e57ab9ba4ea2753b4b6e3f47f51b71fd40da07583e9fb5ada2f517b1db8feac64bed2634fbe65eda6ed17b1df5aea2fdaf725d46ea0752f71fb46ea5e8ffb6660da07663a83f53db0765b25ed7b69bb8cdc67537f45a6fb37d45dc17537727b84db3ee57b2dd6cd2bf6bdc275b3ac59f3b3f90712ee3b72bf5eeb3fcbfacff30dc0763f226d3771dd5eea5fe1372bf9bec8e36c8df6cea37d7b69bba2d9cee13ad7d35da0f4e7a97b4ddb5f657e8b99fa63d27c89b58c9bb9bda1f5af4afcd722e27ea37e0b3769bf98767347f513697b8eec8ed37745b40dac763b47fe33b2bf39e9aed13b1ff4afc0750b69bb4bdc7f63fb05f8cdb76d736b7b (by decide +kernel))))))))
    (s 147 (s 101 (s 80 (k 7 11 0x137a7f8bfb23f8eea26d0f6d5d5fec7656cc3b47ed17dab35750fe2fb3fc9bb8cea46ddb68fd55fa4e4dcb1d4ef9fe4eea4649da1ed3ba79d23fa4ece7a9390f6edd48fc7647db0ee2b6b1d48ea6e76db66e87b5390feabf23eab7623a9df60da1ed8771fb (by decide +kernel))
    (s 146 (k 6 10 0x2c7a9fd3fdd1768f6cfd43ea6e67fd56e2b207507e9bf61d47ba9dc1768ff45a2bac3f49d53ba4ec66b7fb668ad15da3dd56cffb15d49dd4f68b51edd372bb5fec57e3b45768f507e7bb45b8bdc7750ff6fd55fb0ee0b743b (by decide +kernel))
    (s 69 (k 7 9 0x51f5b762fd1f48f47fa7ff6ddc5757fec3b6aebb76476dba2babff61da7ee9b6d5d91cb59dbb47f91cfbb43dc1f6d73575db36ed63aadfadfc8763bf15d4fda4ee4769bd5cd47b82dcdf57ff45d33dcdf50f743f2fea3e4eeaffe3be9fb1bfa3f51ba8191f516cdbad5b33da0753b21ee476cfb (by decide +kernel))
    (s 179 (k 8 14 0x163d55faaf63beb5d55c7fba9da1f66fb1db8bd53db7dbd7623f41d8bdcff66ff2da3b6cfba1db6f57bac38d7f17b7dda0f53ff17dadda7f53bed591fad592f687d5adaa748fe8ff4bcabb67dc7753f1a7ddbad5a73abdb48d9e75532afd0babfb61d9aee47717d8eed4fe23b17d61dd0765b476e8771dd61ec07d07476b0dcde47fa3f6a74de4ed9b74fbb1db6adc8ed9f71f867763d55faaf557a7fba9db6f5f775bd5aea47557763d96cd5b8aecf7e63247673f31a0f69db67daf751f2766ac79d9cfaf7d2369fd5cd9aee4765fb (by decide +kernel))
    (k 8 12 0x2ebb05957f47f5aecc7df75be7deb56db7749dadfa4e55eb0753f693a8f691d48ea4fe2f6fbbb9dcd759feed97b247d9fabdd35d9e7e5b3d6cd7a9397bacf96b683d8ecb1b47da476c7f2d9ab691d47faafd3f0be48eaafd3f1aee7fb1df83c93b5cdc8eddbb0590fa7fb4becb752ff1fb4fda7f51faedd48d9ff50f6abba3da3f557e8fd31dbb765be93b8bda5f51beadd98cedd96f9f6d576b1d6adb6ee3ba93d8bdbeecd7ad5d9efd1ed57ad599f69fd35fdc767333ee63b45f9ed47b35ecc75abb3dba3db5759f763b3cdb3f5db2f648faf751f6bdd8eebb6d736d5a5b68fd35cabf43d47f36ec6763b64392773fb8bec068ac9fd35d55d8cfcc6a3dba75276edb48eb56e2bb3df4dea468cdc1e67da76e47793b (by decide +kernel))))))
    (s 109 (s 106 (k 6 11 0x12fa89d6bcabb88ec16d13b2da93f17b90ec7644e9ffd43f17b50eaf7d63747b96ec8e8bfc67587691d8bfb06ddb72dd9cea9eb3dc5fd63b19b9edb176c7f539f32475176b5d42db0f56b24ee93e9fda4ed07e3b741d55ecdedaf711b4de97fd7b715b (by decide +kernel))
    (s 78 (k 8 12 0x88ed1f5f36f9d39da6e9aec576236ddba1eb666cea87eb773da5b735d8aec76df7633d53cf5d88c8bba3ea86e3baf9b91db0f5632af687b11f91dbe6d07b1df21e9dfd4f48ed6bac1a4745ee47aedf88da86edf709da3cbdd7ad15b67eaaf6b76a1d55d47b6cebb688dcb6e23b15f6edce75f356f543677dadfc46e2b48eea7717d88d11da5d9e75f32aedbb52757b457df7711d61ec7658e9ded4f286d8bac39f3723ba2dbe764baf9ab733ed43ad9b3bea2f5f356e67db6688da7f56333f467711d58d1d917725927aadd49fa6e5adbe6e2b737b (by decide +kernel))
    (s 85 (k 8 14 0x9fd41e9e6cfbef5f34e9e621ea4e38fc474fb6a9b9fe9e644da274bb1a650d9b75435075f3e79d8bdd26e5b1774d34b7517586de7446daf741d54ea2fcd3f11b8bec5768368bd88da66d33aa9917e799636f5b88ec7634fbe64bd11d82ecb6ea7709b62dcb758bf09d82ed066bfcb6d63a5fd41fa7e88dc767adb3ee2bac5d88f9de84db17687a9ff41ccfb3be9e7e2b6f5b3fdab75276b5b96ebe646eb67d9f54ed0faa1a33aadb6cfa46d836add3cfc562feb66d43a4bf43ed1fd07709b8aebd6d0fa5ff76c939236bdb (by decide +kernel))
    (s 64 (k 7 12 0x4bed6fe2baed8ff697d34fb0658cb599f6d7dadf8ceddbad9983eb59633e6e33b05a0babdd6cdb5f5f3f0599f765b6ced576136bdd76cd996320ee8f76dd6ecb5a2b725b76eb6650dbd754fb17d58db0ed23a9b9b3f15a33eedd7ddc9650cbdb79ec1676fb3e91eb66e4babdf43dbb762b366a6db06e8b6b5d58cbdd49dc57eb7ac1f6cdc6750fad7a236b5d58cf9b7cec1692db0756322ed9f737b (by decide +kernel))
    (k 7 12 0x60ea27e3ba69f7cd11d60daf6b2d9a763bef992f41634ebe650ebe649faf68edd6ed8b711d60c8dd5edb66d5bad7d60da1f59ff3fd49dad6e2b669d34eab6d5baedf7deb16d87679d49e99fd2feed98b24753733ee5b715d95fd4e7dd23a7f6bdb95ebb7db349757bb15f17dd1ed87ad792f3ee3fdc576a7ebdd8cfbe760b74bb91ccfb60dd9f57bed9f82eab7e23af5a2ba79b5adcb74a3b2dacf72597b697d7cea46daf306d9f669d50fab68eec467afad6e2baf59434965eda4ee6f673b (by decide +kernel))))))
    (s 97 (s 80 (k 8 13 0x11dda2faaf64b68597fb139f75ae82e9b7e2369dd2cfa4649eab6e47717d58d23d88d9b7e97b239f3747b62dc8f60fa79b4efd27627ec1f95ec8f6276d7d8cdbe6dab68dd8ecbff40eaae3bdaaf647537e33b2393b68fba9dc775f74af68f0c7ea7ad7a8f11ee276add8ed23ba2dbb6cdfb53da5daaea4ed37e9ba87aa76f9f82d19b53ec166edd3768fb21b6afaae88e9e7cf3a59d48cf9ba5dc664edafed3bb4bd55d19d7cfc1695dc1755735ec8f659d4eea46d57ad7b2edc4ed27b17d4edd1f62f476a4fc7762f527edf71dda4fd86cbb747da3e9aed3ba93b39dbeedf3ac598baadb8ed23b8ada6f6e7e6bd55db776e7a6f8efaabbaddb5f6a7f4bb89d9b76efe8ff79ec17e3323fc6fb21d53ddcecdf687da9fd2ed63ad7923a43d39c8f95b687b55dcaee3ba6ff4efac679ec763bd9775bb21edf771fb (by decide +kernel))
    (s 146 (k 6 9 0x54f5bb2ff53b747d5efcb6a9fb5f6c3516a5dc1760babdbb5daaed1fa9bfb9fb774d7b53ba2d4bb58ecc67ccdd9576f3b6eeafe7ced1fe0faedb76e9a6e5b6f9d8bfa77d7fe93ba1ed564efaffd8baf9d38fafe9cea3ecff63fd35daaed7b72bb (by decide +kernel))
    (s 69 (k 7 12 0x16f6d7a9ff3bd23b3beb17d8bb13b33eddf4d772bb5fda3e3fea774dfedda236cfd96daaecb7adda4744f4cfb2bb5fdb7751f72dd4fe9bfdbb446d577a7b42eafe6ed23d4eddcf51badda4769dd5fd8eed63ab1d37dc8f5bb68fbade9b75bb57646d47b67d11f3fea3f59f72db88ec4ea1fcd765b71fb55dd86e0ba67d5fdcafe23b23b49ea1fe27e5bdb9dc7751b37691da4f53bf13a5bb05a576bfb1dd9c75bb23ee47a7fa8f33e96fd6f647ec5da3fc4ee23719d23eb5e4fd9a695fc7ed57745b (by decide +kernel))
    (k 8 13 0x137a9bd6aecb691fd6ee7b47e6ed9af5afb65fb2ed2fe5becff8fc9fb89dbb753ff01953a9982f52e67f96f6b772db8ce9afd7b723b55db1763f2f763f2aee47b17adf6fbb8febefe47b1fd7ddd86e3fafbfa2d8ceea7b4ba4723fd7bad5b2deb1763bb23b35db5751f26ecdf699d48d4b93748fd23b15d2cfa77cff6bdf3fea774d31f6e23691d39f92fe6ba7df3cc6bb49dcaed7f69bd4efc47d0b33fe57ab1b42ecafe3f6ddb79e9ffd3facff4fecae91cedb8ad11b91ebb7e5b66bd4afd1676f9ff53fa918d7715b5edb77633af3b1fe9ffeefa9fb6bc69d5ec87b95dc7ed576f9b (by decide +kernel)))))
    (s 95 (k 8 12 0x13ba8df41ea66cbfe7dd1bfa2ed33b01f6ad9e757b66bd8ee9ae4fdae6eb7b8bd23fd1ec8fa7d99f6bdd4ef9afd17acfb4ee9afcbfacfb23d8fedf3a99a0f4b7543af993b68b88f693b48daf753329f51748ecdfef9d6ae9bf53b691f98fa6ed9f691d48ea9e6adbb762f72bf49db5747751fe57eedd88fae769bf0592768bb4fd8df4fbef9d83ec56d27e93d7cfcb764b3e68cd31b7ce9f6d9f691bc5eb16c9fbe692ccff4fdaaee2769bd55eb6753f68bd4ffa4ed736edf5cebb7d23a91da2dc5ee2ba91f8bfe4ee2ba91f55fc5fecf691d50daf6d27b01917a93f8adae7d3727f55758fe2fb398bfa99b4eda46dab6fbb (by decide +kernel))
    (s 107 (k 8 12 0x50ed0760b4462fed3697d3fb84ea7f623731ba0ec47e0bb6bd47d37b49dbe6d5769dd8feb56db3b19f6ac81ba5ea5e6afa769bc99b8ce9af5f3f2bb8fec17d1769fb60dbb763b3e753ff2bf4bdd175ab22f63ff05b49ee2f63f737b55dae6d17b47da4fb56d07a8bf67fa06e5bad5d2fed2e9bda2ee23a4df9be9a6d17ec1b35ea5ed3f71fd2ffa5e55dad6e3fa63d4cdbcfd03ad5a97ecfb41ea5e4fda4f543f0598b6f9d4ffa5fd736f3d92ea07d9f6f3d6ac9fb5ad9f769b24f6dbf2db49ed2ea0da2759f4b7e2bb1fb4fda4f53f54fe5f25ee23b15a0bb35a83a5ff88db3ee3f2d6e33af9f8aea7e45dae6d57713b9aea7fd17b2ff49dae7d83a9fa5fab9f49db56d03a999b3a7f93f697d45c89d62da4ede7715d76c5ff49fb666aeb6650c5df76c51d44ea2ed2f4176c3f09a7faf3b2fda4ed8b6b59576fbb (by decide +kernel))
    (s 137 (k 7 12 0x35757bac19236f3d48ec96d83ab19f36bdd46faf753f6bdd58c81ba2dbe75ab6d5d92ebe66ac69f76d53b6aeaf7d3bab198b27ecbfb45f56ddc6d8bb65f9ed45fb3ed97ea76f3b2ddd2ed2fb45d40fa7641d9b7503a9d9d3e83b4eebe64eec96d1b6f3d40c97b5eddbf507ed5907a9db58da6ecfbaf5a73e69d4ee8ffe23e698bf69dd34cf9b3efd8f4aba278bf7259eb69fb4bec7ea9fbe7e0fa378bf67df56dd6f65be9fac7f479236abb (by decide +kernel))
    (k 7 11 0x6bd4cfb664ce9a751b2d6cf3a83d4edac6cbf66fd34ea3f63b12ed2362f53f637b45dbd7deba9ddb2fd4fe6f426d7baf5a6fb35d80d53b84da0ecbbabdf5eea06ce7f53f88ebd6e33a3fa8bb19f5edb1648d9aeec3b73d41d23b9beb075236b5d80d11f7add2ee8bad5923aa7b9bea1eed768bb8cec7f60b6f9d4bdc8f51be59d41fa9eed7ac1d91da5ed7b723d8efb564be98fcabe41f8fe9b6cfba83b40dc4750ff19f4edac6d376f3b (by decide +kernel))))))))
    (s 159 (s 137 (s 107 (k 8 14 0xc3d2dea9eb9fcbee0bb15f49fd7ee5faf396b3575731ce98ea16e2b57fdabb2fb82dbcf503acfb4bdd6ee83b41d8cdbe65beae7e93b31f96cd5b82dad75abb2db79dd2ed87ab7a0bac1a5fa938f7b3dd8ad05f49db56d6f6b588f6d5d6aecbecb7697a5772dd62fb07573266de7ed5d76ec575176b9b49dd9758b41762b6c3b7ddd1f63f1ae8fec7f50f69db67d11d9cec2688f9aee8fb1fb54ed37d13e89d34c6df3eda4ee97b0985f22745fe73f79fc2649da2765b47ed0f71fd88d09d49da5ed8b6d9d76ea26d2722fe3fa939f325ed17a89913a939ab691d49fab6d0f6b9b88ec5682ec7ed9f2d6e23a89f76fb1662eb66e5baa9d88dbb7d8b36635db6769bb21a236cfba6ecd69cecb6e9bb15a0b719927705d96d4bda6dc7ed6f6abb (by decide +kernel))
    (s 91 (k 8 11 0x23ba7bf8eed4e79d53d79d5bb4dda9f647f73da3dcaee3faf3d42da4f647f2bf95e9ee41dc17523715b67ea0e79d4bf3dccfd8accfd48d4bb4ddd4ed0378bd49fc6766366bd42e9f695fa4ee47b1fb4bdac7563a85f5ec87b98fbcf63b47ee0b665d79fcc76576ddb5cdc7f6e7a83ba3e9de8fd39b9cece762b2ffe3b75bba6ebd643c8bb2cec768fe90ecfbb3199ff23d8fda26e8fa77a63f1f94f711d88ed1ed07f1fd8ad1db58da6ed43ac3a470ffe0baddabbf15abfebdd5fdc1757b48ed2772bb6adb3f4dfe87d9cecb6e6b72dd8fdd174fbed98fbac5b35fc7751b21f5b3739d62da4ed7bb1fb79d9f7447a899dbec598baed9b3687b76e9f7cd767dd67da0ed7baedf46eb66e43a83d6cdb3eea7b2df91d1fb22ec863efa4ed236abb (by decide +kernel))
    (s 103 (k 6 10 0x1ef5373cf5bb56fe8b6ddd5acd5b8eeaaee3babdd4dda5f68f56f68b681b76ea1fcf726e4edc8763b2aeea36bfd35ca7f88ed2698fc7ea5dd2f6eff1fa33aa7b4bc9bb38e9f7d5be919576f9b43ea5e76ec663dc9b90fe9bd91fa9ed3b74bf55d25b (by decide +kernel))
    (k 8 13 0x1f7a93957afbd49dd97557b23b76da0755baabb58da2f5032ae83d9dee2ba93d95fa46cffaa1d95fbee49dbef63f6adb8febceca7b5bf97ebceadfab74ff6edb62ea2e56fc8fe3f767b55ec1ed57b15d7dda47557addbbeecbfe973eeecb691d79cabf50ed2e79fc467ddce6d27a93d88da47557f4bd45dc7ee47747b43db5751b51f63be7bf37ec8f62be59f33c7bb95db57ccfa9db50da9ed33ab9f3dfbb75f32e7d27693d49e9bfe3beabfa9d9ff657a93b49ea76e2baabb97dc1ee57b2bdafdae7527ec3b17f2fb48ee5e91da9ed87b05d76cabb90ea87cf7e7bd79c99b4eea87d87667b3dec774f7a99b61da87517357e57e93b53db575db30fe63b21dadfb56cf7683d55dbcf5aba91b7dd9dee8f6bfb (by decide +kernel)))))
    (s 145 (s 122 (k 7 11 0x19fabf96faa99aba97b6dda5f597737d5bfc7ede7b1da8726f56fe83d4dcb7f4bdce69bdcdf66fabfb95eaded9fab7f4bfb6ed0fa97997701b4becde80eb3f5e7767b67eafe27ecae79daded27b37d27fb3ed4f22ee7b72bd5bfc7758771fb88dae7673acfb5becae8ecc3b43eadf673ecfb47ea9edb7715b (by decide +kernel))
    (s 142 (k 8 12 0x4bea6fe57abfb4decaea2c9bd8ffa57d736b7b8fed1f5076d5d5eebced73747d44ec7ed13b1ff50c5fd3eda4ed236b7d2fea4fd6fe779736bfb5beb3ed5772bd40ed06e6fa53f79eb6641db3ed3baa7b79ea064ed19da3da9e1fdb67543367543316e8fa59d4ec8f99f6bdb48da7757bea7f47ea7667da57543abdb5ac3fb4ddb6ed57b01d8acbdb4bea4fdf3a97f1bc71dbbfa5fcbf6abb5cdc7f563edb99f26ed73b39a57b15b56eaafd63eabd58fbb6d7b47edb3ab5d58dbe7ddb24ed6ba8ff4eccfb43db2eea3b05f50cabd45d1ff8cea9eecf69bd95c8ba3feb7b8fed9f65fb2bb88daaf68bf67a3ff53d92fd9f5ab739bb3ec47ef3b59fb3d1fb54dc66e8f6c3b (by decide +kernel))
    (k 7 9 0x8fec7f633691f4aeaaf58b71994fb05b56dba75f33e760b6dbd8cdbe762baf9f82dc6695dd0758bb1fb8cea4ee33b3dd62d11ba3dac763329ed5b745b74ec57ee7b19b88ea4fecf21fd3baa7b56da4f62ba93f5bda7760bad5f49da9ee5774fb58eab763f719d88d19d65eab6de757ee33af3d88d9b6e8b6edd5bea1f55b701a23687d5bc6b94f1b6d6fb2bd61da66e9f6b9b (by decide +kernel))))
    (s 125 (k 7 12 0x8aeab688fb0fd57b09f6dfa5ed7fb15d8aea8684d11b61dc27623ec3f43dd1ee33aedf62ed9768fb49b8adc16d73a6bd6aeb0fd7324eeef6b9d49fd7ee63b47b88db5edb3aedd61fbb75af6b9b43eb0e76ecc6dab73dd80d47a8b6d7d76eb0ed73e93d6bfb56e33721a5f6d7d95ec8679dd0f527ec5f88fd6f527456dafedbb9bd97f5dbaf3a8fb058dbb67f50d11f82cadb50ed1fe0b246e63b45963b05b79da1ed8771fb (by decide +kernel))
    (s 149 (s 101 (k 6 10 0x23bad9d8efa4ee83af5d84d11b43ec27527f77b4bfc1e7cec57e6f71db6ddd076232ff60f6c3b7ceae68ae99fd87e87d8cfbe6e2bac3f5aec5643dc46e636bdd61fc1e8ce9cfe2b21ee3b747b (by decide +kernel))
    (s 97 (k 8 11 0x105d49c9da8fb15d49da3762baddb53db56e33b059aff47d88fd376bf416d4f6b9d82fa9fd6f747d98ed1fe3f19f5bbea7b6ad8cee976a9d76fc7e43eade43eaf653dc7768b6a1f8cd9cf68be8ff8eec7fd6ff07973715d90fc7769b6a7f6adc16e73ab1f8ad1fa9fb39a2b07ed4fadb8e76ddb37dae74c3b1593b65dfb9cd5d5cc5f927eb7b5cec775db276e0f71dda6f9674f7ed5f48eae6d276a7b5fdc7f58ba5d923a5df39d1fba3d90f68fb11b39ea87d0ff1fb46ea3e35d90f543b2da3f68f98b719d8fec67cbf6a1f4edb5ed43aedfa3edcee0f6abb (by decide +kernel))
    (k 8 13 0x1b3b11d37d9387f75fda3ceda3324f62b74fd3efc1754ff6198ba87f4bdb57ed7b61f55dcc6e236d7b6beb17e0bac5d9efb6688dd86e5fb45b84d90f5274dfe23ef5ba6ecde50fa8765bf5bdb1c87f9bdaaee93b5bf50fb57d0fb09d6bdaaee0b6d5d5bdc4765b2afe6f317c87a87d49dcdfe2b6b5bb7e9ce39ecdf6036d992f705d8adaf6e3b737d7afd8768b25fd0fb47b84db1752f21f58bf37b8edc2758bf37f8eebb7d2f6bfb8eeaaea7ecc658ec86e3b2e6e9fb37d7adc47e23b09bbeeae6baec16a2dc0766f71db49dcc750fb49f98cabf82fc76e8b47ed6f75dd62fd77557eb5d4bdd27e63477e3f6abd82fb6763b709b5ced576dfec5da0dc77d8bb31b55d9f767b477557ed9b9bdc46daf6f3b (by decide +kernel))))
    (k 8 12 0x8eeddfd2ff59d8efb3e9bdbd7633aadd61fbd692daaf57bb73f5eea3e6cdc66d8bad999721ff07b8b90fe93b9bdd9758bf05b8edd4ed8baabf97d0598ba87f9bdbd7587456e0bb5ff97d21ba1db6ee8fb45a63ab1a8ff05d6bdd4edabb21b80ecb7d9fb05b8edb5f5afb399576cfd82fa6fea7773db9eb5fd5769ba6fea9d8efb0eaeea5e6bdaaf5734df50b737d54da2edaba9bb82ddaed6fad7f55fd4f63b2dfe5b6a1d5ceb1756f35ed576c3d6edc46e6fb1df61d37daeeaaee6fa87d55d9f6d6bacf92f6d7b44ea47d37f1dd62d5df54c979576b7b82dd6ee3f6f3b (by decide +kernel))))))
    (s 137 (s 107 (k 8 11 0x135d6aed07e6b357573416ebf6f9d67d17b9aed6f4d7f179db677b53ea9f56f731d6afaae62da1f68ff45da4cb7b55d15b50da2f66bef9d62dbee76ec66db3741da9fa6756fecfd9adb1759f416d6fac3d55e9aeeb76c3d53db0f56f33eddb75fba2eb5655eb56badae75dbf61badea9e5ccabdbcfb16e9b6b7d62fb6660d9ef56fed5f3dea76d8ba8dd5ad9a753f699d6ac69f5bdaaed9f717b96db3f69b2afe73ab5b55eb3fcfb3a769b6b9d6ad5fba6ed4ee5beb5da6fadf5abeb9abf6c1d6afd1ecf7aabb1f54ee63681d55c91d7cfd4f69363db55ed1645dcf6e0b71fb (by decide +kernel))
    (s 97 (k 8 13 0x247ac5f79ea4676de2f717ac5b45dd2758ba8bb98faff543aedb3dea9ee57775b8fea7e76ebced0faa7f95db06ccfaedd62d2bb4fca7d76fa2e79dcb6e63afbfa3eafeddbeb7d98fc1653d9e75f74af6a3376d636b9bafe9b6a6ec66ea3ab1f6edc676a3f09a8b2c7e8baa7b50da1f5433b7d633eed036a1d9aedfe42fab7e47b39bb7ebceea7adddadec8eedf777b45ec67eb7aa1d45dc8ee73afbba3da1ec9fa9fd42dc8f543e7fd7dddbed43abfaa7717b38ec8fd7f1b758316e3dca1b53da76ddbaf3d58d9ff673aadf48d1fbb3fb5757bf1f98bac5d56da7e88dd1ed0f691d4fcf9d4fec8ed8b6add58dab7623b11d3fd8de4fdb3ee2f6abb (by decide +kernel))
    (s 95 (k 7 11 0x97d67cb9d79fb5756fab9b95da9ee47aa1d3dfbced4fec5d53f9cfd6f74fb91ea7e76fa775b3ef9b83db175234ae9aeb16a1c9fa8bac5a874e6d9f6a1d39fa9ee57aabd3efb17de767fb8bdcd75333b64eebe6f03b8fac73b769b69bd4eda4758b731d7ddaf6d7ba9bd4ed9f75576b9d55eae679f93edabaa7d5cd99ed6f76fdc5cb9d84fa7698d9f758b6f9b5bea7e55c8bb88db575572f7537ad5b55d4db79ec5662cd5f90da37557276d43747b (by decide +kernel))
    (s 91 (k 8 13 0x1ebb2df76e9f7d9fa7dd82fbb6d1b6c58cf667da6fa1ea3fa87dbb3cf5b3e8db27dc7f52f6f9d4fec7ed43af9f88d47d79db66e47a91f7aebcfccf1aee73a7bb67daf76cbed9d8ad41b4dee2e46da9ed1ba858cfa83d46c8bb84c7db58d99f4f7ab1a23ab1f33dd1eecfa67f48ea6ecf733ed3fb1fba9da06d3fb39d48fcb6d4fa87d88faf6a3da0fd8baa799f246d9fa83f67ea9e48d87ef0f68bd7dd1fd4fdc5759f53e36ec8fe3f72dd8ffc5ee7375fd8bebb747f66bbafeb1762f6a7b95d9af60b33e82ea6eea7a87b76ed8f5636c59436c1dbad3d8dbac5a7371fba3d99ecefb63f96c59d53fcaed43aa7f62ea87e8f691b27db56d63a73b17b87f33c79b4fec7fdb34576572c6dbb69fd48d15a3fb31f96cedb58cfbbadeac767347ed2f6b9b46ebb662c6bf35eb6758b13ee8f739d67fa1f68fe37b41db6768fed9d91ebd6d9f71f9236abb (by decide +kernel))
    (k 7 12 0x20bb71d79c97b6cec7e46db1692ec5fd0fa8da33705acfb1792f6bdba0ec97df3457683f25f5edc275f32c6e0ba8d9e7a97b98e9eea8fa5f52fa69b46d25b5edc7f663a7fb91ecd6d63731d8fcf9d3ed9f74d76b5ba9da06e4babdd58d25d46dc66dbb3e755bef3983f53d8cdad6d0fa7d907e7dd6ed9eed07a87f53c9bb4edac757b3769ce96fcfbeb5b5eea0f50feb5b7cdb56db3b3984f1a74fbeadb34e9f7d3f64fda3c2793f246d5ba9f8d33d683d96f673e9ff3eeab6d2f6abb (by decide +kernel))))))
    (s 97 (s 145 (s 51 (k 7 10 0x9dd7ad25fa8c91da2ecaeddb286d43b87b7aea068aea9ed6f731d5eeb56e03af5ba9ec66ecf677d5efb3f5abecfda2db2ee63ad5a8b446db7b69db1c6db8add1ed7bab199f51765bedbd40c9d96369ddacfa6647e9b6e03671d2dc6b93333ed1b68fd53d5bd4edc57d43717b (by decide +kernel))
    (s 39 (k 7 11 0x53eb2e62ea7643fb57663ea7b8fdd1f673f1ff7ceb06dd3b4fb8cca7d82ddbf6c327769f6cfd62cf9d4edd16e2f691b4eed1f63facfa2f6abba7d4fdadfc47563ac58ef747b92ea9ed57b1fd50dc5ee8b6adb36e967d33277dab2676a3e9d97f717d8bebd6d57701b (by decide +kernel))
    (k 8 13 0x407557ecfd3ce97fcd70f7d1fe77957685d47f97fd1b717b5bd51d5bca7b53eb1653ecbe8fd1fd54d19b62eb3e8bda46e3facf93f661d7acc5d8bfaaee036b7d4eeb168ff97f59f717bcfd8ded9fb2bd47e89ecd7a77b55db3f51fa8fd13dc96d1b717f5feaf7e9ff45d4ed25b53da475633165bda1f58b37754f69dd67eb16acd17bb1ec5e62ec7ee0b691b4eeaaf58b6cf93f677d2ffd1f4bff17d92dd66e03637b50ea37603ef5b62d47d3bda9e5bd11f21ea87543b77b53dadea3d15b56ecae53fae756f705b5cea074d7e9ff3bc9dd3efb1643daaed57a9d94fb5f933496d6f236d4fb4fd48dab650dc5ec0f76fb (by decide +kernel))))
    (s 143 (k 6 10 0x1f3ac5a9baf9943717f6ae9ff6a7745a33715d55ecc6dafea1d53dd7f56f705b5bed1f54f6ddb95f9ff4e71de76fa7751f59e50c77a23747fb7eaded83a9dd60fa875abf39f8add16e2f6fbb (by decide +kernel))
    (k 8 13 0x8cecc7ddbeb19dbaf5d98eac61fdadecd7735d98eb57d73416d4f6a7d8afc57573745d8cfd06e93b05f9addbf5e7a9df50fa9ed73ab7b88dd3eea7b2da33f53d65eb56ddbacba2b6bfd33fe3fd73b69db7ddeed33ac593f6cba23731b7ceb068cd45b92eaf7de7ef998bb61fa9d11b84dd1ee0bb21f5cebb757bab1d4cdd1eea7719b82ebb645eade88dc47663f47f88eb7757f456d4f6d5b8aec575bb711d5fda9f54faddb5fd15f6add1f5af2aeefb6f5d80cbfd9cdc57e8b715d6ed11d4fdd1fea772bb4ced1fcff2e7e4335768b51fe236fbb97dac7643b45d9cdb5f557699d4edb16debb51f7aea774d765fb80d9ff68b51f4ff3eee03ec1b3feaffe57eb19f374fd60c7fdb1dcafe0be9dd3fd45a57ebfba2ed1fec7a9d8d7711d3fdc863fea76a7fd2757f277e8b735b7ddc56e93aada0be6bd4ffafed9f717b (by decide +kernel))))
    (s 107 (k 8 13 0x143b15d67cabb90eb17d4f53644fc562febd7d07eabf67dadee6fa8df82fc2758b72df96ec164cca1b60daaf60bf35d53d2dda0db3fd1b6d596b6edd82ea07d4f6b7f3cebd68afad6dabaa1f7cec26e2b2af50fea78ff45ed8b72bb9aec0752f6b5f6aebb682fc86e03ab5f5cd19b7cec8676eb67e3372bb5bebb765bec5b55fb5756b6edd62fa865acb9d3ddd36d1bab5933ad99436c1b5beadf557ec5b7cdc5ede775fd8aed1ee93b05f8afcdee33b2fb5cead66aebb65bdadf5dbab5973226e9b767d5aea86dabe6bda4fadee2b681da4eb57d8beb7b21f9ef65bedbf3fdb06e2f6fbb (by decide +kernel))
    (s 122 (k 8 12 0x9dd5efb175b31afd07eb7b4cec5fe83b07b9aed8fd2f41e80dc5f5076cfb9bec87e03ab1f5ed15b58ec969adb3f65fab5b96cc5d3cfd07e03755d6aeb16d7b246e2f715d6cec1ee43b17b88eb3fe2b2f75b341fd07739b67ed0762f71598b4e757b691b3cea37d032aeadea6759f6abf62da3f5572765edc06e476b1d6ccb7fa2ecde62ec5fedf6bddadea87d8b687b21db1753748fe2fed5f62eaf6a2da9ee5babd93bb17d55dad6cff72bb6ddc47657f25d5fecd6d9fb43aab697d95dc5ecbfaabf5eeb5617d5bb8bec57dab1aee2ba97f4dec5ed7bab193beaba0f6cfb91db2ed9fb21a5727759f5076036c1d5bfd86a2d3db62ecf756f72bb88dcb74ffaabb80ec8fd7b689d9efad6d03ab1f62c99da0ea36d6331635da9e5bd9af6a3a7ffaafa77647e978d7701b96ec8e62dafee2f6f3b (by decide +kernel))
    (s 132 (k 8 11 0x48ecbfd57a97f17c87d17d47b4becd760f667d62ea1ee8f67fba2ea9ee57683d48ca7d9efc17e57f39d3fea9e95dd97e5b761b5bec465ed2bd6cfac68cdb3f60b745b8bdd1f6a7ebfd9bdb17557abfb43d25b9bec1658d21b4bea9e96ea1fe8f711d62faf7d7f6d9d40cb998bab18d76b9d53dadee5772ddb0fa9f52ff19a8b6c5d4fcc5d5edafed8bab18d7ea796f717b79dcbf623abdf5fdc7f563e91d88cb19736b7b7ddb6f5b3b37fa9f9fee57e9fd9bfbe656eaafd9f446e3f6b1d9bea1fe3ff43b58edf756bb11b8fdcaee2f6cbb (by decide +kernel))
    (k 8 13 0x6cea9f68febda0b767db3ece6e23777d6ccb7d6aea9ee5f721d6cec66e2b51ee57687da3fcafeefa87d58ea7633dd1ed63a83a0b747d33fa1f68fe83b88dc8ed97747d97d47d8afcded7f2c76334df62b775d8fda0f563e81b5bdbeee0fb6ff80eaf7e2ff4fd95fa7f53bf23b88dbcee63b47f88ea5e97d9ff57bb61b3de97fd7bf45b8bdbeed0bb19f6cfb674d7ea78dbb11fa3dc6768b6d9d88fd3ee57763da7d17b79fcb753fb39a6347ecd74bf657447d3fb11f8ada4750b417e73a9fa23739d2fea7ed23516e3f689b8aece74f34c6d3fb1fb58dbeed6f747d95faafddbab1d44dc1e5feaf658c9db43ebe655cc1b7cecafe5b717b88ebe648ea765edac6b1ecb655d97fd3751f53faedf4bfc7ed0f723b83ed4fe57a91957687db3c97d8cc6db82ebb7e8ff07b91dcc6d3fa5fd35dd6f53fa6bb91dd3ed976b9b (by decide +kernel))))))))))))
    (s 107 (s 121 (s 147 (s 103 (k 8 14 0x44f677ac1b6dea4f63fad987366d8cb745f49ec96d27ac1f59cd5b54e9975ab306d2f69dd5bc65d60d9a7533ec5b41dc66ccba8196ff1bd98d1bd9bfa5e8fda57e33b2d92726f63f68db60dcdf527f11d41db16d67a8df9eeb169bfbe6d67a97a4b6adb82da0f533e8fd8dea66d53669d41ea66e37a89b4de96e41c85b8cea6fce7e83d2dc81b9fecdfcb746ed1b6b7b2dec6fe03a81b8dea0642dacee13b2dd9dd1bb46fc7f67711fd036adb64dc6f5b7f11a37a8fa0b67ddb5d359ab6f5d6deb564ec4fb64ec6f5b7741b4eeb568eec6ed4f68db41eb6fe3ba39f32d9f74b7f1bb5bdc47507a83d2ddadee3fb25b84ecdfdab13fcb7f01d42da2ee03b1bf34ec66e234eed036b5b (by decide +kernel))
    (s 143 (s 155 (k 7 10 0x167ab3d4cdbe753357ed6f27ea9ec176a7f3fba9eb27523697a276abb1fe8bf56f69bb48ebe7627f4db4bed37ebfa5ff4fc5fda9dbe6d5763fd5bc9bbc5dd8f693f35fa6d49db5ed36d43ed5ba6ea4766b69fb8ddbe7477eb7d4bc9bb2beade2dea7ed6773bb (by decide +kernel))
    (k 8 12 0x90ecffe7baf9b31ecc6e0bef9d6afcb6e7bb2bda3db575734c6d73af9b8cdad759317f6d76b9f5cec6645eb26e776b5d2ffb57e576b9d59ea2fd83ab3a3373bb5aeae7e0be5fd6afc66e57633bafda4f6d7eb38ef13e95ed3eb5c3fb6aec17d6b27ecbfb1bd1fd95f63b23682fad64fddced3bb4593bb6bb4eea4659fceed67ab59932e7e0bad5b95dd7ecb7719d6afa4f633a9fb2dcb9b8ceb57cd7b05f8ccb9b7cdb5754366bd5cfc875ab705f5cea4f53f1afd83719b9dda375abe81903ad5fa3da6ec97ad5f61d47f9dea67d3f71bb4bddaf477f3ff9febe64bc77b5bed27d734aee5bb3ffa3ece69fc77b8decfe5cfcaee670ef56ba7da27665f48c3bd5cfcaed1765fb7cecaf65b3e7e7fe57b98ec97d1751ec9f689d45fc1752ff25b8cebe6d3f6abb (by decide +kernel)))
    (s 79 (k 7 13 0x2b3adba0ba7396f657d6dfaaed6b5af66b4463fd19dacd35a33ab7bc1da3752f24ee0bb19f55ecafe2371bd7dfbe755774dd8cd8e6d73b05f95fbee8cd71bb7dbef657417ec3e73d3fd2bd7dc93b9bdaaf60b537683f6fb8ddaaf62f705d8cdcf6db3783d49d05d88eaafd8b705d5bda26cd7a9398725eddb6fbd5bcb5d7dea374d7eb5b9fda5ed27b6fdb6fa4f70771db9ad1198373bd97d19f3fee0f4d76b5b59dc06d57a97a23ab5f88ec66d83737d4ceaafd3b466df3711d88ec66e63733b (by decide +kernel))
    (s 71 (k 7 10 0x44751bf01f55eae6d1bb01f76cc9b92ed27e57ea7f61dcaf557ec5f40eaae5adaaf5dbad99f76b9b5ae9ae9efa57587ed9b2feaafddb697ba6db0f5734062dea4fd53b01f88ecaed576c5b80ead7db3b01957eb9b44db2757347751beaba036c3d6cda5ee7f6a7d53ea5ee57a93f50e9b62efc676234e6d132aed8b6edd88fb665cdcc6d3baab92faa7f61dcef633b33b5cda4f67bb37d84fccec7feaddaedaaed8b6f9b (by decide +kernel))
    (s 63 (k 8 16 0x3ef583ed9d7dd37b39fa37527276d1ba93983eb59ab6fbd7dec4f68f693d6afcdea0fc5f54f73db8cecde7dd33b60dd2f5b74cf5f7731b6aeb66a3fcdf54ff17a274f6e6fb33b7cde4ee6fa73f40cd592f663d4ed17d89c41f40da9fe7beb3b7dec5fea7ac5d62e9b6e23731b49ec7640ec46d17e9dda4ec67e2f356d436c1b7deadfea7ab7d41fb16d874c6df7a9dd41da0f56f693d6aea66d436c1b21d98f53b237db7a419036a7f9efacee9f699d49c99d49ca1b60fcdf5f36b396fadbd39ea4eccbb3bf62ea86c87657d4cfade46ea4ecbf6c1b7ddadf4afa8da2fadb96f6c1b80ea37d67683b5aec6f587693d39fb567cea06d83681d95fb6eafda5eedf71bd5bfa666aebefd27699d27fc6f60bf4da5773db60ea5f58772bd41d05f5bdb66ce7ad595b46f56f6edb46ea065afb075f76b5da3fa5ee0373fb (by decide +kernel))
    (s 151 (k 8 13 0x327637a57f40c83b55cf9d99dc975f35bfe6719ee77ad5d5cc99f55c6bb5cebb6d73ab9d55db66d2f68dd61c81d45fd2ee77ad5f5cd3bd8dda5ec97a65933e81d7ada0ed4f783d7cecced83aab97324ed83a81fa3ecce55da875abefbf7ceaaed27677b35e98e35ee4ec672d751b20ed4f6edd6ccabd99da0768fa63f8dda9edabab995724ed2f63fb41e95fd93b01f76cd5b5aea76e63aa7d80d47d53d019b346ed3b306d0bac9d80db6659dcef573699b4beb07d3b327663a65f7ddae6d276b9d80ead6e37af5a2724f5ab4168dec4fd1373fba4ecce6ccf9b49ed1e98db16d5765fb (by decide +kernel))
    (k 7 11 0x8dec6f66ff01f82eb66caf6abd41fc966cebe6d2f4df5b3a6bf55dadeedf72bd55fcef5070bf5936ab8ef725d92ec06db325ee8f6b5d5cea66d57a83d5bdae756f51ec876fbd89ecaea6daaf533a8d9f76abd9dd6790776fb88eaafd07e8bd36ecdfd57701b6cd83b2bdad756feb9d82fae75f7699bcbe96fd73ac5a03446e7ba89f62fb66d5766bb5ceab768bab7b6aeae6ddb6abd17c97a036add64fbef4e7ea1b34e9b7cfbeabb62da4ecbf73ff (by decide +kernel))))))))
    (s 153 (s 143 (k 8 13 0x5376b74e7e433e762f697d53fa27573711b43e93fe434e764345eafdce7513ef995772fd80fc6e4bdd4762ff2fd8dfd6fe37ab9fccec06cd7665b8dec6f4d769bb0771dd98d2bb5fdd56e43ac9f2eeb265adcaf5f3b0dbafdc5f62fb17d48da6ed9fa91f9afdbf65f71bb98ed37637f49b95dafeeefa89f7cc4ff9febe627ed369fc89f7cc73bb7d9af663247643b2bb44daa6d57691d55fd1761b6c9d67ecd6eb3b53f76ed67d435bee5f71bb4bdcb6eb3b2bd8edb1756b446d0bb3bf95d5ff62eaaed0bab9f53c97b7cdc6f67762e6aed27d4f26ed9f697d42ed1649eb56d73731b8cddbf69beb5d60d59da6d1bb64eaaef1771dda9d3ff39edbfc9f2fe8bdaafeb768bd88fc5e64fc6f62f22ec1db275f3b5ba2f6a7b64eadea6fb2767f56e8bda46d37737b (by decide +kernel))
    (s 139 (k 8 13 0x203abffaafaa761bf2dbb7eaa69bdad74bff1dd50daaf6ff637d88ec36ebf6b5daffadf61bb5fb41d9fed8bab5993ac9d7afad6e036b5da0fc36e5f711d35e9feaffcaed7f72fd64eafe80dad7593436e7bb41d80dbd761b77fb3fedbfd7f16f5076bfd4ddcdeccfa9f993a7fb27e9fe5fdcaee9b6b7d6dcabd5afade50d6fb9bec365bfa8654dcfed13683d3ffcaf53f737d49c7ff4fd37d50ead695fd7ed3f1ff57f781b39daff66f2ff6b7719d8ced7ed3f2fe95dd2ed43ac5d5fdaa6d8372dd4eeaaed93a93d4fcabb64ecb684fa8763b75fb95dd27697eadd42da6f54f737d96fa76e336f9b (by decide +kernel))
    (s 151 (k 7 11 0x1ebaa9d4bcc9f7cd2db67ebe6a5db3f5f35c7e1b6e1da4fcb7593f25b5aea9fe03357d3bb41f80eb56d33741d96fc976776c9b86dc86e5bb25a97ab9d7ddde75b3557e9f4b6e0371db86ecefd2faf5b62ea767afafed83b49d4bdb07557a97b80dc3696da5f677b0dba0d96f6dfe8dd4fea369fdaa6d13f2dd76c97ba3ea0660dbeee3776fd41ea5ed7faedf64c5b953b4fb96da4e6cc8dd8eca1db7ea5e49db56d836c1d62ed26edfaa7d4bdceedf3719b (by decide +kernel))
    (s 149 (k 8 13 0x46f53faf9a33741dadfc46d2fab7d5bea7ed836f9a3b709d88fc764bcf5d4bec46e9b71dd7cdbe76dfe9793f6c9d5bc3f93b307673b11f9edb16cff75fb9eec47e9b2df5271cf6236c1b96ea76d7f76dda2ebe6cffe97da6cc3d5cd31b98ea5e3fdd7ee1bb6dd88d9cf5ab2664ecc1b88eae6a4d31b5fdd1edf7a7ffa4eafed93ab5993b37f8eed2ecff71bd88cbfb86eaa75b73b757f711ba6dbef623ab997f731b44dd375f7eb5a97b11d9bdd375f767fb8ee9cf62369d97f6c1ba7dc8763b50769b5375eb6d9a3776dda0fdbfdebb2d98b70db6cedbf543aab8bbec1987a6db54db16e2373fb (by decide +kernel))
    (k 8 15 0x26fb35da7dd6753ff6592fabff5ad99baded06e7f76fd76d01a7ff21b6aeaff6ef747f5ced3fe63719b44eae753b5b7d8375ddb3d37b8ed9df57fefbd5fd4dba9eaffd9f6bfd86ed3766330641dd27593566a9fafee5b73bd98fc66e9bb67d32da4644fdbf6efe9ff60dbeee9f735d7afc07677ec9bb7e9df53f6edd4ffcf769b777ba4ed1edf76c9d6cd5dd98fd26d43ad9a9356edb3b31da4dbeee8373fb22e9764ffa7f6d7755d9ffa0f5032deb6da7f4c7ecfd5bd996d2bacf98b3d66cd2d89f71dbb7ea7f6d7711d86db5759f576d8baf5f6cc4fd32d11b9fdd36d9fad9a93ed9d9fea7fd8b681d67dc46e8365bf53eb3e5fc83db5fa7fe63a9f97ff67bc0db6f56fb3fb92ebee41c9fb54dd37663b6bfa0da17e7faa993fac5f53d4db7add76c7f71dda0ed26db315f59f58758b2deedfe99d5bca9b88dcffdb708ee6f71bb (by decide +kernel))))))
    (s 159 (s 143 (s 155 (k 7 12 0x273af9f4eec763ec6db98edcecdbac5f64cb5953b75b82c5fdb9dace45daff5f3f49fa6d05d4ccc9b336b7d5bed67e9b69792369bba9ea1f4fb69792fa7fbb2ed675f3687dc1dad757f2874fb6c1d67fa5ecf7667d5bfa5e48da6ed7fa57f64ea1ecbfac5f43f9f6d0fac992f63fd9ce97ed6f6abbaddc8768b5df6b74c76d7711b2bedd7e43b31933731d6adcd6e23b6fa23b73bbbedaee9b71bb (by decide +kernel))
    (s 150 (k 7 12 0x85d86d6bda6cd5b95ed37ee767bd3ec4bd64c91ad76d5d3df9f6addc376576bfba2ec763dfc77693f05d7cd9f6d33a89927af9b8bea8636eadedf31f6e9b1cee27b59f8ed1dd5bfa867cd61a1b1f6eb3b2ba9b739b8eea87cfb2375ab226d536abb61ed6fe573e761b65fd44ea56e1b356d93ab5957697b (by decide +kernel))
    (k 8 13 0x4e768b2afe37b2bae72aea6dcef50bb1bb9de9eeeb3e97bb1e9efd575475f3aa1a23745d8bc7db4bd5bba6ea7e5bd99943a7bb5bed164becc6f07747a3774dd55ec76e576bfb6aeb574dbb73b2dda875abeb997f759d6ac7d89ff49d42de17623af98fb773bbaea66aceb17e37ed5973526df32fee93ac59b34474db6c5d61cf9b55dd76cfba87f6aecefd3f6b7da6d85d8dd4df2dddceeb7b2b96fb11d62dc6ed7f74dd43e9efcd7b2bd43da26d23a89f3dd49f44eb167cd9f6cc36c5d3df9574bf2d750f689b4fe9f6e9b1ced5776fb5ceaae6ad45d40c61d4fea26db32175276b9b67ea1757f24edab76bd92cf999330e5acabba4db5757fe47f61e9ced7fab391366db3deae7f27f2bd3dc87b40ebb64fda66ea3b49f6cc81f5feb0649dc76d2f705b (by decide +kernel))))
    (s 108 (k 8 15 0x11bd3ffc6f4bfe99b9bfa87e2fb1389fa9db3decaf68f66b91b62fd88fa67d8b6b7a37b1392bf4bda2c5ff8bd1b9f3567527476e23316d13a8d96f741b4cea4e54e9c7673711b56eae6d13a8d96f737b55dae7557b2df98d41bb0ed1661fcd6e73a99d76d2db9ad17b3feb0e4cd4bf54d1bb9cea27d57e95d54cc3b8deb06e63b1baebb2bb5cdc46df774bd8dfaaf57314750ba2fadf71bb92daaf6dfa95b5cea16d57b4bd55fa26d57a95b60ea36d0b0bee6fa819731f6d73ab9d44da5ee2767bd8eebe6e232af51b4df4c375db89ed87ecbb49f9bdd0769346ee97711d60ea36e93a95b4bda8766feb3973216e57705b (by decide +kernel))
    (s 103 (k 7 11 0x97d40d2dd86dd9f63baf9b9ced07e5bf25b3ddc8766fed5da4dcb6a5da37683f0df4ec87f41ec7696cd5b5afa1f50327664dceedebb53f96ed0767770db6aec165aea6692ed6fe5bf3b99370db90dd2f57ff2da0b476e93b0dd96dad75934eee2772fb82ed1eb8ed07d6f6b5d98c8bb92d01da0d25d92e9a6d9373bb5fecef627f31873f41b82d5bd1deaa63fdadfd174dee2371bb (by decide +kernel))
    (s 118 (k 8 16 0x2876632afd53b05da4fd6eb0c97d54c95faaeb1769376fb8edaaed6fa95fa4edd7d2befbb3cec16d73711b6aed2fd7ff1df97dae757f1af60b1b6cd7b059136b9d4bddb75235b763b2ffe976fba43f61da0daaf4bfe79d6ac9d97f6d5d4ec7fbb9da86d33aadafbf4dd2fc57f50dcaf68324ee0ba7bf3ce9efd276b9ba0ec87d13aa9a83f1dbb3ecc6dab72fd98d05fa2dd26ebba97a432e76834aee23725d9ad31d7dd98750f13fd73f05b9ddc9757feb79f7b2bb27ea19672a66ada4f513a999f76c9d95daffd3b6c3d64d25a93a73f54c57bcbe9aed2fac9f5fc93b55dcb6e27691d2acb7d35dacea5ea163ddaaf65bf13f50ed87e8b2ffd733eecfb6a1d90fcb6a5fc4fe97b3997feb99f774db8bddbf6dfa57b3fca1d3cfaa662d31d5cd9e75532afcf3aa9943741b82d11b80ed0764b705a7771bb (by decide +kernel))
    (s 128 (k 8 13 0xc9da5fd265bd25a43af5f88cb5f49ec4655d9f6ce7b39b53ef5da8db2752baabb5bdd36e2ff59da5cb5dacfc77e9b4deeb3b1dadfe85d3fdd3756bb4da3b721ba4d97f4afab7bb7fadf6b76a9d62dadf5171fee23741db3ed2e90cc9b9ddc6edabb21f8ed1dd6ad21fa4dd0756ff41d8ddcdf63b711ba0ec875936fba7767bd55d8ffbbec47e6b3eecd7a8bb55eaded0fac9d4edceee5b713b5fec6f6b7f4bba0c85d89fc766afa074af23e54d1bba2d4bda3d59d64dc6fe8b1aee3bac5ba4da0764320756b725d89ed6ecbfa7bfb7f9aed9373bb4eecef63b685d5aec7647dda7593a77b55dd4ed93b1da8f516d0fb41f64fcd686dcb6e73b1dd4bdc4f52fec9d54dd16d0bb21d4bda2e4bec96e83ac9a5b6c9d9ddc36d2772fb (by decide +kernel))
    (s 158 (k 6 10 0x57765ff65fa4d17d44ecaf69b713b9cdce753371bd96ea2e50d13b6adc9769bb13f8bca1b9bec4fe936f9b9becbe50ea4e55fd77693f319ab713b39ea87e93f1bb82dcdf61b1ef583aa18f7f2db95d6fbbcedae84fcdfe1b4afe73711b (by decide +kernel))
    (k 8 11 0x4b76571ffd2719f4ef2ffdaba7fb92e93ecf7725da5ecaeecbeabd86dbe6e23b3b96bb1df8dcf5ba4ec268dcb7d5fcaba2372bb88ec17527f119f373b957b1b96f713b3edc4f627b1ba9371bd8ecf5b8de96f51ff2bb88dcee8eebd7e37b49b95ea3f657f83b88da0f5f74eec8771dd7afc3767771bd55eafe95dc46cd7767b50ec4fe73f49d92db274ff5be8dfc9762f6dbb43eb27d43aaba3be69b50ea66d6f66dd6acd5d3dfaffd571f747b739ba6ec37e3b4afe57b49a27673b7dec4f5333565fda16d27751b82ebe649ed8764b70db8dd49d88dcafe37b3badbb2bfa4d3b927711a2771bd88ecaed27b2ffa4ec17e57713b3eddcf627b1ba9371bd9ddcc7657f11bb3dc4761b357673f05a5ff13b88ecaee9b747b (by decide +kernel))))))))
    (s 141 (s 143 (s 75 (k 7 11 0xabd3dc8da33a81b88d2dd8ccd5f5ae98fe57326f1767bd4fe9aee8fa8199332756b2aed1bb1190327ed136c9d5cf99f503ed5b97fa9ed6ba63f35ea7ed9f749b53eb3e95ebb754f4bed9f646e23ac9a1b6a9d82cbf9abab9b39dae7503eab91366db35ebb695ea9ed0bad591364fd86ca7f31ecae25fb27557689b97dbb74ff1af51369fb35ea7fd9f699b (by decide +kernel))
    (k 8 13 0x143ac9993b878b7719d59fa2f567326d67aa1b9bd9df4f7aa1fc3d95f5731efe4b13ecafb2bf95e95fcf767fb5fdb0753fe89da8e9a7e3333fe0b689d9ae8e7ea36a19ab72bd5bfc46d7f75bd23d2bd3df99ed57673b5feaaea4fcdeb4edcfeb7b35f9bdcd757f6b3bb9e96fe6f1ff56febfb60da7f57fb378c7ad596f27ea6da26d3fb37f4feafed67685b61ecaf56f69fa9baabb60ea7fe6f673bb7dd17677f3599fb3dbacecd7e77486cd3abff67fd26e77b05f90eb3f593773b55d31d62f93f59f6bfbaadd176a7b47a7b74dd55cbfa5f731a33731d67d0ddbbcc5d67d2fb45da6749fecff26e82fd4f6b3b27eb163fc9fb9bdd76ee7ab3a57a95d50dc965fda87543b35a9bb73b2ddb2757f64fd44faaee5b6cfd60d4fd4feceee03ab9ae765bb5fcaba33691d97ea3645da2f51beb3b3fea7ee6f6a9b (by decide +kernel)))
    (s 151 (s 75 (k 6 10 0x8eeb5640ed0759375bb96ed1ee8fab3d64d9aee6faf5f96ecb75eb751b40ea6659eb26d67adbb9dda3f503ad5b50db5752b237593eb59eb6b3d42dc06d4f719d35d21d44ca7b9df997567f2db76db574f7a07b80ec4ea8fcb6d37adb93f16fe776cfb (by decide +kernel))
    (s 183 (k 8 13 0x15bd44fc075673d6db333f49fa89d30dab749f1ef59fe61b2ddb17513eb399f216e5b6b3d7adb66b6ea2749f2274c364fd3de986cb7689d59d13d67da16e5b6c1d80fb167ad96f4f7a4fb42cd9b03dd46d67b01f62d35d89fb3eccbaedd2dda4758316e27d9ef59fec1d9beb3edaba95b53669b30ddc757fab591365bda5cb5d9bdafe67dc675dbea7967685b96dcdf5b732680fb167ada3768fac1f7ddaae6cd97ed2ba7bf55cb3d3dfa16d13a7bf30db274f7ebfb62e97e53c8fb50dc676d3e4fd4fd4db64eb3ed6badb93fe8f99fab5f60c37b2dda3f54ff19da0d01ba6ebb6d8ba9ffcdda0ef17aedd90fd4eb9dd26a5dd376cff21967aa9a8375da6f73bb (by decide +kernel))
    (k 7 11 0x7dea0e7aea2698ccfa9775bd96ea9f5eb701b76d19d67dd6f503ab3f80dbb667cc5d59ccfabb661b44eb6667cdbd80db675db6a9b33dacf59f327d67a83b76ea9e67c89dacd199b351ed4fa99f41fa674f7326d83ab391b6c5dadfaaec1f74bb55e9dfd8becf9eb33f67775db3becb7e03af5b6cd01d7acd9acf6cfdc1c8dd96fb07d9f51ed1773b95364fb (by decide +kernel))))
    (s 139 (k 7 12 0x39eadfd531f7697741d7dfdbecffe4fdb7faafd1f6d5da5eaa695dc065fda7f50bf4b91babf93f2a6d57a8ff5ae9cf5f72decff6fbd4fddbed3fb6ff5fedbe42da7f58babfba5d9eee9b673d88e9efea32de7ddc775eb286df7ab7fa5ecf650dd3ecfff6fd3fcb593f67fd88d37f3fea67d33aa9b62dafed83685d3de91ed1ba83b6ceb275db74fb3ffa7e88ecdfd7f6b3b (by decide +kernel))
    (s 163 (k 7 13 0x2d75872df5f7a99f62fc0634db5758bea1bb6ecafdb36c1b7dea0f5b774db5aeadf553437657536d1372bd41c8bd39ea67e57737b60dd3ed57aabd64fb0e96fa37603eedad36a7d61fa37587536edf697b47dcdf6231df6b7ac1aa772db95ed07d6fb2bf3fd9cf49f1efe9b72dd5bc4fd54c99b60db16d7f75bd13ed4ee9749752f6d5d9bdad753722fe6fe97a77741daceaa7593506e4b6edda6d41a0364fd4bd13d9bdd26d6ba97a77685b5bedee45d11b6cccfb (by decide +kernel))
    (s 155 (k 8 14 0x6dea3647fa3f69f705d9dfd06b7ec46debac1db7fc46ce7ed5d64c7bf42dd36e83ad5d64d4dba8dd7763bb11f5ffd9ed33a7fd5bdc47e5775bb62db07553eb7d60ea7655ea26d3f6bfd44fc776234ee4ffb06d6715eedf6b3d5ffd9f623e8fbadda9e3deade45cb3967a3bf3ddab93f67fb80ddbf56fe7ff47c73d60faceb7facf4ff69fb6cdc4f6a3f01a7bab5f4dea2fd93749d6afc0767b326d0b73bb8eeb27677721fa4d35a5b6b5d4ffad768369fd5afe0f553697a93721d59d5bb42eafeb7c97a7b711b6cccfb (by decide +kernel))
    (k 7 12 0x283b41d3dd3db7ded2e9efb66d67aedb88eb07e0367ffa9ed4f57f749da8fcee4fdcb7cffad9f95da874ffe9fd6cdacedb3b49f96fd36edf63fd23c8bd59cb7f41da3e53db17657f1dfa0d77d0fda675b3a779672ded07731d7ddbef51323eebba77f98ed4ed0bab7d96dadf62372bba6eadf6a7725a036bfbaddc3750bf3bdbcca9b96fcc6a4eceeb7fdbf56bb2dd64daa6e4bac9f82c85bc3d96eebbb31da0fc765aeb269ddd26e97691da0d31a2352750bab7fa9dcb6d7f6cfb (by decide +kernel)))))))
    (s 151 (s 75 (k 6 9 0xa9ed47e4be81d9bfcb7527356e3372dd86fb276a3b09f6adc86d93b4d91b527583b3bb6adc66db7b2df49c6bd6aea4edf7725a3b701b5fecb68efacf533f3b943357d27b3ba77b2bd49dd46d73719b76dc1751baada3b747d5cebb6e336d9b (by decide +kernel))
    (k 8 16 0x8eecdf633717d95ec068edcaf6b7689b55ec168ccc5f98daaf5b3ef9ba9ead763b6d9d8cdb3ee03af5f40eaafdb371dd7aec5ed13f1dd7afb16e3bb25d8bdb66d57f7df55e8be43fcded8bb0dbaddc6769bec198b3b68ceb66e8f6b3d46fc0756b665d59ea36deb20ed4f68bd15fc6753b719d40dcdfe5bb19f6adb3ec9f725d62ea7fd27f05b8efbe7693afb9f3b1db92d5bb55e97fd1f3d7e03693d50cfb9b374dd59cedb8bdb276774967ccc5f86da77573a9fb5fd51d9dc4fb4febb75b313fd4f6b3b49ec066ccc1ba3ebe6d6bb51f6aea775ab16ee5b6dbd49db6667dc66edf737d84fc77e6faabd27da3e8bda4f65b3e692d0db8cea67db7f19d64da3f527751b92ea4f6336cfba4ec77e6bf21d8ccc9b96fc9756bb17b5aec76deb6b9d45e9aed0324ee0369dd50fc6759fab3aa36818d7a93973749b4eecb6ddb667b (by decide +kernel)))
    (s 139 (k 8 14 0x59eb07477edb9436c996ba4bd40eb57cf76a1b23db0756f20ecf7a93a0336660fbeed6bad5d50fb1756b67bb7dd13f6aed366cd0dd92cc5baddc675935874676fb93bec5d86dcaeebf72bd3ed19d6aebefd6b076d6f2775ab286d8369dd40c7bd2ada1e6cd19d76dacee9f67ff5aeb5763b316d8bab9d62d6fba6da4f557ec5f7cda3ee5bb2dd7cedbfdb366bb41ead63deb07df767fb60ebefd2769fb6aecb7cd7b1db9ce9eea6da7f5abed5d54c7ff4cdb06d27a61d50dbe6d0bab3d60d49b60ea775676f5b80d9f765be4ff96e9e74f774db35e9fe35e9fe4edaceddb6bfb (by decide +kernel))
    (k 7 12 0x16bb21f9dfb6645fdbea9eb3eea7aa1f5fdcb761bf77d60fbe6b7dcb7527b2d98b6d9a33af9fb7da3eea3a7fd50dcb68cebb6d7f72bbadec66a0fd6f63b731d8cfbb6e83b19fb7ec1768b71db6cdd3ed0ba83f59facf4b7731d9aeb2696da17d67e7bb67facf57f6c5d3df9ffd03a81d42d99750316ed9f701d62c93b4fdd1f543af9f3ff9ff57f747f8ecbfda6db16e3bb1ddb7dd2766b53edb372bb90ea4f583f1db95eb076b7476d8b6d99f7737b (by decide +kernel))))))))
    (s 125 (s 122 (k 8 14 0x183ad5f6dd27d99d0df4cfcaf61bf3fd64fade87dc6e6ada2756ff49f64d2dda0fc8693ed2690d3db4cdc5ee93ad5f4ed17f8bec9ee83ac9a1f721d8dda274d3287557b1b9136c9ba8daaf507327db74cee3b685d86fcbfe7feb7d9bfd2765f71bb97ed6fe9b46fe5fa7bf95d3fb9eda27557b2ff9fec769ddb56e83b4d92f2d767f6dbb99dc46d8b6c3d8dfd37e8327f51f1ff56f206d872a7637f1bd9ccb5b64dc76e7fab5f3eea1649ea56d8771bd40cb7b2fe9b69bea86d131e75132d6e6fb2bd8bfc6ed0b6c9b88dc56e97b2dfa0fcff66b6d9b (by decide +kernel))
    (s 118 (s 92 (s 154 (k 6 10 0x13fd45cd5d2adaa661ea1e83eadeeb7f3392ba619531a6e5b72fdc5fcbf517f2d93b516e77b75917e9da57a91a5b727b89ec5699dcbf517f3ba2f4569fda4ee2bb1b95b46f53b6d9b (by decide +kernel))
    (k 8 14 0x3deb0e6cfadf5abb3ff88d8ff67fec3f6cda3f64fed5d89ed76ecbad587f73fb49dceedb3a93a2f68bd5bfd1fe67f1ddaefcae89d3bf87db0f68ff17acfb33f43ec4ee33b33f89d0588f73bb9fda5f663b31d96da5f553446dab67dd82dcef667f49f6aea27e57f33a23713d82d31b8ad8b6eef691d40eaa636dcef667f33d4ffc3e61ecfecd76d9d34c7fb32ecb7e7fe93b3ed9ef677a97b56dc57527e9db98ecaeaaeb66a3dcaf61fb3ff96dc5ee63b13f8bd3ff34ec3ee77643b4bece74fb681db4ec474cb67db12fc56d2fb2df56d05b30e9a7d27227d234474fb6d5b16dd86d87b17d45cb7b99ecc74ff687b43ed6f4f772bd8eeb57cf7669b96da1f60b4be3fe9e7cf7a83b8bd9ef62b27682ea56d876d9b98ecafe57ab7b93ec6765775ff82dc574fff3ff9ddcb760b356aeecae8edcbee0fa9df96d45f96ec16d2b4ff657b51b8adc5ed2774bb (by decide +kernel)))
    (s 91 (k 7 10 0x223b1797ff11d8bfc3ee2fb2fd93d27d8bda26e9b68bd44c83953ec3d33faff683177cf36a1b8ada27627f19d44ca1b98dd1f68bb35f93dc5f543a43b99e9dfe0f711d50d15b87daaee9fb0f89fb4dfa6e97e98dcbeef3b2ff87c69d3cc85f93ecaf6f3216d1374dba3ec6683dcc696dc8750bf2ff4fe997513f4fb42fd36e5fb31b44ea57d53456e2371bb (by decide +kernel))
    (s 95 (k 8 12 0x43f6eff27dafdaa753ff47b9fea37e2f727d9fd5ffa6c8dd50d13d42fa67d3f747b98ecfe96ecfe42fc66a6da17657b19f98ec4ed27699b97da2753ff0fd9aecfecf7717b6ada8751bec3f4fca1d49da3ed0ba39d44f8cf4bfe99b4fdcff67fb4da5f685d4cdb6768bf17b49da76e27b17a1f45768ff33b3de9f650fb668bd33da3fc5ebbd90ed3baa9a2fa5ff89ca1b8be90ee23b15d89ca1f6cd11a8f733b8bec3eec3727d8ed0f913ea1d8ada2f54343ed3dc5768fe93d6cd13d50dcfee1f586e2fa938f7aa1b46fa274cbe9db4ceaa63edd16e6b6abb (by decide +kernel))
    (k 8 12 0x5fd50fc3f543e43f3cda5767fed9b34ec3f4a3f078ffa7bb3cdab6e2ba79d42d9ff5c3f1bb4aea5fd37aa1a2b6d5b9aea1f4876d9a6bb3ff35daaed5366dd42d15f50e9cee27a65f50fa4e1ae9962ffc9f62b43ee2baa1a7718750355687ea8632dcd6cef69393b6abb83ecbf61fb15b89fa86e73b45f8afc1e9ddab6d93687d49c6dd43fa26d33b11d36fa1ed2f699d96fa5fe8fa69d88dcfee3bac3a23b47ba2dc6e39dc6f55b70fd3be986d13e89d4bdd1f513b41f99da8649ca9b88ecefe2f5de44ea87e1f643b3ee9f767f1b6d53f3dd9ffc3f69367bd49c71ba2ecffe3bb0fb21c83b44dd86d576c5b (by decide +kernel)))))
    (k 7 11 0x44ecd7e0faadb83ead6d27ab9b5cecbf693a85f97fc6ee5fabff96ecbfd0bb2ff96d3bb5cddbf65fec9f8decbfe2f15ed6b73fb3dda5769ba9fb93ea4ee7faab90ba7bb97d9ef5274fe8bdaffe6fa95f6aea16e37a85fa6dadecdbb1192ba39ba6d83f88ecee4ec9590b1eed73689b49ed1fd13b2fb5ffc474db2563dea16d7369fd3dd3bd3fdad6d2f701b (by decide +kernel))))
    (s 137 (s 116 (s 143 (k 7 11 0x87ea0752f257cf7b37f8dc8db82db3fd3fb35d8decfe76daaee37acfd9afa575db6abb96db0ee67b3fa3bb2da1f6abf9feaafe4fb37b55ea87e4b717d50f997d03a998fb737f82da36d17b05f87ec57cf7e81b99e95f4ef43edf3b39b55da56d6f6b7d8eebe7543496e93af9a93b1db8adaaee2baedaa3b2dd82fe06cd3685d9afd66d3fa81d9afbb6e8b631db2fcff53f765d8afce6e3b6adb64daaf60beb5b (by decide +kernel))
    (s 103 (k 7 11 0x3cec17d67f05d8df97fe37a6bb35ea0659db26ea7aadf61c8dd5bdcce4eeab7e0b2df557749b49d95766f2dfddbb1da336b7d4ad05b6cdc5f61be9dd8bec36e7fe7bb5be9efd83a6dda8f9eeea7b45b39db2753b74bba9ec17e1fb1dba8ecd6e37669d3efab759368dd9aea56d6f6abb96da77507f35d8bfcfe8decfe3ddc5f49f4ce9fcb7b55dadf51bf3fd2dfab6d03a9dd8dcadb42db26cd3af9d59fa16e1f73bb (by decide +kernel))
    (k 8 13 0x2376cbed9957ec3d4eea2650fb6655dd1ed6fad9f86ed6ed6faedf5beb66d57717b23ea1f4b76c9d43fa0ed1bab596ba9db16fc174f7b2db76fb669adaaee7769dd55ea77593f1df82d49b4eeb2753beabb9ddc56d67a9df61eb2766ba57b3bdcb766bea1b55dbb6d1bab7f9cec3661db66cbf6edd9fecdfd6f697d61d9fed67a85f64fc16a4fadf53bab3b96dadf527a9d993e7fd49d05ba4da77507f1da0f2776dfe93a0ba7fb9bdb2753b1fe8ddb2753bf05d3fdcfee77715b4fdd6f54f457df3aadf4efcced93f25d44ecefe6773bd8ada77d6b2aee77b1dd9bea57e77715b99e9de55fbb6d6f70fb (by decide +kernel))))
    (s 118 (s 135 (s 157 (k 8 14 0x50eacf533ecfb59eb57d3b16f517a77b5cda1ecefab9f4eeb2750b6b3b3ddacf573287567f159ab6b7b54ea2f693a4db8fdaa75332763bdbe758ba79d21dd06d4372dd6afb3f56746ed3b216df3a87d5bcb3bafec56f4f65db43ea17d93e99993a9991b11ed67ec9d61dacf6a76a9d62d3fdaecb7b53ec5756f6c9b3decfe96cb3b6ada375f3ac994368bd48cadf46c4fb54ca1d5bcc590fec98bb6abb43e957d5bf15d45d3fda5fc5650dc6754f216d876cfd59da76ecb695d5cfc5763b4fe3dec7645daaed2bb4bd9adc564eda87557e61f3cd2bd4eec76ec36c9dacdbe6ea7b2dd9edcb766b701b43eb3e59fb1695ea1f6bb6aba372dee83689b3dec5755b2aed93a81f55c79d4edb0ed57ab7b4bea5f4f76b78d3f35d3df9ded736e1b (by decide +kernel))
    (k 8 13 0x4ff56ff3fd97facfd5bac3b40d9ef50fb2fb64e9e661da76d73ae1f3df9f74f7eb9f5bda7764be9dd35d33a6b6abb3bdc67657e9dd3ddd7f54fa87b40d2bd45d33f53c9db61dd076331ee6afadeec3af9d9add0762bef9ad7f15d8ecf9d9add7ee676abb40ea7661fc6f593eb7bb9db0f503e87d70cc3f4edd8753bb35bb5ecd7e676abba4da86e0bb49fa0eb17d536b9d62c97b67eade3dea5ebbd90ee7faabd61ea565cdd26e3b2575ab2a7e83761b6aec6e53eb0ed2fa6bab7f1b99f71bd82dd076b7a9db9eed4fe3772fb42dd0f59feb7d42eb3ed53f61fa0fc6ee0fb2bb35ea5f67ff33b67cabb9adcb6ed7ab9dafdcb76a7695d62d2df8edb3f62b5afe6b753da9edaee036a1da9fde76c7e7bf48d53fb5dcd7df371fb (by decide +kernel)))
    (s 165 (s 143 (k 7 11 0x2b3b31f59edafd4f526d1bb21957f17b99ea77eb3f61a4bf1dd9dfa5f54f715a9373bd96d01b55e9df567357dabaa7b9dd9ef6bf2afdabaa7ba3dc86d93695d5cfd4f54f4f6ea7b15ac773bd55ed16a4db17517a7bbacea46ea7731b82da7f62fa93b4eecfe39fcff4cf6abba2ecc7e8fe8bb8eede76c7f31f98ecfe8edd4ee43b63d98daaf51becfd55c73b9fdd1ee5ba7fa43b53a9b4fee2f67bb98ed1fe2b6bfb (by decide +kernel))
    (s 159 (k 8 14 0x30f4efa77d5fdaaee8fec9d4ec93f55ed1fd57a93b5fd9fea9daff66b1efd7fa93f55dc5ed8bb21da0d41d61edbeeef71dda9db26e83b05b4eeae64bcbfb2feb0fd7f277e83b219ab721d90eafed7fa93b55da86ecb6abd6acd5da0da166aed07d87725d61eae6edfb25d49fcaee2b2aed87aab9ab761da0da4f587416ebf6a7d3ed25d8cdc5ee93693d5ccbff5fea77d5b2aed7fab9f49eaffd3b77bba0ec17e7baabf5fda26db3741db2faafedf597693b59b61ddbf587e93d4ffc764beb0ed736d5a6ba73d67fd87e836abbafdc9769bb7dbb2eb56b0dc5ee4ba8b93fa8bf49eb3e55da46e63b77db7fd9661d9eee8354ee5b761d53c87d53fdbed3bad599f741da0ea17573a1bbb0dc96e93b1db64fc16b3eae76b3acfbb0dcb6ecb6c5dacecb6d73b31f82dd874b731747f2afcbf735d67db26d136c9d64ea76e0bac997368dd49faaedc373bb (by decide +kernel))
    (s 147 (k 7 10 0x61e9e74772afe8bb17b49fb66a9ed07d57f67fa9ec96d57ab7b96db3ed9fa77db5c93ba3ee2edabe8ddafec5e49da2759f24e55da4f5435d6ebfb17a5b745b98ecc76db741927f31d49fd1e45dd3773f51e95dd4ed7f6d5d3cfa766aed8ee2fa93fb1fd26e0fa93f55ed9fe4b33ee5b69fb (by decide +kernel))
    (k 8 11 0x55ec6e2deade5ceadfd276bfd9aecaea8dd27d3fb2bf92ed16a0dcb6d5775fb55ec97d7fe9fa57f05da0ec97d7f749f5feb3e6cdcc6d43b41d49ed7fe57749b9add4ed27ac9d55ccfb9dda77437eabf4ee86fd57f73b5ffb0f59fab7d82d9fed33acfa6bb31d9ac95b95e93e4edaaed7f6d9b67eceee8f753d46ecb7dab719f82ca7d9dca7d96db26e57ab3d5cc7bbb7fc67d03a7bd5cdc16cff751d38c778f3b05f64c93b83edbf5676b3d67dcb6d3f65bd49ec97dabb33b55fdb6d3baf9f83ebe66cda4fdf3a93f3fdcaeea3ad5d67fcb6e5bad5f3fd9eed7f717b (by decide +kernel)))))
    (s 141 (k 7 11 0x12fd9dfc4753f4ef5b35dfe6b4fed5773bda0ecd64feb3ea9dc9eea7b1fba9e96e50cb3da9fcd641da57573e97b97dcb6e5bb3bd96cd9aa3685d97fb3f63f6b3d9fdcf7d33a99d42dadf5731e6e9b71fd9efd86a2dc46d87aadd62d5dd9fd59b3cda0f5432dfd8b226d2bad9ba0dc16e7facfd4fc5bb4fea5ee7fb3fd9ddd1ec6dadf67feb7d41fa5e97dacf507e97a9bb2ff96da7ed0b719b (by decide +kernel))
    (s 147 (k 7 11 0x2e760bec3d5ffc1751327ed7fad5f5fed17d7fad5b9adcbee6ba77f49ea27d3f71faa7683d6aea363becbfd276d5d5bdafeeb775fd4fd31d4ecbfb50ecb69add4f63f76bb45da7f68ff1792fb2dd2dedaf5176d5b92ea2e4ffa76d7f685ba4ed0682d07d96da7fe9bb2dfa4fcc6a2eb56a0dafee6b72bb50ed265beb3fd7f24fd3bb3f943779d5fed4edb3741b6cec16e03b2ba834b6e6ba9dd1fdd176a7b53daddcc6e0b72da3f6abb (by decide +kernel))
    (s 153 (k 7 11 0x54759fb3bf92ea47ee35868fdbe6d5ba85db0fcef6df69db59eb56e43697db5ecbe45da8752f4eed53b17f8fcabb6cea5f573717d55fa165cec7f557697bccd996e3fb2f92f1af67768ba03b1ff90ec069fdcd7e43b17b55da46d57b1da9b57fe7fe9fda4ea17d532fee2f72bb96dcef68f4be64fcaf57f745f43ecee9ffcef65f6c9fa3ecafd7f6d5b49ea86a3cd5f6aec566ced1fc2f761b67eb6768f6a9d96fd87e7f735b55dd06e2bab9fa3ed8e9ded66dab73fd97ecef67f68bb8bed1e95db57d0b719b (by decide +kernel))
    (s 85 (k 7 12 0x49752fac995bf05b82ecafe4b506ce7a979534b6d27b6ff8efcafe93ecfd9ddcef4e72a662ea5ee5b761d8afaa75ab6a9d62dd06d43b49f95e9f6d8b416eef665db9fa87eefacfa77731d9dfb6682dc97593b15f54d65943689d6cdd06ec3b018e71cf523695d6ced06d5365fd46e9ee9dda5ee5b735bb7e9efe2b527e77a97a636a9da9fa5f62f56ee5b71fb (by decide +kernel))
    (k 8 12 0xc3d54d73d97fb6757fea7abf715b46e9ce5fea16d2f57752f33fdc3506d2fa83d59fa06d2fab7973705b97ecbf45fe93b41cb9d4bdb27d6fa81a8beb7d5cdc16cd772fd41cc3d49c2ff5fda2eeb76c5d64eae6d43b15d54cc9bafdb5750bf19f5cec16eefa8d90b59f6df24f59f57ee2b6c3d54db26cb76a7d43f93fd9f2df50f33e64fc16b2dc57593f15d64fc16a6da26d07693d49ea26d27b05f96ce1b5cfa5ee776bfd50ea5e9ddd7f65ba7dd82da7f52ff5dd61fafec876b9ba6ea4f4b7ec9b5fc5bd5fc43b6adddee9ba9792fac3fafdd0760b51eea3b3bbb0dacf60be81f97eb27d7f276ebfac9f2dc99d5fdb56d0b72bb (by decide +kernel))))))))
    (s 138 (k 7 11 0xc9d82c85f4ec7bd5bfa17d5724750b4d697e9f6b0d41b3fea4e9cdb56e7fac9f99ea9e87db0fd3b693d2fed1f5272fed576a7d87ea2e4edb0eee76a1b49ec77d0ba83b4ffc174ffeb9f83dcc753be9fda8dcdeeebacfd83dd2fe1bb2ffa0dccee8fb3793fec9d67dadf69b54697dc6ed4fa9df98ed466aea16d432d6e97ec9da0daaf6834c682dcfed6ba7bf5cecd74efeb5b55da2f59327661dd6f67fec9a6f2dee1f73bb (by decide +kernel))
    (s 128 (k 7 8 0x99d5ffc3e6afcef67fe7bd3efcd6e83b41d9dda5f4f74b6cef67fd3dfa9eaded4e96dc46d6b735da0faff527643d9ad3bb9aec46d2b735d64f9e752f1ef5936b9b49ec6e49ea2ee6bb2df8bcb9d97d9eed7f71bd39fa06a0ec1ed03a97b64ea0e97ecd683d9eed6b685b (by decide +kernel))
    (s 83 (k 7 11 0x87d4efadf61f52fe1b1aee1fa97a7ff77d59c9dd96fad7e2f74bb3dda7756bb3fb87d3bb5aeb0ea3d3ff87c83d67f9ff56f73fd49dceed67b17a5727751bec9d9ffa4ee7765bb64eadf61f66bb43ea4e45dccecf7a9dd8bfcb7e9769dda5fceee23ab7d50d9a754345fedf67fba0ec2765b727a5f705d82ea769bca1b5aec169becaee2375fd88d17a5f4b6e7f73db (by decide +kernel))
    (k 8 13 0x50eaafd672e655eab63beaafd13735f64da7f50f1dfd432d6e1fb37d87faded1bac9b41ea7f42f6d5a63a81b5adab7507a79f3ecb5b92ead64eead6b5d976d1bb25f41ea77d6b6c9b44e9f75131eed93a9df48dcd6d6bab5d64dade34dcb6d03ad593b3574d7643d84c9d8f7737da9ea46e834d7593b35fa8dadf513705b98ed074f74d6e5f71bb4eead7513357cd7753da8d5b93bb3fb5beb57d3b52ecf7737d9afa776a34bee3772db41eadfd931e74fb2065adceed0b695d5feb56e7faabf11db27677f27da9f8ef67f6abba0dcef4d7357557691b9bea7e8bc85d64fade6aeafee7f67bb49dd9752baabfa3eadf66f71bbb6dcf766f4d7557e95d5bda2765bf3bb9fd9eee236cfb (by decide +kernel)))))))
    (s 135 (s 109 (s 118 (k 7 11 0x47eb5656c998efaa9d50da274b7e79d50ddde21dcaf5134af623ea1953761b8eea87e976abb3cecafcf3b2bf2bdc57667687d2bec6edab2a6d87679d42f9e75074b6e2321f65be79943689d4ad2bf44ec06dab695d95fd87e23e57d41d33d43da86d33b358ef6abbb9ecef67f72dd9dd07b8ddadee23a73d40c6193b33fcff216d0fa8193325ed3ba9dd67d9fe41da0f50fa5f887f2bf92d5bba4eb562fd2bf8cd25a6768dd42fa064ed49f41d1dd92d9fed436b3b (by decide +kernel))
    (k 8 12 0x85d86c85d96fc96d5bf31d9dfccf623695f5bdcc767744696ec6f60f685b5adb3fd33a83957a95b5bfc06d2bb45f95c57d3bcabf4afadfd3bab5b9ddc56ecbb41f46d17f59ec76e3ba95f99ecee56ea5634dcb6e2fb2dd82da6764ba6191b67fa5bb05b59da16d9f705d8ece1d44ecdeb2c69b3bec76e77715b74dcef55be95d9dc69b4aec46e4fb2d967e95d5bda16d0ba77d95ed17dabb37b4aca1b3feacfd0b733b4eda7750bf11a1ba819571fe44c85d4edceee2b731d95ea16e33b6fd9bfcaee63b39d9bfa5695dd6edabb65fa0fcdfe33f49d1ded26a0dcaee676a1ba2ecdfe67eb7d50fd6f557731bcaea669bf9f767fb61b84cabb95dc46cbba9793b25f53368fd4ec69d98d0db43fab6cafa878d3e89d34fc5752f227e730b6eef727d4becaeec36cfd99d4bb55dceed8b6f9b (by decide +kernel)))
    (s 141 (s 118 (k 8 15 0x3a762feb7a2fb53d5bfa6ee6b41f56ff01d5bfb3f51be998c76c9d67ea66cf76b3b42dc1f59f33f56767dd9efcce8bed86d8bab7f4ddcd639db3f60f2dfe33a8df4cc63f67ec5e97c7bb59da16edf6b7d83d17d5bfacee83a85f8bd3599f6a9b83eb0fd5733e4bdcb6e7bab3fb0ecd7dd347765b506e0f689d67fb5756773df80da17697a858bb74fa7f466e7774fd9ed19f9dfc7ed6fb3ff59d41d4deacf50b73db97dd4f65b75dda7ea5ed3731750b719b5bed8f67bf41ab773fa57753d44eceee8bf53d9ffae7d4f4f6e3f711b (by decide +kernel))
    (k 8 13 0x16bb2ff8bed8646da6758b6a7d55ea57ea771fba4edf7d57a89f46dc06d4fa85d4bfb17d33b3ba2f29ee23731d99fc76d87701d44f98f51bf0196775dd4ce9ee42fa36a2dcd6a9ecbeadfa17533f3fb9edc46e3b326e03a9994fac3f62eaa7513f1fb80cb7b9ddaa7623ac5f4bdc77623317d3b4c6d57733d9eeaaf513f3df62dc46e23ac9d9edc06e2f6d5b55eadf683b37f8bdcb765f6c3d9dcabd44d2fb4bdc1e97ecef5576a9d5bdcfee03725da9fcd7e4bb17b97cb7d4afad69aea2f663685b9ddc9762fe8b96fab5d64d9a6eb3b31993b05fa8fc96e5fb01b42dcb6f07b3ff5fead6aefa2fd6bb3fbaddcdf52bf45f96d01b88db3edc373bd64ea76d57f25d4efab6aced27e2ff53d82da16d93eb3da9ec7ee77206d9f6e9b (by decide +kernel)))
    (s 97 (s 122 (k 7 11 0x4c762b3065feb3ee2bae1f40eb3ed4fb0d93b5aed37707d8ad53a0fb15d4edd2766b47e67dd0ee2ba6bb55dc776a74bf62bb1db45ddcf687287583715a2f74bb9eea9fdabf2ff62ea9e88db27623457e2f72bb53eccfe034ae4aea768adb87d4fac594fb3db80ca7d60c81b47c8bd62fa6759f6abb88db5767fed5d54c8bba5fd27697e9ba5f71db50eccf67f685da5ccfb64ec56e2f73bb (by decide +kernel))
    (s 118 (s 157 (k 7 11 0x175d8afc1e34e89e67fa774bba85d55d65b8cdbe6cd3a858d7ecfd4bec7ecf7707ba9d8ef4af2afd57ab9aa7b4bf42d19b7cdce7573f19a2b745d93fc562de9a68fea56d0b566ea7a85f97dc7f60b707b45de0f65bb33ba4eae7693f4fb45ea16b0ed66e7371fbaced2ea5ece6e3373fbb1ed27d93a6bf53d2fb8ce9f753bf6ffa4ddd6d43aa7db2da874bb65dd42fc9e9edbe6d0ba6bf5cec17e93f39a3f707ba7edd7e8ba8594f4bee7f72bb (by decide +kernel))
    (k 7 12 0x18f5f3f2fd8adb3e47ea764ddcff52fb1ffa9dcd74e7b6bf9ffc7ee8773fd8ffc4635daaeea7b1fd7cfc9763f456d1774bb42ed4f56fea1b33e9a7d0350631d5fba0ecd69aed7ed0f65fd4af9cfd43eabb82ed27e3ff6bda2fd27d43735f97d6bd9cd11b8add4f66bf49d8ff9a6e5bb05d97d49b42dcbf68be81d55c4db4eea56ea7a57f99d49f92da86e0f749db1fae769f76bf88fdb765bb45b96ec46a4c3fb53ee3ee83685d53fcbee7f72bb (by decide +kernel)))
    (k 6 10 0x13bb7394fea7d88da0760f5464aeb274ff73fdb1c85f4aca7b53ea87d3b715b97ecbf62372da0373bb45ecee8afc07e77b2da2333ed37b0dd8bdc37663b3bb9fdbe76e7f2bb53d9e751b217cbbb35f7cfc569aec1ee63286d3b733b (by decide +kernel))))
    (k 6 8 0x45f56f23754ff17f88eadee5fac9d88d33a2f6a7f6adbd6d1bad5f33ea06d4fa99f35ea9e4cfcbecf7711d6aea86eb7aa7a5f6b9d36e9ee45cd5b9dda1ee4bb53f54eaa754329edab6b996f6edb (by decide +kernel)))))
    (s 131 (s 141 (k 8 12 0x193acff46ea1759ff35b9aea17d9ff49d8adb26e2f72dda3eb0e6cda77593f15b8edcb7557eb5d5aeb26e77a89b8adb662dea168ffcd7eb7b4bf42ea569add4762ff47a9372db67dc16e6bb4dd42fd27e0331664dc5fe5bb5bd96fb0ee5bb4b8ffb3bf5add2f62b68fd54fa6662db26e3b6f5b8bebd7e63b3bb92ead69dfc06e2ba8fd42dad7e77ecfb9decd759f705b39ea264eccff80d49f99ec97603743db1d31db4da77593715b9ddd06dc36c9d47fb6e41e9ffd6f71dd9ad51f8bdd0764f21764b753da0fc9768f719b6cda37633a8fb64ed07e0b386d93ab7da0da26e7fe8fd54eadfcff74fb92e96f697e85b64fb3ee776e9daceaafd87f35f82dd2f6abf3bf80fc17573719b8fdb3f5b7b73bb7eb3ea5dc7f553ecfd33ddbe55dddfe67ab7fa5d4dd61fa5eedfa77d4bdaaee8f67fda7fb3e9ddacf697eb3d74dc5ee5b6edb (by decide +kernel))
    (s 109 (k 8 14 0x97ec8697ec96d3baabf60c93b5beaafe875175f372db3fe93e8efbe764b71dd8cd51b3fed1ee776c9d55fd9751bb1df4ed8df4bfe679576b5b7adcaf64b497543761d38fa568efd1f64b73bb55ed07e2ff21d90ec5ed3372dda8cabf67ecc655f9a6e3b6f5b62dab7583477663b2ba0b749b86e9ffe7770dd9dfb86d6fa9dd8efad6d6bb51f86cc9b7adc56d93aabf59ce1a0372dd4fcabf8becb7d572dee2fb2df50ea06d3b2ceddb719d55eadee4baa1f3ffaced0ba8ff47ea4fe3ba8f9436abb4aea87557a93f92dd96d27b45a3bf3bb7cdbd662daaf56f2ce70cc9d7adc06e8bb3b90bee1d49db875933d6e2b73fb8eebe65aed27e4b1a755ba93b42cf9b62eb27ea7b5d9032d6deb6b5d64eceed07e5fd49fcb75eb6abbaddb3ed3fa93d67fa7e67ea7ea5daafd8b72dd67eaaed6f6edba4eb27557b1db7adc6761b4eee2b727b (by decide +kernel))
    (k 8 12 0x4b760b2dfddbb1fd82fd4ed0369d90baedf8beb674ff206d3fa9dba4d9c6ea7a8193b3b7e4b697d76fae6ddbb19f82cedd5cfb26cb7eedd5cf9ee4bdd8764bb15a6b735d50c8fb9cec7eddbeabb55ecb760b516d27ac9f82ce1b86e91fcb73a6e4f75fd5cecbe82dbb7d27a8fd42dbb7dc36bffa2ec1752b2e6ddbe97b43e97e8ffa87ddbeabb82ec568eeb66d3bae1b49eaffd7fb49f8fdd164bed7fd3ff35dafea4fe4b6bfbaaed27e6347eea76edb93dcaecb7a6bf9dfcae8fec975eb316d3b2aee5fb2fd9aec96e3f3b6dd3aabf95d17b5fdcaf62bb3bb70ec57dd3b17b95cbfb9febb7d43f15d9ddb3f53b45762f6f5b55dd06d57af9973b3bf9dec7fd576edb8cdc375572675933d6df34d765f46655ecbe9dd25b76dcb6e676c3b (by decide +kernel))))
    (s 118 (k 6 9 0x4ff63346f60b689d9ffb3e55dcff55746f51bf05b3decffd57466d6f725d8dfa87543b118e7e99d42da36e37f05b40ea87e336b3b (by decide +kernel))
    (k 8 12 0x92eacfe6ba85d92db3fd5b6c9d67fc97e0b695d4ed33943715d8dfc576576b5b5ae9ffd1f2cf51f2875532169bfcfed03a9d8ffe8f8f7b49f50fcb69fdcf6d4f71dd64fa4f60b749fa5ec1755ba9d99368fb9fd3bb8adab7593eadd8dd4dd9bfc6e82da37d5ba958d372db56eb27d0b681d42cadf9bec17d1bec1b49db3edd3699d62fc57553701d97eb5642dd07603e7ff40ec3667da36d67681d61d1bd96faced0fa7ff53facfe67711da6fa4f4dbf2da6f4fed8b6a1b93ed6f49f65fd44fb27e2b71bd44fc57d8be8fb64ed2fd33b4bfa5ed07d33ec5b64c55b5bea06d9f6abb4eed2f513e81b86e93f4ff207d1368dd46eaced3b733b8eea1f59367b98b6c9da4ea07e374fed03b0da3bb3ffa5fc6ecff715ba5ecb7d1bb33b86eb8766ff4bf3dd8fed1bac9f84c55b64ed069decce2ddc4640db3ed6b6f5b (by decide +kernel))))))))
    (s 121 (s 95 (s 118 (s 135 (k 7 12 0x27768bb1fd67da5f65bf49d8fdc969fdb0ee33a8fd92fc665edc67623733d9ec97d60c7bd4afaa7d2f4fee93719a9fb1da7ff39b8fdae6ce7b5bf4bfcbf693b45f96dcfed7bb55f50c8dd5ed5bf47dc96dc373fd5ceb2753b286ccf69dd3efaafcfba7bb3bdae7583a7dd9fdaaed6f747d9fec7fd73697b53d13b (by decide +kernel))
    (k 8 12 0x4eed4fdab1ff557ab7ba2dcaf5f7386ea3ac193ba95da4da4ed2fabdb88cb9b8bfa7752fa93f8cec5e5edae6e5f725d3fecc7d1bb1db4dda6f543b4ddbbdcb6d87697fa6ed8e60cb9f5bdc7fd73ab9d31ea6ecf7a61d31fa6ed87697b70ec8f57beb9ba3dcbee47b1ff8fec7f65b26ee3b72bd70dc5ee67749d88d17fa8cd5d8feaaee8fe979436a9d55fadedf7a8ff97ce1b89eb574ef697a5ff31d89c7ba27b678f71ded6f3ef68bb1da57697b8fdb0eeaba8fa274d75f7755d92dc4f62f24fe2fb1397b72fb95ec47e57b1db3eec16d6ff05d39fd6fd2baabb92dc7ed7373fb (by decide +kernel)))
    (s 112 (s 83 (k 7 10 0x357647ed5d89e9efce7697b9eea5fe2ff0dda6eb769edcaee2fab9a17737b5cec3685d2fb7aec46b3fa6fd07a63d4ddc2ee8fb5dd3ddd37e23b0df6edcaee57a9bd4dea5ee47717b80ec5f573709da7fc36e5f733bb3ed6e8be9cf6b767bb31ec5e4dda274f32e7e1770fb (by decide +kernel))
    (k 8 13 0x95e95e86ec6e3bdc9752bb31f7ddc3ed7ba6191f44f5576b3d59ecaf63753688eb264dfccee7f623b2bda67627aabb3bdcdee1ba7bd35d1b8dff479ab6f9d47dc5ee6fb17a97e95d54d95f533f1bd2bf9ee64da674aff37f88da16d1371bd4ffc6f6634fee37b398ef685d47ecce9fdce75f3717b49da3746ff35d92c97b47eacec7fa6bf86ea4ee4772bd47ec46a0d23b8ddd9f6cfb4bbaad4bd8dc6bf35ed6ee47733b36e9ffeb7a9bf89d35fb9e9afcd3a93b91dae76b7496d2f733a7f68dd86ea16e5be95d91ea16e2373fd8bfad757b46fea3f2591f699d42fc4684ea17d7b70db5eeacecff74bd3dfc2e92ea3edaba89d47c85b86da4ee6f685d6aeaaea7eb0e03dd46e7fa85f33d179abab992f65fb99ed8f657a9bb9fdc96d0ba85d96da26e67afbd86caba7f695d30fb5752f70dd42dea6d0ba99f5ac85d5edd46e1bb3ff92d9fee5f701b (by decide +kernel)))
    (s 110 (s 122 (k 7 9 0x2d74f3eb98f7b37d1cd9e7d0bab9b6adaa74dfaa7927246d93739d88c79f8decde30ec06a2dcdf637f1f8ff697d97db26d93aa9b46da1753be85d32fc7fd6f663d3bc6bf87f9ef667f01d42ec46e3771fb53dc7f63fab9b80ec6ed2f767d98d39d98ea46e3f71bd4ef9f6e6f699b (by decide +kernel))
    (k 8 11 0x61d4cecb6d9fb3d93b446e33b33f85d2f8d7b31927a8ff49ecc6e17749b99ec6f617737f4cea77e63711b9fec6f46ff63b3eea1653c9d8e765bd49d1bd1bdd8fd4fad5f39dd16e7fb2bf5bec6ed4fa89d5bd92ed4fad5f39dd3ee3f6b9b9bea47cf7b0b8fb691d64fa5f66fa9bb32ec2e3eda66e5b6b7d3efcffd9fab9a3742f67f737b88dc6f513f1bd44fa5f637e93b32da274f7731d8dfbe7e1f197d13a89d87d9eecfb73fd8de9dee63af9f8dfc6f61f737b64ea4f53371bf4bda46e3f713b35ec3e53fb3e42fa7753ba79b7ccc98efac9d42da66e5b699d9ffd3f637b3df4ed31b87dc46d3ba85f3bc95d3ffaded9fa97bb3e9efe23b31fa2d2bb99fa5752fa99b3bf9cf4f74c6a2d2bb8dda9ee3f6c3b (by decide +kernel)))
    (s 135 (k 7 11 0x147d91d19d98ccfb7de95f54f176e67695d53d13987661d42fae6d33b2398be9d92369dd4afa9e61fc4e50db3f667477627246d0ba95a2729e61dcb6e63b37fa5ed07e2ff23f62dc2f4bbb35a6f709da5fc5ed3b67bd91ea5ed9f685d31d67f4ce95f4f7677b9aeb27683717b53dbd6d2bab98e7f39d33fd4e4ee9dee27e85d4cece6d73747ba3ecff4af731d9ccabf8dd13b9bda5751325ecc7b67f2be9ded4f71fb (by decide +kernel))
    (s 153 (s 80 (k 4 5 0x5dd4dfcc7d2fac9a733d6d33b19a6fb17a7371db (by decide +kernel))
    (s 47 (k 6 9 0x30eaf7e7fa57b53d77d7dfa6f4c7697b97fc8f50ba97ab7697d95dc5ee73b59d84fbd68decc6d0b65df86ee3fd37f5bdadec6e8de8fed376f5b91dd6f573a97d84dcaed27737b (by decide +kernel))
    (s 168 (k 7 12 0x137b37f8bccfd3dca7b3decdf63f48fd13ac9b4dda5ee3fb5ba2fe9bdb3fcdfe47b17b85e9ee53da16cf7ac397bb1fa47ec9937697bc0da9f6cff47a63a9bf9bdd76e47abdf7ac5dd91cc9a3f739b9bed77d9fb39b8fecde5eec27deb08ee9f777d53fc7fdeba5da2f673b67ea17cd3e91d98ec2642fa26cf772dd8fd23f64c99b4dda4762fe7bf3dea9fd9f685d3ec3999325ed8761db95ed9fd4ff1ffa7eb0e97dd3f663b23fa9d2b937737b7aee7fe03ea78e7ec3a13ac9d39d9a74db25ee7326ee2f607b (by decide +kernel))
    (k 7 10 0x1ef63fea7fa4ed1ee33b2ba8bb1da3f717b5ced3fcc7a5dd36da6ee6f71bd8bec662edb263dea1642ea9eaadc8f533f41b3deb26deb6a7d4bfa6f59f6a7d91f95f50be918bb67bb5edc6754ff378bbeb9d1bc9ba47689d3dcc9b8fdb3f6634fe9aea6f71f48ed7b69bd4bfcbfcf7b23f4dfcdeeb7b17b7adbef4f7aa7f9bc5db27ecfe2efa6fe47723d64dc7ec67767b (by decide +kernel)))))
    (s 159 (k 8 15 0x15dd85fae75f748e8fda8757b187e37abdf67dc4f543b31a7371fb42ec4fcdba85f4dda4f573705d98fc4e50ec4febb713d98d39b8fd95ed73ac3a272574ff30fe2747ecef747b4de9f69cfa6f5eb4e7cff6f5d37e88ee17f1f89f713d7aec06d43af5a27f0bb62ec7ecc36f9d5cd1bd7add9f52b20f4ff0ced33a93d48dbe6d73b1bd7ad986ebb71fda0d23a13af5a47acfb95ec2e48fae609dd76debaa1ab7aab85f71ddb3d956e17b1df98dce6e9fa5f8f7aa1f89dc6f5eb6b98bfb67d2fc69bacec8e36da6ed0b657b85ea86a7fc77617e5fb50e9574ff54ee17f13b3bdcdee03afbf61ec2ed67abdf4eebd6d13b49fa4eb16d436f9a9769dd61d0bf3fd35d61fdb769358fe27f47ba6da87627b1da3f67db9cdc5ee6fb0df2fe9ce42ea363dd51f4ddc06e3bb2bf49ecaf63b6f58e7689d67c9bb4aeb0ee3f697b (by decide +kernel))
    (s 165 (k 7 14 0x46f6274275871afd2faa7b62d0b97bea7d85d35f91ec869edbd6d23abdf84fcb763b72dd48ea769adbd6e6bb1da6baf5bb1fc8f49fe7fa9f6a7d4bfb0ec0f751b85ebe6d23ac5f3fec2ed43717b7aed8e8bed3ed2fac3b37ecae8bd4ff4beb3e61d81ed87b0b9436f9a5f691d49eae6e2faf5b97ea9e8bd17d8dc37bb1dc2f573ef5d50dd3ed7baa7d9ef9df523f1dd98c7db85da86e27737b (by decide +kernel))
    (k 8 12 0x167d50d35db3d37f85ec5eecfaa1b0f637ba3ec7fe8faf5d91dc5eea3b1fa171ef537737b27dcdf5ebac3a2f67fba9e99f4ef51fcefb6794f71fb80ec5ece772bd67ed1ed73af5943b13f7ac85b9bddbee3fa77d7afc8f59f216df3b35daafd9ee3f6a7ba4eb3e9aeb3e7ccc3f89d1fba3d9974db1b752b68d927a77f3ed9df52733e3be9a76a36c9db3db16d236f9d89fa47d731ef52759e4fcf5b30dcaf53f4af54f6c5d3fc77b42dcdeebb701d7aec7fce772bd8ffa9fd9f30ee03b0dd61db3f50ba91aa3f01b3ddd1f513b37b4ad23d36da36d37697b (by decide +kernel)))))))))
    (s 103 (s 118 (k 8 12 0x233b1b97ba5ff5bd19f5eedce8dfc96e4f71bd87d0fd92dc6f64ba6ba6326fcc7edba4f74fb53dc3f51b477d6771bd9dec6e47daf74d7697d91e93f52f733b9decd751bf1bb64ea5e92ec0648dd4edab49ed3769bd4eea36d6fa97b8edcef63749fd4fa9bd53c79b87dc6f64fea7a0b71bd47c79d8dc63f4dda5ed8771fb4ded4f63fb3ba7f747b96e97f53f1aeea7b7b937727b4becd7683b25f64dd9eecfb3fa8f69bd93da5f64ba6d937f27ba9da06e4fb19f42ec6687db56e33b19d87db264edc6763fa7d98b47f5671bee0b751d87cb7d59d19b46dcff58beb396fb279376c9b5eeadf4fb6a789fb1fd13d53b4dda5ee37713b (by decide +kernel))
    (s 106 (s 143 (k 7 11 0x91d9bfc6fcdfb37a3749ee1fb13a17f1b8774e761ff0bd87f9eee3718ed4f65bd85c8fb93e99f4fb685d9bfc3e43daced67aa7f7aea5ee3757f6b3b3dfa9d0fb44ebe7e37679d8dd1992baa7a1f73bb93d9aee9bb47a4fec1d9fd23b60ea0643ea463cdaa767ff278df705b37ecb696eccee372f7497f27987b1bb31dc17647ab1d36d9be27dcfed2f69bb (by decide +kernel))
    (k 8 13 0x5eec9fd7bb67f87f98fecfb8fd46eaf7ecf727b31f99f65fef5d91fc9ed1774fb53dc3f4fb26e4deb775eb74fb93fd2f6b743fe4fb5bd87da16d0f6b3b59ec3fdebab5a7ff0facf767d3dea1fd6770ff53dc874d7e87a77f4bfa9c9bd9fdd1ed63ab58dfb0bf2de9be4dfdceecfb7ba4765fb49ec6756b2f6df36f5d87dc9ee27719d41e9efe7765fd49ec6f67768388f713b8ced6f6b7b19b96da0f56720f4f7727d87ca7b9ddcb74f7f2dd85d9a7507ea7967a85f87dceee2772dd45ea4ee3b687b53ea0f627ec1b2bec4fd07e8f97b691b59eacf4d3b27b9ddacf567a6fb6eea5e36fa0749fe6fbb6da4658e9a6dbbab3f42dcb6d07a69d40fc0764fe6fb46da3f633e69d86da5ed7b69bb41ea0f53725ed83e69d4dfa5fd1baa7f41d0fb5edcff663a5db40c83f3ceb76d07a85f4bdac6deb737b (by decide +kernel)))
    (s 108 (s 130 (k 7 10 0x4bf65fab3d5bfc9ee9f6b3d93eacfd37ab3f8dda4757bf09d8dc85b4ac8fba7dc96d03ab1f3ef95f64febdd40dacee27727d93ea3eea7f27d39fa6fef7f53d8efcfeaddd16d53b13f4dedcfe6bb5fb93dc6ee3f6bdd46ec66e3fab3a33b09b99ec6699ec7ed7ba95a4b69bb93da4763fa8db8edac76a7b3fa3f681d42facee27737b (by decide +kernel))
    (k 8 13 0x223a83d9dc9ba13727f9bfcc7627713d8fdc6f64fa9da2327f64fe81b89ec4f50bf45d93da06e4fa9db42ea47d3746ed336b3b42ec6fe8ba7df32fc4ee6fb13f8fcf5b3eea3654dadecf7a81d46d41b89fcb7683b13b7add1f503277e4b6b1b6eda77637267e4fa85a4fa9db40dcdf637507d33eb7b92ebd658ddef67f44fd37b09f93fc2762726fe7f737b4dec4fd3b73fd4dfc6ed1b71fd6dea0fe13b33a7f4276671ced37737b4bdc8ee8fb27a67a8dd40cc1f88ea6e4edc9eecf6b7d89fa9f58771191bb1db47eb0fd7b68dd53fb0feab665ba0ec9fe6fa97b5efab753b2b752f71db92da6f69bac3b61ec46d2fb37d47fa5fd23655d40fa0748ff27f41da5e4ddaf6d2b719b (by decide +kernel)))
    (s 110 (k 8 14 0x26fa81da2fc67677b45b2ddc7ed1fb01d40da16d67f19d87eacfe6f68fd9bfade46ecf7603206d3b2ced0b719d87eacfcffe95a6f711b40ecf7533681da4fa6659da17d0bab3f58d11b98da6ee17b27f42c9df56fd074f7517497e79d30c7bb85ea06d0b6b3b58ead62dfa0ed27a85933e3bd4cf97ed071075073e7c83a839036b5b88ea0fd6bf11d82dac6cb7b1ff82ec9f50f2d6e2369dd42dacecfb737da2ecdfcb747ed0fa81f42dacfd23735d59ec96e7fb41f5bface96c85ba0ec9fe0ba7f92b507e7f711b4ddc4ecbbb0ffa0c8f923f01d42fa66d33a81da2ea66e4f69db53e9b7533e73b39ea564cc81b5bdd274f3e81f5ada9f4ff1f768b655d3ccc990371fd85fc4647dcc7533e9db58dbd6e23a7dd89da3f63f713d35ec7ee4fe8fd43dab6e03b1ff27f9375eb18ed4f6c3b (by decide +kernel))
    (k 7 12 0x17bb3fa5f417647b45d40dc66e4f72fd8dec7761b46e97dc67663e9da3749ee9f6a7b8decbe42ea1fe1f69dd8decf7e9f727b59da5f6234fe39ea374e7eb7b2bc69d43dc3ee77ac5f9ec83f59d2dd87fb0765b4f7503719b4ddc9ecc3a79f5afb17507eb392372dd48fd4f65bf0ff88ecb699da6ece768f97ba9bf92dc6f67fb23b80dc76d27ac9f90ea0f52fa9bb9fdc8ee23f41d64fc36deb737b (by decide +kernel))))))
    (s 91 (s 143 (s 118 (k 8 12 0x4dea6f52ff05ba4ecffe77f13daddc3ed0bb31d95da9e4dfa5f65bafba276fbd80dacf633697d9aebeed8bb19b98da46df7b27f4cecb760346693da46df7a77adf21653ebee93da7f52f6c3b32dc8760b29f63369bd4bdc3e39dc6ee73a6df45fc1764b246cf3b35f35e986b3fd57ccb719ab7b3fa23b39a8b7358cbf0fb3cea27d67537637f3f93fe97b82d9f6d13b05f93e9e75136fbb35e917cd7afb93ff4db35e9f6d3fb1bf82d0f913697b4adae6d2ba89913a57b93eaf63bdd4fcd7a77a6342ed73f3fd44ea1eecf59f657691a3b73fd4bc6bd3bd27b5ed17d2ffa46e276abb (by decide +kernel))
    (s 108 (k 8 12 0x137d55cc5f46d2bd3ffa16d73b2bd9bca7b4dcc3d7ac61b9ded7fe6f216edf68dd3ecb99131f75676a9b8deae682fa674dfeddb5eecb7d37e57d4fed26e0beb9b4bda5f6232f763beb9b91dacf62742fd53b1bb5ceaf64ddcded23abdd5cdaaee7f69bd5cd05d6ec99f8ddce7503eb993f17e2ddae76a7a6bd60dceed67ab9d35f9bed67a5bb8ddd7ecd7a9b937a81b60eae6d2f74dd6efcff60b74dd50d9df4ffab3b85da47567f3bb50ea3646e97ecdf29e5ec9bb9bdcaf51beb98d7ebdd3bdaaee4f75bd91ecde53da074fbabd92fa85b5cd9aed1baa1903ab9a47705d95fa5ed37733b (by decide +kernel))
    (k 8 13 0x4feae76b7b0fd8ddae758754ec77681d5cc9fb35dae7567723d9afa67cfbef5d54e9f6d2bac9d3bdc06cff67dd9bec6e7adbe753f42f63769fd91ea7e35d97e9fdae6d27667d31cb9f43c9fd7ad27d3eebd6ccdc4ecbf745d88ea6639cf5b31ea2ea9e98e1fdc4768b27ed7366bb44d996d63ab9f58ecced63ab998746ed13ac3a37e47ba9eaafe8b4fe44ec07513236e9bab1b8dda5f6474efe37517667745d9dcabd93da26e4fb05f3efac6d73727d9fcc3b35d9f7573eb3b95dc9f5f342ea2ec9636dc9f5f3e85ba2ec2f66f6b1d9ad0fb9bea1751b6b1a376f5b93ec6eb9d0f9876a7b (by decide +kernel))))
    (s 135 (k 7 12 0x24763ba89f7ddace98ecff633af9b44d37f39da6ee6fa81a1b507d37eb1b44ebef5f7a89d53da16e37b2dda0fa2754f685ba3dac6dc36fbd59ec475eb666c9f677d35ecdf5f3eb1937677f4decde45dcced73b3bda3d49a376f5d7ceae6eb76a1d7afae69bdcf6d4f727d92ca7d8dd31b8dea6e92eae6eb76fb94fa89d53cb9b44ea874fb5b6d4f26ee6f70bb6eda9f573ab3b8eecefe4b2e7d67f19b93eaafd2bb11f5ecb9b7dda2752f4ff6a7b2df9dd41b8cd1bb3ee9a69dfaf65cdd074fbe89f3bfaaee276edb (by decide +kernel))
    (s 139 (k 7 11 0x97d59d23da7da7e8de9af53773fb37ebe7657e7fb53da6f6372d7d43a7fd50f9ced73216d63665d32ea9ee03a8194fe6fba7fa6f5674fee9fb27d7dd9975032cee33ab3f53d9fedb7713d35fc4f4cb767967a6bd59d23b4bdbd74ffb2bb7aed3ee4746fe3bac1983a6fb85ec4fce7b09b7ac7fb9bda86e13a85fb3d45f39fc9750b206d63ab3f42fae6e3366bd46fc9f533e8798b6abb6cdc4f593327657f27d32dc6ed23abdd37c93d4fdbeed67b19b5cd9ff64fe7fd95d9ff617abdd48d2db9fdc4ed576edb (by decide +kernel))
    (s 79 (k 6 10 0x4ef4ffb6fa3770b9b74075c3737d3ec7fd6cfb6ed6badd9eb6ddd70dbb7633e7dd6edae6e576bdd76fc6fe03a81b5eebb7d736fbb80e9af52feedb3becdfd73377e17713b5cecf7e03317573ad9b40ec6e80ddbee57adda176b3b (by decide +kernel))
    (s 63 (k 7 12 0x1f7a39f6cec0695d97fe7bab3d80dbef5db6e1b61cedd6cd47f80eb667adb0e64ec067afbd750f366e6f665b58e917cd7e5ffa2d1bd53dcafcdfa97a63b05f76fb76a2dc4ed4faa1d7af97f69ff09b41da9f627376e67a7dd80db86e6f673b3becdf54336f4df6a7b58ea17d0feb3b43eb6e70cfbb40dbd75c35bf5ebae1a6f6e1d7ac5fb95d9df4bfa77a8f6e1d28e9163ed97fddba7df3bdcfee2767dd62d6f9f76abb (by decide +kernel))
    (s 159 (k 8 13 0x2576cf4c655f9dfcd7b01f40ecc69bfc2edb7207693addb4bcd9b4ddae74cfa6b98346fedf737d85daced67b13db3ecaedbb6c591ba9bf95e9aed1ba9bfa4ea0ed67adddb3fcaecd776fba3d37d89ec16d37a83983eddb55d0bb6cdb074efb0ba276edb37ddbf4d742e6dec6f5b75becaff0b9b3f6fd6eec2ed37737b55eae65cebd696d2dd58dbb680c57bbdeaafe6f42ed63a69d6cdb674d770b93772bb5ceb674d7ac1b8dfdbed73ad9f60fc2ed6772bd55fb676eff1bb6ce9bf55770bb8dead758b227ddba7db55da4ee2765fb (by decide +kernel))
    (k 8 13 0xd7aedd49dd2768f6fbf58ea9fe7bf67f91da4750ba958d3701d70f9aedb7a77a8f737d85da0ed83b0bf6efb6f65b42f5836d9b96ebb7e63b239b3691f85ebd6e37665ba3e9af61720ee9729f64769bd2bfa0fe9748ea2db77637aa7d6edac758b36ee8b6ddd95eb6e41db06e6f673b42eac757b416d83afbd98dbb6e37ae1b58ec2e6edae6cd7adb973ab3f35f95f66f5bed0ba65d2ffa36d4f657d2ffa0fd4f4afe8f6d9b95e95fe6feab9b3ec5ba3ec6f54f731f35ea9e95fb06ddb6b3d6cfbb66ced1ee172cf6e7e9bd6dc77b53dc0751ba39f50d239b36c1d76dc0754feb3db7dc2e6cfcdeccb6dbd41fa3752315fcbfb0bb4ddb0768b08e53d9cee8badbd8ddcf7e03237507a7db60fb768eedbfe172cedb3681b6eea9fd0bb05f3eea07dbb6d9b7deb0676dae6e9f66fb (by decide +kernel))))))))
    (s 97 (s 135 (k 7 10 0x183b27d6edd275dbef99bb23f693aedf35d95ecffaddf7dfa1ee3f6edd8ff97fe3fa6bf93dc4ecafa6393f52758367fd47d3fb9fed1e31ecee23dd175933ef67f68fb31ea6ee3f69fd2fc9ba27663d4dfc4fdf72c6d2f6ddd89c5fd60d1bd4dd739bb7139abad5d2fdc2fe27a9ba3771fba5ebb762771bd98fb57dbb47ecc7767b8bca7b (by decide +kernel))
    (k 8 12 0xf5d98d2bf27ed9fe63aa1f7cc9b9abaa1d54d9eee57787f37da6f49f2675bbf45a57759d9dd45d6edc36cefb4ddb3d4dda2dbd637e9eee57673b4bdc375bbe7bd6adcafc671df4f7e9bab7ad5d64d9ef537466ecf681d64d2dd6cdcc76cfb35fa2db76e57697b99dcaf6cfb2ba77ac1d95ddcec8f705d4ee90e6adbe7e77aa1983745d9df9afd43b6ba775ce95db76cdf673d60fae75ab26ee57af9d22f9cee37697b93dcaf657b1ba4f49f657f19b50ea07d9375fb60ed2ed1fb198f726f5c371bd64edb686fc6699db274d3ea1d5ec81b42c8ff95da0763332695fc7edab697b88ea364afbefdb3e95d40fbe6cbfafbf6cfa5ed3f717b (by decide +kernel)))
    (k 7 13 0x2cf647a97903a8f967e8fd59fd3edc36b3d48d92edebb4fd86dddf5c3f2bd46eacedeb68fb2fdc8f543ac983feb3f3fdacf56bb45d47c7f9676f5b59ec76edf687b8eecafe1ba97f43ed2fd2f1fed1f56ee67723d62ed2f6474af52f6b5b46ea374c367fd42d90f4c7e97b59d97ecbfab3f48dc6ecdfb1bd9efacfe33b23ba7d9ff52feb3a57727ba2eaf7d13b25a332ced6ba83f7dce1f5eeb769bfaf764b6b59376b1b3bec9fc0f2c758b15ecefb27f3fdb1763bafbf99dcdee9fa87f3ffaced3f70fb (by decide +kernel))))))
    (s 109 (s 135 (s 112 (s 103 (k 7 9 0x85d3cea56d6feb1903a95f96e9e753b1b765b685b58dad641dc976372b756b25766fab5b3edac65aead74fb673d41cb1b42dceee0f67dd54ea0f5d3725f46dd074f3f35f9ce9e7e2b69db23e9f762b679f39ed1fd07685b58f9cf66fe73d9bf966e3bb35a0fe7db3eea0698de67683436d5b6cbb (by decide +kernel))
    (s 79 (k 7 10 0x16bb0bf80ced9f7b0bf5afade3bdac756fa8fa57685d5bfac76172d6df772db5ae90e9bfcce58fcb74afa7fa57701ba0ecc62bea0f4ff72bb3bea774a7737b8adceed2bb6df4ee9eed1fab593bf37b55ec2f66f6b7d41da3e95dc46d5baadd3ee9e7e2be9db96ecae7cfc5641fcaf61bb15b3cda16d636cbb (by decide +kernel))
    (k 8 12 0x101d50eac6d87f15d42c79f80ec07593f15b4ed9e7673e5fd9cf9e7e2b709d41f95fd0b6b1b76ec568eed1fd57a35b9dda175931e74e365fb3fdaf6c5fb0790bb2bf41ea17507f51b3cd37b95ec46d13677d17ea0edf7a95f86e87fe6fe85b44dc06e0fa83d50fc1fe376a1d3eed4fcef707f55dbb6d07a6dd84ecefcd3a57b41fa16e1b707d9bc85f41fcdf537673b58daded57acbd9dd07b83eadfd136abd5bc85d64fa1e5eda1756fe89b80dbef5372dfe6baab8c33efe4ba79f92ecfee3741ed7b6edb5ee9df64ba8397b645b38d07f42ec37d573eed07a85f42ea865adc5f6673a7cd3a4bf47fd4f45f747f99c79b5edcded63697b (by decide +kernel))))
    (s 118 (k 7 11 0x40ea5fe73b2df60c97f7ddd0753b33f677ebdaa76cfd41fce76b7745b83d9e76f3eb7d22fcb6d83a97f5eea1fe8b681b4ec9bbb0ed169dfab7677ec5b55eadee0fb15da3eaaed07eb7b7dd9df56fb5bf7dfc96a2dc675ab6b3b96ec5f65bf3ba9f6f9d3eca996fa95f3bed6ee5b695d50dc1ed57b19b48da8764be8fd4bfbeed3771db46e9c752f671d47fa5fe8ba71d47dade95da6ecbfaa1d4dd45b38ea3ed2fefbb4bec8f6a723ecaff6ff4fec6f4bfe97b58ecefe6bab18f3ebdb4aea86cafa85b47dd1ee0f6c3b (by decide +kernel))
    (s 124 (k 8 11 0x107d59cb3d44da7f53b70dd60e9a7d0b4dee57ab3d96e9cee5bb0db9bdadeea7b15f99d2bf96ecded2f6b1d41ec3662dcef543ac5b4bd94f66feb7d34dac75976cfb98da6ed97acbd67fa7667ecce62eb3e9dda1ee6f6a1d4ec7da77ec5f34e9cf55732ed23707b5aed969bfaae58cabd3cc79d56da864dcc5b8cdc76d3bab3f86d11db3fd2764f67dd3ffd4f693f33b58c97b41eac66aec2ed6f72bb41ea265af9a7e77acbba4ed6f64f75bda2d2db42db3feb7a95dadc7db4aea86d8b707b84da5f51f32e9deb17e0f6c3b (by decide +kernel))
    (k 8 14 0x44ea07677ab1f4bda6ee17ac9a23426cafb0b93fe7fa2bab1b61dcb760bf2ddadd5bd5edaf75074ef61be8db2bfb2ed63a81f91ec36d2f745d40fc365bdb3f58bb2bf91da3e5eea76e6369bba9ec9751b6cff67ec5ee37b0bb4ded1768bb0db4dec96eb372bd67ed6fe0f67da8ba9bbb2dc2e42ec6e8bdac6e37ab3f34eaf695db17e8babdd65db3ee0b709b8ded165efa8662ed17e336cb9f71a758bf07ba2ebefd8bb07b3eda2762b2f755ba83d5ed9cee6fecfb9bea5e47c79f54c55d60c69f44db16d3fa8f9f719757bec5a2b41ed3b687b64ea0f4d36cb91327f5f7b6ff8bd3bf39ec9e96d9a6d8b68dd4eda46d63ab799f25f503715d5eeb16d1f6cbd4eda6ee3b6e9b (by decide +kernel)))))
    (s 139 (s 91 (k 8 14 0x69d39c81a7fa87ba7ec27e672c7563b2df9ada37d7b49ee1b707d67fcfe8efaaedf7b19923f2fd3fd3bf50cab957aabd48dc1fe9fb2bb96dacf67f2ae8cdc76ddb763d96fa5f66fecfb84ed3ee43b63f97dc8f4dff4ff55ecbed9f29f693b2fb55eb3eeab691b96ea8749f667a9fb2df33ea0e86daae3fdcaed9fad9dadfc5667d63baded27dab67fd67cabb8edbef68bb4fb91ed8e48dc57617ad5b8edad754fe83d86d41da2d9fee57727b83ea0fd6745764fb27d37dd3ee9bab5a5f6a7b5aec2ee3bb15d95dacf69fb07b8efa376934aee5b67fb8dda9f56b357647b1bba2ea476476b3ba7dc77637f07b8eea0f6abe9bd4bdc8ed9fa69fadd1d96b65fdb1ea46e3b286e6f73fb7adb3f57b4bf4ff216d6bacff8aea0fe57eb5d83d9fece7701d50ead653d9ef65f33ed036e1b (by decide +kernel))
    (s 103 (s 122 (k 8 13 0x81d46fc8fcffa73f9eecded6b763d83ecde9ddaaed6bb51a774fee87b3bf93dac74f3f0992ff3798baabb80da7757b25e55c91b58ea274ab4ff6434ff52f526e6f6b5b65ea0e34fad7e6fab1b55dc76d0bab1f5ec69f92e9fee13b4ffa1c97f47fa3764ba859636bd903745b32ea3eb9fc7757be6db9ed37b44ea0f56b6abba7eb2f69bb43937767b84ed57e5b4eed574f76ebf2da8b727b42ea07e87a97ba1ea3fd2fe8dd46eac6d7b206e8b751da1ec96e6f73fb53ea3e4dd45d39fb2fe6f557d1fa85b47ea5f523f77b59ea9e93da3f53761dbb3dd0f5571cf703516e6f546d1fa73f65fceee676c9b (by decide +kernel))
    (k 7 13 0xc9d65ea37677723f8cd2da1b691957ac5d46d37b46e9b6e33a8dae369ba3b719d8efd87563b5bf86da0eec3b1b923709b8cea6e8cec76ddb683d4bc73d54fa36ce7a8f93b217cd3a85f49d95764be8fd42da36e17b05f42c81b64dab764bf37923b27d9fc73f2fec8ee4b70591becbb88cb3b9fec6e65fc97ce7a83f42da1750bb2db4bdac6e77a9da374f7503f3fa37496d6b6e1b (by decide +kernel)))
    (s 83 (s 118 (k 4 6 0x5175232cf523f49d95dc668edacf68ba8fb4ece1b (by decide +kernel))
    (s 112 (k 8 11 0x143aa1d34fcbe27dacf543b2fb25ea6e4bfd7e88d3fb37daf75932f7543ac9ba1e99fe7f64fb46eacfcdf6bdd50eaf659d9fee8b715d97fb274ff6b3db7ed7ed93a7fb9deb27d434bed03697d46fb27eb7e97d3fcc9fadfcbee6773dd59faf656d3dd4bfcb6e4749ee1b6b5d50c67d5aec1e44d2fb27dc5757be79d40d15f5addbf507f27f30e92ed6766fb41ead7e0fa8999367fb4edaf762ba71d27f9e74cf723b2fda263fea37d676add91ec06d5bb01acfb5bae7b37b2fdddee1ba79a5b43761373bb80e9e7d1be9590b30ed2f6b3d80ec8fd1bea1997745d50cb1b4ae9a751bea9b48c85a03b23a9ff37b91ed0ea2da5ee7f68fb (by decide +kernel))
    (s 116 (k 7 11 0x4bea474df74fd41c69f64fb0e48d3fb84ec6e93d09d58ea3664fbd6cff723d9eec2e37dc9fcaf70db8deb275ebf099ebb3f923b1bb20d9bed93ac3d8dd9fed0369bd43d4dd9ffa464dc6fb4de9fed3b737d9ffa07523691d84da47543b1db4bea37d936f5b34ea37d5be8dd64dc8fe2ba47943ac991b14e91d9b6e7bb4bf9eecceeb7b09d99dc36d1bacbf8dda5ed8768fb (by decide +kernel))
    (s 100 (k 8 12 0x10dd3cea5fe3770bd9ed27b43e9a7ea3ac5b40ea1e41ca1b4be95fe37ed58bf73fb9ded4641eb16e6fad5a7fb11b84ca1ba5ecb688d5bd4bfc26e1b693da7ea5fcaf71bf88ecf761370db3beb56cbf679d41d1bf88ed2f6b7eb3a1370db41eb56e4fa9b97bf0dd5ada06c7f72fb8aed8fe6fed5a13b0df40dc5767715e93da5f603b27a03a97b46f97ed2346ed43ab3a37a65b50ea06d43a6ddaadb56e7f66fb99ecf69eea37e1374191bb15d84ec6e61d4bb86d996e37ab39431e769bb3df84dc36d03687d44ed07613436eb7697d44c87d59dd3edab67fb43e9b7d53e6dd50da1f523689d32faa74db6d5b54ea5e9fe9e74ff46ed0f2cee03b4b8c3a97b61da36d2fb15a77e5f90f1b7d7b68fb (by decide +kernel))
    (k 7 11 0x107b5fd62ed3ee57733d6cd1db6cea0e48cd9d62fcded4373fd80f9bf61b65fd59dac74bfb1bb40c61d61dc07d1f68fd9dfa0fe13b2bb99edff6dfb37a7b53ee376b3d2ffa6e9fdc06d2f687d48ca1b91ddbf4fff1bd97dc575134efd2f26e37ea1ee13a6ff3fd2bb41dd67567b1bd62dd26e3b6b5b (by decide +kernel))))))
    (k 8 12 0x407503f0da13a73f86c5ff49dd3fe77a5f9ebe93f97dacf4e720f5933d7dc3436c97a779ebeabb3fdacf727f3bfa1cb1d61d3bf39db87527b73a873d6e6f73bd76fc2655dcfed97a57d49edced875cf4afeb1d76d3bfa3ddcf52774fb2fdbb74afe938df6f5d92fcb654eb275c32a6b9fcfee7767fb8ddd3f613f6fda7c69d39c77b86ed3e9dda07527737d6cd63d5efa06e176f5b43ea4fcff2f7d67386e2bac9f49d0ba93ab1dc4dd8fdc3709927ac3b76e97f697b2b927b37bb1dbd6d93aa1ac7ee1b91eb0eedf6b1d80c93d3fd6f9eb6eda03b239c3eb1d70fa4f6173d6e6f751da3d3bbc4dbb769b74fb8ddc2f617a91b58ec6e61dd87633426ddb4975dbaa1b3fea5ecfb3ef5636e1b9bea87d23afbb85ecde58e9ff69b71bb64dbd6e7f68fb (by decide +kernel)))))
    (s 131 (s 159 (s 71 (k 7 13 0x3e760beedd55daf685ea9e37fcd696ea4f557e6fb76db67583e6fd62dbe6d0f745d62ed1fe337359d3ec5d7cdc26d63a938cff39d8ad4594f719d6cec6682db2760b15fe1714f4db29edd3657d49d0b8a3f19d43da175b3f05b7cd9bed7bb3594fb05b62eb667cd99f5233b6d2f715db0fcd762bf45b7ddb0ed43a6fd49da9f60b6fba43aadf42c85d80dc5664dace4bec5650ecded0bb01f8eecee8adb26df72f6dc36b1d49fc6f593ea7b7deacfdc36c3d59c87b48ec57d93efb97b6f5b (by decide +kernel))
    (s 79 (k 7 11 0x7aea1756bb1df7adc56dc3b01b8deb0e82fb66d33af5f39fb676a3eabd70fc56dc3b01b9dd99f5032ae70fb0750f6cbb3fdd176c7a879c3aabb8dd3bb8decefd8ba5398773bd58fc26d0b709d61c81f4ecd9b7cec77d0faabf70db2ee8f6e1d8eec9e40fd4ee63ab7da9d27b70ec76e6f681d93fb67d93af5b65d1bb85dad75633d7d87b0b9f3e51b8deb0fe0b6c9d65cadf58c95d85ec563edad6dc3693b (by decide +kernel))
    (s 83 (k 7 10 0x123ac5d85ea86deb6c3d33fa5fd071fe65eb8637da474cfae1ba1ea1ee9fb43d85e88ee4f71dd7cd0b90f66fb9bda06d93b3bf9dee0ee3ba998bf71dd82fbd7533691bafe97fd2f2f75dba978cb416cdf6c3b8ddcdf51720e36ea1ed0fa838ff71dda1fbe68aeb8757b0aee2bb018c362fb5eea07d2321e6eeb2661dd36cdf69db (by decide +kernel))
    (k 8 12 0x57d43ccbd58ea0eebfb43d43dcded03747d2bd1bb8eebd646e95e61e99e58ec26d27693d2bfcdece7715d76c93d39eb0ee8f6f5d9dcb1f9dedcfe5724ecaf71bb3eea4fcaf2574e7e45d49f9f6c6f691d7ddaaecbf6abdaded6f4cb643b95ecaf707737d55d5bb2bdab74fb2afd23b098e7693b61e90fdb33b7637f01d39d9c74fb2aed276cbb32e9cf4af6b3b37dbd7677f73a3bb53b59eaf7567ee1fa9da06e03ac9d80ce1b8eebd6e376bdd49c5ff8eec57e0332ed5767fb4aea168ded3e44dcdf4f76edd29ea26ce76bdd6cf9175db691f5eebd6d07699d7ad47d41d1bb43ea0e55d90edbbb53f39c83d8ddc2ee57a73d29fbd7e17f37b8dc4fb58ea0fd57a53a77ae9f41dd6ee3bb2fa372af6a7735dc1da5752ba53b41d5bb2bdc77533af5b9bfbd756746ee1766fb7aebb7603386e8bb1b8b3f1df59ea5fd57406d074eecff6b7b (by decide +kernel)))))
    (s 147 (s 79 (k 8 13 0x82ebd66eed568ed358fba93a77743923b39f90d63da0dc8ee77b83f48d419c3767d41fa07567767d29fe4e9bed8ee776e1d48d43b7cdb3ef07a9d997aabb91ed2763bf65ba2da2f597e93f82ecb6c1dc6eddb767da6eceee83b37a3bf05b1f72fdc1c7fb45ea47d53a55d8dd3bb70da2f687f37da1d41f9ddbd6d9f6cfd7afb8695eb2e7dd71b60ebefd934ef5c3eb5b29da4ee2b6b1d43eb06e3bb31a63b399c3e67daffbd6e4b6b7907a8bb9aecc67aec96d07a8bb4edd4ee9fa87d48dcc76733d6dc3436d6bb49f65cf5d7aead6e637359dbaf5a5b71bb2debe764b57ee4bab7a9f783f7aece76bf723bb2ebd65bcb5d29cf5f45dd4ee6f70bb (by decide +kernel))
    (s 103 (k 8 12 0x8dd56cb5db1fcb67cdcb75833e7d5ba8da8b673b6ceab64edad756bac9d42dd26d1bab3f8eeac6cbfa67d8dd25b56db2ee73b1d93baadb3cecd753b6c9badfa7773329ea0d65b64ec56e776e1bb0ed2e9ae997ea76a7d70daaf6abae1d64dcefe1b6c9d74ea0eea775bb84da77567e5fd6cfac6d3babdb6ec89d9bed26e132d6edba81db2dcbf62b6abb70ead7d572f75673765eeb865add07557683b9cda775b315756b739d2afaaee3b739d55d41d33d89b3cead761b689d55dd76d67b25f96ed6fcf3b15b9dda06d936f5b91ea37d933d644ebe6e6baf995bab78f36f9d60dd4f4cff3bd91d2db37eb2e41cc1ba2d9cedf3a8dd76d97f56715edb3a3bf65cb38e771bb9deb2fd1ba65d64daced0fa43d37d9bf57bb09b6ec57badebb68ad55f9cd45b30ecef5f3366e0bac9a2b737b41da06e77add993276cfbaf5f41fcc74cf32ed57691b (by decide +kernel))
    (k 8 12 0x8eec774afb23b6cdc6f5db6b1d3bcd9d84faaf4ef693ba9ec77d27e77a0bab3d8edb66ddb53ecdf743da9c57f62eaafe73ac5f6cd0dbaddc374df1dfdebaab8bf693b97d9df68bb1df6cdc375573068dd15b41ebb6cff6d9db7fd4f523b1d8ef75bb8eec1750f15e82e9ced2370bb6cea0f5b3e81b85e9df6b7695d3ee9deadf97ed236d9d8debb6d0774fb37da474afe6ffa9fce761bf5bb9cec2ee5f699d7afbb75c3683f97eceecff6b7b76ec2e8dfc2f61b6f9d7aecdee17b159db46eddbb2ba4ba67f96d37b91eb0fd2346ed036f9d70ea469bdcaf587a91b8dda76debad9f40ea769bfbd763770bb4eed17e373b6e9f66fb37ebe676ec567cec8fcafa6fb4edd16d33a91f9cd0bd9cfb26debf15d70dc36e5f665d8aeaf7d03669f64ec37d03e9d9c36878ff6a7b (by decide +kernel))))
    (s 141 (s 122 (k 7 10 0x26fb25f80fd3754ff31f96edbfd07b4ff47fa9ee03723bbfea5fcff24e4ffd2f593ec9d4bdde6b8ed269dfd2fea374fb2fed27697f3192faaba5b67fb55ecb7ea3ec9d70cab8bf6d9d50da3eedf71db9ac99d3fd31da7da0f647f37a9feb7b2feb0e61ed0ed674df5c36c9d5eda3ee6fa9993f70bb (by decide +kernel))
    (s 112 (k 7 9 0x51f69feedd8ad018ff701d82ebb6cafe5fda7fa4fcdf747d9dd01da7d9fed2f6bdd82ebb6d93abda2b6c9d5efc2ee93abdadf73bda4ec2ee4bb059db6bdd80dd3ed1f6b3d64faae64ecc74ffe73f5adc06a4dad760324f52ff31daff9fee2b73bb4fdacf64bf47d92d35b56ec37d674ded5baabf98dcd768f2cf597f63b1cecdfe6353ee936ddd64c8fd2fd4bbb4ea476bf715b59ec97e03f87b6eeacf59364fb8aed07d6beb3d64d9fee776cfb (by decide +kernel))
    (k 7 10 0x40ea3659cc5967aab99368fd5bea5e47d3bb59eb3edd3ac1f5bcabb76da7f65bacbd55db2667dbe6e3bb35a8feabda5fcd7d4fa91a776cff58ead69dfd1edf3709b76eade76ecef61b48e40da7653db276bfe77d65d23b53fc075dbe97b8cea5fe5bb3b94ff43b37dd3ed63b47f98ec2ed93b2b9d36a7d48fbb6e3bb2bf98ed0ed2f2f764776fb80ea5fd2fa3bbaeedbea1dbb7e9f68fb62edc74a7417d2770bd64c979f370bd33ea5e49dbb6d3f6c3b (by decide +kernel))))
    (s 122 (k 8 13 0x45761bb23f6cfb1637faaf61b4beeb772fd85dc3755720fcff72dd37fb17663b2194372fb9cec57d93f2ff46ecbf683f5df64d996e1b6b5d8afc37e9fb6fa1bf1dd86ea8697dcdecdf72bd86f9fed03691d3fca1d5ac6fb4eda9ece7b0da77ad9d80d4fb37dd7f677e7fbadecdfe1b53fe3bb51d8adceee5f697bb7ed7e80eb17d57ec9d5edcbedc3a87967f15d5eda8763bb2f92f326d8b6a7b8aeaf7d93aa1d64d1db62da4ed8ba87d59ddd7647b2fac76bdb85da3ee73aab963a9dd5adaae55ed0e9bcc9b97dcef60320751fec9b92dd0f4bfaabf97dc86ce7b39d4edad7e77a5fd9dd3bd39d956cf3b15f98daaee3b787d33d31897ab7d39da06e4ba8ff5bead641d8df69f1ce59d96ed3baab9976abd80fceee476cfb (by decide +kernel))
    (s 132 (k 6 8 0x4feb3f4e76bd99fb35b91eb3fe9facfab76cfda3dc76dd3f23d5ad5bd97d47d92fc8e9ddb3ed0bb25f65ed87677723b80db86d6ba7dfa2e9cee5fb5bd91db66e3bb25a3bb259936d9d9dd23b62dd4768f4efd93b618cbf47a5f496d9f6f9b (by decide +kernel))
    (s 112 (k 8 13 0x64ec57d67ab5d4fdc5763b4dfe1b29ee2bab7b40dc8f68b13f4f34ded9fe85d59c9fb39dac756742f563f018cfb15b5eda3ed9fb779dbb01a77683d67fa2eecbb25fb2ec2ee93b3bd91fce6ddb6b3d92fc06d0366dd92fc76b2fc77677abda4b701b47de1ee6fa5bda2c81b97ecef59f6abb50eaf647dcef59732757b715b30ecdf65f19ed57a8f91772fdb9fcbf6cb715d76d3bb3cdc96eeb721d92ccff49eacf4ff6cfa5fb3bf65ec96e6f681b59ea3ed6bacff47c93f50d3bd67fcef53f6cbb55da1761745686dd46e47acbf29ea4fe2bb3bf65da7ed63ab3a17b1597b68fb45ead763bf23a776a194f69db (by decide +kernel))
    (k 7 10 0x9dece764768193b2ae6ced1fdb3a8ffb7d93f65bac1adf4dfce76add47da7667dbe6e17a9ff6cec2e82fceea7d9cf55727664c83d55fb1751f669b67da1f503ec1d59c9db49eb2e4fcabb76da3f53bb45b82cd9fa2ecdf60b6c991fa6992732e55db3edf3691b (by decide +kernel))))))))
    (s 103 (k 8 12 0x14fd65ccbd4efd9ee37ab3f5bdcb7603b23b70fa2f503f23f7ada3fe3729edc3b1b96f4bee93b41a5bf25f98cf5d5afb774ff76fd5af88ed3b731da0ec96e7baddd0eec8ee6372593b74dd64ecf6e1b6cbb41ecc6b3fcd76abb31b91ecc7edf725d53da76cbfb23d6eecb696ea0ec4778b94f683d91ccbb86dd6ed97b1bd82db2f523326e23b05d98fc9665db86d67ab3d3edbd6e9f727b42eab74d36c9f6ceb2e74fa46e4fecbd65ec9f67f416d0f71db93ea3764bf5b963257663f0da4b2b6d976b5d88dc9f55bec9f92fc1653ec9f507f25b5adcb6dc3683d5bfcffd1fb3fd80dade6ed9cf50ba81b58fc07537b43b5edb26e3bb2dd64fa9ece7a6fd43da1f69767dd96d27b41dad6deb737b (by decide +kernel))
    (k 8 13 0x18bb2bd8cfbb6d57ab1d86db87e676c3d7ac7ffa7ea7e97d1d9ebec5b8aeaae76dbd75c320fd3f35641ea06d63727b41ebd75f76fbd7ae92e8edc175ebb23b76eb57df7691b4cec6fdebe83b7ae92f50ff05a3b699d43cf5f41dbef60b17fdf7aa79ebf23b60c91b37dbef63bef5d41d9fee9f6a7d59cf5f61ed37e5bf058dff2bb6afacf637691d95fd275d36ddd95c9bf50e97fd076f5b9bdcfee57b0dd7ddb0f4a36f5d6efbd761befbb4cdcb766ff05b4fd9bf4ef26fdf7ac3b9cec9fdebf55d7afacfe377379f3b1bd8ded36deb681b4cd97f58b1fe7afaf6e5f70bb (by decide +kernel))))))
    (s 125 (s 95 (s 116 (k 7 11 0x49f6eff1dd76edb7d3f6e1d49dd1eedbb3ff91da8762fea1d61db0f69743e8bfaf758722753f693a4f6cbb65ea4e76ea7fd2748ed43ac3ba2da3ed37b179db45f693b1ff8bd1db93ea6ed9369db48e9ce8fcedd83fce762f6e1a134fee8fb17a2fa73b87daaee4fb27dafdb0fd57a9fa8f705f8aeb0fe0fac5fa4ec56e8f71db90eb17db327f543ac3b93dc8ee4fac9f83ecfe4fecb7e476c3b4fea4661fb66d33ac3f61ea7763b749f64dc56e2f71bb (by decide +kernel))
    (s 112 (s 128 (k 7 12 0x96ed1f67f671da3fa5ee9fac3957b6fd99fcfe91dd2f5531df53fe85b44dd1ed13ab3adfb23b87c9bd54c89d91c85b8ddadecd7a5ff89c63f3feb0eecfab9f3ddaf752be85973f77d6adc3e59ec6ed6f697b97dcbf4f3a97b59d4bf5beaceadd2ff91d1bb91eb2feb7a7bf49c97b9fdc5ed57a77d49da1752b13fd2342f55724e9fda26cbfa93f8bec3fcd7ab7b2dd9c64bdd0763b357517a93f42db2ed0bab5a5b723b59d27b (by decide +kernel))
    (k 7 11 0x4ceb5655d6dd93d31b4ceae7d1f43f5ab659b93eb57d1f35751b2aeccf66dd9ffa3e42fb26d57a85d5cdae7643ec3b96ecffe2f6b9d55c85db2f8c6d57ab9a5b6abd84dc1f4ef286d23aabf45dc9ed27699d33f9f7693e91b6afc1762343e5cfa3e48eb56d0b711d48cab973256d136bdd87ea7e42d99f4abb61b45ecffe4f27fe0b67df2aedc7597b35fc5d9e6d7bb118cf695b5cd9cf62fec9f83ea7ed43b27b9feb0fd3f43ed1f705db7fd1693fcd752b43ed576edb (by decide +kernel)))
    (s 118 (s 92 (s 135 (k 6 9 0x2df4f74bfe1725753fe9fd4bc99b34da274cfa95b55ed1753f669a8ff27d85da66e3f6b7d8aea5e4dc99b8bd11b33e9e7cc326683ea7fd3b6bdb (by decide +kernel))
    (k 8 13 0xa3ea5fedfb19d4bdcbecbfab789fe89d1bdc7752f717b4bec5fce7f07b4bec1f66bb17ba8da5f663b19a0f745d8bd97ed174fed6fa63da5ecd62fdc4e4bdcbfe17b23a63f19d91c73b83dccee73a89f91e9cf67f65593b2574f3731da2eb569add2e44d97ecaba6bd44da4f57b256aceb56cf36b7b32ec165eed16cfbad5b45dc9ed2fab7d4bd2fb49ea67d7b49ec5ff4dd32fa665ec89d44e996d3b67bd8be9e6d2b69fb80da2f69725eb1edae4dfcb762773396f65fd4bf9ee5bd19d61eadfe2374bb89e97f52f73fb97d9ef55717fd57a73b61d07b35ecd7d5748f53fec38fba95f55dd9ecc7b1ff4ffc7f55768bbb1ea5753f74dd6ad96e95e9a6e3febd96f727b33daf763fa6db8eec5763bacbd49c45a2b665f3cdc574db749b26ea7f597693a73689b65ea2f57b69393b6c9b (by decide +kernel)))
    (k 7 12 0x97ea8763f51fd57f0fb4aea666af9875132aed33ab38c7a89b4eda7ed2baa19abe9d92fa9da5f633d2fd07f4bd45d50f9dfe0f326dabb078cf73fb64ea87e3bac9f50fa76edfab7a3bac99436d5b5bec77693ac9b50dd16e4f715d83c57d93ec56d43b07b55da3f557e85d34fd16d7b70fb61dc5f69bab7f4cecbee3bb17b99c69d44fb0ea6f9bf53370196fa89f64dc9edab6c3d42ec06d1f6bdd33f98f587abd8cfec98df727b37ec5ed3b69bb (by decide +kernel)))
    (k 3 4 0x283b17f85e97fd3369ff (by decide +kernel)))))
    (s 97 (s 91 (k 8 13 0x4cec3e3bea7e95ea7e8fdc4760b53fd2ff2bf8ffc6ed276b9d3efb5753fe95b4aeb2757372bf8ff97ed2bb11d4fec2ed7366bb32ec6e8decbed2ba99a4f677b3fd9f761b48f60b46ed6367dd2cfc775abe7dfa6ea4f4b7695b80db86d3fb49d4ad2fb4fecae87dcb7633a9bb4bfd27693b63b8add274f3ea9983727b3ce997d23e79d48c95b9aecae4fec7eedfa6ba4f72bd87d9f6d736b9d4ffc1fe1f557603537e5f6e1d60ec3ee2372fd95d3dd93d01a8feb9da6fe46cbb721d31fa474c7f67b5cea5f69bf01b95dd3ed2fa63f4aeae682da7ee3f71bb76dba6 (by decide +kernel))
    (s 131 (s 71 (k 7 12 0xafec175b371fa2baedd8fdd16dc3b0db64eb77d436add46fb2658d15d58c9fd6cdc16dbbf17d4fec16d633a6d5bab1f82eab752b693b4eea7fd935a6ea3b21f93d4fb85fb86d73b5fa775d64aeba6e2bf4fd4ff97fd2baa1b64e97fd4351ed73aad9934eee3f74fd5cfc66ddb73fb76ea17ebb4564eeb775636ed9b3546db3ad9d42c57b76ec7ed93a93b2fda5760baddb50dc6ed3babdf8fe95fd0b775d97d2bb8fea865ed3bfacd47d97dcfeddbf0fb (by decide +kernel))
    (k 8 12 0xa2eba7e2ba93d82db76e43a9d9c371fd8feaafc6771fd60dc7f633b47d8fdd8ee8bb15f95d97eddb735d86d0bf8eed17e3f71dd8ff8cee17ad99bbee1a77727b6cec77647317dc332f467f67f60c57d2fdbb6e8f6edd39d47dc1c5fb82eb07ea3693b49ecd76cfe63d9fc5fb76dc7ee376bdd42d2dd2bd9ae9fece695ed26e3f6edf87dba762bb3bf6efc16dc34e7677f73d4fdcc7677456e8fab9f8cdbb6e47b0dd50dbb7677727b8feac649ec8e62da87523f2dda8fc7f707aabf96d97ed3f69fd91dbb6e376b9d70fdcf65f1c7573a91b9ddbb6e1f697b (by decide +kernel)))
    (k 7 12 0x99d46d1ba93ac1f2fcc5d9ad15d60d3bf8fdaaee47a93d91fb16cbfb51a2b71bb74db868fecd768f657d5eec9ed836edf65ea174af711d56c87b70ecd685fc9ed3be57d56e91fd0f761d5cd0bf93d9fedbb695d80eac6e2bb11d58db76cfbb1bd1ed99e97e98eecfe7dd3ce96e4ada7ee57b49d43c79b95ed46e2b657d8ed2ba23a65f8ad49b60dddf66b4ee97e9fecffb73acff1f8e7b398cf27e2fddcf51f747b9fdbb6d2f70fb (by decide +kernel))))
    (k 8 12 0xa5ec7f67f21ee5bb3fa3753ed27b49f2fed269fdc4ee8bb2da7346e8edc2f627ab9d48d73bb3cb9d49fe4ecbf727b76faf7563abd8d367da93b13f93c87b89ec7664c91b74dcff573f3fd80da5fe4fb0bf59db86cafb27963f17d9aeac7e63689b8eec5762f6e1d93eb8634dc574fb691a176e9b9dec47dc3b27f4efcef66f70bb6edb8753feab92f70fb4eea4756349fe17f059bb71dd8dc93d58d3bf99d97f53ba818f3a93b9ddc9fe176e1b8bec6e70f9e753be67dbbc7db5cd97fe3bb1fd8bfcceaeecfed73687bb3ec8fe4f6edb70ec6f667f45f55fd17527b35f70dc6f63b717b5cec6f64f59ee47745d9ddbb6d2f707b (by decide +kernel))))
    (s 103 (s 133 (s 112 (s 136 (k 7 11 0x25762735757f6b3a93b4f847ef5d59de0ed3fb4ff98fc56dabab5f43dc3f593277d7fa85d40cb5b6adab75934ffd93aada4f70db53dc576abf4d96ba87a3ba4ff59ec9ed4f74bba1eccee97b1dd96ee0eeab70fb56eb27d6baada136b3d80fc6ee9371bd80fb2686da076631e756be8fd4de9eed9363fb8eeb2ee03ac995b3276fb633b8eea9fce7e8793743ee7f737b (by decide +kernel))
    (s 122 (k 8 13 0x257563b0ff5ac73b5aea76e4babf8f3b37f5ada7766fad5b87dc0766fb25f9cdd5766fb67f9cd31b96fc3ecbb759b8becfe9becb7e1f699d96facf673f27b34ecdfd63f37d6edad639dc3f56b276ed76abd8bcb5d9bda0f56bf37f87dd2763bf3fbbed9bed57b27d4cfaced07a678c3e9fd87d2df3cfd66d1fb37f9feccf62bf53b3cdce6d6b681b2dec1fe63a9193bb53f9cdc1fd3bb37b99dd9f697ed5f53fc3ee03b1d91babf997e33b4eecb62fdcc76b743ed6bb2dd5fd94f6a7eb3b45dc9ed6bacbaabab5d1fddf619dd3f54fe8bb87d3fb91daaf533e858e7b2791f45f64f54fe1b206d67e8db93ea0fd1f2ae41e9e74ffa81b47dcded6b6c9b (by decide +kernel))
    (s 150 (k 7 12 0x49761b29fea7b25f93fcc7e27655d92fc165fc83d40faaf64fa53b98dad6e6f6a9d87eac6e0b49f66faa7b40eaae48da37d1ba91acbb059036adb92db2ed93b05993a55f9bed0fe27416d5b70dd6adc2754f207e6faa7a77f25a276b5b34dc6f51f497e1b59f523abfda4ec0648dd06b3db2ee83a91a27727b4dec4fdbbb27997687b9fea7689eb56e03aada1b6a7b58ead7e03ab5f9cecc761f759b2edc3f603a8396b701d5fd9a75532b6cdf68fd5afa06eabb4391f326e6f685b (by decide +kernel))
    (s 157 (k 7 9 0x9be97764ff59f92ea9f64f681b6eda7f62f43eebfb37a37e8df48ea768adb26cdfa81f56eb0ed87acbd9bfa9e58dc3ee37a73d53fc2766f759b53ec1f637679d84d37b53e9ced036b5baaec6f64b68fd8decde39dad6d93685b87ec6f5572d6e1faf9d41fc276fb6b5b40d95750b2b7e0fa81d8bfa0ed4f2d6d93669b (by decide +kernel))
    (k 8 14 0x2474dff0f9f3a999bb68fd80e9bed7f661d28d0fd80c5db8de9becc3a69f40dad6e4ba91d47dcdf66fb3fb8dd55d9cfa76d5b683d47cb5b64dacf64748f6636bfd42eb26e83f25f8bda5760b4576a3f25993749daeec96e3b737b55ec17503715d86eaae92dd57d0bb41b64d99f49f2ce91da1f4ff3276f713ed07a7ff59dc4f4ffe8793f737b41eab75936bfa2f733badea56ceec8fd57695d5fdc57593683d80c9ddced23b64c33b82ec074bb759f8aecf69ccc9ba0ecf6b3fa375676add56eace4ede76cd3a8ff58faaec7dc8ecbf763d6efa474bb759f56ea06d5ba85993725b93db576ef29fd7fb17b56ece664d37b42edd66acbfd42eb26ecb767b6ee9bfd0bac9b80ed67d93526c676bfd7cdcfee03b259abaa7b92ea76a0fd6e93dc2764bf67f53ecfecafb77b39fd0f613b67b8bd25f4ddd2753fb33b93dcdee1f6cbb (by decide +kernel))))))
    (s 116 (s 135 (k 7 11 0x21f53bebddb0eb2ee93b3bab771f93bf1fd4efc1766f691b93dd0f4afe73d53dc9f54f276e87a9dd8fdc9751becbb48da0f4e727643dc76e6fb31daceade9edc7ed974df64b237d6fb37f34dc76d3bb37d9dda3755747ed636a7d8dfcde5edc26d1bb25fa1d25daddacfe3f507533eb1adfb23f46d957d63b6fa63679d5eeac646da06d3b6b7d41f92f56f2fecdfa9db58e9bf563e7dda9faded076a78e76b1d53cb1d41da06e6f6c9d40d17f39eaded576f5b (by decide +kernel))
    (s 100 (k 7 11 0x41d2aea27d57717d83fc7e35fa3ed1bb0df47d27b8bec9e9bed46caba8df33dc9f5571e6d4fb37fadf9fe9fd9ced13abd903a8f963e85b40ea36cd370dd8dd3ff46ec37d6f69dd29c8dd86fc7f51f6f5b8dec76e2f683d91c57f56e9bed17a798f3b61b47dbd757b2b65eec8ee1b749da4ed3ee97b1fb8ddaff6dbe55facd1d93b727b4ddadf51faf5b8dea3e8fda0f567197567a81b9bdc9763b46ed1b68dd55cbfd55d1fb4edc6f4dfa8ff93fafed0b691b (by decide +kernel))
    (s 85 (k 6 11 0x123b3ff8ffbd75873d76ab6cbd4aea7fd5b207d87771da5fbd6e83695d65d4bd8fdc16e2f71fd9deade9ad23a3bf39903b39f99dbd6e0f691dc5cf5d9fea0fe13673b8deceed07b3fd8edd2f67f4e6e27737b (by decide +kernel))
    (k 8 12 0x107d61fc9f537725dc0dcff6cb683da0ed076cb685b89ecde9adb0f52b6d9b89e98753b2f7d17b1d963707b9fed0ed23ab7f3edbd6d0fb13a6ff37d8ef98f6372764eeaf6d6717ee4f6cbba9e93f51724763b2dee7f71fb46eb0e4dea7e8eea37d2371bb61ea6751b30fe3b71dd37fa37d236f5d4ffc36e4fa9f91bb5bf34c91b62ea3662e9f6d1ba8dd34da46e3b737b32dbe751b26f50b2176476bdb47da6f52347753366ff83ec9e4dc9bd7ad1db98ec9f5376bdb93e94fd23266e4769db5fdc97627f0993fa91a4bf27b8fecffd97ad9ab3b35a3f727b8bec8f57bf25d65dd67663f35a3f727ba9da3ee47b17d84dc27693f3dd8fdab6e13b09d93cd9b9eec9fe3f691b91ec76e3771fd84fb2f693427eab691d43c69d65ea36cdff59b9fec8ed7bb1fd5ec73b5bdc76e6f705b (by decide +kernel)))))
    (s 110 (s 122 (s 135 (k 6 7 0x16fa87967eb7d43eacee3f679d44fa569eea47663699b6adcd751b2cf697ed5b53fb57693b11ba5ecc7e934d6e4f69db39ea6fd33acb94f2c6e03aa7f58cb5b2fec9e4ecd597f737b (by decide +kernel))
    (k 8 13 0x41f51ba8bd4cdace48dc8f65f47e80dac760fe8ff31ec1fd5768fd8fd37b64da37557a8bf4cdd0766bb35d55da66d6b4475b3a7dfa0dac6d3f6b1db0fd076a768dd4eecd7557699b46ea6659da46e6ba7dd55fa66ea7a5593beb3b5acd9da0fac6d3f755b4aea6688fcdf533f65f46d41b4ceade58d63fa9ecdea4fa67e5b735b80daaf66f23f693735957a55ba0ea47d23a6dbb2fcd6aedc0751bb49a6b6abd48fd06d036c9b93d9f756b26757f727f46ea6648da67683f15fa6ed06a4ecd6e4f755b39e9b7d57f5df48eaafd036c9b99dc7f517f27f91ec07d932ded93a8dd58da2f64ff53b47dc9f533ab3d9ada46d1fa8dd5acb1a77a8baab727b4fda76e47ab1d80da675236d5b48eadf56b2c680dac7503326e6f73fb (by decide +kernel)))
    (k 7 10 0x48ecdf4e7eadb65ea9f56f1cee1f71fd48ecffebbb31f87da9ed5bb33a0f6c3b8decfe97d25a1fb1b94feb7a3f67fd39fad7e1ff2dd56dcb764b326e6f709b8fec1f66f4ced3baadf5bd37a7f713b43ead7d0faa7d4efa16d8776fd8feaaed87b0db4fda6f533aabd8fdb665fda46d0ba9bf55ec7fd0b246d936d5d9eed26addcf76a747eea7b5b8b7e65d48c9b967aa7b42dcdee1f727b (by decide +kernel)))
    (k 7 11 0xa0ed0753bf1db58eaded1fa71d41c65ae3a27f48dce764f476cb3a6ff48f9e6a0da76d1bf1fd8ee9f6e73b0db48e9bfd07a71d4fda469adc8f64ff1db4eda66d7f65fd91d27f61d27d5bd97f507eb1ba5ed2f62f68dd5ffcc761b20ee4f69db2fe9a751b6c392b6abb (by decide +kernel)))))
    (s 118 (s 97 (k 7 10 0xabd55eaf759722ee47f3baa7701d89fd6f6476cbd55fceee8b65fd42e89ed57a6b91773bf87dc3f677a9d93bb23f65da3e46db2f61f2774f3acbb4fdafec9bb1ff98ebe74fb667f65daaee6772dd9dec7eaedd0750bea9b65ec7e65eccfea76addaad0fa6b68fd31ed4e56dc3e37dc16e63ad9917b3ba4f65fd54dcc763f4eeaedcc7647ae9b54d35b46da2f53fa53f2dd1fb2fea7e8cc95d7cdb2ed5771bb (by decide +kernel))
    (k 8 12 0x417553a7bf65cbfba8ecb642fc3ecf3ab3d37fc3f66b68db82ea37ccb71bb59eb0640db07507ecbd5fda76e1fb01a03aad92769fd7cc899976abb65ec3f677b0590367bd27fa7e41faf7d93aadb4edc4ed0f723d4fd53f40fa3753b767d91f99fd3f2aed97f41d5eea2fd6f1e6e0bac1f5bc8db5be97f6a7e9f9976abb7ced4f677f19b62ea3ea0db26e3768dd4efd2fd93aabb64ea77cdfb3bf55daaf64f6cbb6ceba69aecb7e1f6cbd55db176a7b41f9ddb2e64dc6ee3b74bd82facf57b43fe0b27f4cf1af59749ee1f54ed036b3d5ecb3d87eaf6cf76c9d99d0fa776cb93b679d82fc3f60b236d67b27a773e642ec5659fcd6d9371bb60e9f74d724eef3b1ba4f2275f31f6d13aada636cbb55dc4ed2368dd93d53f55fc4fe3724fe37aaba63b1bf5bdace9dd9e752bebffa0ec6fd93eb3b59ec6f4d76c9d34dab6d976e1b (by decide +kernel)))
    (s 112 (s 101 (k 8 13 0xf9d9beab7d0369da6bb67f9ae9f6e83b15a636abb9aed7fd3feabfa8ecc753b747b3fea7fe63f37b87da076ebf09a1fa9db9afc9eea7a91da0d51f89fd07627f51fb3daaecfbab393b747da8eaafd3b13eb3da7768fec3f45dc3ee8ba81d4ec91b53d5bf93dc8ed93b09d56fa06d93a9db92ec563ffd4fcfba7ff4fdaaeea3b15a3b277563e8bb87daaf64bb59f9acadd46eaced93765ba9eac751775bba0ec56e4f73bb5fea4fe632ce64e9e67cd17a6f6b1d42eaa6d93aadb86d9ff61319ea8fab7d03667d84c7fd46ea5633d8eed2baadd98dc3693ec563eda7ed57735daafaafe47addb3eea7f4fb45f5076b1b59c79b44d0dd64da76e67727d42ea46a4cadf9adab74e7f41f82fc5658eab639f9e753b735b40ec775f36ddd5fd35bc5d9f6d1ba9fd58f9c6e6bb41d9bc9fb3edd0755b70db3cea3656ecced7fb15b98da3756771bb (by decide +kernel))
    (s 157 (k 7 10 0xffb31d9bfa06d3b17f55ba7fba9fa7e55d9e7557e9d96fb43a5f743d98cb5f9aeac6d3f70fb98ecc753feabb99da9f4dfb27b6efc774d7e5f8bfaf5d35da7ecfba6b91770fb61da2f6c35162feb0fe1f739db1facfd574de74ed9eaddc9ee2fa8ba8bab3b58ead62bc8bf55dccee4768dd87eade4adc8f697f51f8ad31fa8ec56a1dad6e2bab7d4add7762b2b753f4c7e2fa8fb3fdc9e5ada4ed63a8da1fedd95bac9b47ec5f5171aee97e9fd89dad6d0b71bb (by decide +kernel))
    (k 8 11 0x56f613a81f4ed13b30ead7e8bb25a2f721d92d05b48ea7e5ff9874f7eb5ba0ed0f5d344ee4f326e6b71bb40ea764eed6eccfb01a4f54fd57713f64eafe42fcc7603a8fb5ffa56d5bac3d56fd46d13416d1fb318ffb2787767fd93c9fb45d43d8bdad6e37681d4ed5b9d3b27aa7eabb89fd96d276abd55ea7ee1f27762fb17d40dac756b276e97739da9fd2fea3a9da6b735d9cfccea9ec9ee5f6abb89da3f6c7e9da97f01d87fd2ea5ed07e4f70fd9cec3e99da76d5768fd3eeaaee4faabfadda476732cfe4faabb99da2ee476f5b (by decide +kernel))))
    (s 116 (s 141 (k 7 12 0x21766be8dd8edaaf63bac1b46eac6e3bb09b3ed9ef4b71bfe2fb2df9dd23f46d9a752be8f957753d45c93d7ced7fcdf72df91d05b91ea67d17a8db5fdaae8edc8f51be67d55d9c7533a8df5ed49b5fda7ed876c3d9dd09d8bdcd7d17ac9d87d13b45ec9ee0b66dd4ec899f36c9d91d15d9df9a6d3ba8dd8ac8bb8aeceed276d9a3b691b (by decide +kernel))
    (k 8 14 0x105d5fc8fd56faaee67e81d96ecce87f9eee2fa7d93fb17f2ddb076a71ff52b2ce53c7bb87eb0760b753fa2d9cee2faf990370fd8efbe68aed4fe3bf178b769dba5dd1766f20ff0fb37f48fb26e674df663f2ddb2fcb74e7749da9c9db8edc3ee77717dc3eb068edc5f4d71a696d99f4bfeadd82c67d35dc5ed27655d35d1df7ada7f65b577673b53f35dbd6e1f693da5f97fd93b61b2fed2fe6f717f99daaee2770fd8fea07583a83f53c9db7aebd75b3246d6765bba5dd1761f43758774bda5ed46deba91a1bac9f86ed1641d92ee676b3b9ddaff51f56fe4fe8dd9dea1ed6768bb39eceeb3ea4696fcee89da37527eb1d34dc26d03b1fd1edb2762fe73b7adac74e7ac9a733d6d23aad987733b39ec7fe27b39f31ea7e39dbd6e7743ed57723b (by decide +kernel)))
    (k 7 11 0x8eeac7d3bb23f91ea66d1bb4bf4efc76d7f6c3da0fa5646fce761f30fd336abd64dd2f65b4d76a70c7db3506e432c6d93a81d5afab699fab76a7e7da8ba91b8ddc26cd7b43d43dab757f246d3fa93f9ceb66d971f6e27753d8ffcb69dfd4f63fed993bb59f42dcefe4f72dd9ac81d6cea164cda46e6bb7bf93ed4ed5b71bb4eeab7cb7eb1d65fc3ed97aabb99db0edf36ddb (by decide +kernel))))))
    (s 118 (s 95 (k 7 9 0x127b2bd61da874f3e95f46eb0ee97a95d3cda263edaaed3fb1dd89c79d64d2bb33e99f53f54eccfa79fa2dc9eccfa79f5efa37557733b61da76d17a89d92da77e3ba95b1dec5753fe47b4fe8d6d2be9fd49c9db98daaf5274cf627b4bb82eccfccff33d8fd27bbbda7ecfb6b9b (by decide +kernel))
    (s 79 (s 141 (k 7 11 0x113af9957f1fd3ec97f8ac79d4ed77d3ed97eea7b47a27719da9fc7fe4f6b9b3ee9e7e83a7df59d05bb3ecd7ebfb25b59cc9b70dc6752feb3d64dc5768fa6bf89dc7f64f6abb48dcd752ff27a2ba97a4f5fecefa45f4ac97d3ceaaec6b731b64ec1655d2dd4afa5ee3f705dbbc8d8fb6c3b (by decide +kernel))
    (k 8 11 0x20ba5ff8ce95648da5f60ba87fa2ec8fd2f719d1aec16e63679b56dc674f3b05b92ea5e8fda56e5ba87d43e9a641c8bb82d9f6e0bb1ff82ec7fd2b705d3edd3f62745fe67b31d93dae7e63b2bf70dc16ea7687d91fb874fbab9b82dd16d03719d2fec9fd23ac38d76b9d8fdb26d3b68dd33fc7f63fb23b43ddff663a7dd48c6bbafe9afd2f747ba8e9f76a767ddafd9fee2765fdacfce7e2b25f62b51fe1747f58772bb61ec9752372dd3eda2763351fe174c6e2773fb8aeddfe47b1fb3fe97e43d31b92eb86ecfb39f8ac67f3eed86a9ec7ecaf25ed2fb15a7f6c3b96ee2f4fb719da3fcc6e27733ba0eccff1ff1faa7e89da0fd16c674d7647b45b98ecd7e17f8ff8fd35d85fccec9dd4ecbf745dc7ecfe82ec7ed23a5dba9dc96e4f6abb (by decide +kernel)))
    (k 8 13 0x47f54341656ec17ce7717d85c5bf8fec8ed3b685d95fcfe50fcff4dff1fb37e98fe2f246e37669d8bea4ed0f24f4fbeb9fa9ec5e49fc6ee37b3ba37ab9a2f693f43c71d49f9e7663715d21c93f3eda3768ff178d76abb9fd97ee57a95f39fcef523693a57ac3b9deacea6ecaed0f73fd5cfc5fd57b1df61c7dd5cdcaed43b2bf61fae636dc6f63ba91f55da4f4fbeb9b1dd97ed73ac1d8bfae7d276b9d8dcc3b27dc7ed73ac9d2bd2bd43da4ee63b1fa3fb3ff43fceee57b3bd9ad3fb8fd47b56eb26afdaaecff645d49faf76a7206e3fb17f91c7dd49dae6e3ba7df95ecc6ebff1dd8fdaaee77b13aa7207ce7b2df59ec66d73677daee9afe27695d8fc7da576abb9fdae7647e93d91d1fd5cfd16e7775fd9dc93f89da174fb57f65bf05d5cdb2695d9de61dc6ecdf697b (by decide +kernel))))
    (s 112 (s 83 (k 6 9 0x93d99eb0fd63216d5b2c76632b7e6f70fd80d3fd85fcded0373fd87d0fd46eafed93abff49da1e99da0750bf3ff85da87553a85b8adc36e17a7fd3cda07e1fac3f46d9e74bfe7f90f69db (by decide +kernel))
    (k 8 13 0x46f6eff0593bb3f9bb679da0d13f42eaa68ddc3ee8fb0ff82ea0edbb4ef657a7df5eeceee6b71bd3ffddfe1f51ed5770dd93fc9f4f3addb9deb26e77a4ff42d0fb9adc5e4edcced3bb35f46ec96d0b327e4faddba3ed2f6abf3bb87dc06dbbac9a1bf05d4afae6cfba95957689d9afb768eeccf68ff3ba6b70fb3fec3f5576c9b4edc56cdfa81d37d37b46ea0751bf25b8ac59d42db26e43a83d55d37a676c9d40d27b6edaaf657a81f93d9f756746ee0b70bb42ec6fd23aabb42eae6ea7b1bf46eaaed2ba8597367fbb1eaa76271ff53f49ed576b99136abd4ae8e753f689b55eae69ffa1757325751371bb4aec5f64b6a18f36b9d45da4ee2b6abdaafccf4e72f751b2aecd7701b5fd9f7557e8793faabda3dcee3fdaf74fb2e750b693b92ea7fe3bb47b54ea7fe1f2ae9dd9ffcfba89b91ea4e4fc739571aee03697b (by decide +kernel)))
    (k 6 8 0x9dd58d1d987eabd99c8dd55eb26d3ba9ff58dc2ee47b33a37aa7f9ddb67563516e17ab1a27733d5aec6ea9c97d44cabb8fdc26df36ddb (by decide +kernel))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H3 :=
  Colour216.excluded
