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

def initR : Nat := 0x100000200000000000000000000
def initB : Nat := 0x249268248208000000000000000000000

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
    (h126 : c 126 = false) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 81 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl
    · exact h104
    · exact h81
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 120 ∨ i.val = 114 ∨ i.val = 126 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h126

-- 114360 leaves in 986 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 108 (s 141 (s 115 (s 130 (s 142 (k 8 15 0x5fea47d33e63d3ffcfea1fae6cbbaa1f54d4bd4cdadfd6faa9f23ea474ef699b5fd9f6f23a73a1b207e87ab788fe9fa0ff43d89dd676a3436e2bb07f89cc1b22ec96d236c3d41ea47df3b159376b7b4cdaf6d6fa71d5edb5f583713d79c6f8c7addb6beb7766f663d89de06ce7673d86ea6650cc3b6dea87dafa3d8e7266d6f707d6bcd7d47db06e976bfd50fba7eb7b45f7cfb7757fed7aa370db93d9bf5bb247d33b07d48dadee27a65d53db0ed5368db45e99f513e73937743d47eb0fce7a6f8ef23e60dcdedd369bd8bed67d274dee93ad7b92da3f617e8d983eb991fa8df61d9af4ff1bec5edc64fdadee0f737d3ffcbe45e9ff65f1dee93713b52dd274b3ab98e7b159af76dba5eae690ed2638d9f6edbb51d8ad15dced9c7e93713ba1ea9fe9be9bd9bec86ce370dba0edd7ea318630ec37687b41fa8d17ba4c73ba5dd4752749ee4b6b5b (by decide +kernel))
    (s 107 (s 138 (k 6 9 0x4f768b5869bec268cd4db8bd19d8fed86cbbeeda9bf3fb5bec1ed03a9ff5bca5f9aeafe4ada0ee6bb07d89c7df5bdad7587177e6be95ba6ecefd4b749b (by decide +kernel))
    (s 147 (k 6 9 0x17bd9fcc1f46fb0766fb2599f6b5b9bea96d6bab1af719f69bb43b88cb5d5bc5bb9fde2ecffb63f7dc8df60f97753f307d6f296d076bfd9feadee9bb3ff8ffa37d8367fd60cb794b699b (by decide +kernel))
    (k 8 14 0xb1ed67d2329641c8bd96fd26d4bb19b52ec9650ca1db1da97677743b3bea7e52fd1f60f749d9ddcb767f527e4b41eacdaded6fa8fd8fcbf9831fea1fd275074d6d2b6c1dacfb074d3e07b4feadecabaa1b46db3f6dbf4dd67d59b3deb3ea4dd1f6872de83dad6ce76a5d3dfd37e6fb4399f73dd3feb0ed6fb59b61eceee7f67bd3feae7d4b683b3feafe5bc99b9fec97e0f685b46ea9660ea5652d35b52ec6751b6b7b5feae65beae690d3fb5feac667da7f507ab7f2eda96e7fb1fd9ddc1ed0b6b7d42fb3f69b3b69afa6e4adb3f507b35f60da36ce7781b9feb3e96ed0fcbbe95b44ea2f59f68dbadecb7e7b50765bf43b2eea36d4b68dd60fb07513aa5b5bda66d6bab1d96fa36e9bb2dfa1da2f63fe77d35c9ff9fdadee0f74bb (by decide +kernel))))
    (s 79 (k 7 9 0x5fea3fdb7307533683d6dfa0f56b20f56f73bb52daf7503aa5b93cc1d52d19a4b68fd5af9ef63fa89b83c95b47ea0e5bca5b9ddae6d7ba7bd8ffaff5f7655b58ecdf5f72f6d0b737db1ecee8fdbeea5dc6766febfd39fbeed7ba6bd5bdc7ee2b6bfd6dcbfda1fd6f6174dedf720ee4f709b (by decide +kernel))
    (s 72 (s 121 (k 5 9 0x39ea6fd1f30655d1fd52c57d37d9dfd3726f54f71fd7dc8bd9bda3ed8769bd52e9bee3feb7b (by decide +kernel))
    (k 8 14 0x84ec4e67ec9ed57a8fd67daf6e77a77d45c71f44ec3645fcdee2768dd55c83f55ea66e4f6bfb93e9ef57b6bff93ec7ee3fb33a27516e27aa9b5bdaf757ba71f89faaf507f27b92da0f63fb43b31d1fd9fda3f5b773bb5cdadf653f0dd9adc96a6c73d5efc369bd9cf61b5ef4e756761b737b5cd45b29ec374dfe53f8fdd0ea1ea375b7e53f8fdd36eafb37b52c73d54d4b97373bba4ec5684ddcf67ff1fda9daaf557abdbafeb0ed37ab7b2bd91762b2ffd0777bda9d0d933689da1fc7fdb7727baad9cf693e8bd2bdb0fcefab7f97d9bfdbba99f2df99f627e7bb3bfa57503a5df5edc57d2baabd89daa6d17677d1bcfbd86c7bfabdc9e8bdafee13a8bf37e98f51715ed376cfb8aecdf517a71b4dd59b61fa8750bf15f84da97513f43dabdceee6fa57f41d3b94349ed1f763b (by decide +kernel)))
    (k 8 13 0x29f5374dfe6fb27b3eea96a9fa9e39eac64ddc4ed43a77f53c7ff9fd27d9ff9de52f8bf513eb9b93ea6ee3f6b7b93ec4e3bfa3e52fc975736abb92e9f765b2a7d33b27ba9ea9eeb7b6ff93c8fb44ea6ee3f6a5d54fc9e53c77d45c8fb54ea27d37737b97eaa74bbea9d44dc7ecf7aa7bbdeaa654ea26d37713b3fedee93ed8e9bfd6eafc99d97d9dee4fb1ff21e9fed374fedf76c3b52ea9758368fd9dfae6d73b3f91f2aed73a5dd3ef986e7fa6fb5bda574fbf09f86ea6ed57a85d9dd2597b6b9b5fdcff57ff37d5eeaafd6f49ed4b6bfd93fa37cfb426e4fb0df93ed0fe6f4eece7b6f913a45f93dc96d73755b3ee9ffe27b3f91f2aede7683b (by decide +kernel))))))
    (s 125 (k 8 12 0x23f5dfe7fa4fb17b52f9af4f34a7507711d94c7fb3ded46d63b0db5cdce755341f51beb1a1b711d42ea6e47edf6d1fa7d9436b1b77ec5e52dc56d6b6b9d7cea96cf7b35f88eb76de772fd9fd4df94c8fd9fca1a2b685da6fa7686db5ee5fa71d40ea8697daf757ba81b52d35d7cfa8676dc7ecef663d6eece7cef709d9ad0da934bed7ba71d54c77b2bea6ee7f66fb21e86e76ed4757b78fb50edee27dbe757bea58ef71791f691b61dc3765fed7d97ea2f5df6a5b4ae8bf65f71f987677b41ebcf56b6a5f79ea97cefec3b41eae6cff715d46ea969cdad754b4566bdb0761ba89b52eaf765f246df3695d61fa86e4f68fb5cea5762bf09f39da475f3f27b3dead7daf69fb55db5f52727e9aec274e7f2793f6bdb3eeb5e4ffbe751fa5dd55d90edf3a8b8f7673d93c9fb5edc56d7bb518efa93d45dc4ee1b6bfb (by decide +kernel))
    (s 124 (s 97 (k 7 13 0x8fd4dd0dfa1fd674fff55da2fcc6accdb91f69dd5fdcdeeb3b45f83d9f754b43753b713b4eea9fe27a77d47d4bb96eaf7eabb0d9db6bfd47cddb9cdc3766b671b37e9de38cbffa1ec7e9cc8fb93da1754b2dee1bb1597ba81d4ad986d0b26ed23735d8ff9ff537713f93ec4f5376bdb79da9f61b517d83aedf3edc9f4e3f25a2b2ff5336bdb86ece761bf35ba5e9fe86ecd6e2fb5bda5ed0ed1f727b4dd25b4edc4f4efe9b8ffa9b93b23ed4b71db (by decide +kernel))
    (s 77 (k 7 10 0x42e947d0ba398a3e8da8f685d28f9a7d233b6d23a45d92da5693ec56cdf725d8aeab6d636bdd79fa468aea4765f691d76d8bee3fe85d79fa0e52e987e3b6a5d40dd7f4cfe6bf76e8dfd0bea7b39dbbee3fabdd5aca5a2b68bd24c818c36efd39d9bed6f725d41c9197ba83923186d7ba91f8eceff39da4752b2474f7691d4cdaf7e2b6bfb (by decide +kernel))
    (s 82 (k 7 9 0x1ff51f1ff533683d3febbf4e7677b9cea3ecd7a77a4fb37f47dad6cffabdb55d9ef4e7b37b23fc7f63bb13b79f9aee3fa47f8fec4e79f96e35d9f6e13b1ff8fe9ae77dc5764f685d79fa4622fbcf5574dee27677b9bea1698fcfe4fc67d35f9af50b66bd8adbbed076b7b (by decide +kernel))
    (s 72 (k 7 10 0x157b25f92ec1fe4bb27b67ec4eddb713d47eaafd5b715b4aea7683e9c7627695d39d9aece7aeff84ec7f62b727b47da5764fe8ff47ebb6d576bdb5ee987dbba73b8ad35d9cfc569aece7d1bf3bb5eebbfccba8db39dc76d3babdf5eec7e8ae9f6ce374bd9ccddd9ada36e27699d46d0df86ea5692d13d91d15b5eda37613497557b35b89db76e4f6bfb41e997ccba7db89ea16d07aabf89e9dfe2babff41d95ed7b6b7b (by decide +kernel))
    (k 8 12 0x5fed1fd3babd9e7725d94eb76e2b3bf64f6b5f92eca764bf2796b69db4eea365edc76de7b25f40ec76d1b23f4f749e92fa76e2ba59da3fc7692daf6d0ba8d97be7bd4edc36d3f727da3ed2fe0f6b5d41cddb98ed56a2d0db8eeab7707ab5f8efdb6e9b71dd56d55b4feaf656d49b86c95d93ead6e9be8fd56dc7ee2b6add93fab763b50ecd7ef3d8acb5d8edbbee1bb15a1bb159076efd77ead6e2b476d7f747db6fe569bd39f8efa0f61b4e7de74df69723756b2f7e7371dba2dad757b477d7ba83b8adadee2767db (by decide +kernel))))))
    (s 121 (k 8 13 0x9ae9afe6f53766b1cfe63721d4dca5d5efc96d4babdf8edba6e27b3ddb3c8fdb3cefb89c73b39ebbfca3b59a2774bb67ebbfe2749ed0ba59f56cb1d56cefdc5faf6ce7aeff9aec4eebf6bdda4dd2eeb3ab1f5aeaf6d07b37f89ca5b93dc96e4baa5a17b3dab7b35f53d37f6bd25ba5dc9764bb37b52ead759f6efb93dc76e136d7d9bfd6f6bff13b8fe9f765b6b7d77fd9fd4bb1fb9add4f66b2dfecf1cfd4ba99a976a5d61eae642fd56e73731b8fec9edbb70bd5bf9874cbea5f67d55f5adba64dead63efa9756b23ed6ba77d4dc8f94b755b6eda6f56bb35f47dba653eadfd6beb5d5aecdece77399df73db60eb0e45ca9d77faded4bf31ba5eb3f5dfb57b9edaa75dff57faddc4ee3b711b (by decide +kernel))
    (s 131 (k 8 13 0x17bb0df8acbdd9ced6fd53516e2b42f6aba8db85eaf6cdfa8fd46db0ed4b71db5cec268ed15d9cecc766f456e3b6b7d5ed41f98fa97e2be91d52d15f8ed92eec76b5d5bd15f5cd09973b09d5adc76ce7769da9fc57e73ee9d9ceab68add06d27b15f8edc4eddf6efd8ec77d4cd25b9deaf6d4bf4bd92fd476c7695d92c73b37ec7f51f6a5d41f9fee776b9b9dea47627725d8ac91f89fbbf54b6c1b67da9763baa5f9fe9bed4bab9a3bb6fb9fc7fb41da7e5eec969dea96e2ba8d94b476e3baeff89da46d6f695d92c9ff8cea96d73e99d58fa164fd25d86d1fba1ecee38ea66e534fed6f6d7ba9ecfe3bd19d46c8fb94ec7e33ec3667da3751f6d7b54eaf65beaf637daa7653e77d37c4f8c76bda3f71fd8cfa3ed9f246d9fa8f9bbea9d37dc76d876edb (by decide +kernel))
    (k 8 14 0x8eea47d4b4e763b36ed1ff25d5cd27a4fac194bf3bdaffae6d5769fd48ec9fcef69b96f71fb74ec668acb596f1cfe47a53d41c8fa2ba8ff6dcb78e769fb5bec57d23763b48eae6d6fa73f48faf75db4e6d3768fd67cb7a472a7687f43dafdadf6734c762b637bb1dc5762babdb55e9bf5336b7b8aeadfd23731d5bec46d73673b40ec57d7ff15d91faded3771db9aec97dbb58f66bf31d88fb76d4bab7f9aea965edc76ce7763d39fa7fdafaa5d56dc96d23addba5db3f5bb4d76ab476d432b767b56756beabd67d73fa8dc76e4b727b3eeccf67bf35b88cd7d26d3df9eed37e23e7db4fda07623f55f3ee9f76f3e5dba6dd374bbe7daf3f3dba4d1db5af9f74d32c656dcd753ff1fd2efb6f56beb78fb69ffa6dab688ede74fbf3dfa4c5db5bd1db52dadf62fb31d47d35bb1fa7ed5b4df6cff1db5edc56e136efb (by decide +kernel)))))))
    (s 119 (s 107 (k 8 15 0x11dd46faafd8bf3dd96cabd8edad6e132af54b1f7583aab8bb68d94b20ee23eb5d8bd4bf9afc27df7b41da2ead6df7236e27aadb4ce9cfd1baabb55e9ff5f776fb91ea37e7373db52ece7553266d6b1ef49be6bf55da9767349e46dcb6e236c5ba6ea97e03f25b96e9afd4beabf91ec9754b6b5b80fb17513b39d2ef9af51b671d35fa66cbf6ad94b2aee83b3796faabb54ecb7d4b739dadfa9e91dad6e2371db55ed37e6faabf9beaafd6f689d52cb5b8edac766ff09b7adbcee73aad917b55b9ed1df46eaae8ccadf9eec77e4ff37d58fc4647ec76e2b6b5b84dcdf51b507e234f754b1c751b71db5afc06d9f68dd52eadfd576f594ba9f94bb2faeb7339f76edb (by decide +kernel))
    (s 91 (s 137 (k 7 11 0x8cec1fd7baabfa0fbe6d27aa1f96d29d83dbb7e97b3df88dccf6bfe73f6efc563ee8bf6b76cfa976f9b95dad76c7b41b41ea6fd33af5b6edbe7e736abd55ea4ee5b33f66757fecfa7df50d39b7cda4f5bbeedf9cea4ea0d53bafea67e2be5994b24667dc1ee3b6f5d46fa166efa176336abd41e986ea7af9f88d69ba0cc5d7ad1fa5b719a7368dda2d29f96d1dd96d11b54db7773f5af67bf57b7ae9de9fda8769fe6fd9fdb3ee33ab594f67dd46fad7cdfef9d44fbd751b66bf55dd6ee976f3b (by decide +kernel))
    (s 132 (k 8 13 0x107a8df55fc6667ea375576a1a6ff25d7cfc468ecddb2adb1757b2ffd07addb98ecd7d7bf19b42db1757b46641eb76e33add9bba55bcfdca758badd8bf69baaf72bd79d3fb5aebd7d7b3e7657eddb52ea464dc81b6eeae6d0b6ddd46ecae48dbce27dc5f5bbb29b5aed3eb3ecd6e8742ed4fb37da1c9ba1761fb85ea7e48d55f53ec7e95dcf758beb5d7adbceeaf70bd48fbce27d9cee97729d5aea06cfbe79d5efcaf69fa73aafe9fb5add2ed8ba81d39e9e6d7b667d3ee92ecfba858bf70bd4dd9f750369fd85e99ece76b5b8eeaf655dc77543737ba6ecd652ea0f53febdb85dc66e5fb11f88ea0ed03b37d5edc76dbb715b (by decide +kernel))
    (s 122 (s 133 (s 77 (k 5 7 0x39ea0641f9f751b476e63b2d96bb1dd6edcdede76ddd9cd23a53715d3efa1650eb7640da274e7699b (by decide +kernel))
    (k 8 11 0x129d41ebcecd3a6f907e49b5cc6fd5ce91fedf647d5fc67ba1ed6f4dfe6797f71dd9cd01d21ebcec8f723d33d9aed0bb2dd8bdc57557683b1bdd8ee63b55d94d9df507296dbbf59d9bdc7756bebf9bb52f66f126d7312ed7fb4bf8eea0e6eda6755750f6abf29b91d8dee9f67dd25c99fb1faffe3ba5bd9bfbcede7a7dd8ed926d43689d52c8d95767dd50fbcf5bb6b994ba89f79e93fd53236d5766bb79ea666efcb75dbea1b22e9f7d8b196e6bb29a5b4e68eea966ec77a2b6a5d46ca9b55da0ecbf737d44eb163eec8fd1b659d50dc774fbb4b943717d5ad96f6c7eabb3bdd6ee5baaba3bf01943a91b44ead680eaaecef743b6eec7747bac5d2cdcb6d57757d6efad6a5d96760327eb3fcc769f723b35dcb766f2afe6fb4fd91db6ee9faa9dabdcdfeb3737d9ccedd94d4fba7ec5eb1dd2ed07673b (by decide +kernel)))
    (k 7 13 0x4e763b4b74fb27ea6ece68ed98ee73b1df2eea46d0bb53a47177d331cecfba839036a1b5aeca74d7a9393367db5fdad754b477d57731d79fcdf63b723d55ed469bfdbee6fb49d37fcb6e2b74bac7717b91ebcf65b6abf4cd4df96e9cf6dfea9a476dba3b68ddadea4e8efcdeeb3b49a3bf23b53ead757f186d4bab5a2b753da6d39b96dbe6e036a7d6eea6694c4988fb6ff35e98e30fb7750b637bb1dc8f48724e35e8dfec7e49b2fd9df583a37b91e93ed0badd94f6938e76f9b7cec7646c99d41fb76ddb707b (by decide +kernel)))
    (s 142 (k 8 13 0x107d32fb77e6bb399bba7df8ada4fd7b72dd44fc8766f376d1ba5ff91d9af513a7b91b68b957711d88ec0676e97f62370bb55dc1f64bb01b9eea2766b711b5adc1f5f3a7bd85dc46dbb711d88ec2fd576f9d67d078efb75f90d0bb6ede06ce770bda6ead62cea27487e6bb55dc06e63b5bfa6ecde80dad755742ee236a9b44e9be80fd5f65bf41da1ecb6eeb70bb40ea2e88ea26d6b715b52dd574e3eabf5ef977513296d57b31a5beedb50ec57e0f683d55faf7d4b3e6e2ba89d55fa96d8b406d236b5d88fc0635ead7e6faf9b76ec2ed4bab5a036a5d85d01b03673b98ead7e174e6cfba83d39dad7eebabdd91ed6ee93e99d98dd9ee176bdd5afc06e2b69bb (by decide +kernel))
    (k 7 12 0x8dd6ecab91ba85d6ed916e3fb37b41e9cfe2bb19923691d8ae99f4d7e73b39e9ded07755b6ee9cf697377e23733d96ea1654c83b8cdbcee1776fd39fa16b1fb775e7e83a3fb37b88da4750ba83faadd2f557ef3b85dbe6d0baedf46d15d5adc1edbba73f42ece6de7b2f9bbe83d39dbe6d6baddacfaddd9bdbcfe73abdd30da2641dbb7523673b85da6ed23a9fd98dc57e17f1194baabb42ed57e634c76177079bb6b9b (by decide +kernel))))))
    (s 95 (k 8 12 0x8ee9cfe13eb5f48ec77e174266edc4f4b3e8da3be7df5afa6f657e99d8edc9753be959236ddb4eec77e4fb39f4eec9f673e8db80da374e7a9db8edbd6d3bb17f40ec77d3be99d46dbd7dbb49ed236abb40ead7e2bf17d8aead7d9f673b48d15db1fc5f4e7749d8eecd6a4fd1648dc7762b723f93dbd6d3f6f9b67ecaf66bf37a2f763d39d15f95cf9d9bfc76e4fb2fa2767db8ae9ef52b69ff8aec06d3fb15f3efa4fd3b476e17b51b5cdb7763bb07a2ff67b35ec5e8eec2ee4b713d38ec9693d9e764be9db8eec8fcefa93b8afa4f4d7496ce76f9b48dc074e7af9b67fbe74f719edf3b23f8eec0667da9ed376bdb (by decide +kernel))
    (s 101 (k 7 11 0x1f7613aadb8afaaf53f3d6d6bb4fd4dd37b5ae9dfe4771db92ea9754baabb52ead6e2b6abd52fab649ea2e8afcb74ff6b5b8edc27557f1dd3fcb5b7adb6ee4bb09f93ed0e55fa868edab7e0fb11a3bf1dd80dc9f4cfab1f3efcdf4fbea5b8adc26d6b6cfb58ea6f4fbb09b95eac7cfbf39d46dc5f54beaba5b6f5b88ea6f69b737f4dece6e3b6b5b67ecd7e9b4dfce7aabf9bfc96e47aabd50d37b8afa4767371db56dbe6d37af59f7b07a4f719d41ebeed4be9b963729d91fc1fe47b1db56dc2f64fb29d8bdbeed736edb (by decide +kernel))
    (s 103 (k 8 12 0x2975433e764fa91f50fc1eddb6f9d48fab7d5baa1b8ad9cf63bb31d4dda9ecfba8fa13f37b84ea67627ef9b93dc4f54b23f64be91b83db77d7b715d8cd1dd93d15a27711d9cfc8e6eea9ed376ddd52dac6df3b1dd83dcf74b7edd90b4df527e8ba4fa8fb7cec762cfab619ed2fe6f27ec336f9d5ec659f3ab191f685b8adbe764bf17d9adc5f60f1ffccf456e3bb31ab3b1df9bdab7693b1da6f735b93d9cee13707d8bec1e5eec56e1371da2fb1da4bf27b95ec2f623f01a5b711d84fc2e4ffcdf603715b8aec27e9bea9d9bfc07e13b4df8ad976d17b11b8ed9f6e4fb1dd88da2f623f1df80da26d4b6b5b (by decide +kernel))
    (k 8 13 0x52eb07d23aa7b8aea97cd3a7ff52fc2f66b426d7b68da336f5d49d43d2fc47d41d9ffe4f6a5d80fd07cfff17b29e9cfd3fb43a4f6e9d5ecc594be83f8bec9ea1d9feedfb1594bf27d29dab764ff43b49d9ded57673d7afa4660ca1b93ed37d3ff4dd8cdc57de7b15d7cc37b3bd07a2f1ffe331cecbfb4df46ec8f4e7e9db4fecdfd1b1cfe2ba7dba6d9cf617e63d3ed15b96dbe6e0fb0bda4ecc69cd15b3bd9cf55341fe9bb39a2b72db8aec8ee3b6f5b34ec47e5bb07d4ffa26a8c8ba3b681b5cdc1f4a3ef38fbe83a2bb4b88fe7dfa0ea26e33b09f93fc1e74ecafe834b68bda0ecff715da6fc27ca3e9ff2eec57d27b27b8ed9ded4b6b5b (by decide +kernel)))))))
    (s 125 (s 107 (k 8 13 0x4d754ba67953715db7c57b44ea37e6bf29d40da3754b67fb52e9ff4e76a5d3ffd2ed4bb6fb97ec8e52eb0ed636b5d44fa9693faaee0b68bd54fc47e7fb23a6bf09f8bed3fd83b2ba7bb2bf9ad37b9bed9e9efdbfe2f69fb42edbfeb7b2ba7373df9fdc46d8b68dd58d31da6f95f4ff3169ad9ff64fa5fb52fca6e2f6f5b60eae750b73fd9efa9769372bd39dd46a4eae750b6a5f8cddbee93ab5f40fae767fa9ff5adcd6e3330f53f316e9769fd3ed4dd9ed3ffa8dcd767b18642d3ff50dc9ee0b6f3b94ecff62b296badcff64f1e74ff685d52cabd52d75ba3d95ee47b4dd94d47b83d97f4ff27f4f3679dbad9ff4ffa9ff3cdc1ed57a9fa6767bd55d51d99d51d8bd3fab7b27b35d9fe4fda0ed736edb (by decide +kernel))
    (k 8 14 0x2375d32975f345e9cf99edf3aa1d82dc9fe0bb19b48dc6764f3b7d73af5a032375dbf4fb4eea376e3f29f9cd67b60ed46ddbf27b8bdb1768f15fcff2f766ba7f9eb679b82eaa75eb693f7ae94fcff68db98ebb7d27aed9536f9d8ff9df4b76edf93daa75ebf47d31fc1676da36e33b158dfb1f87348e76fc9ecf3707b61da7ed3fa9b97bea1d38ea4749b699f96fcaf60be7db88ec5e46db16d3fabdb61da5764fa9fb8bea7fd87727d55fc9f6b7b17b48dc7f653b23f9cfc1ee2f48f4fbb49d91f8fe46d97ed3ba7d8b71c6cd7f1fa0fb39927727b4fdbe6deb6bfb (by decide +kernel)))
    (s 121 (s 107 (s 130 (s 147 (k 7 10 0x30751bf25d5adadf56fab593f78bb92ecde22edbed3fe83b3bec9763f27ed8b71fd96face55ecf7ed372393372dd7aecef53fec1b59ccfb0b71fda6dd4ee3baabd96faaf64b4f6ed36abd8ecc5a9b72bb5aebb676ecdf69b68db3eecdf69b6e9d4ff9f756373db5cebb6d076b5da6fa7f54bac3b97d3db62da875db2df68bec3a7b699b50ed67e4bb51ba9edcf557546e9bb59b1b76fb5bec0764b2d6d4b33ee3b73fb (by decide +kernel))
    (s 165 (k 7 10 0x3b750bea591fab5b45ed4e42ead7d1ff13d61dcfed1b6b5d41ead63fda67533ac1b5ac8db9ada3763becff95e9ffcffb6fb4fdcdfd67aa5d92dc77693b6db95dd3ed4bab59eb30e46ec77cd7e65d3fdd276db72bb9fdaded1fa9fd9bdd3e5aeb3fd6ba71f67fa36e7b526e336b7d61d3ff3fd23d55fa7ed13a8fb9fea3e4cea7e41da9765ba0f8f7759d9aecae96da26d5764fba4eaaf54b69fd52c6598369fd9ad23ba4ed668efd2767b73fb30da3f69f4af66f27ece76c5b (by decide +kernel))
    (k 8 12 0x2df6b3a7d9436b7d80c8db4fea965bea7e3ffacee33aa5f5cda0ed57a9fd91da6767ba95b50e947e03236d836b1d5bc8df67d9cece3b69f9eec47e7f749da7f9af56ff3fb97ed3e5aecf7d434feee765bba4ec6646fc676435ded8bb5bb5bed676db735a7f737b5beb1751ba6bf5bdcfed13eb7d2fc8f94b6abb62e9efe7fe5fd2decf7e7fe9fb60da0ed6fb53da6da27d07a5bd4ffcded8369fd9bfb3ece7657da6ed3e9fcb7b40ecf7d332ced734ff6e72df56fa7db46d3fda7d73ba4d96ee6bb19a93f49d4cca1d9afc662edcf6d6fb199331f6d4ba8db9bda975672e63fea7e5bda0ed0b76fb (by decide +kernel))))
    (s 136 (k 7 12 0x167d52fd3fedfaa5f62d94767ba618fb6c1f98ca598bf33d4ffc0767f723b46dab74cb25661ea96ccbaad96faa5b8eddbf64f4dfe33237e27aadb39edbfe47a61fa2e966d1bf39b9edd376fba71a7ff37b91d1db44ea3fedfa9fb96db16d576add46c69dacc8dd9cdcf6d83b35d67dccf54b6b7db4fc8e93dcaf4fbea5a7365fdaceadeeb3b39b93c73b52ea3e4fccf95372db62ecf69ad37f62ecd69bf9cee734ff56fb5bb80ca9b2fed9e80fc9ee3b6b5b (by decide +kernel))
    (k 7 10 0x9eecf767bb25b5ada37553ac5f55dd36e73a8dd62dd06d4bac198b49f56f33f4e3f45d60da36e6fb4b95319759ff27b52dad6d6ba7ba4fb37f97edc7e5b6a5b97ea3758beb593f78dd62fc9f5532d6e674fee476abb8edc07d57b19a4731751bf23d58da16e6ba9da6baf5b62ec5fe9fa73f62fca6d1b759d56cb7d7adac6d57b01d91dd5f58ba7fb5adc76e976b5d9fecdfe47317d1b723d94dca769bb25b58daaf51bb01f91dc0767fb01a6f723a47a73b5adc76e4f709b (by decide +kernel))))
    (s 103 (s 83 (k 6 9 0x49f60b0ef6f72174dff37d1ddd2f4df1eee576c3b6eea3751ba71a6f30ed832ce82da46d2ba57d93fa57cdf71dd93d11f95f9ae98cddb37eaf7d634076132f7d0369d91b69bb (by decide +kernel))
    (s 91 (k 7 9 0x2874dfb2bf32c7dba3e91fd43b2bf9bd8eed1ba5f8fbe7dd23fcfecdfa99dafd2bd44da96e3f66bb82ec263eea064cfc2f50b6ddf52da4659da874afb01f39d37d7cecdfe3b76fb98ec0637ecde89dce6e7ba8dd37fc4ee4f6ddbbde9cfe57a8df2bfcdf513b2bb8edc9ee0b69bb (by decide +kernel))
    (s 147 (k 8 12 0x82ecaf56b65bd58dad74af17ea7ead637dc175f3a7df5edde75432d6c8f65bd5ae9bed2bb05f37eaf6d2375fd5ae96ee7ba7dd1bd9bed4b71fb35daf7563417eefb25f52fad6cdfb73a0bb05d52db0eafdc7ef17b738f3abdf82fa9756b63bf4fdcf7613f73f9fda8756b2f751baa5f5ad8eed63aa5d5ad96ee57737b47dc1765bb05a2773bd92cddf42ed2fd13b09d42d91ecb7b1fa77659d84eb6ee4b6b5b52da97603a99b47e95e40db77d43246d676b3d2ffac756723fcb76bdd6eece6d7ba73b37dcd7627eddf8eec16e6f6c1d59c5fa6ff23b82ec774e7a73d3fda3e6edcef503e8f91b6bdb6eed7fc932074ff66fd52fa3ed876a1d47ea066edacec8f753d48c958d7b3191f2f7d672c66edbb763faf9f82dc174dff3597b6b191b709d9afab764b685d82da86caf69bb (by decide +kernel))
    (k 7 11 0x167b5ff89fd1fd83a7fd3efad6e57f2bd8efc2649e9fe52f9cf6136bdb8eedbfd3f23757b4aed8768fb46e9bfd7bea9d60c8fdaacbdb95d9bf57bf3fb4ddaf750beb5f40eb76d1fa91b3cea066efa6ed676b3d95ea17e7330fd1f6bdd82c8df98ea17623f39f61dc175636a9d9ccb3b6eda6ecaf737b (by decide +kernel)))))
    (s 91 (s 143 (k 8 13 0x3dd4cfc9fd0b18646ead64fd9c74fb4e7cf3b2bd1dc638d7685b2fe9de4fd91ed6badd96bab9d6edc46cfba5f917a77b6efc4ed0ba9b9232e75b7699a0b66fb46ea97d33addbace9f74ff685b42ed47debea5d35face9dddbedbbb77f44fa7f4ef296d672a6d43adb9372cea0ebe62ff8b756766fb2dd27b6eeaa7e6baddf7cfcd75f3f05b37dc4ee6bb19f89eaf757368dd52dc16cbfa6f8d7f27d3bdce75676a5f42ed07d632e6dbb711bafda6f57b49f567b27f5eda4754be9fd93faf6cdf69bd45ea9ed1b705b93ebe662f9ff58326f4eff0bb60ec4edeb6a1b9febe754f6f5d89ece6ecfa6fd9fdc9ed376b5b9ee95f477a7fb39dd07673685d88ece6ce7266c7faf9a1711f683689b9cec4fd17677fb3ea2e53da1754bf13d9cdacedbb737b93eae652ea27eb768bd89d9dfe03af5f5cd2bf44e9decd76abb (by decide +kernel))
    (s 139 (k 6 10 0xf5d80ec7758bf0bd98dbd6e9f709d7afcdfebff09d80d4fb53da0f4fbef5f59dad753f2975eb5be3fdaceb3cb5daffa9ed873176834b7623709a9f72bb (by decide +kernel))
    (k 8 14 0x37ea9fd07ab3a6f747d8cd4196bb11b8eec26cbff2bfb7eacf60bf5194f737b59ed1fe27709d2cc85d59d9bf54f751d9bdbd749724ea8facf68f713b3fdd7ed37a6bf53c6bd52da9f4876a7d6dd23b5cedbea3d0b9676a7d9eec8fedf24e85d67b85eac763b426e3bb41a03749b35e8ff4dfea7b60ecc649d9bf60baddf58fa0ed5751ee5765fb3bea0e21d13da4fa9f5074aecbf6ddd82cf5f6eea96d6767fba7dcf7603f0ba17b0bd6efd9ed6776fd2bfbd761776fd85c6fb98ea97edba659eb67fb37ea374bf76fa6bb4d9ebb4dfb5dc2ed37701d85cb3b9bda8766317fecfb05d2cd6f8bf66bb98ea97e9baf5b3fd9bf4bf5bf4dfe6bb4ddc1768f2cee57777da5fd2f4ef693a2773fb7ae9fe7aedbed83aa598bb05b85d95f6cf2e747f15e2fdb076df72bb37e8b7e17417d6769fb (by decide +kernel))))
    (k 5 10 0x14fd91fc27d6bab3a0be91a4fabda0beb9b8fda6f657f13937b2bd3dda875f34afe0bf5fb37dd9f66f7179876a7f (by decide +kernel)))))
    (s 109 (s 124 (k 7 11 0x4e765f4dfe87ab3a3f709d67d94753327fd2baa5987b0d90b6b7d96fbd7d83a8df37d1dbb7dcb7523ab7f7ada3754bf1dba5dcb765bb1fb95fb3f63b6b3d61c95d46c91b59ea0fd4b69fb93dc16e3bb3fd41dadfe1327751fb1db61dc2f54fa8db42ec1751b6b7b48da86cffb27f8eec17cbf71dd41eca6d6f729d94ec16abdcae16ea07e53f39b4fd9cf53fe73d8efb3ee97f09b94ecb764ff29f8ee9f764f705b4fda96d6b707b (by decide +kernel))
    (s 122 (k 8 12 0x91ec7e50eacee6fb4fd9fcb3a0b71df9bec2756b705a5771dd62fc17e03773d2ffcafd07f23d8eec2e82dacee6fb3ff82fc77e034df60b17f56b72bb53dadee2f66fd41ea67507e6fb5bda7e39eacf64f6c5d5cca9b4aea36a5ec9e46fb16d4f70bd2ffa57d73e5fda5fa37d8b681d4fcb3b47da7f54ba7fb76ec363fe9f6cdf689d4ce8363edc0752329ecb3b0d8ffa7db41da36d6f705b82ece641d27d46ecfe2fdc174ff71db82eca760b20ed4faa7d45d53d9fd9bee7fb51d82d9fee3b6b7b8eed27503ab9b4ac1b967b0bf91dca6ce7b1fd2fdcb75d3f51f94d27b82da7ed6b6edd37fcaf4ff745d9bdcb763b21692d9bf51ba5fb41c6fd5bfa37d236a7b62ea3ed43707b (by decide +kernel))
    (k 8 14 0x4df64f247523aa7b8bdc17567247d4bb1dd46dad660eace8ed19d46facf51b476d4b673d46fb0ee0b69fb46ec77e53ac5d8eda46d4f66fd8acc3f82fb0f54376fd8acc3f37ec76e0bec3d82fc368cde26d1f707b48ec7f56ff0bb61ed17d83acff8ed9f757b4964acb9f4feac751f6a5b47e98fd87f39d9dedd6e5b296d1b719b95e97f51f296d07eb7d3cc8bd21f9fe41da9693ec97d2b6b9f42ea5642ea563cdaa751b6c3b4fdadf6774a74e368fd5eda565cfa37657a6fb61db076a34ee53eae74fb70d96f727b48dc16d4fa8f8dfacf94fab7b93dc7648fa86e0f6edb (by decide +kernel))))
    (s 107 (k 8 11 0x27fb4ba7fb37b46ead767f6abb58ed2640ea86d1becfb38ea0fd3fe7dd5afa7fe476a5d8efc9f69728757f673d91cb1b46fc16d9f695d52cc3b83daff57fb23b52ea7f64776fd61dcaf67fb6fb96ed3fe7f52ee2ff1fd93d3bb91cb7b82dbd6d87a5bf8fe9c767f6abb55ea66e77ab7f9ffa0ed3fa95973e5dda0fac64cc8596f67fd93ea7fd73741d3ffa7e5bdae760be9ff82ea17cffe9f96f719b41dc8f587f27da5c89963a83b82ea0fe336b7b46db3f567ec38b7a5ff41d3fd89dc976a3f1990b683d89c8db5bda86e0f6edb (by decide +kernel))
    (k 8 13 0x61ec9f537eadb9aecc7e134dfe4f246d4ba8ddacdaf766ff09b2bec9ed1ba91baced2691faf6acecfea4d37f52dc76dd368dd8efc3750be9fb46eaa751b27ed2ba99933aa9b37eaa7d53a99a3bf39b46dafed8769fd46faff673e9ff85dbe6d1ba678dfa93f48da374dfec3ba5e98f6336c3da9ed47e8bf41a4f705b4fdbb6d5bab5d8efd2fe03b05a97b51a73476e2767db9cec2e93cc3ba1ea37d27f45d46fd1ed236a5d8efc36a2ea1661faf7d7f71dd50daf7527a8fd45c8df8eda37527e8dd91da7ed8767dd8efc7751b6a5b8eeaffd83237d23705b74dc5763bead8dfb2393bebd943a8d953667f2fea2654fa37d3f6c3b33eab695fb77cdfb2bf91eb064fdc8f6332b6d1b6a5b89eb0e3cc63d52cc3f2bec6764f23ed7b6ddb8ce9cfe0bac1b53eb0ed6f236d83a93f59ec66d5321756f661d65e9be93da162bc9d91b6a1b48dbb6d9f707b (by decide +kernel))))))))
    (s 147 (s 119 (s 101 (k 8 11 0x88ec7756b68ff8fd53d55d41f92ec7696dd0ed4baabf91dc07ec3b37d88dc976a74dfe3b6b5d9bfc77e534cee13753d4efc77e6717f57fb29fb3dbd7d63a9df8edc8ee0f69fd34ea1e4fd67b52fc57df7e7dd5afc77e47b1d90f2d7deb6add4bfc7756b715b83daaf63b297deb447623b53f95dc4763354fe3b6b5b84db6ed73a5fd52dca7e5ba7df56c9fd56ea7eb3da96d43b41f48dc56cbfb51973f19b7dfae753fb53f97cbfb97eccfe336c1d5fd4bd60fac640dce765329650ea1eccbeadd48da76d7348ee0f6edb (by decide +kernel))
    (s 109 (s 132 (k 8 14 0x12dd97fcb76236a5d73eaf6e6b6abd96fc668edd375cf497e5bb11b95ec97e5b296d6bf2fd96faf6d1baf9f98ecb7e236b5f7cecb76236c5b92ed1f507a7fb1bdaf6d576bdd88cb9bb0dc975f3f25d4efcd6edbf25d79f94764be9fba6dd5764bebdd8adb9eeb7a9fda5da8673d11d7cfa967cec4673ea97c576c1b5ec73bb3ec964bfcbf693b599f3f25b4bec46d6b677d95c7fd88db06d0369fd41cc1d7cdbe754b277d07abdb92da8655dc4763b59fd7372db96ea9757b4bed57abdf5cca5f3eecbfecbb25b5adc76e33753baaecf7d8bf159f7e5fd5cfb0754bec5b8eeaf6e5b729b (by decide +kernel))
    (k 8 14 0x14bb2ff94fbb7e53a9fd4afa965cdbb7e33729d74fc8f653306d3fa9fd58ce9b2fdca753fab19d367fda0fc8f65327ed83767b8adcb765f207d57b2da7f1e6d6beabd97eaae9fdb16d5bb41f5ad37d94d2db40ea6ed4ba81f55c43f48db06df3737d3efc7e91eb16d2bab597368dd5eea064bdc7f56b69bb4ee9f7e4b49756bf2398b6c1d8fe9f64efad6d376f9b88da474dfacfb5eeb0667fbcf63beb5f5ec93b43dc7765f4b7ecf17e7cc97f60ea86e536add96fa5fd435475e7b23a5b6a1d96ca1d34d1dfadebe7d1b6f5b2aea96e6f6b5b91ecde94c91983673b91e9f7e47aedf52db07d4ba83db3da9764b6bdb79e9f74df71dd67ea1e33d9e67adb3f4ff296d6b681b62eb0650fcdf6473e7e97b239f3e73d79c87a3b6f5b8eeba67cca5b5ada76d0fb2df88fbcf62ba7df43dc76d73707b (by decide +kernel)))
    (s 95 (k 6 10 0x45f62b3e7e2fb2fd7cfc06deb6cfd73cedda8fbe673ea3753b3e6e636a19376f5d84ece757ba93b7cda46d57711d83fd2f53becff92ed068bdaae7cdcaee27715d73faf758b4567cdc6762b27fddb6fbb (by decide +kernel))
    (s 107 (k 7 12 0x79d80fc474d7e9dd35fa4edf373dd91fb0652ead7e3329756be9bbc1e9afe3f2e635ea4e8efc7e62daaee036b5d67fac756be6bb5aead753f71dd9bfac6e576b1d4ddb9f63331772f74798ba93b55dc26d2fb37d8ef97fe13acff9bfc96d6b6c1d47ead6d37683d3cec7e8edad7e13b6798b6abb88dbced07b2df5afb1655fb07683a97957ec5b7cdac7697eb1d95dc576a7b35f96ec46d6b6c5957709b89dc4f557b09b55eaaf613735b7cfb17d57b4dd4ffb06df3f15ba6ea97e33f159db6fbb (by decide +kernel))
    (s 103 (k 8 14 0x307603e8fd48fab7613f0796b6b1a0fb19d84dc4766b5869aed4edeb2d6e13ab1b41dbd754b1cf57b6b1a03b19f5ae96f57b725d9acb5f96c81b84dd4ed6bb2df83ec4640cc1ba2dca635dc675d3f09d5afd56e13aa1b2dec47613466e33ab1ba9ec27cfbf11d3efc77497709d35da96d6b68fb84ec67d1b427613a6bd4fdd46d3fb25b52fad6e13ab5f8ccc1b84eac6d03679d83d37f5ae99fd07691d2dda76e576f5d40ec7751f71dd4bfc46e5bb37db2ec96e33709b5edcdf613eb1b4ddbced7bb2d98352fd1bac1f4ddaf7563547de7f35d96d51f79fd6e35d8ff507e83d5eda0f56369bb92eaf7d633e74fbeb5b95d9af5e7f4bf4bea5f5d320ed83eb19376b1d7afad75f372bba2da06de7a5bfa5fa5f583eb1d74ea0fd83681b4ddca6d5babdd58cf3b58e9f7ccfa8d9f30eee5768dd5efc6750fee796369bb4edd27623a83b84fcaf6733d6d57713b (by decide +kernel))
    (k 7 10 0x91d98ea96e3fb19d96da9757bf25bc5ea7754bf6bb8edc06d1fab5f52fae688dd475f3a6bd5adcb6e6faa5f98cbdf92dcdf56be93f8edc26d4bac1f90fc2765f71fd5efc07e33377613751b52ec5fe2b527507426df36a19f7687d6efaf648c7fd56da5f57be91a3faadba4da6639eaf652f9ffd07713b (by decide +kernel)))))))
    (s 115 (s 125 (s 80 (k 6 10 0x61eace84d35d94fc5f68b6edb60ea37583ebfd49caba8f691b5fead649e9cfd1bec1b6bda3756b2aeafea6661dace79dc16d27a9995725756b2b6a6dba68adacf55b4bfd23b1793bedda6beb5a7370db (by decide +kernel))
    (s 157 (k 8 12 0xc1d3ecc1d48db07573705d86d159af715d2ef9ff6876ddd4eec36e736abb79ebcf63f67fd97d39d8fdaaecd7a8389fef3db9d5b8d7e9fb79ece63fdb5ed57a479d3b3993f6f9d76eb06cdf6d7d3fdafee7f72fda4ea3fd236add3ffa7e23fce765bb61f60dd876735bee93b2fb47daaed23a91d4cdafee73a9f887b83d97fce758352772776fb2bda3ee87b0dd9cd9fedaf717b52eb07cffe87d60ec67eb74be9cec7ecdf691b8fea1fe1bb2ff8fc6fb56dae752ba6f8ff29762be83b60da7edb76bdd80fcd7563f2fa1b639d43cf3f97d05b5eea7e9beba6d3fb3f9e76add97dc26e5fa97d5fc99b4fc99d4eea7ecb7687d4fcdbb48d9a75632c766b68191febf8fbabdf79f95f5b72b6cdf69bb41e9a639ea1ed07a698af68ff41e9a7ce727ed3fa83f43c55f54d49d47fa3f55365bb79eab64dd9bed4b6b3b (by decide +kernel))
    (s 124 (k 7 13 0xb5d43ea965afaafcffb1fa27f2dd5edd0757be5dd52d5fb4cd05b61da3f53f24767baa5b4cec17cd371fb59dbcee7bb17f9bea965adbb684ecb7d6b4b754b7298bbe99d3bfa3e59cab97b745da6ecdee5bf37d47cd7f52d3db84ed0fe5368db82da676bfe7ff31ec5e59c8fb8bea6655cbfb4aea574ff705d48f9c6e9b715b60dad7653f09f3beaffd574d753bf29967713ba4ecb7dafb05b8bdacf57f2b66bcbdd59e95ee8ba99b80dc36e5f6c3d8feacee27f17ac3b5ba6beb5a1b739b (by decide +kernel))
    (s 168 (s 25 (k 6 10 0x86ead760b68fd85fc7e74d2f97bebdd5adacee03abdf61e9775236b5923abdb82da4753b3b6d83737d86d4bd9bfc3682ec26d1d9dee1bb3fb40e9fe79eb0fcef709d4fda4767f6abb4dec3686ea47e0b7099676ddb (by decide +kernel))
    (k 8 13 0x42ea5676eae6d1fadb9572f6d0fadba0bad7b5adbcf60bb3fb4fecbf67f6abb6edc275bbf35d86dc2760b689b76ed17de7b45d46fb5ee0b6c1b86eac7d334b761b20f603f09d97dba69adaf6e6fb09f43fbcf537705b59dbcf4ffaabb84e9c64fdc075bb3b649eb0e4fed77d7ba95a8bf17b48dc16d8370dd4cc69d48cc1f8beafee13a6996b705b44d98f60ba8fd31fa1e9ad8e6db7277487a85b37daf7d23abdf82fa66d07a6ff32faf760b70dd82c85b58dacec0f6edd5cf9df51f26e5edac760baabb6dcb5b5aec27e0340765b735d86d95f56bf05b59dc07587b05b76cc1b86ec1644da6f61b4bf537f05b84cb9d55dce75e71dfe7f30edbb649b (by decide +kernel)))
    (k 7 13 0xdbda0eb5f6436b39b72b762f6b9d41ea96d3fedbd56da9760bed7ba6dc8f5bbeedaabb29a9b487e53b3fb8bd05ba1db06d67b0993ff29d43ea9659dab6dd3699d6eec16e5bb6ff4cec36d7b657db5fc275576db95b729d86fb0762ff6fdadd3fb82ddbf67ff2d9db6d7b97dc27603b098afb4997bb01b5adcb6e83a81d9adb76d3faa5d59da7f653ab3b9ada4f50f4269beaae85dae753347ee7f705b79dae7633f45a533b7d33b299db30f5b74d6e1b739b (by decide +kernel))))))
    (s 121 (s 85 (k 7 13 0x99e9af6974176635cee7f64ffa9ec17d5b49756b68fb5aea7ec77a93d84fdced1fe8fda9f9ff67f6bdd4fda0ee6f63fd60ead650d31d52fa0ee63aa5f52ecbecef67fb89d93f53f08f5bbb1daf7b01b8eec16ee7725d82c5b92f44ecef76bd4bd05db9da3ee7baa1a3be99a034469ffc4753fe99d9fdd86ea3b33f4cd71a0baa1ba9dc176234cf53f705dbbfa5ea9de2ee7fb4fdc5dc97623416a9dc2ecd771fb (by decide +kernel))
    (s 133 (k 7 11 0x4ff60bb05d58dc975d3f09d92fc16d7b683f84ed4f64beb1b4ddcdeea7aa5f35f98f57be9bb8fda5757be9bf40e89eea7f13b4fec7fd33aa5f35fc7f627677b3fe96f53f6a5f89c83b8fea6ed6f74fd80ea76c73ab9b5aec77d73a9196b416d7bb01f9bfc4e13ddc6c57b3fd9bfc76d03ab98f3a8fb5edc4f623b1fb5cec96d6b66fd94d1dd88ed3f613725b47dab6cd3681d4ffaf69afad757b416d836b3b (by decide +kernel))
    (s 77 (k 8 12 0xb9ec27613b01b59eb3e8cdd8ea7dcff65b4d763b44694ec16ec771fb59e91f567ef9b50ccff3fcbdd67cbdd37dacfe5bab7b8fdc4ecafabdf58eb3fc4f737d80d1196fab1a13abdb40dc7763feb9b9fda97463f3994bad7ba3eae754bf1fb5bd9dee33abdf67d6fd9bec7ee3be998df705d88ed7ee3fb1db47daceed769dd84ccff90ec1658ccff90ec07d3b2f7ec7ab5f5bdc7ed1fab5f6bd98ed4bb1f96fe77b5ee9f62bec16e0bb11ba7fc2762320757be57b47dc9760bf119af4175f3f37b67dacef1769dd8efc77567ecff9bdc9766bb21b8fdb5f567b1dd9fdc7ed33b1da3fe79b82dd6757bf25d34fc6659db3fe1373bb (by decide +kernel))
    (k 7 10 0x109d47fa3f4df4ded9fb13b88eae7d9f497d63b25f58ec97d6b709f92ed17e4bab5b80dc77603eb9d92dc16daf67fd37ed4fd03f61da9face94db3ee2766bb40eae7533b25a8b6a5b8efd376a7f19f82dc675031a7633426d9feb3f37ea0f54bb19f59daf7507f25d34fc6659dc26d9f65bb9bdadf4b735febfaa5d8edad767b16ed6765dd5ad3ff59cd7d59d3db50c6bb35ec775332cec73e87a93b5dd2ddacfd67b718d7759bcceaf690dc06e3f73bb (by decide +kernel)))))
    (s 128 (s 133 (k 7 10 0x11fb1397bb35f59db07567377ecba8196b6a5d55fadee23721d8feace52cb5a27f2db9aea6686dce6d27abfd4cea7fe3f6c1b8feaafd4b6bdd41fb0757b2f75076b5d5ec8ff8fdafe15dab667da9758327756b47ed83b37f4cd05dc1c83badda774f36a5d9beccea5dab6d67725b (by decide +kernel))
    (k 8 11 0x4cec97e3baa5f9aeafed1fa7f94bed7b8bdc57687a8fb8aeafee97b25da9dc7ee6772fd5eecd753b66bf5fdaff477e6fd3bda6ed7bb17da8fa76e87b0db4feae6e5fb0dd4ec6bbaded0ea8dd2ecb3b2ff40ea165efa665fdaf750b29667da6eedfacfa87f39a776b3b91da67623ec3d9adce765f4bf62f66fd97fb3e59dd46d83b35d97fc7e4edbe6e5fb51da9dd4f5031c6d7bab9f8fcb3b5bdab7687e99d4ce9aedf3446e9767fd5bcf9d5bcb9d5bcf98ff677b67ecd7673743d6bd2fb97eb3e86ec7e5fda9750f1fedf367fd5fcb7ba9dcf757b417d6baf9f86dc5ed576bdd67fafe8aeaf7d2b1ded03b49f31ea66d6776bd9cfd2765f751b40ece761b763f86ece7e5f546d3b3e6d7fab3f97eafeaddd2765ba99b8fdaded37713b (by decide +kernel)))
    (s 124 (k 8 12 0x4775afabfb92fce69ffa9764bf17b8feccece3ab7a3baada4b711aa72b7623447583f37f8edce699dc77623f25d86dc7760b743b4fe8a69bfc7755b21fd6faa5b92da4755be71b59d99f62b477e23b1595b695d48da6edb7711d88ec5e98dacf53febfa8bab5a236b3d6ed2fb86dc8ed4bab3fa8ec37d83a81b4ecd7b60ece6d3bb25f86ea7656da775afeb3d8ffb3e56d96ee9767fdb1eab7d5bab1f67fc3760b237e4ba9db5fdb5ed9faddd5ecbfb9cdd4ee73ad7963ad7f67d9fe41ea4e6bfa465fdc5ed576cfdb5ece65fd9de41fa17503a99b97fc2757ba9db92daf753b4e6d23715d5ec87d67fd2659dab6d37713b (by decide +kernel))
    (k 8 12 0x5bea3e56eade89da7754b2975376a1d5eea7f583725b55da7f53729764bb2db3bdadee3f653d92fc4f4a7b25b41dae7d07a9bb5fdcff6abf51d60c99d9fda6762f6d7b86ea3756f6a59afb17b8edd8f63ff1da676b9d8aea96d4bab7f50c91b44ead7d4b476d83b4da4b477d3f2ced13ae9d92d1db4ddc7fdb7751d86fae763bf41f48d1fb8eea575bb246e3fec1b59ed6fe3babfaffa71b4ad1fb52ecfe84d55f60eaf69fea96e3b737b74dd876b323f4f3f41da9dae7567f33ba7dc37727f53923f1fb15ea97e1ba9fb27f33aa3755baced46a0d1db92dc2ed7fa77a1733f6a7eabb5feace5fea86d7fa6f96f6b3d5fd53d3bd25d5efaced376bfda9faaee8f691b86ed47eafb45b59ecf6d67b25f67d79d38c7fb2dd1fd4cdd2ed4bacf99fa83b2aea5e52c99b55db5ee27705b (by decide +kernel))))))
    (s 121 (s 91 (s 85 (k 8 12 0xafb119b7e57d85d3fb5eedbe85c6fb84edbe52fd4f5eb67fb84ebe66ec45f7afc2748bf4ff84e917d8b6a5b54ea0622c6fb85e98751be998d76a188bf0bd5ac73d44fa96deba37f1fc55a13236cb365fb95d9df527e7ff85ee4f4ff72bd46eb176cf48ed27705d46faf69bea96dbb42ecbf74fb3be97f527705d41ed2fe6f677da9dc2ee7f713b44e9afd13a77b3be95fe57b05f94c89db5d05d95ddbecd768dd49d97ee7fed7b2feb5fcffab9d82fcffc77701d7afa9650cb9a5766bb52e9ffca3ac5f44db174b321ecef71fb (by decide +kernel))
    (s 92 (k 7 11 0x11dd5efbd64feccfd2f29752fa9fd4bcb3b92daf6cf3b2594b3b6e3369fdb1d55da2fcfed0b3074bbe6bf95f9f7613e6bd85d3fb2fda7f4d7b1fb4bdb0f63b42e37da96e47a9f92fa9ff59e9ae4dcdb8df763b59ec67e13771db6ecf6a2da7f657f55b9bea5e8fdcfed7b705b2dec7fe77eb3d4ddb0767f4aee3fb13ba5ec7f657707b35ecefcfbac1f9fd2bb37ecfe4ddc46c73a83d1efa0f4ab6edb3eeb06e176ddb (by decide +kernel))
    (s 148 (s 64 (k 7 10 0x13fd74eace9bfc4e4dec4eb1da96e0bea5d41ea6e4bd9f750b2664dea0e2dfa96e0b713d41ea36d0b286deb671d83ec4ecd7b3b9af6dbd53d8ef59fe9f8abaf5fa4da0ed6b70bd2ad0bd4dcc1baced2f58342ee9369bd67fa7e3fc67d8cdc4760b306ec76ddb (by decide +kernel))
    (k 8 14 0x83d48fa865ad07d84c83d48da0f67fb05b88cd7b41ec2ece3b49d37f93ed3768db6eec2fd07b3fb50ec7f543416dbb156d1bb09b42dd8f4bba35b7af9f763f27fcd7a9b86bef5b46da3760fec5b3eeb1641fa6e52dc4f60badda6f7239ebadda6fb13a977238bf723d6ed49b4de9bff17a9bd9ddb6e9bdc4f697705d6ed23bb1d98f51bab1b35ec8fd9f41f63f3e6dbb1f6e5b655b82ec7e6dcddd96d37f85d99ed1baddf82c8dd20ea86d8b711d46fbe74fb6b5b35e93f4fb26ecfbb45a2320ed4b6c1b83edffd43aa5d60d05b62ec4fe0f2d6e9f6f5d89ec16eafaa796b6cfb84d9cee0bad7f59cf5d82cedd58d11b67fb5f67f66bb37ecde4bd1ff35e8ee59c6fd4bd1fb8fecfee0f73fd8ccddd67fcdedbbb1fb88dceee33b37a3f417e233b75834175074fee93b3b967b63b96dc1edb7677d49d4fd89fd2ed43add8efeddd59dcdee17665b (by decide +kernel)))
    (s 64 (s 155 (k 7 13 0x28754f20e50eb5fd6733f59fad7b37eacee77759d3ec83f84fc1ea6ecd641fc27e7b69393fa83f99dd2ecb771fd89d2dd5afa1f4af4fee571be3eec164fda0ee0baa5d6edacee1771ddb7fccf63fe87d53d9e75076b3a0b7119b7673d60e9e616da5f51b3d7e0babdb6ec61b67fc1759fef5f46d1dd82f957d7b64fd46fc2e52d9bed2fac1f1ffb6f4df6c1d9cda3754b226e3f69bb (by decide +kernel))
    (k 7 10 0x20bac1f60ecced07b2d8b772dd91e90ed3fa7d9afecfd6eec7ed6765bb9ddc1f583e67d52fbd641dbe74c3e9f907e3bb6beb3f50769fd2bcb3b2ddcaedf3a6ff22d05f89eb76d1ba97d41d13b89ec46d8368dd6ef9e6d376f9d7ad07f88d51d96ca7f82db6ecabb13d3eda965ed33d8fca5d52ecb6d2fb25b5edc66e13b67f89c61d83db6f54f6d787fa61983a9fb67ec1e8fc5bb52e96f4fb66fb35dad6cdfa978dfb1dd8eec1ee27516e23ac1b16dcb74f3ac1acf735d89d986debb1999ff07d4fdd2edbb753b (by decide +kernel)))
    (s 155 (s 50 (k 7 11 0x167acff88eacfd67b1f8b773bb67ec4f6a373f8dfb49b37ecfe33d97f52335e67f9e6cffaa7f2fe82eccfaa5f67c83b1dda4f67fed7d59c39d41db3ecb772bb8eebd68eeacf63bf63b91d6fb34ead7e2376fd53c8391be91f96ed17deb68dd52dc16db767dd50c7dd50d13b95fa2765ba7f983416d076f9dc3c7f9431ff5bb677b3eea9682fa1750f376d6770bb (by decide +kernel))
    (k 8 11 0x109d4ffc2747733ed4bacfd1dda7e41fceec77acff50e9dedebaf5db7dad762352f5d3f05b67da0edb771fd89c77f67e9de60ec1e3feb0682da7ed0770bb3fe9f7d4344e84ea7fedf4ce2bec164ffc2ed83b0994ba55a1312edeba7dd83d09b83edbec7767fb41d9ff583e7fd46fa867cdb5ed0bb07f37fa0f4ffe3bb53dcaedb7b2b94f42e48ea3695ed7ee23b6fb53d0b8df685d52fc675eb37698da375af663d1ffb7749f699d52e936cdf67db67dd4f65bf6bf9dc63f50e9ded83a5ffb5fb076771bee2336ee3f69bb (by decide +kernel)))
    (k 7 11 0x36f4c71be35ea7ed2fb1ff89eb77e334aedb741f627377e77a83d6ddc16e47156eabaddf6dd3ba0ff01a77adba0b679ba8dc775f3b11a976bdd52d1fd6bc8db82da3754b477db7b2197ba83d46dcaee0b719b8fea37533406e57b07b89cddb83eb6fd37b078df69fa476c1bbcec4f60f596e2fb3db35fcee1deb3fd07f1f9b774fd7aeb3fe2771f937683d37d01d82d4fb7aea0fd3f701d4dfc7ee5772db (by decide +kernel)))))))
    (s 103 (s 148 (k 8 12 0x52ec77e8ba9bd4ada5750720f4e7e5fb32ea0fea36a5b82dbb74d7a9b94f376d37a6bd4dd0bb82db0ee8bb19d52db775b72968ed9f768ba7df40fc1f627296dbb6e9db5cdb94b4b6e77b2dd84da6f627723b7adcdf507f13d41f9aed4ba8da1326ed07a83db5dcdf507547d4b70bb82dac6e27b23f7afa87cfbb4bd3eed46d07ea5b82d9ff5f326e4dec16e2353f627f11d82d37b97d0bb6edacee27b19d53ed2689d9aeecba9df35d2fa2341f61373bba7ec27e3344763f63bda4ec8fd0fb37b59dc1765ba71a4771dd3fecb6e77683b83db6ee0baa5f83fcb7627713d41fc27567737b9bea0fe13b37f59dd5ed07a6ff7afd06e176b5b (by decide +kernel))
    (s 155 (s 133 (k 7 12 0xf5d4dfcc7537e9bd47dddf6bb2cecff72dd5efa56e5bb25903f25d41fa96d23a8ff4dd51d41dcd6d7bf2dd95e97fd4b6b1b89ed4750771f983681d48ecd6d7be39d84d1f94b6b3b82dc2754b4afecfa59f52ea1e47d85f48f21e3eda0ec97b2dd84d5d857e87b15e9ffcd3296d676b5b46ea6643c6ff96ea6764b725d5ac99a3b705ab36c1d46fa663fea6f583687b9ad9ff56b1f75372ced036a1b (by decide +kernel))
    (s 109 (k 6 8 0x8dd5afc77df3f1ddaafa8646ea0fd636f5b7ceacf4bb6b5f5eea5fd37711b41ea07d03b51f92cbdb48ea9641fbe766b47fce7e9bb60da07567705b (by decide +kernel))
    (s 77 (k 7 11 0x163a8dd96ec47e1325ed7b701d9feace88db76d63af5b44ec8eafecce47dd9766754fce7705ba9eb7760b2cee13b09d60cb3a0b691b88ea869aed4fd67416df378bb60ec475bbf05a9f689a733d761337762369db84ea8652ec66e67b09f3cd05b47dcaeeb3b2192fadda23751d34ec6623fcf6e1373bb (by decide +kernel))
    (s 149 (k 8 12 0x5dd5aea0fcab657d4bc79ba8ead7daf417633709b8ced3763bf19987b6ff1cfc46e5b693d90d05faaec06b8d11b9fdad7563af996be63b52eacee9fab597b709b47dc4f63344767f73bd41c2b907a45b96d957d7bb4ff2ecb58f36a5d5acb5d5edc26d036a1d59eb76cc7a7dd41d9be5ada76d43a8dd32fc16d8747764b20fe7bb09f3eeba696dc16dbb2f6d4fa93f32fbd74ffaa5b47d9f751fe65d30e9e638c8fb2fd82ecbba8188fe7df32ea96d076b5b1ddc1763320fe13b05f84ec66d1f6a5d3ec83f82ea97e8bf09d52fc66d1f681d4bfcb762327f51b426d1f6d7b5ada5f5afe7dd41dc47623ad7f84da3ed6374fd41fa4754b417d6b23ee13a81d52d9bed6765bb (by decide +kernel))
    (k 7 10 0x8eeac7e7bb1df83cbdb47fb5e89c9fd6bf93e4eed6766b426edb665903a47f4bcbdb88e9474fb1c6d1b2c6d07681d4ff9be23ec1e52fc1752368fb59dd4f51fa9fb47eaf7e83a8ff5adad76a763bbb6ed064fec27d63655d52fd3764b467e136bdb41d95754344754b466d4bab59bb23ecdf2cee43aa1a03b118d3b09b5ada07623376c9773bb (by decide +kernel))))))
    (s 162 (s 78 (k 6 9 0x16bab3967b4bd5aea1ee4716ee776a5d5afcaed6badbb59ed97e7b1f75f3ab3b5ad19a576b1d7cc9bb89dd9f63faa5a77edb96b711b (by decide +kernel))
    (k 8 12 0x6bea7f4d769b9b720f4d736e4dd67b6dea6e7cdc1f6776b1d91ec1fdb7707d9ddd46e0baa7963a9bbb2eac6a5fd575f34eee0f71faf7b53963a9bb89dcb6e0faf9da9dc1f6cbf3da3359ee47a6bf8fd3bb90ea1e41fc1fdb7723d8cd2dd37ec06d1bf13d8fca5b82da6ed836b3d35cf5d6ed19a7769ba77addd8cd01b3cec16ea372bd5afc4641ec767cd2bf82dcfee3fb05fa7ec46e77b4bd95dc1ee5b68fb6eeaf688ec66b3dbe68cec469ddc97627f35d6efc06e331e7507adbb82dd46e57b13f91ec46cf3b2b9b75467cd05b9fdb7754bf05d83e96ee9b2f6df3b07f8fec16e3fb0794b71fd89dad6d07b07f89d119636bdd82fb763ce95615cb5b59dcb6ea3b2df89fc6676ec46d4baed937abdb6ded46df3416d83681b (by decide +kernel)))
    (s 169 (s 78 (k 6 9 0x10bd7aebb689dc7768342e89d1dd83fa1f64bf13b7cdc774a3b59a4b6d7d39d2db84dad6e57b21a57a87db3fbe7d37713b59eac659ebe6e176ddb52eceeb2ed9764b6b5d92fc76e13719b (by decide +kernel))
    (k 8 11 0x82eaf7e0faf5d96d9c76136b5b84ea97e0ff09d8fcb5d8ceacee0f73bb80ecb7d4bb19f84dcaecb763fd5afa0fe13aa5f83dc67603b2db98ea97693735a1372bb95ec7e52edc6e33b51f3cd07b8cecae84dceecd76ddd8cd1fdb1fcbe3cd05b82ec9754bf19b84da6ee5baddd9fec16ebf707da5dc2ee6bb09d5efc96e27a79db3ec4fe3f546e03707d85c55f92db76e57b01a13f59d8fd0bb7aec7e76ec96d63af5f50dc4ee5b73fdb9ed46eb3b0bb9fea87ea35af6c3576e27751d46fb07d6b42763fb51b5edcd6e17b2bf50ec4ee27b2bd6dca7baffc7ee5b6a5d7aec2643ec2696dad6d632474cff51d48c7fa5f426d7b725b82daf764bedd9db28764b47f4e7edbae7b4bba8dc16e33681b (by decide +kernel)))
    (k 8 10 0x59ec4f56b6b3dc3fb76d6baedd6ed9bee0fb13a4772dd5afc66c3eb76e57b07f85cb1d8cf9f756b711b41da8765be7fd6edc4763366fb83ec4e91dd96e23ac197b207d6badda331bee0fb23b4adc0769ff11963abda0f697d83cb1d59c83baefac74e7156e0b697d6eea968fea5fd7b6c3b52ec17e4bb11b58dace96dacf53fad7b84eb5fe0f1aee0fb11a134eecffaa5f96ec47e1335ee576b5b7aed0761326f6276f5f91dbe76271ff5f3f25faced97e5b709b89ecb7cffb25b88dad6d67b0bf58eace89dcaf60f4bf6276f9b52ea0fcdf25688db76d3b761b (by decide +kernel))))))
    (s 107 (s 85 (k 8 14 0x95d52d11f76fa6751b1df54b705b44ec7e3bf9c750729752bf3fd8fc89b3bd93ee47b41d35fc5fd136799f7a23f49f9deedfb17f28e9decafe89d11e9ded2774dd4ec83f3cd41d27c89b35dcfecefb1fb2fdbe75f3b09d2fd9ced1bf97d35fd476134cef07b338a3723f4eea367cda0ee13b23d82dc7f623689b4fdc474d3b25d34f9ded4b705d88c89b52eab652e99e84c7991b6f9b47db16e23a5ff2afbb7d87aedf54ec76d4b73fd38e9e6e23f25d84dab6d7364bd88c6bf9ffc4751be8191f68dd33f9af613671d35ec47ccf68dd35fc26e9b68dd84ea26cd7f1fa7f697b2aea3fd03e5fd46ea3ed076a5bb3ecbfc9fe97d4fda7f613f57d3cc79d1fda37d1ba3ff41da7fe7f1aece7a8df41c65a23b41b2bd97ee476b5b (by decide +kernel))
    (s 125 (k 7 12 0x41f653e65d52fc16d3ba9dd8bda67d4b4b7533e9fa6ff37d9efca6d03a7fd49d37b41ea7fe7f4a6d1b683d46fa07d4b705b60da97587a9f94b4a6d3faa58fbeeda0b6b9b4eec8fd033d7e6b4d766ba81da8f93ef07735d95dc16e47b29f84ecb6d03b23a0b6b1b8bebd7eafb2ba77f05b52dad6d3fa8df4ccc3d46fa667ceb0e52da76d27b3ff89fcd753ff09b9bdc17533e7fd32fa96cffa9d8e742760b2d6e0bb19983b09b41da7ee536c5b (by decide +kernel))
    (s 77 (k 6 8 0x44768f15e40ecff62370193ba81a5f63fb5aea5e82ea07cefa57b9fdb07503e8dd4edcbec9f6b1d50ea66d4b25f543206cff705d88cb5f52eac6e6fa9798768fb (by decide +kernel))
    (s 157 (k 7 11 0x24f65bf1dd99d23b76ec66e3bb1dd4ffc8ed3bac1f52fc77e33723d9ac6bd40dae7583f25a3bea5b5adc06d1fab9867ec1d9bd9e7503e79d5cdae752f657d5cecf64fda0ee471aed07ac1da2da0f4ff15ee53eb5d52eb06d0367fd2aca5f62c8fb25dca74d7b6fb5cea4eea3a9ff4bd1fb2ddc16d5bb1d9db12f567a39b91d05baeec17ddb58ecf3e97db7fc1f58b57ed1ff2dbafea074d7e9fb8fcc1b96eac65afb1751b5ee5ad05bb8d23a7f711b (by decide +kernel))
    (s 149 (k 7 11 0xc1d5acc1d52ead6e0baa5d5add86d4bab5f5cd8ced03ab5d3ffa7fc6774bb82ea67e23a81d4afc16d3f68dd60fb17587286df36f9d82fa3f56b6a5b9bd9cf60be8ff3fed4ee0bb61fa2c7ffa5db0756b1ffd03e47b8fec7f56ba938ff681b82ea0751b2965ada3ed2f673d4bfd36afebe6cfff25d88fc4769b6f991f705d59cb5a7f737b25dbe7567417ec3a9ff5ada07d3faa5d47da4f60ba9fb5cda5ecd76b5d52fc17573e8fd52fad6d6368dd5cea5ee7fb2da7fb05b84d61d83dad6d3f65bb (by decide +kernel))
    (k 7 10 0x2e7503b29d2fd19b46dd4764b207d3feb5b4fed475f3306d1beb1d4eea37e0ba81b4fdad6e47717d3ff97e58ea3ed73a9dd3ffb06d630fed8bac1f76eb168cdb07567427d1ba81a036b5ba7ee5e82da7ed0768fd49d09d5afc074e3b05b5cda7ed2f69dd92ea3760b761b94cb5d4ffad753ff7fb1fdb0e47ec17e13b05a53797b84ead7d3feb1d47fbb758b25f6032d6d3f683b99dae752765bb (by decide +kernel)))))))
    (s 97 (k 7 11 0x62eaafe6bac59f7697d9cebe631f9bfe0ba9bb9ddb7752fb01b60ecb682dcaee33b2bf8bda9ee53a8f8afa47903a57f37dc7f503a2bba9fa9ee0bb8ff13c63f4fc8fb35fceecdfb39d42ea06c7da774d7753d35c6ff8fda9ee6faa1adfa5dd39c39f50c79b82da3ee576b9d8ff9bf52beed8af6ddd94fc7fe171dee8baf9dc1fa97e5366bb4aea7fe3fe7792f6ddd5ee9cf677e39f52dc16e8bb3bd5cd29b76da3edf7707b (by decide +kernel))
    (k 8 12 0x4a7507a5f8b74beb7dcff66ff298bfe93bb7eb07d0320f5674a6cff6b3dabfc17567efbac76b3d7dd61d9bcf5d82d29b91dc176a774fb5aec1659fcdf65b41611dcfed6ba83a53a77b41ebee4efcb7677f29bcbd9fed73ac1d46fbef58b673f38eae6cbf66fd4bd05d62ebeee97677b49dc176771e7573f05f59ead6ebf705d5cfc176776fbb8fda7ec77a5fd48d31d5cda07497a87f59d917567e83ba7d9becdfa5f91bab39236b9a5f681d2fc878ff723da7fca7e2345ecffb53f4ecb988f2cf53b2e695ebd7567729d7cde1ecdf6b5d7ceace82dcdee3f6a7b (by decide +kernel))))))
    (s 125 (s 107 (k 7 12 0x1c7613f2ff8becbfe6bb5bd91fcd62fdc1f4e366bf4aea7649da7ed7f69dd52c59f84c9ff60da974d7a9397f723d4ffac6cbfb79f62faaee0b72fd1dfa1764723762ff39b46ecffe5b1974e3e8d93b72fb49da7761b4bfe6be5fd3cc99d4eda16d3f735d55ddbf67fe89f52d5ff9ccb1d26e9c6a2fa16e0f6c3ba5eac661d3bf91d07f4feaa74e324ee9bb0daabf05963735a5f76fd52fac7e6b4e6d736edb (by decide +kernel))
    (s 95 (k 7 11 0x20fa8fd86d2ffb5dc1f4e7f2fd4edc8ee0fb63b94e9f74e3a8db38ea06d1f42ed1bb0db9cdc8f53ff2fd4ffa4762744f61b739b7cdaaed1bb2d8e74a7d8bf09d4ffaf6dd36abd1dea77ccbec3ba4ec1e61fcaee8bb0d913f15da4d8c761b3e7653707b4ee9f7d2fb51b3cea77d1b1c7e53a95b7cdc5f4e7eaba17b07873a79b37e9f642c99b4ed97edeb689d91e9274c7679fa6da07673695f3cea264edc574e3f1fd3cc49d4edd36d2bb39b3edae6d3f6edb (by decide +kernel))
    (s 131 (s 97 (k 7 10 0x6fd9debb767364ff27e98e3bc6fb48dc7f4df4aeddbaa59dba67f95dd5760bee9a1ba958e360f677eb9b76da46d1f729d9bc73f49ea3754b68fb82fc87677a6fb9dea96e53b21a47705f6edd574dfa55b54d29f86c77d4acddd19dca7ecf70dd4eeb07e53751b76da97653b459db783d52fb76df369fb (by decide +kernel))
    (k 8 14 0x129d8afb0756729682da1f54bab5f94dc1760ba73f2bd29b5afa5754b2e6cbf683d2fead6d63f29fb1ead7d67416ea3673d3efc174bf67dd52dad7d3ba7fd52dae6d0fb058fff1f96773bb7ad94f4fba5fb37fca7cbfa8390f6a5d60dbb6e5bb37fa2c91d82eb0641dc7f65beb1d96ec26edb6b5b94d9f75072c659c4fd95d09b48d0db7cdc8f647a73b9fe9be4fd37b41e99f53f67fd33eb064fda96c87a73d3bc93b38eb162bda46cfbaf5f84dca6d3fb2fd5ecf992372fd4fd29d58dace7adc36d2f693d49e9fe3fe95ee5f36ed03a838f33d7e0b42f54bab9b3ceac6db769dd48fa9656cb190fb7192f20e5cdbb6d3f6cbb (by decide +kernel)))
    (k 5 9 0x20ba71d91d4dfaded27527743bb8fa476a3f47b74ea469cdbb6d8bb15a53ec3b (by decide +kernel)))))
    (s 109 (s 139 (k 6 10 0x24751baa5f95fa9f52370b9db6a7d82ed2f59f6b3f82ea9ee3b683d96fc37597eb5ba5eacee0bb3bd2fdcb761353ecffeabda2ec36a7db3ee0bab3b5bdb2f64b29ee576f5b (by decide +kernel))
    (s 131 (s 124 (k 8 13 0x97ea57507307d6f27ee57b1d95baf5a6f71dda1fca6d5bb0dbb7ea9e91da5ed3ba95a53f25d86dd16afea6697fc8edebb25a53ac5d43dc76e7ff2dd8eeac6debecfb9bda86d3fb41d41ed4686ec763cdce763b1cfd3b737b9bec9646ec37e6f4e6e5b6cfb4bea07ccfe7dda6fcb7d03b41b91c9fba9e96fe6ff1db94d9bf503a898cf739d4fdab753f54f67f1bee7fa6ff9dfcb6e474ff4e7a9d99f71fa9771db43da0f63bf53fa6ecee43c9ff86dd37653f2dbadea7fe47709b9cecb7e3b4a7e3fb1df3eea07d3f687b52dad6d9fb43d61ec8e9bfd1639dad758724686dad764b437ebbb2daafb3bfa1d0db94dd8ed3f725d33e9f7523206e9b759da2d2db96eadf583246d87436e57679d86d4df60ede6a2dcdf58bf25d52dd66e8bb45da5ec7ea1dc36ea36b5d38ca5d60dca6e3b705b (by decide +kernel))
    (s 122 (s 130 (k 7 10 0xfba55da8fcfe5bdcff653a6fb5bfacf59f70dda8fcfe62cb3aab691ba2ecde5beae6d2fab7d67d63b9fd21b95dcdf6ab2df6dff37f5cd41b86ed46ce3ae9a5371dbb8ec7676c67d3ef9a7d6beb5d2bdc36cfba77d33d9a74f367dd3eeaa6d8b683d3ef957d6f655d3cd25967673b4aed07cefe83aa3f25d59d95756f681ba0e9e7cffab3f94c81b52c9597369fb (by decide +kernel))
    (k 8 13 0x1676771f7507476d4f31696ec2696ed6fe776b7b8fea4e4ffdb7657a83d4fda96a6dd876c3b2bda2dcb6e8376fd86d63d4ed7bf96d37b8edb3ed07b2dd91fa7ed4bf4bd9becb6cdfb53da5dcde9fdc76d0f67dd52ea76c93acff33fa7754b739b2fe9cfce3a9db3eecb64eca5b1dea9686ea0ed73a839676b3d2ddd1640da7ed9fb87f53e9f759f787fa0dadf6774dee3b729b5adcef653f1dd24e9ff507eb7b4ae90fe134eee5372db97e9df5671bec5fb5bf4fdc8ed2f72dd2ffa1f54f65fd2cdc77d0fac591be91b5beacf5336b1d94c57f4ec79d40db3ed076a1b (by decide +kernel)))
    (k 8 12 0x10bb4596b51761bec3d88da87587f29b96dc4754bb2dd4bdad694dc56d1ba7793fe8dda0ecaed03b1991be9fb52da5761b2074fb6b7d86fcafeabb19b46da46e0b66fd48d45f56fb3f523ea5b5becef66fec5b9bea7fe33296d1b6adda2fc5662d53d91ca5b4bdd17543729d5becee5edadf54346662ed06e6ff0d91b697d2cea0ed4b705b8edb0f4fba73b94d45d94ca1ba9ed0f4fb446a2dcc750bb51ba2fc36d83ac3d53da86e3bb45f42ec36d87a6ff4fd29b4bdc8ed7baa7db1fd4750b73bd8adc36d7bab7a2ba958dfe91d42da5ed434a6d4fa9f973719b4bea1757320ee1ba5ffa2e9bf63f4a6e8ba6ff8fd0dbaadd07657691b86eb0feb7b0da532dee5ba5df23d23927a5ff37da0ea1ec7e4ada965cda7ee0b6edb (by decide +kernel))))
    (k 7 13 0x11dd9bfc3646face9bea0fd7b6a5d82fd3763be83d50dac6e6fb4d8fbf1df91eb2fe5bb25b59dd3766faa1a7372dd9bd25b41dad6deb6b1d5ad2bf46ec17e6fab1b4dda7755b42756b7059676f9b9aed47e3fb29b52eacfd83a9fa7f20ee6f70dd4ffc7fe5bb0df95dc37673eb3d4dd2bb9bdbe6d37b37d3efacf50b737d46dae767fb37f74dc96a7ecde96ec2695d916ec720ee0b749da6ecfed9fb2db9bfcb763f1ded372d6e5bb29a6f4962bed3f4bfe73b40c83b50dbd6d07ac1f86fc17ddb6b7b (by decide +kernel))))
    (s 107 (k 7 12 0x7cebd759f749d67fc1753fecf9eb73bb82ec97debf2bb46ea1757f723f92ed4fe83f2da4bb41f82dcaecb7abfd35dceed6fa9ff91fcb760b4aed7fa9fd49f96ed3fa8f91bebf8d773bb74db0ed23b0df41eb3fea7753da2dcfe96ed17e5bb29b5beb0e86db3f58716ee97737d5be9f6edfb37f96dad761b72bb82fadf533a938e3aabb4efc97d3bb11a836bfb91cc3d2dfa5e4cc83973b25f2dd4bb5bec469fea5652d25b95dadf63ff11f4bea9692daaee0b705d91d4ba0ba4b97ff53f95dc1eddb713b (by decide +kernel))
    (s 131 (s 101 (k 8 13 0x25ba7d903e83d3cc9ff82dca76a3b25a0b72bd46fad7d3fb05a3b2fed276b3d60d05f41ea1641ea1eccfa838fba87b1cdad6cc719f6a3a3bb95d2bd41fac6d1b6a5b3eec36a9fa7f4bf72ddaad39a83f1d93bf0d93fa91a53767ba5ea1f717f67b9ddc8ed9f6ddd33fca764741660da9750f46686ed9fea748ed5b691d95c5b8efaadda9dc8ed4f72fd91fab7d5bab9d56d3bb91c87b38e93fd87697b92ea87d87ef5d46fc9753bedd903f51d50c8db61d99eea7a83b5fda6754bb05b82ed4f657751d91dd16d87abffaeec8edbbabf97fb4db92ec6667da66a9da76d13a7d92fa87b3eec16d7372fd97ea5ee5fb5397f757d82fbd7487e859bb59ee47729b82ed4fcefb05f3eeafe97dccedbbb05a1769dd99ed5ed73a91b91dc36d3f6edb (by decide +kernel))
    (s 118 (k 5 8 0x59f5434675bbb45b94c6bf9ddc175bb0ceaffb7760b12fcdf66bd4ff9af4cf6bfb95dc9766352fd5b5076a7e9da57713b (by decide +kernel))
    (k 8 13 0x77a67f37d0dd35dcafe4ba71f9dda5756342eeb3f3bdadfc97e5ba95b88db0fe6fb29a8b54f4d7277543725b89da876272b7627f4bb43ec37d4ba9fd35db0ee776a5d61fc77e8bb2d90344fd87416e5769dd52d1df8ad1dd94fb07eabb51baaed77d23f29f99da7f54bb53b47eb0695dd06e0b70bb74d96f61bab7a776b5d8ed0dd96d05b95dcaf603a6fb9becb7683705b5afcb760b2cee6fa9ff96e9f7cd320ed63729d4ed67d95d2db95eace9becb7d83705b96ed07e3b417583276a9db0765b4dee3bb67f94dad6d4b64fd4fc9fd96d1dd41ea7ed636c196755ee53b49f35d67f5afd0753f20e58dacec7dc8ee53b01da9fcae40ea86d6310ea8dc3754b4374fb6c1b35ed9e59d2ba5b6b7b85dd1756fb39f94dc07697663d9becb680dd0767370bb6eed064eea8766f70bba0ecdf683e81b82dcaee276f5b (by decide +kernel))))
    (s 116 (k 7 10 0x16fa83f3efc774cfab7b3eeadfe3bab1b59ca1b91da074fba9d93371dd91fa77d1b6bfb9fea37d7b4dfe6fb13db6fd5694da074fb691b47ea069beaf691e9e6caf725daafcdfd0769fb5eecd7683586d1ff41d3ed41d9ffd36e4babdb9bdc3695dadf647ab7a47ab7aaf68db91eaf6edbb59fa5fcdfe53296e3b705b (by decide +kernel))
    (s 122 (s 156 (k 6 10 0x5076d748e60ea07d6f691d2fc81d5ac81d46dadee3bb29a6f48ef236bfd86ecafea72aeeb7b53f94da47653f37b55ea7694d23b46ed76b0ed4fe5b741b89da77523ebffa4eca696fd0689dd0769f72fb (by decide +kernel))
    (s 151 (k 6 9 0x2af62fabfb4deaded6fa9dd59dd56cfbaddf55cb1fa7ed07e6bf2397f6bfd96ed065ffcd6d67a5fa47771b3eeb77d5748f56765fd91fa7766b6bfbaada7ee27b67db0dcb7d57f01b (by decide +kernel))
    (k 8 14 0x20767feb397fb1fa5ba8df3ed55b48daaf683f51a6fa9bf5fcb3acff4ba5371db33ecaed6baa5d3ed61d96fc7fd3f763b91e9f7e3faa5b8edcb766f50760b72bb47ea6ea5d37d41fa3e8fecde96fa56e57b2df8eca5b82dd5ed836b1d58ea3652dca762b48fec76bfd55d71b5fea07d57246d67b29d9bcb5b55d41d91dc76e1bb37a57767fa8ec16e9fb3b957a8dacf705d3eed3e9aea9698dd07ecf72dd2fd3b97fe91bb1da0f54b417e2bb15da0da46b3dd56d1baa5a5bf35f59ed06e03761b33ecd76836a5d96dcb750f4dee03ab5d43da4760347633dc8ee6fb37da8dc16eaf6cbb4eeade4eea065fda774c769dd5ffc5ee6baabf8ffcd757f69fb96ecd76bf4b6b3ed06d3b72dd96ed0765bea5bafda8765ba8fb55dd4ed3bb41fa8d51d96dcdee576abd52fd07e03735da5ed26e57abfd9bda9753b54ea8dd06e3b725b (by decide +kernel))))
    (k 5 6 0x2cfb25f92ea4689da7f63f655d9afcb765f701b9aeb0fe6ba9bb88faff55ba9bb55ea46e4b72bb (by decide +kernel)))))))))))
    (s 153 (s 119 (s 92 (k 7 12 0x45ea97e133cfebbab1f9ac87d97fa96e5fb13b8acedb84eaf7ddb42762770bd42ec2fe136bdf76ce7b79ec26a6ec77e53abd93f775d8efcc68cfbcee176ddb5bdc775cff15d2fec5e85da7fddb709d5bfa47e27f1dd2fec57d27f39d83c5ff3dda46e3bb01b8aed8fe9f27ee176bdb5fdaff663f0b927b19da3ec56d0f6fbb76fb2ed5baa5a3bf01f9aec07e3b426d37b1df4fd1dd43da7f66b297e3b426d6b737d73c67d73c8fb9cec67ddbeedd65fce68ada1edf76dbb (by decide +kernel))
    (s 78 (s 66 (k 5 7 0x94ec8e7afac7d8b20f613ee7f6dcbdb84ea0f627739d9aced9eb6bfb (by decide +kernel))
    (s 57 (k 6 13 0x4275e7ec5f91eb9e5adc1f4f7a9ba2771dd40ea3e3ec23f52dc276273e6d6bef9d52ea6f51f4d6e136bdb85db3ed1bab59374767ad0bf8eec06c9fab5f47ea1e2cfa465edb0757b587f03709b6dda1f63bacfb5afab665db9f57b3ef5db6bfb (by decide +kernel))
    (k 8 14 0x20fb07da7da6e3bec2fe9fe9b9eb701d7dcd7b83e97fd5ba7bf1bdb3fe276cfd6ded3ed4fa9bb6deb2e43dbe75e7427de7b07b48ebce85dcc6de7ab1f95ebce58fbe65adafe7adcaf55b33fe276a5d58cf3f5afb166bdbd75b7b1db80fb2f5e7b37b74ea975d3f19b76d1db5aeafe7adc2edebb07b85ec7757b6d7a0fabfb89dd76c9f70bd85e97e7adaf75eb33fe2769b9f7a9ff49cd7b62eb2f5636bd99fae797f70bd8efbd689c9fd6bd96edebb139afb13b5774bb2fec2fe3bf1397faf5b6bcd7d7ad4bb6bea675eb769bb7d8dee3bb1397faf5b89eb5eeaf67bd1bccff3ed13f8eec4e4ddb2f5b747766ff0bf89ccfb7adc075f724f6276d7b1edbb7617ec5d76d0bf8edc7756becfd5fdbd6e57b0b97f3e757b6cff89dad756335ec9f739b (by decide +kernel))))
    (s 71 (k 7 13 0x487657ab1b7afc775eb22f6572d6d7b426dcfab5a2bea5f97eb77d8321f66f2d6deb761d9aee07eaf673f6eeaf7d6b216d5baf9da6ea96d6b683d73d4dd92d2f8736bdb5eeab658dc56e136a5d8cfcde43ecde5adc5766b2f6e3b70bb46eac65afb1684fc5f54bec5a036b5d7ddb5ed43ac5f76ebefd1bac5f84db06e03b1df39ea5fe8b467dcf3ee84daf6db76fbd3efbb67ad1dd84d19f84ebeed63687d8eec77563687f7cda1f66f42fe57a97d44ea97ce771db84db3ed6b6cbb (by decide +kernel))
    (s 64 (s 148 (k 6 8 0x91ebd7e2bb139bb6cb92fb1df84ea674e3f13b6edadeedbb13d96dbb66ecc1b85ed0e89fbef627eedb85ea2f6736ed9eb6bfb95ec2fdf74e757fb15b8edbef657f1da136bdb (by decide +kernel))
    (s 155 (k 7 11 0x377617ab5d60db3fdbbb0bf5bdd36e2bab1b4deadfde7f15da6fc2ed7b725da6fd575f7457de7a87fa5dcb6d6bedd9f3715d6bda6f5b742e4beac6d7faddb4bebcfd0faf9b80d09d39fc5750f70bb5adb6f61337756febfa176bdb8edb2f613af3f43ec2ed4be73d43cf9b67da1f617edbb6beb7764becfb91eb2ed6373fd43fc2752f6cff60dc2f57f6f5b (by decide +kernel))
    (k 8 13 0x73eb6e6de9f7e2bef9d46c97f6dec56e5b6b5b92ec976332ded0fb2dd79ec67e97725d8ace7b5bdc2ee4bae9d8fd2db6ddaf6e2ba83f4fcb7f6edb7758319f50f42fcfba87f65dd2f61721f62b6dbb5ada7f617eedf5fdbd6e9fb2bf4dcddd8ceb77ce7739a4bb23b85dadf657e97f80eaf7e476dbb6deac665dc2f57f71db95ead7e13e89d5afc06daf709d52ea3763b426d6bed7b52ec07e3be7dda5fad7e97abdb84dadee03b2dd4bfb9e7ad19d73cbdb8aecaf69f6879e7a73b5adc26db7701d5aebe6e3bf07d8bcf5b65db6f5f3ac1b5fcbd9af3eee13ab5f5eec5e5eec5e83db7762f3e6d6f6bdd84fb9fddb2fee2fa7bd95d07b8bebd6d63addf7cdb3ee27745b (by decide +kernel))))
    (s 57 (s 148 (k 7 12 0xb7d62cbda27afb97f6bddc9fbe74cbea1a736bfd5ecbdd9cd8f6e27b07a0fba5b76eaa6e8b6ddd8ed0bf62eafe89dd76dbbab7f62d1dd85fbee5ed956ea3715d85fb5e7acd7d89dcb6e2bafbf85ea6edaf3ef5f7af9b5bec2ee276c1b7deb766eed3764b696e27afb9b732e5beaf6d2dcb6d2f6add7deb7652daff5bbab7b46dd376874965edd2edf3afbd52d9f75bb2f6e2b709b (by decide +kernel))
    (k 8 11 0x5aec07d27b09b46fc2759f707d8eec06e2fa6bf5eec67e5774bf84dadee4bb5ff76eb9e4dcbdd95dd1ed6fa6395ba7bba5fce7657717b89dbe75db2fe7ddb0762bafbb62ec77e0368dd62c7dd62cc1b7cea3692ec76d6b717d4bfbcfe2fa97f8edaf6e136dbb5aec5fddb30755b21fdb76b5d8bcf9d83db3ed976fbdaaec2ee2bf25d85fc5e7cdb3f673b15f5bdc2fd376fbd6bd97f57f266a6e99e62ccfd60da96e73b0bf6deb2ee2fa55f3cccfb67eb06df36f5b8beb7764bf0bb60ec2fd97457617eb7ba6db3f5e7f25d8ad4df67d0bb5edb07617acfb92ec5764b2866ed0bb5bdb3f5976f9b84db2f62f29756fe9bf5eea5f51babdb62cb7b6ddc06d6fb2bf49ea5fd5beb599fecbb84da6f5bb36f59f2f76eb679ba6ec068cd2dbacead7e9be69da6d15b84dc2ee3b737b (by decide +kernel)))
    (k 8 12 0x5bec2f63b6cbd84dc5763b42fd4bef59cfaa7a97e9799fb15b84dd3ed4bb098fbabdb8ae9f7d83721d7cd4bd73d0bb5bda674cfecfd3dcb790767df48cbfb89dc275eb46754b6edd52cc1b4be9efe3bb0bb5edc776272ded2fae79f736ed9fb09f60d1dd58db2ed0f709d56eb9f613713b62ebeedaf6ddd52fc2fe3bebfa17acfb7debcf603f1db65ec26e13b17a13a97f2fccfb7add8ee2bb0bf79eab66ed5dd8cfa96d4bab7f79fc06e3b6bdd5ffa5f59f709b6dec1f4bfe9799f6f5ba7dc97617b15b8aec2fd63b2dd52db2ee136c5d5ed01f6dfc5f59fb09b65db1767ff0197bab5a33186e7345685dc76e17ab5f60cf3f8eeb6ed1bb39a3b32edeb687b95ec0658ecafe136e7d8afbeedaf737b (by decide +kernel)))))))
    (s 121 (s 103 (s 133 (k 6 9 0x14baf5f95fcdfe0baf5953b1db61e95fe7f737f95fa3ee23b3bf50eca658cc19eb707f92ec97697709fa5ead750f6bdd82fa46ccba4fd4fc73b52dc76d2ba6996ba69f58db067adcded076a1d61ecc757be57b5bcddbb2ea2639ee0ee9f416e6fe9bb (by decide +kernel))
    (k 8 12 0x23faa5d91d2dd52f9f64ddac6e8ba9b98372bd4dd37d4dfa5f537b19a6f72bb47db0ed37b1ff4deaf7563a8bd5bda0eccb737b60ecfe95fca6eb7adba3fea5d49d5ff8cd37f95da3ee3b6a7d8ceca7daf73fda7fb5e92eb76affc776cff19b9bda6edcfa3bf61ea3e6bd5bb4dd45f4ded7fe334dee3f6b5d47fd87e5bab5f8ceb0ed2fa97d41da97d1fb19d47fb5ed6b71db9bdb5f6634a6e57711ba7eb5fd0ba8bf6dca7b8eed9fe6fe85a6fa97b4ddc9763356fdaf35f52fe9bb97da9f50355fd6bb19d5bd37b27dcdf56bf37d9efaf682da16d03a9bd47dca767f67dd5afc67c97e89d4ddcded2f72bb84dce75cf2c7697ef5f90dad751748ed4bab1f61ca9bade93fe77f2b907a8bb5bdb9f5afa83b5eec27daf20fe976edda9f8efecfb57da9dd2fe8bb39b41dceeea7ac3a1356ee33707b (by decide +kernel)))
    (s 91 (k 8 12 0x1af49ff11db7c859afe97d94fcaf5bbeb9b83db9f623b019db31655dc5f647b2ba2370996b6d7f95eb9f4afb0bdb8dc2694d9aee0f64fb9fdc5f657237503f23d46fb16ddb497647f01a77a8ba57446d6b6d7b26ea0fce7e8b8bfa7dd62e9cee47ac5a5366bb27ddff677e83f39ec27cd7697b6eec1640fb7760b2e6e7f707b4fdc6760b307623f1dd82dc8edcf1af54bb2b937697b80ecefdbbb1df88fd7ed2f25f603f1dd5afaf688dc6753fa73b4bd1df82dd16d03687d53fc77eb7edbd8efa374f330688fc161fdaf760b206d37737b8eec676236bdf76c6bd5efb9ed0bb5bd92dcd688fb76e47a978d7e9ba57a85f6efc775234afd2f65fb2eea965ec6bf4fdc16d73673d44e9cf457b57f62da1ecef72b8efad794ba89f5cd9aed5771fb (by decide +kernel))
    (s 107 (s 98 (k 7 13 0xa9d9ffcbe2fecffe3f4dee3fa5ff8cea7eedff1fd80fd5ee2faf9f97ec7e80d8f6e73e6bd38c8df27da6750b69db8fe9af647e37d7ddb07cd7afb907735d84ec27473723b46fc1f657a8df60dc46d6b69fb39da9760f467d1f71dda5fce68bfc7f63b4674efe8394b717d7afa7765b296e5fb37a3b723b80dcc74bfa9ff91da37e5faf9ba5fc26d13a8dd7cdd3f63f2276df673b96ed6763b6a9ba6ec7646ed8e9edce6e236abb (by decide +kernel))
    (k 8 14 0x9bec47e9ba8df54eaaecfba8192f701b9aea9684ea86d4baa9f8fec5e46dc07e132aedeb719d96ec6688dbb6e6baf5903aa5b8efb06e47b19f88fd17623ec1d31d19f32ec6654da2f583467e236a5b8eda0f633f23d45ea97e33711b88ec8f66be9fd52dc66df76edb5cda97537427653236cd3a9ff88ec2766be9dd94d23b2fe9cfd1f4f688da7ee23a97fa8ec8ed5768db84ec464bfaa763341ed63729d83fc0641eaafccbb2b8fbe8fb88da96e5b697d58ca5d80dc6760f719d9efcb695ea7fd5b711b92dc67647f2bd4ffb07e471cee33b2b92f723d97fc664bec8e38fb0646db0764b296e0375fd4ffd7f67f75bda6c97d4fdd7fd3fb4fb54ecdfebff3fb95daa753757fe47a9fd60dc66e7fb35b8fdc46e3b6b5b (by decide +kernel)))
    (k 8 12 0x9fdb7ea0eb1cb5d43da3ed1ba97f84fc8757bb05b88eb76d736fbbadeaf647fa474d771df88ec775536ddd3cc8fd7dd63b88ebeeb3dc076a3719b5cdc7ed7ba9bd40eae6d6bf11b5aecdf63b6b5d5cdc16d1fb09f95d11d8fecaec9768fdb1da1e8bdb6ee8bab9a6ba97b9bc81d9ad2bf4bfc06d2fb11b88eaafe3feabd47d2bb4bec7e95fa9ee2f719d84fd6fe6fa8fb3be9ee11d3bd3bc4fd55fcd7517b05b9dda3ecd7711d82ca7f88eae7d574d7dbbb11f82d19b3bd9df557e63d8bd35fb7f93e35da3eeb771fb73dc17673addb35fc5f4d7ea7f8feaa63bdd6fc9ff05da7eceeaee9ae45dc66d1f6e7b4fea8751f72bf9bdc7f54f1efeb7ea9d95da5ee0f6c3b (by decide +kernel)))))
    (s 125 (s 107 (k 7 10 0x25fac5d4ffb06e03b57da1fae76c355fe6b711b55ed7e88fafe8cd3dd9ccb5f9adc56dcf723d28fa2646fa5766be63f4aea7638da8753b236d2768fd86c958c7e8bd46c9d92b4a6e23b0d93369fb9aece7d57711d8ad41d56fc57e1b4d6e2ba7df49ea56e73b15fb0ed0f65b711b52daa6e5fb3bd9ccada2b711d30ea1fd6374b94b697d38fa769adc66d736edb (by decide +kernel))
    (s 95 (k 6 10 0x2f7557b39f5eea5fe9ff23d8fdcc7697b238e7707b9cecbf52f673d83dbd6d3f6edb88ead7653ac192b749a031cee0bb15923705d5ec91f89d9ef623e9ff5ec95d4ffbb6e0fac18e7e9ff5eec1f4e7e9fb24dd1f60fe9ff9ddc16d736e7b (by decide +kernel))
    (k 8 13 0x233a87f3cec2fdebaddb94ebd7e17ef9b98ec67e1bb15d43fae6e176edb4fda3f4e7a9d97ba8fb9ddca754bb15b94ea57ee3f11f5ada576032f6e13739d8ff9ef623eed8f7a89a23f05b28e9cfd13a87b29da7ee73b19f52fa2647dae6d3fa9dd39fa3ee23a8ff90ea3fe17719a63729d8aea3fd5bb15fa3d11f4fdc2ee33426c9fb45d54d1fb89daa750febdd43f93ed63a63d39dcef60bea5d76da1ed1f711d83ed2f623739a17705d88d39a3369fb5cdacee03abd90febdd80f9df55b691a3f70bd5ec91923a97b60ec47d3fe73b84dc4f4efa77d17dc7ed1f296d13b11d35ecbed2f64fd43fc7ed1f467687f398f7ab5f4ad11b4fdae6d576e7b (by decide +kernel))))
    (s 115 (s 133 (k 8 14 0x67eab7c73a87907edd967e8ff32e93fd07eb3f47fceed7fb25f55d1db83ea1f63b4c692c83f83c9fb41ec7652fd5763b1cfe73496d67e8fba7ed3f51faabd27dceed076bfb5cdc4e76daff62bb09f5cc8fb92eae7e6fb15a13755b5cec4e5ffc1f51f73bd92ec4ed7fe85d84fc9757368fba3dae751bb09baada46e43b1996fe73daad25b92ec1e9ddae7e33b37da1d55a4b709b4fdca764bebfd60ce993fb25ba1daff62773fda6d19d60daff583acf97b68fd52dba6e33aa5f92dcdee3b705b5cec1fd57ab9d83dae7687b378e771df92ec1e9ddaced3f725d39fc9750f737f55ec96a1dc9767776ff92eaf652fb0652ed0fd0feabba7da3ed7bb1d93bb13b8eea07d2ba85a0b707d5edae6d7f701b (by decide +kernel))
    (s 137 (s 95 (k 6 9 0x129d4ec8bfa3ecefd076b7d50cab957a8bb3eeca7567eab967b3bf45da46e8f6b7d5beae65ada368bd1db82daaf62ba8bb9afa3757b4d7e7368bd9afc46e3fe81d5eea76d67701b (by decide +kernel))
    (s 143 (k 7 12 0x23bb43f9cecefe6b739d9afd86d6fab7d33d1df56c77b61eade6bdaaed6bb1df8ad37b7cfacf553ab7a83546a2ed47e2f743d9bcf9b8edc16d0bb39973b3994bf1195369dd4be9c74b368d9576bdd9cdaaf557a8bb6eea76e23735b40ecd633ea7638d7dbadfb76aeead7e8b477e0b546e6baf9ba1daaf5afa8db55eadec7f6d7d5eeaf75036abd2efaa6d57b35f7cdaaf56f677b5ceaa7d6f2cec5f701b (by decide +kernel))
    (k 8 12 0x167a8196fb01f5cd9df54f276d6fb25d5cfade3bdaf7603e9d9676b7d4eeaced6fb05d80cb9b4ec77bb5d9eed6fb39d7cea06addca6e8fb019f3276d17719d59fa1763bb15a036f99af701d82e9c6e0bab3f94dc074d7e7b9736b7b9ddd476b7eb7dadfd0ed6fa778d771ddadfad7d6bb15b6bdc774eff05b44e9afcefe919af2dfdf36abb6beaafcefa77d82daafe53466d6bb01f7ccd7f46d8feeb7a7bf6bea1e76fceee0fe91d41d45f55c87d53c7bf55d43db4eb5ed3ba7bf59d9c6e6b75fd9ad3bf3dcab91b6f9b59ed1e53ed2fd57476e0b6cfb (by decide +kernel))))
    (s 145 (k 7 9 0x145d5feca6d53f3bd9deacee336edf83fc7f54be99f39eaf6e532dfe13b35b7cdaf7613f3797baa597bb17d23ca5b8cda76d7bb25d5efad64fdae6c7fa77d17f93e8fdcef533377e6bb1997b6bfb61dc77633ebdd5bdaf763fea7b8feaf7e13ea5d5cfc9763ff37b8edacedb7701b (by decide +kernel))
    (s 109 (k 8 12 0x187b1df8ad55d8ed09b7cfadf69f23769bf09ba7eadf69b74fd9dc4393f755ba8ed3f587187583743b52ecdfdd36b7d92dc76e0b777d43ec67d6f56fe13abdd43da07587743b17dc2756f2df57369fb8eea7639fcee5cec268cec76ca3679967681d1ffa9ecf3a9fa87b198c7a858e761ec3f6a5d52eb0ed7b4674a3eb3b27da974c3f1df84ca5d5ec73ba8eaf766b71df84c6190f667b47dc06d1fb43d74d1fb8efc17d67b43d53fcfecefaa7a3f6c3d5ee9ce61d1fb84eab763b649badeaf749ff1fb9dda3ee03717b (by decide +kernel))
    (k 8 13 0x19f57fe8f91fb01fc5da3f603eedd6bd8eee7fa47d33cbfb94ea3ecd7725d8ac779afb09d8cf99ed7f701d47da7765febdd40fc97633276d7f743d82ec07e3368fb35daff57fabfd33dce6e031eeeb76bfd54d3fd5fd25bc5ed6e35c85d76fb5ee5fb05d5fdc06e3373bb5bebe7ddbf41d7cd55d76fc67e77707f84d5bd3be9aed1fa6b89768bd47f9deb1dc16d23735d5bcf9f3bed2fe6fb259176f994baabf8ceae6e7f705b8eda5f57fb35d9aeaaed1f75bb6eec176b3f51ba5dcd75532afe97aa9d5bd05dacedbee8b4d6eb762fb3bd98f4f7abfb55e9deeb7f6fd3bca5d8cfcd627d9aecefb5bfb1dd9ee9fb5bf9afdbfd57a3bfadc97ba9d9df6b7a8fb6bc4fd8cfa3fc9768bb80dc7ed1faf9a2b23766bf01f5edaaf51feabda1dcd763febf8fba8da8b71fd9ddc06d43a9391be8fd52dc76e0b717b (by decide +kernel))))))
    (s 131 (s 101 (k 7 11 0x9dea7fe17e9fd82fbe6a5ec376736cfb58ea7fe0bea9b48ea9760b41758364fd95cb1b59c83b42ec17d3baddb4fda07677e67a7fa6793bb55b4fece6e0330ed7f70bb7adb0f55b30f55b33ee1bac3f4fda7761bf13a73af5b5fda0f533b05a4769fd5fdc2ed73aadd48d3bb5ceaffd73b4bb98db3f653acff48dc4ee336edb (by decide +kernel))
    (k 8 12 0x30f57fb2df9dec8edeb723d7cda1f57fb3bb42eadfd7ff2bb5feda769bf2997fe8bb92ec7ea0d2da57723d42ea365fdaa7d1ba8597feb7b4be8eeb9ea2ed1fabf8d7719b9ddb0ee33a97a5fe93d2dfcef6534bf5276b79176bfb89dbb6d43aadf8afc27587436d1baa5a6fb59f95da47617b2bb89dc16d87b25d85f94e27ecae41dc4edf372bd52cbfd8ceb76ccfb43b6bea7753f6bff5fe9eeeb768bd48d3bb86ea37d532ffe576c3b46e9ef6771ced67b3bf82ed0695dca6d7fa8dfa5ec66d3b713b76dce7657b39a276bfd45fcae89c7bd5ffc4e38dd0ece7a679bbb15f91d57b91eaffd236a5d8afad757f2ce91daff5236b1d5fd87a2bb2ddaed23b34da0eeab737da0d5dd5ffd66d4b2976bbf23b9cdac76b3f53d94ca5b61eb076b36b1d5acc194b737b95dc2edeb6cfb (by decide +kernel)))
    (k 8 15 0x213a91f50ec7f56f737f86d1db76d35db1d2bf82ec76e5fac3d95dc1763b70194f6f5b5bebb7e2772fd5bfc4f51be91f9bed6684d3fdaefcdfe2772bb91eca762f20f66f6b7b9beca65bfa37d7b729d47c8fd34f99660e9cee6fe83b2be9a641faaed4b71db91ec57e5f32f647f29d30fca762b71db5aea469cd2fb43dc976734afd83b3fb92eac7d4bac1b2fd97f67f23fd0727ed3faabf34ea97cd3b4fb41e9ced6b6a5d52ed0fe736c1b91ec7646e9c7e736bfb2bdc776dfb39907eb5b5ae9a6e83b39983687b9bdaff687ebfd89dcc76b3b4bf89dd674bfaa5facd4db9bdd0762be8fda5dd0ee3b685d82faae8eed369bdcaee2f6f5b9cea1fe7f4af62f74dd95fd67673737b9becff6637099b772bd5bfa47597ac3f4fdc276271cfd5b737b6edbe6d9f70bb (by decide +kernel)))))))
    (s 159 (s 138 (s 119 (s 92 (k 7 11 0x3ef56f2df59741fe8fad7d89d23b7ddbb6d57aabd58d97f4b3e7df49fc77cf7a5ff48daf7d7f6bdd5ff97f527f2fd8cc7bb8ee9c7d576bdf48dadee1767fd33fab74f3f09a6321ed03b4df3ee92e8efc1f63beadb43dad6d6fb09d8efc7fd4bb1df91da1ed576dbb (by decide +kernel))
    (s 71 (k 6 8 0x143d9bfbd7697f61d41ed2eecf6bdd2dc83f9bda1edf73b754bf1dd85ca5f95ebd68ecf9b5adcaf613af5a17e83b95ead754b42ed43b41b8edac6d97709d8cec1e4bda5f63bb0990ff1fb55d97f50f26e5eec26df76dbb (by decide +kernel))
    (s 64 (k 8 15 0xa5d5aeb5ee03f1fda6ec4691fc1e5eda2763ff0790feb5b3ee91fd132af65bf1997b67dd43cb5b84dadf5f3b2bf67e92ed07b1d90f6b5b7adb6edbbb2df96ed1ee6fb2bb5beaf7d23737d5afb3fd23b29d43ead6dbb20ed6f6cfd3eea66d07f37d67fa46d7f6f5ba6e90f6ab711f3efcdfd0feb5f6dfc274fbea5a9fe7dd43da6f6875c750fe9997b54ee5350f69f59f687ea19d321ed57683b74ea97d236b7b5bebd7d2326e5fdc76e17729d6dfafe6bcfbbbbece7e8f51f59febfb8eebe7d9fabd94ba67b5fea46e176b7b43ebe7e57acfba2db77617f0bd67ca5b48cd7957713b (by decide +kernel))
    (s 85 (k 8 14 0x56ebe7db7eadd6dfaf63cecf688fce68ffa4e7cdc8ed53ae797ba55b9aeb9e3cda0fd97aadb85db6f63fafbb5eea0fe5facbf56dc2ee136bdd6eca9a17e83f89dce7617ebdf7ceadfe276cbd7cfc2f507e6b97b709b48dcaf56fb63f43d2df88fd0e41fa1f56f246e1772bd2fe90f56f6b7d45dc8ee57aadd8feadfe23723b7cda0f4dfeb7f3bce7d54ed0e48cb7ba7da675232dfcbf659d48c87b85dc76e57b3dd73fb6e7ddc7750724696eab6e17709b74ed0e48d0bf84eb3ee276a5b52eb3e52eab662fbe6d27b419f3f13b7dcd7b (by decide +kernel))
    (k 7 12 0xd7d85ea97617eb1b65fbd763b2ded4baf5fb5edc65afc76db7687ba0ec2fcfbaf9b7afa1f5bbec5d48fb9e5fdb2e8eda66e3bb2bf91d1dd5aebd6db7743d41e91e45ea0e5bdd3ecfbab5f96d55fa7d11fa1d1df43dc2ed9f719d95fc8e84ea5fe47a87b6ddb7756fb39b7afc2650eb765fd1db85db6f613ed79f7729b (by decide +kernel))))))
    (s 115 (k 8 14 0x417633f35a2f21f523e4fd48cb7b86eaa6e0f683d43ca7d37d9fe54e95ee77f29f52ecefd874e768b4a69dfc66d0373bd54fc5ed23a9bf5eee26ddbb3bf8cda07d5747edb76bfd6bfb6f54bed797f35f58767fb55ea9760f44655eafedaf6abd52fa5661daa6d87a7ff8fc9bb6beb0fe53f07d60ea97d872aee3f719b7ddb5f5f7f09d6bd37f86cf9a6fb0d96baf9bc4dadee03afb903f29a5fb09d97fba6c5da0e86dcd6e6fb01f86eca67ddc66e476abd7deaae4dd31b48ec1fe53eadd43ec1fdd3416e6f71db60eba69bfa1f53fe81f88eca6d7fb63f55dbeee1370bb (by decide +kernel))
    (s 125 (k 8 14 0x3d769f3a767770bf96e9e75eb6c3b40eae643fca7677737d8cea1fcafa57db9d97ee774a6d2f709d7ad65d9cc83fbed9ff517693d58c7ff2fdc6767770bd9dcb3f43da3ee33aedf5cfa7fd97739d94fc3633eaa6ccfb4fd50c91b50ea47e3368fb37eb7640e9bfc6777df3ce95fcbf6a9d86eca63ced6eef717fe1773ba9f69993f6c3b83dca7533ec3f4fea67d8ba99f4ffbe6deb739d8bed3fe17aa99eb6c393f6edb5fda974ffea9a97b39a33e69d54d9ff563b4ba73f19b4fec6750721ed5367db4ad41da1ec1e8cdab6d7367fd4fec66d4345f5536858ffb35953256d7f707d8bea7f537a7f987739b7cdaff5533b6deb6d7b (by decide +kernel))
    (k 8 14 0x107a4df48fadf507ea5f3edbe6abec8feafb179bbb61b47da57503a99f3efadfd7f72bda6fd0f6736b5b43ecaf56f6ddb94da675431f7e53ab5b86da07507e7df4ac8fd5bcddba7ea9643c8ff43ed3f6aba87ba5dc4e41dad6e73b29f40fc8f507a9196f699b5fdcdedeb6bfd85cb9daeeae7e53466ddb707b76ec17d6fb83d54da5f57f3d6d53b199d36edd96fc1695db0ee83b19d97fc16e0bb43fb2fc17687e89b5cfc1ee3bb2bd45d37b52ead655dc17dd3713b6bdc775f34a7597b37b7adb3fd73aadfa9ed4f5632e6d07f3bb8cfca7657ea5d48d3bb82db17673b43b94fd07687b63f9dd2db94fce7653eb7d40fc76d0f6b5b7adcdf6534ef587a97b94fc66d6b1bf677ec3f8ed05b74dc1ed6baa5d8efc16e17b3bd82dbb6edbb1df80ec8ee53b4df5adbd6e2f6dbb (by decide +kernel)))))
    (s 132 (s 66 (s 174 (k 7 10 0x83eb6e7cec1fe6bacff85dbd6d9fb0bf83ce9b5eeb0f5f3edba0f6d79f7707d82ec7fdb7735d92cbdf6debe6e4771fd4dfb0f57f236dbbad7d82d9fedf7723d94cdda53b05b85db9ee17addd94daff5632f64edb6f59723ee23ab9b77dc975afafbb83ec97dcf737d95fcdf527496e4bb29b82dd1766f35fe53b2bd9bdb3ee476f3b (by decide +kernel))
    (s 201 (k 8 15 0x4475f7af9b7deca6cd7a81aa74de80fba67de947d6b4df51b6f3b85ec4e77dbcf523aefb62dcd6e0fb01d91db9fdafae7937ec59e76b5d95fa0e6dfad75cf3cee273bee4b6b1d50fc8f5f3f29a8bebfd9ada36d43ab1a2fb35f7deca6d1b76db67ea87de7f37f5fcfba7b6b7d5afa862efd275b7236ddfab5d3edbcf51b68fb2eeae6e9b6f5b5ceadfdf7b59d79dadf4bb73db8cedb673fae7dd3af391f67db79ea3e5beafe40ea3e5adb5f5e72c6edb6f3d40fbcf51f73db46da0f53f3a7e8fa91f4fce7b73eade79daf6e0b707d7dd23d85cfb9cf70bd77db76e0fafb987b29d49fbeedcf70db (by decide +kernel))
    (s 192 (k 7 12 0xf9d6efc475dfef9a4b6f59f7add9f7b0ba0b68fb5eecd7deb37685ec6685eb76de7b05b47dba75eb35e79c81ba9db1766bee7d91ea8679dc96d63af99eb6f9d6edbef5d3acff77d0bb83eb0feb7a939af72bd67dbced1f725d56fb5ebefc176db665b9eebef50fae7b4fdc8f60fb25b79dd2751bf05f91ebcfdf73d6daf681b9bd96754beddd7dfbbe92ec1679dc46dafb3dd82eaf6de7681b7aec1658dae6df7af9f97ebefdcf70db (by decide +kernel))
    (k 8 13 0x88ec5e7ceb76df3b25b7ad0bd7dccfd5ecefb47daf75ebb23b8ccdd9dfb13d79fc4f5af75fb80ec7fdb76bdd6ed25f83da06db7ad7d82cf3b85c8fba9db3f617e7fd6bfb3e79db1766bf25a6bab1f7ccf5b7ceb76d3b721d8bd35f82d25a17b35fa4ebcfe0b76db82eb76ccb6ddd7cfc46a4d25d83da06e6f70bd6debe6e0bae7b48eab65fcfbb9eecafddf697d67fade8bebbe5bcdbb5beb16de7729b80ea4760b6e7f6eebbee4bab7d82dbcee53aa5f3debcf67b6dd903683d58dbd6d736d7d7cfbe7647efb9cf70db (by decide +kernel)))))
    (s 75 (s 174 (k 7 9 0x237623af59f341ed87adb987abd97f6d79f76dbd8fd19d56ec375af72fb8fcfbb5eea57d4b4a761b236d6f48edcf71dd52fbe647ecae6ddc7f5cfec5d6ddbeed57b11f89dbbee57b2da2344756fabdf82dc96e3b3d74fbf13d82fa36e57b1392bb53f92daf6ecb751d3ffa3683eaded3f737d67fa376a3693d73cbdd67dcd6e53b29d4dfcdedcf2dee476f3b (by decide +kernel))
    (s 90 (s 165 (s 36 (k 5 7 0x4175d3ee7d4dd9a75032c638db1679eaded9fb25f79fd4f627f1f9f367dd96fbcfe236efb (by decide +kernel))
    (s 45 (k 7 10 0x10fa93a1b4a632fb3f5e7e8fb5ccefdadebbfd6f3ced57689d44e9a6e47a71b55fa9751f6b98a7a8df3bc41d3ef9c6d03681d77f9c662c65b06dbbf59ff0da53197de7a2ffa9eca667dc675df47eccba93b40dae695eb3fde7e8fb77eb5f51beef96f3ced57619b (by decide +kernel))
    (k 8 12 0x14f4e3e7bd35da4f55717ecd32075b729632d94f4e3e59d37d9674d7693d55c5fb58eaf640ca58cb601b65ebbf627681d55cdbb73eb6e7ddcd74cbe8f9573cec33693d86fbcf653665f47cb99dfab994b2aec63737d8eeca6ccbecfd6bcf3f47dae677eb5e79faaed03a7dd2fda374fb22635da374b3a81b38d96749736f557669b49eaae34f9c75036b18ffaef94b665b06d9f74bfe59d46fa263ec6bb77e947d03e6fb46eac628e96640d9c6dafab98fb47754b665b00db175e7a4d96f76df6beb6e94eaae73dd0edcfb01d8bcdba3b3cee6b705d74fc66e6fa81f79eb3fd1f6b99573bec33643b79ebcf4e331694db2f5f73ef5e74a6d036f9d73d0db40ebce5cda3e89ebbfddfb1391bb1df6bdbced5764fb (by decide +kernel))))
    (s 192 (k 8 14 0x77ebce25ebcfdf74ded03ecfd79fa3ed13aad94b3cf63bead9af6abb82eae6df7ae7a1b6d7d89fb2e6dce7d6dcfbb47eaae79db6f6a7a8fb79ebef597206ccb4deddfaa59af2aee0bab9b7deb9e86d90ede7aeff52c8dd6bdb776c36abf82eae6ddfafb937afba0356e79dcdedf7ae7a1b64fb67eb2f5f73bf5e754ed036cfd79fa3ed1bad7f55dc175736fbd73d0db2dd866dafb13f65cdb9f3ae79b73eecfba8ff55cf3b40e9f74bf651d46fa263ec6bb28ea07cdf6d7d73ed46e6b46667ec9763b2aeddf6c58cb659d26c8df28e9663efa06d631c6c87671d40ea96daf1c74cb2966bd7db55fc175736efd7dcabd38f9be79dcdedf7ae7a1b64fb25eb2e7dcdbd65d53b40fb3f5e7e8fb52ea375af6abb82eae6df7ae7a1b667b00dbcf5df2976a723eccbad794b2aeddfafb9f7a8f9573cee6f6b99f7ae7a1b649b (by decide +kernel))
    (k 6 8 0x4a75b7f07f91eb9ee3bacff95eb6ed9fb13b77db9f5b756fd7fae790faefb49db9f63f6fbb67eaaf6bfed7b46fa6e88eb5fdb733e77da0f503eab96f6f3b (by decide +kernel))))
    (k 8 11 0x1b7af9d83dcbf5b7adbd97dc1ed87ad7b7ddb6f64747f5f76e7b3eec8e6bce7937ed7d82fac633ec5e61db3f57b68db95ec4e82fadede76dbd8eeb175f76ddacb72bd7dd13a9f6fbd46fb17dbb226e3baadf65dbbedb7adbd47eb6fdd36dbd7cdc1ed87adba0babd97f6d79f7717d6dfc6752747e7ddbef66bf23b73da5756f23f5afadbd83dc4e46daaf56f75fb89ecd6de76abd89fcaf59febdf5bcf3b79ec86b2fa3f65341ee5736ee3baadd7cdb2eddf6dbd6dec1edafafbb80ec07687723fa1ecd67ddb9eea7a8ff55c83d55cb7b8eecdfe6b6f3b7dec4e95eb6eecbabdf79dbbee9772db (by decide +kernel))))
    (s 165 (s 48 (s 42 (k 7 13 0x5eecd7623236e0ba8df5ec6fb73eb3e52dbd75e729e6bcddd5ece7b5eebbee536c3d32eb9ee1b6e7d5efac757b416ddfaddb8beadf5eb4d760b2f6d077079cfaf3a3b737b46eac65bd05f7acefd5edb7694daf761b681b74eb3fe17f079afafbb6deb3e77dbef60b3ced1f6d7d6beb9edcfaf9b62ecd757b755d89cddb77dc776b3ec5d61e8bed634b6dafb13f8bdbced576ddd94fa9658d2ddb0fab65edc975cfef3a0b6b9b (by decide +kernel))
    (k 8 14 0x33f5af417dbb4d76bf497dcf6f9d92fc176236efd8cfd4ed1f6cfd85fd6f63bef3bacec6764b4d6dcfb0bf8ed996debabd907f079cfaa5f8eda06e6f6f9d7dcf39afaf3f77c8fb9aeb9f617725d77d996e536f9d62eaf685eb76ddf6c5d6bfbcee17ae7b55dbbf60bb1ff6dfbee91ce7b5eeadfddf3ced736f9d73d0db62ea27de7f179f7b1fb80c89d79fc4685dbd751bb61b94dd5763fadbf67ebbe41dd86e3fb59b8bec1759fabdb41db9f63b707a6f6ddd77eaf6e7baf591b735a53681b88ec1677ec2fd87af3b9bdbcf5dfb0bba9dbd755ba65b48ca7a5368fb6debe673d13d5bfb9e62eb5ede76a5d88cc5f89eb76d0fa4990fb4db5edbbed5770bd5eebeee17b1ff7dd05b73fa975eb6a5d85eaf6ddf6b9b9aeb9fe1b72db (by decide +kernel)))
    (s 78 (k 7 13 0x113db8ec766bcf9b9aec7662cd7f79dbef5b7efbd73dbbf5f7ab59e76f5afb6b9b6eebcf65bf59b79ebcf6ab3cf54b316e5b73dd5fceff92db7688dc075cfaf3b96fbcf64b6bdb62ecf7dafaf5b92cf9bb0dc7f5cfef5a17aefba3eb9fdaf3eee47b1da47a8df62db5fdcf3cee536fbd97ebefdcf70db8eec2fd9fefbd73dacf45fa9fd58c7fb6bdb5f63b33ede7737b (by decide +kernel))
    (s 174 (k 7 12 0x82ebcf64b6efd88db9f69bb25f77da97c63a5d98b747d8feb9ed8bad7b32dbcf56fef3d82fb5edb7ae7bb0daaee23aeff8feb9ed7bab7d82dadf5df446ec3671d77cf59cfaef94b77db5cdc6769bf13d9adbcf5cfaf3a1771db9bdb9f617ae7f7ddd3f5973bed07b05f92ec76d1bad7f77cc5b79dca6df7af9f73d0db (by decide +kernel))
    (s 150 (k 7 11 0x22fadbf6bebcedf3b47d6bfbcee17b1fa23b13b77dc2f5dfeb7d6bcf3ba4eb6e73dd86d5771fd80d0bd24fcee7ddb9fdb7af5b52ec4656eaf6ddf6b9b89ebeea6ebbfeb7b35b79db9f63bb4db8eec46e23b1790ff139e770bb9bdbe763fedbd5fcd79f76f3d62fbbee9bb0bdb0dbcfdeb729b7cebef5cf70db (by decide +kernel))
    (k 8 13 0x13faf39e7ac3b43ea1f497735d79edf6e3b1bee3bacff52dbcf51f6b7d82fadf51bef5b8eeb76e3babdb40dcded7badd9f3af3a3b6f5d9efc765beb76d7b206dafaef91f729b8feb9fdcfaf9b9aeab764b6dd9df689d62faf628fc776b3735d89fc5ede76abb92eaf75cff05b7ac91d73fb76d736fbd7deb9ee1b6f3d77eb9e8eebce52da2763ba8db79fb5ee4badd9cfa87b46eb5eec36abb79ebcf63be81b79eb9fd4b71fd92ce7f82dae6e27afb93fb01a3b42ee57b35d90dc969aec2e8edbcee6f6f9d73fb5f5f7735d6bfa0fe2fb3df62dc7679dca6df3ae7a1b6b5b (by decide +kernel))))))
    (s 48 (k 8 13 0x83eb6fdf3b07f47e9f754b4ded9ff0bb7add97513237ccbb37f46faf682fb3fe177079d36c3d6dcbdd4febd6d7f6d79f76bdd82ec6682ed0ee3f6dbf4deca7e5fb43b9ad199f76b7d8fea6ee87f01d9adc6691db7752bb01b55ec6763b4dee53416e176e7b83eb0751bef5a4baadb3dea37d57ec5b6bda9755baa1b58ea0756f72bf89c8df52cbda0b6cfb91ec976bf6cfd91fcd6eb7b37f8efca685db9ede76f3da7ea1e65cbfa176b1d5ecbddb2db2e94daf74cbe95a3baf9a3ba8df43db16d8baf3f48c8dd5ed1db73eab6d4b6abb8ceb066deb16d9723ede7ae7f8efa97d2ba5f96f2f6d736efb (by decide +kernel))
    (k 8 12 0x1b7a8dd9beb3fe177079d373bd7cfc1fe27b37f85dbd6e23ac3f7aeb6ed7baf597f6d79f76dbd95fb6f5f76abd5eeaaf5bb711b89da0f52337765b586e534776034ae8eed0ee6f70bb77dcef63baa5f92cbdb5eec16a1fc7edb7f0dd8fecde46fc16e3fb1992b6fbb6eea567dfa37d6f48eecfae9a6bebdf3eea57d4b376eaba83d8edcdfe53416e176e7b89eb3fd8bad7b46eadfe47a8df62fb5ed57723d46fbd66bfbeed3faab92be71d58c918bfeb1d3ddb0646db5fe53aa5d5ec83f4deb5e46dcded9f705ba2ecde52fc77e0fb4fd9bdc9691cbdb85ec16dcf6f3b (by decide +kernel))))))
    (s 144 (s 156 (s 78 (k 8 12 0x173ad79d34375cfaddb7ddb77617b1db77dc4f5bbf13d9ed1dbb0ecd7e036e99e76fbd52ec2ee1b3b6db7acfa0fac3b83ea96d7fafb9336ed9eb6e9d6eebeedbbaefb73eaf7dbb3ced4bafbf52ec2eddb6f3d89fc1e7adc075cfefbd74dac75df6e7d5efcd7603376de76d7d52cfbf52ec2eddb699d6eec1fd4b6ed9eb61fb74eb775f76b1d77db9f57bf01d6edbced4bafbf73ec2eddb6f3d89fc1e7ad96ec576e9d86eb9f5bb6fbb4deb5e5ccefb9aeba66becd7e036f3b9aec9676db0f60faa5b76cf5b1edbcf57bf35f80ec96dcfaa5f6edc475f7ee7f74d0db61eb5e76daff53341f54b6ed9eb685b (by decide +kernel))
    (s 90 (k 5 7 0xe9d88ec3673fbeed57a8d9633bee27addf92d13db2ede7e6f6b9d89fcf6e3b6f3b94ebcf60ff1394b6f5b (by decide +kernel))
    (s 66 (k 7 11 0xfbd58d539e7a65a6f6edd61fbd694dc475bbef5973707d85ce7987aed9cf3eee1b707d7dcb1a17af3aa7717d88d37b47fcd75db30fdeb4a6eabb11f6efbd65cdb9f5f74a7e234975eb3b6e1b655b7aeb0f5eb4a6d7bab19f7aa5b47dac757b2e6e0fb0b9cf3b75cf3eee1b68bb (by decide +kernel))
    (k 8 12 0x2f766bf2597ba95b62d3dd79fb9f6036e99db296d1fab994beeda1bb29b7adaf766bf2597ba95b77eb16d6fb35a173cfdf740652da975db4a67ad90ed7bb35f92c959dfac5b6eec7679fb9f603707d7dce9b76ca5b76eb3e52ec1fe536f5b33dd8751ff35d94dc075e730e55dbd761b6b9a6bb2592b31674ebb652dbd62dda9763bb07b7dd019eb4364bdcd764b25662cf3d74ced94b6f58cf6c1b88ebcfe3be99d7adba75db3d66bec767ac65b94dc07633adbf79d07b85cd7d76fbd67dda3edafaddd9afc4ee3b3bf63beeda176d7d6bea96ddbefbb55dcd7623eddf7acb9b89ec77ddb3d7e1b655b (by decide +kernel)))))
    (s 84 (s 42 (k 7 12 0x15f56fe83f3bca5f79e95f60ff07d53db6edeb68bd79fbee6bdbcf5db4af5e7edba0fef5b67ebcfddf35e8eeb6fe0feb7d82dbd6ccb729b85eb3fdb72c75376c5d6dfbd6d6bab1f79fb5ee0faef9dfa87d79db3edaf296d1f6b5d61ead652dc4754bf1df8eeadfd4bec39e76a5d76dc2ed8badd94ba95987eedb7ddc7754bef3d61dc16d57707d76ebeed37ad798739ee1b70dd3dcb5d2edb775e7e5df82dcf750bae7f82fb76d4b6b9b (by decide +kernel))
    (s 51 (s 90 (k 6 11 0x47eae677fba691eaaf63bf0bb6bebeedcf76fd1fed6ee53447e034b7dafeb9d6beaaee2769bd59ea1fe0f701a6fb2bf83d11b8edbcee0fab1d8ed07d94dbcedb7b25a0b6f5b (by decide +kernel))
    (s 162 (k 6 9 0x113d82ec175b76dbd74dc1ee0fb239cf6dbd83fc776036efb82eba661fbd760feef9b76b9d3efa3686cdd9cf68dd59cc39db6fbb3eea2764723e52dacfe27ad7a531df54beabb5bdb0ea6ec463efc17dbb297d736f3b (by decide +kernel))
    (k 8 13 0x1b7ab7d6bcf3b79ec1683cbfd7dda3ee0bb1df83ebefde7b05b7adca6cfbaad98b436d87ad78efac3f2ee9dfd6f6a5b55da0f63badd8cb6a5f5cd9f756faa5b79ebee6bdb5f5eb23ee0bb1df7debcf60b6f5b94da674fbf0db6beb0e61eade52daaecfbab9b00dadf4fbeb7d52dbcf5af6ddd7dd05d6dfbce9bdc2f5e754ed1f705d8efbcf60bef5b94d9f755b31686db1752b3cf4bbe6994b6abb3eec1763b6dd94beb9b0fdb5f60bb1df6eca5b8eec175eb6d791f6edd82d61d7adca6d5bac5a1b677d89cc598bac3b62e9dfd0735ed57669d8eec17d4b6b9b1eda675633d7cfbef3d89cb7f52dbcf5af6edd79d07d7adc1f60b3d7ccb729b79ebbe52fc77de7ac5d6ddbd6daf23edebb0db3beadfd4bec5d61db0f52b3166bdaaed2ba5d96fae7f77d25d7ada96d7372db (by decide +kernel))))
    (s 69 (s 90 (k 7 11 0x85eb3e6dceff74d05d7ada975af39ee27b298cbed7d55da3e34eae6de7707d6dfbd7dd342f59f2e75b76efb86ec2fe47477daf39ec97ab3d43dc4e89ea97e3bb77f94d11b6bdbcec876dbd7afba667eaaf5b76efb55ec2fe3bed79cf6d7d94ea97ccb6d7d47d9a75736efd8efc4e6bcabb79d8dee53b07f6dfbd7db7ae9b67eb6e77dc2f647477daf39eccba8f8d3ab9b6beaaede765bb (by decide +kernel))
    (s 66 (k 5 7 0x3d7587af59e7a65b94dac7563aa5b47dc1f5f739e86db7754beb9b (by decide +kernel))
    (s 162 (k 5 8 0x4075dff13a0baef9d339e83dc7f5dfad7a27707933b01b83ea2753f47ee0b6f3b76eae760fedbb73cfbb (by decide +kernel))
    (k 8 15 0x1e7acf9ebae7d2bdca6cafa65a1b69fd47db0f58bac394b6abb6eea97d736c5d2bcb1d4fc8fb52eae6cbba77f52ea5634daaedbbaf399fae78a76a1943af3fa9db9f5e74d6d73af59b7665b1bd9774af33f61b3d7653665b4fea3ed4bab9b34e9c66beae632daaec87669d52fb1626fa5652e976d4ba7db34ea666eea96ccb649b62ec37d4ba8fb5cc4dd46ca5f6eea56d576ddd52fa9751b665b30dab758b437d63addd52da3ed4bab9b61e977cd3297d8b35f5f7f0192b6abb6bebcf5b73d6e3bb13d94cb7b62ca5b34eae6ccb61fb3eec37d4ba8fb4ae9ef49ba77b52daaecfbab9b46ea6646ec075bb641d59cb9a3b6a5b32d806e27b07d8edc467aec16e3fb05f85cf5d79fc1edafb05d7ad996e536a5d58c8fb82eb0fd07a5dd44db1661ca5b55dbd75b7aefb52fae6dcfaf5a1b72db (by decide +kernel)))))
    (s 33 (k 7 12 0x417603477e27297e2fab7d82db6fd6faf3b7adbcf657efb9af6efd6bd1dd6dfc1fdb7af3a0b6f5b79ebb66dec1fdeb657b94dbb759f2c7623aa5b52eb5e88eac6d9f6b39e768fb83eb0f5db3eed37ad798739ee1b68fd62ebbedcfac58d7aeff77ea0ed6f6a5b5aec0679fbee6bdbef5e730ed576b5d56cb5d56d1db73ebce82dbcf56bf11f6eeb9fd6faf3b82d976e3fab7f8eeb5ede7f05d82ebcee2339ee3bb01f7ad1dd88dbbed4b6b9b (by decide +kernel))
    (s 45 (k 6 9 0x5bea0fcef35f60baf5b79ebb683ebd6caf729b4deb3f54b6f3d46eb6edeb6a5d5afbcfdaf68fb74eb5f5cf70db79ea97d874075af6abb82e97f4f71a6debb01d82fb9ed4b6b9b (by decide +kernel))
    (k 8 13 0x3cf60bb0db47cc3d34ea96d57669d3eca5f5cdac7533a59d88dc9652d996e0fadbf85ccbd6be9c75eb729b32db9f61b6f3d58fb6f54b69391f67dd34fadf54b6b9b62ebbf5f7296d576f3d7accbd7aeca6ccb6e7d86db6f52723ecd3ae7d52dae6cbbaa5f55d8aede7b0b997af5d94d996e23b05a1b6b1d59ea96d1f6b7d52faaecbbaf5d77d3bd73da96d7363db3fda675ebe7df55eae679eb0ed2b699d62dab628ea27cfb1afcdf2e7573a7db41c69b7aec16b6dc47573ef3d55d9eee0bb0bd76dd06debb1df6bcb7d79d996d4b649b41eb6fde73d7daf35f5e7af5b76ebd66bec7e79d95ee536edd38eb6ecd7ab39e768fb7dec065afb166bfa3758b30ee0bae7d80dadf5e76a5b55db9f5eb4175cff11d77d976ddfaf594b6b9b5aeb9fe1b64fb (by decide +kernel)))))))
    (s 165 (s 66 (k 6 11 0x9aec167afbcf60bf29b5eecd7e0fb01a4b6a5d6edc4f6cbf359f7ea5d61d0bb76dc4f66bb01b79ec1edeb69db79ecc7de7ac3b82eb5ee6bb01f83d059eb68fb6bebefdf7ad7f73dc36debb05d5eeb6f60b669f80db9eddf41756feef9e76b9b (by decide +kernel))
    (s 75 (k 8 13 0x8eeac65ee9a6d6fb05f94dadf5cf35f5cf196e1b6dbd83fb0f5f76ef8d3a7191b3be79da3ee0bac39af2aed7bae7d4dcb79df296d73669d58d01d8edadf60bf29b6beb9e32fc36de7a8df61e9bed1f6bdd5bebbe52dae6ddfaabb21d9a76533bf5f723eddfaa5f5cda97573b01b82cabb86cc1b34eb0f563af5b7ae9becd323edf7ae7a1b6d7d55dc1757beb9b3cdbd75f73be67eb5e9afbbe79dbef60bf29b6dec1fdf73be9aebbe79da3edebafbd73dbbe5cdc4f5cfb01b79ec16d576fbd82eb9ee1b72db88e9a7d633cf63b7299cfb0db6bebcfd1f713d52cd79576f3d73ce7d52dae6dcfa69d52fac65eec36debb29b32db5f5e7e8fb73eae6de7aabb21da974cbe8f9733cf5576a5d5cfa3e89eae652cabb2fe947ce3237c036b9d47cf3d55d866c9f6a5d32fa3e5cca5d55d99757323e52eaaec3365bb32ea3e55ca5d5cd8f6d836b5b (by decide +kernel))
    (s 48 (s 90 (k 7 11 0x111d3efac7d4b197d9fad7d79da3ee27b05d6bdc4754b6abb73ec17e9ba69d92da96d736b1d52c65f67eb5f5e768fb77ea97e0baf3f6bdaaedcfb05f92ea96d73643b58eca686ccfd6bebced1f713d6bcf3f55da97573655b88ea4e58fb3f5afab1b47db9f61b6d7d55d9a7573679b (by decide +kernel))
    (s 42 (k 6 9 0x2c75eba8db37e9de52dc7754bed7a0baf5b94d99761b68dd74fb6f5873eedebab1f77dacf5873ced1f6efd82cd7d88e9de52dadfd873ced576a5d5ecfbd73cf3ac3f25a0b6b9b (by decide +kernel))
    (k 8 13 0x3eeca754b665f7dec1e7afb3f5df6b3d61cf3b47dbbf5cf30e79eb5ed57725d7ac77d1cfa97e0b6b9b73e9f7653aa5b32db3f5873ce47d9bf4f735e73eb0ed57725d7ac95d82dae6c876f3d61fac75eb68ff6beb9e86dc17587eabb7aeac7d73679b7aec4755b296d63ad7b8eeb5e94db5f5cf436e0faf5f74cef967ac39e768fb89eb0e56eb5ee03b4df56cf3d88da96d576f5d9aea97e0bf019cf6ef97367dd6bc6fd52dbd75af4a6d9fac3987af3b47db9f61b6efd52fb5e61cabb73ebbe5cd90edebb1d9afae7b82ec2e94dbef54beb191f6e7d86dadf54bec39af2aedebaef97368bb6eea4e58fb6f5e72c76c375391f6e7d86dc4f5874175af6abb5ee9a7d632e6cf372db (by decide +kernel))))
    (s 30 (s 78 (k 6 9 0x85ecbf6476dbd74db77603ad79cf6fbb6becd67dfbb6e0fa9b97344e6bcefb77eb3e73ca5f5ccc3a3bb01f6bdbcedafaef99f33f587236e1baedb86ec1e6bfd87d636f5b (by decide +kernel))
    (s 90 (k 5 8 0xe7d9aec765eec36debb29b32db3f54bad7f79da3ede7aef9e7ad7b55da4f513aabb34f97f497e89f73ec17deb1a6d4b6b9b (by decide +kernel))
    (s 150 (k 6 10 0x39f54be69d58cf5b79ebee6bdbd75af4a6db7b07f7afc1f5af3eee6bb0b9e76a5d77da3edf7ad7d73dc36de7b13d77db9e61d05d80cd7b55db6f5ebedbd85cd7d7ddc0673da975df6b9b (by decide +kernel))
    (s 42 (k 6 8 0x16fae78dfabdd34da6761b699d4ad29b32dba751bab19eb6cfd77dbd75af41763b30ede768fb67eb9e85fc1661d05d6bdaaee1bb2592bae7f79d05b7acb9b (by decide +kernel))
    (k 8 13 0x197ad7d86da97653665f7aebbe67ebd66bcc39e768fb5beb0e55dc2f6033ee73fbbe7acb9b2fec4e6bd299cfa65a1b6e9d6debd6ddf30f5e768fb5beb0e82eb5ed57695d73fadf5e76ef9eb2e6c9f693d49ec36d2bb29b32fc1f54bef59af23ed87b05d6bdaaedebaf38fba899cf6ef97365bb94eb5f61b6c3d47da6751b30e55d9a75cfaa5b5cdc37653197db7a8fb73eb0fd57669d52cb9b2ddd4f5cf35f6536c3d55da574d32965cdb5f5f7436df7af59df23ec936c1b65eaf761b6f5d49fa5694d997d87acf9afac39e768fb7dea97dcfeef9eb2e6d6fab99872aee03b1dfacecd7e3b4a6dafafbd73c3bb86db0f5e723edcfac39af2aedcfaf39df2975eb6b9b27db9f507a77a1b35f56faf5b94d996d63af5f6bc8fb61eb5e55dbd74fbae7b77cb9b2dd90edafaf3d61fb5e58ebd6d1f6d7d55db5f5cf436debab1f82eaf6d73679b (by decide +kernel))))))
    (s 90 (k 6 9 0x217ad7d7ddc1f61bb23b7dd01b73fbef5d36e9d88d019df737d5bec1fd0f6fbd9ddadf627701d5bec16daf6f3b67ecaf63b36ecd3aa5f6bfa3677cb79e76f5b (by decide +kernel))
    (k 8 14 0x2375cf4a686cc3d47dc4f4cba99f34ca5b61cabb34e9a754b6b9b79ec77e274775633d6de7ad7b8eeb5e94dbef5cf436db7af5f74cef987af3b47dc4f627aeff73ca5b61d0dd6bdaaee3bad79f742f6036e7f77cf5973631b9aeb9f5e7476dafaf5a53711d6debce9bdc4760b3d694da3ee27af3d85dc0679ec16d576d7d82fc0673fbbe7acb9b73ec36c93713d46eac67adb5e74eb9e79d1db8eeb5e79ec17deb729b76eb9e7deb5e73c65b86dbd75b7ac39f76ef987af3b47dc1756fb13f88fb5f60b6f3b55dbbf54ba959cf6ddd80d059e76f5973655b91ec2e6beba6ddb41f6033bed7bab9f61d139af3eee27b1d94bae9b6deace6bd01b6bebb6de76edd83eb6ed9f3775f73cedeb69db (by decide +kernel)))))))
    (s 75 (s 192 (s 60 (k 6 10 0xd7d7acb1d61e9c75eb68db47dc4f60bac3b6bcabb58eaf65cdbb75f7ee7a1b6b1d7aea36d1ff05d6bcabb7deb9e86dac75cfabdb5cdaf756325758768ff82eb5e55dbef5cf436d63ae7d5edae6f1b63db58eb5f58723ed6fabdf5cdbb75f7ee7a1b685b (by decide +kernel))
    (s 51 (k 7 11 0x58ea9751f6ddd82fbcf57b6b9b4ae9c655dbb75f7ee7a1b6f5d6dfa9754bac3b47dbef5cf436df7af396f417d73671d46fa5655d986cafb1d96336f587afbb79c8fb7deb9e86db17587ed79576b7d82fa97d2babdb5cdb6f60fadbf79cc3d7dda3ee23a95d82dae6e03af3d82db5f5f76abb91ebefdcf436f1b63db7deb9e86fa3e6beaaed733ef5cf437de7a8fb6beaaed7310edcfb0df6beaaed1f2e627dbcf51fee7d86db5f5576b98036fbd73d0df79ea3edafaabb52eae6c7b6b5b (by decide +kernel))
    (k 7 11 0xd3ab194baf3d5edae6d4ba8fb56eb5e7dfc0682cabb61eaf67dfb9e86dc1751bab1f52c8fb6bebefd4bb01b82cabb79ec17d736fbd73d0db30dc775f7af391f6fbd7deb9ee1b67bd7deb1661db5e55da9757b2e6d9fb05987af391f67bd7deb0edaf2aedeba95d82dae6e47afbf73d0dbc6d8f6debad7987af391f6ddd7ace7d79d05b5cdbef5cf436d0b6cfd6bebcfd1f6fbd73d0db79eb5fd57705d73ea96d736b5b (by decide +kernel))))
    (s 183 (s 60 (k 7 12 0x89ebd66bcbdd58cf3d61f9c75eb68db47dac75e7afb97b6b9b7deb176036bdd4ad05b55dbef5cf436dafabdd79eac6e0faf39f730ed1f6fbd73d0db82eb5e55dac757b2e6dafabdd7aeac6e0faf39f730ed1f6f3d6bcabb7deb9e86dac757b2e6f1b63db7ded966dec76d632f75ebab1b83ebee79cc3b47dab75632f65cdbef58bb01b79ec16d576fbd73d0db96dac75ebad79e7ac3b47db5f5f7ee7a1b6b1d5beaf6d73685b (by decide +kernel))
    (s 51 (s 90 (k 5 6 0x36f5ebee791fab99df6dbd2ffa867ddca74cbe8f9572975736f3b (by decide +kernel))
    (s 150 (k 7 13 0x233a9b9f7ac5b43ebbecbff13d79d25b3ee99650dbbf5eba65f55cf3b5bdac766b46638fbcf647b1f9cf69bb94eaae79faded33af5f62dc1f66f23e5ccefb24db6f5d341fdcf4075df719d77cc59374bf6cf6e7d6bfdf6ddbb05afb59e0eddb758bf199df17ed433eed13a57d94d91f51323ed573cec7b6dbd74d07f73d07d80cefb88edae77ed96e9b59e4dedf6c93f1fd49c5fb50cfbb6deadf4af4a6d63ab391f6ab9e7661b (by decide +kernel))
    (k 8 16 0xacea6682e9a6d13af3fb3db6f5273efe272af5e765fb89ec96d433bf60baf3b5bdab751be59f44c7192baa58d369997baf3fb3da6f58b24f647a87b77d97ee27af3a4b67dd58e996d436efd8fec1646ec06de76b7b18da574e3ef3d80eb9ed3771fd82fc0679fadedebac5b94ea3e79eae6ddf649b6deba683fb9e83ec0677da3753740760b2ded6fab99df6f3b76eaf63dea96efb59e24f9af63f24e2fda867dd986db7b1df58cf5d6bcb7d4dc57b94db6f587afbb61ebced1f6fbd73c7dd5bfbcede7aefb5cdbcf60bf019f72aedf7ae7a1b6dbd7afc1fdcf41f6033bee33aef98b26ea6ed066bedf6d7baeda0b546ecf076dafa93f2fda867dda6f56f2365beadf723647b4fca5d5bfa369edc8e5beae677dbcee8b63db (by decide +kernel))))
    (s 96 (s 30 (k 6 9 0x5075b7afbd61da3ee23b07987ad7a0b729b3be9c75876abb5bebbe52fae6d87afbf86d997653ea5d6dfb0e47d9df5872aeddfaa5f5cdbef61b72db8eea27cfb1a7d1b2f63eeaaf5731a6d4b6b5b (by decide +kernel))
    (s 90 (k 7 9 0xbdd46cf5d73cef9f71975573cec3367dd34fb6f4fbea5b34eaf6d1b0c6cfba69f5ec69d52dbcf56ff3b91b6bdd2fe947e3ba71b46d806d13a7d8d3e7dd5edc774d3296ddfaabd79da36c3364fb3ee9a7d7b29679eadfe77236cd3abd94b44f63b236c3365bb (by decide +kernel))
    (k 8 12 0x20fae79df45f6773eed57af3b94e95fd1ba8fb5cc4dd22cabba9ebd65cca59af196c576edd7dfc37d7336f51f6c5d34ea96d57713d52fbd65cca5d6bd996c9f669d38c69d46cd7d94d996db7a8fb5cd01d82cabb7dec36cb771dd7dec36d7323e62ea9655dbd757315f49b296daf196de7b1d9f7b0db47cb9a0baabb43ebd65ccd798baa5b32d96ee0fae79df45f4bfea1a773eee53a65f55cf3b3fd8c6ce3aadf28ec1652da567aeae66bcefd76fa96ccb6c3d47fae686c7db24dc7751bb298cb68f94bab9b52ec07e0b2aedf7b0db8eed9751b4a632da3e5cd05d55dbef61b65bb8eec3652ea3647da97573645d55dbcf4fb3d65cccfd6dca5b3dea97daf665b3fda675db1f757b683d4ac65fb6ecd63dc838d3719d3eda96c9372db (by decide +kernel))))
    (s 24 (s 90 (k 6 9 0x4a760fedbf7afc1f5b7efbb6bebefdcf6dbd67c8f9732ae77da375ebef5d6dfadf60ff11a53665b6bea3ece3ad7f55da975736f3b (by decide +kernel))
    (k 8 14 0xf3d65cfba0baa5f7acdbb82ebee61ebd683dc775e7af5b6bc65b94db6f60feef9b7ac39f7695d61ea96e7b3be79da3edbbab7d82da97df7a7dd5bfbced7b6b9b4aea9676ebeed1baadd52dc06dcfad79f7ef3a0b6abb83ebb75f76d7d7dfb9ee1b6c3d7aca5d89cd79afb29b32dc1f5f739e86db6f60fec3d7ddbbe9eebbe79da3ed6faf3d61db5e55daf75e7afbd5bc9b9cf6ef94b6b9b41ea97d2b23634eac67afc4e6bcb7d58cf5f6bd29b32dc1f5df30f5f777bd44cf3b47db0f5f7ee7a1b6b7d79eb0edaf2aedf7af5f73cb7d79dadf5e7eefb5cde36c7b6fbd77ebee79dac75ebedbb4fec7679d07d5bfbd7de7f07d79fc76daf196e536dbd83fb6f5f76ef987b35f77cf3b47dbd7633afbf73dbbe5cdadf5dfb11f8ccfbb5eeab754b701b8feb9fde7416d576fbd7deb9ee1b72db (by decide +kernel)))
    (k 7 11 0x1ef46be83d26da97ddfa95b34fa2656e9c6e0fb1390fa699eb6d796fac5a6f23e52db9f573665bb6eb169bcc3d47dc367deb9fddf2e6cfb6dbd6dec76d633cf5ebed79ebac38af729b7deb0fe0facb9b76cfd79da3ecd3ac39af2aedebafbd91ce7b73ebbed736fbd7deb9ee1b63db (by decide +kernel))))))
    (s 60 (k 7 12 0x65ebee5eeac661e9c75eb68db47dab7563ee7d5edae6ddbafbf62ec06df7b05b55dbb75f7ee7a1b6d7d7aea37e0fab1b47dbef5cf436df7b05987eabb56eac7d7b2e6dafaf5d5ecf5d58dc1f58768fb7deb9e86db5f5576add58fb9f57b6b9bc6d8f6de7afb9973d757b2c67dec1e61da3ed5bab197b2e6d2ba93d7ddb176036d7d82daaedf7ae7a1b72db58ebd75af30e47dbcf56febdf5cdbb75f7ee7a1b685b (by decide +kernel))
    (s 51 (s 90 (k 4 6 0xf5d73cefa0badbd2fda867ddca74cbeb99afa8fb55cf3b (by decide +kernel))
    (s 150 (k 7 11 0x3cf63bad7a53665f7deb9e86dc1f5df3ee58eb0e79da3edebae79df2e6c67a5f96f2aed63b35a331c7df7af3a47b1f9cf69bb94eaae79fb9e5bda675ebec5b83eca7d1f2e677d926de7b1dd7afb5e61e95ee536a5d58cfbd61da3edebaef9cf2e6d6faf3f49ebeed576fbd73d0db30dba760ff07d5fcd79f76fbd91ce7b2fea37d372af56f6f3b94eb3f51f6b99df63db (by decide +kernel))
    (k 8 12 0x46eca632fbef61b6fbd47dae667eb9e55db0f5e7af5d6bd29b32dbef5cf436ddfafba0baf3b47db7756fef3f73cef97368dd5bcf3f6bea4fdf76abb18dba752ba71b7debce91ec7e73da6ecd7a7df79fb9e5bdbd758b729d79eae6d1f3bec936dbd74d07f91eb9ee0fb019df6e7d89ec8edbb2375372de82dbcee2fb5bf8fc93893f1fd49c5fb50cfbb30db6f5d341fe47ae7b83ec0677dc8f6b730f5af24ee3f3eed1fac3f46fa6e8fec7f60b6a5d80daaf6276b7b5beadf5736efb79dbd760f39e6debbeccba8dd52dc8f60b735d8ffc5e91d01b83cf3b83ec5eadf97f58735e49dc7e7ddbcf573f0d95744ef1b63db (by decide +kernel))))
    (s 96 (s 30 (k 6 10 0x34ec1f5f723ee23b6dd61eb5eb0dc16e53677d61cabb77ea97d736edd7dfc36e0fac3d9bcfbb47fc4760f3cf5afafbb82dca6cefac39576efd52fae6df7b0db96dc77513e7d8d3e9bd46daf63eeaaf5731a6d4b6b5b (by decide +kernel))
    (s 90 (k 7 9 0x1f74d3ebd8d3aa5b46ce7d77cfb957af3b52ea3600db9f5df3ee32eaae79d866c6f67dd34faf634ea96ddfae791b6a5d3ee97fca3f1dd38da36c03689d3ec69f3eeaf6deba65d34da96ddfaabd79da36c3364fb3ee9a7d7b29673ea36cd3abd94b3bf5e7236c3365bb (by decide +kernel))
    (s 150 (k 7 10 0x11dd86c57f52ea3ed4bab9b26ec1748b6abb76ebd7d7333f5b7296d4bad7b32dc77653a65b6dea3ed4bab9b7dea976037059576fbd86d93ee3bb29d32da3e5cca5d80fc1655dbef61b65bb1aea7f49b6a5f4acc3d5cd0d8fb6f5d5ccd7a0baf59db296ccb649b (by decide +kernel))
    (k 8 14 0x46ec1f5f74362bda9751f6b989baa5d22daaecfbab99eb2b75e7296daf196e3bafbd86dae647cc5d52cabb43ebb75eb6b9a0fb01a0b296daf196c9f71dd7dec36d7323e80ec1655dbd757335e62ea96ccb65bb86e95fdb7a8fb5cc4dd44e916d576b9d7ad41d89db5e32dc1f5f74362bfa3751f6b9913a8d957741d7acb994b35e32d8dece3b29f2bfa3751f6b98d3a4d88b2aee83af59732b75e7296daf196c57671d76ebefe1b6b991f3174d3aa5b55dd075e7b1394b6f597335e32d93ece3ad7d94f996df7b0db5ccdbd47dbcf5df2aecb7619b38eab7ca3a4dd82da96d2b30f51ff0d8fb67dda0fae67acd7a0baefd76da96ccb649b (by decide +kernel)))))
    (s 24 (k 8 13 0x79eb2e7dd1dd83ebce7adb5e8eebcf587657b94dc17633adbf83da9757b3eed1f701d7ac65f8ccdd9f7afbd73dcdf4fbeb7f79dc16d73713d6beae75af24edf768dd52d01b6bebefe0b6abb7deb9e86db0f5e7acb9f735f653665b7deb9e86dbbf5b7afbb82ebced1f67fd3dc7798735e55daf760baa5b5cdb0f5e7acb9f72c75ebed7a53665b7deb9e86db6f5f7eefa0fb01a0b3ced1f705d7dccfd89db0e6bcabb7debd7de73cf5f739ed6faf3f73cefb5cde36c7b6fbd65cc3d8ecf5d5bebcfe0ff1db6bc65b94dbcf5b741fe0faa5f6dfc06db7af3a0b68fb7debd7ddf3ef5cf6b9b52eb5f573ad79276fbb5eeab754b701b6bebefe0b6abb7dec8f5cf70db96db6f5ebedbd74dc77603ecff6dcefb91ebee73dadf60ff11a53e65f5cccfd47dc4f5af2aede76b5b (by decide +kernel))
    (s 90 (k 5 8 0x7aeb6f5f7701d67fbbee47afb9cf665d47cab957a8db67ecd6ccbaab96f6b9d47c95d88faaeddf6f3b (by decide +kernel))
    (k 8 13 0x82ea97d133b748beadf38dc174d3e95b34eab75af6b99bbafbf82ca5b32daf75df3169bc8fa0fae7a1b6e7d77cb9b3eda7f48b297d07a7792b669f44cabd4afab638dbbf573f0d8fb67dd34cf5f7aebee5bec16d4b6efd73cb9b8cebbe62cd7b32dcb6dd3b07f6bebeee47afb9cf6b7d79dbcf623f07a3bb01b77dba760febfd76eb5edf768dd52ce7b32eaae5bfbcee53a8fa23b1dd80daaed733bee5b661b52eb0e6eec767aeb5e94d996df7afbd73dc36de7a8fb3deb0e6bcabb79e9f75cf6ef9736c3d67ebce7aeb5e94d996e0fafba47ae7b86dbcf51f67bd61cd79576a5d73fbbe5cdcb6d87acfd79cf5d6bd29b32dbef5cf436de7a8fb3deb0e6bcabb7deb9fde73be5cde36c7b68dd58cf5f6bcf3d2bd29b77ebcfd1f6f3d5efb767ace7d79d05b5cdb5f5f7ee7a1b685b (by decide +kernel)))))))))
    (s 66 (s 183 (k 8 12 0x5feac646fbd7daf3cf5e7ac3f79ec17e0f3d6caf729b7decc7d4befbd4ffc1f5e76c3b7deb5ed1bb07f50eac682dbd6d1f707d7dcd7d73dc36df7ad797bb01b73fbd691ebceddf2e6d6fa8df7afc1f5ebac38af729b88ec1679fb5f5f770b9afac3a0f68fb83eb9e73ebb75af6fbb86db7756fed79e7eef97368bb6bec1f59fb05b7afa7f60faf3b61dbb75f7ed7b47dbef5aff05d7adc36e17ab78d3417debab1b79eaf6d73679b5eeba65eeb0e6bd0df6ecfbb6eebbed7bb11d6edbced4bac3a17ea5d61cd79f76edb6beb3e7deb6ed73ab3a47ab1b79dc4f61b3b6deb69db (by decide +kernel))
    (s 192 (k 7 14 0x101d7afb5e79ec4679ec4fde7b17b88cfbbc2eba683dc0676ebefddbaf5a476e79ebb59b85ec8f5eb6b1b83eb0f6273eee23761b83ec066eebcee27b079eb753b88ebefe0f4068fed07e27b01a6b6f5b9bda76d9fb07d98da97dd3addd7dda7fe0faf3b61dc1756bef3f6bdbcf63ff01d82d07ab3707d82cb1b7ada3ee33b599e72d75e7f25b79ebcf48f711f6edd1f5af4ef57be69f80db9fdcfad78bba87f91cb7b79dc16d4bab19eb6b9b83eaff5af3eed7bb01f7deb5edcf70db (by decide +kernel))
    (k 8 13 0x3cf5ebed796faf3f61e95ee53705d79fbcf60bed7f7ddbef5e741ee63ac3a1768fb89eb0e73eb5ee0faf5b86dadf5e7ed7d5eeaf74d3701b5bebcedcf6ddd77dae6d6fa8df7afb5e79ebcf587e57b94dcc754bf07d79fb0eddbad7b80ea3760f6a1d58d05b7ada3ee0fb07d6bcfbb6beb9ee1b6fbd6bcbdd80db9fdbbb019afb23a0b6f3b77cf5973655b79ebd7daf3cf60fec3d2bdca6e03b059b7b07b98eb0e85da3ee0fad7d7ddb5f5cf70db5beb5e79fbbe5cda2edafaf59f7abdf83ebced87f01d83cf3d67fc16deb6edd79ec16daf68fb5be977e0beb1a47b05f79faf6d73707d6bebeedafae7b86d9e6de7ac5a03b25b59eb0e52fb76e03ae7f74d0db43eb0e85ebce52dc375af6edb6beb3e83ebefdb76b9d59cfbd91cb1b79dc4f61b3b6deb69db (by decide +kernel))))
    (s 42 (k 7 11 0x79eb3e46fb0f52b6b1d6dec4e7ac8db73ebbe45e9be79da96d2baa5f7acf3d7dcd7b94d996d87afbf73cd7d7dfb5f56bee7b2bda3757b196e1b70bd6dec1ee17aefb95ec2e67fad7d6730e79dd0f53735e9dea96dafab1f52cc3b7dda3edafb35f77cb7a3ba59d8efc47d4b72bd89cc39e76add52fbb6e176a5d62ebb66bdbeeddbafb9afaf3b82daaed4bae7d80faf6e4bae7f91ebcee0b6b9b (by decide +kernel))
    (s 60 (k 6 12 0x24f50f2c7d9fa9bf46e976acf9a683eac6deb6fbd6bdbef60ba8db62c9598768fb6beb5f5f769bd6bce7b86db9f56bb0bf77dc4e76ea57d8b39f60b6c3b76ebefde7b05b6bdaaed5bb0597b1a7de7aef9bbef59636b9b (by decide +kernel))
    (s 69 (k 8 12 0xcbaef94be89f52ea3fe0bab9b28ea97ccb67db5ee95fd57a5db4ad92f653197d4baabb46dbcf51be8dd52e996e536fbd61ec1ed1f689d58ea86e1b683d32cb9b89ebefdd3aeda17755d6eca5f80da9760b6abbc3da3751baa5d32dca6ce3a9b98b436d4ba8fb79ebbe5cdbb7617ea5d80dbcf60b6abb2ddc17623237dcf3cf627476d1ba95a3baf59af196e5369fd58cc391f6d7d79ec1661db0f56f296d576e7d7ad0db7aebbe5cdcb6dd3b07f73d07d80cefb5eec1f65368f96faabb79dc1f5af39e7ddbbf6a7adbf83db9f48f27e52ea1ee472e75df6f3b83eb9e76eb5edf7787b74ec1fe47ae7b80ebbed4bb11f5bea97e036ddd83da374fbab7b82dbcee0fad79cf3eecb7745b (by decide +kernel))
    (s 51 (s 90 (k 5 7 0x87d67faf677eb6fdb7aefd6bdbcecbf713d77ebcee4b70bd94e996d572ded63aa1b (by decide +kernel))
    (s 30 (k 7 14 0x2f756335f56faa18af729b76eacf63b6a5d59fac67adb5e7deb0ed1f6f5d73d0db62ea37d87ed79576fbd91ebee73dbbe5cdaf75633d75e730f60b70bd82fd4ee0baf3a6f68fb52ec17d87efbd6bdc1f5eb729b50ec36d1bac3f6bcabb8eec075e76b7d52fa5682dae6f1b6a5d52e9f6d4ba89b5eea56e7ba39a6b4d74e37199375f6df7b2ff79d67b34eaf65eedf6d87acf9e759ec3b6d7d6dcbfd6bcfbb79cdbd77d97eddbb25b91ebcfe0beb9d79fc06d6f6b1d7debb6d43745b (by decide +kernel))
    (k 8 14 0x3cf5b7b07f79ec16ddbb059f768fb6bec1763b68dd7dfa3754b416deb729b58ea87e1b647d79ea0ed63a65b5cdc075bbafbb52ebced5768dd5bea96d633d75af2ff58768fb6bec1763b6a5d7adca6d43b0db4aeb5fd8729655daf75632e6c036dbd74d07f91eb9ee0faefb23ea7e5bea1eddf44f56fb37b91dbceddbabd8f7a65f55ca5b38ec664dd7db97ed9ee03ad78bf6edd50dbeee8b67bd52fa1f4cbe838fb711d44dc47537a69b4adab769baad94b6cfd4addf6e0fad7d7ddbbeb3da5752baadafb6bdd85eb3eecf61db79ea9e53ec1edf7abfb7debce6bdbbe2fdc4f5e7496d7baa59cfb1fd79dc16de7b01b55ec2ed6f6f5d5bebcfe0b6abd94d8df8ecedb79eac6d4372db (by decide +kernel))))
    (s 90 (k 6 11 0x11dd82fbef6036e7f74d07d82c87d67fade80dc77e274d7557b1df5bdb5ed733cee23aa5f79ec2f59f68fb2fec2f5af2965bdaaed733bed6facfa3bb07f6ddb6f60b6f5b (by decide +kernel))
    (s 30 (k 7 11 0xa5d58c8dd5eea56dafa65b94dba760bafbb77cb3d61cf3b47dbd75cf436d6fa9fd79cc3b62eb5ed57705d92ce7f6debd6d4baefb5cda975632f752bea5d32dca6e0fae9987b05f7ddb6f59f3bed67ac39e768fb44ea8686da5758b2df54b6c5d6bdaaee4baf5873aa5f82dae6f1b695d46cb1d52ca5d94d996df7ae7a1b6c3d7dfb6f5df6c3d79da3edf7af39af2b75f7af3a236a5b55dc1754bebd973745b (by decide +kernel))
    (k 8 12 0x8dd94f95fd63aa58cb6cfd6dca59dfb05d7adac6d1f665d8ccdd94bb05b5cdbb75e72976036e7d79d05b55da37653e57f67ebce6dd0d9ebaa5a53665b6dec1fddf4175f76fbd61fbced1f6f3d61fb5e9deade52daaeccbb199bb37754b416d73787b4aea3649ea1e52eb5e94d996df7ae7a1b6f5d6dfbce47daf74e3b05b5cdb9f5e7417de7b01b55da5751b32f5f73d75b76fbd6bfca6ccb6efd79d05d7dda3eddbafbf52ec06e87ab7a0b6abb7aebcf69be71a0b6b9b7deb9e86de1ee8b6a5d5eeb5f57f695b6bebcfdf732e52eb6edebaf3f8ecfbd6bdca6ccb6dbd83fba66deb0e7ddbbe59eb0e79da3edebae7a1b6efd89c9fd79cc3b56eb5ee77aefd88fa27d6f6a5b55dc0766baa5f82db9fdb7af5b52ebbed7372db (by decide +kernel)))))))))))))
    (s 84 (s 134 (k 4 8 0x2ff53f30fdf7ed79ebf07d74d99760fab5b7dfa3760b6e7b (by decide +kernel))
    (s 92 (k 7 12 0x27f493f11f8eecefd4bf01b8eec1fe93f0bd83fd06e2342f56f74fd9ddc16dcfe87d5bf977e3bf01f52fb9f54befbd24fc774e321fd0fa69b6ddad6e236efb7deb0fdb7297deb6d7d77c67d5bd3b9cf6d7d4bfb9e73e95641d9a6d87a91f73ea0edaf256d07b11f7deca7eb341ecdfa83a176a5f6beb0fd2b6bfd7deb9ee0fb63f95c6ff6ddc16cfb6edb (by decide +kernel))
    (s 85 (k 7 12 0x44ead7d8b35fd8735f63bac5b61c6bd6bfcc65bda96d6ba83f89c69d37c59a3b6a5f88fc4f50f3bfde76efd89ebced87297ddb70bb6beb6e5afb0f4d329662dc47d4baedf8cdbeed0fb1391bac59af677d44c4df3be976e3bee7da0f937623689f5adb6f5dfec5b52dc06d0fb139e7acf9cf296d3fafbf79ce7987705b (by decide +kernel))
    (k 8 13 0x2df62f42f563719d79ec06e6b6efd5fcf5f85fc5f597a99b7afd676b7ee9b83dab75e7f07d62ebced33701b8edbcf56bb2bf79fbee6bdb0eb7ea2e5aeadeeaf42f5f7ab5b73dc2f5e7ab5b62cefb52dc46d4bb11b23ae9facdbcf62f3cf5cf1764cdc7763f3a6e93705b6dec1fddbeb7d85fc7f677297617707b6dfbd6e0bb1ff61ec1ee0fb0b9eb6f3b6beb1688fc7f63bec3987ae7b82db5f54bb1df6dfadf6ebb5bdacdd268edc7e79dc1eddfaf396ff0bb83ebee8feadfde7705b7ad996e53717d52eba75eb2cee0f6dbf6debb66dea1f56bf1df67dbbee176edd41ea97d67edbb7dda9760feb1d95ea96e236c59b7417623477e0bab1b67da1f56ba87f67dacede768fb (by decide +kernel)))))
    (s 75 (s 119 (k 6 12 0x123d6bfbd68ffddf687f4d9b7f2bfb7eaafd7348ee5fab5f8fedd7d6f6f3b8edc07dafb2ff55ea9766ff1db55ead7de7ed7b5cd2bb55ed4f5afaa595771db5cd23b88dc775b7f5bd40ead7d0f681d5bdbcee0f6cfd5bd5390fabd9ebab7b5cdbef557713b (by decide +kernel))
    (k 8 11 0xabd46fbb67aed6fdebb37b82fb6eddba8dd62d2bb61fc4e40ebb7d73b19b65da475874675db72bda1d1df7cdd0f50f3176874a6edbb1df8bdc967adb6ee0f719d62ec167acc3b7aeb2e76ec67d8b30ee0f723d5cec67ddb6d7b46ec8f5afe8dd4fdb0ed23b29f61fba6e27b199db6bfb7ddb5f60ff19da1d1df94fc1f62f6dbb9dec5fe3f4d7ce3af9a5f247587f0dba1dcd752bab9f76faf624daaf673eedf86d3bb8cdbeedf7b01a87eb9d86d01f9adc8edcf6f9d55cd7f83ec468bc8fb88ec4e80eb0762776db4ddacf63fa9bb89ed4ee3bb3ba0ff29b55d2bd59ecdf537681b55d5fb6deca692d07f40ec1fe2f681d55d13bb6dadee47b01f9bc57d4cd05f8eebd760b701b8fdc7f57be9bf5bc81f5aeade55dc4ee6b6f3b (by decide +kernel)))
    (s 156 (s 30 (k 8 12 0x74ebce88ec4fdbb73bd80fb9fd1bab7a63b0bb85ebee5cfc66ddb73bd80fb9fe17b019e7785b52db0f5732f7d73abdf8ceb2f5af2e688dbb6ccb743d5bd11f6efc2f51b447ef3b19b76da96eab6f3d89fa7761b4764ddbe75cfa9f9f771dd8ffc4e79db0eddbad7b7deaf7603ef3b7cca5b9adb5f6fbb07f76dc1f5cfb01ba0dc96e27a5ff24cabf6bfc47e83b119aff01b79fa37557eabd5bdc47dafeefb62dadf617f61d86d07f7deb5ec5bf3bbb6ecefe3f43661eb0f57f68dd77fadee17729b46ea97e0fec3f59d07d8efa87e6fea1d83fca6d6f6f3b94eadfcdfb37b85fcdf62768dd85fc36d9f6f5b (by decide +kernel))
    (s 48 (k 8 15 0x91ec5e8eebd685dbcf56faefb89db3f5df42fe03b35f8ffc5eb0da3ede7ab1987adba0ff1db77ebce88dad760fb0b9eb6f9b85ebd763beefd7dd11b5aedf7df3687b58ebe6adec4e85d1db5aeb1662ea96e236f3b79ec47d6baf9b8bda975e7ac3b5ed996e27aefd7ccb5f8ede375f3edbd8edbd6d03737b52eb0e89e9efe6fb2bb6bdc775e72975db70bb52ebb7dafa95d98dcdf5cf296e236fbb61eb5e73ea96e172df61745edf3713d6bd01b55dc5f6f7aefabfb6dda7dadfe77743a3b707f67ea57d6fa7df40fb3f56f236d6b6fbd65ead6d4b6f5f85dbef587eedd6bdc46e53719d52fa0764b6a5d8cfbeed07b3bf8ed0bb76fcd75cfe81f80dad7503f0bd83fa96deb6b9b85eb3fd6bb3799ff0bf7cdbd7df3add9f7707d5afbefdcf70db (by decide +kernel))
    (s 21 (k 8 15 0x61eaf688ec2f623466ddb6c3d20fd67ddbac3a17ef9a3b70bd4efbb7d5b37648dbb75f74065cdc2f617a8db76fc7755b713d77fc4f5e76bdb79ebee89cddb2adb5f5dbf0ddacda77557476c8b735b77ebce7dec2e94ec1ed87e9fd8bfbefd03b07b5cdbb6e0fac3f89cddb4adc075cff35d9bec76d7b2f76036f3b83eb77e6fadda0ff1db7cdc1f5f7b1dd83dd0ee0fab7b83eade83eb9ee176dbd5cfac75cff0bb55ea7f5af2e6df7719b76da96e03b41f5cebb6d4bb6da7745f6636f9b92dc1f56f4a749baa5863a8db55db5ee23eabd6bfc06de7eabd6bfc0689eaf6ddf6c5b94ecde6dfd6f653edbd9bdbcee87ab7d79dc7ee4b41fec3ab9987aa197f4a6d73b57b61ec7fe53eb7b5bebee43fa7f5e730ee6f70bb9beadfde7f37d67dc4ed87b0bd67dc2f5f73e6e1b6f5b (by decide +kernel))
    (s 134 (k 5 8 0x41eade9bccff85fbd7d87af9f6ecfbb6bebefe0fafb9876e7b (by decide +kernel))
    (s 155 (k 6 9 0x3ef62faf9f5cebbf5f726ee23731b6de99758b42ee17b11f79dc76de7b11d7ddb5ee17af3f89dc4f5f32875b7f13a3b6dbd6dea87d6f687d89cb5f67dadf59f2fee176f5b (by decide +kernel))
    (k 8 14 0x3a754bb1df85fbee76db9f617f13d4dd0bf77dc4f6633eed87af3b88dcf766335f58741ee63b0bb8bcf9b79eb5fe0370bd53eb3fe276c3d6dcc3d6dc87b77ebcee0f6f5b8bebe7eb3aeff85dc4e89ea46dcfaa5b62ebefd87701d89ec46de7ec5d76cfbb6bdc4f5dfac39db42ee63b11f7ddc2f5f377db55dcaf68739f6176edf80ec4f6176efb6eeac68cea57ddb6fbb52ebb67adc1f5f736fdebe81d6dfaff617ebdb77de2edb7ab5f5eceff8cecefe872576176fb9db77db5cdbcf6b3f23a17ef3d5cd13b7afbcf5ebf1ff89d41f8febcf627735b80dd86ecbab7fafedb769f6b7f9ddac76876f3d73ed0ee3f6fbd7cd17b9deaff57fab7b5feb0eeb76bfdabd5bf8fdd5f587b07b5bd43b7afc2ee77b85f83fd3f6773eee23729b (by decide +kernel)))))))
    (s 165 (s 30 (s 122 (k 6 12 0x14fa8fa2fedbf77eadf6176cfb85eb3eaada47e0fb4dd82fc5fe0bb07b6ddc76db7b05f67d2bb53eb6fe6facfb80dbef5af6efd8beca67dec5fd8bb07b4edac751f6d7b50eb7685eca6e27b37a53206d6f6f3b (by decide +kernel))
    (k 8 15 0x17bb019dfb3dae34a76b3719a23ec3d5efbe6e9bac1a7bb29d8cdc46ddb67dd60fa37e333b7ddfa5ff73eceee03785b52dae75cfb0bf4edbb7d5b447573ebdb8ceb0fd732f7d2b70bd85ebe6d83b49f8efc06e17aef9cfaab96f6e7d8efa36e23711d76fc66d4b755b8cec5f5dbb0bb9bebcee3b6efd5bebcee276f9d4febeee27af3b61dbef5dbf0d9af735b88ebce5cebb6e0ff11da0d01b6becc67cdc96e0fb11f6bec06de7f11d77db16d87b07d61cdbf67d13d4acd7b74da7f573ec39b7ecfa93b43f5cfaae6bdbb6d67ab799feb7d89d37f83da3f4efaa5f5bfca7647ec5b55db5ede76fbd5ceceedaf2e7693b37b52faf68edbef5aff1d9e730edcf705b (by decide +kernel)))
    (s 48 (s 92 (k 6 8 0xdbd83eb6fe2fb13f83fb5eddb6cbd83fafe6bcfbb85ec1e76fc2f56ff25a93f05b92ea6fe6b4ef617701b73dbd74bbad79db6efb (by decide +kernel))
    (k 8 14 0x1f3af3d5afb7658dc074fbebdb61ea4637db775f3eddd58dc4f5872f6d276c3d5efbbf623af3b62db3f627ef3d61dba75af705b74ebd6d1b647d5bfd87633b11b6beb06d0f6b3d17cf3f95ec5f5f76d7b56c7fb77e9dede7ae7ae3eef8df6a5b79eb0fe0bad7b85ec76e0bb2fd79d0bb7adca6ddfb1dd8fdbcf6276dbd6eeadfde770bd59fbcfdb739ee03b61fa4cf3dacdbd6d6faf3f89dbe75f73ce61dcdede7ac3f85ebcfdeb705d79ec2ee3b729b40dc1f5f73d75f745ed9fb079ebef5d67fbbee176d7d8becd6d9fb0bb5aebbede7701d58cf3d8feba6e0b6efd52fb0e88dd86de7af3d77d0bba9dc675f7efbd7cd17b77ea1fe3bb37b8bd0bb94da3edcfaefd89dbcf627e91b79eb3e85ec2f6276efb73ca5b79eb0ee93b599d3f13f5bea3758b6f3b82fa97627f1d98bef3f80db5ed576f9d6bfb0f5bb3eedafac39cf70db (by decide +kernel)))
    (s 134 (k 4 7 0x89ea37e0bef59afec3d6ecfbb59ebefdaf35f5876e7b (by decide +kernel))
    (k 8 15 0x4475e73bf5cf3b6e17ee7d79d1df89cedd79cd7b83dcc75dbb19b7ddc775afef3f45ecee8efb5e73dc06e63adbd8edb0e8beb5edf3713d67ea1fe176dbd43fbce83dbcf5af45edeb717d79fbd7d87b59f83ecc6ddfaf394b711b85ed07e9b44680dc2f63ff11a2f23eec373bd73ebce8edc4e79eb0ede7b49d80d13b6bdbe7623af9a1771dd6bce9d6bfbce89dd27e3fb59b82ddf6e27af3d85db0f62739f5e735ee0b6f3d91fb5fe03761b55db5f63fb05b61ec46debafbf8bdbcf5ebaf3a3b70bb94dacf50feb3d6ddb9fe9fa91a0fa87b79dbcf617e9ba23f1da636b7d79fc1fe0faf3a2f6cfd48eaded07acff79dc2edeb6fbd6bdba75eb1ff66bf0bd67dc1f617eb7b79dc4ee6f6dbd85d05d65cd7a0f6bfd6bcfbb76fb6f5eb67fd5bd07f6dfcc7687efbb8eecc7c93e87f9dd0bb73dbb7633b31d88db6edf7ae7b80ec2eddf6b9b (by decide +kernel)))))
    (s 174 (s 48 (k 8 15 0x7ceb3fe17ec3d73dc4f63fab7b73cf3b8feaff6176f5d98d1ff85ecd754b711bb0da3ee03b01d8fdbcfdf736f63baf3b83dcc75eb46667ec0759fef3b77d1db85dbd766b3d757bb01b8edc975f3761dacd5fd89fb3f63f476e93705b32dc2f63fef5f79ed7f6173cfe0f71fd79cc1d85db9ee3b6fbd95eadfde7713b40dcdecbba6596bec59dfeb5d73d9275e7eb7f89dadf57f19fe27e91b6dec4f623b1db85fbbfd6f6cfa17b1fa77afbb73da96d9fafbd73db0ed1bae9f80d13f62ecd682fb1760367bd52d2ba47446de7713d9aebbe88dc667ddb5ed57707d76ec1683ed1edf7a9fb4fec2fde76c3b83ec4679fc675f77239af6b5d85ce9d79fc1febf42e82dc76e53719d7dfd37633ea5f4acedf83dcd75cfebdf80dbb7687b359f7743d8ffbee73dc16d736b5d7afc2fdafac3f83db775f775fd85d199cf70db (by decide +kernel))
    (k 8 13 0x26bb23f8eecafdb7a87f6bcabf91dc07ddf731d5cec77e3f6e7dafd29db0cdbb5bfceed97adb9dbae998772bb83dd7f63fb35b9bec77db7b1df9bec77e6b71fb80dcaf567b3bf94fadee4b57e5bebbee0f6d7db0d2bf77fcd688dbcee6baefa3feb9d5aeb5ed73b6bd98dd0ee6b446e87ac5a1b6e7d61cd7a63466df76f9d76d1fd95cf3b83ebcfd87f3bbb0ec47e23aeff79c9bb83ebb7df35875e76c3b98dcef507ab3a0fe87b82fa77687b37b5fea9750feabb88dbbed57b11f43ecdfd67ecfd8fdc16de769dd5beaafd4b6edb8edbcf5dfe87f61ea1e83daff51f48eb0daff687ac1a93691d98db3f57f47ee6f70d9eb70bb76eb3e55ecefe0beb9d83cedb6bdb5f5f76cfd8eec2fd5772fd5cdbbedafad7db0d9ef54b4d7d6bec59afeb79576b7d95fcdede7713b (by decide +kernel)))
    (s 119 (k 7 15 0x21f617abdb8eebd646db2f59fb0bb85eb9edf7296de7b0b97faf5b6bd29b6dec07e47e59dace9dfd076b7f85dd37603e77db1fa1e85fadf647711b52dadf52371df89cb7d88fa1f6276b5d7ddb5ed5774dd79eaaf617711b24ea97623eb7b5eda27617eb7f6dd0bd33fadfdb7296d6b6bfd89db0763bb49daccf9b5adc4f59febfb7ada06db7b0bd67fad6d8b3d759768fb7aec2fd57aada3bf01ba1fc7757bf01fa6d9675bb42fe0f6b9b (by decide +kernel))
    (s 121 (k 7 11 0x83d73cb3d7aea0ed6f705d88d2bfb6d359af68dd5bfc7f66b6f5d61d0bb8fecd7edbab3d85d9f7edbb0b9636b7b32dca6e3bb35d61db9fdbba9bf88fcdf6276b3d9bfc2ed9f71fd52fb0e3eca5d80eb76d676cfd7afa0ee3fb11913b0bb4ddaded0370bd62cc3f83fc476f3b1df9bfc2ed9f749d8efc464dd3598b35ed1f6c3d73fade88ead766b6a5d52ec06e27a7bf95d11b62d92749f2dedaf6abb (by decide +kernel))
    (k 7 11 0x253b37d94eadee87729d97de0f56fa91ba6dcc7583b4d9eb6f9b83d11d5aecd6e0bf35d5cd079db713f6bdc8f65f4df5f333eddbb1dd7adc5ee6faf5d41dbb75f323ed4faf9d47dcde7aea0ee876bdd47ed8fcbba6ff61dc16e57707b6ddb17587f4fd2fc91d61dc1ee17a9ff62ea4661dd1e61ec1ed7f711d97d199dbed7b7ddd6f63bf43f80fc5e5be93fd0fa7fb83db6fd6fab9f80fc8ece3a9b893ef9a1b48e5cea97e1b466df7665d5beae6d572af5db707d2dec7ee0b69bd5cebb6e6373ba176e7b (by decide +kernel))))))))))))
    (s 165 (s 132 (s 75 (s 121 (k 8 12 0xbdd73eaf7ebb6f5d82c85b82eaf764b707da9fca68edad6e27ad7d40dd87657f1791f72bd6bfaaed6babdd3efc16e2fb2bf83d1dba8da36e57a8fd97d96f66f6f9d56fcdf4ff65fd96fad7d1b6d7b5eecb63ffd7fcd7ad7f59d23b46eb5fdf74bedcf75fd9becbee2f735b8eed164feaf7d87f17b8eeab7cfbb2d96b6d7b47ecbfe47a8fd95dd16d6bb2bda9ecae41da3e2ddcded9f719b8bec4fd03ab9a0f6b5d39fc1fd3f6cf96f701d88d19dadfd17e6f58fe2f673d67f96fe2768fd39c81a9ba7df52d9274bf2de88dbe635eb3e2dfc5f663aabb22dcde5edcb6d5ba5fd95d13a6f33f523767d95c73b5edc96e2fab5f46fadf56b1f6deb6efb (by decide +kernel))
    (k 8 12 0xabd9eea17e1b4f765372bf80cf5b46ec4ee63b63d8eed3ee5b6dbf7ad2dd49d25d8ed23a1bb5ff96dd1edb7ef9b83dc07677b1dd86d43b8eeaf765ff01b8bdb6ee1baf9f67ed1f5f347ed2368dd3fcd7b5eecd680dc4ee1bb2ffa8ec9765350ee3f6f9f97ec7761bf43b5cea7f57bb2fb86dcd6e03723b73dc47523b01a03a8fb97dc4767be83d5edcd7633735d5eed4e88dcb6e57761d96fd9765beb1d2feade5edd16e534aed8baabd5edc06e2f669d37fa97cfba83d5adb6ed07ab5f55ecafd5b6f9b65daaf5f3f2dd8bdc4756ff29da7d1799f72bb88e9cfd9feadb94ebe66bdc4eddf69fd5ffb0e82cddd77cf9b97ecbf60f6dbb8fecd755bf21d80dc875af72fba1ec1edcf6fbb (by decide +kernel)))
    (s 39 (s 121 (s 155 (k 7 11 0x10faefd3bdd3f617a87b47dc7769ff0bf59db0766bb2bd7dc7fb4fdbbf58ba89fa3daaed6335ee57b2bd53dc1f4bfe93b59ec2ed67a9fb83ecae85cefb5bd997523297e3bf07d5edcd768bb35a3b68db83ec7653eaf6dcf6efd8cec763edace9ae96fe276d7d52ea7659dcbee3ba9d96fa4bfbbdc4e8eea2fdaf72bb23ea0fe5bb1d90fe9d96770bb5adcaf54fe9fd41da274cb673a0b6cfb (by decide +kernel))
    (s 148 (k 5 9 0x105d95fc4e5aeb3fe63ac5d8ed2bba7db5ed9fb75f8ece7b5bec8fdebf4ff8bdb9f51b31685d2fb62eb9e7dcefb (by decide +kernel))
    (s 176 (k 7 10 0x7cebd7e17abdf32fb9fddfb4df49ec46d3baad9f3673d5edad6e4b6efd77ed96e1745f56f3be5afc1fe9b6b7daffa3762fae7b77dad7ddfb1798b711b89ed7fe17aefb4eea3e83db9f64bf23a5f6efd6dfb0e5bd17b5edcb6e9fad7f92ec2e73db5f65f705b (by decide +kernel))
    (s 162 (k 8 13 0x48f69fb23f8bdc676f3b17fa7dcb6e27b67d8cfd7e83dceed1babda3b3d7647f1da9f72fb7aec1646edb6e9fab5f67ce9aafe7ddbadcb6e6bb49f6beb3e8cdc76e57711d98ce7daffd3e9adc1f5cf48edafb07a57713d7acc5f6dec66d6bb65f6dfb5e77dc675eb23f5af2d772739eddf735b6bed3fdb7aefb95dc5eeb76f5d62c81a33a8dd62dc76e9bacff9dfc5e8cfb9f66b725d77da96e0372fd8bd17d5edd576574d769bab1b8cdcc76332f6e2fb2f98b72db5beb9fd7baabbc4ebe688d2bd77fd66d6b725b89eb3f633705ba3db9f6bff4fa43b47b82ed1fe57711d7cd2df5aecaee2f73db (by decide +kernel))
    (k 7 9 0x42f69fee7a5bb5bd97dc5fe2fa89d46e9aee176b7b47ec5fd1fab5f96dc4f65f496dcf6efb80ecbfe47b8fda7d35f8bda375df2d7cd7ac5b97dd6ee2faeff62ec97e5f747b6bd9f75aff2bf89cd7d8cfbbe97dc9763b197df742f64bf17d85d1db5adb5f65f416efb6b9b (by decide +kernel))))))
    (s 119 (k 7 12 0x22fb2fd96fc7fe2f55648daaf65ff19d8bdc06d6faabf8ccf9d55ea0ed6b72bb58ec5fd0faabb67cf5d41ead6db76cbb73ea47603b2fb95cdbb7ddc9759ff43a8f21f5373a756fb43baada46d1bacfd9bdcdf56becff52dc7f65bf61d67ecdee4b6bdb80dc2ee63b35a4bb29b67ea0ee53abdf5accff56dd1f5f3eb7f88ec5e8bed16e5333ee576e7d94cf99af713b (by decide +kernel))
    (s 115 (k 8 13 0x48ec766dfc4e38eb0e8efd0fe3fedbf4eeaf65bcc397fed7d97dc374e3f43f8fdc8ee0faada2bb0d9af713b7cdd476abb45dc7fb0ea7d1dba1db6fdb7b17b8fed7766f729d9bcb3f59ea3ec976abd5ceb6fd1f74fd47ec7ee93b37b59da7ee4bb43fa7ecde59db0756747ed2370bba4ed0fe3fed7f89dc16e3fb3bd8ad0d97f70bd59dc7f4fbeb5f9dec7e5fdc2f567771ba3d29d46ec7ee3fb55b85eaff51b747b48dab6a7ecdfe0f4be6bdbeed7bb1da5fa8dba8e9fe5efc1f57baa5a4bf1fb92ec8ee3b743b8fed87e6f2f7e5bea5d8edaf76bbb37f8edc96e17723d91ed5ed83b4ffa1dc7766ff23a4b6fbd6beace91dcbee6b701b (by decide +kernel))
    (k 7 11 0x4df6abf0796fa8df91fc9764bb49a3b745f39ecee41ea7fd0f70db5adc1fdb772bdb0fcdf51bf13b9beb3fe17723d89ccff95ecb7d43b11d5add16d7bb1da1b6dbb83dba6e6fb01f58ebe667fc1ee57b17f46ec8fe57ab5b83db6edaf3d6d23a9f9b7f07f6bcfbb (by decide +kernel)))))
    (s 63 (s 138 (k 7 11 0x10bd3efb6f60f6f9a2fadbf41fc066bcf5b8fec1e6dfc1752b2b680d13b85ce7b5eebe65afa3f57bebdd55dc06cbba7d96be9fb53ecafe2f20ed5bb11f95ebe6d976add73fb3f5573e6e27747d67ead75b769fb52e9f68bccff56dc2eddf687d6dfafe83cd796ba9ff56cd79cf6fbb (by decide +kernel))
    (s 66 (k 8 13 0x20fb0dd83fb6ee0fb07d41db3f6036d79eb713d9beb3fe177079d3707d83eaf7e036dbf82eab680d13b80ec2edcf6ddd5efad65fccff6eeaf7e6fab5b5fd0bb92ea0f63372bd40cb996b6dbb6dead75f36cbb77dbe760fed7a5fadda0b39edf76b7d5efb1751b717d5beb5e95da0667eb5e47dad6e63b13f5bec96dcf68dd7acfbb95ecbe82dc1f51b2f7d7bac5b8becae6bea365ec81b6bea3ed6b72fd35fc2e92fb9edafb05ba9dadf543ab599f707d5bf8eee57eb5d59e8aee9333f56f20ee176d7d7ddcdedf7ac5f7deb3f56f2d6deb6dbd9efc16e536f3b (by decide +kernel))
    (s 57 (k 8 11 0x58762727f66fecff85dad75b7f07b8feb3e5afc1fdb7ef9b41ec2f5b7406daf3d6d3fadbf5fcd79f76dbd85cdbd85c59b82ec5f4f76fb9af707d85cfb93f70bd83d0bd92fc1e8fdc2f59f701b73dbe75cf1f755bed799f6fb997497603f25da4fc5f5076bdfa9ed5748fe83f9bdad6d9f70bb5eea7f63f71797bab5a2ff2bb6ddbbee6fb4dd92fcdf63b707f47d7fb3be89f6a7713f73fa3f657ad7b5bd07b47ec4f6573d6bcdc7756bef59af717bafdda760f2dfd13b2bf5aec5edaf74fb5aead766babdb8bdb6fd3fad7b77dad75dfeb7907f37f8eec965afc776a7f19b9bd07b35ed4fddf44ed9f6f3b (by decide +kernel))
    (s 42 (k 7 12 0x8dd6dfc4750f3cf55b296c8fa8bf7dccb8df66fd6bea1edafac391b729b5eec36ccb6add58fb0757f30e46db776afae7b52da3ed1ba65d46cdd94b6c3d5fc95b80eb9f5df166de72f6d036bdd77fa7f6032b673dae6d1fa9f9cfe9fd73fbe6d0faefb77eade89eb9ede76abb (by decide +kernel))
    (s 162 (k 6 9 0x4475d3ebfd6ecf9b83fc0762fea5d5ed07b6dfab760344edcf683d56cd7907abdf6ddb2e77da7f5f3f07d6dda7f5bb43673dbeedafaa5d80fa2edf74a64aec175eb236d7b206d67b05d58d9f7d87ac591b68fb56eb9f56f236d576f3b (by decide +kernel))
    (s 150 (k 7 13 0x6bebcfdcfb13f44ec0679da2ed9fa47f44d0bb7dcc3d65db5f5ebaf3b56d29b73ebbe79ca5d79fa7ea4da1f567aa5b83db9f63b71fd73fd4ed3faf3a53681b73ebcf61733edf7a8df6ecc3b6bebcfddf30758739eea7665d88cc1d82dd86dbbaad9dfb57b53d29b47db6f62fb079f36bdd73dc36d2baa59ebea5d83eaf6dafb05b82ebeedcf6bdd77dae6d4bb01f85fc4e73fadf627ae7b79dae7693acf9b7296ddf6abb (by decide +kernel))
    (k 8 14 0x163a93f56ea96e3bb29b46ebd75636c3d52dbbf5e711fd0739ea9db775f3f05ac368dd82ca595b4a6d1f705d6ec5dd5eda06df3adba4bb359cf70db77ea5763baa5b4fec16dcf6b9b73ebbf5736efd43dbcf4efa8f9cf6ef94b6abb61ea1e67eafe49db0f4df6add52daff5cf42fe6b3775df729b49eb0f51b6f5d58dbcf54b6f3d77cc3d73dd4ed8bb0591bef3d52dd86e3ba8dd82db7694da3ede7b05f6ed0bd92fb9eea7ee7d79d49a0f29763b737b7cebee82ebcee53681b73e99750f6add73ebbe79da96d576f5d77d07d6dfc4e7dce7b5cdc1f5f3ee7a1b75db (by decide +kernel))))))))
    (s 171 (s 138 (k 6 9 0x42f60f3e683ecaf55736edaf3d6dafafbb94ecd639ebe6df744e8bead67dcb5d4ddb6ed6bacfa8fa91907b43a9fe9fb5bdc2eddf6fbd91d29d89fbbee27b239376d7d89ec8ed6f71dd60fade48fa7e7deab6e176e7b (by decide +kernel))
    (s 66 (k 7 12 0x25fb0bf67fb3f53fac5f83db6edf3f07d48fa9f56fefba0f4aed4bacff80db5e7adc2f5f741e74dbef623ab7f89da4756ff0bb4febee6ddbbeddfb13f48ec0656d25f94d0bb77ec4fe4bb0bb77ec4ff17641b5fec4fe1757ee4babdf86ea46e47a9fb6dda375df41edcf717dadfd9695ed4ecdfae7f5cdb9f59f4deddfa73f6bea76e2fa73a7b6c5b85ea376476fba9bb3d99fb29b5adbd6e47b19f97fa0753f6d7f9beaf754fa81b95db3ee0b6f3b (by decide +kernel))
    (s 57 (k 8 13 0x89eb3f6176dbd83dcdf60f47f56ba9ff62fc1edb76f9b80ec1e83eb6edaf3d6d7fad79f76a7d37d4ff35eadf58367b927a8dd49fd6ea7dcaedaff2dd95cdba0f69fb4feb5fe47f1dd8cfc1ed9f6f3b59ec1f62f297603eb3f85da3edafa91a032fee6bab78d7f23f59ec2ed3f701d91fcdf6176cfb73dc5f59fa8db9bebcfde7b59b85ec5e9ada96db7acf907ab7f79db6f61727ed5b446e2fb2bd8fd8bb7cda9753bf0bf9afc2f53f446e57a9df7cdab692dbe75aff11d89ebced83b2df85dadee3fadbb62da776532df653236d6fb37a17ab5b52db5f5f36f5b7ceadfdcf3ee5bec2edbb717d8feb6edf71af65bb79b4ed13b6deb3e35ead7d8b2dee5bf01d92db6f4d7ac1f5bdb3e9adc2ed7b6efb (by decide +kernel))
    (s 162 (k 7 10 0x1ebadbd46fb167cdc1fe87adbd8bdbe76476bfd89db9ee57a9b9973e757fb17b73d13b77daf75afac3b6dd11d90ce7b7ddcd754b56e94c8dd58cb7a0be8dd7add3f6472f6d03695d82e9f6d5b3bf57b6b9b82ebbf58b68df73eab6d6fb13d77daf6d576f3b (by decide +kernel))
    (s 42 (k 7 13 0x223a87f52d0bda7f91e65c6fb7aec2f5e7687d37ce7b5eeb7677dca6dcfa9fd6ddaf74cb70db9aeb9fd7bef5963abda0b6efd6eda574fba8d9eb6dd9cfb1df6eca5b23ed3fe0bb358bb6bdb9bdadf5e7f05f73c83d6edca6d7bb0db40db9f62feef9b7b07b43eb3fddf30756739ee176c3d85ec7e9bdc367dda3ed9fad7a17b139cf6e7d7cdab757ba91b6bcefb73eb1765bed7b62ebbede76abb94ea9658d2dd4af9f66ed05b80ecb7d2ba918bb6ad97b6b9b (by decide +kernel))
    (s 150 (k 7 13 0x4bf63bb01b8fccfd85da374e3ee7d85daf75df729b6debce77d13d77ce7b58eade82faff5eb687d77e9dedbb683d2efadf5df53ed7b737b77ebd694da06d27b1f9f7ea5d73fb9f59f70bb67eb9e77d0bfa9db0f583417eabb2b95b446ec36f5d77d29b47dc4f5cfef995babdd48db5e77dadf5cf27f58bed7b5eebbede76abb56eaf67dca5d82db9fd6fb0bf5efbbed2baf5b5cdb6f64bb359cf70db (by decide +kernel))
    (s 186 (k 8 14 0x41762335f63337685ec97dcf707d85c8fba9db3f617e6fd79ec0685c93b37e9de52d996e0baf5a17b139cf71dd8ccf3b40dcded7fabdd73dbcf60b729b46ebe689eb9ed7ba91f6bcefb8eed67d273ced57729d89fb9fe0bb19d8edbcedeb2e6dcfb0db82ecf75cfb25b55dac757b417e0baf59df4975cf68fb77ed1f6175ded9f2aeea7735d6eec16e3b3bf5cf54ee0bb61b5cda9f5e7acfa036abd79fd6ee3f3bf56facfb56ea3f537476dcf70bb9bdc9755bebd91baf3f82dbd694db6f66bae7b86d896d1ba93f52c8dd8ecada53705d77eb76e4bae7b43e98fddfa77b9bdc17653681b82ec2f66f6dbd58eace85dd4ed1baf5f94da3ed1fae7f6eebe6d7ba91f52cefb97ebbe7cea7ede76abb92ea3fe17ee7f77d1dd82cf3b7acb9b6dea6f66b39ee1b60db (by decide +kernel))
    (k 7 13 0x21f4ef297d9fabf9276bdd8ecf3d7dd0ba9f6479971bee6bae7d85dc975bb3bee536d7d82fc175e7f19b6ece79eba83f83cf3d85eb9ee3b737b7cec175e7729b40dc1f6173ef5cfacff85dcdee4bac1d85fc16e0bb11bb0dbbf65368fb89eb9fdf32b757ba91b6bcefb9aec76acfa4e79daaed37ab79cfea5d8efc1679dbbe6eebd6d736f9d73d0db (by decide +kernel)))))))))
    (s 195 (s 15 (k 8 12 0x1b7b0ba0f41f5b73e6db7a83d80ccff85da3759ff07b7adb5f5f7707d60e9afd2727fdaf745d83fcdf563aadb9beaf6e6fb07d9bd1db46dc66e8fb37a0b6cfb79db0f56f517d7326f63fab7d89da36db7a95b82dc9760f436e8fa9fa3faf9a3b665d85fc97e036fbd79daf6e17b1ffaafa7e8ed019bb6e7b65eaaf57f3d6d7fb0bd5bdb6e62dc475f72df6176ddb3beb1754f2ded7f24755b3ce8beade41fc2ed9f71fda2eb3edb76bdb77dc1f5b733f60fe91d82fb6edaf3d6d9fb0bf83ce9b83eb5e7ddaff5b7afba63acf97f735b5efc2f57fef9d7ddb16d7faf5b67ec2f56f6ddb77dc4f54fe8793f1976fbf0bd92daf7d67a71f5bd0db77ec065efc4649ebe6dbb641b86ea7e80cdbb7deb7692d07b73dadf633efb883ae7b7cec5f65f48ed8b701d56ea86cc7ab797bee7b92dc1f59f48e7dcf5b5cecdf65f526db7416de7685b (by decide +kernel))
    (s 57 (k 7 11 0x107d67ec1fdb76cfd6dfc2e6dec1edd36dbd80eb3fe1768dd67fc1edeb6d7d7ddaaf54fab7b6bec4756beadb67dbee65c8dd55fca641fadfe17747d85faf756b47edb76efb7deaf75236d7a0335f5233a7e47b25ba4dc2f647a7b9732ce4ffc7edb7717d7cec8ed37b0bb8eda9f4df41edcf6c3d6bfa3fdafa93f85c9fb7ceb5fdb745f54be89a0faa7b85cb7b77dc77633edba77f07f91d53d73eaf7e6bab5b77dc4ed9f6f3b (by decide +kernel))
    (s 66 (k 8 16 0x46ebcf52b2f6dbb3775eb5864edc475b7b2fb79d29b6bed7f5b739ed73747d6dec7ee1b72bd82fc7f6473d7d1b691da3ebced7b69fd73fb76de7a8dd5ecc5b8ceb9e92dbe75bb735d7ccf5b73e98fd9f2f6b0da76d4fae7883ae7d77cdbb40dbbf54fee78cb729b7ce9af54f26f6bf50e8fdb9ee1b6f5d77cf39dfaa7f5fe9deddfa6fb73dae6f176dbd5bcd78bfebdd6eead6d97a9db6eeae6d6fb29b77db5f5cf2df567206db7afb9cff0db4fdb9f57f63bb97eb9f5e727edcfadd93bf01d79cd7a0f206d9f69fd5efb9fd6b497e9baf5b85eb76ddf753b83eb5e7dccbd67ec2eddf6d7d59e92e67dbcee6f6cbd77fc1e49eb0e6dcfbb67eb1683ec67dafab5b92da3756befb9eb7059e768fb (by decide +kernel))
    (s 42 (k 7 10 0xbdd37ebbf50f68dd5efc36d2bac3f85eaced7b4a6ccb68dd5fea56e3badd94b6ddd53e8ced9fabfa776b797b681b94ea9658ce7d7dd079e72f6dcfaa5f6ed05b5cdb6f5dfedbd83db6f5f768dd52cad943ac5b79da3edcfacfd85cf9b62ecd7617ebdb88ea0f6176ddb77dbbf5dfb47b91ed6e17dadf4d76b7d77fc2ede76abb (by decide +kernel))
    (s 162 (k 6 9 0x2b7af9f6deba6e0ff11d7ccd7d56ccfb65d19d6ddbbed4bb17a0f36fd5bb01a9ff0da276f9d91db9ed7bb05a8fa939f3707d6dda1f53f39edf768dd47ec77d4b725d56dcd751bf47d5bda7f5df6bdb46eaafd8b6f3b (by decide +kernel))
    (k 8 12 0x1b7a9fa0faef9b7afbb62ea3679da3ed7ba87f4ae8ee46d996d7bae7a332c754babdb82da06d9fae9f89eb9ee4bb25d95cddb77da975e76abb7deb9e9ae876cbf17754beb7b82ebd679d25b5cdbbf50fe6fa6bae7d85db775df729b83ecbe7cebee79d29b67eb5e9bda06d87acff97fbcfdf736f60f68fb5fec4fdcff25d5efb1685eb76ddf6e7d62eb5ed6f3ced57705d7afa5755b4bf5376ef96f39ed6fabdf3eea96de76b9b6deb9e86dd76ddfa87f37c47d77c71a23a8db94db9f59f2f75df6bfd67d37b97ea0f6236f3a53681b61ebefd87ac3d62dbcee23b05ac3717da9dbef5e73be94da3edf3adba87b359cf70db4aebd7d7fabdf77db776474bfe0f2de92ce7b5cdc4f5cff5bd67d13f5ee907d0731685dbbed4baad9dfabdb5beb5e62dbced5772db (by decide +kernel)))))))
    (s 138 (k 6 11 0x217adbd83dba7db7ad7d58fc1ee173d6df745f59f3ee7cec4ee57ab996befb95736ee2fab7a2fb7193f6ada176efb4feadfddf4d697ecbf52369faa7729a6baefa174dee23b2f963afb9b73becdfabfa17665b5becbf66b70db77ec2fd576e7b (by decide +kernel))
    (s 66 (k 8 13 0xe7d88cc3d79dbcf5afaf3f9edb16cf3b1997beb1d56dc96d63aa5987abf91b6f5b52ebe66edaff51beb197b2f76c36bdd7acddaa76c3d56ebd682cb1b5feb0e5edcdee4bae7d82da0f59faadb77ecbe79ddf6ebfadb99ff9db41eb76e53665b79ecf7d23b019e74075cfa59b48d25b5edb3f5af5265eeb6ee0b729d79eb3fe7b65df6bea87d3b6b5d53fa4756f6bf91b6f5b61eafe48fc0677ebee4fdb76d03687d6bcf3f6deb2e8cebcfdaf6efb6decdf64bef3b83da3edbbaeff92eb7682ce7b73eb9f56b496d27b05b79d9ef4bbedd903ea59633d6d736d7d7cfc1f5b76b7d48ea7e6ddc1e4fed7edcf70db (by decide +kernel))
    (s 42 (k 7 10 0xbdd4fcbfd37fb9f5df21ed1bb0db61eac65ed29b32dbd75bbabff4adc475bbb25b52dc1f5e73cf4bb6efd79d11b37ecefd6f3a6d7b681b5ee9bf467e91d5bd976ce32b67aebce92dae6df7adbf83fb6f59f3bed07afb9e768fb73ec475f36e9d9eeb16e17addb77da974bbac5b5ecad9e76abb (by decide +kernel))
    (k 8 13 0x43eaff4df735d85cddd77dca6e5fb1f9f3afb9e74a6e17ae7f6bcbfa6f681b7ceb0e79cf9d92fc46b0dcbf5e7f0baa76f3d77d29b47dbd75df44f65f4d7d6f3be73daf74fbaa5b79dae6d8bb07f6dfb9e86dc2f5cf42f58b37677dc7760b35f58b6f3b55dbbf50febfd37dd876232b694db6f5e747f5cf6bdd77dd376234a6d87ae7d5fdcded036dbd73d0db97ecd7e1739fdeb41f69b2f7ddf6b9b6bebcfd73aefb5ceb6fde741ed1f70bd73fc2f617addb85eb16ddf6a5d56cefd5bcbdb5beb5e62dbced5772db6deb5f563ef5b67eb6e74dc1fe53b119f3b11aa7717a27f19d6ddbbee0bb13dafdc8f66b713d77db9ee0bb11d7cdc1f5b772fd88ecd6ddf39edf76f5d46fc4751bf0594b6a5d4ffab6d1ba9fd77dae75572ded7b68fdaded1e55db16de7745b (by decide +kernel))))))))))
    (s 138 (s 150 (k 8 15 0xedd7acedd89dc5f507b4dd41fce6e93ac1f9cd1db9bdbd7d9ff0bb85ed369bfb3fe73ab9a3bf41d97fa5edb773bd89fb5fd973b6debadbf74dc1edf3aa5d52ebe6d07aedb65dadf52bac5957683d7cfad6db7743d9bd4dd94d6dac7556ddbb6dadbb55b5bec5f56f507df35beec7691b85dbd7daf2e7623f39dbeed9fe8369fd88fcded7fb63db7fadee8f70bb98dca756ff39da0fca667dc1eb7ed5f6736ada17713b77dcc760faabd54fc7ee3b6dbf94ec3691daaf66bf39f80fd275aff1d9d3f05b9dea4756f707b89dd07523eeda63eadd89dc1763b70bb73dc4761735f5eb45ee63b13a23b31f7acdbb65d35d9aea46dcfec3b61ebe7dcf35ee6f713d73fbd762f737da7ec5ee73ed7b94db5f62f2b760f39ee1b6cbd83fbb757f707d6bdd2753febda8fa87f6ddbbed736fbb (by decide +kernel))
    (s 96 (s 63 (k 7 12 0xabd4bfb6e95fbbfe57b05f80cdbf8bdbb74fb20647ca5f5ccdbf65d07b76eb3fdaf3e759feefb5beab75f371dd6bfc16e0339ee276a5d8efbd7e3badbb4feab66dcbf9df707d77ca5f2ceab689db9ee1769fd5febb6e77b319b76d7d61da975aff0b9cf6fbb (by decide +kernel))
    (s 75 (k 6 10 0x76ec4e91eb5e5bec7f6476aba276f9f91eb6e80dbbee73b13f89e9c6dafb39a27eefb89ec165bdb9ee27acba77b1d9b7707b77eb168ccfbb (by decide +kernel))
    (s 171 (k 6 9 0x89ecdf63bef5f67fc2ee3bb0bf82eba6ddb41edf3b31d6ddadf5ebf0bb5aeaae7cfa47617713b77dd07663ecb9dfebf9af3eedf7b13a47b35b89ec165bdc1f63bf13a176e7b (by decide +kernel))
    (s 183 (k 8 11 0x4775ebecff85fc2f63becff85ebb6d9fb1dd6ddba6e0f6bfd6bcfbb9cec4fe472de89ec1f63b70bb73dad75b7f4f9af42f617b43b98dc8f647b0bb7adaaf57fed79f3af9d94daae67dc4eddf6e9d6df9f75ebecff85da9763becff67ebb6e17acff82eb6edd3707b7aebe759f32ee63adbb98e9f75eb70bb53eb3fe276efb9cec4fe4741f627eefb91eadee47aa5a2742edcf6cbd77fafe73cc3d6bdbeec3f6dbd9bec77debecff85dc7759feed9b7b0bd67dba6e0f6bfd6bcfbb91ec4e5fec8e38dc1f6472dee77b37d83d1db89d0bb73d9f755b36fddb2df69f6e7d7dfd1f673247d3f42ee636f9d65fbb7673f0bb7adb5e43eb9fd7baada17e87d30cf9b67dc4eddf607b (by decide +kernel))
    (k 7 10 0x113d7cec7766fef5b67fc2ed6bb1df67fadf6173b6d9faa5d6ddba6e0f6f5d76d23d7cdb2fe63adbb9bebd7debb47d98da46e176f5d9cec2ee8fabfd94daae7cdc4eddf739d7cfc4fe73b13f91d35b89ec1689ec1ed6f713d94ecde8edc2edcf677d8bcb9d83db9e6bcfbb (by decide +kernel))))))
    (s 69 (s 204 (s 63 (k 6 10 0x2bfb1dd6ddcaf5df6d7d67fbb75976efd74cb5f82ce79b7707b82eae760feedb6bfbbe74ec1e73dc4ed9faefa87b37f7afb3fcb3ae7b8edae760feef93f6ada176dbd77cbf9af2ff5cf6fbb (by decide +kernel))
    (s 183 (s 3 (k 8 14 0x1d3af99f72df61739ed63b119f33bee17ae99f33ee5beb9ed63b119f33bec9f707d74fbe67dc9bd73dc475f33becb770bd67eba7d6fb0b9db707b7dc9fd5bfc776176e7b6bedaf64742e7adbb75736efb85eb6f61736f5d36bfd5cfc3676dc1edafafbb6beadfd4bb0bb73dcdf653a81b6dea3ee27af59576edd88cb9b77d8ded9fb0bf6dec2e74d0dd76dc1edafafbb85eb9ee03af5f41ecc6e2735e77d93ec4b6f9d73d01d7afc375af665b77eb9e9dca5f7acd798723eedba6bd73fa96deb206e17aeff5cda16e0baf9a27b0ba3b6dbd73cbdd8efd275eb737b40db3f5ebed798723edcfb13f7acd7a1b71dd89fb5fdafaf5b55dadf60fed79dbf11d76cefb5cd9e6dd3acfd85db3f5d335f573f0d9db707b82ec1e5bfc776176e7b73eb5e7ddac751fe8195742f5db2e6ddf661b (by decide +kernel))
    (s 39 (k 5 9 0x4df59ff0bf8eeb6fe1735f663b0db76dba683dc0760f2de8eec2edcf731d80ebd6daf3e76276efb83eb9e6bcfbb (by decide +kernel))
    (s 15 (k 7 12 0x33f617f0bd5cec3676dba683dadf54bb0bb73db9f5af3eee17b43a63f01d7adb5e55ec4eddf699d58e8ff5dbeb9b3edaf64feaae32cadb6debbe62daaf573256cf3705d56eca6df7b3b94bef59af30e47d9bf54bef59036eddb6fc675dbf31b6bebd6e1b74dd77fae6d0b6edd82e996d1f2e628ec1fdd3f07d76dc1f53fb05b4cec06dcf6f5d56ec2eddf6edd6dce79f7649b61ebd76536cfd6dc8fb94ebb7e1b6efd95ecbe76dae6d4ba95957637b7aec1f5db6d7d7dda3f55743673dbd75733becb76a9b (by decide +kernel))
    (k 8 14 0x217af99b7ae9b7dd11d7ccefb52e997e3ba81b55ce7b85ec2f573b0d9db6e9a0f6fb96faa5d85db9ed73a9ff41d31f41ec067adb5e55ec4eddf649b4cebd756bebd90370bd67ebbed1f713d7acd7a1b6c3d85fb5f6276abb97ebb7ddbaefb5cd9e6e17b0dd76fba683dc4f5ebb23b6dcadd85dbbedb7afbbafec8f56f713d77dc2e73d956e17b0bd5feae7e1b3b6dd341edf72df54bb0bb73dca7627a81b47d13d55dbb76232e6ddf625b56eb0f66f6f5d80fb5e40dc1f5f736f5df68fbb6ec1f5dbf31b6bebd6e1b711d77fae6d0b71dd52fb0e7aebee94dbbf59fedb91f6efd7ad2fd76dae6ddfb1399fae7a176abb94ebb7e1b6a9b (by decide +kernel)))))
    (k 6 9 0x8fecdf59ff0bb8eeb6fe1735f573f19d86dbb6e77acf9af3a6e0f705d83d13d4fcd796f687d8efc2edcf70bd89d2bd7ada0fd5b3d76036d79df731d6dfbbfd7f39e6bcfbb (by decide +kernel))))
    (s 186 (k 8 12 0x131d95ceff82eb9e6dfbbf597707b8feb5fdf3aefb83eaa7d7fab7b77ce7b89db7766fef5f67faff507eefb4fecdf63bf47d89da46dcf70bb9beb9f5af436d1f21f57fb07b6bcb9b7ddb6f5df39f60b36fd73acbb83dc175dbed7f77d01d6bcad9cf713b7ce92f5073d6d9febfd77da7f55b39ee17737d73eb5e86da3e6bebb7db72e6df767fb77eba75cf2af5f3eefb89db2f573aedf73d13b6dd07b7cebd667fbd76273bee27b1d9cf70bb98ea3f66f6d7d5cdc1f61b6fbbabdd7f5b7f31d65d2b9df6ddd9bfbd7df333fe0bae7b98ecdf507ef5b77dc2edf3b39f92d05d7ccd7b73ebbee276d7d8eebbe7aec7667dc2ed974775cfedbb73ec4ee0f729d58ea7e5ec8fb73eb5e86dc1f5af2e6df776fb (by decide +kernel))
    (s 63 (k 6 9 0x95ebbfddbacbf74ead7e0b39e6ddc1edf3ab7f6bfbbe7cec1e5beba6dcf713b83ebd760fecfb5cebbee63b3ba2739ee1773bd85cdb9afabf9cf6fbb (by decide +kernel))
    (s 3 (k 8 13 0x34ec2e76fb3f5d3707f7dce9d4dfade89ec2edcf681d47cab957ab9b77dc2f59fad79db6cfd74dc1fdf720751f18f50f2e6e27b0b9576efb52eaf640f99655ce7b1bdbe7507a6f90370bd7dcef91f6bdd5cd9ef4df177d7ba69b55daff5672e662c7dd5bd996d6fb05f74fb3f5db707f7dd23d4dcb789ba93a176e7b5cebb7df33becb7691b6bebe673cb7d7afb5e32d98f4df35f587146d1f6bdd80fa7e40dbbf5736d7d7cce79ebad78cb6bdd80fa7e6bc81b7aebee77c8fb77eae6c6f6f9d73cd7d5bebd6ccb6a5d47daf7603e9f9af206ddfab9b2dda16e17acfd5febb6dd341ee47b35f83eadee0fb0bb73dc2f5cfefbb40ea3e5cd31d85faaeddf661b85eb6f5afab9f86cedb67eba6e0f69bd83eadee27b0bb73dc2f5cfefbb6eea07d1f3d75576b1d85fc46a6ec4676dae6ddf679b (by decide +kernel))
    (s 15 (k 8 12 0x14ba81f5eeb3e47daf75736efd55d9af5132df54f64bd2ecb7d34d936ccb70bd74eb775db707b7dc9bd5bd0b9cf6edd7ccefb2ddc2f617aed9d341ee6bab7a27b0bb73db9f5af3eed03a8f9732e754b2aeddf649b7deb0f66f70d8cbedbd67c8fb77ea574fb3b6d736efd73ec4ed4bb0bb55dc3760feedf7ad07d4fec16e0339edb7ae79f774dd5cf9df5576efb24db6f61b41fddbef5a0fb35d80dc2f627416dcf6dbd73cfbb5ceaae77d96ed536cfd6bcedf67eba6e0ff23d89d0b9cf6e7d7dda0751f2e689ec2e55dbbed33aedd7ac7db58eaae32cadb5ecefd62db9f557ebdd5cda56cf362bb73eb7766f6e7d56ebe66bdc36ddfae794bed79873d647dc0753f35e40dbbf573685b (by decide +kernel))
    (k 8 13 0x85eb3fdb7ab9f86cedb67eba6e0fefbabfb3596f44f6176e7b40ea3e91ec2f6276abb6deadf6176b9b77dc2f5afaedb74d07f5becd64deafe85db9edcfafbb40ea3e89ec2e55dac75736efb6dec2e74cf99f72df66b42e73dd374fbea5f58d119f33bed6b6dbd85ced9d341fdf757f56f4d655ec2edcf6a5d9bc81f67ea3edebaf5d89daaee17ab9b77d896dbbaedf74d07f9aeaff6176e7b85ecd7d73aedb7ccefb6dea7e7dda46c33707d86ec1fddb6dbd7adaaf5dbb0db73dac753f3eee17a8ff43eae6cefaabb77daa6dcfb379cfaadd7ccd7b86dc4f5eb407d3f2975af681b83ebd67dccfd77da3edebaef973685b (by decide +kernel)))))))
    (s 60 (s 186 (k 8 13 0x35f5eb4c677ec4fe3b3d68eea3eea76efd89fc167ad0b9576d7d83fbd66bebeeddbb0ba233bed7370bd73fbee6becc677dac763b3d6e6f6cbd6dcd7a63ae7b86dbd75cf45fdebadb9df6f5d6dfb2e83db5f557af9f77dc375cf713b76ec465cfc5f6234dee0fb0db7dda5ee27b2fd7afb3fe176dbd5cfbb7e6facff74dc1ed7bb1df6dfcd76276add89fc7685db9edebadb9bbabda63f0bb9aec2fd57af9b89dbbee1bb3bd5cdc47663f37b7dddbedebab1f4aeaf640dc2f59fee79f7ac3b7aed4ed87ad79f3af5bb0da3ee27a83d7adb5e86db0f5eb2aed97b07f7ac69d58cfbb56ebb7d7b3bed7367fb (by decide +kernel))
    (s 63 (k 6 10 0x61ebefd7fa95f8eebd62efad6d7b206e27af59af436cd3ac3d6bc81b7aea4ed1f6c3d5aebd6d576dbd5febeedf7ad7b76fb6f5eb6d7d76faf64feb6eddf6b9b (by decide +kernel))
    (s 75 (k 6 8 0x1ebb139b7acba0f6dbd7aeb2ed6faaba873e7e276efb6dec0761b48ee2739ee6fb17ab7f35d98fd1ee2fa6bb76ec67e3f6fbb (by decide +kernel))
    (s 183 (k 8 15 0x7aec2fd9ff13d6bdbd760fecfd8bdb6ed7fad79f775fd89ecd6d6f4c76176e7b67ea07e87af9f55dc4fdb7ab1d67daae7adb5e76eb6ebec49f31e97ed6f2e6ddf6bfd76fb5f5636c399f39f563aadb77eaf6d8b166e0faedd6bdd0ee27b07f53db9f63beefd5cdb0e6ddb3f587ab18fb69bd77c95b4cebe662dbd6cefa9392bac3d5eda06dd3ae79df3d647dc4f5eb35e86dbd75af2aedb7ad79dbe63db3faaf4bf6b79df6b9b1eda0f563ecfd77c99b86e9c76232e6e0fab9d88db76d63af5b3edbb757feedd5cda56ddfadb98b743d92cefd88daf6ddfadbf67cd795b673b7deb9f5f3b3790333ee2769fd61dbef58735ee83af997faedb58cf5b5bebbfd73685b0fdbd7617ecff89eb5ee0fb179b76bfd6bcfbb31ea6e5bd13d8ed0bb73da0750faabb89fb5e55eaffd633d6dbbb0bd8bd23a0f59ee0fb118bf70bd5bdae6ddf607b (by decide +kernel))
    (k 6 9 0xe9d85fb3fdebb07f67ec5edb76edd89fb5ed7fad79f76fbd5bed3ee17a9fd88dcc6d73eabd67cdb9eb6cfd5eeadee276abd6bdbbedd3b119dfb07b88ecbea9c81b97ecd7ddf4dee17aabb86ce7b (by decide +kernel))))))
    (s 63 (k 6 9 0x1d3af5a17ecff67ec4fdaf707d8bd05f55cdbb7aebe76276db90faab99febfa176efb6debe760341e5beba6e27713d94ec76e176e7b65ec1fddf39e5ceb0e61ed0ee0f35eddba9997f6fbb (by decide +kernel))
    (k 8 13 0x117d7afc2fd9feedd89fb5ee0baab9b769fd6bc9fd5fdbeed6fabfd7adb5e40fc2f51f713d7acb7d43d0bb55dc5f5bb2f757f6ab9736efb53eb3e9afbbe83eadeea7b0bb77eade89ec06a9dca69bc65b97ea7e74ec1e5fdc36e17aabb73dc4f59745f5f345f5eb70bb67faaf627ed7b83ec17d5736ed7fad79f7747db3fa869dca1d9dd5fb7ded7e4ddb6f673b13b91d35b5bd31d8ed13a176e7b85ebee52fa0759feaba276fbd6bdbe7557aedb7adaaf53fb67b3be98fcbf6b79736efb89eb2e7aec2ed9ff13d6bdc1f60beab9b76f9d50fa075732fed9fab7a17eddb35ebe7d07ab7f85daaeddf6efd6bcedd5fdbeee6baefa6ff5fd89ecd6ddf2de94ec2ed036eddafd39d9adc2e86dc4f627b0bb55db9ec6f76fb (by decide +kernel)))))))
    (s 144 (s 121 (s 92 (k 6 9 0x5bec5fe47b379cff1dd88d5fa2f701dadd0b96fa93f85d5fb83da7ee17ae7f8eec467ad17b6deb5e6deb5eb7dc1ed1f717d8eec6760b6d7b82eaa673dcbee23ab7f6eeadfdeb6efb (by decide +kernel))
    (s 85 (k 6 10 0xffa939ebf13f46ed87653297e17713f96ea37cd7ef5b77dadfe2fb37f3beb77623eefb89db9ed4bab5a03f23d8cecbee0b6d7b (by decide +kernel))
    (s 71 (k 6 11 0x1cfb19d98d9af66f57683fc175b770bd73faced6badbd85cb3b43dc76e0fb05d3fea97e0f6b5b8beacedeb6b1d77e9f7e2faeff35d9874a31763fda96d6bed7b9bec17657705d6bda9766b417e5fee7b7dea97e2f6c3b (by decide +kernel))
    (s 78 (k 6 9 0xa5d46ec5e77cdbb50ec4fe0fa83f59ca5b58ecdfd07ab1f58ebbed1b41edeb6cfb7aec1fe032d7603f35b80ec4e77dbb76336d7b73e9afe33ad7b97ec07d4f6c3b (by decide +kernel))
    (k 8 11 0x1afab7d98ca5f8eeadfdeb6f5d6bd2bb1decafd0fa5bb89db3ed9faa5f67ebd6d53b199af72fb6beac760fef5b77db9f60bad7b89ed1fdebb13f9bdb3ed9fad7953417e174bed83ab79af3d677dca6d7bac396f27f5df44f59f787b6beade89fbef62f67fb6bea7fe27b0799f6efa0fa9ff83eb3eddf58ecf3717d5bec1ee63ad7abf717d5bec1ed3f75fd89d07f67da974f323756b2965bdbbee5b707d5bfc5f4df57ee2fb5fd83da7ee27af5d8ed23a0f6cfb76ea9677db06e2fb2b987ac1d82fb5ed3f6d7d41c5bfa9ec775eb20fdb7707b67dbd75df737b77ec4fd6fefbd9bccf98770bd89cb7f7decde67cc3b0fdbbf59f3bf627acfba8db3f59fa7fbb1d956dcfad79afa9fb67d13d77db06e53673b (by decide +kernel))))))
    (s 125 (k 6 10 0x4b767330fe0bb17d41dbd7d9741ed97aefb59ea9760bf0d9672e6d73b3bd97facee87b39a9badd8b341745f72fb61dc06dcf717d5eeae6d3fee7d80dafee5fac1d61fc16d83b35d5ada9682fc3673da7765ff17d9cfafeddb6d7b (by decide +kernel))
    (k 8 14 0x6bec2f5db6a7d80fc4e65ec8f647a9dfa8ccbb4eec8fea3b4393bf1db89db3ee83b2dd82d9bf50f27759f7178ffa8f99f58fd1bab7faadc16d0768fd59cb9a0bf01b9beb1756b4dfce3717d74db3f67371db6ddc1edeb69fd9cec4fe8bf13d9bda97e3bf07b8bec765cec7fe87b4f983b37b83fc76db76b9da1ec1fe3b70bb82da9766b4bf60bf1fb5eeb0754bebda3b74fd82fa9f4ff2f6e2f6b9d5ef9ef57b296e3f6dbba2ec77d9fb35ba1fce69bec77e0f713b97ec77e87f2fd8efcd6e3babd973743d86dc8ed37b07973f35d89dacf6aff6fd9afd0ed73b07b8edc2ee036e7b67ecafe47a83f7afc5f507ef5f65db9f623a9df67dc4ee0f723d73d35d7afb6ee03755d9aeaafe7327750feadb89db6f6c323ea3eadfd4beabb4eeae64fdcc6e176efb (by decide +kernel))))
    (s 75 (s 60 (k 7 14 0x1dbab996faef9336f5d79fac6d73aedf60ebe7cd32667ad9f6d03a8f8bfa638e3e35b8eea27d37116d83f1dd58dc17d63af5b46d98751bf13d5ccb7b3efb0f56fb0d957416c8b6b9d41d19d61fbcedcfac3d79dc76ccb6bdb5ceace7dec775f36b1b43ec4fd732f6ccbeadb34ebe75eb236c8bb1397b669d46d13d5ed9969bdb775db2f76c7ef3d9bdc4ed7fac39eb681b80ebce6bcf591f6e7d79cc3f5ecabb76ebb75036bd973695b83ebee61ec1f5b7701d83fb6fd336f5b77cc5b (by decide +kernel))
    (s 15 (k 8 13 0x2375db3b7693b37f8efd3765770d9eb6dbb76eb2fdd3b3790f4c75f3296d63b5bf86e9fed1bac5f53dbd6db7707ba1ec77e2f36fe3faadd59fc1ed73b0da03723b3feb5fd83ae9a3b67fd83dd3f59f47e80dc4edcf711d5bec5fdebedbb76ec5f5eb6cbb5becaf67333edebf13b77dce7507aa5f7acdbb82ec4667ebbe89dca6e57ab7d77fc4edf3b17b43eb6fcffa83f5bdc1ee27b29b6bebbe95fc1f5b7737b39dce766fecff95fa9f587e7bb8eeacf5eb6dbb40dc5f587ed79eb4afd4baf59b766b91f6d7d95cefd89daaede7713d61ebd68bdc5f63f6c3d4afb0f54b693d5eda06e27a9fd77d17b8fcefd6bc65b77ea06e6f713d73ec7ed87af5a2f6c3d77cbf9af196e2fac3f7ac83d89da06e536bdd65ea96e2fb1998768fb6eec47dcf27f633ad7b41cedba4e97e9dd05b5cdbd75bb2b757b39ee1b6fbb (by decide +kernel))
    (s 96 (k 7 12 0xedd67ec4ee83a91f76fcaf62fef9b91ec06ddf717d46eb5fe3b44fe0b713d80db9edcfad7d3feb9ee276efd5ccedf65dbb7677f43d8cd19d39da3e74ecdee3b6dbb83dbd757b3bf5db6d7d61dbbf60f36ee53ab9d3fdd0e77ce7b7ddb3f5f736e88ec6673eb3e77d13b94dc5f627a6fabf707d4fdc4f59f723d8bccfd5bd13b77da4f59f3ee8eeb6ee6f717d67ec4ee53673b8cedbfe6f41fe3beb7d83fc768bcf5b8bebefd8775fd67ce9d5bcefb89da06debaeff77ec4ed576f3b (by decide +kernel))
    (s 33 (k 8 15 0xf5d6dfcbf5b7f07b7dd07d6bcb7d41fb3ede768dd8bec4652dbbedebaefd7cdc5fde7aedf77ebd6e276f3d88dc8f59ff2f9cfb1fb82dca6d37acb9b7acba0ff13d77de2ee2fadbf73d1df67ebbe89dc5f5b7eef9eb63bb89ebee77ee2eddfafb877729b79ec4f5cf6efaa7683d67fbcfdf72df65fef5f6dfb2e83dc5f56f3bee6f681b95ebd7db7edbd7afc1edafabf9f772fd89ec7fea769bd6bc3bb73dc36dafabfd7ddbef6a747fdcf6b7d73cefb5cdb2f5afae7f73ec066bcc3b7ddcdf657ecff8ceb5edf7ac3b79da3ee23b11d91fc06ddff05d8ccd7f88ebbede76abb (by decide +kernel))
    (s 134 (k 5 6 0x7aeb6fdb7af5f83db6f5ebedd9f76bdd7dead7daf641d6dd01b80eb5f5f36fb95b6e7b (by decide +kernel))
    (s 92 (k 5 8 0x83eb5fdafb1da27f05fa7ec7e89fc06dcf6cbd89cefb82ed2760f2466bc839db701d82d119cf6fbb (by decide +kernel))
    (k 8 14 0x3bf60b48fd6faf3f77faf75672de73dc4ee0bafba3f6fbd73ec16d4baf9b77ecafcfbac39e76f5b8bdbd75e7af5f46da0f54b6b7f56eaceddbabfb8eeb6fd8b707b7aec4e4feb6fe0f707d6bcfbb6debbedafafb9afa9fb77ccf9e7737b79ebd7df3f17f76ebcf5eb713b41eb0f5bb3cee236e7d89fbef63f705b94db3f5cfef3d77dcae7cec47dafb05b91dc075cfb05b8fdab76c349688cf3a2f6b7d73cb19f3b85b82eba6de7adb9971ffcbf32f5671bed7f476e0f6cfd79f96fd973e75eb4bfe0fef3d7ad17b77cdbb77eb5e7ddcdeddfaedd7aec5ee333eedf32975873cfe2371dd89fbef63f6e7f67ecbe79dc16e53665b8eec67dafaefa576f3f61ec667ddb9f5f7f1fb8eebef5e730edf3afb9eb717b52eace79fa975eb36ee0f68fb88ebbfe47b2b9e76e7d82fcaf6cf47e7cdc5ee3bb019cff39d77dd7f5df3cee276abb (by decide +kernel))))))))
    (s 39 (s 121 (s 85 (k 6 10 0x1dfa89d3bc6b9273d76bf713f85ec2f5eb6f5d17d11d62fb1762f70bb89dbbed6f71dd77d11d77fc4edcf72fd97ec8fe0b717a2744f65fb138d776fba3cd7b (by decide +kernel))
    (s 148 (k 5 7 0x91ec17e234475afaf9b8bdbbf567b1d9eb4dee176ddd73fadf5cf53ee17a87f4ecb3f67dbd76172dfddf713b (by decide +kernel))
    (s 155 (k 7 11 0x8ced77633f0bf98da7f5cf4c7507eb399f677d59cb7baeec67d9fb2fb8bccfd59d0bb43dd67693417e6b4076336b3d85da46e3b717d5ad35d8efb3eedfb25a0ff0ba2f2dedeb693d5bfba7657e89db8fb7756b42fd0f67fd4edaced9f713ba4ecafe032376336f9d8bdc1750fecfa276d7b (by decide +kernel))
    (k 8 14 0x6bebd685d119ebb17b9aec1f5ebf17f6ddc77657b07f7ada37657f07f89db3edcfac3b80ec77df3afba2f701d89da97603efba336d7b85ec4e6beb0e8bdbd7e17b13a03713d61d11bb0da76e03ad7f62fc5f627f35b89eb3fdaf3bee2fb19b7ceb6f59fb7bb46ebe67afbbed4bb11b5bec1fdaf416e4776fd77cb7f83fc7760bf199af72bb77ec1fd1baeff35fadee0fad7b89dbd75f3ad7b61ebeee2f673b77ec9683fbd7dd3b07f89dc77633eef9b772bd83fc5eadfc77ddfa73d43d5bb92d07f8bcf5b21e9afe7b44ed6f72bd89cfb987681b6dec1f65771dd97dc475f345ed1f745b (by decide +kernel)))))
    (s 119 (k 7 14 0x233acba0feb7d92fbb764bf55b48fc2edf7b11f4eea4685da6edf7b0ba33ecbd7dcadf88dc065cdb6f5b7b2bd4ed23b83dd076efef9a2f76dd91ecde94d77b98edc7d57a8191be7d96ff29fbbdd56e47b5590776dd80dc2edeb6d7a57aada23efba174a759ff45d67fcaedeb713b (by decide +kernel))
    (s 115 (k 8 14 0x29fb43f5bd2590faf9d43fa3ee87f37da4d4fb97d1db5ced4750fb43b8edc1fe87b51a3bf05ba2edf7567ac39f3743fa8d1db80dc7ed5bb51d8edc1fe2f6dbfa2ea96a4ea7686cb3ba1ed17e2345e92eb5fe1b6f9b8eed0fe6b30f677436e03723ba4ec77d23b45f5feb5eddb707d8fc7fd67dd7760fae9a9371db82dc8f67359f517446e1bb6db8eec1683fd46dbbb41f91d1ff9beb3ee87711da7d35b80dc4ed73b47d8bc91b9aeacf54b6b9dbedc76edba99da4dc77e0b707d9bccfd35eacecfd9cecefac1d55c8fb5ceaced0f71fd67cbfa2771dd5fec4ee77701b85dd1f60bf05d60dad750fe7bb86ebb649cbd97f711d8fcb3b80ea67567713b8feb7745f713d8bc91b61db0f62feedd5ffc4edaf6fbb (by decide +kernel))
    (k 8 14 0x11dd76ccfd86d2bf7adcdf59ff23d8fdc7f5db713b5beb0f653b1ff5bd4dd8bdadf537f1dd5bfafed6bac188fec1d43da0ee6f6f5b67dc2ee0ba8dd5bcb5b48d45d82fd1756f2d6d4b6dbf91eb5fe47a73fa1ead751b755dbeed9fe2f476e1769dbaeec77e2f32e89d37b67db1756f31754ba83b47eb3f657eb7b46dc16cbfb37d3ecb7b59ca7d4ccc5b50dadf54fb37f5cc4bb8efa374ff33fd076b5b6ddbd6d9fadba27adb96f713d65cdbabf713d46ec8fdaf743ba1ea06d67b1df89fb2e50eb6ee33ab3f6bda76d07b05f8ceb2edaf2e6ddb705d9bfd168eea9fd1f3d6e6fa9d963ab39eb72bd46ea76ecbb17f9dd37b89db3ee47a9dd67fc4edaf6e9b83da7f573ecba0fec3d5cec1ed87a9ff8bdafee2fa9fd5cd13a333b6daf6fbb (by decide +kernel)))))
    (s 84 (s 63 (s 15 (k 7 14 0xa5d46cad88beadd34ea36c6b6a5d76ebd646d936cdfa53f22e97ee0fab79cf0e749b663b2cc7db56eb1680eb76cfbaf396fae7b82dc2f5bbaf3b7adcdedbbafbf85d0594bab39bb3d6e53713d88eba683dbee38ec06e0b4175eb6b7d6bcc3907af3f67eb9e77d0bb82ebeed4b6a5d58cf5b9bdc175bbaf5b94d996d63ac5d59ca5b47dc0753fa95a0b6e7f77cefd52fbd6d07a69f85ebee82c7db4acedb5cdbd74d3ae7f61cb794b6c59576fbd73d0db (by decide +kernel))
    (s 33 (k 6 10 0x1ebad7a63acf98773bd1efa0e80eb5ed4b6efd52fc47e0b35f54bedd9eb729b82ec4fc77ed7d32db9fe1b6efd5aec47e0b29673db9f4d3e959f7a959cfb05b3edbb6d736f3d67fb9e52fbcf59fed796368fb77ec5f5e76e7d7aebbee176abb (by decide +kernel))
    (k 8 16 0x5beb9fe27f05d8fdbef60b3d68bdbcf67721e89fbb75af6f596fab394b707b62eb7679eadf5cf705b61eb5f56f6f5b9bdc2f5f741659eb767adca6e23ae9a0ff11d7dd9c760368dd82dbd667ebcfde7aef9cf42edf732e9bdb17623f0594badd9eb729b32d99756bf059cff0db79ebd646fbd75636f3d6bcb5f62cb394b68fb62eb0fddfaf5b73eb175df6a5b55da97603f3bd4ad11d52dc16dcfef5a23aefb30e8d626c83d1ac69b7dec163eda5676dae6de7af5f52fba75eb4e754be699e771db52ec46d9fae7a0b711d82ca5d6ecf5b94dc174cb39fe1b70bd67fb1659ce7d3efac6d1f6efd4aea0f4fb6edb5cdbcf627ae7b7aec2fe273bed5768bb (by decide +kernel))))
    (s 171 (s 42 (k 7 15 0x1f756fa83b5be9ded63b07f59ccf9cfaa5b37dc475e7f059bbaf5b94dc4f623ae997faedb83dc475f76f3d89eb9ee03707d73ccfa0b6edd82cf5b5fea9fd9f47e67ecefe2747685dcdedebaefd7ad0bb82d29b39db3f5ebadbb85eb9ed1f6efd88fbcf5cf416ddfacf9cf42ed576e7d88fa9760f39fe0b69fd6bcedb5cda675f7f059cff0db (by decide +kernel))
    (s 69 (k 6 11 0xcfd23e9de5bdc1f59f3d661cefd73ca5b37dc475e7f0596fb0bf82cf5b94db9f53f39f4fbeb1b47dc475dfae7a177059576f5d88ebbed2ba7d9db6b9b37ec4fdcff0db (by decide +kernel))
    (s 15 (k 7 13 0x3beadf507705d4aeb775076f5b94da975b7ee796323ed13ac394beefd6bcc5b55dbd754bee7d82db5f5db6b9b73ec36cdfb0d9ebb29b32fa3e76eae6e0baa592b2aee0fb0ba3bf05a0bb29b86ca5d47dbb75736e7d86cefd85daaec876e9d7ad1df5bec16e5343652ea3ed4bab7f55dae61eda46db7b07f74fa7f5af3b6d4baa5d5cfd9ec67f01d74d47d85d07b9ddade73dbb75df6c3d52eb7682cb7b79daaf5871afd2baa7b5beb6fdaf47ee27ab7f77fc2edeb673b (by decide +kernel))
    (k 8 13 0x10dd82eca6ccbe8f9dbab9b85ec365bec16d576a5d32fa9751f6c3d85fc3682cabb5cc3db73e9df4df4367aebbe7aec1688cf3b94d996d9fab3d7afb6ee17b3bf73da3ed4bb4dd73fc16ddb2e6ddbae7a0be6fd5bfbced57661b49ea2641c83d94db1756736fe17ae7b58c8fb77ec47e27b1d9dfaf5b85d97760b6abb8cecc634fbbf5db446d736add73fc36c93705d74fc375bb25760fab794b705b73dbbe82eadfd873bf58b6f3b46eb0f573256de7a9f94b6edb79ec5fe17acb97f41edaf2df617eefb7ad9cecefa838df4368cebcfddf3d694d997d9fae791f6f5d52fc1676cb9b76eb9e82fb5f5e76abb3beadf507711d79fc166eea0fdeb729b52ebbf6237059afaedb5cdc176172aedcfb05f58c8fb6beade83eb7656ce7b86d926e0fb0ba3bf05a17b05a5370d94ba8fb61ec2fd57695d76fae6d23643b (by decide +kernel)))))
    (s 15 (s 183 (k 8 14 0x113d7ad1fd80db9f60b71fd8bcfbb67eb6e2ffa8692ca5d79cdb96f707b56ebcf58b701d6eda375e72df5cf705b6bec7fddf2fe7adcdee17aedd6ecfbb85ea9e7adc1694dc475d341fe23afbb73ede673e96ece3406d1bb05b82ebd6de7aad987ac5b80eb76e6bb1d9eb71fd53fade73eba667dc16e6f705d77ec8fe17addb7adca6ccb6dbd62fb9f513ea5f59dafe82eb767acb1b47dc8f5133d7d9fb05b79eb0fd2b677d85ea26dcfac3b52dbcf5df316d57693d4ad05f6eebeeddf1a74cb297deb673d3dc93d34db5f52b6a5d4aca5d44d9f6ddb6b9b7dec175cf70db (by decide +kernel))
    (s 195 (k 8 15 0x37eb3fde7e7dd67fc17dd36efa6bb5bd8fd1db82cf5b82ec2f60b48fe17addb7adca6debb1fd80db9f60b717d8fcfbb53ebcf62735e67dd6fe77b01b8bec8e8fdc1ed1bb05f74fc2f53fecf9e76d7d77dbbf63f2fe7adcded8bb0ba23afbb85ebd6de7b05b94d9cee3bb07d7adb6fdbbb07f62c7dd67fbd659dbcedebafbb47dc4f5dfb0bb7afb3f56f416de7ac3f4ad9cf4ef3bf5076e7d61da96ddfad798b6abb9dea97e03f1dd4fc95a0b6e7f77ca5d7adbbf683e699afa95b88e9a685ed06d4be95a0b1f6ddb6b9b7deab75cf70db (by decide +kernel))
    (k 7 12 0x20f5cfac38ef6e7d37dc17647add9eb729b7aec7f6036e7d82dc475f771fd77cbf9dfb77d8bdb3ee0f69fd8fcef97f4dedbbafbf85d0bd7adc1694d9ced9faf5d77cdbb62eace79da3eddfaa5f7afa97603f059cf741d41e9a6dafa95b5beb5f54b67db76dae6e23ac5d79fc4e80dbcf5cf416dcfa8dd5bfbd7d8b3bee176abb7deab75cf70db (by decide +kernel))))
    (s 183 (s 69 (k 6 10 0x31eb3f4df70bd7afc4673ec16e5371dd83fb5e79fa7e83eac6d1f6f3d89cefd3beb9ee176abb7aec475df669d4ac4dd3edbb6d73701d7dd059cff0db (by decide +kernel))
    (s 42 (k 6 9 0x187a77f59eafe3eeb3ecdf705d7ad29b61ec075f741673dc36d9fb07d7afb6ee6fb07a3becff83eb5ede768fb91ebd679eb9e82db9f5ebaefb85daaedcfaa5a0b35f52be7d9db6b9b (by decide +kernel))
    (k 8 14 0x20f6533d74d3ef3d7aca5b58c8fb7aec0682ce7d7aebbee176abb52ebb628cedd53c6b8d36b9b56eb9fe1b6e7d67eac75ebedbb52ebd683eb5ede768fb46ec37d07b29b67ea3eccb705d77ec06ddfaf3a176abb7aeadf5cf6ef92ba7d9db6b9b2ddc475dfee9a03a9fa0bedd9cf6efd41fa9753f6d79db71dd6bcb7f62cc39e7717d6debce83dadf617eefb79eb5edeb673b4cea368eec7f56fb0bb7ada96e57b07f79fb9e82da3754b2dfd872ae5ccedb48dbd7563b1da0f6fb8d3b01bbced2682dbd7527b6db1cfbcf54f6f3d95dba69bda974f7ea7a536e7d86db3f51baf5f6ddbd760fad7b79da3edebaa5f82ca5d3dfcae76dae6cf7b0bf34ec06dcfb05b55da9756329755b236ccb661b (by decide +kernel))))
    (s 207 (s 69 (k 6 8 0xbfd73fb0e7aebcf623705a53707d82ce7f86dbd75b7aefb34ea567dec163edd4e76dae6d9fb07f6bcf3f4fd07d58da3edafa939e7f139dfae7a176abb (by decide +kernel))
    (s 42 (k 6 8 0x3beb9f4df711d82cf5a536b7d83ec1673dc36e0ba7dd76da0f5afaedf44da96d736cfd7aebbe6ddc1f63becff8eec07e0f35ede768fb77eb9f56f446e1b39f59f416d6faeff79ce7a176abb (by decide +kernel))
    (s 33 (k 6 10 0xa5d3bfb9f4df711d82d23d6ecf5b94db9f61b6f5d77cefd5afc47d4b29760b6e7b77ec1e82ed4eddb6b9b67eb3f633b079af6f3b47dc075dff05d88cf3b7aebbfe176abb (by decide +kernel))
    (k 8 14 0xe7d46ec37d07b29b32dbd75df2d752b447d4b2df60b6e7b4ae9f6a9cedb5cdb3f5dfadbb59ec1fe0fad7b79da3ed27acf9dfaf38d76e7d7aebbee176abb94eb3f5ebadbb67eb5e79da3ed4baed94fa6b8d3651973711d80d059cfaf5d77dc2ed576add73fc36c93705d74fc1f5b7efb9f7ad7b76dae75dbeefb2cea97497406daf29753f6e7b6eea9756f6d7d62db0e79db6f617aefb41fac74b36b7d77fbcede7ad7b7ad9ced33af5d46db9f683e699eb296d9faf3f2eea97d1b39ee0b741d61eca6d2bab9b55cedb48dbd7623afbb58ec7683d9a76036b7dacfd2682dc7f53f3be5fd37b4de9efd4f4a6e0bae7f86db3f60faf5f6dda9759fed79e768fb52ec163ee9efe573b6d736edd73cef96faf3b55da9756316755b236ccb661b (by decide +kernel)))))
    (s 69 (k 6 8 0x30f59f447617af5b79ec16e53669d7afb5f52bebfd3edbb6d73707d82ce7f86dacf60fecff79fb5f53f707d58da3ede7b139ebb67d89dbbfe176abb (by decide +kernel))
    (s 42 (k 6 9 0x8dd5fc6ff61e9dee0baf5a536b7d7dec1673dc36e0faf5f6dfc1760f33fe0fad7b79da3ee0ba7dd76db9f5afa89f76da96d736efd77ea97e2370da0b3cf627aed9eb3bee176abb (by decide +kernel))
    (s 33 (k 6 10 0x1df60bae9f5fcef8df705d5bea97e473767adca6e0fae7f86dbd75df17756bf11f52ca5d82db9ed07a69f4ad11d52f9f6ddb6b9b67eac75af6f3f47dc176233cfe2f3bf6176abb (by decide +kernel))
    (k 8 14 0x94ea9754baedb49e9a6ca32e6debadbf67eb5e79da3ed4bb11f80d059cfb13d7acefb85daaed5bae7f86db9f51bb0df41eca6ccb6dbd67ec1f5af6f3b47dbd75df2d752b447d4b41673da574fb3b6d73713d49c6b99f3d75dff0bb55d96ee23aeff74d01d4fd05f6ece7b5beb0e62cf3b4aecaf49b227e3bab98fb66994b6edb83ea375df66bf79ea9ed6faeff85db5f63f6f5b39da675eba8db85ebd7d4b6cfd79fa375cf705b52eadfd872ae4aeae6ddb691b7aec475f771ddadfc7e83d9a760371fd58c7dd5bdc16d87af3f58ebd6dd34decf7aa7a536e7d86dbd75b7ecfd6bcf3b47dc0754bee7d82d9f74f7f2b9db6b9b76ebbe77eadfde76abb52eac65bea97d5b236ccb661b (by decide +kernel))))))))))
    (s 57 (s 63 (s 42 (k 7 12 0x3bf663ae7f8fdb3f60bedbf7cebcee2f6cfd77ced9aff35d88d01f73db9f56fed7aa7aef99f6f3b89dbbf57f30f62f3e75e76d7b8feb0fe1bb31b6ece7b7ddbcf56febdd5ccefb43eade9bfbd762f6cfb80ebb761b4c6de7ab79bb68fd4dccfb73dc2ed97b45f9bcedd8bfcee4cea76de7ae7a6f6f3d73cef90f713b88ebbfde72d7d9fee7d9bfadedb7ab3b52daff567206acced99fecfd59cb19b770dd6dfbce5bdbd6cf7aedf89fbee76eade79db5ee77ae7d31dbd753fad79db717b6bebb7dcf416d73707b (by decide +kernel))
    (s 78 (s 30 (k 6 11 0x41d5cc459f7a93f58cd7f44e9c661dac757b2e6ccb6ddd5ec95b79eb16ddfaf3d67d9474d7e658bb39ed4b6cfd3bca79af3cf59f41edd3b25a2f6f5b (by decide +kernel))
    (s 24 (k 6 12 0x83a7da1bab3d76db5ede7ad79876bdd6bebb6e3b6d7d76fae6ccbeb1d76ea26dafb55b20ec96df3b1df9ad916d7fab99dbebd92b6f3d62dc1f5df3bf5db33ede7a65f2ece7b52db5f48fe87d29d997d1ba4db38c5999faabf6bebeecbb6f5b (by decide +kernel))
    (k 8 13 0xf3d6bfbbe95fc675f7f1fb67ee4f5bb33e73dc4edebb0d9e7af9b88ebe686cd7d76dbd66bebd63bdc375eb136df7717b77ea1f66ff1799f71dd73dc2ed0fb13f6decdf63becfb7adbb762ff13f8bebeee2faf3b6bda4f53f3b7dcfaf59636b9b6deb075632ce67da96e0f641d5cc81d20fa075f3b1db9ad916d0fb1df7deb5ede7a63f61db5f5dbeb9b32db7757fb07d5cdbb6d7b256dafaf3f62dbbf60faf3f67da7f5f3af3b61ec06dcf6a5b67ec77cb3edbd67c83b80cf39e7b17d7ddb5edeb61fb79ecdf5f7701d73fbee8fdb3f5cf44edebb0d9e7af9b76ed37d673e67ddc5ed6baeff9bec5e67db3f5cf70bb58ea6643d13f79ea37e83e4bd2efbe6db7b37a3b6bfd76dbd6d9fab394b6dbd73cb9b8bebef5cf6cf9e735ee0f637b (by decide +kernel))))
    (s 15 (k 8 13 0x3075f73be95fb5f57fb379e7b5fb73dbef5eb3bee27701d73fc7edcfaefa27e59d41cdbb88ebd75afef9b79dbd7583a95b52cad9f7717b46ea1e89fbb756f3cfdaf68dd8bfc5f5f368dd58dbd6de7afb91badbb52dbd7563edbd52da3ee57afb9974dedafb0db4febb7df7ae7b6dcb9b83db0f60fadbb55e9df56f6e7b6debbeea7a9fa6fef3f4deb9ed7bb139df68dd55c99d6edbd6d9f70bb79ebbe95fbef63f6d7d79ecc7e3baddb9beb3edcf713b77ec4fdcfb05f7acdbb7aea5652cad9f76fbd52fc9755b35fdf36f3b8bdbbf4d3abdf32d1799f6cfd5bd99754bebdf5ccb79cf70bb46eb9f66f6c5d5bcb3a8bef3d5bface9bda96d9faf396fe8fd46cb1b7adadf68bef3f6bdb6f54bee7d4adae6e0f63db (by decide +kernel))
    (s 96 (s 36 (k 5 9 0x77533ef5f3ef9f757b645d56db0f5bbec3d67cf5b4ada6758b6f3d67fb6e41fc17d5736f5f769fd3eebcedcf6a5b (by decide +kernel))
    (s 24 (k 6 10 0x77ecdf5f76e7d73ebeee3f745d6dfa97df3b1d9eb6d79dbadbf73cb9b83da0f5b7ed7d7cfbcedf745ed9fad79f733f5df717d6bccf9e76d7d79d019cf713b5bebcfe3bb07f6ddbbe82eaae67dc4f57314f51f296dcf70bb (by decide +kernel))
    (k 8 14 0xbdd3efc4fdaf21f5af3e673d1db5cc81d52da075f32967adbcf66fafbb7dec7ee3bb79d22d45f6dfa96daf417573707b79ecd67aebbee3345ecd3af3da9dbcf5af476e4bb3b96f39ee276efd8bec5f48f68799f6f3d5bd9f7627e8fd52dc075736e7b85dbcf66fafbb73ebefe3f6efd8eeb9ee276dbd79ebcf51b75fb79ecd6e333ef5f33d677dc5ee6fb1799fecfd5bdbef4d739ee17713d6bcf596fadb94b705db0dc4f5eb4dee1b4175db2e6e0f613b79ec475df72bf77ecdf6bf39ee276f5d77cfbd89ce7b85dc2f5dfefba17a7b9cf71fb7aebbf5f36b9d7deb0edeb536d4babfd4ada3631d97757b077d1b1f6e3345edcfaf5d7cdba754f476e8becbd89cb7d7ada969bdc3682ebb65cdc1ec57661b (by decide +kernel))))
    (k 7 13 0x18bafb9df4afd4ba7b9cfee7d7ddc7ed5bac5a6f3cf56feb3a8befbd9bda96e6fb1fa3b4367adbcf5af6cbd73ea97d2b36ed73707b83e96677ec1f63bef5b41db6fdebad79f3ef3b76eb5fd6724f5afebfb4feb0edf7717b9beb3fd73b07f76fb5edf71bf66f41fdaf33e79db3f5df6b7d82fadf5e768dd4acd7b5eec06dcf713b61ec375ebab9b83fb6eddf2f7573aabb35ea974ef6b7b73dd4f53f4dfdf345f5e7ab1f5bd37b7adc0757bee7b89ebbed9f70bb (by decide +kernel))))))
    (s 171 (k 7 12 0xe9d7ad1396fa83d5bfcdee2f3d7d9ff0bb6bea0f53bf379ebf0bf67dbd751faf5f85db166ddc1ed23b17f5ffb5e7ddde7623eb7f37d23d83cd7f4fdc2f63341fd9f6f3b89ec4f5376bfd4fd23fa1dc37647f17a6b70dd89cb7b80ec5e4feae6e87b49d9bdc07d73ab3d9bdc1ee3b713a176e7b88ec1e85ec67e234065cdc1f5e7b17b79ed6762f5b6e176f5b6bd45d35f9c660eb7635fd07de7ef5b60eca75ebf29d3edc6679dc2ed6fed7a276efb (by decide +kernel))
    (s 27 (s 183 (s 15 (s 30 (k 7 10 0xb7d8bfbcf66fb0bb67dc4758bb0bb5bec2fdeb70bd5cdc4e77dc4f587afbb79cd7b8eecd7e0b3776cf6a5d9cfc467cdc4f54b3a679d3bb5eeb0e4aed9f57b641ba4d25b82ec7fe172dedcf6b9d6bc8fd59db2e5fcdbd58face5fccfb6dec366deae6d6f707b (by decide +kernel))
    (s 18 (k 7 11 0x16fb17f5ceb6fe3f6f3d7aecdfe176cfb76eb0f5f76f39af719d8bcb7d5cfc46d6fab7d7adc2ed9fb13b77dcd760b3776cf711d79cf9b89ea9674cf3a776c3d6eeb3e4efa565ec41ba4d25b85ec7fd6f6e7b52eac679cb3d5fce7b58ea3fdb76b1d5fcb399f6dbd86cb996f707b (by decide +kernel))
    (s 60 (k 7 12 0x3e756317f4bb236df3a9fd76db0f503e998fb2ff51b6f5b5ce9f7e0b635b58ea37e1bac3d76dbcf66b69db61ec2f60b6bdb22dac7563b0db61eac676dadf4fb6b9d58cf5d61c99b6edbcf563eadb67ec47dd33ce5ed996df3af5a23b079db6bff5ec69d5cda37587695b6deba7ddf41f5e76c5b (by decide +kernel))
    (k 8 13 0x1ebb37f46ec5fe0f6cff67ec5e8fea3e67d07b6ddbee88ea7e4dd13a17a83f80cf5b2feade5cdbbed67aa5f52e966cdfa8794be4bd4adc06d67aa5f5cc9fb73da3757b33fdebab7b8beb0ede76e7d67d13f61ebeee0facf9e76d7b80eb6e8ffb9fde73bf61b39f60b717b67eb5fe0bae7b79d13b8cec4e8fd179f76f5d5bfbbfd3fab3f8feadedcf717d26ea269bdb3ee176c5d59cbfa3faa796f745f62eace5fd37b82ec36d7341ed236f9d76ce7d5edc4f58742fe333e766b645b5eea376876bdd77dc476336cfd37c5ff50d55b6beb0e73eae6e4b701d8eebe6df3b43b7cec46de74d6ccb6c3d7ccddf5cebefe0f3b6e03af997b695b67ebbf5e7496dcfb3bb59eb0e7cda96d9fb0bd59dae661cbf9eb6dbd6bebced8b69db (by decide +kernel)))))
    (s 78 (k 6 10 0x8bec2fd9fef5d85fc5e89eaf667db2e67eafeddf717d7dfc5f6273cedaf701d79ce99bbb0da47b67b0edc075e73a69ddbb7617ef3a17b01b92dc8f63f45e7cdb9eddfaefd43d9be50ea3edb7ecb9af2fe7ced265aec5ed9f707b (by decide +kernel))
    (k 8 13 0xfbd73ec2edd3adbf5eeb6fe1739ed7bac5a6fb17d83da1ede771db59eb9fdcfabfb74ec77d5b40679ccfb89dad75973bfd7f2ff5dff07f8bccfb7adbd75b7efb96fb11f4febb6d7b3bed7bb0bd7dc9fb8ec95d80db9ed7371fd67eaf7e2f71fd73db0eddbb13f83ebeedf3aeff67c59d47dc5f53f6f3b6bdba759faf5b6dfcdf59ff0bb41ea4763fe5fb7aea3ed9735ea4ec8f62f6cfb83daff62fad7b7ddadf60ff07d89ccfb5bea3656cc59af6f3b31ea1e5be8fee17ab3f6bc9fb8fea6fcdf69bd59ec2ed9f68dd5efc0760f256d7f6e7b5eeb1688fc2f537695d48cedf5cdb3f57f44ed8bad7b8bea3768bef9a0f7139bbab7f85dbd6ddf631b (by decide +kernel))))
    (s 207 (s 15 (k 7 11 0xcfd76ccfd6ddbd762fecff85db2f51fadbb5beadf617586d9f707b83ec5fd7ff17d6bdbeee0fa9fd6bdd1f60f33ede76c3d5ffc1763ff13937705d8ffadee2fa9bd67fc4eedb75f927a6f97f33e9adadf567a6fb8ffb3e4fd0bb73dadf617a9bb85ec67e17b11b80cb9b95ebce76fab7623713b62eb5ee47b07f83ec5ed9fb13b48ebce5bfc2edeb6efb (by decide +kernel))
    (s 78 (k 6 9 0x117d8beb3ed6ba8df80eb16de7ed7b88ec2e6deae6e2fb0b9eb6add8bfb3fe276d79df75fd5ffc07537713d79d17d89d11b9adc4f5df6b3d43c9fa176e7b2fec2f50fecb9df6dbd47db9f57f6efd77ed86d9f707b (by decide +kernel))
    (k 8 13 0x67ebb762771fd5bfb3e85daff5af3eedf3b17d7ddc0667ea7f56f70bb77dc4f63b42f573e9fb88fb5f603496e0bafb9d36e7b89eb9e6beb9f5dff13b95d4fba3d23d7cd17b6bebbe9bdbcee3fad795bac590f3bf57f17f59f71dd82ced923713b62ebe658cf5ba1ea37e333165bcd7ba2dbbf57f4dedafb0db6deac65bcb9b83db3f62733f61771fd7aea3ed9735e91ebe68bd45f67dc1ed3fb17d5fdc5f5af6fbb4fec5fd3fad7ba3ec1e67dbcee17b0bd8ff9bee6bb0b99f6bdd80ea56d7f717d9beacfe1769fb73dc47617a9bb83ec2e5bfafe7adadf56faf3f94dadf5ebeabb89dbd758b35ee17b079dbea5d7adae6ddf631b (by decide +kernel))))
    (s 15 (k 7 10 0x35f60f39f68f6bfd8bfbcf5f735ecdfabf9cf693b47ec1f62febfb35daff5e7aefb53dc5f53fedbd52eb1626fa475136b7b77dc2eddfaf5d5bebceebf7379dfb4ffa3d23b9aeade82fc5ee2fab3d9bdc2ed67adb9dfb19a2f713d6bd17fb0dac75672fe9bdc1ed9f6cbd83fbbe7dcefd8cec77d9f6dbb5feba764b26eebf48f567f43b77ce7b59eb9fe53aefd9bdb3ee1771fb (by decide +kernel))
    (s 78 (k 6 9 0x293b17f5ffbd766ff17a17ecfb85ebd757b33ed7f2375976efb89ec5f5f7713d8bcf3b6bdc4761b4975f3b0db8fdbef60344ed1ba6bd77dc5ed33b67d9ddc7685db9ed4fae79af39f57f70bd8bfc8e56ebbed9f707b (by decide +kernel))
    (k 8 11 0x107d47fbef5aff0bd73da7ee27ae7f5eeb1649fbeed7f6b9d8cd47f80eaafe23b0796f66bb89ea9edb7a83d94cb996f70bb77dbbf5cfaefabf737a23aeff77ed7ee0bb47b91dbe75afaf5b8bdc5f50faefa6f70bb91ebbea2fbbf66f707b67dc1f627ad7b46ea3fe0fedbb85ebbee9bb59a2ff479f7743d77d45f80ec165cdaf75bb436dcf71fb6deb3f6176f9d80cb7d85dbbeddfb17d5fdb5e7ddc8f61750fdafb01a4b713d80fc4f63b711b86ebee74db9ed1fad7d4fdc2f56fef5a27ad7b77dd3f66f44fd9f6f3b6decde35ea4e77eb3ee3bb059db246e6f44ed97abfa17abfd77db3edeb717d73ccf99fab7ba2fc366bdb9f527eb196f2e6e0f679b (by decide +kernel))))))
    (s 15 (s 183 (k 8 13 0x67ebb674eb3f5eb6dbb9cec7fd6ff37d67dc2ed1bb23967af5f85db3fd9747f5eba8fb76ec77e47af5b67db6ee0f6a5d4fcbf987ad7b7ddadf60f44f66fe83d6dfc1ed9f717d7cc9ff67cd7b79dbef64723f57f44f4c7735b86e9a763b416c3bf51f6debe6e77236e47b13a03f1fd7dda6ee6bb1fd47ec1ecdfb13b98d05d0edd46e4b33f67770bb83eb6f61747ed6f6e7b83ec6688ea0ee17a9fb85ea6ee17b07a33e5fd5bd11b80cb9b53eb3fe0fabfb89dbef62735ee2fab9d91fc8f5f3707b89c7dd46e9f648dbce5bfc2edeb6efb (by decide +kernel))
    (k 8 12 0xfbd9bcef9aff079afb2bf77ec8ee8f723d77cd7f79ec1ed7faedd77dc5ed3faf39f7b079cf797b35daff62fe9fd7dd139af68dd8bfb9ed276e7d89ebbed23ac5f5bfc1ed4f717d6dec1ed3fedbd88ebb66eebd6c9be8996f6efb85dd7f5cfef5d77dc4760341691db9f5b7417e2f743d5febbedd3af3a3366fdadfa975bb596d6f6bfd58c8df58ed965bdd86cb7b13f65d05d6ddcdee0f6e7d83cf5d8bda6f5bbf05a6f70bb67daaf5b741f60b4c75f36c399fb0bb76ebe686d059cf691b67eb6fe0baf99cf71db6debe67dcefa27b1d9cf701b67ebbe56dacf5574ae62ec17e0344edaf71fb (by decide +kernel)))
    (s 78 (s 18 (k 6 9 0x3d750f45e85fb3fd7faf9d6ddbd762733eddf6c3d7dfb3f5f33cedaf701d8eebcedd33ef60359edd3af3a7770bda6ec06e4b71fd8bcf9b73db5f57f3b7de739e50ea3fdb770bd5afafe91cef99f707b (by decide +kernel))
    (k 8 14 0x10bd67fa7f5f333f6176efb77ec2f59f717b61ebefe2fb139e76d7b91ec77627b1da0370daa370dd80d3bb79ec0692dc7f62f3e6dcf6efdafce7dafc63b77ec5ede717f6472975df6cfb83dc2f59ff37f8fd19d88d1390fadba176efb8feb07603f0da4769bd77d13b67ec2edcf69fd46fc6667ec2edafaf59df717b6bebb7de739e47eb6ed6babfa473d75df6cfb83d96eddba71d6efa66d7b26f5cfeefd5fdbcf5f34d6c8b72bd79cedf58cbd90facff73d1db73eae6e1baf9d7dcedb6bd996d87ab99dbe79d80ed9ed9fb19b5eda56d9fb0bd4dce7b5ceaf677da96ddfad7d79db16d4fabfd67d37b6bccfd5cebbee2f6dbd8bc6f99f41edeb631b (by decide +kernel)))
    (s 96 (s 24 (k 6 8 0xdbd7aeb3fe176d7d47eb6ee47acfb83db5f5f76a7d5bf9bfd3f23759f6f3b83ebe751b50ee6b2de35ec1756771dd47dc2edcf6a5d5cccfd89db5ea0eb3f6176f99eb6efb (by decide +kernel))
    (s 48 (k 6 9 0x8febcf54f27e8bdbcf5e7b37f85db3edb7af5d67dc1ed4bb0bd67fc4eddbab9b5bec2fde7af9b7adbbed9fa6f9f3a59b9aea3f6176efa036efd79da974f7ab9b4fdb9ede7a8df62e8be82da575f36d7b (by decide +kernel))
    (s 36 (k 6 9 0x59f60fecff76ec5e83cdbb7dca5d76eae6e2720f6033d6ddf6dbd7ce966d2bab9f52c9fb3eea265afa5680db9ed07ab7f67ca5f67ebd6e2fafb9876f3b4cea575e7ac5b82dc1752bead9f36d7b (by decide +kernel))
    (k 8 13 0xafeb9fcd3ae7a27ee7d5bd0bb77db9f627ecfd77d0bb9bdc2f5dff01d82ce7b8fd9df51ba5fb26fb5f52768994f45ed9fabf94f1de49e97ed27aa78df68fa0f691fafeb9fe47a69d73d13b73eade85dbbedf7ae7d89dbbf617737b76ebe677fc07647eb39cf71fb77ea7f6176cf89be8dd44da4e77ea9ee2f6cfd89fb3f5eb6b7d6bdadf573707b3cdbcf5cf21f62769b8fba51f35ea06d4b701d73fae6d9fb05f52c81d7cdbd6d1bad7b85eb3fe3f35e89ec2e77dbb7617ea7d89dc7f45f18e82db9ec7fa9f8bf1de26fa4e44ca7a2f6dbd73d5ff37ec5edb7a63a0b6f39b7b45f65ecded9f707b48da7f62feb7d83dbcf6173d760f6cfb67ebd7e17b13b5ccefb43ea1f627717d25cc3b4fec765aec06d736e7b7dec4e8cecde79db5ecf362bb (by decide +kernel)))))
    (s 24 (k 7 10 0x11fd67cdbf5bea1f5ebf37f67dc2ed9facb8dfacff7aea3edb7707b5fec5f58735edf769fd83c9fd6bda0f62733ede7691d82cb1d82fa36ccbaddb22ec97cfbaf999f416ccb2f6d73b0bd67faf6d2b68fd23c8d8dfb01f4ddc7f56f6a5b73da7f657447e17a9bb5fec4edaf41f5bbb0bb5bfafe7adaf752b227623f0194b6f59736efb (by decide +kernel))
    (s 48 (k 6 9 0x36f5cf3ce67ea1e89d8ff5cfaef8c76cf9376dbd74eb3edeb6f5d6dfbee2feade77da7f52bb01b73dae6d2babd93fec3b82ebb689fc1f5f76c5d58d199e76d7b (by decide +kernel))
    (s 18 (k 7 10 0x23fadbd5bfa7e8bdadf623eb9f7ad139df713d7cebcedaf6ddd44c8fd44fb7613da274cbf1dd5adc8edbbabd9676e7b7aec5fe33a9b9df44edcfb1797bab1f79e8e6e6f70bb67dadf66fee7d58d37a27699d58cdb99f3d6d27af39af693d58cb7973707b (by decide +kernel))
    (k 8 11 0x33f66ff1f9e7ab7f6bcd7d4fdc2f59f717b4feba760bf1db6bd25d80da3f5e76e7b88eae7e2fb0b9eb6d799fa69f73d0ba276efb56eb1662ecded9fb13b6de97756becfb7ada4f56f35ed6fab9b83dc7f56fa9fa2f6f3d26ecdfe176cfb4feb3e79fb5ee23a69da9da7e8bebe6d9fb0bb77db774a31af5f3edd84f6bfd49ca78f76ddd5ecb3b88eb3edcf6c5d67ecde89db6f59f3d6e1ba8f9af6dbd58cb7973707b15db9f5e733f5cf33f5df21ee27659d67ea0ed5b26eddfabfa3baf399f6f5b7aeb6fdf73ef53ff019cf6ddd76cbd9df6b9b4feb0eddbb13f83ebeed2baad98b3cedaf649b (by decide +kernel)))))))))))
    (s 48 (s 63 (s 42 (k 7 13 0x6de8e746722e43fa9748fe3bd2fda36d87ab3d52d9bed7ba8df86da8750fef9d46da9694d996debac391beddd61fb5e83ec77de711fdf73d6d636cfd79fbbe23fbee5aeb0e73da96d1f6b5d5ecb5d5ed13b8eeaf7d376f3d5efb0ed0fab5f79ea56deb689d4ac9ff5eeb9f5876b3a036fbd6eeaced87a8fb79da96d03713d79eb0edcfaef9e7ea5b55dd2760fa9fb82fa9760f406dcfeef963af5b83ea0e83eb5eddb6b9b (by decide +kernel))
    (s 60 (k 6 10 0xf5d6bcbdd5eea4ed0fab1f5ed0db32dac75ebad79276fbd6bfbd646da3ed6bac3d79daf75cf71df61ebcfe033d6d036bdd62cc3f55da7f5af41fe0bf019cfef59df4974e341fe0fb19b4aecc6ddb6b9b (by decide +kernel))
    (s 96 (k 7 15 0x1de9bf623a7df46dcc759fe95f17cf3f56cd794b6dbd86da374fbeadd52dca6ccb659d61ea7ecd3ac3f35ebee3bca5b43cf3b40da075cfaad94b6dbd61cd791b68fb89ec075dfaadb77ebced4b701d79ce7f61daaeddfb1dd52e97752b705b73d9f75db6b9b (by decide +kernel))
    (k 8 17 0xbdd6dcd7d73dc4f56f3e75af6f3f3eeb9fdeb44fd0f30e37e86ee17677d61fb5e7ddb0f5976d7d7ad0db41ec7750feb7d7adb0e52cf3b35ebee6bdca6ccb70bd5ffb3fd9fad7b49cd7d3eea367adac6d2bac3b77ec2fde7acff77c47b7dcb5d61ce7b52da3ee0badbf89ec1fdaf6edf83eb5fddbefbb7dec1e76fb5f63b527e0b669d80db9ec67abdd2fdbbed736efd89fb0e5cce7d80ebe677da96d5767dd73e8eedeba7df58f94754b68fb65eaff5af707f76fb5f5f76ef9736ddd23eb77d37a6fb26da3652fa06d8bae7d77ca5b55d9274f7a8788317fd0fa53b83ebe62ffb0f54b647b1cdb9f50fa8d9af647f43e94ec67633d23c6fb5ceaf617ebcfe0bad7b52d946ccb68bb (by decide +kernel)))))
    (s 27 (s 24 (k 7 11 0x2feafe41e9bfdb7b01f2debced0721ed7fa6f91be87a1b68dd79fa575af695d41dca6ccb6f5d6dfc1fd9faf5f85daff5af3eed9faad98b3becd3a6f94bf0bd7adb3fe0fab5f62cd7b61cf3b47db6f5ebe83d7dea7edf7ad7b76d9bf53f0cfe17b25b82eadedcf6bdd6bebb6ddf6b9b89ec2e85eb9edf3b019df6efd89fbbf54b6c3a47b019f335ede76abb (by decide +kernel))
    (s 60 (k 7 11 0x4debd67ceb5ed63abda23f0d90fe65b85eb6e79fa6e67ebcf5636f5b79eb5ed3fa9598768fb88ea0f623a65b5adaf643fa57537695d5ecc3b40dc4f5cfac3b80ec4fdf3af3b6bdaaee0bb35d80db9fddf2575872c67ad9c75afb25b83ec66dafb07f92fcc6ddb6b9b (by decide +kernel))
    (s 42 (s 183 (k 7 12 0x39f57b27e73eafe37f94f507167cef21ed1babda1b687d43e966cf7a8df1dda9752b729b32dc5f57b3d758747752bac3b9cdb0f6236f9b5aeac67afc96e17ae7f73eafecdfae7d3ddb3ee77707d82cc3d88dc475ebb0bba9dc176174a6d6f681b7aeb6fe0ff07d67fbd7e176dbd77db6f617ac3b7ddacf4df0ee4fea0ecd73ced1f6ddd91cf3d8bcf9b79eb9e82dbbf5e73bf50fee7b85daaeddbab197b1475dfa7bb2fdc2f5cff25b7aebd75cf416d6f6b9b (by decide +kernel))
    (s 207 (k 7 13 0x17ba9f91ba87d41ea37d0f166d1ba95b3de8eee536e7d5fc6ff73ebbe43dcdeccb713d77fc2f6bf39ee3ba839e771fd6ddbbf60fa2fb73ed1eddfaa7b8fd8bb17eace5feb3e7ad8eee0faa597b27f5676c397f4ded03663d21ea7fdcfa6fb19dbbf4dfe3bd3dd97edcfb05f5bdbd7617b8b9db725b5cdb6f5ebb0bb6dec1fdaf3eedb7acf9df6b3d95d07f6bcf3b47db9f60beefd88fbe6dafa2ffa3c6b9e7713d77fbce5feb9ee176abb (by decide +kernel))
    (k 8 14 0x17ba9f99fabf8dfecfd43da3757b436d0fa87d46c59b28e8eed1ba95b94d996cdfacff5fec1f59f711d82cb7b89dbcf4dfa9f9b771db6debce5bf9ef59f6959e7ab1b7adb9f5e73ee6dcc3b40dbbf5ebadbf83db0f5f76a1d41cfbf6dccfd37fa0e25db0f4d76f3b47dc0754ba6fd83dc16dcfeb1d82cf5b2febefe0b0bf63f41ee4bb53f85dbb6d73717d7cfb9f60b66bd62ec17c5f6f3b79eae76273bee176abb5eea7e41e96751b66ff67ea1ed7bb0db6bea3750f166c7723752b729b32dc2f5cfeb799f33f60bb0b96f6b5f58cf5b5bea7e6df9bf53f39ee3b6efd5bfafe89daff53f30ed036dbd83fb3f5ebf0bb77cb1d6dcc39f768fb73ec17d07a2fa8f35f45fe6bb79db0f62742ed57701d83ec16dcfe71d85cedb4aebd6d73757b (by decide +kernel))))
    (s 171 (k 6 10 0x11ba6ff4aec5f5df236e536dbd73ce7d6bdc36ddfabd963af5f67da7f4c726e59dbcf63bf05d85cf5b89cb7b4feb0ed036f5d6bebb6d3fabf9cf6f5d6bebb6ddf6b9b37ebd7e17ec3d7ddbbe47dbbf5e73bf6176abb (by decide +kernel))
    (k 8 13 0xbfd37fa57477af3f56d1d907236e536bdd3efa265fea7e1ddb9f57f237ccb70db52ebbf5eb6bda27af5a0fb13f5edac667db3f59fa63b4dcb3b83eb6fe2faf3b77ec4ee5facf9df4a6ddfaefd89dd4ed6f69fd67cc3b40dbd760fafbd6bdbb6e9bb35fa1ce7b7aec2f60f3b6ddf6b9b49eb0e7dfc1f59fec5d6bdb0e79da3ee0bb119e7eefd8bdbbf57f42ed576bfd37fa57507b17f5be8eed1b729b44ea7f57b1f6cdfa65b5fea7e1ddc36d4baefd7adaf67aeaf658ccfb4feb3e67e98ed372cede7aefd4fc3bb4de8efe53711d8fec2ee2754ed6f6e7d8ec9fd6ddb0ed036f5d83ed4e76d9bf53f2fe9ace7b7aed27e03adbb83cefb5cdc2f587afbb77d07d67fb5e79da3eddfb05d7cd17b77ea0f5af6f3b77ec2ed5779fb (by decide +kernel))))))
    (s 171 (k 8 17 0x5fd41c8df7de97fd276fbd85d2ff8fccf90f713d62ec1646fa46d1bab19eb6cfd73cef94b6f3d52ea46d8766fb89ebd67cd13d82d97f50fecff73cefa17729b79eb3fd37a87f73db9f5b7477e03ac3b73ec7e5fcefa27771dacd2bf89ebced6bb01b7addbee0fafba77e9b96fabfa2763bb8fea1f60f71fd77d13bc5dc2f63faf5f43dc5f6776c3a17ab7f77fc4eea7705d79ec4ed9fb3bd7cdbce73cefa17729b83ec1f5e742f5cf71db83eadf6176f5b85eb0ee3fabfa27737b40db6f62fec5d9dfb1750f6dbf83da97587447e333d762f6fbb4ded2680fc77e0fb01d31fa1ed9fedb9eb6c3a1768fb65ea9f5ebedbb89eb9edf3ae79af70db76ec2fdafaedf85ec4e73dc16e17af9b89eadfdcf42f5cf44fddf69fd82fb5ede76abb85eb5f60f6dbd7adb5f5f7707d76fa97617b07b94d05b91ece69afc2e80db9eddbb19f7ad019df6b9b (by decide +kernel))
    (s 60 (k 6 11 0x3d75af377563ebd90feb1d86d996dcfaf393742f59fecfd58dbd6e33af3f6bdc7f61730ed1f6f5d8ec65f5afaf643fa57537695d61da06e27ae7d61dc075f335ed5770bd9ad01f82ebeedb7af5b6eedc760f731a0fb19b76daf75df6b9b (by decide +kernel))
    (k 8 13 0xe7d67ea37cefab7d37da96cfbabdb5feace5bca5d5edca6e1b196dcfab3f4fcf5d3efa9658dc2f58768fb7aeb3f5cfab3b61ce7d6ed0596f6a5b8eec175236e7f37ebced7b681b77ebce6beb9e77d13b77ea1f5cf70bb55dc1f5eb35f5f76dbd76cefb5cdaff5af2374fbe93d6bd9df4df296e17adb87f39f5df14ed0f6f5d6bd0db8eea1fdeb29679ebee6bdca6ccb719d6becaede7ee7d6bcfbb5fecdfdcf5b652ea1e32dc2ecbfad7a0f68fb6deb5e76fb5f5f7701d97eceee17b25b82eadedcf6bdd76cefb5cdc475db35f5d335f5cf705b85ebbe80da975af3e6d0fac39f3ad7b79daaec6366fd41ebce6bc87b52eb5e94db6f61b6b7d8ff9be73fc77ddfaf59076c3d4fda1f54fac3b79da06ddfb43d77d199f76dbd83dcdf60f39e77ea1fe0f5b6deba65b85da3ee27b01d79ca5b73eb0ed57695d82fb9fddf3d63eebb6d736c1b (by decide +kernel))))))
    (s 30 (s 63 (k 8 13 0x4aeb1676eb1682c65b86c8fd73eaf7db7705d85ec4e73dcaf60bb07b73cb1b67da0f60ff07d76ccfb59dbe75cf2075573ced6f6a5b74ec17df327e8fece76276e7f80db3f4c7a77a27ee7b62ec47df7af9b8bdbced876add3bea97d7b25757f701b73fa6ed9fab7a6fb0b99ff29d8bfb6ee3b6cfd6dfc5fe0ba8fd4eccfb83daaf58b3bed076efd6deb3e83dc06d67b17d53dbbe58ec1fd9f707d55ec5ed6f6f3b7adc1760fedbf55eb6fdeb707d5fcfbb6dec7682fbee8feb6fd1312f67736fe0f701b73daff5972975b76efb5cdb0f51fb07f47ea875f3717b79daff5733b7ddbab9f82dc175e7406e1b44eddbb19f73ec4ede7abfd83dc5edf76d7b (by decide +kernel))
    (s 171 (s 42 (k 7 14 0xf3d79ec1f63b296d3ba8fa17aabb7adc2f5dfeb9bbbdc0758bb07b79eb9e52dc77d9faab9632de53ebbe5fccf84768dd58c5fb7adbbf6333bf56f6efd2fdae6e9f699d74d07d67d0bd73dade52db6f54febfa17acfb79eadedeb70bd5cdceeddfacfd77d1dd73dc2edcfafbb4ddd3f56fee7a23aa5f85ea0fdbb6b7f77dbb75cf2fee276e7d82fc2e7dc9f93bb23f89ce7f80db9f59f3ced8770dd77d07957b05f83ec068edc6679dbb757f3be89dc675f76d7b (by decide +kernel))
    (s 60 (k 7 10 0x203b079e7a5fb98eceeddfae796fa7db89dc7757fae7f89da6ee0bb0b9f727e82eb9fe036e7d67cf3b61dbcf58bf55d92cedb62eaafe0b6e7d86db5ed7bb05f73fb5f4cbe7dd82dbb6d2baefb5cdcef51bea7f6beb0eddfad79576d7d58da075573a63eeb06d9f6f5b (by decide +kernel))
    (s 36 (k 7 12 0x1bbac3f3bfadf59f20ed33a959074a6d87ac3d5ed9f65beadf5cf1bed4b681b77eb9e4dca5d58fbd6daf42f58768fb5bea97d873cf62735ed5769bd7acd7a1b695d52ea26cd7a6f9cfe93d76d9f6d736b1d7ae9f6d1facf9cf296ddfae79376fbd77c6bd37ce7b5cdb9f603ea7d79db0ed8baef8a3a71b6bda76d1faa5f8eebbf573741dbeeddedeb65fb83eb9e5bcb7d7adadf57373bb8febcf56feefb5fd13b5bebbfd376e7d80fb9f56f3ced87713d50cbf8f7ae7b8cebeedaf6c1b (by decide +kernel))
    (s 72 (s 78 (k 6 9 0xfbd74ec775eb743d77d199db707b4febb7d9faf5b85dbd757b39e86dc7754fabf903707d6bc6fd73dd06e036bfd9aec2e9ddc1f61b35ee2fb0b9876f9b (by decide +kernel))
    (k 8 15 0x36f63faf9f6eea968edcef56ff05b5bec36d9fab7d41fa96e53665b52eafe89ea97d6f70bd6efb0ed7fa6bf49cbdb40da974d7abdb85eb0ed1f713d86cb7d82dc4f56fec3a176abb40ebb649eaf6d736dbd80ebd68efc2f5f370596fb0db52eadf5873e6e53665b52eade89eaf6e17a9ff37cc3b40d9bf507a718bb6c3d40da3ee1bab7d82db0f6176abb4aeb7640f9f75db705d5edae6c876a5d56cf9f62eab634dc367cea9694d997cd3a6fd52dbbf63ba71b5eda3ed6fb13f86c83d5bfc16e27ab7f61d0bb55dca7573631b6debe760b4366bec4e61d29b32da6f53fa53d37dceee17ac3b89c81b32ea97ccba81b52eab623c69b47db3f44ff17f9dec4e5bdc2f62739ed57681d3eebb6d736c1b (by decide +kernel)))
    (k 6 8 0x2c75ebe7df77eb3e37eb9ed4b6e7d85faf75df6b9b6debbfd9f18f5cf69bb53eb9e61da6f4bfaf3f62dbbe41eafe73cab8e36d7b (by decide +kernel))))))
    (s 27 (s 183 (s 60 (k 7 11 0x6dec175cf6ddd5bcbd98b3ced7fae7f83ed0e67da7761b1f6e276edd77cfb9376c5d83fb6fd4feef963acfb67eafedeb6dbd7dd05d8ecddd80db9ed9fa8fd2eda264fcf3b61dd1f52730f5db69df79eb0e47dc5f6272aee1b35ee03abdd82db9fe23abdf77d99760b35f64b6edb7acb9b (by decide +kernel))
    (s 42 (k 7 13 0x1dfab7a5fafbf4fdadf4df677d6bf9df66fb2f8df6e7b5fe9bfd6f41edcfab9d8ccefb37eade6bd07ba3d8becdfab7f83fb6fdaf2ff5f76d7d5bcefb80ea6febf27f6876ef9b7ab7b73dc7ed3fab79b7ef3a0fabff5bcefb37ec4f64b6b797fb3bb73dc2ed7fa8fd79fce765f4d6daf6bdd5ffaf757feb38df6e7b77e97e44fbcf5df20ed6f66bba1ecd691fc07dcfeefa47b01a273cede7b139e7af5b5cd07b53db2f673a63f40d97f4c71ae3edb9f53beab8f7737d8bc99d73d8e751fe8dd4edc1ecdf6cfb (by decide +kernel))
    (s 15 (k 7 13 0x4aea775432b75f3e93b5ce99638c95b3bdb0f5371eed4ba998cbeadd58f9c6d4ba69b41dc7752baf5b4dfbd757b25661d9af56fa6fb52da06deba65d6edae752b66bd52db1644d9c758b2cfdcfab9b73eb3e5fdc2f5e72decfb67dd46ea665ec71b46ea965ec59b38e9ee37c5db4ceaf67ccdbd1ddc36d07a6fd5eda374df30ecdfab7b85e9dfcd72fed03659d37f96750365d907abf8d368fb77ec065bec16dafb13b5beb9e85daaedebab7d82dae6d67ac594beb3d5fc99b61cb78cb691b (by decide +kernel))
    (k 7 11 0x19fa779dfb0bd67dc5ed9faf599faa5b5eeae6e0f6efd53dc77537f1dd61dc97573677d4de9bed4b6e7b80ebb689fbb75f7689d47c9f9e76d7b86ebbf66bb1d90366fd73fd06e0371dd74da9751b3d6d7bb07f73ec2eddb70bd85eafed7b42f5876f9b48db175dfa9bb7ce9df4cbeedb6bdb1768bf3198bb1db61d99752b2e6ddfae7a23e6fd76dbbf5f36a5b2eeacf587206e2fb0794b6b19eb649b (by decide +kernel)))))
    (s 195 (s 60 (k 7 10 0x1b7ae796faf3b77eba759f6bfd5bce7b4eeb9f61b67db89dc375dfaadd80ce7b89db9f63b69bb62eace6dfa9fd67acfb67eafedeb6dbd7dd1dd80ce7b67e977d1327e79db0edebabfd76da77df7a8fb8bec4e55db1760bef9a1b6d7b5eebbfd7bb05f73dd574fbb05b6bec1fe4b6edb7acb9b (by decide +kernel))
    (s 42 (k 8 16 0x1df5cfe63f8cea368bdb9f673ee997b6f9d6debeee0f35f53f2c6ccba8f98b639b3debbf5cfe6fb1fe9dec9b69fd61ce79136e7d5eec365fdaaf5f717fd7feb78efa5db73ec8ee77ac393f639b73ecbf56f699d6ecb397f71dd79eceed8727ec9b6efd73d67f3ec89b85d98f4bfa638fb6abd4fcb78f7737d9cfa376476abd47c23d3ed99647e966c73659d32caba03a81b26d9bed9f701d91fb9fcc7b01f79d9df4f739fddf44ee6fb1df58ebd6d7341ed4f68fd77eadfd0769fda3ec2e55d9decfbaefd73c77b31db9f617aeff41db2f4c76efd83ce7a3f3cf5cf42ed67acfb2dd9bec5f695d3bea9e5fce7d37da76d87ab78dfae7b86dadf573717d5bd0bf77fb5e73cabb61ebcfd1f66bb (by decide +kernel))
    (s 15 (k 7 11 0x4ae9af647aadd7cda4ed73a658e3256cef6f3d3dda97533197ce32974d3683b5eea564dfbd752b30ecd7a4dd37da96d036f5d32eb76d73a95b35ea96d8b226ce3ac5967ee7d5cda7f5272fed27acfa53b0d97342ed6f67db91e9ef647ee7ba3d07d6bce79afb97b35dadf57f17f5af6bfd73da4eddfb13f47ebbe6dfb9e5bd07b53dc17647f17a73b25a276b7dadfc0637ecdee0f6cfb83ebbe7dcefd67ca79b766bd53fbbf4df6e7b8fdb9f59f2cf53f6efd73cbfb86ede7d872dee17691b (by decide +kernel))
    (k 7 11 0x33f4ef1f75ebea598745ed9faf594b2f7573707b77ea9ee3ba9bf61cb9937aa5b73daaf647ec3a0fb01a27717d7dd9df5e76d7b7aebb76336fbf67ebd7e276d7d77d1fd8ece7b80dbef5f3ae7b86da376333e76b33bedb7ac5b83db9f53fe5fd37ccfb7cebbfdcf2fee17691b76ebee67eb9f507abfb1cdc2edebabff5eca5d5ecb9b77da074c7665d4acf3d7ad9c6e03b0bd67cf5b7dc9bb32ebcfd33ebd98b649b (by decide +kernel)))))
    (s 60 (k 7 11 0x36f68bae7b5eeade62cf3b7debce8cebbede7b05d83dc9673da7761b1f6e276fbd77eab760339ee2769bb8feb6fd4feef963acfb67eafedeb6dbd7dd17d79da27603b23b73db0edebb53d5ffbb6d3bef3d47dc1760bb17b89cabb82ebe686db5ed7baeff4aec964aec16dcf755d3eec16e17b07a4b6edb7acb9b (by decide +kernel))
    (s 42 (k 7 12 0x1f7a9ff77eadfcefad7b83cd7d83d47b17dcbf5aff2fd37fb9ed1fb0da0f6b7d86ec1ee5fb178dfee7bc1daff56f2df5572df5e76d7bcbd9aede7aefd89dc4f5b7ab79eb6b9a0f6a7b6bebd7543f07f6ddbeeb0edc658d71db3db9ee27b019df71fb73e9efcdf1a74df18e31e8eed036f3d44ec1ed1f705d55dd17e27b05a0354ee23b11d82dca6d9f6f5d6dfa3fe0fecfd92eafee2f69fd3de9f659fafe37db9ed07a65a1b20f5736a5d7ac59d40c65b5cd53b77eaaed6f70bb (by decide +kernel))
    (s 15 (k 7 11 0x12bab9d2ef9af51f6f9d38fa4ecef665d38c9df55c7bb52ea6632fb5f55b2c7ce36a5d34da0ed2baf5f4df9175eb2f64acc3b35ea0f56fe6fb52da06deba65d6edae752b66bd52db1644d9c758b2cfdcfab9b73eb3e5fdae7627ee7d85dbce5bd9f6e27af9d80cefb8beb6fe1baefd80dc8ee0bb13b73da4f62744f633406e27ad7d91dc16de7717da3fc5f4d7713d8bc93b73ec7edf769dd86cb98bfea794faeff3bdb6f59f23ee0f6efd67fc5fdb7a8ff5fd07b4fe9be73dae761b5e7d872dee17691b (by decide +kernel))
    (k 7 10 0xefa9fd5fd0bd67dc5ecbfabff67ea3ee0f6efd53dbcf63b30fd2bab9b4fea96dcf6c3d55d23f77ebb689dbee61eb1679db5eddfaf9d7ddc5fd9faf5f89db5f5df48f5df39ee036fbd73d0db5feb3e8bfcd764b39ee176bfd29cef9dfa77f53cbfb176bfd9bda3e83da46d8bacfd73d319376b3d5fcc59af6c5da2f99758b476d87665d4acb9b79ebbe73d11f8cec2e76dbbf5f36a5b76e977d9fabf987206e0faa5b6beac6deb649b (by decide +kernel)))))))
    (s 183 (s 15 (s 42 (k 8 13 0x17fa9f8df4df54be63d6ed936d87a838ef226d3fab78c7e5f9b7a9b9cfe6fb5be8efdcfa39d26d98ecef711d8ccfbf77eb9e91db5f60f747b17daff64ba77f7dea3ed67ac38df6e7b61eb6fd6f6d7a3f6f5d4fcedd7acb7b6dfbce7ae9df57f6b79df731d8eea6ecdfb13b9dce7b85da3f513a69f23da7747f1eed3fae7f5bc63b47eaae3cf9f683eade3dd97ee17a4bd13d07b55eadec9bab3f73d9bed9f6efd8bfb3f60f6a5d79ecd6daf6bfd5fe9c6e0bb25a7742ee03ad7d7cdc365ccb3b73d9aee1bb39d92ce7f8cebcee03713d73fc8f5e7705b6debce89cb7d58cf5b6deae6e0f6a7b (by decide +kernel))
    (s 72 (k 7 11 0xa6eba7e0bf139b7b1fa4bb13b82fc77677b1da47739d89dc06dcf6cfd7cd41d8ffc06ddf719d80fc8f60b6d7d8cea9edcfa6fb89dbced3fabf97fa77b77eb9ed87b19d49db5edf771dd2fc8399fecfd67e89ee2f6bfd77f9dee3fb3193744e9ae876e27b25b82ec969ddb9ede7af5fbcfb0e5bdc2ed6faf5f79eb6e8edae62ffa0757fa9db52ea3ee3beb7d67fadf5b76f5b5beae6c976bfdacea77d9f713b6bd07b (by decide +kernel))
    (k 8 14 0x105d67fa7752b17751366999fab78fb6f5b85eb3fddfacff77eb3fc4f717b41e9be7aebce67fb6e47dc1eddfae7b2fecee5bda96e17af5f85ec2f5eb6efb73ebeed376edd6dfbee4ae9dfce3a6bf44dcef56fe7db73d9df5131f677dae6dcfafbd4fda9f537ae7b80dc2f58b2de79db0ecbfa51d35fa26df7a93f2ffa974d767db89ebee41daaf627e77b6bdb3f627aeff7dc9bb83eb6fd4feef97f29f5d330667dbd6dcfafbd6eeb9ee0369fa2fae796f3ced876edd7dc95d4aec16dcf6f5d77dae6d07a93d35dbcfe0baeda276c5d49fbeedaf679b (by decide +kernel))))
    (s 60 (k 7 12 0x1d3adbf82eb9ee33b35f82cc59e7719d77d0b99fe6fd73db9f53bacfb3edc4ee27aeff7dc9bb8bea9e37eb9ee4ba959036f3d73c8fb55cc3b80ec1673f99760b3b6d2baefb5cdbbf5db44fdcfaed9f76c5d2ffa77d5723e79db5ed9fb178ef36f51febf8bfacfb83db1760fedbf77c5fd6dfbced4f6fbd47ebcedaf6f5b (by decide +kernel))
    (s 78 (k 7 11 0x19fafbd4ffc5ed07a6f8fbacff5fd97f51f707b6debbfcef6c3d53daff54f23e40e98ed4fa7bb52ec2fd371bedcf671d7de97fcd71f6de7a83b4feb174bf67bb3bcd7b3bebbf617acfb8bdc4f4fbecfd52daf7573707b77ea9ee3ba9bf80ebce61da5757368dd4dca5b73dc1f60344fdf3a93d76dbeed07aefd44da7e47cf3b6bd96eddfb199f7ef5d89db5f5df44f63b39ee036dbd7ceb9ee1b6f5d67fb3f62f6efd3bdcef5cf70bb79ec77d97b0b99fe5fb2feb6f4df64bbafec77ddbb59b89d9ef5e735ee0f691b (by decide +kernel))
    (k 7 14 0xdbd52eade32db0f513aa5b35eaf6d1f69fd8bfa3f57f39edaf4176172ded576bdd5cdb5f4efb37f67ea97daf4a6ccb67dd7afb3f5cf296d3730e40db3f5ebe9b9af23edcfaa5f61cabb7aebb64fec2fd6f39edebaefb5cdb6f5afa99f3bea96ccb725d7ad0bf82d05d94dc175bbaf5b9bdc3640da974d7aa5f34db9f617f0790368fb4fec5fd1fae7b5bcabb76eae6d23683d6beca6d7baf5d3edb9f54b681b8cebefdb7b07b8eea7e85da3edd3af5a1b68fd52fb0e55da5754b2e6c936c1b (by decide +kernel)))))
    (s 42 (k 8 12 0x247ae7da7dcde82ebce83daff6c3aefb8bdadf5dfe77d6bdc1e91eb9ec5f6bfd7dfbce41eb6e77dbbf5e71df587efbb17dd1eddfb17f83cabd4fcd7b92eb9ee2fabfd83dc5f557eedd4fdb5ece3ab39cf797b35dbbf647ee7d77d13b9bec77de7af5b82eb6fd73707b53dd7f5b7ea7f7deafed97aefb80ec16afc9bf82ebe63bfd0eddf39ed57a6bf55e9dedaf71fb41e97f4f7723d37dbd75b7ef391f67bd34c639b7acb8df681b8bea77627753b5be98fdb7acba0ff13907705d37dcdedebaf9a23b05b94dbd760b2aed9f69fd5fcbfd13dc5fd9fa5fd4fcbfb83daff4ef69bd3bfacf4df6e7b6debbf48fe7bb3de996db7ab9b89eaaed6f70bb (by decide +kernel))
    (s 36 (k 7 12 0x105d67fade77eade2efac685eb3fd6f1f6cd33d6d9fa8fd4fccfd13dc5ed03a6fd9bfb3ed1f41edcf33f507e7bd44daded4b6cfd85fbee6dec2e77dc075cf69bb76eb6fd3fabf9f76bdd76cefb32ea964ad01d8ed05b73dae6dcfafbd4fda9f4c7ae7b80db9f62f3ced8767dd47c5ff49e9e7d3fa7db28ea26cd76f3d53d13d67da0edd3b23f89cfb9374175db1aecef6d7b (by decide +kernel))
    (s 60 (k 7 13 0x73eb175b7705d5beb16de769dd5feaf65bc81b86cb7d55da7761b1f6e2770dd58ec364aea06e276e7d8eda6edb7aa7f77cbfa3bb17f8eec5fe6f11ee9bb0794f6cfb7adb6f53fafbb8bebcec8ba9d9cf6c3b2fe9de58e9aed3bef3d7dc8fb5beb9fe1b6f3d3bec4ed576d7b5eec17dcfebdd77dd575afb07f92d9f760b6edb7acb9b (by decide +kernel))
    (k 8 13 0x67ea3f57f27e52eb0e13dc5ecbfaf5f4feae6e0f6cbd77fafe3bdc1f54f665d92c8dd52db9eddfa5ff3ef9f75131aed27aab8e3693d3bdb5ee17acff5fe9ded1faabd4fdbbf57f70bd67fbbf57f627b77eafe3bdc5ee03aeff53db6f59faf3b85ebb76276efb5bda9f4cbacfb5fcbfd5bc81b8feb6fd1f6f3d47ec16debe9dd89dd86db7b0194f56763bf5bb52eade6dea76e27a81b85dcdee1b2df60bb0bf5edae6e0f68fd2ffaaf50769bd3bdb0f4bbec5d34daaf51b66bb6bd9af4c727fca7a6391f663d85eafecef70bd2ce8a6cd7a35d60cdbb32d9bedcf691b (by decide +kernel)))))))))
    (s 63 (s 36 (k 6 10 0xbdd22d25f8eeb775736edd6bfae6aadbb7663eedd5cdc96ccb731d3ecfbd83cedf5cda56d7bac5b8beca688fbee85ec675f76edb83eade6bd07d8bce7b7cda96e3fadbd8edc1fe1b33f5df3cfe27707d9bcb7a176f5b (by decide +kernel))
    (k 8 14 0x1cfaa5d5ed0da53196d1f2975036f5d52cabb5ccbdd52c65f52ea3ee27af594b2aed732e754b206d8367dd58e9f7d4b196d4ba8fb2eea9640da975576a5d5cd90ed37af3d61db5f5e7ac3bacdbbf623eed9afaf3d61d816e636f9d76cd7f4aeb1661d9f6df3ab5f62d1db73ebbe4aea575f770b9db6b9b76eb5fddbacfb35e97676ec766bf996dcf6a5b89ecdf617687d6dfd8766f33ee0f6f5b4edc975dbabd92b68dd5ecc5b6eeb9e52dc7760fecfd89dc2e7adb175eb3d747770db43ea9661c87d49cc39af701d7ad61b77eb9ea9d9074fb3e75eb70db88eadf5873e6de7ea5d7cd17b61eaf6e6f6efd79fa0e7dec5fe2735ee53665b49ea3628e99652da3eddfb13f73eb1661da674bb17fd0f3d6e27aa5b55d9f7603ee7f65eb9f6176d7d7ddbb6d7baefb52ebd6d73631b (by decide +kernel)))
    (s 171 (s 42 (k 7 11 0x9dec4e6beba6e33ab9a173b6dcfb43d83dc2e7cdcc75af44e77dbbf57f2475b7aadb73dbb75cf35edf772fd77d37f8bec1fe3bf13963ab598b35edf3ac3b4edc1f63bf13987206e23b0b9576f3b89ebbf56facfb85da3f50fe6fd76ed86e6f33ee0f6f5b (by decide +kernel))
    (s 36 (k 8 13 0x79eb0e8beae6e9fe7dd83ec6652dbb757373bb79eb9e77d13b77ec47ddb3e698dc2f5e7ef9a3b713d83c87d67fc2edeb711d79fc4763347e7ddb6f5e7b19b77cc5a0f707d61d1df9dd0bb5fec7e77d13b45dbcf58745f57374ff3eebef54b6edd5cdceee3fabf9df44edf7aef9e7447ddfaf9b98dc1f60faf3b5bebe6e3b6efd67eade17dbcfd7facf96f166ddfacf9076d79eb643b52ebbf52b65df58ec2f5df2e6d2b28632dbe75afa65f76d9ef54b689b4aebb7d7b1c6d2bab7d52db0f56f3d6d8b1f6c636edd5eeb0ed73407573f19d22dcd6ddbab9f92dcc757ba7db76eae6d2b6bdd62dadf59f447de7f19d85cedb5bebe6d4b6b7d32fa065be8bede7eb7d52f966d6faeff67c83b83eb5edeb61fb (by decide +kernel))
    (s 33 (k 8 12 0xe7d52e996d4ba8fb73ea97d0f206e17aabb5cd0bd94fb5f4cbf0db31e9be47dc2f5576edd7dcef973631b6beb0e61ec2fe536f5d52d37f7aec2fe53681b7dec2e47dc2f5576edd7dcef9736d7d6dce7a1b625b8bea1f5b7f07b5fc5dd3dfa0f4df6cfb5cea6e77db0f67744e74ec76dcf707d86cedd8cdb5ed3b663d40e98e22daaf473eabd22d98e1ce97ece3713d31f97e38ea0635d936e1bb01d7cced92b6efd7cceda4b6a597fab79eb65db5eec97d6fa8df7adaf758b681d47cab94b659b73ed3f4bf6e7d5bd3bb73ec4ed27aa5a27a99b6bdbe75bb30eccb691b (by decide +kernel))
    (s 69 (k 8 14 0x98eae68eeae661eae6aadbb76632e692d996d2b35f59fb07b73ca5b79eb16de7ad79072af59f166deb6bdd52c65f47c87d2cea96d036a5d6bcabb5cd07d5fcef99f4775cf6f3d6bda76d6b641d2ff8e74a7671f16e91fcc7a878a7665b77e8875af671d56d97f53f6abd56c9f8a763f8bb683d40c65f56e9aed0fa9f8e364db41e997d73b25f5cead6ce36c3d52c6fb28db5f5f3e7dd40dac63eeb9f5036a5b2cd896cbfa39d29d9c7c37a35f19c2d88fe2dd29d996d3ba6586be2d8e3e95d52c21b1fce7d5ff94edcfab3987106cbb65dd29e9de32dbb74bf66b89b6c5d46fa0683ec2e52d966d236edd5ec53d26cc3d55c5db4adb3f5af41e73ca5b29e9c7d33aa591b136d1ba59b61eace86d0bd55d976deb653d38f93652e966d8b6b7d6dec1eddbaf39af68fd37ce7b5bebbeccb631b (by decide +kernel))
    (k 5 8 0x1174bfaddd1cf94ece365fd35c4db46ea0662eaf6dcfb25f52d966d2bb2594b2ff5eb65db2eea366eeace4cdb9f54b665b (by decide +kernel))))))
    (s 183 (s 27 (s 42 (k 7 13 0x13faef9dfb23f97c87d83fb6ed6faf3b77e9dfd7fa6fb73dcbf6474775af41ee8f62fb77ec4fd23adbd7adae683da9edf7aef9dfb29f79dc8f57fee7b35da1f62f36fddf36f6275676ab7259cf729d8bcfbb8fdbe750fb07b40cab8f7f07d55ea3e48fab74836f5d2cd8e6d631becd733ed6fae7973f1d96faf5b8eeb3f56f3d6d0f73b967ae7f5ffb3e89daff5f3f2398770bb (by decide +kernel))
    (s 69 (k 8 12 0x2f754b197d9fa8fb7aea1fdebaa5b40da1f54b35e55dae667ebd76273bedf7b139af767d6bed7ed0f2f679ccfa0f6d7d20ec96e3ba7d8cb70bd52db9ed3b66bd26f9bf4a36e7d52fa07cfb166cd7b0d9572062edbd75af39f58763bd86dad757faf5b40da3e28eae6ce371dd43fadf617eb7d7cdbd6d6fad7b5eeae6d87196c4b65fd1ce94ece3e5fd35c4db62ea0683ec2e52d966d43a47d37dc3646ea06e17aabb2edbb75f3a5f91b6818bfab39bb266e0faa5b32da46d0fac3a27a7db88eb5f5f36d7d76dcc6d6bac5a3b71dd76fae6dcfb0bf98eb5e79ec76e0f6a5b5bec1fdf3ec3a83b3796f42edeb649b (by decide +kernel))
    (k 7 10 0x42f5dfecfa6feefd67d17b65ea1f5b766fd67dc1ee3bab98cb4775734d6d87ab9a4b69bd52db9ee27ac393faf3b6bdb0f5dbad7f3edbef677ed794b6fbd77ced973711d85ebb6e17aef9f3731b85ebb7e0faf9b8ceb1679dc76e3bac3a0faf9ba0edc766f70bb7ad926d03ae7da0dc07d03ae9b79eb3e7adc5f6cf4675f76e7d85dbb6ccbaa19f7b0b97f6bd8bba658e330edf3691b (by decide +kernel))))
    (s 15 (s 42 (k 6 10 0x1afac3d5ccf3d83cbdb6ec95b88ebcfdcfb01b86ec2e7cdcd6d5badda17aedb92dbef45fa6b9cfef9b5bea0fd673cee0fa2ff83eb3ee173b6d4b6f3d5efa9662db3f627ecfd9bfc2ede7ab7f37eb3ee0f6f5b (by decide +kernel))
    (s 36 (k 6 10 0x1dbad7f8eebbf6032e6c8b4d6ddbb31f76eae6e4b731d5ee9f6ddbab9b4adaf758b707d88fbee8cec2e76dadf6173e6d4b71dd89fcdf6176cfd5bca5a0f6f5b (by decide +kernel))
    (k 8 14 0x76eaf638e93655e976d2b67bd3bc6f94b64dd46e9c6e17a8d8b36b3d61d0da17aabb2edbd6d33abd8e3ea5d2cdb16ca7aadd28dbe7e53ab99db66fd46db9f54b651d5ed996d4faefd37eb3ee6f6a5d61d17b43eb6fd4bacfb83d99766bec3d5cd25b46ea6e52db9eddfb13f61ebeed3fa879e76d7b1aec97ddbabd92b6bdd62db5f59f1f75cf6a5b46ec1fe173d6d8baf59eba3bb86dc2f54be59f52e946d7ba71b47da974bba77b37c719576edd52cf592b2e6ddfa83f5cea1e56dae754b166d27a879af665b18dab755babd8bbabdf1adc96df3aad9bb41f6173b6ccb707d76fa56e17ae7f80fc2f5f364dd32cedb52db5f4cb3cfd8b6cfd35ebcee0ff0da3bacff89dcdf5dfab7b85dbd6d2365bb (by decide +kernel))))
    (k 8 13 0xedd5ec53d38f93676eaae2eda56d9fb079cf296c9bad7d4ac99f46c71b46e966d87b0da17aabb2edbd6d33abd8e3ea5d2cdb16d7fab79f3aefb52ea1e73dbcf5af665b7cebd75af196d87b1d99fab5f7ad9af54b681b6deb9e47da1f54b30e55da0754b3b65cd897d1fab98e3aabb52ebd640d93751329e35c65b48da9f5dfacfa6f6cfd89fc7661d17b67e97fe2fb41fa7db3f627707b67ebb661c7bd4fc879e76d7b6beae68ecb5f89ec3691ec06e6b70bd4dca5b4debbe85d25b73da76cb76e7d73eb5f5cf4d6ce36d7d79fc66e03ae7f7dc9bb7aeb5f5e76c5b7aeb3fe77ae7b85d9f75f3b31b5ccf9d7adbbed4baefd4ad977d63a87d5cda5650c65b76ea663dea96d13695d76fc7757b671b61ebefddbad7b5bebbee17aa5f73d9f6c63649b (by decide +kernel))))
    (s 42 (k 7 11 0x26faeff97eadede7ad7b43ebce83dc1f5f7a9ff0ddd1ede7b139b7aed9ebeb9a0f6a7b86ec1fd6faefb3deade1ddadf5dff53b47c6bb61eb9f45fadbb1ddc1f5b7e8fb77eb9fd67adbb9bdc7ee53b539571efcd751f62f23e55c6fb67dc1f5dfae7957753a27ac3a6f70bb (by decide +kernel))
    (s 69 (k 8 11 0x10dd94c65f4fea1e73eb3e52da06d9fa8fb43ea966bcabb5cccfd9bebbee27ad7b8eead7e3ba7d8cb6a59cf78bd92ed86e93b2ba6f70da0f69db83ebb7e3fb0ba17b13bb0db9f65f54ee27b0ba5371fd80fc4689ce7d83dc4f58742ee6f6dbd7dd07d73dc36c4b65fd29c71f2fe9ae26db1750341f617296cb3671d5fe9aecdf4367aea06cf7aefd37daaecbb6edd7ce97e46da062feace6ec99b83ec2e52d996d236edd7ccd7f98fadf627ed78fb6d7d5acc5a3b707d76fae6df7ae7d85da3f60f6a5b1cebcfde7ad7b40ec2f54b659b9bea0edeb649b (by decide +kernel))
    (k 7 11 0x85ebbfe6fea5d61d17b65ebbf51f36ed9f41ed87b3ba274df63b6e7b89eca764769fd3bcf3b6bdbb75afe7df73ec1e9dfb5e52db9f5df3b65cdbbf5e7447e17aedb4debe6e6370bd79fbe68eda9f5f3b1da6f6edd7cd07b83eb5edeb649b89ecdf60f6f5d85dd37503ef3d73d41b8febe6e036e7d9afaf67aebe6e1b691b (by decide +kernel))))))))))))))))
    (s 138 (s 132 (k 8 12 0x227b37d67fc2edb7b07b7cd4dd96d139b7ac5a53f07b95ed3f65f683d5afa965be9f6e6f6cff85dbd6d8bb07f6bcfbb6dec3755bb11f9afcdedf76bfd9becbee6fb89b86ec07df74d6d37b37f7dd19b91dc0757bf2fd82dad7517eab923b05b9eecbfe036b7b96ec07d37713b8eeb07d6f4dfd57aadd9bdbeee176e7b52ec77e6faf9ba1c97d55d53f95fa5f6a7aabb95f9ceea7ab5a57e9bb73cdbba2ebe7db7f11d6dfc7ed57ae7f9bdbeece7a7ff4fcb9d7dd53da3fb9edb76a5d5acabd56dbe7d07a9ba6feb1b65dcd765f4b762f74fd4dd37b67dd3f507a1bb4dd37f9aecb7dcf4a641e86e39fa6e9bda06d733a757ba91b55dadee176abd5ef9c7653729d5bfc2ee7bb2ff73fbe6e276efb (by decide +kernel))
    (s 150 (k 8 13 0x7aed0f5dbf13b65ecae97d29d9dd1da6f6f5f67fc2ed87b7dd40fa9685fb3ee53a7ff67fca753f75fd9dfa3f53f4a7e87697b6ddcc7657f0b997b2bdc5eceedaf6b9b8cecefe874a6ddb6c3d67c9fda1fa5fd6b36edd3707b48eb0fdebb1f98723ed1fa7fda7dae7ddbed7b5ceaafe0f2af4fb35eddbebfb7ddc5f5b75ef66b45fd37b6df9ad37b7ddaa761bb35b91dc6766fb07f8edc2ed6fa8bf59cabd6bed7eed7b0ba774176bf737b3fda4761bf05a5f719d5efc07d17a7df82dbee5fdc4edcf71dd7cfd4f5f3f1fa87749da9fcde95fadf5f34afce769ba87b31b5beaae39ebe7d6b6f5b6ddaaf5734de98fcdf5af6fbb94eadfd6faa1b37e9cfd03af9a83296d6b6cfd95ea465bdaaed97b29d88d37b67eadeb1d43bbceadf557f41ba1eca6eeb737d5afb6ee3b70bba9ed075236b7f97ce79cfb43d48cabb5bfc2ee276efb (by decide +kernel))
    (s 186 (s 60 (k 7 9 0x4af5dfedbd73d17b61eb2e73eb6ee0f6edd6bfbe75df69bd9bfbe761b6ab9cf713b6debd759f6b7d9bd1999faddb77dcef66f4df63b6e7b85dab757b30f5eb35e56eaf6b0daaee0fad7963abd9df731d9dd6fb58ebbf57b761b5cdcc760fee79af436d87b31d77db5e98eb9ee6f6fbb (by decide +kernel))
    (s 96 (s 75 (k 5 7 0x1dfb05d6dfb9e8bdb2f5b741edf3aeff73d13b5eeaae76eae6e1b44766f6fbb (by decide +kernel))
    (s 0 (s 57 (k 7 11 0x47f60badbf73d17b65eb6e83dbbf5af39e89dcdf5dfb19b82cefd6edc4f63b39ee176efd80eb9ed7f35e7ddc7f5b7ae7a2f6cbd6dd07b77eb5e73d13b55ec1677eb76e3bae7b85dbbf57f20f5cf6d79f7649b22ea9757ba81b26da674fb6a5d77eb76e0b2862eda6754b196d2371fd82eb6fdcf45ed97adba0f6efd6bce7a27719d82cdda3bae7b85dbbf57f20f5cf6d79f7655b (by decide +kernel))
    (s 3 (s 18 (k 6 9 0x5ee95e47cb9957417503699d32db6f60fb3bb83ecaedafae7a27747d6eecaee83b1db85dc7f587b2bb98cfbb27dcaf60bb1df6ddcaf6633eedbbaf5fa0ec76e176c5d4ce9f6e7baa5b9eeb2f68377fb4ad31a27667b (by decide +kernel))
    (s 72 (k 7 11 0x257b1dd6ddbbf5cf44edebb1da1772bd98cfbb95ec775b76f9d95fcc67ddbd763b42ee53b0595744ec3f72bd8eeb6ee63af9d95dcde7ddbd763b42ecbfabf9df44ec27707d9dfbbf6576d7d73d13b6eeaae73d0bb8fecae98cfbb27d91754ba63d35c81b26daaf503176d7ba999031f6d03a9994b196c87645d3de9af50364db4cea063ed95f5032ae2eda07627a99b80ea96ccb637b (by decide +kernel))
    (k 7 13 0x4cecc68ec95d7adae632ea57c9ba81b52da875dbabfb77eb76ddbabd9f76a5d94d0bd40dc2f51f6e7b3edb9f58babd8b36bdd52c83b77eb9e4fdb3f5cf2b6e27afb9af6f9d40d01a3b167d8ba81d4ad9775cfb198fb6a5b41dae754b27ece3aa1d73c7db56db9f627ec3d7ddb5ec93713d52ea0754b4aee3b166dbbac592b2f689eb9fd4b683b83eb6e73c9fb4ae9c673e9f6d5b713d7dcd7b27dc775b7f07d95dcc75af3eedebb1da176b7d77fb5e21eb7673dc4eccf619b (by decide +kernel))))
    (k 7 10 0x77ec175b7ee7a2f6cbd6dd07b7cebbfdaf1ef55739ee276efd89eb3ea0dc4f5dff19b82c7dd77fb76e6fb1df77ec4edcf70bb95eaafe57aedf3eea96d7370d9afae7a6f6fbb6dec1f6776ddd8ecc3a0ff2bb67eb9e9dfbd667eb9e8edc2ed87b3b9eb4c66bcfbb7deadf5df6d79bbb37a5339ee2764fb (by decide +kernel))))
    (s 15 (s 12 (k 6 7 0x83ecefe0fb2bb83ec17dcf36ee3baf5957adda876c3a176c3d77ce797f35e7ddbef5df35e94ea0621fcdf557376dcf713b (by decide +kernel))
    (s 57 (k 6 8 0x11fd73ec5ed97adba0f6d7d95fc7e98cfbb8eed0e6eeb0ee176bfd73ebbee2771fd73ec5ed97adba0f6efd5fce79af3eedebacfda1dc774b327e61dc2edafae7a27655b (by decide +kernel))
    (s 3 (k 8 12 0x277b07d95dcef60bee79b771dd8eed0ed8742eddfae797f35e7ddbef5af3be21ea1f5bb6e7b89dcc75f7f73f43ec5f60f4eedaf50ed57a45f43d0b9876efd6eeb9ee2772bd82ec77db76d7d95fcc67ddbd763b42ed0fb299bbb41f82daae89d99edebb0bd67fc1edaf36e85ec4e77da07627f0b9cf72bd98d05d9bdbeec87691b7dedcfd6fa23f9dfa1e4dcd7a8770bd94fb0ed7badddc5ddce6becaed6fb7fb4ad31a2772bd82ec77db76d7d95fcde88ecc6df76f5da0ec76e176c5d3eca59dfab7fbfda5698d13b33dc1f597f3bd82fb6eddfae7a27683d82faae6ece7a1771fd6becaee633eec93625b (by decide +kernel))
    (k 7 11 0x7dea6f5af3efee770bd2ceceedb7a87b4dcd7a8770bd7deae6d5742f6536c3b85ebbfdbbae7b89dcc75f7f73f55eb6fd57adda176d7d7ddd0ec8ba87957afba176c3b5beaae77fca7487edd9cf713b48dcc75f7f73f55eb6fd57adda176bfd6bcfbba1dbef573f299876efdafed87dbb39ee27625b98ebefee7eabd6dfaaf5bb42edafafbba1dc2f5573ef57372998770bd77f90f5bb39ee27655b (by decide +kernel)))))
    (k 6 8 0x263adbf77eaff5bb41683dcaedebb1ff6becaee23b37b6eec47e636fbb7debbf573741d7adc175bb39e8edc2edf7ad79f3b0b9df643d9beb76dcf713b (by decide +kernel)))))
    (s 69 (k 8 12 0x3bf58bae7d9ddb0fd9739f5b7707b5feaae76fb5fdf3aefb6eea9680c65d52ea06d57246c87a859af6ad9cf713b4dec4e5bfbbfdeba7b99f69fd8ed139cf70bb77ea3f567ee7b73eafed57ad7b7ddbbf597b05d62cc3b95fc1ee57ad7fa3fb6e73cfbb61eb775eb6cfd5beb7677db9e8edc2edf7b41d76fb5ed73b41d76fbe655dbbee53aab97bb0db73dc4ef4b6efd95eb0fd9736e83db5f657f1f9cfb37b7ddb0f66bb259cff3bb76ebbfdf75075bb6f5b85dbef57faab9dbed7b85eaaf5f36efb86e9f754b206d5739ee27769b (by decide +kernel))
    (s 51 (k 6 9 0x82ec5fe0f50fd87b37a0b37683fcaee57ac3f95eb5edeb2876636fbb7decbf683eddf7adb9f557f43d94dbbf5cf4dee3b70bb7debb75af70bd5bfbbee53addaa7aa5b52eb0edbba9597f6ddd56d37d52dacedcf713b (by decide +kernel))
    (s 180 (k 6 10 0x153d65d07f9dfbbf657705d73cdbb8fecae9aea3eec3f07d5cdc5f61b6d7d88fb9e9bdbeeddfab9f67eb9e9ddb775eb70bb82ebe655eb5fddb6bfd97eadedcf713b (by decide +kernel))
    (s 210 (k 6 7 0x45f5b7eefda4ecde83dcaedafaabd77dca74f7eab9cf713b67ec6676ec16ddfaddb73d0bb5ceb5e9afb5f6577319b7ae7a6f6fbb (by decide +kernel))
    (k 8 14 0x107d65cc3d6bccb9df4aeddbb17a0bf3bd8bce7b6ddb5f603a7b95739ee276e9d82fc665bebbfdbb6e7a1770bd9aecae61db9f5af4476fb6abb83eb5e5cdc1f61b6dbd73d37b7dda3f61b2e640ea9640eaf6cb36a1d4acc5a3baa5b40eb76e0fb1197b683b7aec1fdb742f4bfeefb73c9fb4deae638fa568cea863edab6e23b2bd83dbefe3faabf89db5eddbb0bd67dcaf62735edb7377617b19b9bcefb83eb6e86e9ee55d13b85ce7bbeeaafe0fab9b5eec36dafb11f9decc7dcf737b7dd986df7b0b9ebb13d5ffa47d3f206ea7707d6deb9e7dda674cb6dbd40dcdedcfb29b40ebd7533713d5edc36db7abdf77fbd65cda16dcfaefd5fca7a032f763b659b6deb3e5eeaaf56f6efb52ec7689ce7b41db9f617f05d6dda7eddfacbf6dccf95b737d83eb0fe576b7d89db5ece7601b (by decide +kernel))))))))
    (s 96 (k 7 10 0xedd89d23da1e9f69bdbd7d9ff0bb85eb3fdb733f5eb70bd76dc1edb7b01d91daff4874066eecbfe0b737da9d05f8cdc4ee0bb37f8efc4e85db9edf3b43973a73a63edbb55e9f766ff2fb7afc2edcfb2fd5bea2fd7fa7bb56eaaee836f9b73eca75076b7f85dc4eddf731d9dd19d61da3fe23b2bd8bdc475174c6ddbb31f65dbbee33b31f89cc39cf6abd5fdcdf633297dcfec39af6fbb (by decide +kernel))
    (s 69 (k 7 11 0x4175dbf05d5fd05d6beafee87719a43ac3f67cdb9eb6c3d67fb6e74dc1ee0faf5d83fb3ee176c3d9dfcef57fb1db40fc367cd23b97ec0765feb3f37dbe75f3b2fb9bec1ed7f713b89ec2edcf75fd9dfa3fdcfeabd6bdaaf5cf2fedf7663daffc4fdf7acfdb0da3edb7afba6f70bd31cfbda6dae6df3b13f6bebeed23ab7fbefc2ed576efb (by decide +kernel))
    (s 60 (k 7 10 0x7aecaf5ebf0bf5cec67ddbecbb83da4f56f2ae76fc4fdaf71dd74cedd82dc1fdebb17b6ddc7f5b7a8fba1eae7ddbed7b76eafedf76dbd9bebeed6fb19a476abd86ea6ee5ff13b85ce7b5aec5fe3bb2bf9bdb9e6dfaaf5afeabd6dcb9b7ddc77683af5b85daf757bb539036bdd5cdd075f3f0b9cf2aee276efb (by decide +kernel))
    (k 8 12 0x125d77ec16a1dbd760b45edb7eddd82cedf6deba6e0fecfd65fbbee5769bd6dd01f73fc8ecf7aab9dbed7f7cebbed67b0dd4ddaae73dc4ee57b53f94d1df73ec4ed9fb1df94faae91d29d6edbd6e1777dd47fb2e61cb3d3fd17d61fa3edcf68fd3fcd7ba0ecc66dfbbee3faabf61ce797f6fbb7aeb0f657f0b9dbacbb83daff657eedd89db5edd3b07f8bcab9b7719d3feb6ecffaedd47db5ee7bac3f5ecabd8ffaaf5af6edb5fdbeee6faf9fa1cdb9f3b13b48eadfe3baabd5bdb76e3342ed7faedd6bdaafe63adbb7ddbbee77b179b7ec3d8bfcc766f6fbb59eb6e9bfc365bebe6d7fafbb91daff5d343765febff5bc9bb86eaffdf3417653eb7b3dd9ff557713b9ceaf7d6f42edcf655b (by decide +kernel))))))))
    (s 132 (s 174 (s 66 (k 7 11 0x83ecdf66becff85fbd6e3fb29d92d37b67fc2fd23a9f9b7f23f6ed07b7cdb0f5b72f757f6d79f76d7d97fa3763341ee6bb2fd7cdcd7603723b48eab682eb5ee0344ed7bb25f6ecb7d82dc2edcf6fbd52eb3e85dcd7d7bf0bd7ccc5b7ad13d85cddb77dbef603aef96f466e8bb37a47719d91d19d9edb16df7b01d91dbd6d6fae7f6bd53d94d2bf4dec2e9bdb3ee0b6f3b (by decide +kernel))
    (s 75 (k 7 9 0xf5da1ea7f6476dbf7cdc1fd7bb5bd91fb5ee23b07b7ddc6765bb3ba0f687d59d2ff89daf751b197d7ba95b52d23b73da975f32af657edbb95ecbfdf7711d89dbbee63aefa334df52b72bd97d37d91dcd6e47b23d9afaf6e6fb2bf83ca5b8edb9f66fb23f67db5f657acfb97dc16e7baa5f5be9f6deb6f3b (by decide +kernel))
    (s 57 (k 8 12 0x26fae9d59ccbd47cb390f6f5d4dface5bdc2ed9fef5d74ebd69bfb3ee17efba3f74fd89c7bda7fcaed27b2bf4ff9fe67d37b79fb5ed87b43f79ebcf63b719b79eb6e62dc1ee77b43a0fed7da7d01d31face5fdc4ee6ba65f4acbff4fccfa47737d79ea568ec41d47d35b59ea3e92daf6e03addb67eb6e4deb3fd7b6cfd58dade82dc2edcf753da9ecd6d97ab7a876bdd67fb2e3bea0e4dd53fa1cb7b9bdc2fd57adbfa3ecb7e5bb43b4deadfe6f70bb62eb6fdf771fb52eaafe532dfe17f0bd52fadfde76fbd6ddcaedafabf94bac59eb2dee276efb (by decide +kernel))
    (s 48 (s 60 (k 5 10 0x23756fae799f0565edc17e6bb0b9df2f7ccb68fd58f9f7deb68fd46ebcfdafeabb62daaf51be818bfadd97b695b (by decide +kernel))
    (s 180 (k 7 13 0x3e764bb11b8fec1e73ec2ed63abd9bb206ea771fd97ecee96dc9692ebe6e5bb25a236e7d7cd47d6bcefb95ec4e79dd4ee5ba8df62fbcf54b6d7d32ddf6d5773dd92d4d96331764b2f6e47b3d98babda17735b6bec7fe474967cdcdee6baa5f58d25d5edbcf627ae7b82dae6dbbaf9f5eeb7677dbce94db175f3f0db (by decide +kernel))
    (s 150 (k 7 14 0x88ebbf5cfb0bb79ec8f62739ed03753b73ebe679cef97ba65f73ea96d8b5f6de7b05f97ecf7e17446ec36abb83ebee67eb0756739ee1768dd43fa4623eb2e61d9bfdf7af3a0342e49dbbf63bb07b43eb3fe1771f94b665b6bebcfe0baf9a7b6efd67c87d73dc2eddfb1fb55dc1f617ae7b7dd19da7fc6753f6f3b40dcdedebaefa0fb05d89dcd76476e7b5cdbe760faf3b6eea57dbbaa5b77dca6df3b0db (by decide +kernel))
    (k 8 13 0x317647f05923addb7cfc2f5f741e74dd0f677f07fa7eacf57f72fa27735d80fc8ed57b29a176e7b73ec6652fc77d7b4df58b6e7d55fbee85cddb77dc8f51bebdf5eea075cf2ae52daaf58b71db89eb9fdf3a9f9af737d67dc16de76bfd50c5df86c65d50c7db52eb76deb6f5d91fc665eeb9edcfaddb88ec2f60b70bd73fd4ed1f72fd6bfbcfddf4bf5df44fdcf6f3d90fa9758b47f60b73db7cec96ec3713d73fb5f5e773b95bb25a6b77db55dc7f5f7f05d8cfc9685db0f51be8dd56cb1b3eeaf6d67ae7f77c7fd67da96ccb6bdd43ce7d61dc7f4e3ed7ba7ebbfde7296d57695d7deb3f5e7761d92ce7b52dcd760b3cfd7b681b9bdcd763b2f7e0ba7df28dbcf69bf259036a5d3ecb1b5cdaf754b3e7e27a8df82fbced7badd8cbeddd52dbbee53725d7acc5a1b601b (by decide +kernel)))))
    (k 8 11 0x113d6dec4683dc1f58bb23f83fb6edf36f9d83faaf537b23f9bdb3fe176f5b61eb0f60f2fed87ad7b7ddc7754bf43f6dfc07643f2fd8cdbeee5fad7f92ea2f6bf72fa8f701a276bfd80eaf74c7735b8ccb7a476bdd9bfc07ec3b29a87b13a6f705b85db9ed1bac3a0ff23d95d4ff62eaafd57ac5f46dcbedaf719d52fcef5874d6d7bb07d52dc76e27b19d97dc16dcf683d9bd1df40d35d91eca69bd1db32dbd691ea976536d7d4dd37b82db3ede7677d52eaafe57eb7b7decdf6176ddd52fadfe5778bb79ec2f66f743a53aabd5bfbcee5774fb7deb5ede7b0b97323e4ddb5f53bb29b5eeae6d4ba7ff73fbcf5232dedaf2aee276efb (by decide +kernel))))))
    (s 192 (s 66 (k 8 13 0x223addf9efbe75eb711d7cd25b92ebd692ec2fdbb755d82da3ee5fb239cfebdf9afbd673eacfd87376dbbb0bd82da3ed3fb7192fae7a7beefd8cfc8e9ad966d03753b9aec17e0bae7f5eebbede7446ddfb19d82cbdf79db5e40dbef5cf41658dae6de7b5bf88fb3f5e7e77d77dc2f5dfec5b9ada6f647f0b9cfecfd85fbbee4b6fbd7cd25d7cfab6e0fae79df27ee9bae7f80db76e6baf3fa6ec8f66b70bb6eed367cdbd6e57afbd6bdcf767ba93b5aeaf65cc7db79dc4f5aff71b58eae679fadf5272fe46da7f5bb755b82dcdedf7adbf6dec8fe2744f51b701f83eac75aff2fb7ddb9edcfad796fac5a4b7359f370db (by decide +kernel))
    (s 75 (s 90 (s 36 (k 6 10 0x29757b4d748be659bbb61b55d9a752be899e7abdf79ec76dbb206d1f54ed733e75dff079f73ef5573cee6f6fbd7deb9ecfbb1f9f370db (by decide +kernel))
    (s 12 (k 7 11 0x4674f7edb99fb5391f6cbd40fb3f4cb737b43eb5e55dc175736fbd6dd43d9ace7b86db6f5cfb13b5febe7db739e7ddaaf5e76dbd73ec4ed7faf9f6dce79f76abd79d90ed3fadbf73ec4edcfadb9f76abd79d8aecff749da6d35a772b75bb586d57f05d5cdbbf5f72af5e7737b7deb6e80eb9ee1b64fb82ec176fb6b9f92ebe7e4bb11b82d61b91ecd7e47b1db6ece7d82dd4ee0fafb9e74dedb7ae7a1b673b (by decide +kernel))
    (s 6 (k 7 12 0x3deb6e7decded03e8f90fad79576fbd6dc9bd5bce7b86dbcf60b2e6dcfadbf73ec4edb7ae79f76abd79db9f5b7f2fd88fc668fcfbb86ea065cd13b55ebcec8769fd6dfb9f6276e7d6dcfbb79c2bb3fddc766b45e98ec96b0daafddfafb9e74dee0bab9b7deb6e31e9c65bce7b86d93ee3bb059f7b37b40fa3e43e97f51bed7b55db6f5f71c756f26e73dc36de7b05973667b (by decide +kernel))
    (k 8 13 0x4175b7ee7d89db6f5cf3eede736f5cfb13b73eb6e7ddbce15dac75e7a8db6bfa075076dbd4fdaf754b0d7503659b56cf3d58ebcf51b6d7b40ea0eca3a81f0ee9c6d3f6bdd52c45d1ac81b2cdab60fdb3f5e7f11d46fb5ed03a1dd38da7ed072f754b11746b206cb36ad857673b8eec1647d53f47ea07d1ba71b55dc1f5f735f4fb26e73dc36de7b0597369bd7dccba6f667b3deb6e7ded4e47d997597a81b9bda1f5af2aed37a7da1b6f3d82cb9b21da074e316643ea375af6a5afb6abf82eae6ddfafb957af3b9bdc1f5f71f757339ee1b64fb (by decide +kernel)))))
    (k 7 10 0x7cec166eec1665eb6e47dd4ed37acb9f74dee0badd8e3aadb55dc4f5e744682cb9b9aeab7d8b2f686db7760b41760baddaa768fb4deb2e7dd37b62ea5757b6dd94baadb55dbcf4fbb05b5cdb9f66b24fd0336e86d986d03adbda9da3fd37acb9f74ded7baad9576f3d5eec46e0b2e6d8babda1b679b (by decide +kernel)))
    (s 78 (k 7 9 0x9aeaf658cddd88dc7f647b35b9dd3bd8beb9f647735b5cddf6d7baddd88dcf7deb4af623f3bd7cdc96ec370bd9afba763b719f8eebd691dc475f3376ea76efd88fc476abeddb7ace7daced3677fc2ee4b723d49ebeeeb3ae7faceb3ee17735b73eb3f617eefb55e8b7eff3cee3b737b7deb6fdb7af9b89ec97dcf70db (by decide +kernel))
    (s 42 (k 7 12 0x8bec8e8fecf6df7b3bb82ebd66eec96d7bb1fd82d9ff5cf446e7b6c3d95fc1f677725d85da3eec36f9d59d1df9dd2bd77ec7ee7b70bd91d35b4feb3e7aec7ee33add9df6abb82eb7685eb9ed1f753b4aea9682fcf7d5b3bf5cfb05b6edb9f617aefb9afaf6d736d7d79f9ffd4f44f5afb67d67dbced3775bd79faaeddfacbb73ed6e8fcfbb8eeadfddfee9d41eadeca3b0190f6cfb5eecd7e33f25967a5d957476dcf70bb9bdc7757b497677b75f92cada637359f370db (by decide +kernel))
    (k 8 12 0x6eec47e6b4166eecc7d7badda4b761b9deb77657735aa76dbd7dce7a1b6fbd88fc167deb9ee27b19a3b3cedbbab7f77fa7f5bbee7b73ed8656eaaed9f70bb9bdc5f64747f67b73ba77b05f73ec96d7bb1fd82d97762373db65eb9f5f768fbb0dcef633af3f77d2bb95ebbfe6b69fd67d1f9bbb199df6abb73ec2fd1f753b73ebcea6fa97e234d749bb3db3ed05b5cdbcf5e7a9bb79eaaed9fb079976e7d7ddaaf69fa2db5bfbbfe03b25f55ec76dcf725d77ec76debaf3aff6cfb85dcdedf3b07f7dcd7d8ed3da0339ee1b6b5b (by decide +kernel))))))
    (s 66 (s 75 (k 6 10 0x187afbf65ce7d79ce7d79cef8cb729b82ebd7d7fa9bd7ada36ddfa91f80d37d91fbced7b6e7d77d1fd95cfbb6eda06d97afba0badbb47db9f5e72dfd4beb188fb2397b6b9b83ebee4deb6fcdfb13b97ebeedcf70db (by decide +kernel))
    (s 60 (k 7 12 0x3e759faef963683f3eeaf7d0339f5636ddd73ec36df369fb74eb9e77ce9d89ea7e73dcd75df683b6bd0bd9bfaf7e27b2bafbb4da6f705b79ddc6d9fb37d79fb5ecfbab1f41dcdf63faefb88ec1eddfb37f85da7eeab6cfd7afad758b236d9faf3f40fbef5e730e47e9f6ca36bdb79eb7759f206dcfaf388ba73f5ed946e0b6b9d6efbef5df3ce5edc46d67a9df7de94646cc5b86eb763ecb5b89eadf59f1ced0f30e5edbe6cb368dd80db5f59f33f647f1182b6cbd31eb3ecdf6adb (by decide +kernel))
    (s 90 (k 6 10 0x17bab799f33f5b76e9d83cfb9b7b3799fa8fb77da0edcfb35a6bb0bd92db9fe17aefb5edc06ddfb25d91ccfb85fc8f60fae7b6dda7edf3acff56dc4760b35ed6fa73da9c5dd9bdaf6e6bf29da6fcf67adb3f66fa8197335ee0b6f3b (by decide +kernel))
    (k 8 12 0x24bb25d88dc9764bb05b47dbd76334975cf6c3d6edb9f5bb33f57bf05b40dbbf5bb4166dec2e73da3eea7691d8cfcd7d7bf35d9ed35db8dc16ccbaf3d82dc17523eddb40d9c756f20fd636b9b8cec8e9aeb16dcfb25baaec966edbcf6174975f36f5b9bdb3f5ebef5d91dc1f5f3eef9bb6f3d82dc975bb41673dca6e53ae9d73ebeed7b6e7d4feb3ec5c73b89cd79f370db32ebef6fb6fbd73ebce91da36de7b8bda2d0bda9db9ee33717d5febbedf3afbf9edb16dd3af9a03aad9cf725b74ec5f60f36fe2723f5f76e7b86da0756342f69be8db91fafe7dcf5b3eeaf68beb9fde715ed9faf3fa4da475e727e6ddc16e0fafb96facf9df69bd35d13f9dec2edf739edbb787b (by decide +kernel)))))
    (k 8 12 0x41762736f60f71dd7ccdba273bee2fadbf7cec8ee0bb01a5feefa276e7b73ec8e67ec66ccba65d56dc8f5dfacfa336a5b8eda37647ef5b4fecaf59f6cfd6bd2fb82dbced7fa6bb07eefd90fc66addcbf57f4bf5df693b61ec7edf772bd7afc4e46eb166dfc1ee23b07f6bcfbb6dec1fe33b2ff7ddc075f74d7e47701d97fc4edcf6b7d9ac9ff73eb5e97dcdf65ff2b99f6f3b8eecaf5f366fda7c7399fb1dd5eda6ee57edbb7aeadfe5faabd22fcaee6f2f6de7737d8fd1fd6bed6ee5f6fbb8beaf7eb7b11b94d13b77dcb6d9faf5f89c71d43fa7fdb7f07b95ebe7ea7a73903eaba57edbb89cefb91ec0765feefa276e7b7cec166dd01d47d2fd77db9edf7723d35fb5fd1beb793fe73d49eadedaf4afe6f3bedcfaabd91fc775036d7b97d9af65fed7d95db3ede76b5b (by decide +kernel)))))
    (s 144 (s 121 (s 85 (k 6 8 0x3bf573aeff7decdee6faefa276e7b76ecb7657713f77fae7683af5ba0ed6fdebf13b8fdadee5bb4da57f23d4fdc7e88fadf60b6d7b (by decide +kernel))
    (s 92 (k 6 8 0x13bd88d35d83d55d60d5ba236ddb83ea7fe6faefb52eb9fd6b406e3b707d77cb794beefd83cfb9636f5b83eb5e4ffa974fbf359aff2fb4bea9e6dd2bd52fcd66bd9f75ebb2bda2db76d7b2dee3f705b (by decide +kernel))
    (s 78 (k 8 13 0x3774fbe83d46dc1f507ecff73ca5f6bc65b38ea56df7af5b6debd759f6d796b707d85ccff6bd37d73cfb98770bd80ec1e6ddb5e5eea57d8775db46eb3f54b6cfd58db3f57b735d8cd0b987781b39db77537af5b59fa97627af5b76cc3b5ec85b6eea6f5af0aeddbaf590b6b3f76ebd683eb76d876e7d5edb7763fa65b50cddd42dacfddbaf5a0faddb37ea3650c73b6eea16d876e7d5edd8ed1bb1df76cf59bb42f63badbb53eb0edaf1ced8371dd7ad31a2f2cfdbbafb9bbae7b61db9f57b6edd7acdd987ecfd8cd17d9adacedcfabdbb1db77603f35f7acc1b1edb6f5af2c67aed7f60f376d876f5d59dc675cf2f6f0f6ddd7ad13d7afc76d6b739b (by decide +kernel))
    (s 148 (k 8 13 0x83ec7f50f2dfe27705d9dccff9dec47e0b2ded4b71fd5bfad756741ed2fb1ff5bfc16deb6b5d4bfc8e41ec8e35dcee82ecaedaf707d89d0bd89c9bb83eac760f33ed6f3d6ddba95f61d95edeba7df46ca596fecfd8fcc3b8fe9f751b2963eea3652c3db54cb7b67e9ef61747ed876b7dadfb5e89eb5eaed9c75ebea9b5ad87ee47ae793fad7f6bebd667dad6e17b1fd89db77e6faa5b91cb7b8fec1760f42e67db0ecab723d8fd05d7ac8df7aec7f6276ddb91ec7f5bb70594b6b7b4beb6e6bd1ff8feb3ed6b6c38cf70bd6eec46e17b07f95d55d8fdc16d83673b (by decide +kernel))
    (k 7 11 0x3d7623b0593771ff5aec8f6232d7d636d7b80ed47e3bef5a0feef9b771fd95ea5f63f705b88c9bd8ffc4ed6f71fd8cec7fe576c3b5beadf60bed7b7aec7fd0ff139afb2bb49ecbe6bfade67d3bb45dac756bed7f7ddcef66bb0796fb1fb43db6ee0bb239afec1d3ffb5fdf775bd8ffadf5af767d8fccfb4ddc4759fb05b58ebd7ddfb1db83db6ece7737b (by decide +kernel))))))
    (s 119 (k 6 11 0xf5d83fca757341fe9f6cba6fb1df39cdbf83fb6f66f477e0372bb5bebd7e27701d6ecdba73aad9af3b6df76b7da7ed0fd6ff7d957f29a53a9bb55ec065cdc76ec3ab9a532dfe2770bb (by decide +kernel))
    (s 115 (k 7 11 0x26bb1df4fd23d8eeb6ed4bb1df85dc1ee23b31a1baa5d61cedb86ea0ee736abd88ec4e91eafeddb6b1d5afc36daf6fbb5ceddfe3bf43f8bd2fdbdfad758322edafefbb4feae7e0fb1db85dc16d73b77d9bd1dba1fb3f687f4fd82fa3fe87edbb8bddbf60bf3bd9ad37b82ec3686eceee9bedda5f6fbb5ceb0e96cc3d6edc3697eae686c9bd6dd37b8edc8ee5bb35fa1face4ecbdd5bcb7da7dae6e1bb07d60ca997371db85daf7583b4f97f476e27701b (by decide +kernel))
    (k 7 12 0x187b2bf85ccff62eb0fd2faa1a3b6dbb85ebb6e47b01f89d23d91e9cf60bb2bf91ca9b65db0ee53b05a0bb2994b72bf2fecae94ea2e61ecaee87723b67db3f553a69b9bfc176576b5d9bccff8bca5d50d4fd43cb5b94db0f69fa87a1beb5b5cd05ba1da2f53fe87da1fb3ee476dbb83dbd6d87a7fd6ddbd758723ee5faedf61ebb7e5770197f68fd61faae4aecefe47277527abfb97dbb6daf6fbb (by decide +kernel)))))
    (s 156 (s 122 (k 7 12 0x4df5e7f43da0fb6f653729d9bd6fd9bd71d94dd0edb7b6df94fceee3b725ab3ab9a87ac59735bed8bb439f350f6cf729b91dc1edb7a8dd5afb6fdf36fba1b6b5d9bfb3fdf3a8796bea1d47d987507e87f4ae9ced6becfb83dadf5f3ab5b77dd87647f0dd95dbbe86eb3fde7a9fac371fb77ebbf56f69bd86d1f99f737bacdcdf557b1ff9bccfb94ebbee5f70bb7deb0fe0fac3fa9eca677fadede7713b (by decide +kernel))
    (k 8 13 0x277b13d61c8bb95d1dd6dda37677b19b8cea56ecbf61db3eb5fe77f29baadaa7633496db7ae7a176edb6deae7e273b76b344e85dbbeeabb29f76fcdf6336abd85dc775b730e4eed4edcfaefaa7b2bf91cd7b55dc1f5dfac5f89dca6ea7ad7d89d2bb9bdc46de76efd61ea4f5af6b5d5cddf6d87b5bd38fd366bdaff5bbac59e730ed3b6d7d6ecb597376fb73eb5e73eb5fddf737b88ebb66beaaeedff31d48d35d52cd7b76fae6e336d7d88fad7dafb35b73fc36df76fbd91eb5ee0fb0bac3b23b9ddaf7683b2fda0cbdb52dc4edcfee7d61fa6756b35ed3bed7da9ec47e27737b79dcbf5f735fddf701b83ec5e8beb9e9ddc2f5cfb11f83cddba1ec2e5edb0ee53b07f76fc366bda3751baa596b707f9dec5ee3b6f9b (by decide +kernel)))
    (s 84 (s 121 (k 8 12 0x20ba83d83fbbe91ec7e8efb3ed63ad7b5adb168fec5e7decee95db0ee47b3ba03b05a5766bf6dcb7b6bebbe67cc3d85dc475afefbb59eb3fd6fb13b67ec07ddfacfa236d7b61c8bb5bed3fe77477db770bd61ebeed9fa9bb5aebbfe0ff1df8fcdbb39dcdecdfb17987a6bd5bdc4ee173d7d4baf5a3feb7f8feb0ed87ac5b82da97517ad7b61d11b85ec165bec4ee0fab79eb6edd83eb16d87657b82eb3f5af2d6dafac5b91ecee6dc83d35d0bb5bdb0e39dca6dcfb11d6bdc475afec5b73ec475af6c3b35ebbfe3f56766faeff8fcf5b8fec4ee176b5d8ee9de77ea26d4b711b8fec16d6f6abb (by decide +kernel))
    (k 8 13 0x13fa8dd33fa7e61db5e5cec8fe6fab9a0b74dd9bfc76d6ba9ffa6ec76e53707f47ed1765774dd38d1db8bdb6ee27acfd82ec468ec8fa3bb37b6ddc1edd36c3d82ec2e59ea3e61eca6d7341edb773bd47eae695dc1fdaf6edb6dea475876f5d5cc8fb52eaae5cfbb7daf6f5d61fb5f5db6bfb7ddc37517e8bd6dc8d91fa7dd5cda96cdfab99af256ddb707f83ed0fe0faad96b691d8cdc1f623eb5f86dbeee27a99d89fcded0fab9b52fa675bb6cfda0e977d9fb11b52dc4751b6b5b88ec36e036b5d8efb6fe2f4df603f179f76b9d83fc77e176b7d5fd01f5ae9f754b71db89dc16dcf711d8ee9cfe57707f4bec06db7e91d5bfbd7e276b5d6dcbfd76dbeecb3a91957f17d55ca5f5cdae756fa49a9b2df53371194b673bb1ea97d6fe5fb4dcdbd44ed8e2ffa2764b4dfe53b43b39dadedeb743d8efcae5bfc4ee176efb (by decide +kernel)))
    (s 174 (s 57 (k 8 13 0x26faabd61cfbb3decae61ec769bec06d3fb37f85dd4f6276b7b79dc7fd37b01a3fef5d4debcfe93b1df7adcdee176cfb55ec0694ec17e47723d9bd11a57747d9bd239f76f3d8ffc4edaf6f3daff9ffe03abfb89facf5f7b43b9ad23b5eec17d6b4dfe33477d6fa7ff89dc2edcf6cbd6dd1df80fc7fe3bb01f5bebcfe2372bb67eadf5db296d4bab5f95ec7766f6b7b7adc2edf7af5a53b41a872dfe17713b77dcaf693f0bd91d41b95ec77daf51edbbb1fa8773bd88fc2f68371fd52ec47e7768fbb0db9f623afbb8ccdbd77dae6e3bb0bf89d239e7ae7a17ec5a77729b6bebe75eb70db6ded7ea1eb6f58b73bb7aebcf63b71393facfd4fca5b61dc2ee6f707b (by decide +kernel))
    (s 75 (k 7 10 0x2df573f01f86cefa57b23a6fb59d9adcaf537eb7b8fdcdf603723d88dbced73ad7f80ec7edafaabf95ea0e5cdc46dafb31d76fae6e336e7d86dbeee77af3d8efcdee47b3ba53719d77cb9b6deb9e86dc1edf7aedd6bdc1f633ad7b40ea6fd672dede7767d97eb5fd5721ed6739ee23ab99e7a71b55ebd6ddf713b (by decide +kernel))
    (s 48 (k 8 14 0x33f617f35dafd1ff79dc07627ee7b77eb9f6176f5d98d1ff52ecc688dd86d1f719d62eb6fe3b707f9dec7f5eb6cfd77d05d73dc76e1770bd82ed67e6347ed7bb07f74fab68edc7754b2c68cdac757b39f60ff1db5feb0682dc4eccb719d61fc1f6b3b1fb7adadf5e7edbd79d07b83eb076176e7b8edbcf63bb1ddbafc06dcf713b40dcdedafafbf91ebcee23ed7d73d11d7cd239afef3b82db0f5e7ae79df476e176d7d88fbefddfaefd73dc2ee3fad7f73d05b89daaee3bac3a3ff05f9bec8eaaeceee0f6c3d83fcefe3b42eddfb0bf9becee83dc7f56fef3fafeb5ee0b713b94dc775cff05f89eb9fddf406ddfb13f76ec66df771dd38c95d76fc66ddf41ed736e9d82eac760b44f51b6b5b73dbe75eb70db (by decide +kernel))
    (k 8 12 0x203b0da53ac3f91eb6fdebec5b8cd3bd86d2ba3fb23db0db0ee23b3bda7d23b8eed3e8fdb6ee87707b6decafddf71fd83d3bd61d11b83ea97663446ec372bd62ec7edafb2bf88daaee3fb11a47b3ba0f729b80ead75dff07b80ec7ee0fb19b9bdbcee33ac3f73fb0f587b1fb91eb9ed7f711d5cfbbee8fb2bf97d11f88eaafe1b48ee5fb19b6bdbeed57b299cfaf3a53b07f61dceee6fb0d91f2de55ec369decded9f69bd77dbd6d9faefa77ae7b5bebbfddfb7db55db9f59fa87f4dcf5b8ccefd43eb9ee0baf3b80dcdedcfb29b8edc2edf7ab7d79dc7f65f3cfe87b199db6d7b9deb776876f3dafd9ffeb7a7fa0bb1db8cec06d7f719d97db9ed73afbd5bebd6e87ab7f85daaeddf713b (by decide +kernel)))))
    (s 75 (s 183 (k 8 11 0x58ec37e57ef5fa8ebb7e2767fd8bec76d4bb3bf4dd01b89fc77627407e476e7b95eb0f633247ddbecbb62e9ff51fac3b95dd3f4ff50edb7707b7cecafe23b07a2f36ee273bee57af5f6dfb0e89ed47e8746673dc7f587ebfb8bebbeddbb19f76ecbf5f339ee236d7b7ddc7f56b33ea6ec7f5eb711d4ddadee57aa7f7dcc3b8bec1e6ddb0f5f73bf5b7713d88c9bb8becafe3f44ea9da06e3ba81f80fcaf6236fb9dfb1df6ddcdece7b3b9afac3a771eed3745f60f36ee536d7d6beaf646eb0ed2b6c1d46fa567aeb5e5ada26d576f3b (by decide +kernel))
    (s 210 (k 8 14 0x163b1df88d07f6dfbd768bb119b7b01b77dbb7527ecbfa3eb2e61dd7f5eba73b61cdbb83dcaee57af5f5ceb0fe57f5fd65dd7f58ba9fb6ddc1ee87b07f80ce7b91dd6f60f48fd9fab78d7f01d4ddc7ee0fab7d77dc0756ff1fb95db0f63fb01a2326eddfb1df6ddcaf63f477ea7681b80ec4680ec1e88cdbb9bdcd760be7bf61ec7fe2326edebadbb94dc7f56fb1ff82dcaf6236abb79da3f65febf91fb05f8cc91f79d45f9bd07b8feafe77d45f61eafe77d17d91ce7ba7dae6ddfb199bb43698dc7f57f3d6d57ab9a0bec5d88dc3695ecbe8cdb5edf7723d76fbeea8ec6676fb5ee6faaba5f35f567a9bf55cb7b8fdbcee9fb05d55fc3697db9ed57b11f7dfc1e48eaaf63fef3b5bfbd6ddf713b (by decide +kernel))
    (k 8 14 0x10dd7afc4e80ec8fcc7b17937b2ff80dc4edcf701d88ec5e6ddadf6276efb95ebe76c3a719db68dd77c99b65dbd754b23677cc5d3fcef8e768fa8beefd8efc8ea1ebe7e77729b48e9ce86db6ee0f72bd4ffbbf657b1fb5bdb3e52ec07e3fed7a03b1ff67da6ed37ac3a47b13a5735ecf76efd83fb6ed87b05d88c95d3cda6ed6baeff8efb6ed37b1ff8fec77e57753b40da275afacf8e7737b39ec1f677713d39fc4f67767bb60ec17e2326ee0fadbb94dc475dff2bd88fb5eddfb13b55dbceeabaad91fae7b6bd4ff61e9ff627745f80eae6e1b56f52735ee5f693d97eb5fe0330ed7f72fd6bfae688fcaf5afb2fb8cd9ef623aabb89dbbede7ac3f77cbfa3f6fbb (by decide +kernel))))
    (s 48 (s 119 (k 6 12 0xf5d7cfd0e95ec1fdb7745d41faae8bd01d8fdadf657f37b7ceaafe3f35ee2faf5b79db5f5afb37b8cd1f973b17b7ddb3f6cfea18efaabfa1eb9ed4beb7bacebcfd6fe5fb5bea6ee6fb37d94cb7f41dbd6e176d7d5fd13b (by decide +kernel))
    (s 121 (k 7 13 0x117d83ce79b733e8feb5ee2fb23d8fdadedafb2bf85ea7edb70ef59fef9d59db3f623b35b7cd65f44ccfd95fb3f66b74fb45da9f56f477db7665b9bdb3f563edbd85cb7b85eb0ed1baa596ff0bd61d8c6d6bac38c7b37d3edadecab723d9bcc1b5aec4e59eade7adb0e2bdc4762f46691ec5e5bdadf5cf42eccb729b61ed8754be6ff4fd35d61db9edebb11d61db3edebb23d73dacf62f70bd35fa6e59e9bee8bb23b8fdaded03753d45c7ff89fb9fd6f44f62331763fea5b82ebe6daf6abb (by decide +kernel))
    (k 7 11 0x8eebb695ebd6e274bf647e83a6f3d7d6fe83d97d379ebecfb85db0f687b43d9bd0bb67dd0f647b01b95cdbb91eb6f687737d67fbd7e176f9b61eb3ea4ec77e87f2b9b76e9b67ec77d2350f57ff2bf6bdbb6e0f671d8ee9fee2f477687f43dadfc1ee77aa5f8cfc06e27701d80eaff5f3743b80ecd6e47707d37ed27e0b771da1ede7e6f701b8eeacfe0b407e776add3ffc4ee176e7b85ea4661fc4f67723ea1fc6673dd1f587b07f95dc065fdbb7623f199af6fbb (by decide +kernel))))
    (k 8 13 0x7aed07647f379ebf0bf85ebd7ddb32ee0f6bfd61fc4e6bdcdf59f3b75eb2dfe2f6f5d41eb1760b72bb85ec8fd9f707b6ddc2f523ec3f61ec1fd7f747d6bdbeee6faa7f61fcaf54ff23d8bebd7d5766bf85ea6ee3f6b7b9bec8f60f6cfb55ec7fe272af4ffa9f983f11d7cdcdee576d7b79dc6760fef3d8bdadf603f25d8cca5b59ec07e87f49dbcfc07e6f6b5d6dcb3a0f71db85dc3766b42f59f767d8efc07d3f6c3d7dcbfb91dbef5afe7ff8eeaf76036bfb89db9edf3b2bf41eaae95fb6ee6fb53a0faab93f4474e34de7acb7b5aeaae6bdcaede76d7d73ecdee3347e5cec5edf769fd55ed4fdbbb43b55ed4fe875d6e23addfa6d59b5bdc47687f3799f6e7d6ddcd7657f43907f37aa7b75da1dc77d6ff93d5bfe2ed576f5b85dbcf5afebfa276efb (by decide +kernel)))))))))))))))
    (s 96 (s 138 (s 115 (s 141 (s 107 (k 7 10 0x45f517acfb94d37da4fcf7d5b446d03a7fd56d1d94b707b77ea27e3bb11d6ad4db61eab7dab22693ea76e53709b7ddd37553b17b8becee83dc77e3ba7d8bbaa5a9b6a9d9efc5ee236f5b93ec662efb6f503b09f2edcb68ecb5b4feadf63be81b28eadfe13f298bb695b8ee9776336a5b8cea8653d1dd4fea9683d9fed5b705b (by decide +kernel))
    (s 72 (s 75 (k 6 10 0x8fea7f59f44ee0bb13f47ea7e83d98ed13acf913a45b44ebd6e27a63b1cebb7cd333f527296ce3727b82ea9e52ea4ee3367dd55ca791344f57ba7da136cfb77dade (by decide +kernel))
    (s 57 (k 7 13 0x127d5fec4edf3f05a0facb91fa8fd65da9760f639b85dbe759fe81d5ecbdd7adcd7627739b53e9aeaadbe759fe8f99fa6bf2ce9964eda7ed4f076e6bad59f3167cbb277d1323f59f639b77daaf5f7ea7d67fc4ed7ba8ff3ee9964accfb65d98eddba93d5ffa9e4aea7ecbb66988bb17d4edb3e5edc5f5d3e5d93bf05d65ec5ed9f62dd2bc4593f1de5ffa4ed4b671b44ea9e44ea0ed13a93a276b7b (by decide +kernel))
    (s 39 (k 8 14 0x217b07d85fade8ed98f56f24fd1329e3be8cfd03b19f77c8bb7ccb78b7709b53ec2e97eadedeb73fda5d19d91dc1f56fb07f8edc17513aefb84dadf5eb763b25dc1f63f18e84ec66d4baed99fb07fb1dc2ed6f4eee6fa71d8fdbee4ffbe7693afbb7cea77cabef9d38dc7ee8f6fbd7decdee3b741d82c9ff94ed2fe132ff60b755b7deba766f71dbb9da4f57feefa3324f5f3f37ba4ec5e4cc9df5ffbeee476f9d85d0bd5febe6e5b6fbd9bd1fa9769df37eaffd9733ed3fabfd5bda26d97a93bb1dc9ed57b41f7cfc1632e9afd3fe63b45e9c7d3fe9fd38eafeec765dd44c9fa8f727b4eeaffd3facfb8cdcd757feefb5fed6e44fa9e3eea4ed6f713b47ec1fd1fa63f93dbe74fb24e8cda9f56f6c3b (by decide +kernel))
    (s 12 (k 8 14 0x3d7617b05a776b7d61da7f57f18e94ebbed27b19b89dbd756fb1df98ec2fd43ab7b7add8edebaf9a0b4eed6fac3b4febe760b1c6ec7b479f3f19b94ebe766b6efb89dadf63bef9d9cecc685da8756f6f5bb1fc674d7acf8df27e85dade9dd98f57fb19b41eaffddf6a7d49cb7b89dadf58779fb1bdc775f3b0b96f3d6d97b05d9bdc6760f73bb8ceade61daff68fabff4fd19b5fea7e5bdc4eeaf6f5d98ec5f53babfb52fbd638da0f56f73bb53eb0ee7f68fd4fcc39572fe4fea3e55cbf9176a196f3efe2fa6ba47b178cba5d97f69db47e9ae8ce976d3f33ee27b41d8cc71b49dbe6e3baeda17671d52fab674fc4f6536add49fc66e0b727b (by decide +kernel))
    (k 8 14 0x4775eb3d76776b7d61dbe74c73e766be45d38d29b77da4f59f466e276f5d76eadf63b6bfd85fcbf56f6f5bb1dbe760b42f5eb73bb5beb0ed43af9f82c9dd5ffd1f5f3f0599f719bb0eca7df3b35b77dc4eddbab7db1fc76cdfaf9d77dcbf56f6f5b9bec1e37ea7e85fade52dadf5eb73bb82ec1e8ecc3b5feb3f53f18ee8faf9d82d35b8cdade44ea9f66b2de9cda7e77dc4ef3f637b83ebef6636f9d85cb79eb707d8cec2fd6f296deb4eee0bb07a63467d6f30ed7fa9f97faefb77ea7e5bdc4eeaf6f5d83ec2fd6f297deb4eed6fac3b9fdd57653f4bfa4eb76ddbaa59d36fbf7ded2fe3bf49f52eba6deb66fd47c6bd5fdbef6c7f1d8dfab797f5eecbb6bfd4efa4e91dc675dfe7193becfd4ada7edf368bd67e976d27a6babfe8f93f689a0b727b (by decide +kernel))))))
    (s 86 (k 7 10 0x24f5dfb27d8ffbe6d9f6f9d47c9792fa7fd77f8deec7683d7dcf9a4f73b957693d4be98f5f3a4bb3fdaaeddfaf9f4bfb3ee276cfd9cea3edf7b2391fecfd47ea76cc7727b7dea3f6271f7df3705a336a7d82fa2e2eea57d276a9b93ec7fdd31f76276f9f2eea57e0b73fd8bccbd4acf9b7dd9fed876f9d9cc7dd85ebbe3ec8fb67d9f751fb0bb3de9de38da4ec97b25d7cd27b84e976ce3a81a73713d77c6bd47d07b67da3f5f730ecff6a5b (by decide +kernel))
    (s 79 (k 7 13 0x1af4e3f3df2efa07d2b3e74e3e8fd5afbe7e4f6f9d38fa075df6bfb4edaf753ba9dd41d97763b4464efafed6f1cedeb68fd6ae9aec77a61f19fc9fcefefbf83ec1f63f256cef1aee0fa95d8fdb6ecff68fd93eb2e8bfc4f5d3b19aa36f9a0b671b26e9ff4bb67192b693b8be9ae74c2dd35fc5f5d3671b41fc5f4a31c7d1f6e9d9dfc2f62f681b74ec5fcc3a77b2ee94641f92f4a323ece36cbb9deb6ed3b733d65ecc7e176e9d76d07b84ec668eed46d17416d9f6a5b (by decide +kernel))
    (s 65 (k 7 11 0x22fabf8cb2afd3be959ab0cf4772066aea76d2b2f6d7fa9df5bc9dd89c99b8beaf6d33b55f34dbd6d7baabd5bd13b4cec47cbbab7b7adcbf5df2dfe27eedb3feaafe27a99b4ed9f6d1facbd37da3f4df2ae9ceadecd767dd6dc7dd45f99752b695d00d9f749f65db5fea3e4bc7dd8ed35b37c73b7ce9c65beafe3edce6cff64fd38fc5e2ceb562ee9ffddf45ecef6e9d47f9fe83fb6eddfa7dd93ec5fc9714638da3ed9773bd7cea66e73a2db77e9f7d1f3a68bdafed3b6a5b (by decide +kernel))
    (k 7 11 0x3ef60f2f757faabf4ed9a67ad9ff53b3e7e27eddd4cfa4e49eafed7fa8fa23a7fb55dbd6cfb727d3fcbdf93e9fe4edb0ee0ba5dd47c8fd85d9cf4af1de24e9bed9f23e38da4edebb0bf1ce9c6d3b6a5b9fec47e7facbf2eea068bea96d7f749b7afb2f57f3d7e6367fd5fcc394b4d7e5fabf96f6f9f5fed9f673f2fb7adc4ee77aabf52ca5d74fcd6d4bb0bb9fea9fd7f2dee0f64bb (by decide +kernel)))))))
    (s 147 (s 133 (k 7 15 0x9bea9763becfd41face9bfab6dd369fd9aeab7d0f69fd56ca5b49eaffd43acfb48dc4ed1fb1df4fd47d40c6ba93f5d8b320e5eeab6e13e7db5beb57e5baa1a13ed5d6eda76d3baad927691b9dea2e74c8bd49da57517e8bd41da7e8efab63fda96df7699d74d4dd98d2593fb13b55dc9769fa9ff5fd13ba9dc4f5ab6edb89ed4fd33b41fa6d61b88ea67ddb2565acbdaa7ab7da0fd86ec769fb5fed3ea5ecb7d67a8bf5bd41ba4fd86df7ae9a93f37b8edc4769fe9df6eeba64cea96b0db2ee1f6f5b (by decide +kernel))
    (s 125 (s 166 (k 8 12 0xc3d48ca59ab427d23a6f9afa9193fe998fba6ff61dd1ed07a9193fedbb7cda576471df5afe9fa276add52fab752b416d2ba9d95b3e6ce36d7d5ffab75af23edafa9fb31db5756f693baae9be4eebe765351eeab246d3ba91f52c9fb7ced3f68355694dab6ddb705d4cc9fd48fa77ddb749d84fb56d136b5d55fbd63ef93752b22fd4b69dd61d9f74fbaabb7acc38b36b7d4cc7df55ea67dd31be5becde84da96d0769dd55c73f5bea96d3f69dd52cf9da5da7f527166d27ab7a6feb5d94db5684db5ed3bac3f3ec5df55eb0e34da3f557296d5b67fb (by decide +kernel))
    (s 116 (k 6 8 0x40ea968bfbe754bb1db8bec77d3b761b9ded1f5f36edd56d05b56ea5652c9da3b745b52e9fe9dfcef60b663d52ec16d5baa58ff6898c7a9db8edcdecd3a93d4eed86d03691f4aed8f66f2b6d87729b (by decide +kernel))
    (k 8 14 0x8eea9644e9fe6ddca76dff33a47705d52eaa63fd1db49dc1763b247653751b3eea6757b246d4b22ee0bb1dd84da86d23b29f44ea47dbb749d80dc8f693e7dd52c7fb54d23da4fadee13731da8d3b95357756ff3ba63426e03b3ff8cddaedab66bd61f9f7567741db9ed1ee2f3e753bed5af3ab5d3efab67cdd86cb36c3d37d9f7587376e8fa939b7167d5baabd41d89edf3b1df6bed2ee93addbc9dd7ecff705d4eea66d571ffcdf25f513f05d6bfab63fdd06df3aa5f3ffc5eddf693d76e9a62bea96d2732ed671f767bef9fa4ea8761373dd7cdd86e97a9df90d45b9bcc3b84ea97d133775db6a5d49daaed1f699d7cea4ee3baabb7cec5fd4bf09d8efcf75f369dbb0dbe74fbe99d7cfa76ddb24762f2ce8edd16e03b2dd84da47517eefa2f58ed67356d7f757b (by decide +kernel))))
    (s 137 (k 8 14 0x5376833e6a3ecd761f69daa7691d7cfd1fdaf4067aebe640da875f3e9dba2dab76af55f6c33e6e9bb09b94dacf60bf0fd80db56e1fb018fbea595bb019876d5d52ebbee53ad59f3a9db4fdb5edeba9df3eeb57e036b3badd9ff55bea1d56fa1fe53673a0bf51da0ea77d3f70f9eb69dd80db2ed6faadd7cd9df587ea5b3ffc1760ba89b82ebb6c7fb0f9afa7fb2bdca6d7fab5d44dad75276ed9036d7d2eea4e48dc17dafab3a036d5b59ea7f653ed7b43e9974ff6c3b7cfa7f567b0fb7adaf766bf23d5eecbedf3701b4eda2ee0bb4f923a9df76ecd68fdcc64fda0f59fe8bd5fda5f63f3bee3faa1a0bef995b709d7cec7ed3f763bb1ea868cca58d3aa1f50ea0fddf709ba3dde766bb31ba5ecd694d9f7693f41f7ada7f5f370fbbcecd7d6fb1ff6ad9df6a7b35fa2c7dbbcfcbee036abb (by decide +kernel))
    (s 145 (k 6 9 0x23bb1dd4fc8bb35e9f64cfa77e1f6bdd2aec464cda77d67711d5ed09b5feaf7633a99b59fc4767b4de6dda76d273e6ddfa8bd77fa76e6f22f533abd9ab1aed676a5d84e9ae5eda9766ba6b97b753b9aea6763b699d88da76d97701b (by decide +kernel))
    (s 109 (k 7 10 0xe9d52fb2e52ea57d4ba77b8fda575af6cbd3bec7eddb691d6bcd5f6bea464adad644dd4f51732e6bd1ff49d9c752b357513693a3ff53d45c9fd44dc7f5174964edbbee136d7d3ee9ffe6fab5a23b37d94dd4e96da76ddf6abd3beaafddb71dda9c81f55c9fd6bda4ecffa93f3fe9ce4fd947dafe3bd96ead6add9ded67276e3f6f9b (by decide +kernel))
    (k 8 11 0x29760bf01adfb7f93bb01faddc5ee6ba9dfa2ca5f80fbd687dd17603f0ff9bc9dd80fb5ed53b05f7ccadd82fba6ce7af9f80d25b8fdb0ed17b0f9db24e52fa47527a99d8cc9db52dc06e03b11da0ed27d4b70fb7adaaf69be9fa0bf53f94ecbf6b7717b5eecd69beb3fea7a9db52dbbee136cbd47ec07daf45ed1fb0f957a77b28e9ffd1ff05f4aeade5be976c8f3e6ee3a87a23f25a0368bb8fda8755bf09f92ec06cffb0fb9bed2fe8bb37ad7709d80ccbb9beca69aedaee5f56ed17701d3bfc2753bb01b87c7fb87ec7eadc8fb35dbbed87733b (by decide +kernel)))))))
    (s 135 (s 133 (k 5 9 0x91d82eba6d97aa5b9ded6fe47abdd92dd3ed67ebdd59fa3ed4bb61997ebdd4cd178fb1f76776b3b4edd2f50fecb9576f5b (by decide +kernel))
    (s 137 (k 8 13 0xc3d82ec6628ca7b7cec6667dab7673eb7d4fd9fedf3ab7f4cec8fe4b4d62dd4bb8feade8cd35a776c3d7aebe65bda2eea76b3da7fa269dfbb7d6fb3b9d375bda9d53db6fb2eb0d35b82dc8f5dbe9fd61cadb56e95ed6ba9fd61cadb40dbe6e53689da3cd7da0dca6a9cbdd9cfcd7e33406dab665d61fa96b6eca7e73b01ba5ead76a74eee73ef9b9adbe75171ff5f3f4bb91ea966bdbbee6bb01fabe977d3f3e6e3369dba0ed07667f61b16fccf697691d50faa765353fe53a89b3edcd6ddbeedd97d4bd3ffbbfe97b1f96f741b45eadfd4baa9b8edbd6e83b4bd94dcb76533bfd5354eec3b29f9adc16eafa77d77e9f6d6b735d3efad766becfb77ec7f6cf4d6d3b739b3feb2edf36bdd97fa7766b6a5d9afd9fcd7719d6afbe66aeaf6bcf9df4d7a77d17e98e35dd2ecff767b9ad9f6d6fb3bd99d39f9adc7ee036abb (by decide +kernel))
    (k 8 14 0x9ced1763f739da2fca66bd9af653eab8d7a8bb82ec6765f753b83db0f54baa9b7cea97e33705d61fb3f53b296e6b6cbb67ebbf53b6a5f45ea9ea5ebbee03b19f77c3bba2e9ffd4f5ae77f9efe53a9df3fc23d6bda7751f68bbb9dc1f54f1fe5bcf9d8cdc174fbb4fd4edc96a5dbbecd767fd9afc6647ebbed976c3b99dbe756f4d763feedd54ecd69ddc1ed0f707d98d1dd43d9df59747fce3a878fff35d4edc1ee776a5b4ae9ffd3b4c69dec1ed3bacbb4eea2677fc6629e94f63f6cb8ff68fb61da9756b4a752b729d2edb574fb65dd9efc066afa26d4ba7ff80fcd7e6baf9a673bed3b6d7b6ddd2f5af4b75afeeff4efcf6d1fa9da3f6c3d7cea77e73ad5b6bdc06e97a9dd65daa644eadedeb723b (by decide +kernel))))
    (s 153 (s 133 (k 8 17 0x27f55b10f60ba93b76d47b9cd05d47e90ea5cedb9ddd3769bb47a6f767db3ea7ed7f247523a9fb48ea7752327ec6f74fb6aeca69dd9ff493b3b93f673b7dda7753babdb48ecd640ecb7e93f2591ff75b5efa3f60b77dd3fc9da8f296ea7775db8faf7e8fb05b9bda7757b2b69cd29b77dc26d97a95d4aebb753b691b76ea1ed3f76fd5ffa775df6efd56dd375f7f3193f763b52ea2fddf2974cfa91b5fdcdf613a9db48fa964fdd1eddfae9a73713ba4ede6b0fd07d9ff4dd4cfafed7baa591f753d34ed06d07abf923aabb45da9767769fba6e997e23ab5b9bebbee9bb119434df683753b9cdbd6e63aa5d74fcdee273a7627eedb45eafe39ed9fe1368fd45fc2753f6a5b4aea2fe9fa7391f74dd9cc9fb48dbeee63aa9f74d399eb71db (by decide +kernel))
    (s 140 (k 7 11 0x9aec2652fa7754bae9f82ccfb4eecee3eeb3fd5769dd33fa2ed1f6c3b9de9c7ce7297e0bb09f6bd09d6bc93b6ddc07597b63b48eab674d35d9cdd16e73b37b61dc7ed7bad5a03ec3d9deb5edf3723b30ea77cb3e9dd8fda4f663705d4eece7dab709b9deca66bdbeeed7a8bd52eba6e0f6fb927aa5d56fdb7e6bf5da8f705b4feb3ebbfd0767b5162cdaaf65ff35b7cdd1f557b07f9adcd768f4e76cf4d7e9f69fb6aecefe6b2fed17b35f9aed9ed57f35d6adcbee03713b (by decide +kernel))
    (s 154 (k 8 13 0x52ea8757b729a27f4bd94c9dd74d4999facbac3747bb0ed1f6c3f4dbafda2f53b32f63b59f6736abb97dc4fe3bb1dd4edd8f63b586ea747edf36c3d8ffdf7613b41a8b729a27705ba2ecef68b2af68b30eee76d7d8ed2db82ecbf5df5f6e3bb45d54d3bb65dc175afb5bfbedc7f6776c3b8bdc2763bb61b84ea97df3276d13ab39ab723b3eeb7697ed174fff79f97f9f6e73a9fa8ba7ff97dd9ee8bb61da2d73b52ed27e5b71fb55dc2754bf7dd5acf9b4edcbf677add8ff6b5d84fce6bed9ff6976d5b89dc06d3baa5f80fc27e8fb4bf49ea2ee772975bb3b639dd6f517e9fd49ccbb67eceee536edd4eda976cff47d45dd1f48f4bed9f2feb3ea7ed57713b9fec07557f3ba03a89a7356ed1f6a9d67da2f53ba87f65dbbed87707b (by decide +kernel))
    (s 91 (k 8 13 0x2efa77f59c73f80eace9dd9ff5af75bd9bfa0661dc1ea7e99fd07357513e93927b09b48d9ff5dbb4fba2ec075ab73bb52da076532964febbe44fa7f52767f9ab6d7b7ddc275af24e7dfbe639eaf7677356e03723b5fea7e9dfd8f5673a66aece6df76ab93faa5d48d058d7aa59f36edb82e9f74f7f05a134a6cc7b09a034166ada26d23a9ff49d99ed67ad5d48f9f645daffd67a8b8e7a6bb4fdc17587a8bf9ce9eeeb74a6ddf757b35e9cfd5727f5df4a6d2f6d7d5fc6bd3efcbeccba818d719f5072aecef66bd3bcbf8cfe839af22ed4ba83d39da7ecff713b (by decide +kernel))
    (s 84 (k 8 14 0x61ea666ecfbd8efa0e76d9f7d87b05f7aea66d2b705d83e95fe5368f95b67dd76cfbdbefc076cf6cfd32dcdee3fb078e7afbb55d9ff4fbeed91f6a5b52ebefdab6f5d80ca5d80fbb75eb729d82dc4ee6fb3bd9bcedd55fa964feb5ee8f76fb52eafedafb47f9dd3fb9fea7e6bea3ed276fbb94eab7623669d3ecad9db707bb6dc175eb2b760bec3f8fddaf66ff29a0bf1dd7adc4ed4baa5d9ddc4e41e9ced4bad7b3ff9ef53f226d4baabf6aeb5ed276fbbafda674ffaa5b94d05d76c7dd76d45f52d9ced9faed94be8fb6acefb (by decide +kernel))
    (k 8 11 0x20bb41d43ec5ee473d6cfba8ff67fc0762f276d4bf09ba2e9fe6aea9680db5fe5fa87da9dd165eeaf753bf45b94d17b84db6ecffb05d94ed3ed3bb05a531cee1372dd28fa77dab20652cd7b7ddcf7697277d4f3e769fabdb80dc17613e91f4eebe7daf68fd97fd37ec7af9b82d01b8fdc275b7f01d3cd7df6dfd17603e7bbadda974cfecbb8bdbb74e7e77f43ccbfa0ebb768f4a6d17707b61dd07517b2fb7ded8fcfbad78e3747b6bed7fd7fa7bfa3dbee39d9f75af58767330edf3f47f5eeaf7673745d7cdcbed3b705d6adce75afb39afb6c3d56fbb6e83a9dd50dd9f613705923abff7ddd1ee53713b (by decide +kernel)))))))
    (s 159 (s 133 (k 8 11 0x59eba682faaf653b05b56ea7674dc1edd3ae9d9bdbb674ecdfe0bb29b83da46d57b059d341f5df47760bf37b8eec7755bae9b82dba76973b6d576edd6adcc6d97aedd98fd4fe0f6abd6acfbb9dda96dd3b31f8cd31d8cd4fb43eab7dd3b1db9bdcb76632afe63b53b40ea76adeaf6e73735da3d3992367dd96fca656dbbee47aa5f94ea46d57b31f52f9fed13227653f23a9f6d5d94d3bb49ea974ff649d9dc9fb39dbeee13731d83ea7ee5bb2dd3edce6d0fa73abbacbdc1fcc6e63ae990371db98ea0750f6b7d50c73b9cdcdee73b39d76da7f6c7a879434e6e47699d5ffa0f5676e9d9bdc76d3b6f5b (by decide +kernel))
    (k 8 13 0x153af9d5bdbbf663709a3bb1dd43ec26d5771dd9bdc1edd3b05a03477e6bb09b8bd9ff4dfac3b2bea4e80e9fee136add83ecc6d3fb01a1371fba9dc2760b3e753bb01b82ec2659db6ed53b55a33407df332ecffb35f8cca994ba7dd54c89b4ed09da2eca629dcd754be83b6bc7fb6ddb5f56fea9987707b83eb5e61ccbd80eaafdab546d53707dadfc176e7f1fb4eed1665db0e9adc5ee776a9d41ece7daf3bed53b09b53e9af587e9db77fade61ea775af719b7cdbe7533b359f3466dafaefb4efbbf513eb39ab701b91da074b335fd3baadf61dca74efa89b98eb5f65375bf61edaecff673d84fa4758771fb37eb5e91dbbed4ba7bd44d9cf5eb20f4e7f3b94b6add52cd7b56eb0ecff745d52f9df5576d59276a9b49ec17e132f7613f47f4efa4e91dd37677f41d83fb0f6bbaa5ba6dd16d3ba7da77aa5b6adc7ee336fbb (by decide +kernel)))
    (s 165 (s 133 (k 8 13 0xfbb1393babd8e7aa59f7709b4ced07e474de7ada5751fb0590f709f4eebb640fa567dec27d3be8fb52da7ed2ba9da0babda13731d7afaff627707dadc89d7dd94f54f22f4f72fee2764fb8be94f60fabfb89d99eec76bdd6aea967ddc27d7bb4997baedd3edd36a9dbd6e7373bd9ceba689d9075b75876bf709ba3da46e77a4bd82ea1ee13681d53cb38d7aabb89dab6d23a9d94b2ff4dfabff4efa47d4b4eed3bae9f89dd8f513ab3b39dbeee6fb31d94fcdf6136e992368fd98cb390f731d55c95d47da96e0b6bfd89fc1f54f2675d344ed3b6bfd55dbb6d7fab3a73b2dac369df5fec4e55daff62fb83b9ced2689dcdedeb71db (by decide +kernel))
    (s 91 (k 7 12 0x11dd84c89f4aec17dafe7fb6bea27ce7a9ff6bc7fb83db6fccba919aba9ff49d05d4aea7ecff6d7b9bfca75ab227dafa7fb9ddbeee93addd52c99b7cec7e94eb5655c7fb55e9dfcfba7ff5fdcc7663ae9ba4cf9a3f667b8edc1756bea5a3faefa0bed5b6bdc7f52b42760b356d17aa7b3eea4ed23689d5ac9592baed94b665d6afa4e48d9ff5271ced3f713b48ea67527f45b7afad75f3723b (by decide +kernel))
    (s 154 (k 7 11 0x109d67ea96cffb2f93baa5f9bdb6ed4bb01f61fc075af56fdafb5bf97dc1751fe93b84ec07e13b2fd8edc1ee03b5f9df35ecff6dbb8bdca769bebdd9cdab755ba81ba6d5ff82ddd769bf39a03739da6ede6e934e763b6f9b3eea97d17b31f40dd17d4bb05d52c73b40d37ba4ece684c9db45eaffd43b53f67fafe33d9af5df25eefbaa5da8da8676eaf63ef9f754b7a3b33ea96afcbf9df22ecff6abb83dc4ee27b3d9f3f53d4efc4f5df356e03723b (by decide +kernel))
    (s 84 (k 6 11 0x203a9994bb05b7deb0fe23705d94da574fb12763bb67bafec7fcfff3bb52d99f533e95f82eb76d3fa7ff49ca5b9bdc4f5bbf29b39da1f5f7aadf34dbef4ffe7df52da3eccfaedf3efb6f60bb13b8efb6f60bb13b80da96d57713d82fb5f5f76d5b (by decide +kernel))
    (k 8 13 0x82ea97603717987f1dd8eec06e3baf9b8ffcc7677297daf41edb76a5d76fca76a7416d4bb1da036a5d94c79d5ad1db7cdc0763faabf8edbd6e27673d6dea7e49d05d40db5ed2ba81d56d99753b6c3b7ddc275afa77d44d09b84ec1761335ecff717b80ea27663687d88eaf75f3586c9f689ae7a8f9afa9df61db0f68b7538ff709b8fdc27663b61fa2cc3ba4e9ffe8be9dda2e9fedaf717b37ea3fd87f29d6bda3f587f31da4cd7b44dc0755b30fd4bb75fa4cd7b3fdcdedf76dbd6bfa975ab35fe03749d4eea66e93a87d4edb2edeb723b7ceb566aea764cda0754b227557e87b4fdaff59f4c768358ee53a81f7cec8ee7369dd5ffba75f3b39b50ebe7e0b4a6edf689d5ffa9eabda775871f74d733eccf747b48da0754fa7bb43ea07d3b30ee13b05a0f2aed5b729d3ff99750faa1b4edbe7e53b5ff82db5ee276efb (by decide +kernel))))))
    (s 133 (k 7 11 0x2b766bf0591faad9db73bd74ecdee0fe8fd7dfcef60bb83a6f707b48d9ff4e7a8fb83ce994b71dbb0eaf7633f53b39fd1fe6f53f647f23d39fcdee773eece7b3dfa3fd3f677687d56fc769bdc16e13749d96fc8f683e87d74d37b9dd6393f73dd9cddbf677f2ddb3fd3e4ed23ba0eba647ea1e5be956f07ab7903749ba0eba691d5db9bdc76deb729d9cfc8768f6b7f94ece66eed07e771afecf6edd5bfb2e74dcb753bef5f76cb3b4fdc27673e59dafec26e77739d56ce9d4fdcdecff713b (by decide +kernel))
    (s 145 (k 7 10 0x9bed27e3bf099af21f693eb5d59fc26daf18ee03eadd44c939f7e65d47d01b4aea9647edeedeb6a9b52ead75ab407e6faf5b44ddaf6b74bfd4f701d7dc93b5bdd2766b52757b69dd4cdd3769344fdab729d56faf689eb0e4edbe6d27a99d5ffa76df7719b (by decide +kernel))
    (s 137 (k 8 13 0xa3ea27d2722e6aedafe9fb5bb80eceecd7659d7cfa77d27466d27aa9b21eaaeadcdd9afb01a13701d82ed76d5374dd6afc07df3466e8faa5a03e3fb97dcef5f72474fb56ed13ea78e7a918fb24eddbaa9b52ebef68f6a79afa9194b35f5f3e7db49dc66d7f709d55eaa6d4bb51f3eea968cdc276d7efbabf6abd3efafed176cbd5fd53badeb5fd3f6a1dbdfa2f6f7ea5bbdeadee0baf99574875bbb1db7ddd7ed57acbaa76f9d6ed09abff05d8cfdbeed7737b6bee37e53ad5a334c76ef76fb98ed7e1cea7ea3dc67503659b5beafe4feab6afdc26e7767ddadeb2e7ceaa62cdd86e03b39d7adb76d4bb39f41fab66aec06e1372fb3fdb576b7ea7a83f39dadfca6d07b31d5fd9fe4eec1684d6bb61ea7758722ee93b8b8f7709d55dca7eb76abdb1fbeee8f699d4ceca7eb7e7bbaded87e53b09b45da774ff2aee5f6efb (by decide +kernel))
    (k 7 10 0xa9d8cca5d9ada2f69fe8ff47e98fd9fa8faa7719b94ed3fcdfea9b61da774ffe9fd6bea0e3fdd7edb7701d83ccbdbddaa7e0fac3d80dc169adc5ee77e7fd8efd4768b693d77d3ba2f681dadeb0e5bda3e88ea76d1fa93b61edae37ed9e9dddbfcc7b21af7ed7d45dd7ee9bb21a83b31b77d9fee6f6fbb (by decide +kernel)))))))))))
    (s 119 (s 101 (s 78 (k 7 13 0x3d755ba8395bb0bd41da1edf7ac3f43c9fb84dc0756bafba13667d4fc918e3b31a57f37d95fc2ece3a9fb41dc27d9f67dd55cc3b52db0f5eb266e4fa83d4aca1d48dc26e1fb0bf5afbd6d7b69fdaacc3d55fa8696dc1fcbbb31f91d0bb44e99632ea46d4b27fe8fb29d93db0edf76edb (by decide +kernel))
    (s 68 (k 3 5 0x2af623eed96b417533e95b (by decide +kernel))
    (s 63 (k 6 9 0x88ebb655fa67debedbd34ebe7cfbeabb5ad97753fe9992b6abd5cfb0f53faaba1365db55eae7e0ba9f9f3b05957709b43eb0ecd36adb84ea87debaadd43d9f7d0faa1b55da67603447613eadb84ebd641d9cecc7a6991f6bdb (by decide +kernel))
    (s 53 (k 7 10 0xf3a9ff91ec9fe0bf09a17b239eb683b84ecb7d4be97d47f9ce5eda46df3aabf4cfc17557a5db9efa474e34b6d9fa97d7cd9f6d4b67dd5ada475f3a7dd88dc6ece3af9d48da3ed7b701b2eeb0f6abefbf2ada47d57a99d7dda47deba69d55c9fa4f683b52d977533247d4baabd7ada0ecfb6edb (by decide +kernel))
    (k 8 13 0xfbb05d91c97f5fc8fd38fa7ed4b697d45cb9f94ec9ed5b673d52fca749faabb41fa1f56b683d4ad976cd3b079db695d37fbe7543e69b38d05d61fbd63cda3fe03a69d48dc9f61720ece76bdb84ea0fd57f09d94c87f32dab6d4ba7df33ea0fcfb297cf3a7d987665b76e9f7cd3a6f8fbe97b34ec9e23fa0ed576a5d76c6fd3cfc9f4e36bdb37ec27613aa5b5ada0f55767db47d90ecf3a91d3ed9e7507196e03a97f3efa4764fe7dd9ccf5b41daaecfbb0bd34c83b52ebb648d9cec9b731d3eea5661d9f755bf09b3eebe752b6f5b45ebb750f659d56cabd5ad01b3eda96cc36cfb (by decide +kernel))))))
    (s 97 (s 80 (k 8 12 0x21f5f3a91b2efa5648eb5e89cf9f7ac7db43ecafe0ba91b35e9bfcd31e7d1f6bdb7ceca643faae34e9e647dab6d1fa79d47fab6e53b29d83dbe648d9775abf29d6af996d23e6bb43ea3e47ec3ecd3a8ff56d986ddb695d5ef99765367bd6eec3edaf21fcd3af9d39d977d236d5b3ceaf7d1f6a7b98ed2760bb41b48d9a62efb57d33b11d7adca75db645d31cb7f48e9dee17356cfb689b55ec87657eaba1735f5f3e7db43dc674cff49d2ee97edf3ed7b84e9774fb0e74cb6f9b43dbe75afe87d87da9ecf76fbd48ea9e9ffa2f55b3e7523615bafda3f4cb1f62eeab6df3a91ba4daf7623eeda1741ecdf69db (by decide +kernel))
    (s 85 (k 7 14 0x44f61fa87f7dd37b7aea27e1ff17b89ec9ee6fa9dd8bdbb75ab227d0fa9db67c15bafdc474fff0ba17a7ff56fd0f617e9fbabdc2753fa69d3ffcafd5b6f9b91ec4680dcdf647447d7b0dee4f71fd2dfab74fb69df3eeab74bf67fb80ea4644da1ed1fabdd2ffab7d0fe65d40f91fd7b2b7d1f67fb3eea76d3ba89b8bdab7647b01b3bdd26cd7a89f4ffa27603a47f3ed9fed4bb27f80f9ded33731d67eab634dc4761f3d6cd7abdb4fea7f69f691da7d3fb85da07617f0fa4f27fd3ba87b76e9dee27707b (by decide +kernel))
    (s 110 (k 8 15 0xedd43fd0766b266d0fb13f84d29b4cea67513416d0fa89f53d05f2ddc7eeebb8bfa4fc3fcfbe47d3ffcdfd13ab7b7ddbef697f2bfabea7ee6fa9df87dcc6d13adbf4cd27b2eec26d13a9dd56da2750fa9db87dc2fe17b43f53da7753ff37d43fa1f54f70fb98da2753feada1365bb44ec167dea27d031f694dcc753364db88dab752347fdb7b07b88ec1684dc4766ff2793fe7ff4fea4644dbeecef707d83ea7e43dbb7e73b4ba57e67d33ecfecbba9fda4fa06e1f687b4fec7f57371fd3fd37b33ea7ebdfa76d33711b7adce765323f52bf09d33ed4692d2bb85ec3ed036a7b39ea67d5baf5d87da06cff6bdb (by decide +kernel))
    (k 8 13 0x87d47cedf40ea664ad97751fa9fd34f9fedf3711d76dab6cb7a87f44f9f7e23f2d9ab68fd3ffbd768b23e53daf6d13a5df28ea465cca9d4fc69b47ea465cd2db88cadb56ec47d1fab9a5b695b39ea7f633e8fb5edc1f51fa69d5cdab7cf36bdd47f9ae6aea9ed236dbd96eaf683da56cdf705b3fea97ddb20753feb791fa8993fa7fb34da3f52b1ffcef72db44ea768be9fed13a7fd52da76bada275335df67f705b1fe9ffe93b4ff3ffc5ec7fa8fa17b17a8f27eccf677a93a89f5bdd2ee2367fd3fea7fe9bf27b34ea3fe6fa3ff82d178ff647b35eadee5baed93fa7fb3bdc7ed5ba8ff48e9f66af9f75abf01b35d9f75abe63d31e9f6ddb689b4febb7cbb1f66af90755b67fb3cd9df51fe9fd3bea46d1fb49a0366bb4aea07d1f276e6fa9dda3d37a3f136cd31fecdf6fbb (by decide +kernel)))))
    (s 107 (k 8 13 0x1ff69748e3df9ff507b238f76a5b96ec4634ed1fe474b7e233e6d3f733d50ea4694ecb7ccb6c5b2eea87e0bf3dd87fc46d136b7b8fea1f59f2de50dbe7c97b4bf62d3df56ca1a53b29d6adcb6e0b713b5aecb644ead758b67db5aec47e0333ee5bb17d9edc8f63f48f537b49f9bdcf7e23701b6adc6ee03a7fd4ecf9b7ceccfd9f50f653f05f43eab7d23ea5a0becfb38ea974bb6f9d52f9f6cff669b82ea0f56b276d07a5df7cf97753b49fd3f67fb3bdcb6e5bac5d56dc17cffb19f5cd0996b71fb43e97753fe95b34eab7e0b2d667dc1756b4f7cf3ac596b1f6d13695d4ffcb7daba9596b176cfb1fee236dbb (by decide +kernel))
    (s 95 (s 122 (k 7 9 0x8be9cfe1f27f61fa81f35fbe6d9f49ee47a9f9dbf25d55ecbed4fb23b7cdc4ee03a9f93faa7d3fd2db3fe9f6d57b2fd8bd27d91da7ed3b6f9b8ddadf557aa5b4eec5fd4f3e6e67a9fb40e9f7503ef9b55ea767ccc5d62e9f6d6f699b4eebb6e73717d76ea6f56f699b5beaaee1f70bb (by decide +kernel))
    (k 8 14 0x76ec165bebb685fa6ee63e9dd7cf92f537206df7426d9fb3593bb31a1fa7db76dc4ed23b01f87ea97ddb69fd48cfbf8beaae91ea77d3f71bb93fc5f637f09b3febefcfb44edf36b9d4fed0f5f3f3194b7099f76a5d55c6bd4fdbe7e3769fd55ec3ee0bf13b96d9dee37b0fa17f0bd7ddc2f6a7e5bb98fa674d7b01d3bdbe7e376fbd7de9dee636a5b8de9ef5ab1af53f6b7d35f8fecb73eed3fa6bd5bfa9e87dc2ee47afbf8dd45b2debefc7fb0bb98da27603b1bb93dae6e73acfd5becae2ddcfee17ea5d67f9f756fe83b85ea7ee37709b88d9ef5aba99b3fea767cfc3ecfbb09b3ee977513eb7b4cc67f87c9bb7cec9f60b356d236a1b (by decide +kernel)))
    (s 103 (s 137 (k 7 13 0x7dd7cfa5e8cf9f74fbb09b5adb57663ef9da1dc16e0ba919abe9da0bad5f4ed8fb43ed069aecafe8f466e0f42643eaf75ab6aba0b773b3eeadfe6b3e7d6bb41b5bea7768f6f9f8cdc8ea4da86d57aedf83fc8f523ea595bf29f82dd9f67f54fd5749f557f05b50eab7ecfb39b94dc26e5b6abda0fc26a2eaae4fcabd6aebe6e13246e0b71fba9ecafdf3f27d55fd06d57b41f76d2db90ea7f693741d4cfce6e476f5b (by decide +kernel))
    (k 8 12 0x96ea4688ec06e9fb17f39c99d93dbd6d7ba95d5ec9bb82fa0f4d3e69d39c9bb94ec7e5ec91b2ee8e648f9a7df3683d5efaf7523707b93dad753b2d754b1a6d6baf9f82d1fb4ee9f756b729d95dc46e5fb53a532d68cc81d48d05b5edc26db769fd5eecaed43a83d5efcb682da6ee6fa5993ff53d88ed3e9bdce6d0fb39f5efa3fe73a9db50dd3f66ff77db1d2db5bea0fe73f4bb55dbd6e63a9f8d721ea9fe3f657aa5b88ea3e94ca1b48ecd76aff17b55dcb6ec3b17f52f9a7d5baa1b94ecf76af6bdb82dcd767f4e6abecaeea7f19b82ead64fd57d99fca767f72bb99e9ffe73737b84dc2ee0faadd5eca1923e91d83daf7623406e4f681d56fa7f603296e03a9f8e76c5d4fcada23e8fd40ca58d3aadf3edad6e4faadf7cea46d43737b9aec66e1371bb (by decide +kernel)))
    (s 91 (s 83 (k 6 8 0x129d6acb9a63f31d5ccf5b94eae684dc8f543b2bb50ea46d73ab59abaa1b87d9a757ba81b94cf9d5eec16dab683b89dad7617af98e76f5f4dcb5d80da8752371bb (by decide +kernel))
    (k 8 12 0xcba87f89fbd650fb77573afbb54ebd6a7eae6e1f70bd50fc4fdeb20ecfb705d7dc9f90fa71f4be9f6e1f6a5b7aec2e5cebeedf7b39b7aed3f4bb44ee1f68bd52fae7d3f72dd5ec69d98fa96cfbb0ff55fcb76376f5b41dbd7623a7df84cfbb97e9f765f48ee8b3563eea965afbd7e2371bb80d9aed33a83d50fbe6debf09d8ffbd69edc4f4d3b29f84da0f533ef5b7ae8f6e5b713d7dead655ea97e5b709b4cec274d3e65d4cdc46e7baabfaee997d336b59f36f5b3edb16d6bb39d41c919abefbb7dec7fc9bea1a0b731d76cfbda2d45d1fdb76e23a91d7dfc3e76dc3f5bb67db4acb9b32eca75231f6cd3a918fbf07b76fd6f5abea1f85da47543b2db5cecc753f691a3f705b89d9a7623f05a1372dd6ed4d96ba95d4cfb76e37b2bd9bfc3e85d9f6e2363fd55ec6e3edbb6deb689b (by decide +kernel)))
    (s 132 (k 7 12 0x2af54bb2db7dea9765b67db4aea1f4fb705d40ec46c9b72dd52fcb754be5db55ead7d07aabf94d2df52d9f6cd3669d41ca5f40d27d2eeb7639da7ecef719d5ac7df47ea56d1fa679036bdb3fdc9f4b72f643ea7fcef687d95c67f5eea0ee3fa67d32fa1fe2369fb43ecae33fcaf5f3f0b9076abd39fc474cbe87b4fdcb6d6b747d94eccfcef69fd5ed29f93dbeee57a9fa23a95f94db76d3b6ddd4ffc17d03a87d9eed6fefbf2590372bb33ec9e43fb77e0b27ee23689b (by decide +kernel))
    (s 147 (k 8 14 0x283b4bf76fa0f537691a53b5bd9adc1ecc3a8196be9dfa0eb16d33aa5d41da7e3fdbe6e93b0ff52f9bf56b3766ee90eeb7eb5d7cfd1ed3b6a5d82fb16df3a83f4fd0fd4ddaaf61f2e6cff705d21cc5f4ded5754be71b4dea1ecff669b96dd0761fa7fd44cb5d52da464fda27513a87b2ee97765b6ed8ff669b87eab676ed16eafaddb3bdc16d0fb0ff3ef9ffe1fab5d4efde6e8fb0f883677b7cdc7ee1fa9f933af993b659daac9fd7cd2bb5ae966adecae4fdc3ecff71fd4ee9fe3efad763f6f9b4ddc46e53a81d34ea96e0bb07b3fdc1f53b6bdb (by decide +kernel))
    (k 7 12 0x7cec5f5dbf19d90c7ff44d05b52eab64ed01b8fdc074fbe69d43fc3fcfbe7fb4ed11b3eebb644fa1f4e7b07f8bd1f89b67dd34da7f61f1decff711d85fbb64edc7f65ba83d5ed9ffe0b65fd74e9cedf7e9fd30d05b76da96cf7a77f4efa2694ec5e3fdad757bf0fd5ac87f88dc2ecbbab5a1fed5d41d9ffddbb11f44dc16d37731b (by decide +kernel))))))))))
    (s 118 (s 109 (s 131 (k 8 11 0x43f48baddb44f9e74f3a81927376e1f2b6d3b5874f3a9da737298fbb41fbcea66e63ae9b5eecef6ffe71b67ea0ee6b4a6e4f691b96ea274ff14ed0f1f7cefb27f43e9a7e4fb0b9036adb87ec9fd0f2664eda7ecc3a9390fa9393b645d43eceee5ba7f927096d0fa938f367db47dae6d53b0fd43dc1687ea27cfbeb7b85ea3ed23abd96faa98fb697b61dcaf64b3ef573b3ff82dcc6df7b2da1f476d6fb45997b05d87c83b87e95fe832aeeef62db4fea7f4ffecf907693d65ccff55daa74e3aa9927683d3fda5ee97753d54ed06e77ab7a4f2a68edaafe3f6a5b (by decide +kernel))
    (k 7 11 0x20f4ffe9f913b2793735753f67dd44fa46e3f705d7dd2fa176cf94ba83f3ffc7e7dfc1698eb3ee2f725d4bec169dfba76233e756f25e4ddc9ee57735d9dc9fd3bfc9ee77aa5d4ffa6e93dc16e3f677d8fd27f8fe9de93fa6e2ada974eff1fa77f1fd93dd1ecf3a65913ec3b9deb0fd13aa5da4dc76d7ba77aaff29d74dc9ed2f6c3d3beba693da7edf770fb (by decide +kernel)))
    (s 125 (k 8 13 0x44f4eff05d4fdcaf4efb1ff48da275bba77b4fdc9ee53a89f48d2bfa4ecafe7f25ed5ba8fa23a5b9abe9d91369fb87da5f6afb49d37eca6e4f783ba1ecb7e4f53ed3fa7dd2fd9f76936e9b93eca7523691d54d0ba7f691d3cc89a57705b83d9e7527f0b8e3b6f92752e93dd3f667f0bf93c9ff83db2ed3ba99d31ea665bd97f51f1de55d9f6eabb4ff3de9de4dea06e736a5b83ec1f63bf27b8feb2f4fbeb9b93ea96e8f733dabfc77d73aaba3f6a1d89fc9e55ec7ecfbe77d52dd1ed6f6a5d54faaf64f723b89eaafcbfb1393367df83e96fd97296e17667b45ec9f4e7717d85fb2f52749ed7369df93ea4e30fc2f4f7e93f39ebe761f49ed1f671b3bec9fe0bb0bb40da96d3f6bfb (by decide +kernel))
    (k 8 11 0x4bf527f1dd55da1f55be9d93f6abd55ecce5fdaaf53feabd98eae6e672fee5b731d82dc2ee0ba9da5babf8fb67dd9cfd275bbf4bba4ecb6d57b0bfa0dc76d43a93d49eab7cff697b3eeafecf3abfa83f05a63e9fb89da7f637a63b61dcd6cffa7fda0ea1fe3f73bb6eea1fd874bed2fe91da9fa476a7f0b8cf667d6edae754b416e53b2db4fd8ef557f2f973aa593f6bfb93dcd765ba99f99eca6e4f705d87d2bf99d33d9af95693da2f4fbea9b61dcaf6771e682c65d3fea76d43731d52fcaf4b732e3edafee1fb27a8fb33fb0da7764fb0f8fb735b48ed4fe6bb53f95d1db4fd4bb55dc4ecfbb29d48da7f627f2df55dab754beabd50d29f48dc16e376cfb (by decide +kernel))))
    (s 116 (s 124 (k 7 10 0x49f60bb27943b37b89da8766ff0f9eb737d8fcb7a6fb6db8efb174ff4df677a9ff8fd9dee4f70ff6dd9a752b1fe4ecdbf87fb3f4c7e81d3fdab752b71fd41c9394b693d50fa76e276d7b6deb2f677aa5f65d0fb4fdc7f4ff30e5bdaaf4fbe9d8bfa7193be59d2ffb2e3eda96d7f6fbb (by decide +kernel))
    (k 8 13 0x33f523acf98b6c5d49d0fd96cfb9b76adb4feab7df7ec3f93ecb7d3bedbb55eab7db7a9db61ea767ddca6d9faadf9ada06e6fb2bf5fcd7a3ba93f32d558e3b55927f0b97f70fa53b19b67fa4f63becfdabfceee1f25f527f29a33669d87e9a7cfb69393b2d6db7707b87e99753ff3bb8fc9fd4eda4e8feadfcefa83b4eea7ecff6dbf4bec1fd6fa7fb61dbeed4b671d8fc69d8fc7fb34eb3f4e3693b52fb3f49b2d640ea56e5b71fd67e936d3fa9b9af23eb0fb5f49bac3b94d9ff52736fd03695b85ebee34eb6f63f669d65dd86cd3aab9034c6ce3ad7d9dd9c7597729b98ec7e6dfca74d3f1f99f63db52dc76d27a9ff6bc69d47ec1fdaf24edb7727d9bfb6fea3b07b34fa9750316fcd347ecd3aaba0fe93b31e8d7c73b138cb669f50db3ed5b705b (by decide +kernel)))
    (s 122 (k 6 10 0x26757b2e74ff27688f9ff53ff1db87fb0fdf7681d9bfc5f6376cf96fb438fbe79d40fc76e3ba7ff4bfa96d8767fd4bfa8661fd0761bea5f8bea7f51f49ff07693b52e95fd2745fd3b663d4beb0fd3f4eed2bb4df88d17b3fdbeedf36d7b (by decide +kernel))
    (k 8 12 0x137a7fd61dc4752351f623e89f85fd3f66ff0bf88f9fed8769fb8fe96e49cb9f48d09d4bdc7761323edb7e89d6dfc8767749e49ea3ee176c3b83d9f74fbb1da13446cef47f49beb9f3fd9df4c7357d13f1dd4cdc07e23b11d95dc3fccf71dd3cfc47513e65b40ecdfd03b29b4ada7ed876b7b9dea97e23a95b4ff9df53b69fd4bfa4ecd3b57f34ecfed4ba6992724f67f733b52ea7e41ea5e52f9a6d2749ecff711d4fec9fe3f67dd3bfc9fccfa7df8fd9fed6f711d93fcaf613ecfb85dbef52fe65d4ff9dfd4bf27b82e9e7d0fe7dd34d3bf8fca5b6bda3f63ff1db8ee99750fb0db34ea5ed5be959af6cfb32ecefd4becb9afa83d9deb5e3bda96e3b176d6bac3d52ead64bd9a6dafa978ef6cb8fb67fb32eae7d9f21f59f35e2dda9764fe87903a87907ed7b3bda76e1f6f9b (by decide +kernel)))))))
    (s 132 (s 119 (s 98 (s 130 (k 7 10 0x3cf57ff27d85ccfb93ebee8fec7f56f70bb39da9757ff27d85d33d93d13b67dd7f54be6da5bedbb46eab636f97751b2dfd43725d56cadd46c97a7b71fb38ea474d3691d36db3f56f236cd3acff56dcb6ce7729b38ebd7513687d96e967e1f671d43fbced43aa58d3b81b41d9b6d5b20f4c74b746f669f4be9a7543f27d4bd53b6dda1ed6fa698b7b1fb5bec46e6faa1b39da36d576add54d1fd56f9cecd3b1fa2321fe17a698d3b1fb39ea86e67b33d39da5ea9da36db768fb (by decide +kernel))
    (s 124 (k 7 11 0x23fa51a1fafb8d32af66fb1f8b76518d3446d1b71bd95c7dfa2ec6eaacbfb8dec3ee97b27a371cf617737b88fcdf50fecff55ccfd56dce761fe87f9be9ced1b6a1b9ada374d3a87b52eafed6fa73fabfc6e9bdc96cdba7d943a87f9bfc3f53f6a593b6f5b (by decide +kernel))
    (k 8 11 0xb7d85faaf5e7753d74cdbb5beaafde7f27d55fb6ecd370bd5bfa1f52333ecd3b6bd87db6ed4366fd67fade39e9a6e5bacff79e9ced4372dd67fc7ee536fbd8ffbd648ea7e79cb7d8bdaff5ebeb7d55f9a6e1772db46eadfd1badbb96eaffd3bb2df6dd9ded9fa9df32faff5573cfe174b6deb735b36eb6fd9fa7dd38fb6ed53a73a17669b6deb3e8fdca6d4b669d46c73d4fda3767bf37da5f97fe1f4b6d4b72dd39fa37daf76dd9bfa1f4e7277e6b6bfd5ad3db9eeaffe17b2db52dd5757f2d69efd2f653f13f43ecdfe1772db34db3ece7a9dfaaead69edad767beabd3efaa7d434b6cd3669d9efc974d3b3db87dbee34e9ffeb7f0ba5b68db6ddcf754bb2dd4bca5f3edc2f4b7b3db9bebcfe5b661f3eece6d2f236d57689d96ea96e5bb13f9eec6ecd7f37d85dc7e46d9ced6f711b (by decide +kernel))))
    (s 83 (k 7 11 0x25bb11a5ba81b7cea77ce7b0bf7afc6f637af3b73d9a640dad6d1fb05f34fc9f60bf1bd85d25b40dab6e23a81903a95b34ea86debe5dd37f9774e7a8f8db66ff4adc16d2ba5da0bf2bd93eca6d036ddb61dc17503e87d9cfa07d13a818e76b5b82ec6f61752fd036ddb5bd9ef4cbf29f47d4bd4edd2f653b11f85cddb40da1f4cfb2991f6a1b79ea0fd3bee7d79ea5ed6b25f56b126e73aad92fb2bb92da06d9f695d79ecae8dd0fd85fdd7de752ee17a87f9cda06d6f6bdb (by decide +kernel))
    (s 78 (s 110 (k 6 8 0x25badbf4feb9edcfb27b85ea1fce72afd0fa9b92bb258e772bd8ffc9edb7655d4debd6d2b30ee23745d61ec96dcff13d4feb0edb7497e2368db (by decide +kernel))
    (s 122 (k 8 12 0x50ea874f7739d50fb0ed6bb0bd9bfcb6d3f6f3d9ed37f44e96627f9ce5aca1a1771fa2371bd73fccfd9fa89d24e9f6d9ff11b5ad9774bba73fbed9cf667f4bd9cd0bb9adcb6d0372bdb2f99766bf01b9aecc685dcf68fec2e7cd0bd9adcb6e6bb2df5feb9e85fc7e32dd76c73b2df43ee46ccbebf8c370bd55eafe7cd967557f35b96fb0f617acfb67ec5e88cbfb48ed5f49f166d57665b79eb9f61770bd7cd4bb5ad9cede7ae7a233e693da96e5fb39d85db2fd1facfb41eb3fd5742f597f0fb93edf74b36619cf665b95ec3e43fb0fcf7ae7facec5e9bdb3ed436bdb (by decide +kernel))
    (s 146 (k 8 11 0x47ea2638c9fd43cd79cfe81b73ec2e80eb9fd97b0bb39dcd75cff27b52dd5753fa73b93d11b95e9474b327ece7f1fd99d27bafeaae67c51d40c87b4dd39b7cdc075235767ceca69cda0f4cbe9b8c371bd67fb2e73eb6ece76e7d99fb6f54326e30db9f523e9f9b7adbd99d99ece7659d4fea0650ea47cb3673b4ae986c1378fb2cec3feb3a59f80da462cea46aed9975034d630d9df557e8fd2cfa065adc2f68ff0bd80db9ece76a5b50eb6e6decbed87af9b8fec46e4f6bdb9ceb0e9ceb9ee3faabb55ea5639ead6d036adb (by decide +kernel))
    (k 8 15 0x1cfa7dd40dbcf65ff0b9cf296e5fb0ba2371fd7cdb3f623ecfd9bfbe6d9fa87f4dcf9f15dce6e5fb61f79ecded9faa5f88cf9857727b73eb9f6cfe81b85ed9fcbf296ecfb31a17f11ba9ec7fdb7ebfa3fb0bf67dbe6ce764fd43fcaf657b5bb79c73b9ceb6f64f69ba23acbf41eb3eecfaa19b7673b5ad98746ba73f55e967507639b79ecbeacd19b9ed9674b3a73f2ced66d1f64fd14f9cf473651f41d996d4b69bd50e9cedb7e6fd48fa7e61da56d43a95a034f761ff19d48dc07507196d4b731d79da5754b247e033ceaedb9f4cba8da1f687d50dd9f5cfe59d50dd76cc371bdc8f997cb3b31b67ebcf59fedb96b6e7a67b01b03717d80fbce19dd9ed97ac38bf687d85f967d43673b8deb9fe1f0d752b026dcfb67f48e9974b36a1badd9af637acff50dbcee736a1d96fb9e80ca1d73fc3e99dc6e2feca6cffb67d50ccfb9bdc9ee6b6bdb (by decide +kernel)))))
    (s 68 (k 7 10 0xb7d24ede74b36cfb87ec0634ecb6d1b669d46ece7cd3a8d8e770bb40e9cf617e8db92dc46d57b0bf96f9f7e7bb35d3eda5756b47ed43a7df40ead6e17711b7adc3f6bb43f6bb186d1ba73b4fecde43fa7f55771fb36eb9fd03adbbb8ec9685dca6dbb659d55fa0640eb3fe4f66df32ecb764f177d03695b94eaa694ec7edcfb27d6dfa5f56f71fb40db76cd3ae791faa1b79ec3f50f661d39c83daedaa696dca74d7e21f50dc2ee27ad7fa6d5bda2fd5f64f27fe9b6dbb87eb0f4cbe9fb99dc7ed1b705b (by decide +kernel))
    (s 103 (s 122 (k 7 10 0x11fb11f93ec462edcf7d03e8fd48fa3f56be6fd41c8fa0b681b5edc2f49ba83f39fc9e82eb2f6574074e7f0bb36da3eea7691d9eec0636daaed3faf3da5ec2ee036b5d47fc5f4dbf55b8fd3db9bda96d6bab5d40da076233ce96ea07e27745b4bec0655da8754bb01b5eec465afcf6e6f67db (by decide +kernel))
    (s 130 (s 148 (k 6 8 0xa1da5ec9e31da875076a1d96d33baaec7e46d11d48ec7ee7b68fd8fd2db52da5f657e8dd41fa7ed7b733dbeed67e8ba6d8cf6f9d46fc8696dd2ee5baabd36dc9ece7a8f9536adb (by decide +kernel))
    (k 8 14 0x237627b3195baf3d46dcceef3683d52fa369bd9cfd2fa8391b4b757b2b641eaf7d1b2ded1ba8bbbcda06c9bf4dd8fea3e26ede6e5b6dbd8bfc7e9bec2ee27b1fa3fa6d88b73fb92ea7fd033cf68b69fd79d37b99da075e7f55f5bea0626dde6d43b0bd92da3fe5baabd50dc7f53ff0ba4b753b8beb6f63f745bb2da36c9ba65d41da37ce7ef3d26ecde92c83b40daf6e5bb0bd92dc9754bf33f4bd9cf51f2a6d1fa83a3fa8ff2fda86bcdab6cc3731d89fc7e99cadd65fbce85d37b95ec5e8fec5e39d93754b23641c8dd38da5ed4ba9b8e313699d17d3fde4f7036bdd46c9bf41c97ba9dc47537a8ba4f72bd65d9cf617737b40da4755b36e48e9c766f49ee17b138e7683b55dc2f5231cfd6b42f4d3e81907a979236bdb85eab6dafa73f1cfa36d1f73db (by decide +kernel)))
    (k 8 11 0x52eb9fe6bf11a3faa5f9edc7f54bf01b50e9a750342f6374e7d1b6e7b94dbcf66f44639f937e4fb45d85ecdee2373db46ec06d4bb01f39ec2fdafa8df9adc469edc96d6b673d30fca64bfc2f6635169bc8fd85e8cedcf71fd97fc5e94d01d8cda5ed4b683d2ce9f639dc2f51f73df80cb5b9cec2fd03f53f46ea4646ead6e17b1194b73db9bea97ce7e8ff8dd0bf80dc6f51bf39da3ca1b73fca6e4b719d6df9cf617697d9efb9f4c3681b50e997e27b17f73d987e8b73dd8dda476bfa83903639f3ee9ff617e8fb80dc2f63739fd43186e6f68fd50fa37543196dcff6dd80c65f96dca6e6b6bdb (by decide +kernel))))
    (s 128 (k 7 12 0x73eb9f64b6bfd45ea3f5576c3b7adb9f5cfab5b46da0f51f42fd57b0bd34c83ba5fa5e92ea36c93a8ff4adb6ee17ab5f65daaf4d3e8ff4ac95d47c8db61daf6dcfb0bd79cabd85fd3765b3cedeb6a5b94eb0fe67f29d7ddc6f5e76c3d55eb9ed1ba73f5bdc2ed7b66bb (by decide +kernel))
    (k 8 14 0x4cf587ec3d8bdab766721edb7a9ff79ce7b43ec175bbebda1fe9f9b76abd55eca6ef7a9fa6f6c3b5fc8fd50e9f62cdb6f62fe83b55ebcec9f69fd6dcf3d8bcadd43db0ece774bb52eb9feafb1b997ac3f9bfb9e43d29b32db0f5cf21e55db0f4cfee791f6abd52fb9fd07e8dd55fbcec9f6f3da5cc3f79ea5753f6e7b50eab643d9ceebb64dd39fd4fecbeabd9edb6f61fb3df5add4f637a61b94d35b5edb9f653eadfa9eaaeb2fca65edc96df3ab5d40da0756bea197b6f5b9cdbcf557b59b96fa97debe8dda9fb2f5574cf69bf5da5bb79b9bd986d1fab991ba83f55dcf6d0fa87d73dca6e0b6a9b (by decide +kernel))))))))
    (s 116 (s 130 (s 98 (k 6 9 0xabd46ea4751b576d534dfd7f6f3f37ecb7ce746e9eec976631b74d3a8db9edc7ee176cfbabec3e8bed86cd3a8df55dc7f6376dbb (by decide +kernel))
    (s 83 (k 5 5 0x47eadf503695f40e9a7d5b6a1d4ae9cf5036e7b39ea6f4e7206de76bdb (by decide +kernel))
    (s 103 (k 8 13 0x103b45d8dccb8e3737d65c73f41d937dcfacba6fe81d65f93ed5339f6c3b1df85dcdf5e7673b36dcf7cb3a83f39fa0f51f1a6e7bf3dd47c6594366fd47c9bd39c6b907681b5edcc767b42fcbfa8fb44ec4fe174b767b43ed1744f5072aee57b27d92fa7ed0742fd1f753b55ea87cabee7d5ec818df196e57af3f96f997eab20f65be4dbbcda3f50742fce7af3b9ed9ef627ed7d5fcf3b41d1fd40ecb6d3f689b9bdc974cbf5df50ecd7ef3725d44dc7f64fb59f95ecd65fdaa6b1dbcf52773db8dda36d2faa991fa69d36c8d8bf683a8bb2d89b779bc9ec3e40fcb74d3683d39f9b6e7b6adb (by decide +kernel))
    (k 7 12 0x3ef63be95f48ea7e9bfc6e46da7f6a76a1d8bdb9fe3bb1bd4fdb6ee6fa8dd89fa06daf71dd4afbef53fadbb9bec6e6bda36d136add8eea3767b6e7d47dd86e6ba61f8fea97e3fa73b73fcf6e3768ddaefa375536e7d9afde6cc3eb3d5bfafe7dd17d99cf39cf73db9bdb2f63faabb73fade46eb9f64f6bfb49d9b752b3ef5e71ff51f21e73da36d1370bb (by decide +kernel)))))
    (s 94 (k 8 14 0x40ed175e7b4db86dc6763bf45d40d9cf52f436d2ba81f8ffa4fd03aa7b1cdd96ccbb1fd8fec2e8eda56eb3aa1f7adb9f66fb23903b1b9cf6e7da3dce76676cfb9ceb9fe17735b4aebd691ed4e86d37a0fa65fa3dd4f51bb23f86dcced9feabda5ec9e9bdc2ee6b779b40ea567dea9e8fdc2e46ec37d0333eecb661b50eb9fce7ab3a6feb7f49c73d9bfa6e67d9574db4d7633ef59036a7b79dbee9ed997507e59f92e9dfd03739d85fc9e83c87b85ea7e4aec77df76f38e76e7f52ec67507ea5f83da0f5433d6d9f69db (by decide +kernel))
    (k 8 12 0x4df57fe69f67ec6f4e7b37b5fda4ed8becfd9bd2dd6df9a6d57af3f8deb6ed276c5f83dccf513f2df3efbd7d27acff56da06d5ba81a8fb61d8fd9c75b7f3bd8ddb3ed57adbf7ddaaf65be69f83ec1f4e7ebfb49dbced8be8db8edc3763ba93f46fb3f633f45f46ec668efb3fe1b64dbb2db9f5e7a69b46fc6692d59d34cf5b47eb2e73fbcf57f725d8ece7f8fda4ed07b37f39fc367accfb9ed9c767baf3b92ec6f4e3665b7afc3769b683d41eb9fd036e7d26ccfd1cd9c6d27acbd9ce917503e73b55db9ed27af3facfb3ee3371db4ed9cf66ff19f9efc67527a8db9ad9df60fb3792771db9aec769bf9cfd6f6f3f8eea4e7acf3f7aecd7d1ba8dd91fc669bc93b8fd1db83db3eebba7dfa2e9f7e3365bd49c6991b71df9dec8e9adb6ed8b6a5b (by decide +kernel))))
    (s 115 (s 128 (s 82 (s 78 (k 7 11 0x119d32ead638d9974aba35f0ed19b2cdd67d7ba1da6bb3ffc1ed57e7b477eaf73bb99ecfe92d946e1fb59d92d99751b5674e7a51b38dcd6d1faaba77a8ff30cbfb85dd2edabb4df6aed5fd7b4d6ca3e51d92e9c6d6ba65a17e59bacdce6e6bb3dfb8ecd7e5b749dabed56ca3f55db8d967517725a3b727b (by decide +kernel))
    (k 8 12 0x273a83f41eb56d97a71f2ae91e41dd56d23b1df38fab68fda5f5aba4db41f9f6e3fb19d93cc3b93ed4fd97f23b8eecefe4b49764feadb85da3ee0fb07d41d43b85eb3f557a77b89daaf57bb35f89da5f5b7707b3edcdf57be77f89eafee3f71fd9cec66e9bed5f5ceafe3dd1db7ddb6f61743f64f66632dbef4e7b3bd46dc77db7757b14e9b7e4fa478e71a6d7b68fb3fda5f59f32f50f735d43eccfe3370bafb677d55fa2ee33acbd93d1fb8cec8ed5bb0bb92da4eccfb4ff32ec7ed73b3fb6aeb2f617f25b8ed67d5fd23babdae75ab44f68b713d30db2f57fb23b89c73b55ed0ed1fabff9fecff49f6abb85dd2edebb4dd6ada3f57be65d99fd5e6ad946d1bb43a174d6acdce6ce3a7f957f13d55fb2e9adc3f67f2afe33713d55cfb96f697b8eebd690d0bd5efd4ecefb3fa5bb53b55dc775736d5a4f66bb (by decide +kernel)))
    (s 70 (s 106 (k 8 13 0x1af4f7e8391fa9df9deade15cfb8d7673b47eb3e43d9b74cb1efefbb5d9076fbd5ffa0e85ec97d1f67b8cb1ceebba83f47c87b30da4f4cb197507691b2ae92f4d7f4db79eca679ec5ebed986d1fa8fd67da7f697f279f71aede7a2ff85c93aafb278d768fd41ccfb92e99ecc3673b36e93f4e71afd07691b1cd9774cb1569af9574431869af9f6e6ba5d9b721ee53b4df4ee9ee32d3bd2adcd6e17a93f92d9ced136b7d9de9b690dc8762742f52748ecafb27baefa2751f5b687e996cab735b8feb5f567f23b43e9ce85dc96e27b3fadbb43a97697a8b669b (by decide +kernel))
    (k 7 10 0xcbac3d4adadf677a73f4adc76e3bb45d55d35b43ec2fe0fa8f987725b56da3f51fa39b3eeadf4e769d8e367dda3e9ced2f226ce7b0bf92d8e7473a73f4ec71b39ea26ce7b0bf92dcd6d2fa8fa77a8ff11eb3e38d9ced1fa8fd47e96e39d8e6c73a73f36da1f6afa5bd1cd9cece3689b8edad6d07b27d92fa3ece7e6bd59d35f92c61b92ea46d3bb25923e29b47e9ae35e996d1fa83daef89632dc96cd36bdb (by decide +kernel)))
    (s 94 (k 7 11 0x217a8fd2cf9fed6fa8b8d7649d34c65f56dc675abb2da4bb19b35da46cd7a919b75874cbe7fd9bdc9f66bb2db30fc3f66bf2dd93d996e536c3b4ada3f4f749f4a31974b367fb9aeca7ebb197d1fb27b32e93fcb3665d30da1ed234974c318f4ff15fd1fb3fa3f49693d966ce769db (by decide +kernel))
    (k 8 12 0x87d28e9aed2748f527b13b9afc8f627ab7fa2db76cb3a7ff35c49d2cc93b8edad6db7a87f36f96f50fa8fb3ed997d0fa21face9cfc43a7db93ea4f4e766db8edad6e4fb59f8ef9776536b7d5bed67c5b71dd5beca6c73673b85ea1edbb689bacec77e97e73957b27b6ef9774bba89b94c698cb691b8ce9b65be9f7cdba65baedcd753f0e74e7f19b8ed92756fe7df6de9cedbb695b7deb6e5ae9f74a3e7fb9ada1f4e749639ea1f4e74a6e9beddb39ead6e1771ddaafcd628fd1f67ff4df3de9f7e6b739b8cd9af4ef1ce48c9390f1774ffe77d44c73f27da4655dc9ed3b6d5f (by decide +kernel)))))
    (s 103 (s 124 (k 6 10 0x73d92fc6fd03a5dd34ea06e0b713b94eca7667713f49ea768ddc97cc3aa1f89fa37e0b713d3ec7dd46d07f89c73b5adc3f5e744e87ec4e3edbd6e6b71fd9bebced1fb25f8ffc6ecfba83f8dd3ddaeed1fe7b4d694d9aee27727b (by decide +kernel))
    (s 122 (k 7 10 0xd5d40c9df99e99640f9f6e0baa197b6bdd89eb5f6977398cba73b4edb2f6271f6cff74bd91f9f632ea77d4b671b8fecffe5ba9df4ff986d4faf3a1f52ed1fa9ff79c73b5eecde44ea766afd6754b72db50d39b85dc1763fa8ff5eda3f503b35b52ec16d07a9da3fa8fb5edd4ee93b25a3fb13b6adcd762344f60b4466ac89b9aecf6e6f727b (by decide +kernel))
    (k 8 13 0x8dd6bec4ed4bb31f93ec6e89fc9f60f42f67f49e9bda0ece7aa7b9adaf6d1ba4fda5ecd76f34b766370bb93c49b43e93fd4ff1ba7772dd3eeca7e6b70fb89d9f769bb67b3eed17e5b53765b186ef368dd5ffa9eb2d9675afb39f41daff66ba7f90767db4edc66dab73bd4ed5ba534df54bf45d4edd6f673f3593bed5b8cdc76d17b27f93ec9f58770fd56eaa6e7baa1a4f71bb48ea476d76a1d45d59b98ede69eca5b85dc7ed87ac3d2becce9adad751b47767b727b8ddd2f55bb0fa3b49ed07a9ff39dc2ee4b727d8bec77d87ef3a676a1d9bfcce9fd0bb56ed4f6bb57749b779b56eaa76676d7d36dcf6e37719b99eab761752edafb27d8fde4ee6ba9ffaeec9e6bed2eea7725ba5ea7ea5ec6e6bfc7ea9dc3ed1ba7fd9adca7527237ec7a91d94f98ee6b77bb41e977d2754ee2f286e27705b (by decide +kernel))))
    (s 133 (s 122 (k 7 10 0x237a9dd44d4bb3eea269aea76e4f68fd39d9cf5bbf35d4eda07d3babdb55ea2fd3bb05d44dceed73ab7bb1da7eeafb2df5feace8bdcef57ff1bb3fea0fd572ce93dbced1faa79abab3b53eb5757b2cecc369ddadd61d65dc7e93dcf765b2a6e1f689daefb57d3bb5df52daf62eecf7d03f59d9efd3652da3f54fb65f40daf6d6b69dd9bed67d4b681d9aea07ef3759d36f97644da0f42be9db6adcb6d57abd943739b (by decide +kernel))
    (s 125 (k 8 12 0x4fea07d2b23756be61d94d1d9ab67db9ceaaf5536abd45fa7e9dda2f62768fd45fd5fd57a8bf32dc9ed4b73fd41fb2e41ea7e99cdbb39dcff5abb39b54c7dd48c23b99eaff697713b33ea4647ea5682fad66ac49b47ec17d43673b94ead7d4b477d43a73fb6fa3f69f55ed23416e53ad5b93da4ee77a9ff39f9cf5234b7e3b4a7d03ebd92b6bdd93eb2f67769ff45d1db52d9af673aa5b9ce9ced231ff51f1cfd1fa91b96d9f75072568edb56d3b6f3d5cec9fd1fa73b8edad7ce7a39d5ffade39c91b39e9ff507693d79dadf4e7246e9b673da4f9ff51f376dbbab5b8edb56d2ba9ff41c81d6dc8f8e7665d6ec958e7246e0b689b (by decide +kernel))
    (k 8 12 0x11fa81f4feab6a5ca992b6add93fa3f4c3683d35cb5d47dcf6d4b6add50d27f43db2f51f4df66fb1db41dcdf507e9fb39da0763ba73f5ed9cf52b247d6f6a7b96ec9fd2bf47d52d9ce36eb57e4bb27f5ffa36e53246e4fa8ff54eb2ed5b765da1fd77e4be8fdacfaa7ebb466d4fb27a9bab7db8fd0ee7f71fb8eda4ee3fb1df4fc95d41d27b2eeaa6d1ba61d93ca9a1f725d3dea9e8fdc76d0f65dd36d21d2efb76d2b246dbba91f92ecff52758e8fdc76ce7689b41eaaf4d7eb393f72dd9dcd5f5fda7766fe83f53cd5d54d1b97f6bdd6acd5d87dacee336f3b (by decide +kernel))))
    (s 83 (k 8 14 0x11bd8decfee9fa8fb79ea0e5fdbd760f1c761f6c3d3fdcd7d6f3cf57ff5fd3fd9cee976c3d5efa77633ed5b4eeaf67add9753b3e6e73705d3ff9ff57bead8c3e89a6b64dd30d05f8cda5ee37ac3d25fa56d87aadb82fb5f60b3ce6adaa6dafb11f5ed3bd56eb2ee2fed7d87d13b4aeab656ecd7e332f6e7fb2f96f725d8bd1df49dc6ee0b717d9cec4edf3695d56c93f61eaf6ce7ab5f4acb7b39eaf7d2bb05b8cdbcee7b71dd9aeb56e1fb4bd38fc6ed2babd9532a76a76add5ed35b89dc16e73b39d4bcadf9adade7cdca6e7fac3d65d4bb4bc93d4bc71b87eb0f61fa69b56daa6e27b1b96f733d8dd19b6bea465bfbd6e0ba4bd56d4797b67ff8deadedf371fb (by decide +kernel))
    (s 78 (s 143 (k 7 11 0x4ef54b27fd2346f64bef9b5aeb6f4ffe8da5b71bda5cc3d9cdb0f6371cecffe8fd5afaf646dc96df3a6bd5fd13f61c7fb7add0ee93aaba73ed5f8cda97523357e5bad5a53655d61ca5d4ad5db5eea7e48d49b8edb6f57b2d7d6bb399f7f2db4fead7e73a8195b68dd5edc96df36d5d38ca5a77f1bd55fc46deb727b (by decide +kernel))
    (k 8 13 0x7dea9751b50ed7bb0ff83ed5ee6b6fbd7cea37e876bdd7afcd6e3bafbf8cdc775eba71f9ada3f5f3e8db5feb575f7719b3bea97633e77dc3dafee33b2392761fd3f637b8cec5eaff8e74cb2fee6bad5d8cdcbecff62bb9cdc4f5f74f763befbf92ecb68ec7ff7cdd0ee27b1d9f3ef3d6bcf3d2cdc6f6cfea1aab6f5b9adb5757ff1dd7ddc66dafafbd8edd0fde7abfd79fbd6e6b74bb7cebefdf7b4ff47dacf66bf4fa37b199f7f5fb4fdc6763befbf32ea869afbd6d7f739b39dc975e748751bb5594b761f9bd1df8eed266adbeed43b11f9aea06d4b3775ab6f9d5afa865edbd6e4f76dd6af9075abf27b8eecd689d39da1fcd692dbe6d6bb1df6ad45d6acf99bbaa19f34cee7f59f5f330f5af13fd3fa73b3fda36a5dd0ee5babdf4afa8763be8bd7cd2db5cea074fb783b5ecb5b48ea2fd23b3bb6adc9edf7729b (by decide +kernel)))
    (s 73 (s 143 (k 7 12 0xbfd52f9df597477ccf68dd6acdbf6bdb2f5f71df45f6c3d37dab6df3af9d94dc5e4fda575434e767b2b7df369fd82eab6e4f6c3d4afc17e33667d7cea7ece7ec391b6add82ebd645daa6cfba7ff54ca9d46d1df33dc6f587f1bd7dcabb56dd3f5b7b27b39c9fbc1d93ee3bad5a3757fe53ef5a53b29d5bdbe6ebfa7ff6bfc4fdafadbba5f9af587eada27adb93f733b2eeab68ddc16cf764dd52fb7639f93754be97b82eab7d4b49ee331375f3aa192f417e5368db82eb57d6f691b (by decide +kernel))
    (k 7 11 0x1bba73d4ffc9f55b72df4fe9cfe3b6b5b96ea366bf97756fa7bf44da364fd9b765beb7f46c91b6adaff4fbeb7f83ec76d6bf35d6bea2edab6f3b9aec97e4fafbf9bedb7e4ff07a3b66dd46d25b5adbe6e37ac3da1e9b69bdcdf67f6a9d39fcced87b1bb4ae9cfd5baf9f5cfe0ed2baa1f39fadf5736add61ddb6d43a8df56c91b93dbeee4faf9f6beb2f55bf2fb3fda47523b27b5fd9af5f327ee27705b (by decide +kernel)))
    (k 7 14 0x95d93ec77d6b74dd8ed5ff48ecefe4f6d5b6bed2fd2f21f5af3774cba95b30d9cea5fa7f5bb25ed2bab592f1c6d43b0fa97ec3d87fa5ed1b743b46e9ef5231ced2f2dee3bab7a1f357e1fa9f91b6a9b87ea3767bb1bb6bdaaf4dbed5f4acdbd46dc6f5abab591b36ef0764fbacecb687ea37daf6ddd4aeb766bd83b4fd996d6fa5dd6eda5648dc9ee0b681d5ac81d4adb0f557b27b3deaded53446dafa81daeec46e4f70fd54da5f5572dedab6f5b (by decide +kernel))))))))
    (s 121 (s 109 (k 8 13 0xb5d83fb5e9aec9e49ebefcfff33b49ec9fe6727ed3b683d96fbef4aff2f8bfe69d4eea86cff68db95ecb760f73ff43d97f67ff2fa53e69d95c47f39ebeecffe8db49dc3f6533ef5f7a4fb9fecaec9fb2ba5367fb96eaaf4ef705d7cca1ba3dc9f557efbf95d33b5bd9ff4cba919f770ff4aead7e5fb5bf3fc83b8dec47ce7a93b46db5ed27a71f4ad11d86c8dd49f9deaedd6ee0f69fb62dcbf527357e1bb19d97fa4ed1b6d7f8cec5ed2fac597b41ee03687d97d57f4bed17e534fee4f46f543f2dd82c8db91ea76e23aa1a57f1996b6d7b46ed274e32d6e1fb29f86c5fb39eaf64eeca68edcd76aff0db41dc1ed8bb05a33b19d97dc1763340686d23ba7dcb7667417503723d4edcaed376cfb (by decide +kernel))
    (s 107 (s 103 (k 7 12 0x20f50f4af4f7689d82dbe68cec4e1cfcd7e471cf61b2ded1b665d5aea2f56f316e536f9d86da274dba91b93ed1e91c8db6ad9a6d2fad5f7cc97d91fc9e6aea46d03416deb6d5d3ec73f39eb17d1369da33af98fbe97b4fe9afcf71cfd8bebfd44c8bd3edb56d13a818d7a7b8e7705b46da4ed07a89f62fab68de9f69eebd640dad6e23711d45e9ee56ea3682f996e53727d36ec9fcc3236d3b69dd8efab751b187d2f416e376a1b (by decide +kernel))
    (s 79 (k 8 14 0xf9d39fcb7e4faf5b46e9de93c95d4aea2646fb56d2baada3ba8db82da4ee536f5d9ac73d8ee9cfd1b693b49ecafe6ff11b89ecbe31eaa69cd23b9cec8fcf76f9d9cead6d27a6b97f72bbabdc8f65be8dd49dd2ee3bb39d46dc47e3773fd39fc9f51b75dd39fadf4e7f23b46e9af51bf39ba5cbfbabda2f6471ff56f727d9fcb78e7e8df49dcb6e4fa8df88dca6d13a93d9cec46d2b727d4af946cd34e74e7f11f4ee9a62ef9cfd2768db9edcb76230e7623a65b8cc83b88ea0f4e7356d7f6b58d3ab7d39dc9f4bfa73b49dce764f1cfe2368db99db16deba939abe6bd54e9afd2f4ced6fa69b35ea5639ea2e6ada4ed1b701b (by decide +kernel))
    (k 8 14 0x4ff66b21e80faff50f48f50f406e673d6e47a49d91f9a6a3da6f66b4a6d8ba8db99eb1643dcb6cbfb2df9fec16ce7ef9d96fcd6d3bb19b4bc95d3ec8b8e7b13f8cd2fd7decae9fdc9ecbf68db49dc6f61b0ff527f2bf95ea4fcd752ee3bb1bb34ec77d1b4cece76c5f80cbff30ea4f4efb29b35e9de2bd47b8dec77e67673b35ec6fcbf729d2bfc4768f64fb62fa4f51bf01b9fdc174d3ab5f53dc0641ea8624fa37637e89d44ea36c9f657b44ec4751b71bf50ecdf51b72bb39db16cff6b7b9fea37543aa7b50ea76e5f6c3b (by decide +kernel))))
    (s 103 (k 7 11 0x20f58ba83f89da1fe57a97b98ea37d4bac5b43fa0fcdba6f937737b62ec3e24ea3756b22edf34aed07a73d4bc9bbaeeb16d53436d1ba73d62daa691ec06c9faa7f43d13b54ecfe93d2bb9dd9a6ce7a81f40ea5fd3ba4d8d743646da6ee73a97a27a73b0eea46d07667d8cec3695fa5eecb4676036618fb6bdb96ece7d4fa91d53d37b5fda2766bf2792f691d44d05b7ad9af4fbf27d35fa36c9ba8df35fc674fb697f5fdad7503a4db37e9b6d4f693b (by decide +kernel))
    (k 7 12 0x77d40ecbfd4f697d53fc3ee8faa78cfb01d62c77b49ea9ecc368dd80fa5eccbaf5f7ced2fcefb39b4bd2db8bdcff66bf01f49ea4f67f729b95ed3ea7ebd7e3770bb85ecffe03b3bd85dc6ecc3719d85ca7d9ddd1f66bb29b53ec2ee17af994fb3bb30dc4ee97661d7cc93f30eb17e172464dd2dbaaecb67adce6d27b2bf9afca7d1bb19a03697b9bdbd758ba5bd48d2db96ecce85cf5b9cdc3763325ee1f6bfb (by decide +kernel)))))
    (s 122 (k 5 7 0x4af56fe9fa3fec3f7dfc8f56f41756ff1bb4aea5fd876c3d7cfc1edabaf9a7bb05b6aeccedf76d7b (by decide +kernel))
    (k 8 13 0x36f603e91d6dfa5f57bb27b61da7ed1fa73d4ffca6db7e8dd47c93a4fb1fb61dc1ee03a7df23ec7fd373574cf42e80c7db44dc6f513ad5d94fa4f65769fb8fdd2f64f42ed27ad5f46fc06d876b7b4dec9e55eca68fdca7543e63d82c8db62fcb7653e9db6bdaaf63bf1dd9ed27b94cfbf9eec47d434aee73b29d93fc76e4fb39a7b71fb8fe97fd0747f60b236d0fa83f95fc7e5adb3ed9fb1fd6bdcf75ab47f63b70d8c3683d38c9bd3bea7ed43ad7b30dce6d57b1ff4ff9dfdafaa1b93da76e1f727d91ec77e5b50fcefad7a4f69db52ead6b6ecb7e6b4b752727fe4f69db94dcb764fa73f50c7d96b6cfb94ecd770776d91bb39f8fea37e3b70fd49d35b38da4f543b2bb8efa56ccfa8791baa1ab3f23b92db16e0f705d9eec7fd8b6a1d94f9a75431fed6f6b5d8ffcb753bf27f95db3ee176f9b (by decide +kernel)))))))
    (s 135 (s 84 (s 150 (s 118 (k 8 16 0x113afbd5cdbbf5dfb13f79da1ee4ba69d55eb9f51f6b9b61d0bd8febced0f6d5b36db3f50fe6df62dc7750fa69f6afa2661da36d13b1dda4fcaf5e744ed5768f987a9991f4e74ffb399e7a89bacda6655dbd6deba99957ec5b3edc8f68720f4dbf07d83ed86cfb62db8debbfcdf6f3973a8fd2fd39b94d21a3f68fd46fc976b3f07d79d23a5364dd55fb9f51f739b36dd87653f1ff41eb57de7669b1cda3f57344f5dfb0bb26ea1e3bc6dfaceca634d8e6df7ae7d61d13b85c23b33d9a7517e77973a4df35d0bd9cfc7f4d753ec4767db1eda374d7eabf79d95f57323e34fa1f51f1c6d3f757b3be9c63be9c67ddaaf4fb67f9b7a57b79eadf5873becd767bb8de9b7cd344f5cf36e38dbbf61771bd8de9bfe3f5fece3a7d85b707b4deaffd872af50727e3fdb167ddd06cd7aabd61dafe5ceaffd873eecd3b1f9b76abd83fb3ee576a5b (by decide +kernel))
    (k 8 14 0x1aba87d98fc2fe23ec5d80db5754fe6ffabecc7cd347ed87e9ba17a7ff62ca5b44e9ff54b66fd4ad977e3fac3f56dae6e0b6efb88ec0689ec6f66322751beada3f6c3b8fea27ccb1ef513e95b56cb9b80ec7fe3facfb52dc16dcf69bd53fc4655ecc763f729d2efb57e276d5d53fc2f5df6c3b4dcdbd62fa96e0b669d53fb0fdbb436de773dd53fc0662c99f91eb9e82fc07d8b296d8bb3dd85cc5933b71af36b7db8fbcf64748f66773d94f73bd26f9b644fc2eeb3731b55ebce9aedc6de7aa7b8ffb0f6b3eeff8fecf673dc2ed8b4e6dab6f5b67ea6fd6fb05f82eb3ed1b6e9b (by decide +kernel)))
    (s 162 (s 118 (k 8 13 0xa5d89d3bd86fc6e46eaaed8768dd8fed1fd57e67b47ea3652fa7ed2fa8dd4fdb0edf7721d4fca5a1be7dd8fe9aed4beb9b25ed1f6276abb6ee9a7573e79b3efc4f51b669d82c8d94b6b7b89ec8686fc4686ea1e52ca7d2bc9bb8fdb3ecffa9ff8fea3756f68dd4fd9aed2fa9bb56ea9ed876f3b52ec1f4ef2aed0fb1ff8dec46deb2af64341650ea3753f47ee53713b5bd9e7667a6d9ab687d55db0eddf747d67d07f91fb1753730e50d95755be7d95741f537316e23707d4dca5a3ba8df50d61b5ce9e7d73b01a431e7cd36add50dd1ecfbaa5f3eeae6d5771fb6ddab74fb21f587156ca3a8fd46da96cfba8d91bb6df55ed26cab729b61ea9688da3f51bea5f80db0f57318769fe61d4fda96e0b6d5d3fe9f6deb6e7b (by decide +kernel))
    (k 6 11 0x4375e7ef3d7acd5b43eab7dcfec3f34ce7d6efa66d13b33d7afbcf63b66db6ada9ed0fb07fa9ec4ed4bb05f74dc4755bb1fb82fc3679db3ede7b1df74fbd662db5f5ebea5d46d11f52eab661ea36e0b6efb6eea975bb19755b6cfd46dc16dcf701b (by decide +kernel)))
    (s 54 (s 144 (k 7 11 0x3a75cfb29a0b6f5d35d05f80da5761bac3f46da26d87af5d4cdc175cfeef987af3b6ada9ee3bb05f73fba667db5755743754b6c5b92ec4fe4bad598771d8afaf3d5ff9def0bb25f1eeda768368da7b6d5d86d41f46d65b8fdadf59f446cefa8f9cf6a5b55eaffd6faabd5fdbced6fac39df6d5d55d69da8d3df8ddb9edeb6edb (by decide +kernel))
    (k 8 14 0x13dd74ec96de7b0db73eb6f59f26ed57aefd79dc6f55739ed876e9d9eebbedcf296e0b6c5d86fc1767b6f5baaeaafe1baf5d47ea97cd3701b9edc9f61b4f74d356652d05ba0dd3f5dfec3fa3ed5fd4f49ee77557d4bb3db94dc4f56fec3987ab7d93db6ee4facfb92dbb6e7baa1997417ddfedbd89c95d46cc3b52d05f73dd6754b2876db6efdaadc4f6dbf55d8edd06cbbb4f9133169ffcc6e0be8dd4ccd5a1b6f3b9eec17e1b297dd3701d62ca5facec36b3eb77e0b476dab6f5b6deb3e8eeca761b6f3b77eaff63bb49b79d9ded87aa1b79ec975df6f5b52ed0760b6f5d8edca673dbb6ea36ddd8eebd6d33e8da1bb01d62cf5b52dbcf61bf23d8ffb9f5bbf1db86cf5b6adc3763b2e7d8733f5df47fe4b6c5a57a8fd6dd9f749b6cfd88daff4ef755d80fb9ed4b70dd6aec46d13b11f1edd57d7fac38f371bd92cb7f6edbd6ddb739b (by decide +kernel)))
    (s 42 (s 144 (k 8 12 0x227ac391be89f61ea664afab66aca7b6aec775cf6e999f6efd62d9a74e347f5cf2af6b36a7d9ddb0ee1baa5d7ddc76e6bb35d8fdbcf5df1dedcf44ed33a7df7adbb6d0fac391be89f56eb5653dc1761b3cfdd333eddfac5b3eec4fd33acf937683d34d1dda0fc1638da96e23b35d92d59f52d1fb73cc3b77eaaf513e998fb6f5b76ddbed0fac391be89f4ceb5653dc7760bf0dd79dba667dbd758b6d5d52cefd3bda3758729673d9af4fbef5b76dd46d1ba89f56eb5653da9f5abf05d73dc775d36cfb6aebbfd8b70ddacec97677a3fb88dc374d36e798770dd7dd1db79ebbe3bfb575df1a6dcf44eddfa99d3edbd6ddb78db (by decide +kernel))
    (k 8 13 0x105d77fb9f587f05f46fc475ab689b56ebbf5e7227cbbed5b53da3760bf05d74dc7f61bef3b67dbd767bf0d98b71fd73d1fd80c69f8fea36d4bf3bb4ce9f7573669d41ea36d4b727b44eaaf60fed5d77da27d1b67d987729d9afcefe0bb2595bb35b8fdcf760bb35b73dc4ee7ba7d9eb6edb61ec17d1bf0dd7acd5b6aea3682fc2ed33b0dd79ea27cbb6d5b53da3760bae9b82ea1f54fed5f86dbced9f70dd79fba67acc5b82ec06e0fafba53b0db79f95f5b770dd67daff5e7f25d94cefb3bdae758750760bf07d8eda96dcf6bfd3ecf5b76dd46ddfb11f67eb57de7f0db62ea97dd36efd73d01b86eb163ceb57d8be99b7adca75b7b35d4dcc3ba7dcd7653f0da776ddd79fbee61ea966ddc76c9b3cf5df1ded87b3df6afa3754b711b8eec1fe034d7e03aa5b73daff4fb3d6ddb739b (by decide +kernel)))
    (s 30 (s 198 (k 8 12 0x46ec17ddfe99d79ebd66ada9ed1ba89b6aeb9fe1baf3b67dcf761b316debb41a27b41f9adc4f58736e67d25b6aed0763ff3b94b6d5d52c2fb3ee916e536edb4ceb9f5df3ce6ada2679ec175b76c5b74eb9f60bf0d9e76cfb92eb9f66b701b86e9874af36ed9f3cf677e77b6aeb0fd436a5d73dc9761ba7db7adbb6ea3711d79ec36d4bae9b73ec06ccbac59abef5b6aecaf653725d5cdcd764b1f754bf11b73cc3b62ea968eda3f54bef5b76dce6d1ba89f4cebd75ab6a7b8feb57e0bae7b74ccfb6aebbfd8b6c5d4dc7dd2be9a6d4b70dd53eb56d87735d55fc363efbd6ddb721b (by decide +kernel))
    (s 156 (k 5 9 0x6eec7f573357de7f0db8eea97dd36e7d80db575eb6a5d52ec4673d25d88ce7ab36c3b88ec7e8ed9f75eb6edb (by decide +kernel))
    (s 144 (s 168 (k 5 7 0x89d4ce9974bb356d4f6c3d82fbce74ccfb7aeb16cd3a7d987b73b52eb9ece3a7d9eb6edb (by decide +kernel))
    (k 8 16 0x11ba89f6deb16d33aa7b79eb3ed4fa7bf61fbd676d95f5dbeefd6dcd798b6a78f7acfb46ea26cafaedf77eb5e6dcc5b8bec164cca7b67c8dd44d99ed2ba7bf76eb5f58b6a790768f98ba7db76ea26c93689d53cdbd62dbcf59f6f5d3dfc5e76d96ef27713d79fbd75df7019b7ad798b6edd46c7b99f6c3d4cca7b62e977d1b226e97689d4ceb5653db5f5cfee999f6e9d7acc5b44ed3feb3b1db7ad41d79fb9e89dbb6eaf6e7d73ebb692ebb7eb36c3b98ce9d6bdc9766b5cf63f39e76dc4edaba7dd76fa96deb769b79ec77caf3b7d6fac393329ecf7acfb6dea0fcfb316d8ba5df46c89b73ec9767b3b7e4baedfacdb0ee633a75af6d5d52e9a7d131f676dc4edabaedd52dbd6ed3607b4ceca75ab6a7f94ebcfdd333ed1ba89b6beba67acc5b8feb9e89fc9760b2966acc3b3eebd6ddb76fb (by decide +kernel)))
    (k 7 11 0x101d92ec7fddb705d79ce7913b29d3edbb6e3fb05f92ec463eeca6ddb759b61dc3751badd9e730f5cf705b52eba6e63705d77fba694ec969eecd68fdbb6e7bb05d76d35b73dc4edd3ad7b76eb57e7bb01d76da96deb6e9d61ebb6d43ee9d65dc175d3f0dd9aec76de771fb55eb0fe0bec3d82ec7652dbb6dcf6c5d6afb175db296deb751b (by decide +kernel)))))
    (k 8 13 0x82ea37d8bad59abae7ba1eb9fdd3236e0bef5a7b729d3cea1fcbbeb9b82fab6dd3b0db98ec17dab376e47b41f9ac8dd92d9f769fb59b61fdb766b4eecd3aa591be7da27729b76db7755b417ddff13d61ca5a0bee7b98ea2689eb3ee53f05f53eb0fdabf0db79dba652eb567adc8f61bf41f46ed4fe03f0da6b68dd92db9f683f1db82ebcf4ef73bf73d25d46e9f661da86e536edba8da37557af5f4cd94751f237e3bef5a1b296e23aeff86ebcecf3a4df6ecf5b6adc4765343652e9de73ca5d9ddae6d57b119cf30ecfba79fa0fb763eea3e52fa36e3b6ddd3efbd6ddb739b (by decide +kernel)))))))
    (s 147 (s 118 (s 109 (s 77 (k 6 8 0x37ea7761b21ed43a81da9f9becaf687d40fa7695da975f7f1fa9fb25d8fd95fe1b6b996f6a5d7dfcaf523aa1943afbb2bdc36e1baf9d95da975f7681b4bd9a7507b29b96e9a7d0fa69f5eda5ecffa77b5cc87d7ce9ded3b6efb (by decide +kernel))
    (k 8 12 0x14baf9aa7a3bf38ebe6d4bb05b5bdda7673b33b52ea4754b54ee67416d23a9dd5cd8efde769fb74eaf754b6b9a57691d52c87d56f9a7d3f6a1d17ed6f4af691b9dea96d2f67dd48ea9638dc7fd0fa8dd38d9a6d87aa1b29da8756f15f52f691f5ccf3d86eceed7bea5b41dae7513e91a0b567523296a9ea776bff45ba5dc7fe3fb5bb4fda9752f677b83dca74e3a91f34da8662ea9630c83b44ec5e52c77b44eb1641eaf690e9ded4b6c392f677d96faaf65348632eca7d731a6d4ba77b8fda7edf769fd6ad53d8ffcd7df7a9fd8fdca6e43276dcfb1f90ff29d82d1ff4fda26ea7b23da9c53b44ea1fc776c3b5eeb9e5eeb9e7ce90fcef777b96eca7d7bb2d9076f3b90ed97d1ba9fb8fda96dcfb29f83ecb6cffb45f88d9f7df70ef5f756e94fca760b745d88dc7ed736efb (by decide +kernel)))
    (s 103 (k 7 11 0x22752f1f7d3f47fcd7f13f35ea0e37fd2e7afa8644ea8650ed17e1b1aed3baa7b95fa9f4d3a71f35dceed8774bda9ecd7477276e5767dd9afd2ea5ecaf4c74d6d436abb89dc1ee8bb53d94ed26e77681d94eceeed7b3b94f71fb50ecb763f5076a7f299036a1d4eda6ee276f3b (by decide +kernel))
    (s 115 (k 6 11 0x2a7ab9fa9ed6ecfbad5917713fadea2feb7a9fb47f9af5dfe77d82ed5fe4b50e35dd2ee4bb35baded0fe83b05a4b71fb89daaee53a8bf8ffcef51723ee8ba8bfb5f9bf55752eddf6c3b (by decide +kernel))
    (k 8 12 0x1a74fbf1fd48dce74efa9fb52db1758ba91b2bdc7f54b44fe0fa83b43ea963bdaaeccba65d4cd9af54b71fd52d1fd94dc7f62367db5cd9df687a9ff89dc2f4c7a3fd45d9de1efa6765319ed6f667d3bed1f4cf71fb55daaf4d7ef5fa5cb9da3ea96e3f69fb7ddafee17a57973ab7b4dca78d7b3bf83dcd763fea1a53f35d90ddafe9744ed0fa61f35ca1d5ed13b9ced1764b44ed4fb23b36da8750fa9bb99ddafe3fa6bf33e9fecdba6f94f753fa5dcd75f3f45da4ed5eb7ddded03a9d97beab8f3a89a0fab9b82dd4ee576efb38ec8690e9a6e3fe9fd4eea3ed7b729d3cc2fa53a6997b1c6d3b59f653f0d91fabdbaad996e53b2dd94c69b77ea86dab69fd94fca76771c7653f2db34da5f53ba8fb5eda96df76c3b (by decide +kernel)))))
    (s 116 (k 8 14 0xa9eb3fd8b417df3b2df5eea57d9fa69d6ddb16d8bacf94b71dba2eb6f59f27fdf36a5d91d3bd8fd379b76d7aa7705b52eaf7ea7abd99ff61d82fb16e5b665b94dca760babdd9bd2db5eed1682ecb6e5372bd5efab6a2fc17e77b37f7adcf6d9f6cfd8ecada8bb29d4dda1e5eda9ed37a9bd4adbd644da06d7bb0bd73da3edb7aa7a27b51d46fa6f55b751d94ca5b6bea9683dab75f36dbb67dc36e1bb1d9b7e45d4fec76d036e7d5afb1646dc2f64bf25d90eb9fdf33d6e7b6f9d86da076431c75b739e40e8f6e836cbd8cdb9f51b71db52dbe75e733fddf26fdb7a87b73ed07617f079e720fd9f725d86c83f6dda96d7b69db (by decide +kernel))
    (s 115 (s 128 (k 7 12 0x117b6bf46ed3e47f9afe9768bd8ffa3f517ed7b9dd9bf53be8b933ab9a43b359ab66bb59fc8edebb49fa2ecb6a9dd5f4ffb35d3cdb56e976d7d32fd2e5ee97652c9db6beace6ada2eea7a9f9071f768747e3bdaaee2768dd52ca5da2dd676234e75134d6ec35164edc9763f4cf66b6a5d82fcef6674d6ec3705d61fa4646fa664eea96e8b6abb8bec47d4bb35b56ec16d73691d9cd35f6ecb591bb35f5cd05b94db2ee47b5b93fe8ffbfea3eadfaced1fa8bf48eae770368f973b4999769fb4eeacee3f70bb (by decide +kernel))
    (k 7 11 0x32eae7d23507663b51b9edc7645eaae55ebced974b6e0beb3d9df9df4d72aed57b3da83f35a276f5b45ea7f55768f9ebacbb6eecb68ffae7d23417d1fa87d47cd5f59db2e7ada26e1771fd88fbcfe6bb25f65eace88dc476c7f1fb47eb2fcfba6ff4cfd27d6770bb7adcf75ebf19d8edc4f653695da8d39a3bf6bd79fcb6e3f6f9b4edd0f53be47f4fee5fe2771dd96d1fb6bcf5f8feb5e6beb5655d53d89fd66cf36abd6ac89ba9ec4feb7b5bd55d13b65d1fb94dc16de7a6bf8ffca755744edf36cfb (by decide +kernel)))
    (s 119 (k 7 12 0xcbd61fb2f51badbb9edb0f5bb6f58ffa8fa57a87b61fc46e47ac3f9aeb6edab47e88fc7f4efea19abf2dd5edbe6e3faf5b4ed9df5f735e46ea97d3fa9df4eeca6d7b6cbb88ec475ab6cbd99eab6d1fb3db8fed4fe57f23a5b705b43ea375571fed7b6c3b80dbe7647af5f3bea96d576d7af3b93d48fa9696fca6e2323766bb1f94b6f9b6ddb16cdfa81d3cf9be4dd9e75434076a7e6fb8bd01d83dcaed87ea7b (by decide +kernel))
    (k 8 13 0x85ec07d73b0593ff39da2d37d83c57b83eaaed3fa83d4fc978ef6a5b8eea5e8fea5e86da6eccba77f52f9df61be99b50ea36daf6c5b8feab7d1baad98b6add41cb5b34f9a750fed7d32daae41ecaf53770db50db3ed03a83f4cea1e48cb5d41ca5b4fd9dfe0fa91907e8dd4ddb5e50da76df36b7d6aeadfdf76d7f7ada7f63be9df4eea969efc676db2b68edb16e53b53d94fa0e67dcdf53f4f751369bd67dc7ee0b69dd4ffb0e35ec7fe2733ecefacf98744e82da9f6273d6dab677d88c9da3fb11f35fa5e9bec4749f59ecffb53b53db0edebab9f3bd1fd41c9b913f0bb3bea6fe53ec3d98ea6ed036f5d32cb9b53dadedbb6f3b (by decide +kernel))))))
    (s 75 (s 118 (s 119 (k 7 11 0x1f74fba6bb44cb7f7deafee23b1bf7dd4fb88ea0f67ba89bb1dc5f69f69ba37eb7fa5e97e4dcbfb7adc7f4fba6bfa7dbd74fbe89b46eca64fce7d50c699136b9d82fcb7e4324768be69d73c89b4fd29badda1f57346e99da1f48be89f3de99e4fdc7ed6f6f3d5bc9f97f713b (by decide +kernel))
    (s 121 (k 8 11 0x3d75f741e40ec87653436d3f44ee1bb07d89d2db55eb0fe27f5fb46db6f55bf05d46daf74a318f54bebfb52e9f6e27a63f6dd1fd61dd7ee53a69f3cd51b40da9757369bb88ebd64cc83d41ec4ed7b6b9d55d45d88fc4e61c65b41e997cd3b1bb55cf5b3edaaf567a9fa43e69f82d13f32da36d07b0df5fea0e32daae41e9afd736a5b5bd9f75ebebff43eb0e8eed2694d3bb83daf74ef26fed7ef5d4deb0ee3766bd9ff9de5eeafe59dceee3f753d4dfaf768f6a791babfb4deaae4cec6eed72decfba89fa9ea6ed4f30ee27735b (by decide +kernel))
    (k 8 14 0x44f627ac3d47dc4f56771fd8dd07f61fc1f557e6bf40eacee2775fb46d9af6772e75ebb1fb8ddc6f4c3b1bf83fa3ed7baa7b61da7f63feb395be7d943abdf43eab6cc769fd3fda474d7e81d59da36e27735b9dec7fe37eb3d59ea26cf7b1b93f713b5bdb9fd1fb0d907a81d4ddcaecffa2d8ffb4bb83dcd74fff0dd31e9a7d7b23fe0368fd99f9fe95da6ed1ba57d47dc1ed87657d52e9fed6f18f4df247d0f316e77aaba77ac3b55ea1ee6b707f8edb6ee53a9bd2bf9a7e4376df9deb17d8baa5b94ea0647c9bb8edd476a3b17b4decef5abe7dd44d29b7aec36c7b66796f65fd89c9fb5fdcbf5b7b77b52ed1ecc7aa5f2bd9fe8fed17623729f9de9f7623ea1a5376db5bda37543b47b5ee95ecff546d876fbb (by decide +kernel))))
    (s 98 (k 6 10 0x1f751bad5d3efa67cef6a19af6a5d46ec46d43476deb33f4efadbb74dc17603af991bb11b6dfb5ed33ad5f7cd1bf7adc6f5573e7e276efb (by decide +kernel))
    (s 83 (k 7 10 0x2cf497f3bf79fc77637ed7b79eb5e3ddc4f5e73d765bf0d9036cfb77ec366ec99b3febce40eb9fde7376debaf3d9aeb9fd03ef5b96dbcf51fad7903ed59eb71db79ea07dbb695b61d9ff5df17eb9e9efcf7b73f6edbcfd03b19933af5d40d9fedcf6c3b77ea07d376bdb (by decide +kernel))
    (s 103 (k 7 9 0x10dd65ec37e3b6d5d3eecf7d03671d86dbd6e6facba57a9bb7cd1bd8ffa3765b705f7acd7b74da074e3e6bd89fb5e3fdbd7597f1b93fb1df7ad13b7cdc6f59747f5af54fe27705b61eca76776cbf91d35d3eea9635faaee27701b73db5749746f53fba39d3713b3deb6e43fa7f627683b8cea975eb4eedd32fed7baa5a27ea5d8ddd9f4c715ee0bb0da27f5fd3fcf5b40dcef5f34b686fb6ed376f3b (by decide +kernel))
    (k 8 11 0x25bb1d96f2df52b6d7d73fbbe46dc17e1b4775dfa81b77ea66ddfab7f5adcb763b256deb6fbd5bfb0e7aebbf4cb699b89ebcf5f730ed1b6ddb3fec1673fbee9aea3679da1f56fed79df6d5b4ceb0fe23ad5f3efa367cd9f7587ed7f7adc5f5b73bed1bad5f6bfc7f673ad7b61da675ebedbd61db2ee0ba7bd65d29b3eea963bfaaee276e7b6aeaff5373d7daf48eddff05d99c4bf7aea969ddacf677ed7a47705d9aec17e536f5d4fed4e82daaee276e7b35dc475abec3f6bebd6daba9991fb05f47eb5ed57b13b46db9ee5ba69d6af9f6d1b3bed13701b (by decide +kernel))))))
    (s 156 (s 48 (s 118 (k 8 12 0x2dbaf3d7dc71b80c3dd6dce79f370bd8ffc1e5bebced9f4d7503b23b83fc976176e7b44eb3e4ddb9f5f3ea5b8edb6f5df3bf50fe7dd5bdbbf60f19f5abea596f64db8fdadf56fb07b8eeadfde771fd80cefb3bdc0768be65d3dd17d85dd3ee53b07f85ec06e776efd91d25d40fbbe85da1edcf6b9b43ec2fde7b1190719644fadee77afbf4eebced7f707d41f9e667dbd6e53aeff91ed17ddfe87b6ae99644fadeccba9ff44ea1ed4bab7b2dda3f56fa65b77ec47d13eddb6ae977edbb11b44f9e6deb6f9d3ccbdb45e99f50ff3bd35dc1eea3b3bd9adcd763f71bd8ded9ee8768fb94eccfd7bb4bd6dd45b91dbbedcf6c3b (by decide +kernel))
    (s 122 (k 8 15 0x39d37ca193beb9a17b2df32fa1f56f0b7e3bac3d77ea1ee5b65db50da26cbbaefa0321f61767bd8efa5765b6cfb3cdb9f5cfab9b52da1f53bf13d67f9e6dd32f6d3fb35f37c9df85e997c5baa1b50ed67cbb70bd25ec2e9ddb3f4d7e7bb4fd35b3eea87ccb2ded136e7d8ffc2e4acb9b67eb165cca5b4eeb3e5eddc6d6babdd79ecb7dabf1da7b6a7b8eeaf766bb3bb73db0f6bf477d7fa79a6b6f3b8fdc774f3f1dd73fad6d0fb359dfe87d73dcb6e176e7d5efa975cff2df3ccd5b85eb9fe5be79a6b6cfb40daf76abe659bb277eabaa5b5eea86c5baa1f61eb76ccbb1dd67cb5b40dd574aba9d8f7286dbb176d1365dd9dea5680fc2e67cd5b77ea9e67cbdb3cdc46e17abff8fecb667daff59727750333edd36a7d3ccc3f7dcd7b53ea7685ecb7ee36b7d96eb0ede76c3d5bc87b53ea765edbbed03a8f8bba63a6bf49d77da76dcf6f9b (by decide +kernel))
    (k 8 13 0x9eeaf766b6d5f5eedcf66bed5b43da376fbe8dd6dfcf6dabed7b9ae997d1bebd98765dd44f9f65cdb57517a9dd47d966e6bad59736a5b94eb0fe03eb7f7dddb76b3b2db6decf6e17edd987ed7a23f3dda2edb7db7b3dba2ec7ed7b30eedbb29d9bc87a23f3db6afb5ee036efb53ea6f54fa9d987711b5fecc754fb1db9aec4ed9f68dd5ffb76cefa87f52ca5d4dccfb6ddc36de76c5d40d1df8eea1fe3baf3f4ddaf6dd368dd4ffb6fdcf2775dfe95d53c5bb4eebbfd436a7da2fbbfe77b2db5edb6f61b6c3b50ebee50ea364efb6ed6fa9dd9afcf66ddb16db7adbd3bdc36daf6f3d62ecf6e3faa1db6fbced43ac5b9adb17503ae9b86dc4eea3b3593beabd1dc6798b6dbf4aeb1674dad754b39ee3b6f9b (by decide +kernel))))
    (s 21 (s 118 (k 8 13 0x85ecb7c7bf29d5bfbced6fadbb83eb3ee47b07f73dc3753729fd33f1fd55cb7b79fc7f557b0bb5bfbbed7fad590fa81b79fb3ed57a87f9dd0bf73dbd6e77a9ba0f45e3eec7fd4bb29b5bfbcee9fb17f44ea1fdf7b4fb5bdbbedabab7f8ffcb644eb57e236b7d8ffab7623745b6aedcfd6ff3bb6ddc2f4afe7f90fedbd9ddb9ed7374fd52eceed3756f69fe9fb6aea9fe5bb17b83d73da7fc5e8fe95e41ea1e55d956cafaa5d5cd9aed6f6f3b8fe95fd0fa77ba3ec1e9aec2e8ffc1e43da7ecefa87f44fc3757326ed6f6dbb8fec37dab3cfe3fadbb67d9ff5b7f1fd85dcff617f4fb6dec7f61773bb73dc76ddfa6bd4dcb7bacec7fd371af51327fd9f41ecd7ab7b53c5bb47e997ddfaa796f356e0fab78fb689f52cf5b53eb6e47f9e7d7b68bd40e9afe0f68bd3ffbbed23aa7b55e9ff5b767fda1ec1ea9da2e9dda3edcf6c3b (by decide +kernel))
    (s 98 (k 6 9 0x277aa5d7cd37d53cf5b52ebe69bea9e7adb3ede769bd96ea96e1be55db6fa3768b6d7f55e9e751bad7b4dc3bb8edbe6db7729d47ec77e3f68df7aea96dd36abd44eb56d0feb7f7cebe75ab713b6aeb6f533679d31fa1e6afadedaf6efb (by decide +kernel))
    (s 103 (k 6 10 0x21bb1df7aca7d89ea87d0f6a5a1be83d85fcdfe6fb1fa17ea7b7adc37537edbb79dcd766baf9b89ea9ea9fbd7d03683d55da0f54f3d7e27aa7a036d5b73dab755baa5877436d5744f54b2f754b3d6d036e9b (by decide +kernel))
    (k 8 12 0x37754bab99afad5b73dc375afae79ab699b9deae756bed5a6b70b9cff3dd77dca6df3af5997adb9ebabd9876efb65eb774cbe71d6bca5b7acc3b7cea0f66b6b996bb35f94ddb75eb4f63cea369adb56e276e7b73ea97dabaeff5cdbbf587687d77fb0fd6f47f50f39edeb70bb3fdb0f56feb9d79dbbe6efa675bbed5a1b6f3d46fba6e6faddf88fb0fdbba87f77fa6756f6f3b43eade77fa1f4f3ed7b6adbd6e5bac3f74cefd65cb9d61d2df9eceff5bdbd6e176b7d6bebd6d33a79d5aebd69edb56ddf701b44d9e7587ef5f6bfcf757bb35f99db576176f5f5eeb564cfc06d5bab59f36e7b3ceaf7d434075eb3e699dbd75f344edaba87d7adb0e85dbbed0fb0bf7aeb77e3fa918f7a91d40dbd6dab6bfb4dead7d03abdb43ed4f63b26edbb6b7b2aeb57c47ae7a1bad59436ddb7cea6ea8fcf65edb0ede76a7b (by decide +kernel)))))
    (s 30 (s 118 (k 8 12 0xf3d77cefd8bec97e176e7b6aebbfcbf6a5d4dd95f523eb7f6afbcf57fecf93b50f5f7f55f67ea7685d01b96da96e7771fd9afadf60fb2db47eade8fdb6ee3facfbb0ec7e6ad0bda7d25b73dadf5cfa9da4b6b9b83ed2763f6fbd5ffb3e2fdd6f617ab79e7677d6ddc2f5cf74fb73e937ec3f07db6dc7f5ab6c5a776a5b52ec7f66bea596f6f3f86eae66ddc3763fecfb4ddc76d6fb3bf41ea0648e9775136b7b79da2757f3bed1faabf47eaafc47f4fb5bec6fe174eedcf689d40e9e6de7ecfb7ada2f51b2265bfc7f59f41fcd7ab7b53c5bb53e9e7d7b735d53fc7fe3fb3391fb33fa7dcee80dc8f5b7f43db3ea96a1fc76e3766bdbffcd7e77707b73da07503ab9b5eea07cf371bd79f9774e3e9ff3dcabd40da76cfb226deb6c3b (by decide +kernel))
    (s 122 (k 7 14 0x2975ab39f55769bd5ce90677dbe75cfef9d38dcd7d372f75df733b88eae673ebbe7cdc06dd3abdd33fbbee6ff49d73dc2ed3b69fd55cfbd8efcd68ffbbf56fa7df73dc2ed03689b7ceb5f52bef9f61da075dfac3d79dbe6dab6e9d4aeb0fcf36bdb53da475abef3f4feade77dcef5af6c5b52eb17d87b37f85daf7503aa5b74db5e85e98f66bf0b93b681d4ed35f85d53b85eb56dcf6cfb (by decide +kernel))
    (k 7 13 0x22756fed5d96cb98f7a55d38daf7e6bf29d5eed66e4b6c3b6deb57daf6d5d96c91d5efcbf4f3356e6b713b73db1753baddb88fb575ababddacdb0ee23b3dd6afca6d8ba99b6bdc06ddf6c3d4ed1dd9ad35d4edc66dbbecfd4dfae64eecd7d7b376d4faa7d61fb3edab70db79db9f65b39f63b73bd8fd35f9eebbed4bb1df73dc4ed3babda273bfdb739e61da3759f4f754b5b7e3b316e5ba9df62cefb73cd7b7cdc9761b137503e8df79ed068cda77d4bf29d26ec7ed1bf1fd52db16e3b6e9b (by decide +kernel))))
    (s 118 (k 8 13 0x85eb9fe5bb07faffc376a36dbb5febcee77a81d9aec2e4dc99b8deadede76abd85ec8e4cfafeddf725da0cabd43fcee96dc2fe77b1bb73da6760fa83b79fb3edeb725d38c8fd4ece9b52eba7ca3741f67eaff59f136de7adba23725da4ec7ee17e8fd43fb6fe3741edcf68db62ecd662ebeee6bb1fb52eb16a4dba66aec6e8de856deb72db5fecd75b7689f4ccddb8edcef53742f5372974d7a7db5bdbcedaba7bf55cd5d35e9f6d6f6efba4e9dfe2347f65b35762371fd88d45b5beceef0365bd3bcb7f3bea1e8ffd17ddf62fb6ddc1f603b3bb83ecefe3774fd77ea1ee3fb3bb85db9ed736bdd35e946d4ba5bd20fa46cdb68188ba5b94babdb38d907503af5b2be9ae53c5bb8decff6776e7b5cdbd74cb2ae9dec8f5df73bd9afc7ee97b3b94fb1bba1db9edf36c3b (by decide +kernel))
    (s 116 (k 7 9 0xf5d94ea8753b6c5a3b645f86ec4fe1bad7b67e93763f6c5f8eda36d5bb0df8eebd6d036cfd89fa1fddfa95d5acf3b4ddc7f61750754333edeb6bdb6deb9e8eebe7de736f60f3ce94dc775eb42ed3b68dd8cc9df94ec36e1baf3b7accfb8eebcfe3fef598b6a5b (by decide +kernel))
    (s 122 (k 7 12 0x137d67fb176173ee5fdbef56fb1f9e76ddb6aec8f65fa99f8dcc5b80cb7b67ca7d50fb0edaf6cfda4fbe748b44f59733ee0346f637b1bd9fda776373e6eb36b9d52dd46cff689d4eed866ad51b44ec7ee27b2dd44d49b80dcd6d67b2ff91c99d9ddc07d6f71bd44ecd6e77b43fa7d49b85db9ee23b13d6bcd7d2ffd4754f6c3b8fddaf657b35b4cea9ea4d23b80daaf513ad5f5bdb16d7ba9bf61c89dacfcb7d7b116d3ba99d5edad696d49b43e97ee176efb (by decide +kernel))
    (k 8 13 0x113d61c59f4eeaaee5329766bb11a532d6e5b6b9d52fd3f57b6ada4b735d94fcd766ba65b61db76e7bab9f3fedcfe5f36fdaf767d9ec83d9adc4edab6c3d4ffb0f56f6fbb61ecf765bb3d98770bb5cea9f5876ddb88fcf75abf29d55d5997be6bd4ec5ba3f2f66adb0ed8bb3dd88fc7e6adb5ee036efb46ea77d33ab9f8eea6ed8729ee77b35f6aec468ed3bd8fda9ee336ddf8fea7fd07aa5f4dccfb48eaffd8bec3d53dc6f54fb3bb67db56e5babfd53d1fb6edc36de7735d89fb0e61eb57543aa1da2db16daf735d8ffc7f53bf35f5accfb62d1db6dda8767b10765b6d5f5eed16d43a9df53d17da2eb6ed8b6d7b9eec7f58bf35b89dbbee53b01f9dfb5e96fc6f53bf29a6bab599fea7a2768dd5afcef693e9df53ea77ec3735b8fdc76dcf6f9b (by decide +kernel))))))))
    (s 165 (s 48 (s 168 (k 8 13 0x6aeaf680fb5f5bbacb97b4c6d7bb29b82dbbfd57b3ff9ad1dd89ea1ee63ac3b94db57647f07d97d35b92d01b73db0f54ff0df61ea27eb329754fac3b94dc16de771fd65ccfd27fb3f6db73bb9eebbecefb3bf5ecf3b9aec7673dbe6e27a9bf46ec17daf6e9b43eb9fddfab79cf56661dd27543ea5d5bfaf6e7bb3590fb07a4b6e7b89db6f653aa1b83eb9ee3b71dd94d29d79fafee0facfb89ec1e73dceeddb6b9d76ed67e4b759d9adcd760b4d76d373bd5efc76acdcc6e6bb25f73eb5e79eb9e85dbb68eda07dcfa81f5efb9f63b6ed8d3749baceaf7dd36cbd86d3df73eb5e8edd9761b4d6df36f5b (by decide +kernel))
    (s 186 (s 107 (k 5 8 0x8fea864eed96e1b4f75f3f059df6cfd82ea7667cdbb74d9775031e7d87efb9eb73dd9ad01f7aec1661dc176276e7b (by decide +kernel))
    (s 115 (k 7 12 0xbdd85fa9647e9a7ddfa7df79da3f5f3296ddfa7b9bbb31f82fca685da9f5e76b9b25dcd7663f05f7ccf9d52dacf63f42fdeb73bb5cebbfe0fa7ff99d35b55ec176c3eab91f6a79dbb31d7adacee1770bd77cf3b43dca76a73e694ebb7f13eb7b76ea9e3dec7fd576efb92ecf75f3f1dba1dca7603a7bb80ea9ee6b713b82ecc76533bed4fab7b8bebbfe274d6e6baf9f80d31a876c3b (by decide +kernel))
    (k 8 12 0x2775ebf0bf9aea77ddb6cff5ceadfddbec3f88ec3694cedf5fdbeed13ab7f88ebef6536cfa3bac393f6edb74d07d52fcefd6fac3b4eeb3e8edbe6db7687d61d19d6efa9edbbac59bbaa7b5cebb6d6f6a7d8eec1ed07aa79d34a75db713b67dbb754be77d9dfae6deb2fede7711d5ed0bf4dfd1756f47fd972e6d4fa87d94fbb6ddbaa197f713b98ea0764b70bf8beafed973d6e7badda23ebd9eb3d760b226e17a87d6edc47d7baf9b7ac9db5eecf64febd751f717b37eab74f3667b44ec7e6afbd65ec87b80d9ff50f2de95fa87513f29b76dc476034475eb6add82da9ed876efb (by decide +kernel))))
    (s 162 (s 118 (k 7 10 0x16fa7bd5bc9f97f707db2ea2633da0e8fea7edb7687d61cbfa67b35a6bb29b5bdbcee27af3f43ec4fd4b3d683db3ee3fa87d94fa275eb71fd94fae6d6f729d50fae67acbfb94ed1e3feddfe23b47b43d9c7653eb7b61dbbee0fab3967a8df5bdd9f53f1de89fc1e89eacee87677d5ec8bd83dbd76272cee6b6abd43fbd64feade89dca764730eddf6e7b (by decide +kernel))
    (k 8 13 0xf5d6eebbee1bb1197baf5b74cefd61fb6e8eecd673dc776474366bdbe6dbbae99e728767b357d7b3e6e536fbd7ad1fb4edb5f5d34d75ebf35d82db9edababda0bb13b82eb0eddf681d5ccb7f8cc6bd61fcced73aefd82fb0ee536f3b53dd4f60bee9f6ded0f66b39edf36bdd6afc4fdf3ee7d89fc16dd33cedababdf9aea76deb6cfbc1ed5e8ef9df5af6dbf77cf9f74d31d43fb57deb6c5b86ecd7dafac5b6ecf597fad5f4fcab9afadbb8fec4767bea7d56dc16cf3af5b61dbbed5bb3da67f11d99fcbe92d43ba7eb6fe274d6dcf701b (by decide +kernel)))
    (s 78 (k 7 11 0x33f5ab1f7ddbacff43dc4fd2bb55d9ecd5b86ebcfddb3b759f287dcf3e6e6b6c3b73eb57d43ac5a6bf0d9f36d7b94ec6688eb9e9afc4f5e7b3bb9edbe6d4b6efd94fcd692cedf5cdc4750faf9b88ebe667da1f4f7a87a6bef9b6adbe757b6e7d9afbe7d4b6f5b (by decide +kernel))
    (s 54 (k 6 10 0xb6ec6fd1f3d7e33527deba89d82dc3698dbb76abf59d98d7dd52dc16e1b4a6e53a8d9dbe95a1baf9f7adb5f61bef9f62daaf663ee9a1baab94bef9b76ea97e53705b9edc1762735e52eb5e82fc0673dba667eb9e89fbb6eb3b119eb725b (by decide +kernel))
    (s 42 (k 7 11 0x17baeff82ebcf5cf3b69dda96e7bb01f8cccbd73d29b73ec17e6373dd82cdda53b359db73bb5cdc8f603f19a7beedd34fa97dcfab9b94dbb7653f35ab36f3d73cfbd73cddb8febee76dceed876edd7dfa875f3b25a3f6efba4ebb7cefe87d50dbcee67b05f9efc1764b6edd53d35b73dc4ee7bb05d77dba643ea1f51b705f73db5ee23aeda7bb11a63356d13f11d86ea27e636d5f53eb3e5eda86cbbabd92b6f5b (by decide +kernel))
    (k 8 12 0x77ebee8febee82ecc6d4b725d85fc1694cadd82fb7676d3bb82ecc6d73749d8cd95d94dbcf603ae7b73eb76ddb4eeddbb35facdb9f667f05f98db0ee1baf9d8ffbbfdcf4f6e53b25b77ed276dbeedb73d35b89dc3760baefb74c8dd82fab673db5eccba9588b1f74d3735d4acbdb37ec17d4b6f5b9eebbfdcf23760be8dd80da26e67b05f61fa575ab6f5d5eda9ed37af9d52dbd646ebe756f6d7b62dca7663417e4b3d667dd5751bf29f89ebd692da6f5873e75eb735b76dc176033b694eca760bf3db76ecd7eb36c3b86eb0f5973ce61eb9ee0b6e9a6369bd61ca1fafec9677fc7ed974f764b29f66b6e7b89dc175dfee996fb3df46d05f73db5ecfba95d2eda8752b356d2babdb9eecd652dbd6f4b63db (by decide +kernel))))))))
    (s 30 (s 144 (k 7 12 0x89d61fc47dafac3a0371fd65d05b77fc2f5afac394f6c3d6bccfb82fae75abf3df92c8fd61fa37e0b6dbd83d59f94d35b80db9ed3bab7d5cfc1761b30ed4f6cf9e76a5d94d55d4efa97d8b476dd3705d88d1ff6ae9b75876eff6bcabd83fcd7dcf701b6bebbe5bfb16d57aa5d4ed9e75ab6cfb7adc8f67beb7d7dfcef4fbf35f79db9e89db1766b44f5f7296e3b68bd48c7dd44dadfde7e89d5bfbbed23b3bd5bfaae44db9edeb6a7d6aeaae3cda9f54b416a7ecd6e5367dd4fea76d57226d876edb (by decide +kernel))
    (s 186 (s 103 (k 6 9 0x20bae9f5eeca6debb25f9aec4fe0b6e9d9bdb5f60bef3d9dcedb94da06e0fb1dd7cdc775af39e7adc975873cf60f44ee6bef59db69db85ec1e74fbd7627f07f76da374cfe9fd35db9ed5770bd73fcc758bf35a3344fde76d5b (by decide +kernel))
    (s 83 (k 6 9 0xf5d6bfadf617f19d6aeaf7deb53ed1330eddf6f5d5cd4ff8feceee17e99d82ebd65bdc4ee63a8fd82dbbf653b35b80db0edcf6b7d8efadf5eb6b7d5cdca75dff198f7ef5d40f9aed876f3b (by decide +kernel))
    (k 8 13 0x10dd9dfca65ffa3757feb9d94cb7b79dbd75732fe5ceadfd876efb48ed3fd4bb13f4fdb9edcfaa5f47eb9fdaf30edcfaabb80db2f54badbf6deb2eccfb1798769fb74ec3763b3e6db7ecbd33fc5e61fbbed1f70bd4fd13d55dbbfe8fb0b9d3aed93f6fbb99ec1fd73b11f7ac67b55ea7e77fa974c7677b79dafee17b1df7aeae659fb6f51f64bb85ec77e776a5d5ccf9d9af9dee2768fd61db9edabaf5d61dbbf4efedbb92e9c646ce7b6bda76debb1df88d29a1bb11d7adc775cfaef91b6dda0b71fb7debce6efa375bb416d57a69d88fadedeb70bb34ea6680da37617ae7f77c9db79eb9e8ecc3a6b70596faf5b76da26e1bae98c7a77f9dfc4e55ebd6e27ab7b79dc4f5ebabfb77da7f5e7aefa636dbb7ae9a77234367cfb6edaf6c5b (by decide +kernel))))
    (s 168 (s 103 (k 6 10 0xf3a89987ad7a536d7d4aec76e6b3e6e0339fe63b13f73fc17de7725d98eb5e82dba6d4fae7f89fc1f5cf476e3bb23a776edb95ecd7e4b4de5ae9bfdf3a81b8eec96a9dcde4edb9f5576f3d7ce976dab6f5b (by decide +kernel))
    (k 8 13 0x2ff517a8d96f6bfd7ddc4f5eb3bed73ab3f25faaf56f44ed8739edcfae7d9ddb575cfee7d6bdc16e4ba8ff73faaee0371fd6dfb2e7ceb6fd1f6f5d47fb0fd973bee17a9f9ebaabb77fa7f5f7747d3bfcefdeb3ced7f725d9ae9dfe276f9d8eda3f54b6b98dfa8ff61db9edaba99d3bfb6ed871974f7e818e323673db5ed3b6f3d86fc2f617ab7f34d1db7adcff56fe8d9d33d69eebbee3fae79eb42ed1fae7f80dc16d136edd4fec17663749d8febe6e3b6dbb50ecee55ebd6d7ff3bd74ec4ed6f6f3b8fec4e55eade7adbbee0bb3bd8fcf9b77ebd65bdb5ed8b6c3d74cd7f7aeb57daf42f5ebed7a0bb13b5bdd0f69fb23a4b6bdf82ec7ee9fa89a4bef5b61dbbed1fabdf6ad1dd5bfa46d6fab9b3dec17d6fe999af731d94ea3e82dc1764bf35a036c3b73dadf6272f763ba9196f6f5b5beae6d3ba81f37ea46d1330ede76a7b (by decide +kernel)))
    (s 78 (k 6 10 0x4a75bb1df54bef9f6ecf9d80cd5b9edbcf623eeda77aa5d62dbbf4fbae7b89fbb6df3735b61ebb683cd7d76cc3d6bce7b80dc96d87b13a6335e86dbe74f7ec3f76eaaecbbb7df9afb56dd3af997b6f9d2cc47d6bc49f31e966ccb735d7cfa46d4b6f5b (by decide +kernel))
    (k 8 12 0x253ab7f94eaffdf7645d7ad13f7aeafee53ab7f61dbbed73b4ff9dcb3d5bd13b61ce7b55ebd7d873bfd87ad7b91ec9768770b9cf701b82ebd75576f5d6adb9f6036e7d94db57627ef59db6d7d74fc17d6fa9ba47a2fb76daaf5ab3d6c9b6e9d61eb5e73dc17dafae7f6adb5767bef5b73ec4fe47b3bb6aebd6ddb66bb67dbcf5b71dfddfae9a6369bd50fc7e89db3f56f287e0ba919dfef396fecf94b6f5b7aeb3e3bec37487705d77db6edaf6c5b61eaf7e0bf01a63b3df40ea67d734a6d7bad5a036e7ba7eb0fe0bf0d9e76bdd74daf75eb6b7d4dcb7d5cda475eb691d61dbb6d4f65dd5cfb9fdcfad7987ad7adb68db86cf59d3af598b711d88ea06e1bb059336ddb4feb17d23e7da4bab9b9ae9f7d03a8db61d9774d33d6ddb689b (by decide +kernel))))))
    (s 186 (s 121 (k 6 10 0xedd46ec666accfb85d0bd8cd37b6ee9de8cfc5e9adaf758b43667ea37573addb85dc76e23b19b98dbb762f46697dbb756fea796fa77b9dfbe7627b05b73dbb7623729b (by decide +kernel))
    (s 125 (k 6 9 0x6aeb575bb4775eb42ecff6bdd6ad17d77fb5e61db775dfe91d61c9fb80eb5edb769db6eeaff5af356d6f226db7b139eb316d87ab7d94fbbeccfa9f97f6edb (by decide +kernel))
    (k 8 11 0x277657b3ba0ba65d82cf5b85dba6d9feb3d95d0799f2cf63f27ed3bac394bb07f9ddc1f63f277e3b6f9b62ea6e83d31fb6ec6685d1db74db6ee3fa8dfa2eb17d3b286d9fb13f8fec1759f6dbb74dbd66bdc07543a87f76dddfcffaa7a2f6c3d65daf7573aedb94ebe7e03276e53b1f973ed7913701d8febe6dafec5b6ddb1764bb299db6b7f76ed3e61dc4ee87b25fa7fb0fdd3abdf94eb5767b725a23731b8fea27513b49b92dbd6e176efb7aeb5fe3f2af63fb35d80db0ee6bb3bb65da3f587f3dd6afb5ee03f1fd8fec767cdc975dfeddd9adc06d3b71fd83fb575aff01b44db6ee7bb1ff98d67da4d25ba8eade77d29b94ec17e8ba8df67d299f3701a6b713b44eba68efbd67aec175736b3fa7f92ee3baab93b23fd4f4775eb227d67687b8feceee176e7b (by decide +kernel))))
    (s 162 (s 118 (k 7 10 0x4d7503ea5d8ddc7763fa9fb59ecae5cec1ed6f6dbb5beadf53f2fedf76abd8eec376db73bb94cb7f7aeb16e43b67a27f4fa934d6de771fd89eaced3fb1bf7cea3691dd0ed1ba8ba27e7f94f2dee03b1bd5cebe67ce9c6e87713b89ebe7e37ab9b83dcd6dcf729daffd3febfb47943e89b5bfaaf513eb7f7adddf5ab447dcf4a7e9ff1fd5bcbf9136b9b28e99679cadd73c7fb53d6ff43eaaed876efb (by decide +kernel))
    (k 7 11 0x82eb9fe23b059df6ddd88ec1677dc775ab466de76f3d8eeaf75dfed5b7cdc4f5dff35d61ebbee23b19b79da9ee536f5d77cd5d77eb6ed136efd61fb0f5dfee7b53dc7ee6bb05f79fa775e74af60b6e9b43eaf694ecf682daf7627ed5b7cdd9757be71d4dcf9d9ada76dafb43f5bd3db7adb3ecd3a8df3eca1d6bdb6fdafaefb7cfc7f5d36f9d4cd1fd9ecd5b7adb16d1ba7ff4ecc59f3ed7d7adb5755735f5b76a5d38d498ffadbb61dbbecffac3f89d25d3feb6eddf6cbd89c7fd6ddcd6dcf701b (by decide +kernel)))
    (s 144 (s 90 (k 5 9 0x447573b05b77fc4f5af2e680fae760b6e7b9bebee9dfc4e79d9a7557a89b55eae6deb6abd86d41f94ce9b (by decide +kernel))
    (k 8 14 0x6ae9f751b39edabaeff6aebd6daba8f97339eddfa87f7deadee3faef9cf70bb3fda3752b2375bb689b4aeab648ea666ad92f5cfebdb53dc175eb2ae7aebce6adb3edd3aefd4cfb567adb16de7b29d86d13f5bebcf61b6f5b32da374d3ee7d7ac99b6ada475d3ef5d4cda2655dbb6e0baeff52eb6fe2732e73dc4750fefbd5bdb9e85dc175dfe8dd38fae754b6e7b80f9aedcfaf5f4cfa57dbb26f51b689b6eeadfd873bfdbbabd9ab39ed2baefd94dc176176f3b53dc175e73a66aebd6d9f6e9d52eb567adb16d4ba99f44d25d32dc6fd7fafbf5bea9e7ad5f9e770db94e9f757fe8d9336d5b9ee8e7d4ba919336899576edb36dc9766b39fdafad5f80fc4677dc375e771dd8eea36d37abdb74dc7f5cfee7d32fa96d7b35648ecf766bf418536e7d32da66deb735d8eeb3f5eb689b8eea9689e996d1b266e3bb25a3bb41f7adba6ddb69db (by decide +kernel)))
    (s 168 (s 90 (k 6 10 0x21f513ed7d94dae76036e7f80ec1677dc175e76dbd73ce7d89db3f5cff1db7cdc17677ea5f92ec4ee0bad7b74dae7557ee7d34dd675d3416e3baf9b4eec375d329ed9f2f6dcfb0bf80ccf94b6f5b (by decide +kernel))
    (s 78 (k 6 10 0xf3d86fc9766b3bfe4bab9d9adb9ee03719d9ad35d8fcbda1b6c5d46fc76df373bd50cc3d92ec4ed7b6f9d94cc3d89d25b89ec1e8edb9eddb749d9afc7761b43764b0a6e836edda0eba7d7343766bef9b52db9f5f31665ed996dd3aa1b6ecf5b (by decide +kernel))
    (s 54 (k 7 12 0x117d43ceff7deadedcf4ef67bef5daceb9ee4b701b79e97f57f26e25da0e76daff5ebaefb48eb9eddbeefd61eb5ed33b25f73dc06cd76efd6dfc175eb39ed0faf3a3bf05f5bebd6e176d5d80da26e17ab7f61ceff5eebd7e7fb05b5cc3bd82fca6dab39ee0bad5913af5b79da9ee4bb059dbb25f92ecdeddbb29b32db5f60bf3bd76dbd640db9f5576e7d8eebd6dab6cfb50ebbf63f717d97d419eb6c5b (by decide +kernel))
    (k 8 15 0xf5d5ffade79fbd75df6a5d40c8d9cf6d7d92eb9ee036f5d8bfa1e7deadeddfae7b9decf7e334969ad01b86eca65beb9e8dda374fb0eede7adba27ae7b55dbb6cff705d7ace7f7aeb56debad5f80da26dbbab9d2edb57e3badd92b6ad9cfaf397b6a7b8eec7760b725d8ecedb32eba7e6f6bdd82fbb694dbb754bef59576f3d76cf59ab6cfb77ec7fd43a899eb6c5b7aeaffdb745fd87aeff43dbef56f6e797fa779dfabdb7ac77d73dbb6cb3a698cbe8dd34fa3edab45f5332e6e036f5d3bc8dd73dbb7dcfa63f73ea66d07a99a0b701b35da375bb39fdebaef9ab6f3d8efc17d6fae79eb70bb73ebd75ab701b44db9f60bef596fec392beada1ba99d76dbcf653b1df73d976dab6c3d7acc3d77dbce5eda9ee0bae7d76dcde82ebb694db9f60bef59db206e0baed9eb2aedafaa79cfef39ab6cfb77ec7fd432874d3ab7f44dbd6d8b655b (by decide +kernel)))))
    (s 78 (k 7 12 0x37754bad5f8ccf9b6deb57e0373df79ec47d43b11a27ac5b7cdcd6ccfac3f88fc0677fba692dbe75d3ef3a1b725d5ced67d8773b943b07d7cfb9ee6bf13b76db9f66bf31d9ad0bd2cfcae6bec36dd3b31b85eb9fcb3f25ba0d8a6dafb41d9acf9b61ce9d77d0bb32d96751344759fb35f7cd976d7b286c87b0bf88fa67dbb6f5b (by decide +kernel))
    (s 54 (k 7 12 0x1f7ad7d7adb9e92eb0fdaf3d677dc0764bf4fd52fbbf587705b23ec065becf6deb70bb79e97f53712ed073b6d87b479dfea5d46ce7b80fadf5dfe8dd48ce7b76d9aee27ad7a0bf3bd92ec4eddb6d5d7adb3ee0bad5d86d65b5eec169edbbf5cf406e03a69d82dbbfe0bb0d9e7729b3fea67daba91b61ecee89c81b76da9ed1ba69f82fadf5dfee7a4b713f92ebb7d736e7d82fb5ed9fad7d67c87b26e997e1baa1b5bdc375576f5b44dbbf5e747f627723d77fb5ee1bb31d48ea9682dcf6deb6c5b (by decide +kernel))
    (s 42 (k 8 13 0x165d73ecefe634d756f3d6e7b6e7d82fb7694db775eb30f5af3d677db5757339ee0368dd28f9a655e9f7573699b3bea06ddb6e7d61ebbfdabae7b80dadf5e7eb7d61cefb48eb9eddb66bb7aecdfddbb29b94ec17e27aedb40dbb75576f5d76c99f79ea0edab6cfb5ceca648fa0e4ccd5f41ea67d87a81b5edab640ea67dd3256d4f741d7afbb7d9fadb943a7790765db6afa07543557653f359bb67db6eea56de7ae7a27f05d86cd7b46da26ddfae9a273bf5af72bda0fcc679ed07e47ad5f98daaf52326682dcf6deb6c5b (by decide +kernel))
    (k 7 12 0x20bb259bbb29b82ecee98cf5a7b6f9d7acc3d6bcf59df725d73dc06cfbaf9f8bd35f9aeca6d5bb25b76d9f751b3bfdcf407e53b29d79dadf5873bed03a69a53a7db73dbb6cd7707d82fb9fe0baf3b74d3dd7adcef6273d676db3ed03a999abed5d4cfa065edc174e32b6e03a95b53dc0751bb05f7ad3db86cb9d7acddb44dba763fb13b82ebbfdaf6edd86d3d9eb6c5b (by decide +kernel)))))))))))
    (s 168 (s 118 (k 7 12 0x89eab634fc1766bb3bf46da374f3759b23eb9f677e878d3725d3cecd6eb36b9b47ecae8eea06dcfb1df92cb9b8eeacf68754eeafb2ba2f4ee47dc7764b2e6cd3749b95eb5764773bd91d3da1b68dd8edcbf6934f6add49d9ec2db2fea974e36e7d5cd9bed374b6cfbaf5d1efcb64eda369adbe6e4ba9df91ecb7d9ff13b74da9757ff2dd83ce799f707d77fbee96facf60fee7b5cd9f75f72374d368fd5bd0d9dfb23b50daf691eb9ed876e7da2ca5d92d49b8edcaf69f4af64770da77729b (by decide +kernel))
    (k 8 14 0x35f64baa5b9eeb5fd73356cd3abdb44ed6689ec2e9afcc6eb3b35f8dfb6e89ea1eea7ac3b94dc16dcff29d5cecd7e7bad5b5ed01b96eb5eacecf7513731b61ec2fd4f4a6e0b6efb6aea9f59f357d9fadbb94fc36e27aa5a3fb55a1b30ee0b6f3b61ec7f5974f7cb7b05987ed7a5b759d89cbdb77dc3759f23753bf1fb85eb3e6becefd8b669b4aec77d8beb5d4ed9ded9facbb6ddae754bb1db9decb7d4be5dd61fa964adb5f65bf01f46dc16e27aa5a3fa95f61daf6dcf6f9b5cea2754bab9b34dcd754bb1bf6bfb9e9edd66e6bb05a0ba89fb4dc7f61746fe57b1ff67cd7b8becae85cefbacdcc6dcfb0bf96eb3edcfaa5b8debbe34faf6e17acf9cfed7a3b749b67eafe9eeadf56bf0bd79fafee5b6efb86eb5ed9fb1df8feb3e96db2f67b6e7b7cdbd6d8baad91b417dafaf59f36a7d67d13f67e9bfd6f3d6d7b6e9b (by decide +kernel)))
    (s 180 (s 122 (k 7 11 0x2e75abb05f98dd2641ea27d73a8f94bf49b9aec1644fa9698d9a6e6fb45a37b17f91ceff9edba64eeaf74ab73dd9adcc6eb3723d4fe9f756f6efd85fc06b6da774bbf01d4eca5b38dcb6d3baf3fabd3bda1dcb7e1b25760b73db32eb163eca1f1ee977d2b687d2efa76d8ba9d94b735b7cdd2764b3b7e57a89f43fade6edb3f4f3ebdba2eaff66b6f9f2eea26d3b711b (by decide +kernel))
    (s 107 (k 6 8 0x9dec176cb745d86dc07543b65f6decd7d8b6f9b89eb1766bb53b6ddc16ddf713d6afe4751ba89b89fb6e9aeca7e37705b73da3760bee9b (by decide +kernel))
    (k 8 13 0x17baeff62ec17dcf21f51bef3a03b05f73dbef56fae7a3f6edb9dda96d57aeff3feb9edcfacfb3efa3760bf1fd9acedb55fb9fe0ba699433cfd4fb3b9cf6cfb43dbcf59f3b7cefaefb92ed5e3be9eedcf6a5b89dcd75ab36f5cfed5f80dc3685eca685ec06d2bb6da5bedd94fb29b96ed1680dbbed4faf3b82dcb752bf05f6acf9b5beca7de7f2dda7eadeddf72dd96eadf60f47ee8b71fd9ddb6ef07b3bdabdadf4efeabd77fade3edace3ddb9eddb6b9b88eadfdbbf29d9dec47dbb6f3b9aed6766b4b6eb3b2df5edc2f5abf67d98fb76e236d5d80dadf52bb07b8be9fed2bb0bd8fc8db6ec89b3cecafd4f705b77dc07603addb99eadea1d01f2aea57d4f735da1ccfb82db9edf3b4991bae791ba9b96f65bb5ee99fd1ba8fa0f6e793b6e7d79d13d29c8f93719ed13a8f93f687b9aec2eddb6c3b (by decide +kernel))))
    (s 162 (s 118 (k 8 12 0x12bdbbfcaf60f735f77ea3fc8fa9f8f375fd77c89b88dd67e1bb2bd61fcaf5b770d9cfaefa4764bb99ebd765772bdb8fc36db7aeff91d99ece3b2dface996d4bf2dd4eda364fdbe6e3baefdacdba6ddfb2bf5beb0e7ddcf7603f33d8ffcbe88dcef5d3f1dbb2dc976234766dec1fde74d6e9f671d52fcd766baefb4edcb7c8baeff4efa0632d9e652eb0e46da7ee27aabd88f957ccb30ed1bec3d5cc69b6eeb0f51b681b44dd26f0fb71f46edf6df7ac3f5bfdb6cffa67d43db0fd3ba7df7dcb9b77dc17587f49d5cddc7edb4d6d57abff67d5fd8ed9a756ff1fd96cefb5cdc1f59fe67d43fbbeccba8df5bdb0ed136abd73fc4fd4b3bf5cfb33b5cdc7f51f2df5f76c3b4fdd5f60f5b7edbb89b77ed57e7b5c6e47729b (by decide +kernel))
    (k 8 13 0x37760beeff9aec3688cf3b7ace9a1bb119ababd9eb6e9a27ab39cfaa1d77db0eddfadbb86eb5edf3711d74d1dd6bea87ddfed5b77eaf6df3729b77ec475f7719d79dc475eb71fb4eda575ebb059bb6f3f73ebbe5febcedab6f5d77c9bd79db2e5edb5f5ebf3bd73dcef5e76ddd94fdafe53b05f7cd2bb77db0ed4f6bdda1ecd7627705b73fc7760fed7d82dba6dafb3bd9afb9edeb713d9afc6689ec666adc375b76bdd7ac9bf74dbced9f6d7d8eeb5e6ddcd75df6f9f7ceba6d8b69fd65d2dd86db767ac7bd6dfcbf4f7ea7a276ddd89fc66d57b3b9abb0594b73bd61dc1754bf11997743b73dc5f5afea5d65db9f63f357e0bab9b6dda5763fa8f95b729d46dbd67aec7e6adb0eddf701b (by decide +kernel)))
    (s 150 (s 107 (k 5 9 0x67eb0e82d43d94ecd6e0bf05d7cdb9ee33b11f94d01f7cd1fd89cdba0b6efb77ed67e3bb49b86ebe6deb6dbd5bce9b (by decide +kernel))
    (s 97 (k 7 10 0x16fae7a0beddd88dcf75dbeeff8febbfe0be89d3cceff7adcc6eb3695d82fbb673ec17e636b9b44ea7652c69d9afc06de7b0b94b4d7e3b50f4cfe9faaff35d95dbb6deb749b6eebcfe0bb35f73dc7f62756760f735f76dc075db41682eccf5db759b55ebee82d13b77dca6e7bb71fa9ed4f6cf73da93743d73fb6e8eda7f6cbf3da776d5d77eaf66aca7b67cefd55d35d73da76ddfb3dd77fd96d3f3b6eb36f9b (by decide +kernel))
    (k 8 12 0x1e7af9d76db9e5eebbfe0bae794b731b7ceba75db33ee17b31a0b39ed4fa81f82cf3b74eb6e67c9bb67ebe75b771fd76ec1edcf6a5b8edb3f57baabd3fdb9fddbae799f67db40e9df5dbaefb55db9fdcfb3bd79db3ed0f719d80fb9fddfb29f76da96e276d5d77fd67cd3acfd8edbb674da2756fecfa17ea5a6bf1d91fae9d4edbb6e9372bd9bccfd9bfceed6faefa7b759faaebbf67b771b76ea5640edb65adb3f53b749b7cdbd6e17acb93baf9f9aebb6db7735da4ebe7e53af9a6b671b8de92fe772decf7b31d8fcb390f73ba177199cf6fbd94fbb7e87b05ba4ec2fd6fe9fd65dbd6d7fb13b85ea9e82fcc6ddf6b9b (by decide +kernel))))
    (s 171 (k 7 12 0x3bf5e739e9afbef6636cfd7dd4fd9bd53d5bfcf6de7735d85c87f4dcdbb8edadf693aa5b98ecf6a7c5fb9beb3fe17ef390f737d79fb3e4ddbd6efbb37aa746766350ee6bb1df9aec66eb7b37f94dbcee7773bd55ce7f55ebee94ebced7f729d73fb2ee276efd6ed2f9ebeefd95fbd7e77447e7b701da4fcee8fec17e03ef9ab3735b9decd67cfc76e0baf5a636f9d6afc769dec16ddfb77f83c9f9db729b61dc175eb3d76776c3f9de90fdcff13b7dd3dd95fc7f5dfee7a6bf3daa773b9b76d7b (by decide +kernel))
    (s 153 (k 7 13 0x1c75b7ea7d79daaf66baabf3fdb9fd9f1df66beabf73fb3e43dc4edb7af3d67dc77ddfb31b4ddc2f5e74a682fd676533b6db7b1df73eceedf36a5b79ecefd6faf3f77d59db0cb7d79db6ee3f6cba77aedd43da775bb196cefb1ff4feaceddf1eed4f39ed736cfd76fbb7693addb79dadf51faa7a6b7439cf735d7cf9e76036b9da9eca6e87b31b82dbbed87665d80eb9edabaf99df6e99af759dacec96d4bb61f7cec46e7b6bdd74fcaf6b3731b8beaf7e63ebdd92dc2f58b446e936f5b (by decide +kernel))
    (k 8 12 0x137dacfc77e87b25b82ed67e77f61da3dca6dcfb05d74dd0f617ec5a0beefbaceaf75d36f5b98daaf627eadd6ec7bf5ed05ba3ecee73cf9b95eb6fe03ae7b76dc2f68f2f764b446a9dbe76876efbb3ed4fe53b13fa3dc6769f6f3b9adcc7587b53f6acf5f88fde6ddfafb9bbb119e7719b8eeba6d6fae99f7f77dadcf3b94db57677b43fa3d55ac375fd52ec7646dd0f6fb771b7aebd754f6f5d62dde6df373db88ebe766b719d95ecc661fc46dbb73bd88fca69acedb76ec96d87ad7a6f33f5f3276e23ebdd6ed31b85ec96deb749b (by decide +kernel)))))))))))))
    (s 119 (s 122 (s 107 (k 5 7 0x52e9ef4fbed5b5bea8653ecf7de7a97f80dc8ee7bb4d8dbe89d4cdc7fdcf711b (by decide +kernel))
    (s 101 (k 6 10 0x49766bae7d8bd2db35ea4753f4c6e97b39b91dc1ecdfb399cff23d4fdc46ddbe9fd55d07d55f9afcff3e6e5fa97d5ac6bf91daf6e036abd96fc5e5eece7e6f6a9d4ffaf764b4e6dcf70bb (by decide +kernel))
    (s 91 (k 8 11 0xd5d4bfd3fd33a7d8e7699d4ddc8fd33aa5d4ad2fd3edbe6e5b699d41fa7f5cf70bd80c7df45c97d41dcb6d43a83d6eda0f5cf661b76d9f760f3776236b5d3eec47e4772da03711d79ec47cdb6e7d3eea5ed3371fb55ece7e03357e0fa7df96fb7676dcb75bb266e6ba9fdaedd376db1ee9cdc46e17689badec474d7691d34ec47d6b74bb85ea0f487f1fa73a61907f0bb2fda87623a83b85f9cee6f739daec65f48c7dfaeea5ea7dcf760342e39dc8ed13b59f85ed67e17ad5a93669b9aea5f5db6a1d39fc2ed3372db62dc4763f42e40fad74e7e89b5aea2ed43a898c3ea99373775cf3b7d7fb11f9edbcf617673b41da5756b406e63ac592bae7b7cea86d236a7b (by decide +kernel))
    (k 7 11 0x1af4e7f07d9afc5e48daa76a7e5dda1d9ffd0769dd48c97d4cc9fba6ea764fd11b8fda7f4e7f0bb3dec4767be99b53fa7f5f3f13d9eec46de76c5b73ea67d571bf533eab89fef9d9ad35d55dce6d23717d9ce9ee4cca7b79daaf503a6193b69fb85dcdf52f4b7e9be99a7ba9da23727d2efa7fd3ba99b97ed57ef3b49b35fcb7d4b6f9b9cec8e35fb16a6e996d8ba79b36ea76aadb56e036bfb (by decide +kernel)))))
    (s 107 (k 6 9 0x25bb29f88fa6765facf9b74a6de7a8df4bd11b96fb3f65bf11f5adadf52fa6bf91d9ff53b466d6b1f7537a8dbb1ece766f73db88dd3756b47edab701b (by decide +kernel))
    (s 137 (k 7 12 0x25f54bab7b96fadf63ff35f6edca753be9fd56cedb5fcc5db8ea5fd3ff4fd36fd7eafec7ed4b52f653ec5b79dbb6d6f6fbb74eb9fd5bae7d96ccfb5bd29f76dc1ee53ac5d99d4dd5bfca6e8b6b7d73d45d88dbb6e33b29f5fea76d4bb41f62d9cf523e9fac7ee7f76dcd6d5baa79cfaedb73eafe4edb1756febf94b71fd5bfa6ee4b6f9b (by decide +kernel))
    (k 8 12 0x85ecd7e4b2df53f3ce85fcb753348f653707b76dbef65b2df5f7f29b79ea66ddbf11b76eadf5dba91b5feade79dc2ed6fafbb4ddc47623b01b6afb76a5ecb67cfa775234b7e5bb67f94dc1ed97a97d52d2db80dab75e757fdf7af3f36daaf5b7711b76dc075abf0bd6edc47df7b29f83ea9760372db4beb6e4beb2fecf697d44cb7b88dbb6e9f6f3d79eb77e23707d4ceb6e79fc46ddb731b5cda7f60ff199dbb11b4febb7df36bfd80dca75dbf07f88cdbd4feb17d7f6f9b9bec9759f48f65b3b6d97725d9ed2d97f701b52db2f63329f68bb2599f717f7cdb3f5f3edbd55ecd753bb55f94dc9650db3eddb707b94ec7fe6fa8d97b6d5d96cbfb4bea7fddbecbb80da46e03ad5f5ffc9765beedd88dbe7e6fb2397f357693e97b80db3ed37727b (by decide +kernel)))))
    (s 115 (s 133 (s 122 (k 8 11 0x17fa8fa5bea1d49fa9e44c4ff93d31bacea8756b4c6e87b11b44ead7e9368fd44fa6753b749f96dd7769758fd97a73b54d07d47fd2f6c7f31b96eceea1dd26ea371db9feadfd6fb1fb53d5bd27ecfe9ddafede76bfd65d5da63b2d89fb5db54c4bba8ecb64ee986aedaa69dda77507eb78e769dd9aeceebffb2edd3b31a6f75fd4cd1fb93da7ee4bb1fd5bdd7f63f57f57fb1fb1bdd8ed3fa83d5bda9766ff25997707d8fd63b39dcc753fb7ffa9ed7ee7f41eebfb43b8fd3bb3fea7e9eccbf9eea67d33a93b55ea664edafee4f739b (by decide +kernel))
    (k 7 10 0x4fd9ceba622db568bece7e4b6edf53ea3e9dec975d3576c9f737d4aec1ece7705b8febb7dbbabff4fea3ee3fe89d9bdc16e4f711d4eec1fe6bf3bd8fec9ee4faadf98db6f53bf41d56dce6e4b6edb90ec7f64bf29a4f695d5ad2da3fb21b9ddc16d7373bd8efaff63bef3b74fd876a3f259d320f56f20f5e72fee7771fd41eda69efcf755b2b7527751b74dc9ee0b731d37c9fa4b32fe4bb31a63b2da4b476e0f64fd9dfc9e47fa47d3f47eddb6a5b (by decide +kernel)))
    (s 130 (s 118 (k 7 13 0x173aa99d348652fa3f65f10fd97a6fb52fbef4d7ea5f5cdd56e8bb29faced17e9b506ca7a838e7a8991f763b5ced0f627745d38fae692d59f8ffc4e47ed0ee4f747b48da37627adbd93db6f64fee9b38eaa6e4bb119736a5b4fdae76a34ef51bf4bda8de36e3fadba4fe47d54dae693ea46d2fa71d93da96e8b6adb (by decide +kernel))
    (s 103 (k 8 12 0x95da5ea4fe0fa6fb79c95f46d1db3fe9ee49c8d91f2b6d1ba8dd2ad97755b56768bb1ff9fdcd646de2ed03a8df46ea374e7655ba1ea0764f65bd94c8db34d9b6cffb4bf56fd77653f1991b707b38ed0fe4f1762ee9ee46d47b8edb5ee33a8b917b19f30dc6751fa8bb9be9c674fc6692dcf6ce3b21a43aa9b1ce9c744b6e9ba3ecfe56fbce6bd19ba8da96e43b21db6c79b8eec9f63f743d89dbe6cdbb27a4fa5db46eaf639dc66d5ba8d8bb27e93fa5e12dc6751b52e4fea5ece3b25d46d9cee3fb13ac7f69d89ed16ce3727b94db57513691b (by decide +kernel))
    (k 8 12 0xefab78efac3b94ec865cdadf5032664af9ff5b7b1196f6d5b88e9a6acfa36daf733da8d2d8bbf69d9efd7f56ff2db5cfa56d1b27ed6fadd96fad5b48d9cf56fab9b89ed47d57296d97b139735ff4efe7fd65db0ed5b6b7d4afad656d27d89ca5b5bebd6d3f6a5d5bc73d61da5f51b2de89db0f68b49ed13246d2bb2dd56d96f63be95f5bdc4f64b72fd37f9fe65fab7d8766dd56c73d89c71d93daffd1b691b94da4ee87ab9a3bead987e7ff8beb0fd1f6b7d48ea4ece7ebfb39eae6a9eb0ed97ac3f56dab7587e899236b7d36fa575336d7b8fdbcf63b49756f2e6e5fb1d91faadb61db0f5331ffe3322f633b3fb5bdb5ee7b6b7d8efadf57372fd9fc91a3fa95f79db2f55b6c3b4ceadf517671d9fdb5ee536a7b (by decide +kernel))))
    (s 131 (k 8 15 0x96ea774d7abdd31da7ea3da3752bf29b8edba7e33ac3f5cead6e5bf13d94fb0f66bb39b4cc9db92db0f5234d751751ed3bf51a87ab7a4ba9795b6bfd3fcb996b729b8edbe6e87b39d9ada9e9deaf766b71fb7ad9c7557ac3f46dae7527276e6be8dd4ed25b74e9f7d3b3d6cd7b4bf67e9bed4b6cbda2fa376634e7553476a2dcef673f5dd9cca9a53655d8edcd6e4b30ee3bb3bd89cddf8ec97d7cdcd6e4b2e6cffa6fd8efc9646da96d5b6a5d27fc4f6976a5d39da3f4f3ae9987f1399f73bd9feb0ee73ebdd27d9ce3eea5ece3735b38ec9635e93ece71bfe3fa97b46d9bf45fb1fb5bda46deba8dd54cadb37fcd764b1965cfadf5573d6d4b1fed4baab91f683b3fec7f59f13ed73aa59eb58edeba9df52c73b32ea5f66b725923ef5a4bacff52dc4ed3f6edb (by decide +kernel))
    (s 125 (k 7 10 0x6eec775f3eb9f5adb566aecbf6233d6debab7d7afa7e88da26e3f6e9d5aec77df371197fa8dd8cc61b4fea376237198e7733b7aed47e4f4466aec66e3f69db5beab65bec77e5f6f5d55fd77653ea595b67fba2ed87e4fb1fb55fd8769757fcd7a77a3f6b7b4fdb774ffe8f957eb7973ac3a8be8dd52dab6e3fab7d8ffc4ece727ee23693da5d27f93eaaee2f6edb (by decide +kernel))
    (k 8 12 0x26bb1ff53eb0ed6fab9b50e9ff57f477e5fa7fd8edcbf4ff4d6d3b733ba8ed9fd074be3cec77d3f6edb4ceba62bea776bf735f90d9c756f246d13b3bd3bdade9aea77d7f69fb8fdbcf543b6db5bfcd66aeb769afa3f53f2874ff735f4edcceebfaab8ffa8fd55dade41dc4f4df27eddb727d54c65d3bc9394f2dee9bb37f4aca79af68bd76eaded3f71fb88dbd6e3faa7f67d1fdbcdb3f63bf51b56ea374b76c3a4be7fd4fcc3a676a7d67da76d2bab7d5ccb5b8efd0f56f2d6a5ed769ccadb92dca6e87a65f4ffd2fe4faadf4fed16e4b697d4beaaf57371fd53eb3ed23683d4fdd8ee87acfd3edb2f55b68393f51ee6b761d9afa96a1ed46d4bb85fa5ec96e8b71db76dbd766baf3d9afc7edebe9dba5ed17e27e9fd8fdbb6e2371dda1ebb67adbb7687b45f94dc96e2f6f9b (by decide +kernel))))))
    (s 121 (s 107 (s 128 (k 8 12 0xa5d67eb57d1b68dda8fb57e3bac5b5fdc9f58b1af4ff296e53a8db82db57633f0dd91eccfe3b67fd6adafee4fa7ffa7eb174f7ed5ba3dc16c5fa5b9f7e5bd62fafed33b19b6afd26cef6b5d94d1df44eb17653705b94e997d3b296e3bac5d82db1760b197d33a9db52d9deef3a99d82fa3763b68dd38fd274b7729b62dca74cbea5b34dcb6ebba8dda4ea5ee33f4dba6ecdfe1b6b5d94fcb6d33a5dd9be97ed1b719d46fd77cc369fd46eb6ee6fe73b9becb693da3754b25ee0b71fb9decf7703669a4fb3bf2afd16d1ba61f93c95b9fe9af51bf2d953f0db8eca5babea37e5bb19b96ec7693dad6e73b0df8ed53d96db16e2369fd4cc9fd52c4fd2ec99b41dadf523a9593f72dd34ca994b72dd62faa64cdafed4bab5b34e9f753372dd32fa96d2f6f5b (by decide +kernel))
    (s 130 (k 8 14 0x2df65b5465be9ced2f51766fe9792fb4db4becb6e4f72fd74ecdee4fb37d89d51b34daff517a9bf46fa56aeda2f66ff27b9beb6ee33a5bd4dfade8cd5db93c6db8fdab763fa95b8fea57db766da2368dd3ffa37633a8df6ddca74d3e6db8ec61b3dea5ed436cfb4cecb76b3a4fba5dcaf65bb79b93d9a7543b79b95ed66e5bf81dacfcae8fd9ceec7b5df8ffc66e27abfd8fd93f697751d5fec7ee3fb2db39dc4f65bf79f93dca6debb57f9afdf751bab7b39ddbfe9bb27b34e9cfedff27a5b711b62da2f6234df52f1eecbbac5d95da87d03356d2fa6998771dd5afa274f3256d6f753d95cc5f50ea56d336a7b (by decide +kernel))
    (k 7 12 0x4b75ebf23d5acb7d5afa9ed53b41f62daff507abff62d9ded33a77fa8edc6cd3ac5f67ead7cd3ac5b46db17523ed5ba0dcdf59ff41d62db174d3683d5ffb17cef735b96dad754ff37d4cece6d8b6f5ba0ed3753ba5bb9bdcd753ff39d9af987ee7739d9bdad6d33b41f5cca5d9dd41d5bdcded7f733d6aea964cda5ee3f70db9ceadfd4bb35d8ccb5b67dadf56bea7b9bed36a0d2dadfe8dd39ecf7d1be89b3bea66e736a5d41ea66d536c5b8fead7d4fe9fdb4ea96d7fb0df32fa864cdb16deb711b (by decide +kernel))))
    (s 103 (k 8 13 0x94eca768b67dd49fa9f64f286e6b713f4aea2653fca758bf13f89ecf764f71fb48daf74afa5df89ec9ed2f286eb3a73d54d13b03ed4693dc7ed37705b50e95e5fca9d50ea37663e8bb2bda6ee6ff2dd4dfcdfd2f67bd4bfa274df25e4dda9ee1b691d52ca7d4dd23b93e9bfd1bf3fd95c97b4dfa9e5eda9764fb13b49dc9f60bf27d4fd37b9ced37e3371fb80db6e53ea9680fc8e4decae4de9bf52f29ee3f727f53ed4754349ed7ba8d94328762375fb62ea86a5d96e31ed4e4df95fd2f713b82dbb6d4fa91d53fc676571c754ff1fb4ddc9ed4fb37f8eda9f587ea5a1b75dd8ffcde5fea8653dc2ee1baa1fa8ecd7703a8db2bea5ee3f697da8fc9fe6f4b6d23b27d4bc9bb50dc16e276e9b (by decide +kernel))
    (s 95 (k 8 15 0x317627b47bb7ea9eeafac594f52ecffac58efeb9d53d986e1baa7f4dec6680da5eea3b13da3dd9eaed13d5cec67ecf739b3bfa27573e61f82ed6fd274af4f7673b62ec663bfcaeb3d39b53dcc75eb3d76c76a7d3fc8da77701d4dda5ee3f67bd4dfa6f6274ffd2370dd62f9decefb2b94f6a7da5dc2f523f49d9ffbd7cd326eecfaf5f4dfce6e73ac5f52eaafcff677b41ed9fe5729ec9f6b9d86ec0652dcff617e77d3fdbd6cc367bd4dd3bf8ffc7f60b69bd8cd01b4bdcdee5bb0df80c7fd4bd01da7f9cea5dbd6e2f70bd46cb9d30fa5e49dc2f53726f553701d4bda66e27a77f55d9df65727699fc475233d680dc47537f3ff59d0bb9bdb57533437d6fb3bf88da674cbf3bf82dcd760b40760b266e772376231f7d6f713b40eb564beaa64cdbd6e3f6ddb9bec5e7afb17523ac5f4ecf5b4fdd27527b05f4bd37b46ea4fe3bf0bd7adc5ed4b6e9b (by decide +kernel))
    (s 91 (k 8 14 0x14fda7eca682dcf76a7ac3da3dd3ed1bb1da7f701b41ebd7d67e9ba9fe9bd59d37b85dcd762326751b711d4cfc2e7adc47513f45d23fa27d27506e6fb0bb5cd9df5f7a7791363bd9bfa9ed8771fb6eeb0f5eb3eedbbb2bd4fd05b95e9afd73b41f3bdaaece76abd45ea97e53a8dbaedc476535bed87afbf9cd986d73a8d91bb35a57af5b3edc175f7296d53745d98d33f4cc57daff9f75336b3b35ecb64cecce7dda7ed2f67dd8ecf5f8fec2edebb3da03697d8ffc4edbbf2bd85d01a9fa9794f47e89dcb6d8baa1a27f2dd88fb17697f41b95dd0753fb41dafd9becd7a77957697a3f705b8feca7e9fb1ff94fc4ed8ba91f80dd2f6034aee3fb29fb3dbeee4f6c5d50f99751b69fa23b4ffadfa9e96dc5eddb705d76d01d8bdc4764feb3a3f6dbb (by decide +kernel))
    (k 6 10 0xf5d82d2bf50ecafc97a7ba0bf2bfafd9becefb37b3deb575bb59fc9f681d4ae9fed372574df357cffaddb3ddcaed2f6d5d97ea86e2f6a7f (by decide +kernel))))))
    (s 125 (k 7 14 0x48ea37d27a93da5dc9ed4ba8dfa5ec9eddbee9b93ea7fddbf07b52ec77d3fb05b94fc7f51368fd6eda4751fe93d93fcff553236b0da3753b51e93e95ed7bb0592766fb29ebe693fc7ed3f6edb83fc174ffa77d4ce9dfcff693a5f699d3bfd1765771fb80dc7765fe57d8fdcbf657a19d93f9dee3f691b3fe9e751b226d4ba77b4fdbb6d6f6c3b62ec77d27ac5f8eea7648dca763beabb8eea3758b69d93f6f9b5fda7f4b3b2fb96ed27e2f705d9cec46e73b11f9edc176a36b7b4ecd7b (by decide +kernel))
    (s 109 (s 124 (k 7 12 0x127d56ea4fe1b4b7657f459db69dd49ca1d82ccfb8edc17557a21b49e9fe4bd8b7527b05b4fda3f53fa8f8af671d82fa7fd1f24ee77a71f82fcb63fdc76d2fb1fd85d05f8feca6d3f727b52d9df4ffe7fd4ed29d5afa4ed3f701d52f987d57e8fb5cd9e751f27751fea1b49ea5ed87707b (by decide +kernel))
    (k 8 12 0x105d59eadfe1769fd34c89ab3f05f8fed07d3f4a6d13aabf9cc97d67d45f2adb168eda0f65badda6b1f6e8bb05f4ec9fb6eec1647dae6cefa8dd82fa7ee0bb0bf46d23d39e98682de26d1f735d44d47f2bd05d46fa4ed2f6c3b54ec77e5356667ea3e3fe8b63fed2ed2f72db47ea7e91dae765bf1fd49eae6d07aa9ba0dcef683b1fb94dc16d4b707b48ea3765bed7b8bfc17d1baedd46fa5ed67a8df4fda3f51ba9fb76ea5ee3b695d8ffc17d1bf1dd82fa4fd1f671d76fa5ed8765fd48ea36d07a93d46faa7557621b47dc675072d64fd97f527e97b52d9a751bf05d50db3fd2bb05f8fdb5ee0f6e9b (by decide +kernel)))
    (s 107 (k 5 8 0x11bb35943b1db67fa3754f2374db4b646ea86cb7a8df46ea568fda37543707b67dc16e3fb01a3fa9d9876f5b (by decide +kernel))
    (s 131 (s 103 (k 8 12 0x1ff66baa1b8ef98761bea1d94faf6d7ba6ff4afa368efa5751b27ecf3a8d95b705b61dcd76a3e9da1be9fd56cbd95ba95d93dc7ee0b729d5ed41d90d47a7727694c93b8eda96e6ba8df62e9a7e47b3bf62fa36d4b476c9fa7391ba4ff50da3755b47ed2bac58d7a63d27d97f5f31ced1b72db82da46ce3b27d37ea96e97725d26fab754bf2bd89ca5923693ba5ea47627b35f31d9cee3bb29a4f6cbb47eb2e91dcaf51bacbd9adc9661da963ee9969afc9652c89d39da46e5b6abb96eab661fb1769748e27faaf4bfe7df3cd25a47a4ff94fc9632d93f647316e4f691b50dc97687b41ac774bd8fcbd8e36c5d5ec4fd50dc4eebbb41fa2c71f89ca5b96ed1634ea37d1fe8993f68fd48d9e7597b51b65ea8693fa37553745b56db0ee0b6edb (by decide +kernel))
    (k 7 11 0x101d82fc2e2fea4fcfbf05d49fab6cbfb1fa3fa57b93dcb768f45e1dc5ff22ea4750366fb46dd7f64f1deafeab7677693b3fdc0752344f60b30ed4f725d4bfd2f63fb0ba4f661923aa591be97b96da5f587e93d9afc9ee9748ee4fb45f8ffae7d13a8df61dc9f683eb9a4fb29b52dc16d3f6edb (by decide +kernel)))
    (k 5 8 0x13fb1fd56da4757faa5f8feab6d7fb1ff48dd8ee4f66fd52d1db9aeab7d23abfa3ff37a4f6f9b (by decide +kernel))))))))))))
    (s 135 (s 119 (s 101 (s 88 (k 6 9 0x85eaa693d1df37ea0655d05b82eb9fcbf39f64f68ff6deb6f62fa63b93d9ded4b707d3feccf4fbe8fb73d92fcffaabf4eea2673dc9ecdfb17f3beaaecbf6f5b8ae98fcefe9dfa3e8f74fbf17b85e9decefa6fba4ec8fe3739ed1f69bb (by decide +kernel))
    (k 8 13 0x237617b178dff51d84cb9d82db9ed4b727d52fae647f92f4fbef5d46da5ed5773fd7ccbdd99db9fdebaabf8adaaf537abdf55d31b8acabd3bf9cfd373e6e1767fb8eec57ccfa69d3bdc2ece7a63d85db6ec67b0bf39f9f747b09f4fbf1dd1ed92ed1f6e7b6aec9f51fed59cf677d8fcdbb40dbd75cff01f6dec5e7aea3fdcf70bb46dc7751fe7fa7f25f4bf68fd52fcb6cf323f613a97b8fda97573b35b84c51d40d3fd73d9fee17681d5cfcb7503e97d46dbd6e13406d57689b3be9df4e76bdf52ea065ee9fedb7715d80ed6f613651f3bca5b52ec9fcff206deba7f91b6e7b6ae98f62b681d52fc2ee0fae7f3ed0bd7ad9fed5769db (by decide +kernel)))
    (s 95 (k 7 11 0xa5d80eb56c7fae1f9bc81f46ea966ada6e85da174cfa81a27ad5b46da0761351fe2f4f74c729ee47a63f4edaf6deba81d44c4bf85da96de772dd7aea36d0ba73d40db569eea174e762fd4ddc6ed4f701d39fc27e2baa5b39ea6ed1371dd42e9a6cd3a65b8dfa376574cf6471a751b3cee37673b62dadecbba79d40d2db8bec6fdebe8db46e9afde7f378e7f53d85c83d2fd17b91ebcee376c5b8cec2f4efef9b8bf9af6173d7617446de7733d39faf6d3b69fb (by decide +kernel))
    (s 107 (k 8 13 0x15bd99ec7e44da37d633868eecc7d4b3865bdc774efa89f5bfcfe88dd4fe3fae7b55db9f5ab4af6674476036a5b99ed265beaa6e134c6e2f66bd88fc776232dee2bb019abee1a2f6fbb8fec17e3bb15d8fc89d6afd7ee0b6b7badea9fd13ad5fadfa2e58eaaee3f741d74d15b82fb9ee27689d3fd15f88fc77557b39f8efa26d63b3df8fd25d54fc7fe374ce8edccf66b73fb9eec47e6b4c6e1376fd55fa1f5574ff6a7711ba0ecc643ecfedab731d8fcd5f9fecaedabb2b8ff715ba9ec47d57ec5b82db6edcfaa7f8bd3df99c8dd9cfc5670faaedabb3dda8d2d8876abd35dba767fb11b6dfc475732aee3f681d88ec5635fc7e55dac6eb7b1fa93eabf62d9af54f705b9fec47e5bb39f6ac8dd58d2da2375bb82eb568fdb57557f5dd96d11f5bdc6ee03723b (by decide +kernel))
    (s 91 (s 83 (k 6 9 0x2176b7e9bf44ea164dfc4ee27a85d39d9afdf3b09f39fc2750f70bb39ea1f517713fa2da06d17a87f89fb56d0ba65897f139f3b1797b18e5eea17e3ba89b84d9ced13a61f42c7393771bb (by decide +kernel))
    (s 68 (k 8 15 0x2af617aab8d3ef5b79eaae6ad01d33c6bf85e91ee376a5b90e9668ff9df62f4df60b70bb82e9dfe17e77d55fc2e85e9aee3f71db80ec6fde7b1ba3f6ddd34d51facecdfd574b6c97b37f33d9f76376abd3eec6ecd7685a176f5b55ecf763766bf8deccee031df4cf46e8fd9a74d7f178d3a5390b4decd3b1bb1fea0f4ef6abb85dc26ce763fd88f9de33e9cfe2b5bf63f723d8afc7e55da876433eed43a779bbf05a1771db8feb6fca7b0bb83ea06cdba778d32aee1375bd8fcf3f55fcb76a3b39dacfcb6e6f71fd79d2df55dc2edeb687b35e99e52fc7f5e71a748b0ffe17f37b8fe917cc70ffe37673b4dd9af68bef3d8ddc175ab6f3d34e9afdebeabb55ed6f5e771bb62dbe75ab1e7503477683e879ab705b35ed1e55dc56df3ad59ebae7f7aebe6e73b1df7cf8f6d576d5d2ce9afd57705b35eaafe373cee3f713b (by decide +kernel))
    (k 8 10 0x73e9c696d0bd88ece765b3e6e376f5b85ea97e13687d85ebd6d07a87a3b6a5d88eb76eafb1db3ee996e37717d70c4ba2bb1fa3bf0bf43da1f4fb417e276d5b3bea97e2ba7db79e9f760b713b3eea0f5f7f15d85dc76e33addb43da06d63687d85fbd7cfbb11d79c4bb8fea375eb713b30e9a629e9c7d07236e5bb1f8f3687b55dc1f5f3a6dd4bc7db7afa5f657b4fb55ce1b25dbe763ba6bfadfcce70dc4ee3763fd36ea0fd1be69b43ea0e50db8765be97d3eda5f51b64db3eebe751be67b41ea363cd986eb7af3f34ec27d1beabb7cebd7df3b11a3b426d0bae1b8dd9aece76c5b (by decide +kernel))))
    (s 109 (s 98 (k 7 10 0x4974d3aabb50ec1e50ece6e73a89d30ea76e2b711b7cdc77617a9fb3eeba74ef4b6cd3a87f46e9feeb7f11b55d9f750b27fcd3a8591b667d3cc87b39dba753fa878ef6a193b6e1b7cec764fc8d8ffb2dd4fc8390f669f96e9f63bdaaee73a87f44e93fca3a87f3ed53b93d93754321f4ef673b4eda5f4fbe8dd83ea5e4fd9cee37709b (by decide +kernel))
    (s 78 (k 8 12 0x2e757ba9bb99e9f629ea0e52dae61de91e8bfc1e40eb9ece76bdd37fc2757bee7b4dd9fee0fa73f93d27d1fdc47d57ae7b4fdb874fbf09d52dc575c3e7df8febe7ea7b25b83c63d74da96d4bab9b93da97667177e2ba799c3f39d99fc26d036f9d84fbef54b663b39d9bf4c72f692ea96d37677b79e93fd13a73b84fab7543ee79f3653d41fc476b738763b447ca7661b41e9deadc7f913b11f99c53b39dc2edbbae9a5bb35d98dae767fe65d9cdc47e3b6f9b1dea274e7673d4fdc26e3f71dd88ec7696ece7e6fb11b70dc2edc3b35a3b41ee3fb37a3bf27a3fae7b74e9f7623f37b88ea7f64f71fb3bdbe6e2b687b (by decide +kernel))
    (k 8 13 0x13dd84fc47e7329762fe538e7f1bb52eb56ca7a9b8eff179bbb3df88fce643dae6ce7a73d98c95b40fbe754bed5b41ea97dd3b11f41c7dd3bdb86d5772dd2fed87d0ff1fb42ec1ee731f7553a7d8cf6ab88fa69f3bd63f96c9fba9ec2e23fbee40dc46d73715b93ec77e17aab9c36d5d3ffa0e6aea063bda96d372c6cefaa5f4dc81d1ffa6f47fe67b82eaae39c9b9cf6abd9eeba7d4b709d40fba74cff1ba13296ce76a5d82f967683b53b55dc9ecef727d3fea87e3b621a3baf9f1deb56daba4db5ceb9ed73b1da7ff098d3667b43dc7edabb05f8bd05d52f9dee13b37a23b1df6adc47573687b85daaf63fa77b8fe9f767f446d0f677d73c798efa8bb8fe9e63bea2eea3727b52eba7e231f7e0bb1ff43ea6e88dcf6e63731d73fb9f6737078cfa87f7ce9f755773fb88dc76e2b689b (by decide +kernel))))
    (k 7 11 0x27fb3df1fed4fe4fe6bf44ec7767364ffaddc7ed2ba6bf3bfc77503f1dd52da27d3f27767ff43fa1ec569fd83d1fc2faef66bb3fd9ced13a4f8efe5390f70bbafea07cefaa5b3bea97df3276d0fa79f3bea2ecffa798efa8bb44dc775f3276e2b67dd3ff9ff4fbe63b84ea763ff9f7cd7681d70e98f4fb659b3bdac6e2766bd3ffc2fdf3a97d3bea76e27a9fd17c6bb3fd9cee3f71bb (by decide +kernel)))))))
    (s 121 (s 109 (k 8 11 0x23fa89f43fcb75f3ee1f40ec2768f707b9dec9e7ddb875f3afbb62da0ece7b0dd8fd23b86ebe6ce7b0da3ba73f86d1fb44da2766fa3ffa7f9cee73b4fd39dc36d6369bb44ea274bfefbb7dec375f7b0da7768594b72dd39fc975bb4a6dc3683b39e9ffe1b4374f7b0d863737b4dda5ecbfa7fd5bed6fcff41edc3b37b9becf6d07707d86c83d3ecf9b34f9a760fe65d3ffacee13737d2fec1edc36c5b83eace88fa76d3f665d86c8bd50dd1f50be7dd94d9ce84dc2760b22e42ea2e44da96cfbb0d94321749fa87b86e9a7d0b1cee13681db3e966e13b058fb685d3ed3bf86da96d8bb3fa33b2db50c85d9dfc37d4b737b41dbe74d3197e77b27a0ff25d8cea06e0fa85f86da1ee13707d43d1da1bf05a1bb19903a69f42d07b84da96d676cfb (by decide +kernel))
    (s 95 (k 8 11 0x417667b51a1731753f6c5d39fc365bd9c753bea5b7ada3751bb5bf85c9fb82d07d91ca7f39ea76d7b665d44c9da6ff0bf52dc26d1bb17d52fa3ee2fa4bf40dc1f64742e8eecb76474b7623669d40da36e536a7b33e95e9ffc6fd07b23d83c85b39dbd74bbf11a37b25f7ac57f91da36cd7b07f4fdb16dc36a5d44fa768fea27d3fab9b70c4db88fa9f617b0794be9db5bec2e67dbd6e53aa5f70cb9d7ace1a23685b3dec6754b6f5897a9ba17e7fb70ea6e53daf6dbb70dd5ec85a13ecfd5efa1684fa36e53aa5f5cc69d7cda17653e7dd9dec4e42db3ee13735b3ee9a684fa5f4d3ea5b4ecb9d53dc66dbbb238f7e85d91ea36e536e1b70e9ff5c3ebdf96c4bb53eceee176d5b (by decide +kernel))
    (s 91 (s 110 (k 7 11 0x21f54ba8bf44dbe74fba47dabdac6e17afbb40e9f7c9fe7dd32da2f59f707b44ea07673a85963b57b89d9f6ccba8bdabda2f4c7226d4b71fb35da2f4cbab1b93eac753f6fbb9fea87e77b3ff67dc4ed0764fd9ffa2eabfac7d37687d35c9b913af9d96dc7f63772dd7afc2fd0f66bd70d9af61b26eea769bd42ea1ed176a7b (by decide +kernel))
    (k 8 14 0x113d96fca686ebd758b707f92e9cfd13aa5b8fd9b76bf437e53a6dd8fed7ee1b6b1b7aeb16e2766bba5eca761bf2da77707f4fea2e94fc4edf729754baf99636899f742edf3afbf96ebd689db16d0774fd33e9cfe53671d8fec7f6276b1b86da6ed17a87f4dd0df8bea0fd0f4274ffe89b39da9ed4baa1ab7b23a1bb47b94c7db96eca761b707b90ea27d63a45d3ec739136f5b45ea2652dc7ee7fa8df89e8fe39f9f6e4fa8bba4ec4fe1718f4d33a68fd98f45f689b4ddbe74c741f517707da9f9cee53b1f9f3f239376a7b73d95f537ea1d9cfc4fe3bef9b89ec8ee3ba6bf83dbef65bf1da3baf5937a57b8dda6f48fa6bf89d9af60f673b58d9af5174a764772dd39ea6ed173e6d4f6e1b (by decide +kernel)))
    (s 103 (k 8 13 0x7dd3eea969afdffea7709d38f9f7d3f673d9ad67b39ea0761b4efce7236e77b35b83d9c764fa7da1b49f6171cedeb783d52dc7ee1bb0b953b13f84f9cee53a8bd86daa7e1bb2fa6b70b90f6a7b85ec9e93ed16e1b437693af5b46e9afcf744ecfb681d45c67f45ea064ec6fb52dbe7617a81b9ae8ef55373bf86da1ed676a1d5eeca650ec9e3fcf9b8ccb3d41e9eed0f713ba5e9c7677f11d40fa2ee4f72dd4ed5dd96d37b85dbd6e37b13f1ceaa68ffa2f60f667d8ffd4f51741ed1366bb86e9964ec8196775bd45ed2fe7741ee2720ed4b6ddb53eace50fc174bb68bd37dcd643ea3686fc6644eaa7dcfb25b8ccb3b85ecee53ea16d2fb19f41f9f6e6f709b96ec6686d3bd9dec37d0b73bd86fa0ee6f73bd86f9afe3f6a5b43ecfe73ec37613296dcfb278fb66bb8ce9f7d43b19f8ce92ed0f67bb86eb9f4fb66bd52dc6ee276d5b (by decide +kernel))
    (k 7 9 0x69d96ea6f6a375bb34ec2764bf5bf47dc2ed73a8fd4dda3f4df4e75eb516cc3a9bfafd5bb8fdc47483f1d87be6fd3dfa3f49768fd4ddd6ee1769db46ec2e44e9efe1bb0b9936b9b9deb5751bf51b94eb2768b4eee6b669d85da1ed4f6f9d58f9cf4fff29fa8eb8658dc1ee7fa4fd4bda575ebeb993f71fb43ea1f517b33fa9cf9f93dc7ed1f6abb (by decide +kernel))))))
    (s 115 (s 124 (s 137 (k 8 12 0x15fd45c7dd82fa9f537e73ba2dcc763f4564dea9fd7b71fd80d05b86d9f769726e4de8bee53729db0ed0750b75fb94ed5e58dbd767329ee3769fd8df9ef63729eea7b5df84c7df46ed4fce7e45b64d45d9cec36deb66bb67daf7563a8dd67da9e22ecbf5eb67fb31dd9fce7ab18ffe7dd58fa6ecef69bd64fc376a3ef5b45db2ee73b39d9ddb2759768bd93db3f5132974fb206cd7a898e766fd39c9db46da1f513f45d8ec7793b69bb59d9f74cfecff5be92674c49d74c7fd27d8fb22da3763ba49b74ce9d44fce6deb663d3efab63eea07d3f69db35d98f4fff67f65dc9f4c7e7dd35c9df70da77613e7fb40fb87503a7fb52d94762b40644fadecef6abb (by decide +kernel))
    (k 8 15 0x84ecd639faaf6a3ef5f39fa36cfbab98ffe8da5bb098ffe8d8c7aaba5beb9a3fb09b3ffa9751b763b39dbd7603f1f937743b9fe9f664eae6eb3b439eb67ff8ee9cea8fd176bf4cee032cf56322652da36e7fb15d94d3fd22dd8ee5bb159eb68fd5cc79d46d0db64da6ee7764bd46fa37517a57f46fc37d4f70dd94cb1b4ddc27667a9df2afd6fe4f6f5d80fa27e03a9db43ea9ed1b68dd8ec89f80ec7e8ec9db4ddacee476cbd53d35d46cb7a0ff77b9aeb87e3faabb3feac754be8db65dceed63ab1d67d43b3ffa3665fb2f5bb29e4ed33f4eeca6d2bae1f4fccfb83dc1761b2965ccb7d7adc7ece7729d53fbd74e72c6d4faa7d8fdaded3771bb4decc7d63eb3963b07b39ea6e6ee967c8b69bd64dace59ea6e64c87b44fa6f563735d6eece7e2349ed1bab3b5cea564dda76e3f6dbb (by decide +kernel)))
    (s 128 (s 133 (k 8 12 0x15f537ea5d9ceceee53a9ff39dc47573b3fb54ea96e13b09d3edcff573711d52d9aee5bb5bf52fa3ed576abd52f9cf5eb4e7693296cd769b96f71fb94ecffce7ef5a5bad58e7af5a3f6cfb53d9b766714fce7f25f91ed07e974ce92fbd6d13a87f43ea07d733d6e43b3bb4decee1edd0ee4bb11a13b29b6ac9bd9dd53d93d8f6e3f687d4dea76d0fab9b4dea2750f709b9ceceee73a2baebf17da9c6db88ed26e4f75bb59da7766bf259abe57d99d29ba7edd699d35f6afca63edb3f557ef5b3bec5e6eec2694da6ee2fb5bf8becee6ada27513a77b8bec9e47daaed4b689d64c81f92ec5fcafa77b37ca5b44eaaed736cbb (by decide +kernel))
    (s 137 (s 131 (k 7 10 0x121d9aec8ecfba81f35fa0756f729d82d2fd8adb5eeb7777da7d2dfb0fa7f51723756775dba2eca6a4dce768b57766bf29ba9dceee0bb51f45eace9df9ff4cfa6f91b2cec97735b65d94f4cfa899971ff6cf1decfb689d33e8becff1dfe87677d45d15f99fb3e6bd99f44ff53f5be9fe3bd9cf5c3a81f94e9e684d35b3eda7ecd76abb (by decide +kernel))
    (s 153 (k 7 9 0x163d6bedded67f2fdb1fce75c3586e2b73bd52eb2ed4bab3b6edce765fb39aef2cee83b39a0ba77d6bd2db97dd6ee2b526e53b29db0fb56e8756f567f29d6edce6ebb6d5da0fc57e2bad5f5edacf66bf39fadcb3d65dca6e53b5bfa0eb87cc7b39f4efcb69adc56d57767b (by decide +kernel))
    (s 164 (k 6 9 0x1f766bf67fb3ea2e8fdd17567729dabdaaf55b2a7683f2dfaddc8ea1daaf57bf2dd70dc276a7ebdf4ee9af68754e55dcb6e6b739b9dec9f517729997b3b99ff45b40fd6f65bb5bf93dcd767369dbb3ecb7563f2dd84dd6ed5772fb (by decide +kernel))
    (k 8 12 0x9aed1768373badbad5a43f3bfabdcd76a3486a0ec7fe5b56ee3fb3bf6ed94f6b71afd9748ee876b3d55ea2ecd7ab3f6bea2ee1b715d9df9afe2baa596722ed5754ee6bb459c3aa9a836b9d55d51bb3dcbed4faa5d96ec17d67b29b35dd6edbb1cf54b2076a725ed0f25667db3f5bbb43ba3ed0ea5d6df67ea9ee7372dd64cb3a5bb39f67dd06d4bab3ab7f59d9ccddb65eaae67dcbec83775b9dec8ea2ec3631dd1768349fdab6abd52ec36dbb48ea0ecef68b6d5ba0ed0764f741d96dc8e56dd0ed3bb51abbf53db2fcb6d7bb43a4368bd4ecb99ab48ee5bb45daedc9f557b67daed5bb96dd4ed53aa5f96fc36e836a9dacec37ea756fe4f6e1a53739b46ea0652c6bf9dfa2e94ea77d37677d55dd0765bf15ab7ebdd65dc575632aeecf6a5d46c9badbb59f9cfd169ed27baced06a1dc36e5f66db (by decide +kernel)))))
    (s 101 (s 157 (k 7 12 0x163abd963abda87757d5ed35b6aec37697681f9aeaf6d03ab1a87abdb25d9b766741e64d9ced93b21da8dd0e64ec9ee47a3dda4fd0ecfb6f5b84e967d935175671dea1dc5f51ff438dfa23f64c73d47fa26edb689d64d57b46da174e7e8b8e3b45f9afac6cefaabf44daa6cafa9dd84c6bb8bf9af51768ff4bc5dd35c71d1ec57b3bdc9ed4b677d47ca5f54d35d40faae9ff9fed73761d94ca5d8af95f61bb73badda7761b2c747be8fb91da2ecc7a77f4ee95eeb7ea7a2f751d36fd17653526e7f69bb (by decide +kernel))
    (k 7 11 0x26ba7df7acb99ebabdd84da6ecafa6b93bb5bf59dd6f4d745ecbbb17d94d49b52e95ecef66bd4bdb3e93dcff69f48767f4bfe7fa23fa7dc974e7677d9fd179376f5b4decbfd37b23b97ed6fd37f17b84dc8f4eff05d47eaf6d9f2ced13a57f3bfa974e3e9d973a6bb47dd6fd9f45ee4f743ba7ea07613717d84c8ff52d9ff57364bfa0ec5e55e9ffd736abd8bcabd54d29b84d9cee6ba73a93a77d47d17b7adaaf5736b3d3bd49957a3f8eff15da1c8fb8bda96e4f733b (by decide +kernel)))
    (k 6 9 0x2f74d75c760fb2fb46e9ee4dcd7ba5da6f53ba9bfa1da1f653b59a5f26ee13743d3dfa6e6bdca745febdd4edb3f5176d5d88d83dabd29b35dc9eeb7727d9ad578d7a6d95b50ee97b21adfb35fa5d33ba4d39b83d3bb (by decide +kernel)))))
    (s 130 (s 133 (k 7 12 0x2b7a9bd52ccbb98fc6f6876b9d65fae763bf2da87743da4ed6ee376f5b99ed7fd1f23770b6b9d53dacfd73b2992baab91f731ba7fa3f54f29f50fecfbafeacf55723ee63743b59edff54f64ecefacbfa8eaced67a77fa8fa86ebf6a5d8bfb2fd4baa796768fbaddc96e43b3fa63f3fd6aec27e636abd52dba6d37b49da0d3bbadfb3e5ceaa7e7f743b94eca76cb709d44ea1e6adc776134a6e5bab9bafdcc754b35754f2ced1f725b67ed8fe7bea9f7ad3ba3771fb (by decide +kernel))
    (s 141 (k 8 11 0x3d7517f33f6dca9d52ed07d6f713fa1ec466bdd6edebb5dd9ddc1eeb3b35a6bb3bf4dca9b9fdb5f683a77f65dd275ebf09a27a9ba23ad7b4bdb5f5ebed7d38da96eb766bd9dc9ba3ff5dd88cd7b9fdcef54bed7a1bebd917b13d54dcb6e0f6b1b4dec5f4c3e859af663d6bfa5edeba9babbb119af73fb83ca7b83ea7f5c3f1fd84d9cecdfa6bf3fe8efeffb07af3b45d38dd06cd76a7aa767bd35fa7ee27753d9afd0e2bed67d0b743dbced4ece7753da9ea2eb1da2f6a7486ebb695d38ea2ed1355f4f7237cc3689d8bea36ce7671d53dd174ff74bb55ea96bced6ea4dd4fe7f25edaf6cfb (by decide +kernel))
    (s 137 (k 8 12 0x40eca76a7356d17a77f55db57503f31d5bdc275abe81f3dea96cefa8b96f75fb74eaa6d6fa81f74e9e645cabb3eeadfe53f41aa7356e2b689ba1e9bf4d7709d39fc9f6871f6d9768dd37f9ae54ecd769767bb59d9af4d7b4bbade94fe0feabb4fda5f683f41d40fb5683d4bba0ec9768325edaff25d94c67f83daaeea76cfb86ed6f513745d65fd07d9f72dd8adcd75af4574c7e81d55de3ecef6abd3bfa7ee1bb3bd31ccbb55c8bb8aede74e31afdaf707d4bc89f35f9de55dd4ed6368bd45ec2692db8645eb862adc976872375eb6e18d3687913acff59faa74efa61f74eaa6cab72dba2eb5e3cdd6768b4d7ea7426ce768bd43ecb7e1b715d35c8baa76d5b59eb57d736a7b (by decide +kernel))
    (k 7 10 0xf763fe89f7aea1751b26ed4f707d7aea967aea962cda2ee2f2c6d4baa5d8becf6e636b1f53eacfe3f727d96edffce7717d52db3ee876a7d67ca7d58c77baeebd7d4b22eeb7b439d345ee67695d98fb5fe93aabd74dc7edafa71d52dc1ee43b098f3b53d90ddd7e1349ee6b23767b29761b6cbd6afc1ebcdaa6a8dc1f60fb6db3efc7f5afaabf98dcf6ce3b07f8edc56d136dbb (by decide +kernel)))))
    (s 122 (s 133 (k 7 13 0x9cea3757b5c7d37b5bb92dacfe5ba8dd4dfa9692dce74c7f11b65dce754feb7913adda4bb1194f6a7d47dc576230f7e83abda2356ed3b6b3ba9da576cfb1df40fa0754b739d4ad2dd92dcc6e23a89f92fc4752b767aa71aee4baa5f47dc7ed9fa89d98da07e2fa7794b75dd88dcef613b158ffea5acfacfb39ddf6d976abb8eecb68bfc97e23227503b17f52db2ed13aabb5cdcc763febda3faabb98ecf698ea6ea1dd9fcdbaa59bb1cfd7ba9bb3bdcef67f731d84ecf7e3b4b654dc5ed9771bb (by decide +kernel))
    (s 141 (k 7 10 0x98eb7652eb5fe2f757d5ed2fba8fcef6eb297553f17f91d118af743bb6eb2fe63b239af71dd64d3bb91e9ce4dcc9db6cd7b8bdb276a3eb797b6a7b39ed7646eb2fdc3ad7b9cdd7762faa9b88ea5e83cabb70ed2692cd7b58daf762f12fd93b1da2f35ed4f733b98ea9f5af5c6d93f3fdafca7f98fd66ebfaaba2371fb (by decide +kernel))
    (s 137 (k 8 13 0x27754f2f7dc338765bf09a1b52eb2ec9e65db3ee5bb53da4ec56e73ab1a43765b9cec8e86fd4f6bb4b6e43566ea7b2df55eb3e90db86e77767d4bfcb7693753da4cc9d9cdd96d63b39daed49a67743da8d43d40faaea9dace67dd66d57acff96c9dd55d53f9cfc56dc372fb64ea1658eaafd2f739957ae1d5cdd76e933a76a3b39ba9da776b7f51abfb1fba4d27d8ffcf6a9dc96d57b2dfaec81d64fcb7673753bb0ed26e2b6b1da2ea76d9faa5d8fdaaed73486d9fb43f58eaded9faa5f36da97643ee9d64ca5a5b6c9d8afcbeebf70dba0dcbf59f5275c3b39bb0d96763f29759f739d8afce76cf47ed13749d40f9ff597677d4fc6bb4edaaed3baa7973759da1d39f8ffcbf6b7b43f9cdb3ee1b71db (by decide +kernel))
    (k 8 12 0x193aa7f4dd5bd9dd1dd4dfa76e77acfba1dcb7667a9db67d27b9fec3754b1cea8fa36e4f4efce3b59d8efd0692ed96ce773ba2fb39da2d65b23fc9ee8775bd44fb763ee9c688ec7639dd8fe4f33ed9fab3a3baa587b731d44eac6e1bacfb64dceed37a57f58fd0fcd7a8ff67d27b91dcf6d9fb2da4fec9d4dedafd932a754b751ba4ed1686d27b9ddc56e3ba73f67fcff63ba73b96eceed7bb3f957a73ba1d9fed1fab1f55ca9b8be92fe2fb3bb9fec5e39da36d67abdd45dc8f677597e83526e2ba9dfb0fd168bdc9ee676cbb (by decide +kernel)))))
    (k 5 8 0xc9da2d238e3a7ddafe9c6daf741b8ffc8f653729dadfc4658fc2694ec4ee5b677d58fcefd4b54f5c3b2dd5bdca6e27715b (by decide +kernel))))))
    (s 125 (s 107 (k 7 10 0x97ecc63dec77e7772d8f7a73d43da86e5fb1d9434cee33b2df98ec76e77aa1a3bf2fd9cd93f3dfcb6e536b1b46ea769aca9d3bfa9769356ed57b33d43dcfee5ff2db80daaf673adbb43e9df557697b88ea8638ea569adc1ed8b707d62fd0f517f15b88eade9cfac7557f33b70dc776234bf67f767da8fc77e0f709d9efc47ea3b1db58dcef67bf51d55fc76e2f456d936f5b (by decide +kernel))
    (s 109 (k 8 13 0x26f4efa8bf4dc59b4deb864de87ed0baa5fc9c3fb41d9df653a6595720ed4bf27f43c7fb74e9dfd17a3ff9dd9a75073a74ef727b52f9a74d3b47f6aec2ed07687b6eeb7761b69bb44da0f50fe9b9f3ea1d8efc7760f6e1b62da1f673ae9a4f711d5cdc9f677aa5b5ceba74e36abd3eda1ee2b711d3efa374fbb1db86cf9f84d9f763b1df63bef9b70db16e3fb2da53e69d41f9de9ddc375d3426cefb1df84eca7d574b6dc36b1b96eb77dc3f09d88ce9a3f665d74c73f38e9fe2bfa0616d29f52d9874cba55b62c87b2be9cfdd31ee70d9ded3b69fb52ea6f5136f9d96fcb74ef6ddd39d29f96ec36d3771dd6efa87e53ee1b94ea0fe136b1b84ec77543b1df86d09b7cda174efaabb3bea8639db86d8b697b (by decide +kernel))
    (k 6 10 0x97d5ceb5646ecd642e9c7e53b0bb5bea6f57342ecff72db80d9a7637e8d8bfa73a53f2bd8dda7ed8b6d5d4efa97cf751f623f17d93e98ed97ed5f52dc2edc3b11f84ec47d4b276d3f69bd94fadedd36bfb (by decide +kernel))))
    (s 116 (k 8 13 0x27f53fa97a2b677d95ec6f61369fb4de9de4bdb16ebfaa5f41c9ba13a97b44dcaf507ea1d8fc9bb96ea17657677d58fa96d3f6a5d93fb864bdbe6e63b3bd55f9f7cefa9db8ada774fbf3bf82d29d3eeceed17e9da2b6a5b88ecb7e13707b6dfc476a3aa7993f17b8dfa77557b33b70fc7f56329e64dc8ed3baabf8afd074fbb3bb9dec56d07b3bf58fcb6db7f29b96eb2761b6b1f64eb864edc8edb7b29f96fcef5b7f15b88dc1edabab7f89f9f75abedbbafea574ef49edb7f45da1d1bb36eb576bf713b98eb57d57137e7bf23d89ecc6e5b737d2fcdbf89c7db8ada26d43a7796fe85d6afcb7ea3b0db91dc8f557713f8beaae8ddac6dabab7d91cb7d39dc4ed63b17f8dda9ee0b6d7b (by decide +kernel))
    (s 122 (s 107 (s 141 (k 7 12 0x1c3ac5d98ea3fea36c9b52eb1754f4c6ea3ee19536a5da1d43d64dcbf593ea5d35fcb765f739b70d9eed13b43f3cea3fe3ba89b62dc0756347f647ab1ba1d9cf52f316e0b739d4efdb7647b39f58c6b8f7701b46ece7d1ba73b4bcc5b70daaed13b31a0f447673e8dd64dc8f60f711d88ec16d1375bb44ecc74c7447e77f17a7fb23a93f09a0b6b1b98ec8e9feaa766367ff8bdc8f60b6a7b9edc8f60ba89b52d3dfaeec17d4bae1b96dce7623f05a2f236e0373bd9dec46e3f6b7b (by decide +kernel))
    (k 7 14 0x8aec5fe4bb45a1b27667dd1761b4ef503b0d8d7e8db67dc8758bb2babb66dda2d01d70daa6cafa77f58ec46e4f6c9d67d39b44ea275631f6ebbf3d993b8ff3ced6e70eccecef72fb9eea3635fc96ec772fdb3ec1fd93ac5f35ec1664cb1ba9eb3ee5f761b3ceaa683d25bb3eb1759f54ee7372db88eb2688ec9f6b7ecfb8fd05b84dc9f58b23640e90f673e79b70da76d57723b (by decide +kernel)))
    (k 7 11 0x81d9bd11f8ed27f9cebe7e3b44ee4bb27d43d5393b73bd93c6fd31e95fce76cbb80ecb76031ced4f737b85da2f53b5476774e74ff54ed03f3bd33d51f9ce9e6d57723d9cfa76e27739d4ecab90baf9f93e9bf657e9f90f739b9bdcef4aff37f5fdc975bbaddd93d3ba5b685d96fc9688c73ba5ece7d3b737b53dc2edc36cff (by decide +kernel)))
    (s 109 (s 75 (k 5 8 0x4af61ba89b43ecafe6f20fd9f71bd88d0da6fea1d4dfcaedc3b37f4ad07b62db87623a9bb94ea6fe576e1d3bea96e0f6b1b (by decide +kernel))
    (k 8 11 0x14f4afb27f56f97ed0741f633b37b88dce74cba5ff41d07b50da1765f4afd03b5df2fe947e736a1fa2ecd682c85b83db86e23b27f42c69d33fa1762321ed676cb913a8dd41d9cfe5bb27b34fce7673b3190349ed4370dd6ec7d91bb2db42dc1ee13687d50fc275bbaa5f93da1e44eb77c7b41ecef6d5d88ce1d42dc3639ec27d43f05d84fb8642dcaed0ba7df96d2dd3ecb1b83da0edbbb2ba5fe73a5bb1fa73f0db4ddadee6fa7dd43dacfe33a8da0fee1967b07d39fa0ee13695d83ec7e56d09d88d9f6d8b6b9d96ec4641d9fecd3683d58fc6766fe7dd83db86d0fab3f95fb1763f70dd96ec8e94da068dd07b84da16cffac5a1bf15d62d19b62ec37d07f37b3eeb87cff197673b57d93dca6d6365fd4acc5b83dc9f62b437613ec5b94ea97d63709d55d2798bab9d3fdceecc3a55f62c87b4edc7ecef69fb (by decide +kernel)))
    (k 7 11 0x10bb29d42fc7f623b37b96dc2ed6fb1bf42ecdf4e772da17681d50fa1689d9f6d0ba81d50da1750bb55b85da1ee6ba7bf4efa2f673f1bb50fcd7603b35a0b71bf42d9cf5abb2bb96fa9f53be9ddacdb574974af66f683f9cea9ed036a1b9beb774bbe6f9abe87d25d2bf96ec06d036a7b42dc2edc36cff (by decide +kernel)))))))))
    (s 147 (s 119 (s 141 (s 103 (k 7 12 0x2dbb5bf9ecb1daaddb76a34f69bddcf693b2b93f52ee6f547d7b735fa6ed3765f74dd88dac7563ad7b56d49d88cbd93f6d7d56d49f73dab756358f53f737b9adc7f65752fe9bb35d62dcded3ff37da6fcd69aed2fce76adb7cdc56e6fb3d95bb4df8ffbe6de7aa5d4edb8755b6bd9afb3db9adc96e2bad7d50c37b9ed25ac7b3fd9ece7baadcf76b7b4dfc1fcd7707406acd8b6e6f71dba6ed3762372f97baa5a3b6ddb (by decide +kernel))
    (k 7 14 0xadd9afd5763b737d8efb87eb76ddd8cd2ff70eaf6a5fc5ee93a6da9beb1f9aea7ecffa9395b735d49ecdee5f476dcf6d7da6ea7ee97f19a2fb35d8bd2bb58eb5ef2f693903ab9f53db6ee2b72fd73eb86a5eb6ee6b68bd73faf635cd7db9fd5645ce7faddb6f6e7aa5d4ac8bb73da4ee3b74dd9ad1ddc1dc5f4ff6e7daddb5fd974d7697e9df6bea06d2736ed636dbd62dbd75afeb99b7ea7b9edb8763b52f62f701b6deb5f69bedd97bb31f56ea7ea6dc56e2371fb (by decide +kernel)))
    (s 155 (k 7 11 0x4e7557f05d47ea87e57eb1d88dcf76a724f54b11fe6771db67dab767bb15f44ed0ee2ba67f25d15db5dccee3b6e7b65dc77603e93f9eecce6bdd3760bb59baced46e034f6a8ecf6b9dd4769bf3ddb9da0ea5fa2ec97a4bd3fdc6682ed67e231ff5af4d6d03751d99c65b40ed466bc2db96ed67df3a7ff6bd35ba5dcaed9f6f3b (by decide +kernel))
    (s 169 (s 101 (k 6 9 0xcfd9aece6d57b2ddaad15b8fd1db6de9ff6a3f05baad2fd73fc06e3bb1fba1dc17557e7ff82ea4ee0347e98ecd682fd6754b45eeafb2da6b476d9f72bb8eeb3f62ff4bb5eeab6a8ed368edc16d7bb01f82eab6dcf733b (by decide +kernel))
    (s 109 (k 8 14 0x14fb1fd53fc9763349760b67fd1cdb3eea3665d41fa574ff67dd4bfa4ec97ae1f23ea0fd0f6a7b8add375bb52fcfbb1d8a3f05b44daf762ba7dfa6dd2fe2bb65d8edc66d63747d41fa7eaacd7d9aea1eaadb9ecdfae7907acff8fc73b8eea7e2de81e41db9e8adcb6d4bb2df41fa7fd7bb11f95da7f477f15da3c83b88eb863ffa1e29da1f4ef67dd8afc7e37d866dafa53d2decaed3f62bb96ecaf65baf3b7cdd3764bf35b8fec46ce774bb4edcd763b56f65bec5b92e96763bf25d4fd8df47fe7790767fb8eea4ee2b693d41ecbe82cf5b67db3f53ff25f8fdaaedf3aa7a97a5993ba9393f715ba5ed37557556e3f6b9b (by decide +kernel))
    (k 7 9 0x147d92fab635ece74d3b25b9aece7e4b276e5772dd7aea0ee73b51f92c9fb62ec7e56daaed9f6e7dadccfd95dd4768facfa3f496d576d7b92e9ffcd7407e9ba5fd55fd1fe7f6d7b8cecd753b6bdd9aec06e67206e9ba73d5edd1f65b6bdd96ed1ed7bb2da03681b35dd2f55308f4d765b95ba69d37cbdb96c81b41e96e4edcaed9f6f3b (by decide +kernel))))
    (s 176 (s 85 (k 7 12 0x4fea4f63beadb4bebcee2722753bac5a031aee3f35ee0bad7f8feab6deba83b67da7751b25e3ff96752772fd92cfbdc1d9df54ba83b45fbe6a1d9ffe57a93b8ada7f623a83b88ecaed9f743d8fdb6ed5ba69f92ecbeed7b2fa7bb2bb49ed6f62b47ea8dd0ee3b6cbb (by decide +kernel))
    (k 8 15 0x95eb5e4dec4ee57a83f73cdbb52eccfd976cbdadfb5e8efccf63ba19b97dbeedf3b4bf8eec9638e926e3ba55b0cdb6f697b2bf67d8aed9fafb93fae7f7dcdbbaddb9f697b4bd95dcc76276cfb33ebe764b296d3736ed37b1df65d9fee9ba9bd88da975f7f1db6df94ee2facfd8edb5ec776d7d2fc8dd4ddc4763b44763b56ed9fb1dd6dd9fee03b1599f4bed4b78bb67ea4e7dc93d8efb9fd9769fd88fc5e9cec77df76f9d88ea875c36c5b8eee0e8fdcaee3bb17a676dbba3ec775f7f33b62ea0fdb7ecfb6bcf3b39dbe75cf1ffe5f1afd171ff6576cfd73c8df4fcd7b4febeee5fb1dd67daf7603f43d8bea97e6771db73db2ed1f6cbd7ceb5e4fdbef63bacbb52db9f63bef98ffa9ff7dd15b9cec7762371fba5ea9edb76b9b (by decide +kernel)))
    (k 5 8 0x1afb15913e6fd53db2f4cfb1ff6dda4ed97adb94b69dd6dfc7fe0327ed13afbd49fc77d5b35e8adbcf6036abb (by decide +kernel))))))
    (s 121 (s 107 (s 103 (k 8 12 0x13bad5a3bb3ddb3d4db40ec07e6b737b96ec07e5373fd40c9f94fa8df4fd05d9ad4d903753b56ea07e4be85a5b356cbfb01f53d29b35dd2764bf05903f53f41ea9f67b681d83dca6db765dd6af9c753b68df9aec4641d059cfae7da5d9aed3f73dd73f8b632ca7a23b37d34d9af5cf64fb9eea16d0368bb6aea9feaf54767b2b7e4bee7b92ea07e27ab1b50dc468dd96f53b11f6a772dd6adb575031afc8fed5d8dc5bbb9dac7543ef59abb1b88f6d5d9eec6ecb774bba9eb569eed276234fee37697b99ec7766b4f6e6f72bb (by decide +kernel))
    (k 8 15 0x27bb01a5313f65f701d41fa0f50b6abd39da2f65f65fb91eace7afa7ee7bb1dd80fc47563753a5317ee7ff01d91fcbee47b0592fae7b4fd99765be81d7adbd751fa49b2fcb1b94fa3f557f3fd2ffa3751f6b1b96eca7e47e9fb62de5ecd76b1db0d3df9aec06d3fb4f9b7af5f50d3fbabd29b83ecaf67ff3fd9bdac7e7b737d9ecf5f83d29bc1d9fee4bb3da5b21680fadf51b2af51b226e47316e5bafbd89c97a9b725d73fc6fe534fee9bb05f96d23b58dd1ee7ba8dd80dc77503af5b4fea5ed3b536e6fae7d80fcd6e9fb29fb6fd367adc47543476e47723d94fdb7e9b3d7ea7b61a4b707b99da075ebf139aba4bd95fa3eebfedbd97da3f543af5a674bee9b697b94ea5f4bf681a5feb3b8dea3fec3b01d8ddcbee476a7b (by decide +kernel)))
    (k 8 13 0x13dd94cf5f8cd4ff95c81d4bd23da7fa9ee53f07b97eca7debf6dd53d29f8dec96e332076cf6b3b41e9a754f67fd4edd2754b29e8ddcaed4fb29f92ec8f65b4a6d03707b80ec668cec9659da974fff1994f4b764bf19967737b49ea1642e96659daa751fe93f47ea96cfb466e4bb65fa8ca78d372bb2fed2757b1afecf6bddb2eca696dacee276d5b67db3f54f20f5576c5d53d1bb91edb769fefbbc1ea9e83dca6e37a93d55d9ff557a93b89dc1e83eaf655ecf763772bb35db174ffb2dd4fdac6d07737d91ed3ed4f6e1b85ecffd07ea79d36b7bbceaf7d7ba3bf3fdde76a7aa1b89dd3f627e9b96f69fdbcfab749fe9fa7fa7fb35cfbb52ea2fdf3b37b47daaee53b4ff4fd37d52fb3ee4bad5f94d4ffa4ec2fea3b25b9bdb3fcd374fd47c9df92ec4e67dcbed676e7b (by decide +kernel)))
    (s 115 (s 128 (s 101 (k 7 13 0x10fac9f49d57db0cbddbafd2eadd89ed9fa53ba5ea3fd9f2aecbbacfd43c93b39eae655dc376aff35fb0ec369fed5e39dc5f5572e6e3b681b39ea07ec3b5390f6c9bb9eaafe3bb2fb67ecbf62f757b97ec4e8ada96d3ba8593ba7f94ba6bb40daf6ea370ddacfc868eecb697dcf756356765f166d9fa7f9936bdb8ac8fd35fa97e5fa81b97eb3e64dab6abdceed63a9391fa81b58ea6ed67b2ff97eac61fdb3e8fe9fed0f6d5d8ef89eadf94e67e967e5f6a5b45daf755b47659ed3f63f54ee17725b (by decide +kernel))
    (k 8 13 0x44ec37e53f3bdcaecdfe9371dbadec77e2bb35bb5dacf69f22754b2ce9afafeeaf6add55fa5f54b27fd6f743b9feceeb6ec3694d35b9cda5f4fba8bf44fa96add9df56f376cffa77f36edb7e8f35ed27abfb9fda1f6afea5d40c9db59dcbee5fb518d7a93a5f2ded3babdf97fafeeabb5bad7f57a874e69aed6fe874bee3bb15ab3b5bb6afd6767373bb5feb3eadfd676b7f39b46ebd6adfcbed176b3b91dcff6b35568efb3f59fab397b735ba7eacf59f757bacec5e9ad29fa9d2dd9bdce6eabab3a6febdd67fa6ec1eaf68fdd676b7eb3ba9dc96e17717da4ccfd9cfb3f5574bee6b70dd5eecd6e73f15da9fcbeea36a5d59cdd97fb23b36eca7e2b5af4b74d6dab6bdd94d539afb15f55dcbed1772fd3fcbdf94c77d8fc77d3fdaaed6f713b (by decide +kernel)))
    (s 124 (k 8 12 0x67e94fd9faabb89eca7d57ae1f47ea1eca370dd92d61f94c6bb27da4f59f44f563697b92ea4f653f159f7739d32e93e8acdbb8fdc6f59faddb2eeca7cfbe93d4edae6ecba9df8dd25b2cdc9749771db7de9de4ac8fd3ed1ff3eece635fc4ed9f71fda8fc4f67346e94dcdf5f7b1f92b7138fbf15b49dcdf5bb44e89eb3e8ad11b9cec4fe4b71fd5eec97e3fe73b89e94752b715b8dda76d1faabd3bfc4ed6369fb7dea7762b1dfd3bb1593771fb39e9dfd1ba9bb5bdace67cc9b9fec5640eae7e3f693f35ec4fe5fafbb4edace3eec7e35fc4fd9f6adb (by decide +kernel))
    (s 130 (k 7 12 0x13fd5bfa3767b46e74d35d40cb7f3eeaaee2b689b40eaae8ad25d36fc6ed9f671d9bccfd46f9c764b1b6e37757da3edb6e2f1b7e276b1ba9ec97d63afbb40ed376376b7d52da5e8deb3ed9fafb85775fb5bedc689ed1ee676fbd4aea968fdc57d2736ed3f721da1ed87e7f47ee67b3fa4b71db43ec57d57e97a2bacbf3feb2fd2f693b8aec4fea3f1fd8aea07e276a1b43e9a750f0e6e7b496d9f6adb (by decide +kernel))
    (s 122 (k 7 11 0x171d67ec8fe37b37a176bdbabec46e1bb3fa7fa8db67ea07d1b55ed3bacf97b729b5becbfe6fb3399f48ee9bf23d5bcb1f86ea3753b5b6e6f25640dca6e53b2392fab1f8ddc46daf70bd49ccf99fb3bd86fa5eecb2c6d63b39acb2c764ba69bb8daf6e47adba3725f56f729b92e97751b536d3badbd8adb76e2369fb47eb6e4bd29d9fcd7d65d15b7dea96e37b15f4bd9fedf7a8fd8af9b7d976b792770dd32eacee47b17d85da3ed9f6c9b (by decide +kernel))
    (s 88 (k 6 8 0x149d9cfd6e4bec3761ba71b27dcbeea3a71f47dd6f67f227d2f4ff65367fba6e9ff4efe6df52d0db65ea3feaff47da6da3f637715b64d9f74e32df4efadbb91d9df56fea5b4bc9fb (by decide +kernel))
    (k 8 14 0x1abad5d9fdb766aecde52dc6f59721f50ba79d6ed37d4bd3bb3eda7ed6f356cc7a7390f357d0373bd5bc73d65ea1ecdb6c9b3beadfd3fec994b715b55ea9665fb76a4eb2f5abf0bb8decdf5ab749f43e9f7dabf35b8ade0f693f29a6fb29a17739b33daaf50335ed136a5d44cd5f9feab75576b7a6f687d36fcff53f53fd2f687d5cd0dfc1dca6e5bb39dc1fd27e3b71fb65ec77d93547d432b753f1f6d5bacbd64da1ed17aa5b8ada4ed3fa81d19fa3f4af69fd35d866d1fa77d35c9fb15da074e338627dc3761bb15b86e9ce9fda075bb68dd43eb5e40da26d03a9ffadd2f967751b8feafe4fc9fd2ddab759335e5fc8f8c7a6b93f619b40eb7652cbf91f35f4d7e9fb15db5f53fa81f3eda1e27da2ecffb0d9abb39a6b72190faab95b67fd3feb6ed93715d6aeb76cefa77dadfafed4b677dadfaced3f73bb8eeb8640fd874b32f6d4369db (by decide +kernel)))))))
    (s 116 (k 6 8 0x67d4eeb57d3f6cb96fb35d83dadf65770dd4ec6fa37b3fb41d9f761745766bf1bf83da7edb769dd46fac66aeadfd3f44ee23ae1a0f6d7b (by decide +kernel))
    (s 122 (s 107 (k 6 9 0x25fb4df86fc47563f4bd97dca6cbfaa7f58e9fee3774bd67fcc7557b4db67fac7557acfb64dc8ed57b11b40ec3696d1b957b5bd67cdbb91dca6e0f707d97d4d93ba71d58d9fe40dca7d63b29f58ec8ed9372fd94ecbfd6f2c6e0b6fbb (by decide +kernel))
    (k 8 13 0x2df4ffb4ff83ca7b91ed3fe53b0bb86e9f7e5b207e77f29d98dc1ed9f70bd67ec2e91dadf5f7729d85ccfd85d23b5bebeed07739b8dec2f6a770dd67fc9756f659b85eadfe77a6ff82e9fed4f70bd86ccfb41dcaeeb7b4dd97fc56e5fab1a5372dd94d31d38ea37507681b83d9c7597eb3a2f6cfb5ceca68dd1ff5cec7f62b436e3720752b4a6e0f70dd94d3dd5cc8dd2fdc6ee2f6a7b64dc97567b29b96ec7e40c7fd86da0f653ea5f85daded1ba93d86dc376ab72fd3ee9ffd27437e73a9db94dbeee5fa5dd59ea06cffa9392f729b96da0f563f39d4eda7758b56ee53b0dd40d3bfaddb3ee47707b4fdaf75f340766f681d97c9ff97ec06e5369fd94ed4e97ccbb97ebe655e9f7cd727ee27707b67fc2f653207d4b19f5f74e6e23b53d8dcf9b95da07653f0ba53a81f4edca7503b07b67da7edb76ddb (by decide +kernel)))
    (k 8 13 0x9dec77d7b4a7e53ab7b42ea8697ea7699eac6cff55ee5735ed6faa5d4fdc2f4ff71bd62dc4f4b7b0ba0371bd3ee9e65edcae4fda4ed7f729d40c9df4bcdbf8ae99f63faa5b41e9dfd03689b5bdb76e17ac5a57b37d96fab692dd6f637f1df8dec77e6f707b9cec968dc87d8ffa7e6aea1f64b72bb85db76d9f683da3ecbee5ba9fb6aeca68fd99f59346f567f25f53ec7ee73b2bb67dc7f5abb2bb5bdc2ed27b1df86d5ba97b4bd6ed53b50ec976a743640dd6ee97b51b67dc7754fa67b53eb26d3bb4bf8efd87e77b0db96ecc6e3727ee3f71fd96d4dd6efa5f65b683b86eb769ced3752bb39b40da5e96da7ee77b1fa9bb6d903e97a5b71db94dc1edb76f9b (by decide +kernel)))))))
    (s 141 (s 84 (s 119 (k 8 12 0x92ecf7e4bb55d85fc56d3fef3a9b70bd55ec5ee7beabd32c7df46cdbd41ea7e85da7f5b7ad7b8bdc56d3faf3a4b74db58dc5f61755fce7ad793f39ee2be77d85fc96dc3737da5cd7d45db3fcbbe89d58ec7fe9b755d9cca5daafc5ee63b4d95773db7adb5f4bbb2bbb0fce667eaae2efd4eaada0f6e3f37f70ea0fce7adbb9efdc69cdd36d5b456e23673d67fa9f56f62dd36fa5649fb3f527ea5b6edadf527f49f5bea86eabac5f67ec56d6fab7da4dc2ec8facff9edc46ce7acff65dcdeeb7af3f7ddc2f693acfbabea4eabea3fc73f57d47fd46dafa8bb67d8ff62f33e53dcf6cfbb0b91b226d57b33d39f9ff557669b88e9fe49ce1b3fecdfec7f33d39da6e52dc56dcf71db (by decide +kernel))
    (k 8 14 0xb9d9efa3653fc5fe2faddd94dc1edb7e8dd9ff97fcff4a761bb4ba2ff23993707b6bdc1f5b7f07d6bdba6e2bb35f55ea2751b6a7d46fadf69bf0df3ec89d46dac6daf6a5d47ec37e9baa58fb6b1b49c9fb53ea4f56fb3b94f66dba6f9cf51b23f5274ef69bea7b36dcf6d4fb1f94fb39a9bf15b86db26deb71fd9efb3f5631f6d1b2b68ed05b73dc475c335fcc7b0596fb29b89eaaedabaa58c7b1fb44dc7f53f23f63f2ae39da4ee5fb51d47da3f59365dd3ed3df86c9fb58db9edf76b7d70eafedaba9fd5bd0db6aed37563f25ba4dc37603a8db64fa3769b23752f6b1b7ada86a6ebd7e67b1db88db5ee9bb13f94fbd766ff0bb3eedb7e6fa7df89d4db97ea3e86dac6dcf6a7d89cdb8e7ad5b6aec8f61bf57b45ec8f563f51b89ce7b50d1dd88db5ed9f6f3b (by decide +kernel)))
    (s 138 (s 119 (s 75 (k 8 14 0x14badba9bf4dd50ce7963abdb70d9f75afe71d3efa7ed5b24f53ff57fa6ec4fe7b39ee73abdb70da974fbebd9b7735b58eb3f54b1f7d5b4d6ec7b49d9cdd27673f4db5edcd767b1f7e03a93d9cdaf6dc3717b41ecdf65f4d640ea0e67eafe4fdd36cfb67dd41d17d97d2bb3eea164fdaf6d9faadb7cdbe75cfaf9893673f2fcbdd97fac6a7da6e5eecaed0758f66bea5927acfa9b67df5ec9fb6de9375cfb5bb9edb5ed57acf95b711b67eb3f527387d43b63dafdaf6dbb6dbd9afcd760f767d52eb3fe2f5f6eab4f6dcf73ddabfb9fdf7693d97fa4f527acbb8bdd0f6afb33b5bda3f723b57d97dcf63edb3ee6f71db (by decide +kernel))
    (s 66 (k 7 12 0x1c3adbd6bfb5f59fa9fb3edd36e2fb49d67dcf6dbb2b63eeb3fd6329e5edb6f4bfacfb53eadfdb755641dc5f60374dd70fccf5cfe7dd67dac75b7735b73eac6a6fc46daf693d67c59d9afd5762364da7b6b7d9eea4f59f536d176e7d6dd9f6d27acf97b69fb40eb3fd5b757baaeb6e6bcb1d28dd37dafb019c372bd80cbdb88ecd66bfb3ee7f6b1d73eaf6e17ae797f711d8bc9f9cfed7b4feb5e8beb8638da7f54b6dbb6bea87cd3aadf39d9cf5af196d03a7194b23ed9f67fb (by decide +kernel))
    (s 57 (s 63 (k 6 9 0xe1d7cc9df56ce1d7cd11aa76cfd6dc9fd9bce7da9d39b88db6f53f2b685dcf7697f33a7bb67a6f717ba6db5f6cfb519cff3db49ea4f49739ecfba93f67dafedb7476e2fb0b94bb199b76d7d8ccf9d9bdb3ece3b51f9efcdf6c7e4bb6bc9f9cf735b (by decide +kernel))
    (k 8 13 0x1c3abdda6ea96d3feada1772bd41fc5f69b27ed5b3e6dafb83fafd37f98c9fdaffadf6a772bb88da9f507ee7db1fa7ed4fa8999f39fdaf6cfd56dcd6e6bb0bd9bfd9ee57adbb73ecd7ecf4d75cfefbafb75592bb37b9edc76df3a9df56ccfd85ed9ee67adbb8edb6f59fb0bb4fecafe6333f5b75cea1d39b88db3f57ff1dbafdc2f673af9b5bec46e332f768be9f9cf753b8fecf7dafb1d9cfefba6770bd5bea26d6fa93b9bdb3f59fa5db88fc7f53744e7cdcf7623ee1b9ee947d9f2f6e7374db5be93753b28649fa0628da7f52717edb7a9394b6a5d5bc89b4fecf751f69399f735b33dab757f54e7ceb5f5cf6b7d53c83f56d5fb9ceab6a9dc46e87b39f56d0bb5eed3757b636d0735e56d35b5beb6e67cddf5bec2fd9f4deeefa93f49ee0ee6739ee3b73fb (by decide +kernel)))
    (s 3 (k 8 13 0x1bf4fbe839131df5afe81b5eeb6e35ea6e3edb5f51f6cfda7fa7f627677d35cd7b40db9f56f226d4fb0b907649b58e9bfdafac5d6be9aed2be09bc7da7751fa7db58f9c6d57b5bb25ec2e5fd9e6d63aaba9fad7a8765fda7cb7d4ddd4ee5fad7d73fcd6e2765bb8beb3fd97b33d5bdb3ea7dbe762770bd73ce1d41faded376e1d99e9f7dcff35b56eb3f56360fcfb743a23779d9efd2673fb3f56f4dee3b6d7babdc1f59fecbd4aea4e25c8196f693db9ea2ed9f74fb9cecd7dcfb2ff70db8759fa7db95cad9f3713b85eaff5cf695d53fa265bda6ee23b4bd31ed5ee6b6e7f67fc7766fae7a3b206d6f717d9bce7b1fe9dd38dac6daf667b73e9f7d4b2afd7336f623a93d8bdc1e67dcdf59ff8bb2fdaf765f42e65c9dd50ec4670d9f754b6cfba7daff65fae7f67dc4ecbba8f9cfe9bb73eb3fe2fae7f67cb1b3eeb9fd9f27edaf67fb (by decide +kernel))
    (s 63 (k 7 9 0x23bb63d25dc4e58ebe755769bd5edb2ed4bae1d8ef967e0324ed7f683d4fd07d8bcb9d74ea96eef64bb8be97edb768fd80c5993f2f7673af9b34eab6d17b1393f67db4fea96d9f71dd67c7dd9afb9fd9f18f54339fe2f6b1b2ee9f673eb9f4a3767b28eb9fd9f22ed3f6d7b (by decide +kernel))
    (k 8 13 0x83d28eac7df3aa5b3eda263be9df4fb69fd52da06db7a6bd4dc7db52eb5e35ea56cefa9fb40db3f51f6abd70c83b58ea9644d926d63acfb1fe81f5feb3e9ada5771fe719b76add6bcb1d67c9fb88daaf56f679b4aea0e3eeb3fd1f6898b7735d7cc5fda6fcdf69bf71b52ed3e2fd61b8edb876c3f1df80daaf46fa6b96f6db9076dbd62cb1917a7df29fb3ed9fb4fb67e9f756f65fb89c9fb55e97f59f6adb70ea2f53feb1d3efa3edcff35b9aeb3f66f74df88db3f66fe8fd3efb9ee3b6d7babdadf5cfaa5fbbdcdf69f6e1d38d71a9bee7d9cd966e3beb7d53eaf6d5720ee0333f55b6e1d56eac769b711b88eb9e9adb3f5cf476daf73fb (by decide +kernel)))))))
    (s 115 (k 8 14 0x28e9c7cfbea593fad7a6be9d9c3711d4eeaf6ee3b4df88ca5b94ed2753774dd88fca65bdb5ed2ba6df2ed4df5ed5fd4ddcff67bf0bb49ea57d6f6c9b4aeaff61767fd89c81d35daded3f6f5b4fe9cfd4b1cf597aa7ac7e7fb33e9f7d5ba7fb89dcd6d4fb37f35ea7fce7f1fb3ee9ff4efe6b93f6c9a276b7bafe9f7d3ff13f70daf754b32756371dd52cbfb44ec7664cb7b4ddbe6e53ad7f8eed1f67f4a6ce76b1d6bc9ff3ee947557276d1f29757f671b52ed7f557ea5a2769fd39da7f69bf299af67fb9adb274ffa7df52c9fb89faff5af6b7b9feade45eafed376fbba4ecbf66f536e93b1fa5f5275b74d6e7b749d3ffc76e7ba93d8eeb5fcff6fbb4ae9c74fb527d2b2dee3f735da6ed8f4fbf47b9afccee9344ed3f681da4ecd6cffb0b8fb69b95b705b (by decide +kernel))
    (k 6 12 0xa5ecbfcbf4afd4ff17f64ed7f4ffebd8ffabd9bb729b83db6fd63b2f993b17f83db5edebf07d6bfa9f62ff3bd86fcd7e0f6dbb74dc8f5afefbb (by decide +kernel))))
    (s 75 (s 156 (k 8 13 0x6bec1fe8fa93d9dfd1fe533e6df3a9fa53ef5b6dda9f61bec9d92dac7d9fa7dd4dc67b44dcef62747e4dec96e536f9f8fea4fd1bad7f53dbd6dcf67bd62fcbfdc3ecb98bab1a93e7bd88db87daf71fd86ea7e58db9edf76bfd40ea366bfcbfdabb17f5fda9ee2fab7f73ecbfdcfb51f70d3fb6bdac6d7bae196f35e80da974fb28751bae7b97ecfe9adc666bdb3ede76b1d70d25d8ed2b963aa7b3eeaf6d9f71dd70e9f650db3feb76e7d6dc59d5ef9f7c9b2175136cfb70eb16e6bb25f5eec76d63733b73ec7695cbd9c3ac5b46ea6f57b6a7b88eb864dcb1b9eda275eb537df3ed7d7afaf75bb711b8fdc5f6036efb (by decide +kernel))
    (s 165 (k 8 13 0xdbd79d47d9fce7b5eebbed57ae7f74ecae6ddcbf51bb0da7ff2f9cf6d7b53eade77fa7f59339eddfa8fd77c67ba1cd7b9edac6debad7f7aed1e7aec5edb775bd6deade88fcf6ddf6c5ba9eb5fe2751f627ee7f7cdc4f5b74af54f356e57a8d9cfaa1a6b7199af6f3b58eaf7e6bf35d92da3758beddab7717d88cbdd62d35b9edbbed9f6d7d7afc976271c764bf05b53eb5e7adb9edafb3ff92fbd76a3f35a577139e76d7d8eeb9edf7729b7deb276a7a779af6b7d4fdb2756fa9fbafdb5f53fad7b1f75fa876e7b4fec47e4baf9b77dc7edc3afbf46eb5e6aec66cd7a9397fee1b79dc5f5df701b (by decide +kernel))
    (k 8 12 0x193a5ff53fbd7db7ed7da3eaf75ebf29b6ddc1ee3bac5f80ce99971f751b527e233d66bdbeedc3b01f5eeb57e5f6bff94ec06b1fade53eb6ee2f6f5d97fbd76a3ee1a7fef5d97dac6debb01b6bda9f5abf35d9aec6650dc776236d7b67dbcee5fb1da03ed7d58db5f657ab7b62dcd766bb25b9eec0639ed6e16dc5e8edb3ee6fef3d58eb1697dc77df7735d92fc66d5bb2ff8ecddb77da374efa9fd83dab759344fe3f693b39ea6e6dc81d97ec7ea8fcf7653496d1b6d7b53dcff5aff51d8fdd2753f44ee7fb25f6bfd7f53f44ede7749d4fd13f7cdc9767be4df53ec77d136efb67dbcf513e63d8bcf3f82ed47cc7a81a4b6d7b46daf62beb264fd35d6bdc36d636e7b (by decide +kernel))))
    (s 66 (s 156 (s 159 (s 168 (k 7 12 0x119d8fcdda9bf3d9abb5b9af3cfdf3436e1bb5baab4d6ee3b35a53496edbb29f73eb5e79dbd6dabb4df6eecf6dcfae7d3ffb5e79dc36e1bb5ba1bb55b9addc766b4a692dcef5cfaf3ba6eca6deb77bba6ebe7d63abd9ab1f6e6bb6dd92db86debadbf73ce7d79da96d4bad59cfac9b5cdadf5e7eef8ffb0bf53ce7b4ddb3f5cfaf3b70cd7bcfdac75e7aef9b72f6dd3aef997725da4dc2f65347ed37b079b739edf3b299eb7a5b (by decide +kernel))
    (s 204 (k 6 10 0x23fafbf6ed4dfb6ec7f653536deb729d85ebcedb7af3f77c5df6beb3f4e7e71b2cc8db62dc475bb73dbc4e9475e7ab1ba6db9f58baf3bacdb175f370db70ebe694d25b (by decide +kernel))
    (s 195 (k 8 13 0x127b0bf67cb7d49eb56d4b226e6babdd92db9f68ff1fa1b6b1b67ec9656fdb686cc5ba6ecd6b6eb9fe4b729b86ed5692d01b73eca7e2f2f69ed8ff51fadbd2fdb86e9fb1396724f5976e7d67d9f6d7fab79cf33e52dbbf5736e7d4dda0759fa7bb4fd4dd86d3d9636d7b21daf768fb35a53496deb5b7eabaddb53ea2658d29a9b6e7da3fc7e80d0db53eca68bccf9dfabdb9ed896df7adda9bf4dda6ebcedeb76dda6cbd91baad98b735b9aec7ea3d019e7ae7a53725b67eac75cff47b8fd01a1b74dd7afbee88ebbee7b67fb (by decide +kernel))
    (s 189 (k 7 11 0x7deb76a6fd375eb6fbda6faf6b6eb16e6b6c5da3fc7e80ce7d94dc96dcfb47f8fd01a1b6e7d94fc5e6beb5f5f76d7d73dbcee7b69bd6deb3e77c53b5feb2e6dc95b73eaff5cf3eee474beddfb19b5feb3e3dfa064fd4dd86cb7d62d3db58db5ec876add9aeca692fbd6b6dd575bb735dacd0db58ebd7617729a9b6bdd53d5997bb11b94d3db12dc5f5e7ef3d64dd57ddfb19b77ecdede7afbb9eeb5f537557677779b3dec46e17b29abf6e7b67ebef6537019bb67fb (by decide +kernel))
    (s 207 (k 8 12 0x16fa71d62cef8fb6c5d9afdb764b6e1b73eb3e41d499b7296ce3aef97369b993ae19ab39f5636d7ba6ed375eb76dda6d6dd62daf69adbe766b4a692dd1f63f40686dd6f623f4da534f6f57725d7ad6df6ed6ddacfc36d13ab1a53536eb7b11f94d3db12dd57653ad5a9b6b9d9edca764b6e7d62ebcee1b755d94eb56a6da075734f6e4b3175e7f0db0cdbe74a3ecfd47db5f497e51d52da06d7bab18fbe65b5bebe66adb9f653f17973643b79eb5f54b206d1f1774df356e4bab9b3eeae679eb5eccb637b7ceb5f54b206d1f1bf5ab693d5cd9774fbeb99af196c4b67fb (by decide +kernel))
    (k 8 12 0x4d76e3f5b9b7a95b70ec66e47b17a6b35ed9fb1f9ebb0bba6ecf6e2fae7a537018b773dd67eca6e53b01b49eba754b689b6aedb764b6b7d86dac6d1bb25d9ec5db62d8ded9fb29f80cd5d49ca59136bdd86cb1b9ee977d8b649b5eedb6aaeb76e1b2c7653536e23b29a7b625b70eb6f4bf5dee23b17a5353ede7b13b4dcc9d70cd59cfab1b6bd90ee6bb11d9eda2628e97658dca680c5dd62db5769bef5a9babda6b747d9ad29a4b74dd86dc4769b4a69ed8decbfb77f88eca68bd4fb79ec4ed3733f4fbaf3b8bcd7b21dc476cfea19ebab7baaed37df372584b67fb (by decide +kernel)))))))
    (s 63 (s 18 (k 6 11 0x6aecd6a4fb2e7acf3d79eb6eddf4f7db7b0db2eea966edcaee1badd963b0df9adb774bb70dd6ecd5b32db574bbab7b2eeac6d1b29ee03ab18a3eb3d79fbe692eca6d67af3f9edc062cdaf6e1bb25ae3ea5dacdc3766b6e9b (by decide +kernel))
    (s 27 (k 7 13 0x58eab74bbb3db62db3f4bbe51d58fca6b6d29d9eda36d63b018a3ee1d4dc59b5edbbf55b725b65eb9eb6ea36d7b3ef51babd9e774db6add6f6534f7d1ba63a3fee7d85db6f65374db7adb575af3cfdebaf39f33cf6336dbb8feb3e6beac6dcf70db94ebe7d072b680cddb (by decide +kernel))
    (s 33 (k 6 10 0x47eb3fdb723f57bab18cb6bfd67ce79ab67db79eb6e67ce9d73da96ddfae79736e1d77eb3ecafab794f3cecbf69ba93ab1d67ce7ba7eb9f68f6f3b6aed27e7bae7b8bdcf76236d7b (by decide +kernel))
    (k 8 11 0xdbd7afb3f5b73e6dafacf9e7719d6ecefb79ebeed9fa77d4fdb3f5af6bdd64db9edebadbd7cdbee5fec5fd13ad7b9beb3ede76f3d64e8469edbcf6536a7d58dbcf5136e7b70eaf6a9fa2769b7359df619b5eebe75e7536dabebdd73eca7eab73d9bb68dd2ceaf6de7f37d85cf9b92db9f5d339f54b73bd79fb56d8baf9b86d96747fed7d6be886cc775bd9efc3685ed36de76f5b8cecde6beab673dc97e53b6d8f7a8dd53dd36deb6bdd7debcea6db56d4baf3d6adbe686d9174b3a5db5ecddb0fdaf75f7af9a9b6d5f9eeadfd7b376de7b59f5eeac7e03386e533875032c662cf9b92dd375e7ae794b6f3d6adb6f58b3e6e1b6efd6bc3ff6be98edafa63d73dbbe79dbd6c3366db (by decide +kernel)))))
    (s 27 (s 195 (k 8 12 0x42f67b3cf57fedb99f4a6d27ab79abef3d52da26de7ad5f53edb670eaf6e7b496dcfae99e7436d6370dd58fb262ec5dd20c79f1ae9c6e2fa57f2cda36d8b759d94d25d70dc06e17acf94facfa7b6dbd79ea9edf3acfb94dc975c3f01b5beb57d6fae794b689b52ec975c367dd9ed0d9af6b1b3eea6e58eb5ee6bae1b62d90ee1baf3f67fb3f67b6f3d5ffb6e53cf3d67dca6dabb25d70dc06d6fad5f5bea96d1376dd9ecbda4bebdda6cd5b73ea3f6033cee1b6b1b86eac7d934f74bb6f3d1df9e7c6ba71b74e95fcb368db62d81ee4ba8df56cb1d70fa6e9acbdb7aeb56a6da4f59f4a7e03376d9facfd73fd1ed8baf9f8fdc0686dd375ebb11b73eca6e7b625b (by decide +kernel))
    (k 6 8 0xe1d67fbee8beaffd9f3cedd3af3a0faf5b6dda9f56fedb97ba8fa2fae1b67dbbed5ba9bd2bdaff59f57ed93b07b6dce7b53ec0664eb8662dd3766327f6477079636e7d79fc975cf3bed9f6d7b (by decide +kernel)))
    (k 7 11 0x8dd7aec2fe3f24ed4facfb5eea9fd9f4f6d7fab79e7aa7b7ceb3ee53759d94d25d70dc06d27ae7d5bdb57d4b226e6babdf7ded36dabed7db6c73d5edcf692dbef4c74666bea36d6f436d63735d58fb269ee976cdba41d2ec79b36ec8f49b6358e36f5d2bf966d1b6c5b (by decide +kernel)))))
    (s 159 (s 168 (k 8 13 0x107d95eadfdaf36fdeb6dbd7cdcbf5f76bfd8bfadea4ebd66bdbcee5faf9a6b3bee3faf5d85dc9759f6b1d74dac757b705d56ca7b73da9f5af36fdafad7d6ddba6df34bf5f767bd5ed77d9dc9fb56d1fd36ec1e58db3e6bdb9ee6baefb8beb9e5bd3ba274f759f4067ae9efd8b6d7b79deaee0fac9f73fbbf4bf6cbd77edcedcf4df5ebae79df64bb77e97eeef717d94d23a9f6e7d4ddbe760b3ce89dac74f7f1fd34d9f7d9faadb6aec36e0bb1f9cf4175eb68db6bde96d97acf9e73d75f33ce6ddb8759f3ce77dc1f63f4efd3739ee0bab1fa4cb1d79fc167adcf7563ecf9cf71f9af79fb (by decide +kernel))
    (s 63 (k 6 10 0x42f59f1ef54b226e23b25d73dd1fd4faefa176d7d8fdac6e4bb3591f33f64b2b6edb43662db9f69baf5b7dccfd77ddb7563b4dad3673fa6ec2e58c81b58eb5fd1f6f3b9edbe75b7eadd73dbee79d29bb3ecee92d01b (by decide +kernel))
    (k 8 11 0x10bd67d05d53fcf6dcfab79f3af399f729b3deb2f5276a799f406d6fa7bf49cb7d74cb7d95da96d136bdd5eeb5f69b6e1b47eb5f54f68db46e9f682c8dd36d25b73ec36ce36d7d53fc374bfeefd37dcaed6f6b1b79ed57e6ba8fb67ec9656ddb689eb5e6be9ced1f3cfe7b70d98b6a7d67d05d53fbbf5af33ee7b6a7d67c8394fadbb94dbbf5af2ff5276a799f406ddfaa5f49ca7d5bda26d7ba8fd70da366dec075af6cf8e36a7d5bdac6d9fb2595bf6d9dfa5df79ea3ee7b70d98b643b56ec9759ff25da3dbd7617701adb755d92cddba3ecd7e1b6a7d52ea26dcfb0b9afb1fb58daf765374db53ea0fe933bf623ec998b6c5d67c71d53db6ee7b625b (by decide +kernel))))
    (s 63 (s 18 (k 7 12 0x49751be8fd58e9967adc4765341667eca632eac6e4b65db94ed5fd4f236e9b74dd94ec16d5b6cfd58d29a6bef9d70c9ba4b6b1d94d05b5edb6f567eefd6dfa96ddfacfb46ebbf6176e791f705d6bfb3fd4b206dcfab9b9edbd75f336fd7fad79e76d7d92cb1f9eec7edcf70db41eadfd4b2b75276ddb (by decide +kernel))
    (s 24 (k 6 10 0x22faf3963ae7b73ebe6d9fa5df58f92f5afe8db25eb3fd4b6e1d2cfa4ed1f669d4fec375636b1d80cbdb3ed97769bac9b6bd996d93ad7913ab1a533cee03356dcfac9f52cb9b (by decide +kernel))
    (s 33 (k 6 10 0xe7d8bca5d79dbe62eeac7d1b33f54b659d49da3ede7ac9a03ae1b80eb5ec97a9f94b681b34ea7f4d3e9fd2ed9df5cf2c6d7b1f6cbbab1f64cd7b32d917513e33aa3ee7d9ddbef56f659d44cf9b6adbbf5afac99cf6b9b (by decide +kernel))
    (k 8 14 0x19faf5d9ad0bb6dec2fde7aef99f705d10fab76236c989b73db52ea26dcfadbf94d8a747f0ef60fe51b0eea2622dc1f5b7b2bf7cdb3e20dac6e1bab1f34d3dd2ed9a751b6c5b9deb876b3729a036b7d6dccf9f3aa79df36fd076efd80db9f59feadb7aeb9fd936bfd8bfa9e5bcefd73dbcedcfb37f95d17f58ec7e67d05b6bdc2f59f2975933cf617f0bd79fbbe67d846e7b6899cfaf3f6bd55d20f94f48b416de7b0db39db275af206de7ad5b58db274e7e8f91bec5b6debee79cadd64ce7b94dbcf5c3b59b67eca6e03619b36d967617e7dd79fbbe67dc1768facfb6ee9c7cb342ee0ba71d85dd46e23adbd64dcf6c9b6f9d39fb565bfc2f5e7ea5b44da0f5bbaf9f79cdbb94db6f56facf9e76dbd67c9fb64c7dd46cf3d8bc5db6bdac6db7b0dd58f9a634ea36d9fb3df2ed9ced27a8fb64e97632db16d7fad79e7eefa03637b (by decide +kernel)))))
    (s 171 (s 18 (k 6 11 0x93d85ccfd8fec2e5bda4e44dbbf633b25aa7b35ba3d9f769b2f685db275af47ed6368dd9afdb7e1b316e4bb01ba6ed575bb729b85eadfd13ef3d73c93b77eadfdcf36e53db6f623ec998b6d7d79fcd76233bed9f73db (by decide +kernel))
    (s 33 (k 6 11 0x3a75f73be5fec5fd4f2de79daff59f29f4d377dd8bf9de52d88ee0fae79e7acfb9ddbef5e732f56f4f760333eddf65fb79ec1e77ce7a276e7d4ddcbf67b2c7dc3ac5b8fd019cfaef99f6d7b (by decide +kernel))
    (s 3 (k 7 9 0xb7d85d05d67da3754fe4dd77fb3ee7b713d73fcbf5e7ea7b7cebce67dca6db7ab7f41d3dd53fb3e79db5e44dbbf5b7ea7d79d9df5b7ecf93f6dbda6fcf664ddb765fecfa8ff1f9af6b1b64ea3e70ebcf51f236edb6d7d67d2595b6cfd77f9cf5e773db86cc5b67ecf75af6f3f77d01b (by decide +kernel))
    (s 36 (k 6 10 0x217b3d9f3acfd6ad9efde7a93b79ea0e52da26e17ae18dbf0d97b1c756f4d75df73db58dc3745be5d8d3aadf86cefd9edcd6d8b6e7d89ebcee536bdd6ad01b (by decide +kernel))
    (k 8 13 0x163b35d62da275afab1b62d1fb58eb165bfb3e85dbef5cf3be79d3db79ecef62739ee536d7d79fbbe80db6f59f33f447f3bb77e97edcfb13b73ea6ed9fb1fa9bb3db80cd7b85ea9f67b729ab3b29a0361dd2cfa0e52fadf5ab689b2febe667c41f46eb8683d9c753fe6f9b76b1b86eb3f5df4d6cbb27f5afeb788f236d8b673b5beb6e67cefd41dc0677eb3fd5b6e7d64dbbf59f2fe9beceee273d761b17ede7723d9eebced9fb05b6bd9b6c336b7d67d4dd85dcf667eca6ddfaf397fa93b6aea9ed9f406e03aa7d79db3f5b727ee7bac9b98ec8e83ccf9af6b1b9aedb63efb9f61b701d6eda26dafa9f99323e5bea3f51b76db67ec9656da3f67b70d98b637b23ebbe62c7df6bc65f9dea97ddfa5fb4dccfd4fcd7b47db875f7ab7b6bea26de7b29b80cd5b44ea9e31ea4ed73631b (by decide +kernel))))))
    (s 195 (k 8 13 0x65eade3deb5edafaefd67db16e8faefd8fdc2e8fec2e62da7f4cbe7b99f64db3deac7603046ce7ab19e7a7bb46c4db53dca759fef3db8eb5ed932c6ddfaf399f316d9facfd79dc06cd76cbd79eafede7acfb53eb9ed2773dd6aedb6cfbee7d86dc075bb689b32e9ee4fec6751b69fd5bcefd67d8bed8b70bd67ccbd65eb3ec5f6b1b6beaff5af406dafab798b66bb6deba66deb3e77dab75cf67bd79da9ed6fadbd94dbcf5636cbd67d01b67eb6e62da4edafa7df73ec36e03addb44d81ed27b0b9dfacfb53eb5f5dfecfb9edb6f6536a5d49ca7d5bda26e17aeff79cefd4fdb265becf7daf6b1b67eb5e79fbbe80dbbf51becfd6bcadb2eea3e9edc3662d90ed9fadb927b0196fa9f9e7a8fb62dcaed03a9f98bb0df58d996cd7acff49ccfd58daf6d13b0bf65eb5e58db6f58b6e9b6deba66debbed5bae7b39ebced4f625b (by decide +kernel))
    (k 6 10 0x6beb875cfa8db5ffbcf56f693b5fea97d272de44db6f56f4f76b751e8fcd7b58da0f4d3edbd6acb9b4dcf5d73cf3f6bda9ee57ae1f7cfd7f5b73ced4ba69d6bd25b6ecefb67dbbf5af5b646fb8759ff2595b6efd2efbcf51f73db86cc5b (by decide +kernel)))))))
    (s 156 (s 159 (k 7 11 0x107d6dfb5f5b7ef5b74d23d7acd7f7ddd1f53fb1fb4eec97e536f9f4fecefdaf3d6d63ad7f7ddb9ed8bae9a6febff73cb1d36eac7dcf68dd44fa869efb17e236f59af75bd89ccfb79dc7f6a7b3db88fcd6adeb3fd4fae7f9edc76d6fae79cfab7a8770bb85ed2fd6fee79e76efb (by decide +kernel))
    (s 63 (k 7 10 0xcfd83eb6edd341f5b7ed79eb747d7ddaff62fef5da6fb5ed9f3cee53acfa53acf9f7166df7af59af707d7dcf9abfecf993659d38cb98ef27ed9fb13f4fecdede76e7b5fec2f5976a7d99fcc761771f9cf6c5d85d1f9b7737da5ce7f65c81d11d9f75032f6d9f6efb (by decide +kernel))
    (k 8 11 0xbfd79fb6e58ea87e233d68fcd7b4fedfe4fed7ee3f39ee03a93f40eadfd4f6abd49cb7d95ca790368d913737d62dbbedc3ae7f7cfb9f44720754f701d5edbbed7ba8df47cefd47c6b94f24ede76cfb67eb6e8feb6fdeb6e99afafbb6beb3e79daff59f35f63f6e7b67eb9f54ff1dd8bccfb9edc0688ec7ed8baf9f5bea26e176efb1bda7f60fedbf6deb5e7adb6f5d36bfd6bcfbb5bec5fdaf33e79dc2f667b45b6bc8ff58ea4e4fda7f57f749d86cabd7cdc7ee27a8df7cfb3edcf71dda6ea36d13e9dd49ea3644dadf58b6f9b73eb76db7b07ba5eb9fd9708e53d1fd8bc8ff3cfa065edb3eddf667b (by decide +kernel))))
    (s 63 (s 18 (k 7 9 0x37759fecfd83fb6edb7adbd6bdbd6db7ab1d4fcd7b74dbee5fec5fdebad7b67cf3b35ea974ef73dda4fbcee0fb25d67db5edb7b07993707d9ed5199ff0b927afba5371db73dc2f69bef5f52ed366edbe75f3b59b79ec2ea6dc96d3fadbf85faf759f6c5a6b6efb (by decide +kernel))
    (s 42 (k 6 9 0x67ec1f5b76dbd6dec5fdaf6f5b6deb5fdd36fb97fb17f67d3fd94ecffdeb6d7b79dbe764b567e23b31f9ed25aa76bdd9adbbedf3af9d7dc59b83eb3e67e906d1f35edf3b3f9dfb1399f6f3b3dec7fcfbab1b85ccf93f70bd8eeca6d936e7b (by decide +kernel))
    (s 12 (k 7 12 0x6eeb3fe0fadbb8beb5fdeb6dbd8feb6fdaf6e9b7dcb7d5fd17f67cb7d7afb5ede7707d6bec4edafb13f9afb3f66f7259636d7d36fb6e9ffa9e82eb3ee7b6b7d70cd7f64cdb9f7b1db94dd0f60bad7b8fdcdf63f42edcf6f9da1ec96eb3f31d85ec96e23b3dba9dc7f64bb0bb2fec969edd36e7bacff5eec2ee6b6efb (by decide +kernel))
    (k 8 14 0x36f5af37759fedb9f36d7d74dbee5feb3e7aeb5ede7707d4eea262cdbcebcecffe3f23756333edaf6a7dafccf9936e7b92ec975f3f3dd88dd4ee17b3dd79fc2e92dd36ddf6cfd6dcdbd6bcf5b6deba6df72ff59f3d75af6f3b65eb175b76bdd67dbbed4ba77f20ebcee0fa89d67db5ee0fac9b67ecf7e17a89b7deca6e3b6e7b1cea865cce7d70fb5667eaf6cb367df4ac8fd28fa36d3fa4dd52d9c6e7bb29963206ca3a5994ba65b46e936d13601b4fec1e8bceff6dfbcf57f6bdd77cf399f71fd50cdbd7adb5ecefacfd83cd7b1debcee0fac9b79ebee8edb9ed3b637b (by decide +kernel)))))
    (s 159 (s 168 (k 7 11 0x41f5b7af5b6debe6df738756fe6bd7afb5ede76f9d5bec2eddf6b1d49ccf93fe69d4acc9b79d1fd53ccf9af6e7b77edcfd7bef3d8efc8e8eed7ee936e9d77ccbb74ebbe6debe6e3f705d94cd7d6dd17b85cf5b8eeb2634fb2752b71ddbbda6e3de96f5136cf9af6e7bd2db6f60f35f5b7ef5b6debe6df72ff59f1af5ebed7b79dbe7603b0bb77dba74f73ce53eb26e3facf94f35edcf769b (by decide +kernel))
    (s 78 (k 6 10 0xf3d5ffb2e6dcf5d8fcd7b5fea57d5751f54f47e6bdb9eddfaefd7cdb3edcfaf5d8fcd7b5eebcea3eb5fc67767b79e97eddfae7d79dc96d7bab194371fd5ffb6e77eb3edf37a5b79eaffd9736e4aea7f5576e7b79ec975f36cfb94ec97dcfef59af769b (by decide +kernel))
    (s 18 (k 8 12 0x4fec7f617226d3faefd85cb7b62dc2f69bb1fb58daff59736e73c93baaed66b8c659cfb6db35ea37d1f2f6d9f6efd6beb9ed4f69fd6bec0685c89b94ea4ede7adb9ebad7b77cc5b79eadfe0fb47f8fce7ba3ec7e6bdac6d13ae7f77eaded27a8da3ba89b7cdb3eddfad7d73da9ef4b71ddb6ed87e4b70dd6ed1daab71dd44fc7f563725d94dd36e9bb61fbced87e3bb6db5bdc2f5cf286e8faa7da6dd9ee7b799ba3ebd7617701adbf25d6edc3644ec2f63f2c6d7bb29ba6dc17507adba9b773d73d35b5eeca6e7b769b (by decide +kernel))
    (k 8 11 0x4fec7f617226e3fad7f37eb9ed636f3d6bcdb96faefb62dbcf57febfd73da4ede7ae7a6baefb67dbbf5afae7b53da7f603b0b9136b7d73c6bd8fcd7b58dbcf5b72df5ebed7b5bebbed8b6bfd85eb9ed276efd73ca7b79ec975df6b7d73cf9b67de96d3fb01d85c89b79eb6e5bebd7daf6b7d77db16de7ab7fa4ebd68fcd7b73cb1b79eaffe53b0b9cf693b49eb9fddf29edf3b5bd89cf3b77ccfbccda7f603b0b9136efd6dc9fd6bdc7f657eb7b62dadf5cf3d74d7f1f9af6b1b5feb9e49dbe7627af3b9aebbed9f6e7d5eebbed4f769b (by decide +kernel)))))
    (s 51 (s 78 (k 6 7 0x85eb6fddfecbd35ea7fd576e7b47ebbe8fcd7b79eb9e73e9afe3f27ed7f713d47eaf7e6bf0bd9ad25b77dcc7623ebd9f36cfb (by decide +kernel))
    (s 168 (k 7 12 0xefd49cb1d50dd27e2facf99faefb5edba75df32eddfaf9a3f729d49ea9e8bdc2e7adc7f527ea5d47ea26d63669d55cd799f6e7b37ea3e49eb9fd3f6c5d53cbfb62ea9e85cefb7cec1685ce7a3f6f3d5eebbed1fb1dd44db9ed9f763b9eec07617226dcfab79276f3d53db6f5af3a757b39ed63735d98d3d99f735da4fca75eb6f9d8fdb16ed3701d85c89f73eade49da7f5b7ea5d44ce7b8feb5ed63749dadea4e7adc7e62da275e7ea7b9eeaf766b73199f775b (by decide +kernel))
    (s 18 (k 6 8 0x4fec0756fb0bb44daaf53f3bf6632ded8b747d85ce7d8fdac6dcfab7927689d79fbbe53dcd75e7f31d9eecd6ddf735d34ecc6df36cfb (by decide +kernel))
    (s 6 (k 5 7 0x39f63fe8f967adbf4fda2756fac5b53cbfb80ea27d4f2df58b6efb89ebcfe17b35f77dc4f5f36cfb (by decide +kernel))
    (k 8 13 0x14facfa7be93d53d29b2ce9c680dd7f5afb1fb67cb1b4ae9c650cc5b67eb5759f56eca739f5032366bda5644db9f6bff4f98baa797f6c5d53d0b9df6e7d6dd1fb28ea37c9ba89b67de1ed97b01f8fd2bf8bec07e1747e9bdc7f58bb0bb98da876abecfd8fd4db94dc7f5cfabfb67cefa7b799b6bec0644fa4e79ea9eebfad7d8fdac6dafaef98b651d46fa2667ddd6d4facfa7bf1fd46eb3ed136f9d6bebd6de72c6ddfb49f7ad05d8fdb16d1bb1d9ab406d9fb3df8fea3759f689b7cebd679cb1ba4ebd66dec7ed8b6cbd7ad01bc3db3f513f0bd73ec7ed636f5d82ec7ed8b72bd80dc5f5afee79df3bf56f33ee7b775b67ecf7e032375136e7d79cb1b7ced27deb41763f6c5bb4d9e6d97a8ff67fbbf59faf3b53da3f52b316dafa5df47fac6dcfacf92770dd32eb76d6fa6389b6efd40f9f6d13649b (by decide +kernel))))))
    (s 171 (s 78 (k 5 7 0x23fadbf77fbcf57f6f3d64c9f9cf723d50ed1edcfa6bb53d1f9af725d56cd79e739f5f36cfb (by decide +kernel))
    (s 18 (k 6 9 0x42f603227dcfb0ba3f24ede7b07d4ffb6edebad7b9eebbed8b6dbd83fade47ea7e73dc7f5af6b1b79eaff5cf6ef94f6f3d5bec9677da4f4d7a5f91b6899f36cfb (by decide +kernel))
    (s 3 (s 36 (k 6 9 0x1afb01913eabd4aea7ed3faef96f6c5b4fea7f51f51ee1747e58daff57fb29dafdb9ed276e7d5febced7baefb53db9f527ee7d77c8fb73ebce80ebbed136cfb (by decide +kernel))
    (s 27 (k 7 10 0x113b0bd80c93b6deadf5df6d798b6e7d8feb5ed636e7d5bca7b58ebe7d1fa899df6c5d6bd5b9e76cfb73ea7fd8baf3d94da7f6036bfb62ec0662ec2eddf69fd5bcdba3f69fd7cfc075af3bedafb5b9e76cfb06db9f54feefd79ccfb9efb5f59fe89b7ded1fe1747e58dd1f5afecf9df316ddfaf39c3406cf3689d94ec0649db9f56f29edb7ae7a3fad7b58dbcf5afedb957aefb62db9f603ad79df6f399f601b (by decide +kernel))
    (k 7 13 0x203a89f73eca7e0324ede7adb96faefb8feb5ed8b6b7d4feb9ee8fb1f9af6b1b79eb9e77ca7b83eb9e7cfc075af3bedafb5b9e76cfb77eddfd8be93d58fbbf54f6efd79ccfb9edc5f5cf4a6ddfa9ff6bd1fb77eadfdb733e85dbcf5df406ddfab19dfaa7b9efc5f5cf4a6d7faefa036efd85da7f56f47edcfaef9e733ec1b6b1d77ea9ee7bed7d5feb9ee536bfd77d01b77ec2ed5bad7a3f6f9d77cf399f66db62eac75dfaa7b6bebbfde733ee7b6f9d8fdbbf56fedb99f42eddfaf39c3406cf365bb (by decide +kernel))))
    (k 6 8 0x407617227d6fa9fd73dd3f63f35ed6369fd6dfbcf5af69fd5bcefb62dc5f60f27f617b5fb73da4edcfaf39df29ee0fae79e74d75df6cfb (by decide +kernel)))))
    (k 7 11 0x11fd85d0bd8fcb1b6dec7fd8b6abd5bc6bb73eca76032fed276e7d5eebbed4f6dbd73d47d9bcf3b92ecd677db3ee3fa89f85ec7e58dadf4d7f0b9b7b1fb62db9f58bb0197f693b77ebbf5cf6a7b6debe75cf6bdd46fa3e44cefb11ed6e89cf3b67d81ed57b1fd85c89b55ea7e5bcc5b85eb5f63f6b1b5fec7f5cf693b31ea4e77eaded4f725d73ce7d5bd3b9e76c5d49f9f751b6899f36cfb12db2f5b73cf57f707d77cf399f6f5d8fcd7b77ea07d4fe6f9dfb439f727edcf69db (by decide +kernel)))))))))))
    (s 159 (s 84 (s 119 (k 7 12 0x11dd58fbcf617acfb52db3f627f1fa23f2bd79d05b92eb6fe57af3b8edb3f5f733f5e76cfd44ea4e5bdc2ee6f673b58ebcfd974df657f1df6bec7766fe87b95fbcee97a4bd50d37b85db3ed1f737d65fb8752fab7a0b71fd6df9c764b4aee7bb39f44eadee1771db2cdb87617b1db80d9af5b732e41dc4763ff15d88fbeee2735ed0fad798beb7d85db9f63bf01b79daaecbfb05a03af38e3a5da23476d4b6b9b (by decide +kernel))
    (s 121 (k 8 15 0x5beb6f61bb1daa327f51f157e57a97b19d9b752f0fe92db5ed07b0d96f72dd73d0df86ea1696fc4692db5fe0bb259afb0db5bdd1edb7ab79ebb679ebb51b38fa0e95eadee4b35ee536b1b94ea975136bff5feadee1772dd42f9af56f747d46ea26d7feb39cf72dd43e9fed3fb2df3fce1b97ec97deb216b6ed2fe271fed13236e3bab7acbaf5a4b6b1b6bdc06e0fa9ff88eaaecd3f2dd47ec1fc67a6db43db26ea3b39d96fc4619dc1f4db496d636d7f62d9cf61b4bf61beb3b6dc67d43c93d42c87f95fa3edab725d6dc8bd80fa3f56736e96ed6ee4b72fb96ed2e89db5763bb11b8eea86e23b1d9abb47b96dcaedaf6cfb (by decide +kernel))
    (k 8 12 0x13bd94ec7ed93ab18dff3bf8bdce765f2e7597723b6eeab6a1fce685db5769bf3dd4fcada8770bf82db9f5c3ae7a9bb2d91baabb6ddc1edd36c9d5bd43d4bfcb7e53f07b64ec5edb7f29d94eb6fe0f6d7b64eac694fca75aff17b64eca7d7347ed93b29f49ec068bdb2ed67a3fd64fdb6e3fa93a87773f94ed0e4bdc8eccbb31d82d29b5cd0bb73dbd6e63b478cfa9f957f2dd6ed29b4bdb6fd57a73f43c4ff4fcdbd43fca680c89b3beb27d3f2c6d73b2993f32680ea4e65da7f65fb01b55d9fedcf68dd44fb9fd7f715d88c87f6deca6cffe87da8d33d43f9fe19dac6e47a8fd88db2751b2c694dbd6eb7b2df58fb86daf6fbb (by decide +kernel))))
    (s 66 (s 121 (s 156 (k 7 12 0x35f64bab1f80c81b5cd11db6d239ebeefd7dd3df9eebbfe17713a17b17b96dc969bdc5f62733f627f4db85ecb6dab68dd6beadee6bb17d95d59b80dcaf59f6c5a1b75bd97c5bf88cbfd5bd07b92ecb64aeadedc367fd39eb3ee1babff67c6db6add6f60ff2df8becf6db7729b (by decide +kernel))
    (s 165 (k 6 11 0x107d8bcd7f67ec97563707d80da06d731ff5df2de9eec5f6b76c5b9eecae67dcb766bf01b77ecb7e17737b67ec069afb3f627b0bb96db56d1bb59d6bfcf65bdc0662d0db85eacfd7f42f5ab6bfd70da0e62cb3d5bd179b7729b (by decide +kernel))
    (k 8 13 0x1f7b47d89d5bf6dc87d89cefd6bdcaed9f75bd7dcd5d6ddac6dcfb379abb2bb5feb5e7ddc06e5bae1f6bfc3757f753d94d0d96f70bd5ffa97e17ab7b44dc2f4d7b0b91b6dba0faef96f693b91ecafe8ff2df77cfbd95c8ff46dbbf5b76efd1deb5f4d764fb86e9afdafeefa576b7b58db6f60ff33d91fccf6236d7b5fea37593ed7b47dcb76a7717dadf97751b4cedaff37b6deca6e1b316cd7ab3967adbb9becafe2740751fe8391b6d5b91ecdf593711aa3b2bd3dcdba4b68b91b72bd5bdb5ed1fb2bfa9d379df6cfbc9db5f563a81b92eab658ec16e57b21a4b3bee57acff5fcc5d46fb27657eb1b6bda3ed9fb2bd89ccff9eda3f563681b9bdb9f6032e6d9fb13f89edb7e03735f67ec4fe5b6d5b46eade9aeb5fdab33eea7b33a6be83d9afd66e036c5a1b781b (by decide +kernel))))
    (s 119 (k 6 11 0x36f57baad8d3ee7a57af9b8ada9f5b7e8d9afeada0332f627ad7b8fec2fe03753b40db2f51f6f9d7dc73d67fade41fcb759feadb80d0bb9bdb5f5b7eb9b (by decide +kernel))
    (k 8 12 0x129d40fcaf603207d4b6cff6bd05d62ea1e40eb77687b2db4bdca6e0f6cfd64fa075af717b6ddca755baa7f95fc4e70db3fe57acff8fcc5d8fd2dd94dc1edb76f9b6aec17e27ed7f6bec5fdabedbb74d9ff507e7dd4bfca7d3f6dbf80ea7e70fafee67b23f6dd059abab1f96ec06dc36d7b7ddcd754fa6ba03e8db44ea6ee0fb01f8becbe80fd0ed0fb3bd9adcef68747ecff701d36fc7fd376cbb4de9ffe0baa7f44c4ff82ea8762f7078ff6d7b59ec7fd63a93a0f69fb6ddcbf4afebff94ec36a1ce191b2c6dafaa5d4dda26d1ba93b9de9cf52b3266ddb274a7aadb43fb2ee2bb11a0b2866bd9fedf773dd3ffca7673f29d9eda367add7f623b33b9bfadf567adbb94da7ee0baadbaaeb2fe43b81babfb2f56f50ee7bb65f94fcb7e53af5b9cdc06e176e7b (by decide +kernel))))
    (s 75 (s 121 (k 7 12 0x70eb6fd6f41fd13a8df70cbfb34ea6fddf1b75436818d7b338cff25d55e9b7ebf6e1a5b68db6bfa3762f4a760f6ef9b7707d74ecdee5320f5036e7d86daded63689d59f9af57be939c3f2fd77dafee47b3591bab19dfa89b3fce7b91ea37deb6d7b89ecee95cb7b80db5f657f139cfad7fadec97e473d76576d7f89d5fb46dc3764b35fe4757f6b7f13b9adade47ec4e9eec47ccb4474cb16ee6fed7d47dcaeddf6cfb (by decide +kernel))
    (k 8 14 0x55eb275ebedbb65ecbf53f377e87b2db94fc57557ee9b62ecb76536f9b6ddc1ee87b01f4dd35d9aeccecfff07b99ea6eacec77e53437653a93fa5da6e7cdd0ee3f715d7ceca6debb07a2f6dbb5bed0e7cc8dd35fcee44ea6ed37acbb80dc8edcf711d73eae74e7acfb99dc76e3ff2fd7cecdfe23eabd9eeddfe23f25a6f71db67dcaeea7b1df8af9cf59fa7fd38f9f7d13457d8b166e23ad7b55dcaedb772fd5cc939afb53b82e9f763f2b6e6bb2fd82dc176236d7b55dc4eddf667d4fcabf33ea0e49e9f7d3f729b6dfa4f603387d7f6abd6dfbbed27b51d49cb193f6a1d43fa4fd5b751d91e926d7bb51f70d3bb80db9ed57af58efaabf3ee9dfe036b19c3689d70ea3662dca75636dbb99e9ffe5fb23a036d5d50eca6e47b0db58db9edaf6fbb (by decide +kernel)))
    (s 57 (s 156 (s 119 (k 6 10 0x8fec4f617711d8ece7d5bd0bb38da4f56fb0bb79daaf5032e6de7b25fb0db175b7eb7d44d3df96ec56e3b33f63370bb55eb5e7cea9fd07abdb67dc4eea76e7d7dfcf76574968ecf3b5eeb2fe97b1fd7cfd66d9f6e9db8fcaf63f476acdadee17737b (by decide +kernel))
    (k 8 11 0x5bec1fdb7edbd74dcb7653edbf89d1fd5bcdbf85dbd6cffb1ff9ae9ffe0ff1fa77715d6eecee94dc5e6bedcfea3f3ba3f6dbb36eb5e8fea6fdeb71fd6ddc8ee9fb37a53b3793f14ed93a7fb94ebd7e5b52680dc2edcf729db1fb6fd7f47f50fe9fa0314fe3fa67f58ea374d769fb55dd274efadb93f6c98ff6e7b80ec8f66b729d6dfbd6e53b23a8fee7b6bdbeecffa9bf73faf643eac650db9f4afa6dd3fdb5ed9f0fee53acfd41db875ab1ffd7f6f5d80fac62bfa5747ff29d50d9fee27acfb6bda06e0fb29d5fdaff5d3707d73dd6f59f2af67bf53a5bb29b88d9ff59f39ee53b2ba53b23b7adb5ecd772dd7decb683fca6d43aa1d20fc4ee4b72dd6bec4e92dc8ee8f6f3b (by decide +kernel)))
    (s 138 (k 8 13 0x44759fed7a23ad7f8bfb17503ab7b83db6edebe83da4d47f82fc4fdafed5d6bfc5fd3bb19a5b41edb76e9b6deafe88eb6fdaf6fbb9aec7e3ffa6e6bedfe6bedcfe7754ea8fc7ee77b53a6b1ffd6f41edb7689d4dfb6e91daff53f4f699fcdf6675463fda6e7dd9ff5f7ec9f74ebefd3f70bb73dc775cff1dd67db3f4d3f05f5beb3f56f52edf3713b73ebeee9bb119af47fe0f447623af9b5cec47e3b72bb6ddd4f65bef9a23acff52dadf68f6b9d9bd2bb55e9c7d6fb43b9beadfe9b743db3eade9edcdfd6fb37f33dd0f6cff37f41dc46e3b6ada176efb (by decide +kernel))
    (s 165 (s 63 (k 7 11 0x227acff52ec1fdb76dbd6bcf5b89eb5fe0fadbb74dc0760f41f5afb53aa3f1fb6ddc7f6176e7b65ecaf63f36ed5bb0bb77daff5af3275af39edf76efd80ed87d7f53e9bd17b92eaff6b7eb1dadfc96e3b316dcfa93a03707b9bec87e533eed9fae9d5bda875af713b5fec1f56f6b1d7ad29d50db5ee576f3b (by decide +kernel))
    (s 168 (k 7 11 0x6dec1e8beb6fe173d6e3fb07f6dfbe6dafae1d5fdbeee0fb1f9372f753f3a75af71ff6ddb575d342ee53b01d8fdbeedafb259f348edcf713d89ec16e3faf9b56eba7e8742eddf729d67eafeaddc376531afd6ff1dd9beb16d7f713d67d9a6dcfaabb46ec1f51366bf58ed1fd43729d46f9afd9f3d6daf6f3b (by decide +kernel))
    (s 78 (k 6 10 0xcfd6dcf5f6debe6db7abf9af3eee4ba6bf70ea86deb35fd8babfb67cf3b65eaff52b6dbd79cfb9af6f3d85cabb73dc47557af3b46fc7f5cf6cfd8fcf9b79eb3fe176efb (by decide +kernel))
    (k 8 14 0x79ea37d3f27f5cf6efd6bfc1f5dfaf3b6ad01b3beade5bebcfddf70bb44dbcf56feabd80fbce4fce7b79ea875cf51ee27afb9c3b0dd94cb7b79d9aee3f35ed636e1d5ffbcfe0fadbba3eadf4d3ef58d76f3f6bdadf623b1fa5bb1f8d36779576efb62dadf66fb299ab3cfd7f723d94fc0685ce7b49d9c7617ee7f77ca7b88ec2fdebf0bd73dd4f627f0b9df683d91fc4e79db3ede7a9ff24ed9fe7741f64b6e7b6deb9f63b71dd5bed0eddf35ed4bb3bd92c8db73fb5680dc075e721fddf47756f70bb44dbcf5b747e73ec2ed276f3d5bfd1f61740763f6e7b2fed1fdebae7a3f6d7b58dba757fef3f4fec1fdb768dd34cf58d7ef3f6bdadf66fe69d3bcabb77db16d97b0b9cfeef94f70bd88ec2fdeb70bd73dc2f64baaba276efb6aeca66bfc8fe273ced9f625b (by decide +kernel)))))
    (s 119 (k 7 11 0x15bd88fc1e6bec4edafacfb3eecb641fab673ebcee176add6bd1fb7ceb9f6175f6d736cfda6f9a751347e46fb9e88d9a7557ec5f95fddf63f705b82ecc7e3fb47a4b6f9bb0dccf5cfecf9cfafbb90ebefcffac5f80d1df95dbcede7b2bd52ea268edb2ee23af3d8fcf9b67dc4763bac5f49d55b49ee26d6f70bb9bdd1f67baf3b56d4dd9beadfe2371db74ec66e0f2af5cf33f66ff1df65db5f5b771fb85ebcfd9f23759fa69b55fb5ee27753b (by decide +kernel))
    (k 8 13 0x113d8fcddf67fb1756f41fdb7711d67fb5e83ed4fd7336edeb6b1d82fc4fdaff07d6ddba6d8bb1f9b7ee1d5fdb57647f37d88dbd66bdbeee03a9ba6bb33f83dc0763f707d3ded47e3f6dbb58eb27563f33f80d21b8fcfbb6bec9680fc0757ff33d6bdbeedafb1f93beb19b7723b35eace24eba67dda7fd9332f4e347768fed5b80dc2edcf66bd6dce9d89fb9ea3eb1680d07b5bd9ff5cff11d9beb86d8b67fd9beb86dab406d7f6add73cf5943227503f53d86c6bb41e97e34ea863fda0751369bd2bfbef4ff67bb9edb576a751ed63725d8ed07fadec3764b713bade9a688fd87d5bb1d8f7a7ffadfc16e6f70da576c5b99e9fe7de9aee8f39fdeb406daf723d6bec4ed9f6f3b (by decide +kernel))))))
    (s 138 (s 12 (k 8 13 0x67eb5e6eeca7e1732760fb29f6bdc5edb76cfd6dfbe6e0bb13f6bfaaf5aff17f4eec1edb76e9b43ecee6dfafe1fe9ffe53edbf6bdbeee63b37a0fb3da676fbf83eccf64770dd3efcde91c7fd4ed45f94d33b7dd9c6e3fadbf56e9ae53d47a6b48edf726edafb1fa472ded3bae1b59ea7fdebe7fd56c87d9bfa1f6734a6d3f6fbb85db9edcfb1ffb8ed57e23f37f8efcbe95dc775afe59d53ea1fd07707b4eea1f5af2aed734aedb76a5d67c8ff9bfae69cec77cb3747da5eaae5bdd0ea9faff46fe87d67fd56e6f683b67eab6e17693d55cdb9afae7b7dda4f59f2af57f33e41dab670eb5ee276efb (by decide +kernel))
    (k 8 12 0x1b7b37d88fb3fdaf4af59ff29d98f9ff56f206e0f681d64fc1f653ed7b8bdb6edeb6abd82fc4fdafe9dd6bfc5fe0f36edd3731d3fecee40db6fd7f4a75b7ed7b7ddc8f563a7df44ea1edf7707db9fcee6dfa1f5f7669d4fea4e3edc1f67bb33b43dbefe6b67fb70c81d91cb7b40ea7f6734a6debe7dd4fea1edf770bb73d96750714765b35ed97adba5fe87d4dcdbf7cdc175cf4af5f3705d96d13f97daaed1f586dcfb1fd55ecaedb76abd7cd13b8feb9fdf7745baaed5e8efcafd9feabd43fb5e73fbeed9fb4df43ed0e9cdaff6bff2bb65eccea7f8b7597e67f67ea0ed0f69ba3b70bb9bdb5f557e67d49e96e40e9bed57476daf36ed736efb (by decide +kernel)))
    (s 156 (s 121 (k 7 12 0x1abb0d9afb37f6beadfe1b73db49ec976c36f5d3ffa4e7aed46e7bb2da3b56ee6f70d98b711d6debd6dc3a7f9cf72dd9ed11f35ea37db73d6d8b711d7dec1e73dac6d03ae1f5ffc1f56f693b94dc4f52b3875ab39e3fdaffdcfab3b6aeca6a4d079cfef59af729d86cb7b80dbbf5673575cfb29b77ed4662ebe6e6f6bfb9beca65bdc2ee1bab39df4bf4ff356dababffb1ec4e9bda96e6fa83a23b2bf9bfbbed0f66dd35ce7903ac99eb7119af6cfb (by decide +kernel))
    (k 7 12 0xa7d8ffdb765bf29f83db6fd4fab7a53eb9dafecb694dc1edb7ef5b83eba6e3fb35a3fb43b94ec5e55eb5646f9ff6776f9db9d43b8fdb6ee93adbd36c81f35d29f7adc2ecdbb01f6deca7e6f3d6e476e7b40eca7db7ebfa6bad58f7b23a5b6dbd7adb5ee5bb0b903ac990fb5ff3fda1f51b743d70d4fd43c938f7711ba7ecee4fea1ee17729b70ed1fe1748ed73ab9d6ae99fd3f21ee1771fb73dbeed5bae19f7b139af6dbd5cdb3f65ff61b73ebefd97a67f4dd1dda1dc2ee6f6efb (by decide +kernel)))
    (s 155 (k 6 10 0x8becae89c7fd8fedaed273eee9fab3d43db9fe23acfb77d0bb58ecf7e6bb01b73ebefe574a6e57b3df94d83b6bebbeaddadf5276d7d89ccfb94ec76a7facf50f713a176f3b (by decide +kernel))
    (k 8 16 0x2ff60ff1fd73dc2f5cfeb9b6dec7f5cf6e7d59fbcee5367fd65fb9fe1b6cfd2fe9ae29cd791b711d7dfb8765bef3b4fdc8f693f1fd6ddc1e73dc7f59f497df374dd77d1ffa1eb9fddf47fec36b9b79ebee89ecae79fb3ee87b23f73fc06cffa8dda1db9fdf747edab6b1d6dec5e6dec8edcf6fba9fb179afb2bb79dca6dafb07d3ffc0763bf23b7dce7b73e9ffd7feb7a03ab1a6bb47a5b681d58fbd6daf6f3b86d8eedafad7da1db6fd1bad7fa1ccba03f23b8feae66dfc07597707b6deae677dc4e77eae75b7e9ff83dca75b7ed7b97ec7e73dbeef17773d24ed3ee0f3cfd7fecb9e7ad7b47dac75afee9f38ea1fe87edba3ff0b9cf6b1d34fd6f65fee7b6bfbcede7ad78a3f05dacdc4f58bf47d8fdbcf61772dbbefd1f657f13a3f586ddf6abb (by decide +kernel)))))))))
    (s 153 (s 75 (s 121 (k 7 12 0x97ec975c3ebfb6deade40ea7fed3b2bfafdbbe96e9b7ce3b6df47fa36e3b3d765b436e5f6d7b58dc3765feefa53b0da5fe9bd44f9fe31da17497e6bf47fa36e5fb2b9b7e81b6bdc5f6571cfd07a678d76d5d46f96757b69bb5fda9ed3fafbd31ed4ed3f4bee3bb5bf77db5fdcfaef96f65fd39c73d40d99f53f2f762f7379ab68dd97cbdd8edbbed3fad7b5fdc06e77a83f92ec666deb5fe5b6d7d77d61baddd8750748ee3ba65f77fa1fd0fa7f8474a762316ee6fe87d25fd5ea3db5ee576cfb (by decide +kernel))
    (k 8 12 0x4bf59f327debf13a47ae19aff07b6de9ff58b41e70fafee5faabd97ec8e80dcbf5636e1b6bdbeece7b3b953f53da8f9ffd5347ed53a77d8fc7fb83dcbf5b771fd46fcef54f71fd4fc6bb54eb2edb748ee0fb39d49d29d58dd3ed3fe87db3ec8e90d01b6aeca658dcbed0fa93d39dc7edf76b3d65ebeec5d67b8bd4fd4ffc5f63f6a7d67d9cecffb61a6bacfa3fa778ff6b193f66bd80e9dee2f6abb49eac658ed7ed3fed7dc5c65acff17a5f6a7d6bccfb94da9f63f27e52e9fed73713b73dc5f5afb39d8bfcaed036b991fab9a5fefbb8beaf7d27ea5d8eea068feae6d276e7ba7ec7750321ed5ba93f8ff9ced9f6cbb9cec5fd63b2bf8ed17f7cec76a9da06db76efb (by decide +kernel)))
    (s 63 (s 138 (k 7 13 0x193aa7f8bfb6fdaf3e66beb5f62fedbb74dc1f57f35e7ddc7f66bb1f99771fd1feaff68f673f6ad67ba4cd7d5bdb5f57ff5fa6b6fbba2ec0765f761d7dfca6d6fb49b5bebe6ebfb019abecfdb4d67a8ff5fa5f516ebfb6dfa6fd1f673729b9adc4ee27b37d4fcc99eb6dbdaffafe7ddc2edcf6f9d45eb9ee8beb99cfb3990fb4da734dee6fabfb85daff5f76cfd43ccfd83eb9e43dcd6e17abda6fabf99f71dd39fb9ed276cbbadea965eec9697ce7da9da06d0fa9ba8bad7b4eda0754b52fdf72e6db76efb (by decide +kernel))
    (s 84 (k 7 11 0x3775afb179b7ef5b6deb5e74dc7f60facbb39ea1e9bfd7f57f50ee17705d7ad29d80dc4ee3bb05913e73d6edc7f60f71fd8fea7fe93721a636fbb73dc1750fa8df97eac6e6fb0bb3dd4db5bec0757f6a5b5beb9e58ebefdaf665d28c9ff6bf9aed5b41ec77aadf95fcaf51f6bf99f6f3b8eeac7d4b38759fb1db53eb3e82db2f59f4dece76cbd65e9cf6176cfb47dc175736efb (by decide +kernel))
    (s 156 (s 66 (k 7 10 0x85eb87d9fedb9b7af5b74c7bd6dd13d8fccbb85ce7b5fea1f53fb13b73db5e7ddbe768fb37b2eecdfccb735d7cd25f7ac81b67eb2fd1f6b99df717da6fc5f5cf296e2fb2b9df41edb71af4af1af5036b7b58eadf69f41edaf707d94fc9677ecaed9f6f3b (by decide +kernel))
    (s 57 (k 6 10 0x1b7ae999fb07f85cf5b6bebeedf3afb9f3b1df7dfd7ee3bafbf5fdbd759f6f9d80cd78f7afb9b727ee3f6e7b6bed7fdf7b07f6bfd3ee2fb4df52d0797f6cf9e771dd46c81d67faf6d9fae1b65ea1f5cf36edf36efb (by decide +kernel))
    (k 8 13 0x227b0b943ee1f67fb6e6bebd6dd338757fed79f767dd85eb2e11db2f49773bf53eb6f5f7671d2be92e36db2ed0f6d7a6bb07f6eccfd56db5e89db9ed43a9f92736f5f371dd58da1f4bf2f6d0fabdf9bc65b49ea3edb7a65d65fb3e43da06d733bedafaa5a1bb29f86ebbe8edc5ea6dadf5f36d7d97d2bd5fdbbe83dbbf50fea59af33ede770bd49cdd99fedb9d333f60ff0b9eb66dd7cfa1fe6bb07b65fc2e5feb3e8feb2e3bcabb6eebd69bdc4edcf6bfd8fed4763b67dd5cd13b6dec1f4e33274db6cbb43db9edcfb479af6fbb7cec7647d35d65ea4edafadbb6be9c755ba65b1dfa1ed0368fa8b6cfd85fcded733bed9fabfa7bb1da236b1d3ee966d032f6e1bb29f88cd7f77cf5b35ecbf6b771dd7ddb9ede764fb (by decide +kernel))))
    (s 165 (s 66 (k 7 10 0x20fae199fedb9b7ad79eb6e9a3fa87d65db5f60344ee87b13a176e7b40eae667ec2edafb2faa7e81f5ccdbb43eb2eddf6bfd6debbee8facbd80db9edaf3eeddfb07d40c638d3a5f9cfa818e767bb5fda0f5b7b2bb67d9af4d7a81b5bdadf503b45f86d07b95eb3edaf6f3b (by decide +kernel))
    (s 57 (s 18 (k 6 8 0x67eb6e7cfb5f5eb6fb97fb17fadeb5ed7fb07b67cf3b4fe89f6bf71f997acfb73dcb762fe8f9734b769b56682ec2f64b747b9bdbcf5b7ecbaa76efb (by decide +kernel))
    (s 42 (k 6 9 0xddd67fb6e6bebd6dd33ee5fec5fdaf2df57f41ed9f3cedf7a9ff13e9eeafdc7e89eb2e67db9ed7facba8bb25da9db6ee17acb99f6efb (by decide +kernel))
    (s 12 (k 6 8 0xcfd6dcd7d7adba67dcb7d83eafed9f3d75af6f3b7dea7fc4faa7d3ddd7ed3fb07a3f713d65ccfb73db2f53fa9dd79db6ee17acb99f6efb (by decide +kernel))
    (s 21 (k 7 12 0x1bbacff6dcd7d7adba67dcb7d83ec5e5fdb3e86ec1fd9f35ede76bfd3df89f6bf67bd8fd9c751f33edcf6add43fb3f53f6cfd52db3f6032f6ddf6d7d83eb3fdb73e6dd33ee5bec1f57f6d799f3cecf7b5ff3dec7ed9f39ed0fa81fa9fbef59742e9bdae677d806dafb07d67fbe6dd33ee6bec1f657f1797f6cf9e7627daffc7e38ea3e67db9edf3ae190febd94b3becdb6bfd83ebd679ccfb7aebce6bdd7f63f33e73db9f54bee18b3abdb67ebe6ddf69db (by decide +kernel))
    (k 7 12 0xdbd6bebd6dd33ee64ed7fcf7b1fb67ce7b5fec5fdcf1af5af6bfd83dc1f59f6f3bb2ebe673d47f8bd45f79ec2e9bdae677dac76173d7d9fadb9f36fb993b5ff83ec7ed9f39eeb7a89f5fea96df333e8becdfe1b41ede76f9d85d37f5ccefb00db5f5d341f59fef9b7dd07d5ffb3e7aeb5ede76f3d7deb27de757ee3f33e73dcdf68b567e6faf3fa6dcdf5733e7617496e0b51eddf66db6bebd7e17b0799fef9b7dccfd6bcf3b89ebeeaffc7e67ce7b79e937513e8db7cd0b9df69db (by decide +kernel))))))
    (k 7 13 0x43eb3fdcf4af5af6cfd65eb9edaf196dcfacbf6bc81b73eae6d97ad7d77cd7d80ce7b89da7f56f4ef5af39edf76f5d6bfb5f4cb64bd6bc81b6acf3bc5dd1f5dfb2bb67f92f5af713f77eb9e65dbbf5afaf5f77d17b6ddb6f50fb3b9af39edf7707d67f97f57f6e7d95eb3edaf6f3b1ddb9f5af44fdcfacbba3ebeeddfacfa176efd5bcbf99fad7b79dcdedafae7f58eb267afb5fde768fb67ec4f5cf6abb (by decide +kernel))))
    (s 66 (k 8 17 0x39f5f7ef3dafccbd73dbd75e747f5cf681ba9db9f627ebfd95fa6e79db3f6176fb9cfaefa17ecbb92ec2fd7bab1a9b70bd92fb86d5ba93d5bd51f9ec59b82ddc755b446c23705d88c11f9efb275cfed79636b7d58cf3d52da26e23ac5bbedbef62f4975f3761b67e92fd373cfd973ee25ec5f59fe73b4dd0bb47ddb75eb42f64b6e7d77ccff52d05d88c11b9edbbf5af2c6d03711d64d01d73f976d63b0197b665b9bdb6f69badbd9adbcedf3436dcfae7d6bcfbb8cec3760356fd7fb37b8bdbcedab641d9eea06d4b39f5936b9b (by decide +kernel))
    (k 7 13 0x6eeb3fdb736f5af3d6dd335f5f76b7d44ea0e8bfc1e5fdbef503b5bb7dec1edaf6cf9e7713d50ecee9bec76df7f139e7b77b3dd5fb80ebcf603166daf2feec3b259f3f019af36f60f1ee4fdc7ee27acb99f6e7b7cecaf62f75bd7cd1db47cfbda7ecc692fc2ee17acff65dcded9fb079cfacbba9dbe75736efb (by decide +kernel)))))))
    (s 51 (s 84 (k 8 14 0x127ae1f6bea9f62fedbb7adb6f5af3a6cefaabd50c2fa3f69f9bba73f65fa3ee2fb53a3fa53f8bed6ee6f6b994be8fd94cb791b75fd8fd2fa0b356d136cfa47b079ebb05aa367dd47fa2ed6f2c6dcf707d91d23dafdac755716fcd76d7f6dea9f647f078abf23d46fbd7cd76d7b97da7e73ea37d4b227d4f3165fdc1f477f2fd83d5bb88ec1ea3d2bb67dbcedcfb17f70c8dd82dbcf64badbb8edb8759fb1db82c55b52ea3644fb169bd9cfe57ae7d85db3fd13b2bd67da97cbba73f49db2ed1f6dbd79d1df53ec16d736efb (by decide +kernel))
    (s 57 (s 138 (k 6 10 0x6debd7dd335f5f767dd7ded3fe7b5f6ce3eb3d92ea7ee27acfb85db3f57f386d27a8996f6e7b7ceb9e74eb9fdf7669d62fa269bfc9759f70bb92ec07dcfe9dd8efb3ed4bea5d73fb3e73ea27c73693b65dbe743fa9dfa9dae682ec7fe2f516db76efb (by decide +kernel))
    (s 156 (k 6 10 0x67eb6e74d07d85cf5b6bebeecf7b2ba6ff0797fecf9e76fbd85cd7dafdcdf60f3ef6bf6abda7da7ee6ba9df5fdc7764b3e646fade8fdd4f5ebef999f6e7b67eb9f51b68dd8edb775c370bd67faf6d0fa9d9cfb53b9bc89d4ec8dd62dd16df36efb (by decide +kernel))
    (k 8 12 0xdbd6deb5e7adba66bebeee57b37f83cbff67cf3b65ec2e6bed7edb7a77d55da77d272af5b72c6d3f6cbd6aebefd97406d7f743da8c8df6deadee3f713d85fb3edcf6f9da4ed3696fc5ee3facbf67fbe68edb2f51f6f3d65ccbd23dc2f59facbb41db9ea9d92f5373ee7cea27e17689d47e8e7d276cbb9bda9760b3e65cdbbedcfaf3d6bda3fe8fb13f7ded7ee9f39fd3f6d7d65eb5f51b69fd5bdb9ee3f689d31ea76dcfec5d31ea26df7e9fd35db174f76f3b5fdb275af3d7e17b07a273e6de733ed97b07a0faf3f5ffb9f5976f9d6dda76d7faa5f6beb6ee17ab7b44db6f56f316d4f42f59733eddf74bb (by decide +kernel))))
    (s 138 (k 8 14 0x227adb99fb17f6dfc1f5af6f5b6deba6d7fad79f7713d43cd78fbab1d3efdf6e53a8bb38d9a769ff35d89db3f50f70bb55ebe689fb86c97a8bd4fd13b6bcb7b73dac763ba87f5fca5b49ecdfe6baf995bb05b89db5f5b7681b9bea1fd97e8fb52ea9e49cdbf5cdbbee5fadbf95ea9fdaf45fdb7ef5b74cd7d7ddbef6efe59893e9dd45dd17e533ef673b2fa27663b25ec4e3efa9655ec764fc87b85db5765344fe2f44f5f36e1b6bebefd27a89a276b7b73db6f65fea5d65fb6e8edb6f5f36cbd47db6f50fedbd52da1f527705d7ccb7d7ddb5f50f36ed03687d8bfb2fd1f745b85ea1f62ff0b94be87d49db2ee6f72fd6dfae6ddf64fb (by decide +kernel))
    (k 8 14 0x27f5e72ffd9736f59f2cf5cfeefa9f64bbadecae9bcf3f7dccfd65d07b79eaf75e7eefbc5dbcf5df53ecbf6f5d67fdb766bf21a8febfd80db9eddf44edc3b1fd6ddb2f603a89f59daaf59723edcf689d67c53d65eb6ea2da76d7323e9bcefb43da3f5733bfd376e9d8beb6fdeb717d6dcefb6debeeddfa9dd58d07f45ebbe44db3e73dca758b3be7adbcedaf717d59ec8e94ec96e53abdb9adba649eb87d9fe87d67ec7e92fc4edcf70bd6ddbe6e0faf9d46fb9edcfb0bb7adaff4fba9dd3efae689db87527f2fd44da1edcf723d4eec8fe6bae7f44dcbedaf6fbb67ea4fd93b1191bed7f7adb3f647a8197f6bdb5be92e43cfbd67ea2ee2f35edcf6f3b5eebe643eb9fe3b68f873b35f43eb6ed2712f5c3f1dd3edb3f6ab41e1dfa1ed036e7d65fa3ee8b707d7dd0ba17a87f44ea4ed97737b6deae6ddf739b (by decide +kernel)))))
    (s 171 (s 138 (k 7 13 0x1afacfd64fc5fdb772bd6dcf9b74d23d6bfbeeeabb17f7deab698d67b34eb5e67ea1ed176a1abf48f603ed5d5fcfbb83d35b89eb86d3fb13f5bdab769fecf8d3ab3f82c9fb85db9ed4bae1a5fef99b7b17d9eca5f65dc76d1f2df53736e41ea3fd97753b65eadf69b5c769bf4fb4dd0bb9bdb5f53f36fd736efb (by decide +kernel))
    (s 84 (k 7 11 0xd7d49cdda47b07f6bfb5f53f36edeb6dbd6bce9b91ec4e97fafe46ec07d13687d39eb2fd1f69f9276d7d47ea7ed636cf9cf723d44ea1edafeb1d62cd7f83fa7ecd7aa798b2fece7a8bd27ea2fd0f4aedaf6d7d5fdb3ede771dd79fa2759f2dfe176b1d49ec76ccb6a5d85ccff47da975736efb (by decide +kernel))
    (s 156 (s 66 (k 6 11 0xbdd64cf9a17acb9dfa73d77fc96deb206ea773ddaacddf9eedb653ea26a6dbd6e47ae7d77d0bb92dcdee23ae7d52db265cdd6f66bee7d92fb875bb6f9b79d6dd7adca6c87a6ba8f236b6fbcf57b735f89ec7e7dfd36dab6fbd6dce9d6dcd79e770db (by decide +kernel))
    (k 8 13 0x1c3acb9ebacfb5eeb57dabb19f74dc5f56f6cf9e771fd7aebce67da7e6ddcbf60fa9ff3efae629ecbe11dceed3fb07d29fb3edebb01a5f687b89ce7b2fea6e4ded4ee3bab7d2fda6e9bdae677dc8f62739fddf41f5b7b23b7ddbd7563aa1b8eec46de76d7b91ec97dabad7d94dcd6dd34bf627ee7f6dcf9b67ec1fd3fb13f46fb9ee173d6c5fab791f39feb7b5bd91dcbfdaf701d6bcbfb7dda7f5afb2fb5cea064dea065edc67debb119af6bfb41ea1fcbf3d762335ed9f6f3b2fea6e47cfbd8efc2e9bdae677d93edd3b07d7adb5f5f76d7d4ffcaf66f41e4feb5ed7f6d7d67dbced9fa9f99facfd4fd94ed3faabbafe9af5f72fed9f35edcf71dd47d17d6ece7a6bb19ba9dbe764bb0bb62ec76e6f6b99df673b (by decide +kernel)))
    (s 66 (k 8 13 0x62eb5754f6b79e7e81d5bfbbee03a9f90f4076276e7b83ebbe73ccbb79eb2677ea7edb7737d85fc1e6debd6e0fac9d39db9ee9facbd39dbbed07a87d34fcaee6bac59df56ede76cfb7debef65f723a6fab9a5bad5b6aec36de76d7b65ebee85ebbf5976f5d73ecf6d93ad7963681ba9dc4755bb3da9bb55b6edd6f59fe81d79fb5edeb6cbd56eb3fce7a9b9df70bb92da9f59f547eb7aa799f4f6d93ab1b82dcdedafadbf49ec0652db265cdc8769bf19d35eace5efc06e6b6f3d26fc16dab6d7d6dce9d4feb6edabb7fd9adb5ede770dbc0da9f503aeff39ebbfde76b7b77ec075f76e7d80fb1635ecaf4f76a7b79dafedcfacbb79eb264fcdbb97eb9f647707d4fec37e476f3b6bdc1f6173e7e17af5b6bed4fe6f3bee6fb299ab3ced9f74bb (by decide +kernel))
    (s 57 (k 7 12 0x64eb9fdaf23fdebad7f4eea3f563713dafdac752742f4d774fb73da7edf7b4fd80fb9edcfad7a2fb5bf95ca7bb0e9aea3d01b62cf3b5fdb5f5b747ee17af9f85ebd6e0faf3b67dc5f6b7b1db47d19d82ea0ee0bb19abf6e7aa76b7d95fbee49eb2ed9fb4dd8ec83d23dadee17737b7cea9f60b6b9b77db5f51ff35d83fb5fde7f5fd80ed3edcf69fb80eb9fdcfafbba6ea966bec5e3dd23b4fec1ede76bfb6beb6e8fdc2f5f3ec9d6bcf5b8cec1e79db3ee2fa9bd6bd53b85ed4ea6d37b31ea97d3f2e6ddf74bb (by decide +kernel))
    (k 7 15 0x19fab3d73db3f5e7ed7b4dec776cb71ddb8dbbf4a7695a3bad7b77ebbf6c36b9b79eab634fbcf5af6d5b8bec0753ff13b73fc076573cee536f3d5ffc8f5eb3cfdaf70db1ddb2f57faef9cff13b73eade7ddc1f59f2de9dfc1f59f2de2fdb9f5eb35ede778bb5feb2e6bc8fb89eb9fe47ad7f79daaeddfafbf80ec4edcfeb7d2ffb3f50f6d79e76efd41eb3ee17737b (by decide +kernel)))))))
    (s 39 (s 138 (k 8 15 0x6becbf5aff17f6dda87507e81f6dcf9b6beb6e74db5f5f76d5d9dfb3e94d67f58eb564feab688dc16a4db6f59745ee2fad5d0efd9ee53ad5acff05da4da2ed435b6ebf44f5f72af627f01f4eebeee8b6b1db6fbefe5369fd9eeba6a6d9cf50f35e9cdd3fdf7ebfd5fed3ee73f2fa27663b47e9775576d5a27b07a536a9b9ada9759f327ce7a879eb3d767372593f70bb43ec2e6aeca69afbe689db86d13ad7f34e9f7d632074d769fb6aeaae89fcbed6f6e7b41eaf7dc34bfdf339f5b736f5f771db5eec5fdcf32fd1f681d82fbe65eeb9e67c87f80eb9fd9f296ce7ae7f49db2ed27ae7f7dda9f4b3f1dd40fb5edb7745b8eec7759f683d56c87f8bdb2fd97ab7897f1df43eb3fd0770bb9bdc775af36fd736efb (by decide +kernel))
    (s 156 (s 119 (k 6 10 0x2f764baf9b7cebe75f771db5eea3ec73b35f3beb6ed0fa93b73eaf649ea2750f6f9b67e9c7d13236ce7693d65fa3edeba9dd73fc96df3b1db40dd16e3bb17997f1dd79dcc75f312f50fecfb85dcdee3bab9b (by decide +kernel))
    (k 8 14 0xb3daceca6a4cddb65ec8fe4b6b3d91d4fd94d25b6ae9ef5674a6d7b735b74d0bd70fb3fe6bae19973775c3a9fa3f496e276e7b8fec2e6ddbe6d9fb07f91ea3755344ed3fb11fa4dbe673dbd6d3fab7f5fd23d91ed16e27b35fa4d4db80ea7753f6ddb88ebe64efa7fdeb687d44d4dd91cf993b71db73dcbf647f23d8ece7b91ea767adb5edf76f9d67cb1f53ec8fd4b33e54d92f5af1962cd8ff6a3a8df94fc466bfbd6eb7abfd58c899f76e7b58e9ef4b36bdb6debd7eb7af9d58cfbb73da9f4b3ebdbc4d956d4fabff97eb3fdab75bd5bec8f57f6fbb73db6e55ed6fdf739fdeb4466bda06e57b4fd73dca75d327f677ee7b83daffdd3b07fa2eaae73daded03b11d73c8db83fc4753ff07fa7dbd75cf4bedaf66bba6eb3f633f35b49e9af5cf6e7d4edc1f57b725b9dec36e8f6f3b (by decide +kernel)))
    (s 84 (k 8 14 0x58ea4e6ec73d43c89957a71f97fa7e96fac6d5bab1d4fdc16e53b07f97d23da3dab670eb76e3fb43f49ed6fe474bee3b701b73dab75f7ee7d83dba6dafafbd58fb5fd3f51766f4a68bcc9b73daaf63ff2f9afe9f9b76f5b88ed3691d0790baf59eba89bbfdb5fd8bad7f91fac756f41ed3f685d92fac7d8b4976cf1b6d63b07ba8eac7cd7a8db44db5fdafadbb97db8751baa591368dd53db165fdc374e72fe45ec4766ff2bb6bdb3ede76a5d70eb9f60b6cfd6ed4da3b6cfd79fc2e9bd9ced63ae7d49fb2ed1f6dbd49fa97d736efb (by decide +kernel))
    (s 165 (s 119 (k 6 12 0x24bb2dd46d17b97d25d7cda3e58ebe643fd3764b1ae38c8db79ee2ed9fad7f58ec5f5cf6f990f6d7d89d8bb40dc5f5e7ef5d79ed96d1b701d73da0f5e73e6ce76cbd47dd16d03b01d52dae6ed7acbfa3ed367aecafe2f6f3b41ebcfe17737b (by decide +kernel))
    (k 8 15 0x217add99fedb9b7ad79eb6e99afafbb88eca7e3f3efe3fafbfaadc1f677f11d7df9ced2babf8f7ab3f67da7689dd1ed3bafbf91cf9d7dd55b67ec4fe8f6adba6eb57e6bab79f36f599371fd8fec16df3a73f43c8990fb4793f276df771dba1ec7fd0fb2fb97ea1fd97713d55dd175c3b61b6afc8f53ff25b70ec1ed7f701b4fea1e91fc07d1baf5b6debeedaf6e7b6deb1760fe9ff5bdcaf66f29fe0f33edcfb07fa2ecf6a8c93d53ce1f62c49b83ec96cd7ab7bbbda7f4d7f23f9bd4fb39fd3f647a6bf7dd67b73fa7f57bb0dacf707b9ddcdf53bb07f9bce9b2fdafee7ba81f56c59d2ffa37e47e9ff62eb3e56d8ff60fa6bb46eab6d0b725d9aeac683dadf51372bd67d9a6e5b66bd4fec8fe9f687d8bc8ba5f735d67db9ee53a6bd62dbd6daf6f3b (by decide +kernel)))
    (s 66 (k 8 16 0x77ebee5cec8f60f1aed13407d8b41f54f6f3b53ea2673facedabb13f97fc07d3f39fddf4b75cf1cf66f3bede76b7b83ecd7603e71f73dab7527eefb65dbbf5e7ec993f36edabae191bf23d53dbcf65faf3f64db8662db5751372bd91eb6ee9bad5f86cfbb58db5ed5bae1da3ec4fdcf6db9f3707d40cc5a6fb0bb7adcaf5abf0dd62fade6bdbcece7b0bd65d37b77db3eddfa8dd77ce7b62eb5fd3fee7d8fdb9f657b25a8ff059e76bfb64ebce85fb3edf3ac5f7cea26df7acba1724eddf6bfd65cf3d6bda3eddfaddd2edc2f5df536dcfaef97b665b92eb3fdebaf39df33fd4f4f6d3faef9af2c6d03737b6ded3766b3cedf3436dafadbf44ec0652da4f5936b9b53eb3e67ebcfcb3e4db7debce58dbcf513723d5efcd7e1b406dab781b (by decide +kernel))
    (k 8 15 0x27f5afacfb62ec7ed7facf9e7ae9b67ebee6edbd7647ecf9e7f4fd7ddb5ed67aab957ad79f76cb967a9ff67d0bb73dadf657efb8b3a47a3be93f65dc77527e93d25cb7b79ed7e67dc2eddf737b5fec1f69f735fa7ec2eddf39fd3ba63f73fa7f62f42ed372975df77db85eb9fddf4ded73717d83d07d13db3f5b714ed97a95b96eb2679ec76daf6f3d77ebcfd376e9d5ffb5e79fbbe95dbcf5afefbb49ec77ddfecbb9bdaff5cfacbb73eb266bda3eddfab9b4eeb164ffa375cff1fb67cabbb0dc4769f35fdf7abff67cd7d47cabd4fdd3edf7b5fb73dba75f359f5e7717b7dec7edab6f5d74ce9d9bfd3757ff17b74ec1ede770db (by decide +kernel)))))))
    (s 156 (k 8 14 0x19fadb9eb3a65feb5e7dda9f57fa77b35ed3f567ecf8f769fb3dec2f53fe6bb46dd3f62724edf7b43d38da3647dc7f51ba8fb58ea7ed9f21edcf6d7d4ffa9753fad7a0f6bfb6beb3ede76b1d6bea7ed27277c97abfd5bc7db40da3e5ccefb6deba667ec1fdeb6d7d7dda7f4d7b07f5fdb3e79dbef6bf4775f7f47d7dfc1ec7dc7764bb07b85d4fb4fdc4f69febfb7aebce67da3763f6e7b46ec77e0fadd9c372bd53cf9b7ceb7685eb3ed7b6efb39db3f5b73d674cbfd6bcfbb6eecd67dfab764bedd9f36bdd8bd01b46ebd6dcf6d7d4ffafe97d5bd67db3f59faa7a5370191fab1b40daff59f51ee0fabff35dbcee2fae1f7cd17d8cd53f40db2f51f6f3d7aec2ee6f6b99df685b (by decide +kernel))
    (k 8 14 0xafeb9fde7ad7b47fb6f5e7ab39af723d31fcd7d1b42e8eebefebf6abd4efac6c7db9ed3f6fbd89ed3fdcf66bd4eea06e0fef3b5fdb9f4b3ead9cfad7b8fdb775cf36e7cfc1f6ab3266bcf5b83ebced9f6f9d6dea7f65b717b6dec0673d1db47cf3d83cf3d8edb5f62f753b7deb3f5976e9d5eed9ed6ff0bb9bda9f503ea59736efb65ebee77eb2fe7bac9d6bcb1b40dd4edc3acff5feba679dbef5af6cbd62ea0647cf3b32eb3f4e770bb77dcded7fa93f53cb9b6eeba67deb6ed03adbf79dc36dafafbf9aec169aec06dcf6d7d5fccf9e76d5b70e9af60fe9fd5bdbcedc3af3a17a73f5bdbbede7b1396729f56f6e7b83ebbe38eb9ed976f3d64cefd4fdb6ee3fb2bf6dd17f5fec7e88db6f6476d7b70eb9e6dcf9f64eb5e7adb2f5df75bd79db3ef27685b (by decide +kernel))))))))
    (s 165 (s 119 (s 155 (k 7 12 0x56ec7fcdfaf9f7cecbecffeabf33eac6d2fb4ffa9ea0e43db3ee5772bd6bec16a3d93f4ff35eb3eafee036f9d83cc5ba8ed37e6b4b749ff47f45dbd757b547e6bb21ab768ba5f73dd50eb5e92dc66b6eb176034b6ccb697d47dc47623af589f69db95db3ede76f3d8accb963ab7b7dd93f4ff21fce7a73da7d91fde7b5590f683f67dc5751319fd5719f507ec5f44c73b5bda0f49feb9d3fdc075e75575e720ee9f6bdd4efa6ed7f70bb (by decide +kernel))
    (s 169 (k 8 15 0x105d7ccabf58ec5fe3f717db1c8799f747db1fcf754bb07fabd15b38ec57d4f6d7dabd2fa6bb51b9ed198fba5f90f456d9f72dd43c9da334b757b456e8f72bb53ea1f5531ce33d9cf6e3b2ba23e87b4fdc9760bed7b8fdb6eea3b3dabff2dd5ed47b9eec46d7bb2d99ff19b6beb16a8fd1e62eb3fd9fad7b80da1f59ff19b97dcbf5ebf2da2f6f3b3fed1e8afab763f6c5d53c7dd9cf9afd036c5d55dadee6ba6b92fb178cfb39d9eebced2f65bb34e99e3fc67d3efce6cd7681b33ebe7e2f19f62fb19b2dda76debb07f3ffab752f6abb67da0760becfd96d35b9aece6d2fb2bba3eb3e8fcabb6bdc4ecd7aadd3fe89ee27739d4eec96e3f36ee6bb2d9e7f39a27ecfb4fec5f507713dabda0f4d7e73f33da274d7317627f57f41daaed6f70bb (by decide +kernel))
    (s 92 (k 6 8 0x1f3b15d53c7dd6ec89b40dc2f5b7b15b7cfa77e17b05d40d15b6df9fed3f705d7cd0ba031ffdf3a89b55db6f53f3e74ffadbf4fdc56de7b0bb80ca5b (by decide +kernel))
    (s 162 (k 8 13 0x45762bb47a5f739da3c83fa6ece697cd7b8bdcbf6733176b76bdd58d17f3feaf7d4bf2fb8adcf696eb17563286d0fa9d97b747b95dcbf50fa73a73b17f97d2bb33dd37557b2fb46ec16daf711d82c9fb8fdc5f63f4e7d5bb1ffa1dbe759ff35f80eb3e8fcabf97dd3f59ff2fd58d1fb8bdcaed97715d6dfcafd6fa9dd4ffb6ee3f6fbb58ec1f58bf2db62ecd6e6bacfdb2ebe6abc85b5ed47b58ecf7e0341f5f3316e2f72bb92ec07d7bb25fa3dcbede76b7d44fc7f5e7ad7b58d96f5e7a9791b72bd7adb3eebfa9fd73d47b67eb9e31dac768fef3bc5db3f673b2b99fe63b67e93e79db3f68faf3bc5da76cffae7d53db16afeb5f62f69fd35db3ed3faa7d5bdb3e31dd7f66bed7f35ccff7ceb16de7673b8fea77de7ab1b34eb17d6f6b1d82cd7b88e887df3ae7f88d39b34ea3656db3ed57713b (by decide +kernel))
    (k 8 14 0x4feb3f68f35e8bdc1753ff1fb43e9fe46e9ffd3b21f4ff27edaf1f6dafa89b3fe9ff4d36bd907697d8bec5f4db707a2b71fa0333f5076ad99772bb90ecf7623747d92fcbee23af9a0345ede7687dadf9cf4d774fd9cd17f67dd3f6afe83f5bdc2edbba979d3a7d9e76adaafa83f85fc7e34eb16d6f69fd95c59f2dec575cf739b62ec7e56db3ed9fb159cff5bd67d2dbbcec17e3f6d7b89dc5f62fad7d79dc7f4ff35e73dc7f4fff25f7cd93edcfb25d95cf9b8adcaf5e7ee7a4baf9b79ebd7e5b36f5e7496e5f64ff6decbfd4bf15bc5dcaf64bf4d9f3e7fd6dfcafd3fb1fb88dc7f5ebe8dd4fd2db8bd9cee57b25d95d179af6fba03b2ba2f4af5074bed9768fb8aecbe67ea7fe23ebda57747daaeb3ed07ed7a2f67fd4ffc7ee2faadd8ffd0ee4bb2ff7cd2bb65dc4765f45e92ecbfe2f406de769dd44d1ff56ec5f4ffe83b67dc4ed57761b (by decide +kernel))))))
    (s 121 (s 107 (s 80 (k 6 7 0x70ea3e3feac7e5fa97d67da06e57a8fba9db1756f53752f2c6e0bb13f9aec168ed2bb67dcded13ab1f9aeb864bdc8f69fe73b54d29b (by decide +kernel))
    (s 122 (k 6 7 0x91eb3fe2fb5bd91db16e2fb01ba7ec5fe03b2df91dd4755343758b72fb58dcbf643317647705b8bec8ec4cc5f46ec3697ed36ea3729b (by decide +kernel))
    (k 8 12 0x4a766bb29f70ecdf6fb4d6e0369fd91ea7fcd76c5baddc9765723f53b32683da3f65f73dd8cd29d9adcded9f729d8cec9697fcf694cb1b86ec1fe53b23b62dc774e74a692ecaf5176d5b67d9a6cffae1a3b4bf54f729f97e9b765373d96372dd40ec8e8edce7647f53a4b681d97fc77cff497647b2ff8eda36ea366bd44c97ab7f47d44cbfda3f9aecff41ecf7a8993fa8df35da9e91dcd6d93a87f2ec33f45ca9b80dcd764323764b72ff8eecd6a2ec1ee93b35a4b723bafecdeb6fa074ff4b764b29e46d9aeecfa8dfa8ed7f64b735b3ddc4ed9f6e7b47ea0682d2dd47fa9f5b7f2dfabd2fb82ea5fe9b4f6d6368fd6ad2bf46eb57657723b9becb7dab44edcfa81fadecf6a2dcde92db3ee8fb23f9bc73f46ea1f497a8db96da3ee47b57d91fac6e1b6c5b9aecd76a7f35d6ada36d1bb35f9aed5ee1b73daa7b71993ee1a0fa8bf9adcb6e03685b (by decide +kernel))))
    (s 115 (k 8 14 0x85d27fa9fccfb0bf85ea76d2faa7b47dcef49fa9db4fdd475c3276adea9e53ea1ee0faa7f9ddc06e5f69fd83d0bd45eaa6e03b07b47daaee53a9ff58fc2e35f9ff54f6b7b39ed37e2fe73d3ffaa63fee07e8bb67b54eae6ce74d6d0ba93d3fca7d8be92e35d93ed0b206cffa8fb3fe9cedc3701b89ea9e59cf98d3a73aa3f25d49fb86e27b2396f66db8becbe8edca6e53b5bd33c7f91f725d27fc5ea7d5bf3de9f753b6b3b9bdc2ed7f71dd83f9af627707d83e9a6d67b2fba8ec77e0fb25a5f721d96d13bafda36e43a87d92dca764b48ecf7aa58d748f6531f6e8be7fa2772fd3fd2fda9da074ff1c6a2dc1ee6b68fd94ec8ed67b01da8d1db83dacf677ed5f89daa6e9fab3a5baa7da9dd7fe27725d34facfd0fb67faddcdee176cfb (by decide +kernel))
    (k 8 12 0x47760340762f72998ba7fd53d7fb9bda4f63bb6794329ed0ba93a03f45b53ec0763bf17b53ecbee53681b9bea169bec2ecfff01d8bfc1e49da7f527316d1f72bd8eeb17e0f729d40d17b5bdaf7567aa7f9ddc4fd53b13967a8fa5be87b95da9f69fe87d95dcbeccba85f59fa3e43e9a752fa85b41da3e52da17507a97b3edcdee33b13a572176e7b63f9dc97b97da9f567a5bf95c97b9bda074e721696eca6e27b2df89ea16e17717b5fdb56d63b0df55d47d83d9ef5c3b47d9bfa36d8b73bd8cfc969bfc2ed7f6e9b27ed4e53fcafd67aa7a5f72fd53ea9f6b7655fa3cc5ba3ed6f68be81ba2e93fcfba73b4edb3ee0f707d5bfacf4ffb29ba7fa9ee2f6dbb (by decide +kernel))))
    (s 125 (s 107 (k 5 10 0x51f5abb5ff94fd1fcf7713f4fec574f7e9ff3fdcdee43b29f97dcbf563f13d97c97b62ec1edc3737d97d29f82cf5b (by decide +kernel))
    (k 8 16 0x5175bbad5b6aec7fe5f747d86fcbf52f70dd62fc56a7eb7749ff3bb4eea1ee3f69fb65d07b97ed0f4e3701d58fa3f5276a9b89e9ce31fc075636add33c63d83cc9b43dcdf4e744e49d9fed2fa73d8ff9fee7bb29d29fa27d0fe9ba7371ff97c67b43ecbec5ec7fe5f1fed93715d54ed468fdca761769fb6ddd4763fe8fd85dd4763ff0ba3b667f8fea1f65f701b46ea3feb7b0bf4fda76d6772fd49c7fa3b19fd9344f527ea5d58d9f7d3f6b1d44c6b8ffb1ffb1db2753f4eeebfb4993ff13b40dac74fba9ff8adc36d6f6e7b8fe9c649eae6ebfb49f8ffc2e3fc9dab7b2fa2ba7fb46ea76e73667b6aeca767369bd97dc06e87a71f46d0b93bf13d46e9cedf3b15d98d8ded2769fb85ec0758b4bed27b07b70dd2763fec593b27fdd36bfb (by decide +kernel)))
    (s 115 (s 133 (k 7 11 0x2a7b17d39fca7d9facfd36dcdeeb3b11a7354ed93737d9beba6d67b25b92ec76e4bacff56dc16ca7acfd3fdcd7d9fb57b4fed4763f751d55dd0ee9fa2bf43ecee9bf9ce90d1fda9d9b6d67ab3daafcdece756766ff35b8edc96cd7b5b96733f6b70aed9fb53f36dd97557b17f9add26e73701b (by decide +kernel))
    (s 145 (k 7 11 0x8feb3f693f5391fb2996fb43a3f6cf99371fd59cd7b7adb2f6a7b298b3b15a3b689b33ea6fdc34a646ec7ed3b6c9d4fcb1b7cdaff59fae1d24dd466bdd4f4d7a9da4bb3984f75bb5fec7e8fea9ee8fb1f913653b27ea37cd7ebff8fc8dd35fb3edaf75bd40ec975c36d7ba9e9afd376cfd53c87b97daced9fb2f97321e43ea9638dcd7d4baa9b45ec5ea1ec7ed4f26ed97701b (by decide +kernel))
    (s 137 (k 7 12 0xabd9afc57ea7b29f53ea4e5bec7ed9f326deb749d67ec5ea9cabd8bc6db2cfba762f54eaff9b610db5ee23b2595733fd4f29f59faabba8da4f54f54e94dd7f66b5268adab6e0b6cfd4bec5636fd268fdc4760f44764b107d63b07ba3db3f60ff15da4dce6d3f6cfd8fea76ebfb25d67f9b6e5367fd4dd15b56dc7f51bacfb64dbe6e73b21a73b39d67f8ae8bddd7d9fa499abf17fa4dc8757bf77d96dc1ee6b6e1d67fa2e9ced0e9cea2ecdb729b8fece7cdbf61d8fece6e93735d96fc1ee77701b (by decide +kernel))
    (k 7 11 0x3d76535a763bb2fb80da4f4cfead8c7a9b9f3751d92d01b8fdc176bf40762baadb64d51b67eac754f33ea8daa7d9fb35b8bdc07593ebfd67ccfd3fdc07e6b701d54dc1ee776c9d6bd2ff8afcef4e7a9b913a81d94db5ec9fab19272e7677a81b3fdb26deb677d4ffb2f51b21ed1bb3bb4eeb27ce7a67b4ddbe6d13ab9da6fa9ed27a9fba8eb5f69f2a6a1dc76e0b71fb97ed476870efe3f72fd3fcd7b7af99f5af416e2f6dbb (by decide +kernel)))))
    (k 8 12 0x223b0b99ff1fd65ed3fe5fb5194f20f54f2dee576cbd53cc9b8bdadf59ff1fd91d23d5edcbf63f19fe23739b55ecbfe2f23762bab7b5edd7f59f2e76a719ee2372bb86ec3752f6cf993707b6ddc7f63fb4db67ec7f59f2aee5f6abd4beaafe9b70dd8bdd3763ff67d5bd4df67dc8ed57b2df96ecaee2fec5dadd53a1b48ed93707b6bdcaf56ff25d89fb86d0fb37f92fca766f27feafb378e7eadb6edc2ed9fecfd97ec3753f70dda3fd7fe8fb5ba5f6c5ba9ecefd17b47b97ed6ee4be73da3d1db67da3761bac5b4ffa7f56f71fb83db6edf371fd53d17f8bece7e571bea7d1fa2bb15d8fd31b91ec37677747b4fdc1edb7ea7d6afc17e3ff1fd55ecd6e2f2c7dc341ee0bb15f4ffa7f5572de8fdc4edaf6e9b (by decide +kernel))))))
    (s 138 (s 119 (k 8 14 0x93d8efab64bfc17d57e63d55d1f92745ee6fb53f55c37fb1faaf69f6cfb8fed3f60bf17ba1da7f63ff3dd82fb5fe8773dd9cd43d88fd2763b761b8eebe65cdba74ffa73b4dd53b39ea7fe5f1cf537476dbb673d88fa07cffae9d4bfa0e4fc73b44eb5ed57711d5cdc16e576dbb55eadfcffadbb33eb6fd6f47ed6fa93dc1e9fedcf737b7ddc774bbab7f8bd839076e7d4fda97717a9f9b76b9b5bed27717f47b8bcabd73d3dd8bdcb756f50ed6fb2bb39db9f68feb7d8bda6eea7669dadcb7d82c47b65ea56ed7acbd4fec7611d9f7ce75c6e9f69ba6f70bb4fec2f68b207d572ded3fb5bd95c9ff49dafed73a89d55dc17daf713b (by decide +kernel))
    (k 8 13 0x97ec469beaf6e17ecff6eeb1752faa9b9dfd7f6bfa87b4ffd0ee53707f8feb3e96d2bf97ea9fce7acfb64dc5edb7729d95fb5ee6fa81f92ccfd6ddbe6e57b05f89fb5fd6fb1ff8bfc37563f07b6ddba6e0fabfa47ad7b7dddff6a3ea9f9aca9d9ad07b3fea7fe2f36ed7faa9993a7fb45ec769ae9fe49c8fb9bdbeee5fac9f53faa7d6f3e654eb8670eb5692d67b43ea6e97da1f65fea993732ee03671d4ec8996fa93b5ffbeee476e1d56c7df6bcbfa1bac9d82ce1d80dadf5f372fb94ebe65fd9b6e0f3d765faf9ba9d5fb5bebe7e0b526e27753d9bc81d4deca6d03b37b64dacf53f73dd47fbeee6fb49f67eab6d3f416e176e7b (by decide +kernel)))
    (s 156 (s 119 (k 7 12 0x257afbd2fdc2f69f6e7d89dcaf5c3747d95c71d8fd9cedaf467657ee7d8ccf3b98ecf7dcff19a2768dd7cfc066dec7edf7745b8bec4f65ff1797b6f9a5faf3f8febeee3b761b7aec968becae89cdbd7cfb3e85dcb6dbb44f61733f5e7719ba9da4f55742f65bf359b7a89f8eda06d73711d9eec7e8edbefe7bb2df8cccfd9efc76de7759da7c9ba17737b (by decide +kernel))
    (s 121 (k 8 11 0x247a7f967b23f73dc8f5aff23d73c6bb49d07ba3ec5e5bc9fd73da7f5af75fb96eade94ecefe0f6a7d5bc9f9cf72bd6bdd3eeb7b1da53f5bd91d49a0366bd55db9fe3bb47963edbd94dc074f7adba5729ed67701da3d23b73edcfe1baa1a5b6c9d9bdc0758b48eeb76d7b97dcaf6b7ebdd9acd79c346762fb2bd91dcd6e1b356e0368dd74d37d70db16e3bb2da47a6bf4ffb5ee5fa93f97ecde42db56e47ab9d46ea6eeb7747d40d07d8ec59b4fd3bb73dca6d7f70dd39cbf90fb2ff59dd6f66bf67f9dfc1ee5ba87f95fd17647707f6ddc076cfb2ffb2fc66cf7b65d97dcaedab767d94ec1fdb7723f96ec8e35fd6fdb74bed93af5f9aea16e332775ab48ee234aedaf6cfb (by decide +kernel))
    (k 8 13 0x24bb2d99748fdafa6bd53cb3b97fafe89dc5f617737d96fcb7647f2dd89ddf6e17ad7da9d2fa47735ba4dd9f677f67d9afc8e65dcb7627707b73ec8f58bf1f9b76e9b85eb3fe53b23f92eaff4db729f89db9ed3fb1f94bec5d4ffa275074ee67dc3754fec9f4fd1fb43db176bf4d765be83f67dc8f63f673b83fc7f6176dbb7cdca76a7b49a036e7d6bcaba47ecbab7b43d3fda9e91eca662dcef64733ee87b5fda1d23b8fdb6ee0f72fd64ea9f60f729ba4ecbfd7bf53d83d29b80db9fe27681d94fc7fdb7f49d89ed7f687771d9bdd4edcf70bb7adc2f63f2dfe3ba8ff85fd2765ff2fd91dc06dcf6d5d70fcdf61b4f6e23a9ddadfcbfdc36c5b97ec8fe036d7b70ec7e70ec06d7f6fbb (by decide +kernel))))
    (s 84 (s 119 (k 7 13 0x111d85eb3fd4b6cfd8efac6e0bb53f6dfc7fdb7b17b89cf3d70d05a57701d79fa2756fecf92b42ee6f673b9bec2fe57acff52fac665da3ee17b3dd44cdb98b416dc34af59fb2fb85ecf6d4bb25f44db3f58b71db85eb1679db175cf33e4fdb1761720ed8bb1dd44fc4f69b7319636cf9af6abb44ec17d97adba17f0194b6b9b (by decide +kernel))
    (k 8 13 0x26f54b2c69dfc5fecfb3bf83fb5f5374bee77aa5f58ccbb91dcb75c32b765bf0da53713b47eab665fc2ee0b45f5cfeb1d96fb6fe0f6e9b65ec4f64729ee17327d93ab1d46d29b80db9fe9fb07a2fb1fd83dcaedcfaa799367dd62d07f4fdb6ee53b29d95d9af5b7b1fb91dc1fdaf6f5b55ec7fe0f19f5272b75bbe7fb47eac6d97a8ff59ecbee036e7b6aec3698ecf6d8b4bf5c3406daf6e7d5bcbfb7ddc3760fec5a171be5beb5e94ec1e73d23d5bd9bee9f66bd35ec8fdaf69fb43ea2e53facfdcff01d62d1dda8fac6e03ac59630fee47a9fb6bdcbed8bad7d46f9cf5c3701b5fdacf677b37d56d1db83da2f57f2974f7a87b59dc36e57adbb42ecdf53f665f39cd7b53ea2f65f73bd49ca7f8cdacf50bad7b95db56d9f6f3b (by decide +kernel)))
    (s 192 (s 66 (k 8 15 0x3bf597f01d7ddc07507aefb65fb9f617731d82fcd682ec1755b046e7b6f5d82cb1b40dd4edf7b23a3348f5cff73b8fecc6e17af399feadb8feb3ea8fb3f67b70bd79cc9963705b95ebcfdf720f56ff25d16dc2eddf6efd65fc7f5f76e7d82ebbe67dc2ed1f6efd85eb9fddf496d63ac9a9bef5b5eeb76ccb71fd85ec97d9f6cfd8fea4fd9f046e7b69fd77d3dd6bdac6d03737b6beb6fe3feefd73d0bb80cb9b98ed37dd3af389bf05b85ebefde7b17f97ec8eedbf01b9adb56e47af3f62d31d62d5bb7ded375afb2bf8bd35b79dcf6e3f49767b567e6b39fe7bb23d9adbcee0370db (by decide +kernel))
    (s 75 (k 7 12 0x8cebbf6576f3f79ec5ee1bae7f89db9f60bb1daa772fd7dfb56d93b13f73fcbf61bb379f7725d86d13b6bdd4f5f7b0db6ddcf6d636dbd8bfab769f32fe57eefb8ceb6e9dd3bd6dd23b77e9f74f7ed7b40fcaede76cfb8bec1e86cdbf89cd7d49ecbfddf737a1b3eed8b707d7dcd7d8eebeed57acf9976efb8fdcef62faa5d4dd23b65dc376276e7f5eebbee1bb2ff73fbeee3bab9a77b359af436e3ba8dd49c89f9adb56de7701b (by decide +kernel))
    (k 8 11 0x1bbb0bf67fc7f59f41fdb770bd67fc5f60f36edaf3d6e0fadbf8fec1e6bdba6cffb23d7adb5fdf7735d95cb7f80ec1e80eba69bdafee57b4dd9efc46ea7b379436d7b6beb6fe47ecfb79dc8f62fb13d53dcf6e6fb5ff79cfbd7acc9b59ea7ee17723d85ccfb9ded1f567b0bf91c8fba3ec2e4fddfedafb4fb79e94f64773bd6afcde85db3ee036e7b8fed1e95ec7e8fecaeb2dc1762f73db8beb17657735b89ec7e9efc4f6636fbd6ec8fa0bb1ff55dcaeec3731d88fb77d5bb3da0b6b9b6dedcfe33adda5772bd6efa9760b731b8cecafe6b753b80ecafde7efba3bacbf49ea265bdcaf63b22759f1a6eb753e16dc2ee6f6efb (by decide +kernel))))
    (s 66 (s 18 (k 7 11 0x107d85ea0677f95f653b5fb73dadedcfb01f7dfb8761b317e7bb37f5eeb56e1b406de76bfb56ec0673fc0762feadd85dbbed976b7d97ebbe53e966de76efd41db2683e9cfd63f0dd62da7edb76b3d53fbcf647f0798b651d91fc1e58d9a74c7ab1b44db5ee2faeff65fbe75df36ecd3a81facec0692fc0755b21ed5bb25f9ddcded5baf9f9beb9ee53701d6adc2edafb2bd88dcd761be8dd6adc8ed67adbd83dca6de76cfb (by decide +kernel))
    (s 168 (k 7 10 0xcfd6bc9fd85fb6edb7ad79d36cfd83eb6edf36dbd6dec5ee03adba476b1da2ec06e276f5d4aec87d3f4df59f701b85db9ee57a81d5ccdbb5ce98fe27673d47cb9a03a9ba6f70bb77da4f513b0bb6beac6e6fb0d98b6e7d43cbd9c3406df7717d5ed35f8becae90d299eb737d40d29a0b68dd9bec16edbebda9b356db7aa7f37fd3fd8ba9393f6c5d5fdb5f66ff2bf34eb5e91db3ee1b6f3b (by decide +kernel))
    (s 33 (k 7 10 0x20fab1d80ceff64e9b7dcf6b7b80ebefd8baa5d5cd01b79dafee03b0b9dfebfd47d01f73db2eddfa939dfa9f9636c59dfa9bb4fea1edb770dd70cf3d2bcdb94b6e1d31c7198b1f6e77b0bf79c23b79e97ed67b0bf59ebced0f6cfb83eb6fdcfb238f744ee1bac5f80cfbb6aec3697fa0767b6b1f67d2fd91d01b86eb16de76d7b (by decide +kernel))
    (s 3 (k 8 12 0x6bebcf61770bd79fbbe79eb57ecb6cfb79eb6e53fb5f5e7e4dd77db3ee7b6add83ecbe79db9f5e724ee17af5f56ec2fdf36dbd6acf3b67dca6e1baa7f67e8bede7b29f6ded1ede7acfb41db3f507adbb4fda3f5cfe83d6ddb26db7b47f95eb3fde7f3db8fcd7b58db3f5dfeb1d67c83b67eac767b673d5bf9b6d6fb0db79db5756feb7d58db5ed136cfd8fd47d79fc1ecd3a8d9f33bed9faf3d6bdc2f5df72dd32dcdedf3af39b7f29b77eb3fe17e8fb46ebcfdf336fe1b6c5b70eb5f5eb68dd31ec2e67dcb757fee1b97ec8e6bdbcedf7b0ba4b4bf53f44ed9fabfa8f3ce85ee2ecaf743d70d5bd9bccff85d9b6e6ba8d9c341edcf771d92cbdf70d2dda2fc676a76cfd9bdcd6ddf701b (by decide +kernel))
    (k 8 11 0xefd67d1ff56ebbf5276d5d67dc2ede7ab9d49db3eb2dadf61badbf53dcf6dcfaf3a17af9f85ebd6e57ab38e3b07b79db3ee536cfd83fbbe67ec1f4e7edbb4fdbbf5b7f0bd77ccfb79da3f5cfe69d39cdbb64dd6f4f7af3d95db6ea3dbef6273ce9edc7e6bdac6dabacfd52ddb69ad07d77c83b85eb3fce7ab99df6f3b6aeadfdabb1fda3d0db5bfac6daf689b8febe766b3cfe0f72bd6dcfb9df6e9d79eb5ee17aefb96e996e6f6f9d83ebcedb7f29b67ec2fd1f68dd79fbe66dfc36d8b6d7d7afc2f57f2ff5c373dd97fb5ede76fbd85d25a5fb13b7ded0fdc333f61766db46eb8683db9eee3b2597bee1997b0bd67dcd6ddf701b (by decide +kernel))))))
    (k 7 12 0xb7d79ebef63f693b6becbfd7f3cfddf3e755bad79cf6e1d79dca6ddfb1fb53dbcf56ff29d95ed1ee5fef3f74ea7f5e76efa276fb9af6fbd97fc5e97ed1edf3b2fd79dca6db76b1b6bec5f5d3af593ff07b6ddc4f5b73bed8b66bd56ecbedcff13f6bea075ab56fdaff2fb6bea4f5ab6bfb95ebbede7693d70fcbf5df3cedafab39df39edf76efd73fb2ee036e7d40eb5fd57b1dda7db2ee57eefb35eb6e9dd2ff6aea8750f719d6bdcaede76cfb (by decide +kernel)))))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h120 h114 h126)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H2_R1.H4 :=
  Colour216.excluded
