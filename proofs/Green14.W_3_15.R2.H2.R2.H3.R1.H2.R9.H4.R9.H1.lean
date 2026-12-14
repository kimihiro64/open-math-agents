import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9

-- Credit: @kimihiro64
-- The 338-bit lane validator, adaptive picker and decoder are adapted from @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293649
-- Earlier propagation and prefix construction:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230059
/-!
# Two 216-cell exclusions with 96 and 107 red

Use every prescribed colour separately in the two conjuncts. The finite search
chooses a cell using the short surviving blue progressions and the number of
new blue cells made by choosing red. The certificates record the splits,
without trusting their selection or any precomputed propagation. A node
covers both colours. In each remaining lane we propagate until stable, with
fuel 216, and allow six further adaptive splits. A successful check requires
a cell forced to both colours in every surviving lane. Only the soundness of
this check and the given hypotheses enter the conclusion.
-/

namespace Pair96H1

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

def initR : Nat := 0x801000000000000000000000000
def initB : Nat := 0x5517d140000000000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0 0 6 g 216 216 height code st = true) : Impossible st :=
  of_check4 h

private lemma force (hclosed : Impossible (initR, initB)) {c : Nat → Bool}
    (h102 : c 102 = false)
    (h113 : c 113 = false)
    (h104 : c 104 = false)
    (h111 : c 111 = false)
    (h107 : c 107 = true)
    (h120 : c 120 = false)
    (h108 : c 108 = false)
    (h96 : c 96 = true)
    (h122 : c 122 = false)
    (h124 : c 124 = false)
    (h114 : c 114 = false)
    (h126 : c 126 = false)
    (h116 : c 116 = false)
    (h110 : c 110 = false)
    (h112 : c 112 = false) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 96 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl
    · exact h107
    · exact h96
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 108 ∨ i.val = 122 ∨ i.val = 124 ∨ i.val = 114 ∨ i.val = 126 ∨ i.val = 116 ∨ i.val = 110 ∨ i.val = 112 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h108
    · exact h122
    · exact h124
    · exact h114
    · exact h126
    · exact h116
    · exact h110
    · exact h112

-- 11692 leaves in 120 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 106 (s 117 (s 136 (s 134 (k 8 11 0x217aa5d85e966d134e74fb733d81dc2f5b72c683dbbf67bea391b719b94ea9f633723d53ec66cfb6cfd53cb9b7bea9f5df26ee3fa87d58fc0edef28ed136b5b53ea0f6331e62cda47673f2992b69bdb6d2ddafece6e6375fd9cfca648da26eefa5994fa85b53e9bed73705ba8ea27563f47b58ec4e94dbdea8eac7e47e89d89dac768fef7a47ab1d51dd46ea3b25937f29b22de3ed23ab1f4ffa9644ec6653dac74b3e8992b26ed6fa89f58ebde37da575131e6d4fa9bf8cc65b22dae750ba7996fab5b44dc674cb62fbbcda9f4dfebbd8bda9f637b3390726ed9f69bd67fa975232c6cb7a83f53da7eec76fbb (by decide +kernel))
    (s 62 (k 7 11 0x41f573557d13aa1f7debbfd675b6d7b526e332e7607b6df8cdcd6d13aa1fa4fc0f63371db87ec6689ead7657757d9afce6a8d19b81dc2f56346761f2eee0f6dbd5aebbedef739d94d19937ac9b7ddcf6d77b03d93cbb89b6c9d84c61b5cec2f59370bd84d9d6e7bab5d5edbef647576e53725b (by decide +kernel))
    (s 80 (k 7 12 0x42e96685ea56cabb39a83ab39935d6e8b2a6e07b21b7beaa763369ba07b0bb2edcc748bf0bd4adc8681eb3fd4f42e2edc8759fe3db96dc2f5ef4f7e4b187527e95b46d90752352654ece67de957edb641d96ee37e83e2dbacdc0f52373db3ce907eb3f5dda2da4692dca75534a760be89b98daf6e33b25a1741e7dcc9d54fc2e93c9b9ef71db (by decide +kernel))
    (s 68 (k 7 12 0xf3ac9a6bafbd9ad35dbedc276675b6d1b6fbd46fad69acb1da3fca682daf6cbba83d5edd9658eaeea3dcce85d2db64ebefe3b731b7decd654f9bf53f68dfb6ecc696dae6e5bb07d7dd1db8cddc750bab5a936818f3a85f85e996d53745d42fb276eb6c9d16fae696da56c9be79d37e9e617daa754f16ee0bab3b53ea1ee1728f59365db53e9e653e9bee0bea9db1fbeee17a9b96b6bdb37eccfe3fb17b7dcb591b73db (by decide +kernel))
    (k 7 14 0x217aa5d40dce74bb68da5b327473b29f64da9f20d8e7653e9bd20d59f42fdd63cdb26bcdc17673ea9917ac9b2cdc27593327723641faeecb74f36c9937b09bbcdde76cb4f62cdc96e0ba8dda2ed761cdca6e47a8dfaefc3f5f74165edccf6174b6e136fbdaeeca7e7b236d5371fd85cf7a13a6f9f72c6d93731b8eeb2628e9e62dfb267ddd26d2b6fbd5ac91d5afc5f60b1e7d4fae7b5ac4db9edaef4dfa9ff49faa757765bb84ea4fd67735db6fa2f56b4f6e1768db8ceb3e51ea965dda1754f70ba5b6b9b (by decide +kernel))))))
    (s 134 (s 90 (k 7 12 0x20bab9d9eda7fd1fb03d3eda8ee7bb31fa5ec9e51e986e536f7b9ded4638fc67d3fea390fa838cbe71937681d40eabfcb36a5d4dc71b47da8f607abd93767db58dc2f5e71f658ebbf6174f6cb36b9a73eb1d84da476536afd39ec7e85cb1f43ecf6d0b719b53dc2f567e73d58fd5f57bf3ba5b416def21e53db6f63fa69bbcea1e77eac6e3f40ee3fa77b51dcc76333bfd6fa8fb5eec0e37db6f6a347ed37689b (by decide +kernel))
    (s 70 (k 8 14 0x4f76ebb2d8f3ec79df6f3a83aefa0f3de87da8f607ebda97b61a77695d51c93fa5fbdea8dc4f54740fe77576e7bb4ba5b6fbb38ea47d33b23f48ea4ecc7691d5cd81b82de0758ba91b45eabfd3f2665cdbbf5ef4a7d47a99a0b717a1f693d67d2da774a7e77b17b7ddce6e4ba89d5cd17b5cea2ecdfb47f5deb6ed33699d82fca677ec5ee1f6cfd82cf3a47723d9deaf694dbeee63693d5bd13d51cb7f94fc5e87dd1f63f36e49eb161efaef6ab695ba6ecde51dc8ee136efd94fb1750f741d7dd41d5cf9e6d0f4f6d27ac597742e6dda6760b687d9bd03f57c93947719b (by decide +kernel))
    (s 125 (s 65 (k 6 9 0x4a7653a93b94e96f53fe93b9ddc4f60b47667dc17633b2df58da8e89d17b99ed3f60bb51f9dd61b9ed29b77eaa682ea6ee63705d51d3da33723b (by decide +kernel))
    (k 8 14 0x119d5bfce76334ee5ed17b4fed1fd4b2c767724765b6bd96f729b81ecee8cfaf7563ebba63737d82fcf69dd6bd96da2757b729b91dd1f527ef7f5bed1e49fd2ece3a93f82d9576cba93b5ed69ba3ed4767748ee07b3b97b2ded2ba7bf5ed03f39cbb97baa9b49ddd6d6faa596fac596fb05ba3d6bb83d2db5beadf59f2df58ba45f2dc93b9ddadf65b729b4feaded2e96ee7ba9ba9b6cfda4d37b8edd1f65bf3ba2f739b67ecb63bc85a53ab1f82c71f5cc93b8cd9e6e0fb47f4ffbdf67b33ed63b03f5bda7f607f47d49dc16e07b3396fe9f99fa9fda3da4ee3b717927b51f24eadebadca7663416c93b37d5bdcf6e4766fb (by decide +kernel)))
    (s 65 (k 7 12 0x5cecb76d352fd772164cfae698dd7f537f13d8dd0398b73bd8bfc4e77dd37533ab1b85dce6d4fa8b89babd933729b4ceacfd4728f54fa93b43d3bb9aeb3ed8baefa1345ee63b21a1348ee1f665d84ea27cbb65dd49ea665cc7db32ea4f5332e63ede36c7b65dd5ce9f6ccba5d84b775b54ec2754f226d47b03927266ed3b21a73296cab739d8bfabf52729ee97b21a67733d8fd09b36dcd7527227ccba99b81ea96e5b73bda5e987d7342ecc3ab1f5cec86e6769fd52c89d98fa9658dcf6d0b719b (by decide +kernel))
    (k 7 12 0x25bab9f5decb7ed34b751fabbb1364dd5ed69b4cdd5f527eaf90bb2db5cdcc6ee7b81ae7b8195f725d95d27aaf6a7d44fd1f533731f31ea46d734b6d63a91f81dce6d4fa71f5ccb9d4ada265ee95749b689d36da66e5366dd4cfcf750b719b5cea66a0ea2fd332576a3f25b94d96f683b178df741d8bd5fb8beb176cf60692dd2ecb3a89947ab9b9bdce6d73b19b91ec9753349763b6efd8bdce6e3328f57748f533e8ba9f6a3d3efa662afcb6a0dadf647496e2f4a6e1f679b (by decide +kernel))))))
    (s 132 (s 146 (k 7 13 0x67ec2e46f987503a8dfbcda4f4dbf3591bf29b3aeca635fbde83ecae3afca66ddc0f60b69db38dccf51baa9b91ed97cdbb29b4ec9bbb6fa77537f23d94d4fb5debde95dd0edcfa61f4ecbbd7bc8df94dcd6cc3a8dd46e996e9f69ba17695b96e9b7d53a75f9aeca6d1b6b9ba6e8f7647f2facb695d30dc77687f19933b19f85d9d6dcfb1fa17b03b4edae766ba41baaebef6bbe8db64c95b94d9f6d2bb1df4cecb6d3b3ee3bebef537719907705d91d5df81f9b7e6b4a753348fdf7577d37b05f96da56d1b6c5b (by decide +kernel))
    (s 140 (k 7 12 0x135d4efd3696d35d46fd174fbac5b1bf6da6b69db5ce9964ec8d93ba83d5acb1b3edd36d8bb39f58ecdee3b773d35d21a5fa6bfa4dcb6e1768dd4ecb1d89ea276db68db73ea4ebecf3d38f9f6b6da76e6b735d96dcbf6ff29e9bd1db99dd5763bf2fda6dd37527aa3a3b71dda6c49bc9d9df65b537caba6b90339e5ad1db3adc7761f71fb (by decide +kernel))
    (k 8 12 0x267b07f8fcf7d8efbeed0bb35993f35db2ed16d1b6c9d46cc9d73d35baed98766b5b760b6bdb73ebee4ec65d3bc9d993705acbb35d94da36e9b6bbd91eccee3f58753742ee5b6bdd7dd1fd5ed0fb46fdb757beb5b5eeb9fd6b2f7577ae7b46dcd6d9fb29aa7b17a176bdf82da6f56f50e59eb1e85dcb6d13731b8eea7696d21d96fcc6e63b31d6dec7ee1f683b63ec8f60766ff7dda6f56fe6dd9ad2bd91fd77e57b2db4adabee07a6df4aca3b46db16e6ba7df91ecafefb48f6bb72bdaefc16efbb2bdb6dcd6d1b755d5ac6df57eace3bd31da7dd8646dd36e57a83ac3b079cf6fb96b27f4db4d695eabfd3f2ce4ada36e5b6b9b (by decide +kernel))))
    (s 140 (k 6 10 0x4f7673b51a3ba89fccd9b6d1babbd44db16a8fa9f53b42ecabac5a8ba89b46eae6e7b70bd5aece7e7b73dd9cfcfe98fd46f0b6c5da8fc0f617665d26fa364ed3dbd6da06d3bb21b (by decide +kernel))
    (s 152 (k 8 12 0xc9d94cbdd37fa0e7bec2e64dc776a3f45a5370bd96fa0f4df2f6d37b1db85ebde46da66d2b721d85eb26e17a99b30eaf76cb75194fa59f9edce6d2bb45d5edca6d43681d9cfca696ea0696ec86d336c5b73ee169cea17d2b6b5d73fa06e7bf3fdb4d51a2fb39b8eda7f56742f48b3beddfabbd2de9de9cdc5ed2b72db5decfe93c85d87fda6e1fb17daffc9eea3771d39eaee02dda7e97a6fd5ddde6d63b29ba2dc2f6d3f27fa5d79d8bfaeee5b699d5ad2bd53fde6e9f2ef59f33f6cf723d58dc5ee736bdb44da07673a81da2d976e7be95d46d97758bb0b92b721a5b6b9b (by decide +kernel))
    (s 144 (k 5 9 0x133aa7a57f079734b766f4b763bab9abb761fbcd2bb96ec1ed8b6c9d48faef58b4b7d33ac993b759b5cd25b (by decide +kernel))
    (s 148 (k 7 12 0x96ea7685ed5650f97751b2e6db7ac5b77ea37d3b496e3bac5d4ed916ebb75dd48ed875131a6ebbf2d98b66db59ea77d3727e58ea9ed17a9994f41f56fb45a734aee5bafbb9eda86d23a6dd4edd77cd3a65abbea1b92daf6ebbb4fd37e8a6bcd45d48d1d9136a19f7689d53dcf6c83b59f7de9b7d236a7d2efd77e3b6c5b31ea37e5b2e6f1ba91d5cea36ce3b1dbaeda476bbf1d8db66fdc0cc9893276e4b695b (by decide +kernel))
    (k 7 11 0x8eebefe572e76f36c5f5ced376bb316eab70bd5aca7917ab7f73ec9eebbac5b8bda9f58ba91f5cd2df8bdbbee37b23abbf2dd5cd45a2f72bb2cec0f503689f50c89d5dea9e20dd162eea46e3b256df773db2cecf7483639d48dc76a8eaf7d1b286d73167573567e5be95f96edc6d2ba6dacfa8dbaedb16e4b739f (by decide +kernel)))))))))
    (s 119 (s 136 (s 135 (k 7 14 0x1efb25903b15b7becd6defb05a4b4567becd6e2bb35afb68db5cea5752f5be81d75b4aea5eb7ca9a8b689d40faa6baed164adce6d47aa7953227e2b701d5cca3d4bc81fa0eaa6d13705db6edd6d73a85b4ad936d93b21973b19913206eefb3fa2b4d6e73b45f42c95b3edcd7673b03aebe95b44eaa6d1b73db44eaa653cc3f44e9ff54370bd4bda9e59daf6e7ba89f8afb165aec9641ebeed4fb3dd44db0ee1772db (by decide +kernel))
    (s 138 (k 7 13 0x103ac5f73edf7cf3506aeea0682da26d73b41d5acdbd40fc16d1364db90e87650fc0692c79d7dedf6defb5dda4c45b9aca1bb6dd27503f21a9fb37ba0cb5f81eb9ee17b25a57567e733eee7b67db5cea265cea6f51375db7dedb6dcfb35b62e9a7d732269ad3df80e9a7cfbe7fd5cda7f537226ebb631b5ceb1651ec5e82c89b40dcf7513ea9b46dc974fbf03d91fcaf5f77059f7b59d82d9f751b701b98c89b7bea27603725a63286d7b739d54d31f51ea376bbf59d5edaa69eda26d734d758b72db (by decide +kernel))
    (s 123 (k 7 9 0x89d53fa2750ba6fa7b69fb9eedcf5134f64fdb6ed53a65db9fc375136dbd7dd3db4fdd07543b23b9dec16d07b3df97ea26df76a7b61dc376e7e77f9ae9f7e6ba8db7dec36d1371bd7dd4fb6dead7db7b05b4be96feefec79f773db51da2756bf37f81ec16e73ac3f51d2ff8dcfbba4ecc6a2fc969bec07d53a95b53ead644dcf6e4769bb (by decide +kernel))
    (k 8 12 0xc5d96fc369aeb3e62c8dd8cea8febbab3b9edc06db7a97d41ca7f53ec7ee47b01b59da5f513acff5ada8ee1b68bd4bec8e96ca7bcbe98fed725fd6b6b3f91ed3f517723d53d9cf563a63f43c97b5ada6ee17739d97fb1667c8dd5ed45b62ecb6d47a59d80fd8f68b226d37749f62c7fd3feac6d8b58f68bac9b53da0ee7b6fbb8ddad767be89f4aea8e9dec6e91d3db3ad23d8cd3df44dc06d3fac3f54eadfe93a8392f6a5d48c9fb45db9f5072862cfc6766b6a3b67dcf75f7b0db5aebee3eda8fd671f7617b0df44ecf6d6b729d82cb7d4fd3db7ddad772fa6bb7dedbee47b0bb92da6ed636b7d7dfc9651fa8f53faa3a9f73dd92da2ed8b703b (by decide +kernel)))))
    (s 134 (s 135 (k 7 9 0x4c76335b757328f523739b53ecefd87f1fd62cdbb82da8f533ab3b6dfa8f627e79d6dda2f5473eed6f67fd51eaa644db27677ea7b61dca6e37aaff62ea9e96db0f677717b58eade9dea9fd87689d29cb1d4cfd2f54f67bb4aea9e5bdc6e59dc5760746f65b71f947723b (by decide +kernel))
    (s 141 (s 140 (k 6 9 0x98ede7d534df663536e67ab1f53ccfa7773dd51cdba6b733da8fabf66729ed7bb15b67d23b8aeac7e5ba85d5ed33b8ad1f94f69bd51ccfb97dabf52ff6b94ff31da6fd3770f77bdb5dad6ec7b51aa755e99dcef6072a757b6afa9f70bb (by decide +kernel))
    (k 7 14 0x131d97ec86e2fa99a93f2dd98dda767bf2594fa99a93751daed2da6367dd53d3dda7c99b90da5ee47737dc4ec8ee77b3bdb5fdc6edbb3ba9b735a6bb6df48cb9a5b72fd9bdcb765ff79fa0dce6e77b0b963b2fba7ed77677723b90dcb7547f3dd44faced67aa3937731b5add2767bf23f8bd49d97dc5f64757765f731b8be9df65b4bee736fbb81ec2f55f74ff59eabfe3f4b69edc8f65f1fe7dec2e53dad764340f4fbaafbaedac6d3771fd81d2d9136c9b (by decide +kernel)))
    (s 123 (k 5 7 0x4bf677aa5d81db6f57b729b85ecc76434bed6b6a7d61fabf5b76c9b81ea6f6176c3a4fb1f9b7705b (by decide +kernel))
    (s 138 (k 7 12 0x81ea97d47a7df51ea96ec76a5d52ea163eddb6e6352765328f673a89b6dece63fdc66d1b6a3d63d27a67ac7a17b57b42da2f667f2798f45f4b7b29b51dcb6d7b51f627f29f81dbeed4fadbda4ed3e85dccee5faf3f85cdba5b70bd94cfbb80eaf7493727d19dd9fdf7aa7aa3725a47697b85ec8e90fc5f663749fa0ec87e632e6e07a8fd3cd71bb6ed36d73b35b81ebeed73b35dc4d2fdb8da26e5b70bd8bd2fa6f689d48cb9a83739ba4ec8fcfbab9a9b68bd9adc8f69f3fe5cca5a63506e336b5b (by decide +kernel))
    (k 7 11 0x48f62752fe27b23ab76c3d53fb169dda6f6ff2bf6d3697d5ad3db85dbef697b21993721d51d61f51ed3ee4fb4fa774f6e476c3d7dea0ee43b3da0b22ecf7a8b9476cfb4feca75f7683f7dea3e3eca3b3eeacedf7ab58d3f21daeca5b94e9a7673665f4ac91b48eb27df74e76332d6cfb69bb58da67647afbb51fca7643417d176c5b8fec9e9cfcd767b48fe03705d99ed5e63d3bb61ec9ee0bac9a27729bc0e957d33a979471f6d73466d13703b (by decide +kernel))))))
    (s 130 (s 135 (k 7 9 0x1af647f1395fedbf98ea27d13ab7b4efa27543689d41fc2f6571bed7ba9d9436a7b61dae765ba8dae7196e53b4fb40eae7e87a6594fa41b4adcf6e4fb39f9ceca6e7bf01917adbd89d6fb9bd31b44daced03ac3a53ab7b89f9af6b7a7bb91dc7f587f2bb17ed6fdef2bf6a748e3fdcf7697f15a4f47edb76a3b (by decide +kernel))
    (s 123 (k 6 10 0x89d53f9cf533f2595fedbb85ea0fe53abdf50cdba1748ee47b25f81da6ed6bb25a3fefba43b23f81da8ed13b31f80cb5f4dfca7647ebdf46eae6d3f6c9d8ffcefe1747f57b48ed4f723d81fb6f64747ed476c3b (by decide +kernel))
    (k 7 12 0x30f64fea393bec5d96dcf7547ac5f67d23b92ec2ee73ea1d44d6df5eed66d73466e3fb23947e9dd22da3759fb3df62d2db92ea47d3b695b45ec6638ed77e4b66db63ed5e92ea46d7b729ba6ecb634ed67e4ba91b4edc86e0771fd81c89f40fae763fb03913681f26dcf7d13b31f2cea27e63e5dbaed2db44ec6680c4df40ea27e7b687d41ca3f62da76d8bb29f98eae7633681b46da27633b9d86b689da2fd6650ea5f513731b80c4db4bec0e44fcf6d7b715b (by decide +kernel))))
    (s 138 (k 8 13 0x14ba7df91ebee3bfa6e50db6f4d748fd7bf23d9ada36cfba7dd4ec9bd5edad6e6baa3f7bc8794372fd9efcc65efc8f66b68db44d9f74b31f7643679bacf9a74d3a9bb4eea1e7bc89b3aea8fd6345fe7bb59f58d23baceac644dad6e7bae7f6debde51d23b10edc7c5ba7da47f59b51e9a6d1368dbaced363cdd26d7bb3591be77d91ebee4dda86ccba9dd5ada862cdaf766babdab36a1f43eac65add67647f0fa6bebd91b689b90e9e6e73721d5aecd6cfbf35d46dae6e97a9df90fd6751b276afed669edc8fdf7aa798748fe9b749b3eea27513a2db9fecce97c7dbacdaf6e67b23d79d6bb91ea975e774bb99eb6ee6b719b (by decide +kernel))
    (s 135 (k 7 11 0x25751bf4fd3bd1993b6bd8c3a97a53f7dadb516cbba7794b516bec9df6dedf751bedbd4edce6e53a9dfbaddb6defa95987edb97b735b51eace61d61d3bd1987b6fbd44eaced0b6b3d51cfb92f735db4eca6e77b21b81dcef4ef56f72f61644dcef6336dbd94fb0f62f735a9f739ba6dc5f687b4fa2f4a691d17da7d3bb90d9774cbb69faacc983b723d3ec9daa3745d46da56d5fadbf91eccfe4b45e59db0e5ed9f753b5d65eed46e6b73db (by decide +kernel))
    (s 141 (k 8 12 0x121d5ec9da67b73d90fd3ed2f739d46dc8fe63b29993731da4ece6df7749da8c7dd5cd39b81e9f7e43719b57ec8698d4bf64fce7537f4fa6f685d94ea86df7749d46c9da9b466e8b6dbd51d4ff9bec5f5f76bdd9bfe5ea7d23b4dd9b76432f68cdc96e93b39947a89a93f5db51ed3fd3fb33b92c97b85ec5e8becbe9bdabf5e7f03937ea38d7abdf59dc8ed6b699d3efa2646ead618dccf56b166e93e97d3ef9f7673759da8daf6e9bb23a9fb3bb90dc66d4fb5df59ecefe17b2faaf685b91e9f745367ddbddabed93689d18d2fd2cdd3746316642dd27e93a95a5340ee67b5daa326ff27a5baa357641daf6df773db (by decide +kernel))
    (k 7 13 0x297b1f93bb3da1771fd61ed67617729b9ced27d7b466e33b4f8fbf21b91ea8fd6347fd3bb4da97b39b8cd9b769b297523276e43735b9aeca658ea6fe3ff23b59ea2e8cfd3ea5ec864ec4bd9ced4ed6369bb85dc96d6ba9bf91fa674fbe89ab3a89f18dda76dbb39b2cdd27cfbab190f2f6e9fb35b8cdcdf587b23b93d23da7da5f517ae7b3eeae65adceee4373db81dc8f5b7adbd92ecd661dc8ee3f6f7b (by decide +kernel))))))))
    (s 121 (s 132 (s 69 (s 128 (k 6 10 0x81eabe42d03d42d37b5eec764ceaf7d0764ddaac6392f6bdd35ea5e28fa669ada36e33693d4feaf6df7703d57cc9b93ec2e5eec868cdc774ff236a3edeed47b6bb57ec2ee6b6e7b (by decide +kernel))
    (k 7 12 0x93ecd765f719f86d03d90d19fb2ec87d47436e8f721d43c83d51da76abea5755f693a37afba33ee7b53dccee6bab995fae7a63729b96ea3765ba8d93b1c6c9babdf4ec89ba4ea7751b4d6d7b1f6e3369bdc8cb5f64cfba57aa3fc0ea9f4c772fb8cdc36e97a8dd8cdbee82cb9b8ada9f49ba9bb4dea9e32dc8762721e3edc4f513719f53e9c699ecafd37256d53ab3913731b81eabe49cb9b85da67547e8df96ea4e7dda8f54f247657a8df4adabee0b6c5b (by decide +kernel)))
    (s 58 (k 7 12 0x4cf5ef42e5ae9968ee9c6d1b50fcfbab5f8ad27b85d01ba6eaf751bf058cba77a9b70bd96da56ccbb05a5bea9d46da26e6366dd3eca9d85d1db57ea57c73a5195368db5cda8f55f40f57b2f760751ed9f749da5ed36e5ff37a03703d93ecb6a4dcb76934aee2b703d8dc97d4cc9395f70bba4ed275cf516d07b03f73d1db51ea27e5b733b8cda4f60be6ff96ec1654ecb68cda0ed5fa95d96fa8ed1b6c5b (by decide +kernel))
    (s 47 (s 190 (k 6 10 0x86ec57d13b2dd8adae68aecc6cf7adba03735b51ec067deae6e4f701d5cd0bb3eeb1f513697d38dc6f6cbecfb8dec06e8fb2fa4f51f657715b61ea8e95fc6e58eb6ee67697d49d0bb8cdabf51b28f55f2fedb7afbb82cc5b (by decide +kernel))
    (k 8 14 0x2e7637b01f51ec56c9bb6b9cf4ced67b0bb7dea4f52f727b2adaff59339e8dec07e2b24f61bebda3b4cee336fbd44ea568efaf64bdc9ed63ab3a17663b6de9ee59cafd5ff9be2dc97927671b83ebde35fb3e44c5bd95f9ee57face4aea8ed27689d4eda36d5fa93d7dda3761bf19b82cc5b89ec5e67ec0695ec56db7b33b8cdc6f633f05947ac79f76c5b8aec0752ff1db8aec67e9b6c5d96dc9ecf7b03d49dace85de4ed4fab9f98d01a03a7fb46d43f8eec07e5ba95f98dc2ed13b31f5cd01a4f67dd38d47d67dd3760370dda4d15bb5e9f75b7733b57eacfe17719b57ed5696c83d46d19b99ec37df770598b7a9b (by decide +kernel)))
    (s 36 (s 190 (k 7 11 0x5b7537f0ba4f52751beafd5adb261ceb2673dcd6e07b2dd4bdc5681ea5e8ad6db4dfc0765ba97b44ead6d934d6e1b6e7d4decd686d9df61bb2db73c89b98da4f51bf35f93d0b973737d9ad01f44ea9ea2ec06d3b4cee07a5dd39c8992f70bb86ec0e73d2d97b456e336c7da4c93f51ec0ed1ba6dd58da9e96dc8f633237d5f6c5b (by decide +kernel))
    (k 8 15 0x14fac7f51c7dd46c97b67ea5fd7f3ee8aec66e83b1991b24ee93715d8cec76e33b4db8ceb1658ea6ee1b703b93ec663ee9c6e1bab1f94c9bb94ec0649fb3e46daff63347760b6c5b57d9c766be7bd9afa36e1740f6336e7b31ec2e9aea36e03e97d44ead6d37e8da1b67dd89ea26e336bdb49eb6fcf73ee4beccfdef227653715a1bf23d80dcb761bf31b4bec0e80ec86e03b1db8ad5fb4ddad763bf01f5cd29da6fcb698dc9ee03ab995fb31b85dcbf66f407d4fb0193b4cee07aafa1768dd51fa768adc66d1baa3f93c8dda4da4fd1baa3f81daff63341657dc0f4f7abff41c95d46da8ed5f4b6d8b793b (by decide +kernel)))
    (s 179 (k 7 13 0x19fa97f8ccfb947abfb43eb3f52f6b397facf947703b85ea3680fcd761b731a37b0398f137513e7d92f719b5eda5f54739ed2ba9bf58fb3e53c5bd62dabee4fa73f82ead64ffbdee5facf93f25ed7fb1bf7bc9fd4bdc675f72c75472fecef749ba3ebfe58ead641fa6e59c8dd51dafee57aa3f67dc0ed2fb35d46faa68cca3b73da9f52ff15d85c4fb97fbfe5aea464bfb3ed8fb23d9ac97b7bc9fb5ed9ef553b0dd4ddac6cf7a9b99f67bd4dca7b2deb16d5f61db (by decide +kernel))
    (k 7 12 0x2376333ee4beafee1bb1998b46762b33e62c77b96da7758b557cc74fe80ea7f57365bb62eae680c77b51ea37e33a83b5cea5ec9b703b7dec16afead766b70db85ea0f54f4cee33723d8cd35f8ced36e036bdb53ea6f507ea78b3436d23a8da036b991bac5b64ec07e6bb0db46ea5e8cd9f6d5f689d9afcc693ec2e5cdc6f6336e7b (by decide +kernel)))))))
    (s 134 (s 138 (s 140 (k 7 12 0x51f69b5463efdb74e367dda8ea96e77b51917297e9f71bda3eccee636b5db5d8194b4bf663791b61eccf663671d52d9274fb76db41db0f6db2bf55fa93b59eabe4bda4f51be79d58dbef537137d136a3b3eda074e31ff5272c63edb1652dd26d0bb81913a85a636b5d94ea0ed13a97b3eda1754b6a7b7de92653ead6e4347f50b24e6deabee67689d49e9f6d476b9b (by decide +kernel))
    (k 8 11 0x26ba79d52fa4690dde76dbaa7913739b53e9de9dfa4e45eabee636a5d85faa646d3bd99fc5e5fdcd74fff21d94d0bb80eca646dad6e976b9d48d35da4fae65fda47553a8dabff35a636c9ba0dad74d3ea7d2ccc594b689d48dce7e6ba89f5af9a7d1ba91b38ea96e53689d5fc8dd64dcc6e5b72bda7ecefe6770bda3fd6f69f4eee834b6e73e8dda8fd1f6dbf519376a3d89ca9b85d31b3becefd23aa5a5b693a536fbbbcecd76cfeb5d9ddd26ea3407d53b21bb6ecd6b3fa9f58bf4bda7fcd6e77717d9fd4bda7dd46e53723b (by decide +kernel)))
    (s 141 (s 140 (k 7 11 0x23faa7f3efcdf54f296d7352754f4e7ea31f7e93b3795faa7b52dce7683b51b5cdceed63acf95fab1a67f0b99f4bed9fab194bf37baaecefe5b4176a371fbb6dc2f66f4c6e07a8bfa4eae65ffceed4bb7df53ed9ed4bb31917769b97ea976634eee5b723d9efd2f6cf596e0b1f7573506ea374fb (by decide +kernel))
    (k 7 13 0x85eb1662ecf761775db99ed3f66f749f3fea6e91fcf6ea3701f8eecb76db6fbd62fcd62fdaa766b3ef60b316ecf6a9d9ad05d62dd3f61768bb85ec17e17ac9b85ecd662cbfb9ddc7f65b4dfd1bb0ba976b5f8bed3eaacb9da0dcb6b6ed0769f737b5fda2763be91a0b72dd7ddd46e736c9d4ce9e7693e999376a9aa374bd96d0bb90db3f52f1bf667f2dd8bda9765be7790b2be4cdafee47b51f7ddc2f66b2bfd93731b (by decide +kernel)))
    (s 129 (k 7 12 0x11dd4deb169ac8dd4cfd46e47701fa7ecd76835b6d2fabfa77741d5ffd47e3f705d8edce6e0ba5fb27eafd5fd2bd9fdd9ee83ac3aa373fd82fa2eed7a99f61d41a6bb0b96b763b5fead68edcdf60f2d766fe9fba3eabed9f24f55354662d35a7f73bb94da4f677ab1b49ed46e8fb2dd8fdc2ed93aa9b90da2f573f4fd9dfa0edb7aa3fa8f97f50728fd9f69bd54d0bb44dc2f69fecfd94d41ba7ec765feb6e51d6db99da4ee3bb39d9dfad7d4b633d40eceecfb6b1b4cede766f4ced8b719b (by decide +kernel))
    (k 6 9 0x20faa9a77b2b94ff19b3feabe5fd47fbfeda697dc2ed87aa3d57c99b4dea5fd0729ee57b33d37dc87667f35d4dd41b3eddaf527b37b42ed06e97266d7f693d57d0bf44eca69cfcd6d4fb0bd41daa6d9371fd80fc7f6a3b4b95f729b85ec86d6b6f7b (by decide +kernel)))))
    (s 130 (k 8 13 0x4076632f753b466d7bb71abb36fe03ac3abbb01f45dacfe03ac598f689d98fce65edcfed13b59f64cb994fac5f9cdd77653681d5ed19b95dce76632776336b9a43715ba0ea7fd37aa197326754f256e43723d90c99f5acdbb85eb1663da27643a99b91ec869cdc07d7b6f7b93e96757b287e57b0b92b739f93ec2e4afca6e7b739d85cb9b59ecffd13abdfa9eaf7e4326ee73abdf46dd46e9fb5398feb5d59fce757b73fb93dc87617701baeeca7e27afbaa74fe9cdb6eaceb6eaefd6767372bb62db6f68babdba9fd1757bf2bb90d19b8dda475734e7e4350f58b4a6d6bb29f5cec86e3f671d8eee47e83b6db41dcde90eae6e33703b (by decide +kernel))
    (s 138 (k 8 11 0x9bd26fcf7d3b527567b35b46dcd76672274f3a898ff6b3d5ec8db5ada774ffeb3d9afa36d9374bb35ed2fd67b3bb8bea9f677727d8bd4bb3ddc9f6e7f7daf71e76fb5ce9ddc9f4ff23662d4bb45db9ed47a8bf50ed27d8f733d6dd9a7693e8997b6fbb5ceb2650e9f7d37b3db5aec76d67b4dd0eda36e9367bd63fad756768dd4fdb6e9add0f67bb35b93d3dd4ddc86d43b59f44ea8646d49b9eece6d7b723bc4ed6646d59d9edcf76b3ebdb3ee947d634e7e9b749f3eeb0fe67486ed7abddbcfdae5adb0e4feaf663d4fb6decf646c9d97b4cee6b719b (by decide +kernel))
    (s 141 (k 7 11 0x22fabff91cfbabbabdda8dcc6e17b29b90ca5d28fac6a4fce7ea34868cdcef693b3b90b737d8cd1fb5fed2e8ccafba2dacf60748fcfba9b91b1f7537486d1bb23d4ddaf6ea374fd81ecdee17703d8bcfbdb8c9ddaed966d33aaf92b739d5edb2756748fe9fb23f9bdd26e4f703d3eec0e6dc1df9ced162cdd26cfbb39fa8cbdb90d19b9edc2f58bb55b5ffd27617f27a6f717d5ecfbb9fec0f6a3e9bbaeeb16e93b51abb49ee4771db (by decide +kernel))
    (s 129 (k 7 13 0x64ead65aeb269cedb6cfb751d8fec8e8bd5db46dc8f63355fcf7246acea46aeda476fb739db6da76eb3b23f8ccbdb9dea6fe17b4bb5ffb1764f2e76934d6dcf769da8d19b4cead69dfcfeb4ec864ed33b91dc76d1ba7da67f4fd8ed17b9beb268cc8bb51ec67d8774db5fec9f51b22f56742edcf727d90fc5e9bdcef64f54762f236e9fb21d99dc5e4ddc8ee73aa1d3ecb5d44d877e73a7ddbad966e93733d9adaf699ec86e3373db (by decide +kernel))
    (k 6 10 0x8ceb0f4d71ee45c7fb38c7fd8bfcce6dd9cf6871ff66b75bb9eead7d7f52fe7bb19b85dad76674cf56b4d6e47f3bd9afa7fd8f2d757b713ba8ec8fd7bb37b9afc7ed37b33d99ea5ee476c7d4deaf6d6b6bfa3b6f7b (by decide +kernel))))))))
    (s 115 (s 132 (s 128 (s 142 (k 6 9 0x93e8f7ed3f27d4eecd6d3ba71f94eadec7b6b7d6df9c753bf21b14dd56d0ba9997fb078ef256d93703d85eaced6fb03f51dad6d7fb2fa6bb03f51da175b7719b (by decide +kernel))
    (s 166 (k 7 11 0x5874e3b35f85cb7a9f689a7fab1d4cd49b45ecd6e33769d2aea164cfc66d7b67fd3fed57d934d6ed3b0bb42ec3f6736a3d81dc66cdb769d3feadeaadb2687ec8f5f72eed47b03b8cda76e33b35d5fda7f463527d3fab3a6b725d32c6db6deaf6c83689d5ef93769369fd38c89a6b625ba4eacf53f4d6d13abdbacd9974ef2fe36ea26d2b68db (by decide +kernel))
    (k 7 10 0x14fd83d5df3ef9b7607a95b46dd0f5b7f03a43276df7abba33ab3b57eace4cfa564ecdbb5eddf751bf6ddbec9db8bea37ebb745b4eea3693ed276336bdb8ada1f547edb9672df6abec9afbb559931b6ebb6b3d6dea7ed5fa9f97faa3baeda1f59f4bf547e9fa2f77db46da1f6bba89db6dca6ee7b7dfaed17b4edb6f51bb19967719d4aede6ebf2eed7b735b (by decide +kernel))))
    (s 125 (k 6 9 0x28f52b27f53fa7fb93fccf56fe8bb4bd29d3eea5644d33b51db6ed53acf9772e7e87ab7a4f496e8fb2dd51fc56e3bb33b8cdc0ee17b53d9fcdb92b4c6e4b29f4dbb3391367da336bdb (by decide +kernel))
    (s 130 (k 6 8 0x46ed5689ec2e6dedb6d1bb55b8fdd4f68736f627689d5eed364adc2ee6368dda7cbbd3bdc7f6172fed2bf03d59c93d4ecdbb38dc96d47b1ffa9fc0e89cbdd8ddcdf66354f62f4e6e17719b (by decide +kernel))
    (k 7 13 0x2cf667b19d8adc6f66728fe3f6dbba9ea8e8dfc9763f48ee6bb25f54eade98dcced7774fd5fd25f5fea57db7b35913731b6dec865dfc66e17733d89d13d5cdcd7547b2dd90fa8e5ddcd765b2c6e8f68bd9afc8765b70bb4eea2fd13ab9a3b665d5efcb6e67735d46fccfd3ba89fa6ed27e6b1f6d47715b8cda37633ab1d8cfc9e2ada6754718ee53a9df5bda8f577e9391b67db49ea7e4bd5fd28f9d667c6dd94da76ce371dd94fae6d03b1b97ff0bf5fec1e94da56e4b703b (by decide +kernel)))))
    (s 130 (s 141 (k 6 10 0x13fabdd8bcc5d34d21d8edc97523703b45da2f543e9dd5bdd1f64bec5f8ad1f93f6af9b7725d90ea77d5f29e62da5754f2e6d3baa7a336bbb8becf7e4b4876336a3b (by decide +kernel))
    (k 7 11 0x203ab3a4ba93b9dc8dd62d27aa7743d49cbbf9cec7e94cb3b95dcaf627743da1ec5fd076bbf95ec06a7ea075b745ee6372bd92dacee43b29a734afd2770bb88ea5767bec5a53f13b5cec87517ec5b88ece69edcaee77b0bf90fb3f543e6ddaef9b76e372198b739bb0ed47e732df617316aedca6e4b69fdabc81d51dc7770be89d5ed9b6d3bab9a43719b81dcc7603a79a57b31f80c89bacdaf7617a81f5ed3db9eea86e035c750348662dce6eafb5df90cbdd98dca6df7aa7a33715b (by decide +kernel)))
    (s 136 (s 129 (s 142 (k 6 10 0x243b0b977ac5a17a89f62d0bd49da8f577663bafdc2f58b1efd2748771b167e43b77b42d5fb5ceaa6a4d71b3adaa771fe5bf85c8bd90db3ed47b19a1722f553687b (by decide +kernel))
    (k 7 11 0xa0ece6bad35f8ad49da1cb1d93dcff56f725f89ec07e4b4d6cc7b0ba03f27d5bd0ba4b66dbaedcff6bbf33da1d5df37daa74dfe85a2b719dbafaffcc7a87abff179b7713a6b68db9cec67e67ac5b45ead685dd5f667287667f39b8ad21953675d94cb7f92ead685dac750b2574df6a9b26dae766ba81903b39b8cd91f4ab42ed63a51abfe75a532ded63aa598b67dba4ea064ac89d54dd8f6275b69adaa750b68db9ed90754b22692d1999fb29ab3e91917acff8bca5b62da8f5f7eb597372db (by decide +kernel)))
    (k 6 8 0x36f66bf7df46fa575b7f3db8beb6fe47456d67abbf44eb6ee67f31d99faef6e3f2df95dc3ee57b71d3adaef54721ee376ffbafeb6fe67ea9d9fdccf517f2bfa2ec5ee376fbb (by decide +kernel)))
    (s 138 (k 7 12 0x121d4ffaf75f7719d46cbdf5dda77577e93a77ab7a6b28ed77abdb8cecd651fbef52769fb8eedcfd4bb1dad7a8dd9ddcd6cd7735d8ec97b9aec76a3da2ee0768dd8ceade16e9a63ed33facfcd7d1b703b9decd7e77a7dbaeea2ee6bb2796b749d9dfc67d4f713b3dea376976bba93b73a4babfb9ed19a77723b59da5f4b3aa3b7df9e7593527513b35b5ec8db9eeaf68cdccecf3ac9a7346692db2766bec5a2f6dbb (by decide +kernel))
    (s 135 (k 8 14 0x4aea37cd7a9793b697d5eda375b7a9dba2db6f5674e768ba69d9cddf6d1b697d52d45afb36f5675b6d3b75fdbccbbf44ec6659daf6e6b717d6dea2ea7dc87e9fb75fa2cdbf45cb3a6b677d4ada2f633ab195f28e6ddacecfe957e9fa6bb51edcee0766db45edc69cecd6ed3b4592b68db4aed3f4ef721d81fc66e6bb39f44da76cabb33d4bdcc65dfc675676bdba6da2f617b21d93d23a07719d3ec8b9b774fb81e9afdb7b0ba4725ee4b6dbd81ea56e6b2cf5b725f6e74bfd776bdb99da8f47ff89f9dedcedb7a8dd5ddcc6e2f73db (by decide +kernel))
    (s 142 (k 7 11 0x16bb3bf62ed2ee7bb27b92ead69fddb76e3a6d92b55ed7b4ced6fa95f9ad57f4aecd627da5762fb35b3dda6757b775b5fec9fd7fb0bb99eb16d7fb33f5acbfd51dadeebb66fd9ac5b8db55fedba95d9ad57b8ceaf6e67735d51dd46d6bb3bda1d17b9aed0f67774fb5aeaffeafebda67721b (by decide +kernel))
    (k 8 11 0x2f769fb37b8cf9f7633f4ffa7ece6d7fb4fa67721b8cebefedbb2197fb13b99dc5e94dc87677ac5a4f45ed77b4ff48e9b7d3b2fee1775df85eccfe17b37b64ec87e7766bb90eca691d4fd85da5ee4b721d31c47d31d49f99eaf6e47b3ba43719b16ed2fd7ba958df68591b721daeed1e9ddc8e5bdc9f6772bf4fbea597353ee43f4fd99dad685dcf6e7fb33a77b23b64ed5f65370bb93ec4ed23ab9a2f67bd50fae76fb713d8bd19917775ba7ec97e4f4cf633773daed17b89d39b83ec97d47adbda5c91b8bdd46ebbb4d97b2d7653e69d9cda46cfbb4df9eca5b9eeae6e43735b (by decide +kernel))))))))
    (s 130 (k 7 12 0x217a93f43cc7a4ba9df92e9fed3771fd62faeece7b43a1ba7ff93d9cf503b0d8ff68db4ffae6d43a8992feb9d50c9fb86ea8698ea26d376b5b88ea7fdf7e9dd84d9a760747e86fa764cda6752fb77ac347ea8da5f68767fbacea668ffc2646d9ff6c3f0988fb3dd9bdc7ee4f737d4bcfff7dec2647dcef63f1a7cef2863fda6ed476b9d5acb9d98ea56d33731d84da3f63bb09abbf09d36da56d1baa1b49ea6ee4b6afb (by decide +kernel))
    (s 136 (k 8 11 0x28f4ffeb9f51ea6e44dccf63ff31a8bb4ff9ed25b50eae64bea8e4dc89b5adcdecfbb0996b2d76674074fb75fb43ec1f6634369ddd06d1bb73913f4fa7b4ded93725d51eabe54d6db46fc9757b725d43ecee98dc76d13ac3f54fccf55f733d8ffc9651dcf6e1f701d51ea7e8ffc77663773b98eaf7753496d37731da4d45f9dec96e0f6b5dadec96d7b2bf61f47eafd3bb5aeca6e7b723b54eaa752fec3b9eeaa7d1fa8db91ed7fcff6a3b54e9469dfaa74ff16f66f236ceb72993f68fdafc63fbced8e9bd3bb5aec37e7b4a6d1faa1d37daf6d376fbb (by decide +kernel))
    (s 134 (k 7 10 0x2bf617eafd57ed9ee2bb5fd9cdceee6b67dd44d27b3fed3fd1f27e8efd476bf26fe1728f53f49ee5369bd4fd3bd49ca3b97dbeed47a79f46d1fd51fb16d87aa5f57c97d46c83947735b87da7f5472bf52f28e3ed98f52fe8dd8fec9ed47689b3fea7fd4720ee8fa97a63137667a71b35dd075f71fee53a71907226d376b5b (by decide +kernel))
    (k 7 13 0x237b1d8ffa8da3faa3987e99a674d6d9368dd62ca3d61fcefd87b53b99d35b87dcd767b1ff67bb3591b69b987761d9aea37e7b69ba4b735d44fa3766b4f6d1ba9bb99dc8ee2ba79da8c9bf4deb16e3b6fbb92ecbfe4bb03f5ed29b4dea7e41c97a3b703d5ec9fd37da0e4ceaf60eed9ee9ba9997b126e4b4af4eb68db51ea1683ec9681dc9757b725d57da5ee4777dd9afa576636c9b46ec97eaf24fd7b2a751b47ed2fb25d95fa36d5f70fb4deaf7647e9bf93ea8ecfb725f46ea7fd472e6d6b709b (by decide +kernel)))))))))
    (s 128 (s 98 (s 115 (s 138 (k 6 10 0x2c754ba7df81ea36d1bb45b47d9a751bf59d8cf967e6bb498d3669d54da96e73b19a0b69db34eaff69371994baa9b7fd997553abfb8cd37b (by decide +kernel))
    (s 135 (k 7 11 0x13ba95dbefa37e53b4ff8cd4db94ea76e4b6a5da2edb646dca75ff53f6331b6e53b61a9f197d4bb19b3edd1751b74db28eaa76e366994be8bd34fce7d1b69db9adccf5b7b33d32dc976671deec3733d83dc0f4d7e97a336cbd75c99d5ddcd7607721f4eeaefd6f36ee9f72db (by decide +kernel))
    (s 129 (k 7 11 0x2c3b37a33aa5f4edd37d7fb37f88dbaf643267ebbf69d90cfbb46e9f65ccb5b89ea47d4f5b699dca6d1fa9da9baa5b58d37d5cd11b46eac746375dfa5ea37d63577cdb6bfd83c95b94dc96d4ba6df3ec8d91bb61b46eae6d7fb2ddaed19b9bda7f56f1d7e5bab1b5fed77e9744e46dca6e27abfd89d2194b69db9adc87533e8d91ba99a43a99fb0da76ebba5bfabfcce5ac99d90dae6d2bb57f39ea7e99dad64aeaa6b4dad765b707d4cfc86e5371db (by decide +kernel))
    (k 6 9 0x20fab7d4cfa9645da97563287507a9db5ddd0f4e7a8ff85dc4e91cb7b6dda7767fe65d8cd35b54dcff553f05d77dcb7d53b17963a9fb93da7f4ebe75d94fcb7e0b53f60f1de8eda66ebbb4da5b2c6e436d3b (by decide +kernel)))))
    (s 119 (s 59 (k 8 12 0x8dd94fbefda743e8acdbd87fcd6e6baffd67cdba536fbd88dcb6e9bb5daabf27d4cfad68bd5bb8fd05b46ecd7e5343fe53afbb91eb3edf7ad39e770dd96c8d9ff70dd36c9d91b36f63f6bbd5bd3bb46eabed4bafbf5ad25a5b705bb0da6769bf7ddb4c8da53723d88dd6762fb4df58dc468adbff533ea5d5bcfff67d09d4cfb6ee53711a5b6b5d96fb4e99eb6fe1f6dbd91dcd6e73b0df4ec91f46c8ba43afbf8fed76d336b5a2f416ee76fbd8aec8ee97b2fa5b723d4bfb3ee47a8dd9afc3ee1fa99f94fcb6db76b7d4bd35d4cfa5f54b6b19476ffb91ec3e6decb6e23721d90ea97c7b66da5be8da1fb11a772be86db6f56f276e0b74fb (by decide +kernel))
    (s 50 (k 8 12 0x2bba8df94fca7507739d4cfbcf59f4274eb2966ddca6d47afbf88dcb6d63b11a2b6a3d79fade67cb7d51d0ff6ddc3f5a72c6e6b699d45ec8753375db96e9c690e97e50dd6fe2bb21aab721da1dbeee1fb17b82dd376533ef647446e23b15b4ceb6f6236cfd6dc258f333f643729b96d9074eb66757375991bab1a136dbd58d39b6dec3fda74a6e6b70dd48fa0e9cea36d07aebf53dc5e67eade45db2f543266e0b74fb87eb4e94fa9762b6cbd34c7591b53f667296e53f2db96ec8697ee665cdd666dea37d634e6da7b29b9ada2f62f29753365b93bb3ba3f4b634dadf5632bee0b761b (by decide +kernel))
    (s 167 (k 8 12 0x111d81ccfd96dc1769bedbd96dd0ee07a8595f40f50b2beaddabf59fb2db7dd91ee07aaf9b7b2db11dcb765ba23bb9fcb768772dd96ecb76e7743b2cda9ee13b29a6be8df82ca5a1ba8d963671bbeea77e0ba8dfaedabf623436e0ba79917a9991b74db4febcfd47acfb6dd2db35db4f54f5374d7629dc8e9aed97715a6b33f52fadbb96d9f6e0bab592f34e5aec174f370df36c9da53b11a47b05b96da8f53f236cd768dd34ea37e0b68dd52dac638da3763727f6374a62bdadf4e76c793b20eda7ab5d9adc566decb6cfb653b (by decide +kernel))
    (k 6 9 0x16ba99f3cea96d33b05b86fc37523eb1f52c6db1ee9b696dc1753b735daac49d3cd35d34d9c6c93a99a1bb1b8d3683bc8ec0f46bb91b92dcd76ab705d6dd7fb65ec0e42c69acf66bb42eb6fd1f68db (by decide +kernel)))))
    (s 121 (s 134 (s 95 (k 6 11 0x51f673f2fa37f1bd9ae986d07aa5f37dcced63a8d96b711d8dfc5ee5bb29a3b2c7f13a41f94fcd68ec8db84dc7f58f2a634fa168fe9ded0ba93a1371fd7bdcb760b21763b739d88dc6ee97b2d907a858f34dee07699b (by decide +kernel))
    (k 8 14 0x16fa8b96bb73b58ebeeda7aa7b45ea7e65f9a681c938d76fbd82c83b69ea2f48f73bd5bc23b5bec2765ba47b7ddad76e754756f4ee7dd88ece36b7d82ea7ed1bed396b1aed3fab79a7aa7b82e9c6df7ad3a37b05b41d94ee9f68dd82cb5d4ffc0f5476b78d76d3d4cead6d076b1d82ca3d88ec0e4fdade35d9ff547f6bd9fd2994b27ed4baafb5bc83b57ec17d4f74fb69eca7d5fb1bf9cfc16ec3665b4feabe58eb4ed1bb29f8ed09f8ad4bd97d1bb7ddce7637e8bf8dece7d33705b3bdb6f65f4df6472d6efbb3b963ed3b94ec7684fc568dcfbb94ed77e9fb3bf8dfce6e0b69bb (by decide +kernel)))
    (s 154 (k 7 11 0x69ec47e0b27f60b3df607536cdb6b5db6eb4ecfb665d9bcff943a99f52cc7b94e9d7e0b40f54b66db3ed2db4fea7f5a7eb58efabfb4cdc5f57fea5b4eda97533a9df14fdced43a69f5ae977543685d8cf8a6d3375db69eafe5ac6bb50ecc6e3b6a3d7bfc5651ec26defab9d8adaff4530feaefaff663669d3bc938d7709b4fdd27613f15a2f737d9bea676bf276d7f737d94d4bb9bebdee0768db (by decide +kernel))
    (s 150 (k 7 13 0x175da5cd3f51ea77e2be65d9bf9cf65369d9d7683da7fccea4c8bd4cd5db8ddb6ee53a75f4ff9b74bf1263cea47e53f098eb6b1b48ec17cd3a7da53719d94d4bf8eda66ebbe59d4aca9933ea7d51c75f58daa7637ea5b84ebff63769fba9da875a7b098eb68ba7f66bd98d1ba97f13a5f477da7b4bd8ddca6e936c7b8decde46ea6757f67bd50db6ee9bb47d9bd11b58ea8e5fd29bbadcef69b27769ff3fa3b729a97703b (by decide +kernel))
    (k 8 15 0xa1d65ec46a5ed3fe37f27a13526e9fb09d5fdcfed43a69a33a9394324f6cb6cba17abfd9bdd26d336a9d2cc9596375db63dccf5ef46e99ecff647709b6dda87693157ebb427da7a77faeed4650dabe8ddc5ee7fb55d99dca7653b55b5ffad75a773fd8dfb1e5cd23b99ec66ebb729d5cc8bd5ad3fb98cb9d99dda6ebbb49953546e0774dd8ed1dd9fdcff66f4e6aedd7753346fdb7705b82eb1f6372c6d8fb4df52d4dd88d9f6d3b417623236d43a45d46dd77d2b2e7e67b55fa2d09b98ecee8dfb1ea4d9e75432a6e3b715b (by decide +kernel)))))
    (s 117 (s 109 (k 7 11 0x14fd94ec96d47a65f3bc9ba4bb5da5b4768cda0ed3bb35f5bfaa64cfc2761bb2d9336b1b96ed3fcc3b33b3dea6630d25b52dafece7a3df4cfca7e5be5ddc1c7b8d3ea5a3b6a1b4ced37ecbb0d96366bd98d0ffaeec0f4d7709d98dc8eebba6ba33735b91ec27ebbb19b8eda36d3ba7bd50dd77543e61b46ea87d3b1bee73b25943b5db45da8f65bf0fd96f9decbba8d943693933705b (by decide +kernel))
    (k 7 9 0x103d5fec0fe1b22ee1ba95f86eaa6cf7ab5f63dac6d3ba93d45dc9f647e77f86da4749ba69f4cdcb7d2726752b6b1b82dcb763b22e4dec7754bb05b45dc8f4ef70db86ec3764768fd8edc8754ba8d8db695a43a77b94dc0ee17b29a1bf35a4bafb943476d536cfb (by decide +kernel)))
    (k 6 10 0x9bda6ec4699ecd6e1f707d9afc7684fcdf537f35a6771bdb0c9ba4b723b52ecd7e6bb5db4ce9b751b496e9b725d99d1db8cdc5761bb2fb86ec46d3fb3bd4ddc76df768dd29c6fa6fafbb51ec37ebba8db8fea76d33705b (by decide +kernel))))))
    (s 117 (s 130 (k 8 11 0x237a85f50ea965efc9ed43a9d92b2576176a1d4ed45d8ec95b8ddd76e6ba9da5ba95b93eca7eebf2d97b72dd4eca5d4eecc6d7b74fb2ae93763b745d90ea1757b71db4adadf547276ebb699b8eec87e77b21f4adb1f50bb3bf90da76e5fb29a634ffe87b1ba5f486d7b6fbb96ec7652ecb7e3b256cd3a65933296aeecb64ad96f637e85b5ede3f597f1bd9fd35d93dd5eed3b21a7772d93b725b4deaf7617b23abb6c7b57ecb641ea26a5e9afd376bdb59d3fb36ea3fd3b3bee5bb3d8dbec7d5eda2752b276e6b6b5b (by decide +kernel))
    (s 90 (k 7 12 0x39ecdfd2bb75a134a6d3fa9b93b735d93fd7659ecd7ddf31ea5da7f58feef9a769dd81eca6e87b2f9e748e63ddb6e07b0bd63d9eece7b5dd93d1bb3aea2663da765edcb6ce3a9591fe9d893b1bf39c9d97b73fd8dc7396772fda8ec8ed2ba89a176c7b83ed7f4e76c793fa9db81dc76d8fb0392be8dd4ae9f6e6b73dd97d03d42c7392b6bdb43ea8e39ea7fd2b6cfb3ac73d97c7dd43da8e2cea56d3b725b (by decide +kernel))
    (s 94 (k 8 11 0x2abb1bf63c9da53a85d4de9cee376c79f7b0993b695b7dea6f53bf33b52da774e7b1bf63c9d90b699d4cecce8eda875671f6d8fa9da13695b45eb1fd3b53fe67296e5b6a5d4cc9b95feb7937ab7f59c73b4ceaa6a7ecce52da2753f6c7b3aea9645ea56d8f1ce52ea664dcaff90eadeefba5f93f665b94dd77513a99b41ea6e32fa264ad33b32ea5684da76e6b723d4dfa6f56f2ce39da1f5b7256aef9c74e72a76bbe65bbadca6db7a9590f1d698ecc752b68792772dd52f9aed8f723d32f9d645e9ce4add77ecbb69d8edcf76bbf23b42dc8f65b71bb4fea0fd3718754be9bf6dda6f4cb197543687b4fea56d3b725b (by decide +kernel))
    (k 6 8 0x24f58ff03adba7ba43efbb9deb9e47fa3f58f31f65308eedb785d9acc7f9dea2e35fc6e47dd5ee676dbdb4ecfee072a7d8fa95b9ad25b (by decide +kernel)))))
    (s 119 (s 130 (k 6 11 0x91ecb7df7a9db3bea77e1ba85d4adaf653ea6f56369db93dc9f63f54f663f23b96db4ed07afbf97fcef587edba3f6bdd61ea76e476f7b4eeb0fda74efe87537677f2396748f5872ce1edc8f587186e976c3d91d27b92ec8fd2f68fd69ea76d0b70fb (by decide +kernel))
    (s 134 (s 74 (k 6 9 0x17bb11d5eca7d88cbd85f73dbb9ec6f623727d5eda7f69ff03b32da376e7a5ba3f70fd84cbdb9eec46cfbb75fa5d21a0769bb7bec47f2fb4fa076bda63e5bda2da26db7af39efac3b84ec7fd63ed3b91eac75e7711a07677b (by decide +kernel))
    (k 7 12 0x4274cbf35f92c99d90fbde7bed1775b645b3eeaf6d63a999efa71f4fda5e46da2768bebdd46d31b46e9f6e23749d4df9f7d134c74f3e8988b689d5edda765b42646ddf6e13ab1f7bd35b5adeb757b23632ed56d1ba37f47d45b92d25d94db2f4cbf45f39eaa681c65f92dd36e07b45a5b4269ada76db7ab5d9edc0e7bd23d87dabf637f0fa8b73dd29d2fd4ddc6fe1f4b6d3ba69f3ccb5d36da0f4d3e6d89b683d54fc9e4dec0eccb71bd81d49dd4ddce4dfcf657ec0ea7d9f6e436a5b (by decide +kernel)))
    (k 8 12 0x29fb35db6dc5f643e95a7b67dfaeecf64afa36d4ba8d91bb59bceedf6cfba95abbb21863735b4edd17513f1bd4af9e6a5dc3f54fb1bb91eb4ee7b747d9dd23a17b47f9dd7db4aedf749b66d8ebb51d28da263edd96e6b486d8fa97a4f427d4bb1bb97dcb6e37aa5d8dfc6f50f73db42ead68dd2fb99ec3e84cdbb4cea9e5ad3dd3bca7d4dd9f6d4b1df537426d2b729d85fc27e53b1bb97cafd8dfc3e6ddb4f67be778b3a71a63e7fd53c7db52cffd84da6ed2b759da5d03f5aea7f6676c7a376b3d6dd0fb43dc96eb3a95a07e9dd6dea1ecefb75f96c95b87da1f5b71974ef26e4adc26d67acb9b73dee6b6bdb (by decide +kernel))))
    (s 115 (s 94 (k 7 13 0x2cba7df5ac77d4adc27ec3b29a07761d65ec3e81cd3a07b0fa4facbf84dd4ee07b61b4edc87607f4fd8cc8bf84dcdee1fb75facec86d53a65d50dd5ea1d07a13729b9adcd756b1f7d2b4d7627f2192fa7391f2764adb4ed3bb03b4becc687dcb6d17acb96736e96ec9e4afa1e3aea7690db4ed2bb61f94fa7681dcc761f725b69ea5fe33aa7b5bd57d92c9fb7ded2659ecfedb73fed67adba67b4db92d2fa6f715b (by decide +kernel))
    (s 90 (k 6 10 0x257697f27a43e85d3ec95a43f35a13657d83ea76e076ffd59fd2f61f1cf4e7b4bb69dc86e53b07d4edc0ee5b735d8bc95d3efa5753b721b4aecde4ed03b92da5753f23751f27f52b276e8b721d7fda5769ff1dd44da7f5674f6e6f715b (by decide +kernel))
    (k 7 14 0xa6ecd6beed36c0d957efbb4dafba65fa8edc69edcd6e43b4df9ad6db9eecd7f03669b43ebce8bc45d42c69b16d59b6deb2e9afccfe13757d28ca3d43dc5e8edd374d3f6df34e8b6acdc7690fbfedb7aa98c321654ea86e2fa9ff79ecd7d536db8cb71dd20d3df7dedce9ec65b51eafec83a498ef695ba2dccf5b7a959476fbd6dd03aaf77dda6d25b97d37b46eaa7553a59b3fecd7d53196d53a65fa2da76cffa8ff4ed37b99eb6fe433fee2bea5b (by decide +kernel))))
    (s 121 (s 134 (s 78 (k 6 13 0x22bb03917b15f99fc0eb6da6fc9bb15d1bdb4ee1722f62bf0396f6f7da2eb4e5bd1bb82dc576dbe9bfb3ea2e3eea97ccb5b6e77a8baf76a9b4ae99752b456da7703d4aec56d6f74db98eb4fe174a6e07b2dd8ada2fd87b15f9ddc5756f735b (by decide +kernel))
    (k 7 12 0x32ec27e6bf31d44fc56d7bf6dd57ea2fd67516e1326f52f1f6d6b703d8dd49d9ad15b89ec7fe5b16fd1bb15f8feb4ecef715d49dd16e2bb35d35dcd762bf3bbafeaa7d6f42e90dd3f67f4ef4efebd9ff6d3b98da5f4834f7d7bb1bf81c9bb5be9decfb677d81ca7d5eda2f56f24ee13695b85ec6fe43b03bafea6fd7fa9b953735a2b63bf85ecd663dc0f68b48645ed7e4dfd176434c654dd2f6e34c69adc56ccb6a5b (by decide +kernel)))
    (s 138 (k 7 11 0x12fd52fcb646d2fd5edbffd4bb3d987aa794beb5a5b727d34d27d3dd9c75534bed7b6c7b84ead7d1baa5b63e9efd1b4be5edc6ee5fadb987a9bd97da2ed7fb33f90d27d3fdaa6c5bb59f3fec26d2b6a3d6dfcff63fb33b90dccf62f6ffb9feb4fcd7adb9f72a6d63ac38ff6c7b81ee862bfc5f5077339b746ecbbaa9f6dd3bf65d35d9fed76e9b47ee8b69db (by decide +kernel))
    (k 7 11 0x113a7d92b277643eafd4ad3fd45dd2ee076b393bb45f84ca590baaf8fb6c7b84ebfebeed364edc276072d76436c7bb2ee5756b67df9eea6e4afcc6d8fa9d94b71bb84ead7e4348754f2de32d9ef61742765f6c7b46ec8763344e7bec7eea770ba7fb09f7bd2fb4edcd6d7b75dd5efa2f53bf2dd4adaf690fb4ee9bb3d93b29f57b6f7b4aecbf65b54ee4fb3fb63fcb753b486db71a7643b59b90ecb652daf6e37705b (by decide +kernel))))
    (k 6 9 0xafd46ea66e5fb33b63eca684daa752b4cf66b733d9deca661dbee52dc76d2ba95d44c9db4eebeed53a9df84dc56d2ba9da135168ad35f86da774ffb1994b737d7ddcd74fff19933705b (by decide +kernel)))))))
    (s 117 (s 133 (k 7 12 0x213b13f5aedcf57bb2db8bdce7d5ba95d50d13b84dcf6d03a73933eb7d4eda6f53b2d6e2fa5ba5be93a0722f5332d65eda56cffac7f39cbdf4eca1b90ec27cc7ab1a73f2fa2f6b595b731b8de8f696fc763feca75276bdb24ea76ebbab5a53ebdf38dcf752bb1db67ea4e96cbdb4eca1b96ec0e96ec9fe6367fd49c63f9cdcb74ebe9da436adb92da8767b47652fa27543276e2faafd81d09fd6c81b42ed2e9ccaff81d35b92ec86d5b719b (by decide +kernel))
    (s 123 (k 6 10 0xefd57ca395faa3a476cf97ba93baaeab7e7b27766371993f68fd69fa7f6336ef95bf55d9ec83d42fcc6d2b709b4aea269efa1764f4c6d5ba89a336b5b52ea7698c99b (by decide +kernel))
    (s 148 (k 6 9 0x22754322756b66dd8cfa8652dbef67bf1dd98dc964adcf7513e6dd2ac73f50dc9751faa1b52dc77663efbd9edaf763b496d2b693b7dead698c95f58dc0f4e7b27a07b25b39ec9e81d31b4ad8bf5974c7e07b19b44d9ef4e7b2fb92ec76d4369db (by decide +kernel))
    (k 8 12 0x8bebee9cfc264eec5f68fb09b56dd56e23a8fd40cadf40ea26d434e6e7b6efd9ad118afa8392be9dd56dc86e3ba95f39ea3e84ea06d5b739b92dab755feadd39fd16d5ba8fb50eaf7d7baadb9bde076df1cfedfa85b81d25d56ead6e4f69db98dc7756b2b665ec0e50c9db90eab7e07a9dbb2da7766baadb9edc66eaba9fd56fc5f52b731b8bed47e33737d90d17f84ed56e9ba9df5aecb6e3b257ca7a45a2fe53d89e8dee136adb98dd1ed3ba61d8bfcd76136adb9cec467dfc4756b693d14d91f42ed7fd0710642e8a6ef3753d36ed16e63709b4ada575f7eefd5ada26e7b6b1b (by decide +kernel)))))
    (s 119 (s 123 (k 7 12 0x4df5f7f4fa13487e8bb09a7362ddacfa96beedb684dca6d0fac3f61ea9ed87b09b4eeb0fd43755b36ed0fd2bea7d33ca194fa89b4edcc6e23b39a5329f4f7f0b8cf681d47c9d967aa7a53743ba2eca7e7330f6136adb9ceab7653743d88da26e7b751d84d21a13abdf4ec71d1dde16d4fadbd85c3bb85e896edf70bd4fcc3aafec3da6dd66cdbaa5f53eaf6d3b2b633dc66e43ab5f53cc38f7acb94fa8fb38eab6c2d8eee53afbd61d21b90ee6ed5ba71b0b651b4beace61ea9eccf70db (by decide +kernel))
    (s 135 (k 6 9 0x117d88d17d9cdab76136b3d61ca7b92ec8688cc7d44ea864edcc6e3f753d52eab661da9fe47b65fa9d57d86ecf69cdc0f64b6c3b4edab7563729b94e987ea7277673f43a6369dd59ed4fd5b725b9ceaf750b52fd2f32f673695b8bed3e9cfa26e7b70bb (by decide +kernel))
    (s 129 (k 7 14 0x28ed0ed0e95fd331b64af9ef58727e52da976132b6d4baad963743d7df9de93ee7eeb7b478d716e48c9fd61c6dbabdb1e86ec86d3b729b4dea57d5b2b7563719d96ecc6d13719d84c61f4de9ded87a9fa4f69db8fd90752fecbf53ea7e7dfa0ed4fa69f3dc9f9176cfb94ec27d5baa5d4edc66d5bb29d52c9db92db3f53bf31babecefe53f2dd98dcb76eb5769dfce6e1b70bb (by decide +kernel))
    (k 7 11 0xadd50d29f8fd7fdb4d3bd7ddc2ed97b3df58fca64fecef58771fb94e8f7697f3bd79d27b4bd1fb90dc47647a5bf53fca6e97a97a534c68fdcb6da7685d9efa9f53b67192faa796f277d43729d85d31f4eec96e3fb0b93ba6d96365bd8ffc465eca7b9eda56d43b29f8fc9df88ecb657d3df94d1f94f6cbd8ffac6e73ac7f53e9d657dc2ed5b709b (by decide +kernel)))))
    (s 121 (s 134 (k 7 9 0x91d52d29f8fea4754b4a6d8f486d2fac38dbaaf8bff21d85fcd69dda9ed4bb39d9adabf52742ed336f7bb5ea776bb74f93bb5dfa7c8bbaeec2fd4be99b28eca76df739d94d2db5adcff653f0ba43b1fb61dc0ed87b35f85ec86e6bad3a9fb0bb9cdcdf54f297e3371bb (by decide +kernel))
    (s 140 (k 7 10 0x4f7653ab1a9b4f632f9b6d4be4ddc6ecc7d23226cefb0bd53f9b6ccb703f50eb1ed3b69bd40ea0e53fa66cffaa7f4ed93753b1b7d17afb9236a1ba8e93653ec56ce3715d98fdaf627556a2dbef523689b5ed95f5b74d76430b6e8bf35d5ed21a63721d52dc0f503ec7d9adc869eeaf6e136adb (by decide +kernel))
    (s 152 (k 7 10 0x14fab7d81ea9ed3b6dbd63c9df93ea77e2b40e63cbdb50dc7f4dbf29d36eb1ee7b721d7dfd6768730ed4f276e2bb0997b715d7ffc2753b70bd63dcb6d2b715da2ec57df76c7d90d1fda7f9b7e076a7baced0e90ecb6d876c7d5ed21d9ad75b58ea767bfcf681eca6d27b0bb36db1f6532bee136adb (by decide +kernel))
    (k 7 12 0x29baa5f36fd674d32df6bbf13a1369db9cec865edc2766ba2dab3f21d52dc4f613729ba2ecd754bf29b8fec575f7721b58eca76fb76d9f744e84dd56d5b71bd8febdef13b79a37b61b9cdc6f62375fd5fd2f963b3fb95fadf627709b8dedb766b4a6d8fb5ff93e8a62cd27db0d9b6d5f4afe136adb4aecafdb753f57b71bd88dca644dc2f52bebda37f39f9aec6fe53713d85e9ffe37ac797b6ad96fa9db95dc26d4373db (by decide +kernel)))))
    (k 7 10 0x263b31d44fa775436add56ecc6ce3743b86e9efd872575434363fdcc761bac3b84c71b9ada57513437d3bb31b50ea5761b663b94ea77663695f4cebee50dc363fdab7673b0db86ecc6ce3727b7decaf673f07d95d29b9eddf7657b37a53721a1b6a1d83fa97673743a6370bb50e91f4e330fd5b6cbd41cc3a7babd943e99b52dacf61ba83b38fab651e95fd03226d6b719b (by decide +kernel)))))))

end First

namespace Second

def initR : Nat := 0x10000805000000000000000000000000
def initB : Nat := 0x5029140000000000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0 0 6 g 216 216 height code st = true) : Impossible st :=
  of_check4 h

private lemma force (hclosed : Impossible (initR, initB)) {c : Nat → Bool}
    (h102 : c 102 = false)
    (h113 : c 113 = false)
    (h104 : c 104 = false)
    (h111 : c 111 = false)
    (h107 : c 107 = true)
    (h120 : c 120 = false)
    (h108 : c 108 = false)
    (h96 : c 96 = true)
    (h122 : c 122 = false)
    (h124 : c 124 = true)
    (h98 : c 98 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 96 ∨ i.val = 124 ∨ i.val = 98 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h96
    · exact h124
    · exact h98
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 120 ∨ i.val = 108 ∨ i.val = 122 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h120
    · exact h108
    · exact h122

-- 5141 leaves in 50 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 114 (s 125 (s 70 (k 6 10 0x51eb8755f70bd99d19a3b46755ff45b40dab762ba65b40d37b99e9a7667f15b8ecffb51ec4f57f457597eaf94769fb58cc7b70ec5670ec96e5faaffa2ddf7f03ae1a8b536cfbb33d70da8f68b75db51eac6b0fc3f693719a3b729b (by decide +kernel))
    (k 7 12 0x29ec3fe1744e94fae76b3557e43759d8adca76b32a754fb19f4cdd16e7b725d3cea57e53685db9fa0690db1f6532069ed9b6d6fb0bd92fa66d6fb5db51ea67d03ab7b9ed9f6dc3b29f73ebfed27e93d4dcb1b20e95634d25d90cffb92ec869bdb874d34a6d3f6adb4fe9c7e6f0a753325750b0b6d63a93f4fc4db4ce9f6e1fab9f7fc71f9eec86e6f0f6ed3681d5bf937527a3db58da67563646d33b49f1ec7db4b679b7feb1e5bec4f53f62db6deade4fc4db50dc3f74b16fe3371db (by decide +kernel)))
    (s 140 (s 142 (k 6 11 0xa7d4cea4e54da8694ec97e2f29e63ea7f553f29bd2d96eed3b3ff7bd49da3fd4694d13faedd3e89ec5ed1bab9d63c3db40ea2ee67687b92ecce6dfc4f5ef43e65dadf5d7737b (by decide +kernel))
    (k 7 11 0x2dd51e9f6d47ae1b39edbfd2f49e5dd45b5ce9e63ac7d953f45d3afa86d0fb37a8beb7d3edae64cdbf6d33b45f5cca9d42c83d73c99b3edcdf5cfa19a8b6afd51c7db51eb86d1b75db40ea36acfa0751b23f6534de67db9e3ed9f7493a8db46ea06dc36adb63ea6765367dd40eab6dc369fd4cc85d7ec6d947a7db41d9774fb25ed432e6dcfa979431f76fb76f9c3ac7b43ec2ea9dd5f65f1d75fb737bacd9d754fa99f32ea9e54d976cdb2a75331f6e8b73db (by decide +kernel)))
    (s 145 (k 7 16 0x11baada0fb37d8fda3763b4f630dcced43b1df83ecae75eafee77a879c326ed1b66dd26ea87e3b70bd88d7df9acadba2ed176536ff91b653b81ecf7d43a4df1ed1db34eb86afed1620fa1e94ce1afb745d34ce1abb733d8eda36edba9fd16fd66dc32b6cdf725baceb86a2d39daced1692dd76d1bee1daafd6764b6adb9cec974db6ada7b717b4be9474f32868edd276f3517e8bb5db16eb86a1ec0634ddb6e3b236d3368dd56fa375476c7d46fa8fd5b386e53aebf49fabfdcf699d4dca396f67db (by decide +kernel))
    (s 135 (k 7 10 0xd3b459731b6a6fa5f68bf7dfb6c8dbb0ea6e4cfae758f24f65374fb85ed4fdd7b43b51d41b88eb2e81d33b8fda8f683f11d99dca766b3aee67a9bf46ea5e49dc2ed47ab9d49db2eed7aa7fa7d33a0772bb51ed07e67acbb5cec0ee0f6add95ecf6bcda9fd27acbf51cdba67713b (by decide +kernel))
    (k 8 13 0x22f51b26685eab76276ff947a65b67dc4f597f3dd32c8bd56db6ee07a9bb4fdc0f62faebb5bd9ff52f4cf64f22ed3ff3fd56ec7f60f1fee676cbb6dec9763f41e99da4f503f17f92ea4fe0fb33b7fdcaed776afda9ea2e9efab695ca7b89f9bf51ba81b5ceac7657e8fb49dc5edd7717d3be94f4ef53ed63aadb9ed25ba6e9c64afc77e67b15b95dd4f51feb9a0f739d75fabfd27a8b93f713b81db9ee07b1ff70ea7e89dd3e45fc8760fedbf75d41b7fed4f52741edb7eeb917b7dad34a76ab753d8feca6e9771fd9bdc0ed03afd8db23630ce1d45dcd751b1f6dd7ae7ba2eb1ea3eca6e97713b92daef627efdda5ecde51dc0ee2f6bfb (by decide +kernel))))))
    (s 115 (s 126 (s 146 (k 6 10 0x45f5d7f17da9fd0e99cbbba1ea976a7707d99db2ee0faff94bed3b99ea0f48f5eeed3b55a0b06e4ce91eecb753d47fae67fd59d53fcdee33b05943276e9f6a1d57ca7927eb79331cecdfa93f69c8b93f703b (by decide +kernel))
    (s 143 (k 5 7 0x49f52fab9f9bd33f65d9cf62fa93b95fcbf52b21e99daeee6faa5f43ea4ee33eebb (by decide +kernel))
    (k 8 12 0x8aec4694ec9e87daef62f733d37fd869debfed4fad3953acbb49ea665ddc5ed97b2f9b743ecfbb37f9dea2f45b777b5feb6e99e90ed17a9ff16dd86eefaa5f9bf966d3ba83f90ea9ee77adba6f66fb81dcdf57fb17b9eec9ee5f3cee33711d8cd3dd8adc869eecf7623f19a3b266ed76b7d49d43d90ecbe49da9ee53b55a331f6e33b51f94c99ba7db4f653f0ff8cd27da9fcde88dd06e1fadbfa2e9dfe4f457e9773da3baa5aabb19973721b99db4f503abbf4cda7e82eae647cbbd40da4ee2f72bb1cecae49fa2e81fc5f6672eed4ba97f69dca76774ae94ecced97707b (by decide +kernel))))
    (s 138 (s 162 (k 7 11 0x94ea9f5f71cedff5f7633217d431cfeabb1990373db26e8a7eabe798e7a5df50dc76d5faa9a33a93f58da075ff23e52d9f6d4bae18bbf13d92d41b50ca5d2cfa97603719b4eda2f577adb8c31f687ebce89c8bb99dc9f667eff9a7b23b89d25b79eb2e4eeaeee2f697d52faee40eabedf768db (by decide +kernel))
    (k 8 14 0x133d6dd33d90d0f927e8ba076d39e7ad39e7b2bf91d23d92ecafe07649b93e9feeaf66bd43c95a9ba879b7733b5deb6e69d0fb8cec86d27b57dabec962ddc97527703b49eccfde76b7d6ddc3f5a776fb4eda5f4b7e9dd3ed21b69e9fee1f34f51bafb977733b7fda7f54f40fd6faa7a07e49b65ee375a767fb52e9f7e7bf6dd4edb4f63b721b5bebefd6fadbb69ca7d39c8f997733b9bd92f59f49751b6a7d5dec96c93725d3fd9f764372bd8cd0fb56e9a7703719dbefc6746f36f4ff7a9bbeee06cfb69dd70dcaf6ab476e67729b (by decide +kernel)))
    (s 135 (k 7 12 0x277673f41a5327763fa7db3eed37d3b2b64eedaee43b05a9f6a7b6dee364efcaf5ff29e56dcaf54f5d7e4f22ea6dcceefbb6d93be9dd56dd06e6b6b9d95edb6e8b41f66bb2994fea7d5cdc66d97b1fba7da9f6ebeb9f88c8fd5cc9da33733b5deb2e5deccf597719b95d17b94ea67643681dbadae7d5b4874fb735d94d29d8cd75ba8d2193b741b9eda6751753fe2744f68bf4fda8dc66d73b29a3f71db (by decide +kernel))
    (s 129 (s 146 (k 7 12 0x27baada97b3faf350f5ffb3fb94ed2ef4b65bbbeea37cb7aeba67476d5b1c6ec3b299ff536d5bb3dd8cdcdece3b6d91ba5bf9eda3f5ff2b6e33b05d2ddc6760b1b6eaff19d89d2bd93dd2e9fcebb4aecced3b775b83ed6fe534f683ed6fd1bb29b9ec8dd56d69b2ddcdf633b13a0f55ee6fb5bf82ea77e6f4f6ef766db9eec17db744ec1ed5eb6cbfb75dc4f6afea79ff4ceebb69dda9f9c7667a9db94dcde9cdccf69b23f6671f6e67a9db5ceae7633e798fb69da7b721b (by decide +kernel))
    (k 8 11 0x7dea9e45ebee53cfbda8fca76bb649babda776bbb29b75dbcf603b51b9cc8fd7fd4db4ed33b7fe9e7e53b6da57b61b50dd0f657b57f95ed0ee67755b90dce753bf33d88dae754bab9aa3f5da6f719b9ced5eaeeda6e536e1d52ca7d5cdca7573476e6fab98db6a7d47fafe49eabecfb66fd42d19f50c9db90dcf6e57b17a53b39a27743d75f9b675ea67d171b754f757b8cdcdf6a3f29a334ae90dc16e43aebd90d4dd89fd76d1775ddb4f96febbb19f36dc17563467e273aee27b19a436a7b90ec1e90ec66dffb13b89ecaee67735b (by decide +kernel)))
    (k 8 12 0x2bba7da67a9db92f9b74fb2769ada7752febba0fe8fd4fd13b53eaee8bdcf6e0fb07d89d5db99d07d89d17b8eda0f5274af627e97b3dea2e52fac64fdc9ed7fb3593ba8f8efebfa3b71fd9afc9f64b721d8ed29d9edbeee33739d94fd0f673486e73abfdaefd16d17b2ba6771db30eccfe67b41917745d99d3994f735ba9eae748362fa334ae4eeafed5b496e27733d93d4da5f23f54bf39f90dce76fbf23a5368dd40fa7689ea3ee3b75dd56d53d4aec8ee57aada27681b92dc5ee6fb17a43f29d9eecdee27f3dd47fc5ee736f3d89c9396ff2fd49fd0f53be83b5ddc9ee0b6ebb (by decide +kernel))))))
    (s 112 (s 135 (s 142 (k 6 10 0x67ea1e29e8a67dfa2e49db2f63f47f70764fb1eee37c9fa8df4eddb6d03aadab7f2fda8dbefe77b23a9f70dd65cfba13757b8cea0fd2f20750be79b53dccf63ff15b (by decide +kernel))
    (k 7 12 0x4eea4f56f4a7e17b19ba6dab76c3f39fa6ea37d3b2b6a0dc16d4faa3d58d6d8fb6b9db0d79a331f7517536edb236ec3b19a9bf6d93b715b8aea9f667a99b36c83d5fc7dba6dc67577e97f8cea0ed3b69dd4bfafe56dcd6e5fb33f3bfcefd0b47ea0ec1feaf24ee67aafd51da1750772bd93c85f4bc93b7ddbef54744eed7ab7d7fc93d9ddd36e77b23aaf733d42fabe97daeef0bacfd89d33adf6cfd7fc67b91ecce97d17b4bed074f3e8d92f58ed2fa03fa6dc5752f1c6e6f24ed9770db (by decide +kernel)))
    (s 138 (k 7 11 0x24f54b2ef53b6b1d4ddc5f52b26e49cafb3fe98fd37a538c7e69b51dac750336f51b681d3bc93b86ec764ed1fd52f9f6f3b67dda0ca5d58caf973236c6374fd4dc85b4bda5763bf1fd8fea0ee3fa97b4eda8f613f1794ba49f3fca398f22ed1b705b81ed77d4be7df5de8f7d3b697f85ec37d27b4da9fb03faed9f6cc3a3df4eda0ee83b7df92ed76ebba31a7b6f7d57fac651d8db45ecce89ec96eab68db8cda2f627eb1d51c7df45d3bb49fbcf643b0bb57da97577ef3a3f6bfb (by decide +kernel))
    (s 129 (k 7 13 0x3ee9f750b2b6d5bb21f4edcd7f1ba5595ba9daeb6b9d9bd4ff99d21b85ed5febb73db4eed77e3b733dbafd5f6bb73dfaeec76d1b721d8bfa66a7ecceabdd774fbe9d94f73df2dea768eda776ebf4dd90dc4f66f576e6b683b9aec76aeec67d27b1db46dc7f66be93d8eda5ee4769dd8cfcdf643721d51d29b9ef9576bb4a7d1bab9b4ed1db7ddc8f63b4df6436c7d9efc9fe3b44ee13b3df8fdcdf67bf35ad3587673721a5770bda6d75a431ef54f50fe6fb4db9aecdeabdd76e33705b (by decide +kernel))
    (k 7 12 0x4eea0e8cfc163eec765fdc4f63b25e91ec97d5ff0bf5fda0f693e85f4dec97e17eafb8fd19b8feb6fcefaafa3f2eee0b6f7b53ec77693685f4bea8f6af71dda4da4ec93a7392fe6599766fd49c73f49ea37e1b6afb57e9df53720eccb28f527f57a3f24f64bf17d86dc7657da36cefa93a93eaf99747e4bdc8edf7a95d58eab651c8dbb2cb1d56c73f4bd57b49db6f57747ede7b0b91beafb5fdc2f67bb57f89da4fe17a8df57dcdf53b47ee0b709b (by decide +kernel)))))
    (s 121 (s 105 (k 8 11 0x53ea8e5fecbe40e9de88c7fb4dda9f613abfb8becbfe7f17ee13a85a2fb15b3fda4ed27b27d7dd9bf58ff11d51dcaf4dfe9bb99da6f573b0d93b24ee2f727d43ec56d8fea3a07a6ff4dda2ee33b0dabf1bfcff28765f6ef94f6a5ba2ed7651ea36e17b1993b735f37ec9fcc7b29a1368da13a7db81ea76e7b687d3feafe9bda4f607276e3b703d95faff6336fdb4cdc77603ea5d8ed19b8cec9f633e81b39d45b84e9b7d1b427613a6db46d3dbaee9cfd03476d43a99a33efdb9bda8f51bf27d84d3db49e9cfd03476d4baa39fb729bb2ea4fe17b19a2b4eee07276d4fb49daeea069ddc56d4bafdb42ec26e1b69fb (by decide +kernel))
    (s 95 (k 7 11 0x34ecbf65747e3bda864cfd074fbe7fd4dfc7f5076a1d3bca3b4cdbdecfba61da5ca99336a3da5fc5edfb72bd8cd1fd3efd06e8faa3f7ddd1758f58f69728ee2f715b9bec67e5728f6afa65abb693da7da66e2f40ee2bb23f57ecbed5fb29b89fc8f66bf29d4ed1db83da4f55f436d43aebf4eea87ce7b15927711947729d86cd595f67dd4eecde46dc0ee57709b (by decide +kernel))
    (s 130 (s 132 (k 6 9 0x49ec9f54373dd57dbbe4eea7f55b66ff5becdfccb3f7573687d49cb793b6a1b51ea8f6afea1b75eae7d5f739db0fd569ed03b46dcaed73b3df56c8df65c8dd57d98f5974f7d43713b (by decide +kernel))
    (k 8 13 0xd3ab998fa7fd4fd3bf51dbeee47b2ba73ea5d58c9fa4ff23d95fce6def683d39fc7f6a36a1d4dea4e37da97507727b7edabf6f7b27f3fdb1e51d15b49ecdf507681d37fcaecdbaa3a3f703b53dc4f63b4e7ebbaa1f93da876bbf13da5dc7763fb19a536a5d50d5dfa7d3dba0d27b7eda37573ed595ff5dd4ffcfe24da8755f4fe7eddbf6533563fddbf5ab4a65cca3b50eabe9dd27fa7ea97e5f6c7b8adcdf653a9d97355f5474dee3f683d53dc9f66f4576576b9d8fdd3ee0768bb50ecffd3fa7799747e50cf7b4fecae8fd03b8eed4754bb19b9eda9f573467e537419fb699b (by decide +kernel)))
    (s 125 (k 7 11 0x94ec37e1bb2bf57eca6e6fb29a4f73db28ed5641ca3d50dcf76534ce46dc76d4ba95f2dfd17e1bb298ff6aff24ed17e8baafdabd9fee4f695d58caff9fe9e69efc9f53fedbb4ac8bb52eade3cd0dd4ec95b6dd49d94fac6cff733b99ed3e8bd2793ff13d52eb6ed176c7b4dec07d3fb83b5cec47ccb70dd50eb56e93b3ba5373bd4ed9fed47715b (by decide +kernel))
    (s 140 (k 8 14 0x47767bb27b3cea8e81dcf7533b5da3b6f7b5cec7663eb565cd3df93ec0e94da96dfb6b9d52d15b8beac750f4cee2fb3df93dccf68baebfabd33abb6a9a5fb4bb50ecdfd3b49edfb66fd3ec9bd51c99b85ea9edef717d4eea97dfba7db32dd7753facfa3f4cee9f55ed47b17f3ddcdf67bea7b81da774df4cfe77b0b94f6a5d45da6f527b4db85c8793b1f6e2b683ba7ec5e57ed774c3673a8ba85b99dc9ea0e9bfd47a7db4ccf7baee9f7ea3b75a4fb4fabb6a5b9efccf54bb4ffaedcd6d3bb1db81d9bf667f45da7eab76bb6a5b45dabf53720755fec7927733d51d9f6e2b68db (by decide +kernel))
    (k 7 12 0x40f62332f53fa658cbab9b4ed2bb84dcf7defaa3a3ff5df81fcf755b44fe57426e6b69dd84fc76e3fb29f8fec9e88da77657f1db7edc3761bb17b57eb1e8fe9f7e83701d6acd5d49c6fb3ed33b3feb1e51d17b8ada675ef737d99fa668bd03b8eecd763b28f62b72bb95eab68afc4ee2ba93fabfc5769370db84dab7607eadd84dcd7e13ab998f2768eda975ab456d43723b (by decide +kernel)))))))
    (s 119 (s 105 (k 7 12 0x257a87f91cff947b17b65fc8f597f3df43ecaee236fdd32fcae50da1f4ef44653c85d4bdac6d97a85907a8f997e8594344754349f677773b32da1f4cbe8dd86c41ba7dcdf623e85a7b737d39c8191bafd91f69da5770dd43eaa6d33b49a2328ecef69fb (by decide +kernel))
    (s 135 (k 7 10 0x45ea8e65ec8fd77a63f43d17b45e94f50770bb52d9df507ea396368fda9ea0fe274ce5dd89f6efe77d4cfe3fc7f697d3bfa67d6347f51b75fb75ec7fe6742643da8edb768fd89ea2edf7a83b3be98627d4bf2eec3691d15b32ea769cda8ee73a8ff50ea76e1b2bf63f4a6d776b7b (by decide +kernel))
    (k 8 12 0x27f507aa5b65fbf764b3aee23adbb85ec4f4f7a63947f17b75dcaf55b49f55fb29b86da7f6bff29997a99b4beb3ee7b709b93ea0fcc7a738efa83ba1dab762769fd1fd4df90ecae31dabf653727d8bda8ee9bb57d50dabe95e9dea4db3f68fecbb99dc56df7683d3bf96f613aa3f6ddb6f56f2eee3f6bbda9cbbdb1d538e76ebd95fab689da0e6dedcfcef21f53be8da576ad9476a1b58ec5fd47ab7b4fcafb5ded0fce72974cbe7790772bd97d179476cbb82db2f54736f693b11a2736e51da5f50faa3b52fac699ea7ed97715b37e94e92fa6688ecaf6276a3b7bdabf677ecb9f713f50b52e9ccaff46dce760beadd92da86dd7723b (by decide +kernel))))
    (s 117 (s 88 (k 8 12 0x119d42ed168ceca6ce7683d54fc67d1f699d46d5df8cfb1ee2fa8daa3b45a2fb5db8cda06da7b17d84d2bb8fd09d9bfb1e46ea07527729b7ddc776b329f5f74ceabdb2f687733d97dc66e7b71dd1ee95e52d5df3edc67d33b09a13b0fb99ea668cda36d33b0997f693d49ea16da7735b51ecaf66ff2993768f947b29d4ddcaf51f703b8eec7762ff0991b6afb47eb1e40d1dd84c73b49dc16ebbaa5f8ec8dd8cd45baeea97ebbb1db4ced16ccba93d46dc26eaf75dd8efa9f633f45ba6dbef63be79f84ec3fd5fa939f768db8eec16e7370db (by decide +kernel))
    (s 91 (s 80 (k 7 11 0x30e9be92fc264cc73d43f9fe2cdc9763b116d1fa2fa7beb9d47c7bd0eda4f45f72bb5fc95b9eec762ef8e75271fe46dc675fb653d37c6193b677b42ecf7d0ba8ff8edc0f6273f6cc7709d95fbee8cc8fd4ed05b8cebf6cf7abfdaefca760b68fb3dea76e0ba8d8d31cee4b66db (by decide +kernel))
    (k 7 11 0x81ecbf643147537e95b52ea564ccafa0b66fb9eec7657ea17e1b6a3d4dc9994b40fd5f416d37a87a07a9bd49d9de4ada4f607266e7bb45d86dc7642dc3ecf3699d4eea8ee4ba81f4dfa07517703b5fda8f50b257527f13947537657b0ff91d39bb9da17527ea3aaf6afb9aecf63be8fee47abfabb747b1bb39a3b206e47b13a5753764b737d8cdc16e0768db (by decide +kernel)))
    (s 82 (s 133 (k 6 9 0x17fb05d5fd25f9eec962dfc66e0768fd80d3dd8cdaff4dbb05f56c8fb92da86e5fb0fa7bb1994f26e47da4ee47b19a1f21f607a83b5fdc7ed17b2ff49e99ed1f1b751fea1f41ea36cf76afb (by decide +kernel))
    (s 139 (k 7 11 0x97eaef51beafb47ca1d3fdc97633237d4347ee1fa7f91ba8391f68fd50fce7677f0398f236d072becc768fd50fa57507695d92fa3f673705d97da36d53b0df2bfc1758f679b49dd77633aa1d27dc86eb7b0dda3d96f607b37b9edd6f67b176d97aafa0713ee0b73dd92fc6663fb5682ec36d37a77903679b53ec17537695b37db4f63341665fa0f633f05a1f1ded07ad392768fd27fb1f51f186d43687b (by decide +kernel))
    (k 8 14 0x7dec77e0bf1fd8cd96766b47e89dd1f677e75a73b05ba3e94edf744f60340e3eda8754f70dd4ec99b9cec9681fc3e86d25d53d05b37dc8ee1fabfda4c77b87ea6f64bebfb81da37507a9b97f71fb92ea6645ca1b6ddc8f63fb2f9a7a61d46dc1691db2ee1bb05a47f0f8ef63dd9cfa2f4cb35647c61b50da1ee1fb3dd7ed4ff8cfbee9fec9ee7bb19f8ed27aafe8fd6ad39b87dc6763f73bb3febefe0b51eec3b05d37fd5ed77aa9aebb05d51d5db81dc96e7bad5a7fb0f91f6c7a73723b87ea3f4574e6d47b49a7749ecdfabbb69eaa6e5f693b (by decide +kernel))))
    (s 109 (k 7 11 0x46ec8fe1f24f60b693d82fc1751b6b9ba0ec3e81ec97503e87a3f6bfb54d9e751b1f7d172b6e1fa99f3bfa0fe3fb038d3e9391b6a3b41ec6691d1fd43fafed1ba878c3725f8ced77e0b41768369bd5dd33b37dc17657f1fa0bb25b84da4f63bb19a0be8db85eaff62770f90f68bba3ec97ebbb05b46fa8f57f3f6d336a1b (by decide +kernel))
    (k 8 13 0x4eec77d17a6fa7b683d53fc9751bea3b81fa9f5472b649da375032bed1ba65927a8fb30ec0e4eda86e0b6a7d4cc9d907f6bd2efa774df6939436a3d57c8db8cd9bf54fa81b82eae7e5fa9db40c93b53ea0fe13a8db9adc3ed17a958f7e99907a81b53fa6e4eea175036a9d3cf9ced276fbb81ea6f63f735d1fc699476ad90fa9df47ca1b5fda9f527eaf94fa93f7dd9bfd5faa38f3713d3dea4e7ddc7f69f4f632d0dd3bdc3ed0bb45f5cc85d3edc66d0766dd3bcb9a27a79a0b1074ef256e3fb23f8cc9bb57dabf52ba93b51da36d17a7bf34ea4ed0f4f7e33afdb34ea1fcf7276cf7a8b95fe8bd51da36d436d5b (by decide +kernel))))))
    (s 135 (s 132 (k 6 11 0xfdd50ec76d7fa838ebb3df50da0f4eba99a7bea1b1fde26d07a51f32ccfd4dd3df8eca1baae94632c9bd67d3df8eca1b1fdd7f563b29b49eb3ed43a87b14ddced7fa83927ab1f46d9aed53afbd86ca3b86eac6d2f6cbd5cea4ee274f763f705b (by decide +kernel))
    (s 153 (k 6 10 0x4dea4f5371bed5bb45d9cecbe52dc36d97aa5f8cfbf6e2baffa3b679b45eaee34ea8ed8fa9b9772de35da068ee9f656da36d4bb1d947abbae763ff7eec762adab650da6f5f74ae9eea97e1bb45b8ed39b33ed2765f68f93b697b (by decide +kernel))
    (s 160 (k 7 12 0x3cea0e41e9ffccf2ee35da0f50362dd50e956d4b25ed47a69f33ea4e52da0f51b2e6e0b6add8afcef653f2fa57436edba81d52dcf6df7683d34eae649fd4ee471bee97afb927f19d8cea4ed4758ee0ba978a7b079276a3aa76cbda2c69a1bab9b89da2ed27aa5f5bc6bf52ea4f547697b52eade7eeaa6d03721d4bebf6e27b23a2b73595b67db (by decide +kernel))
    (k 8 12 0xb6ed4fd07ea3a0744e27fc7f633537e8bb0db7ec65b94ebfed2fa93fb1faee86ea8646c9794772bb9ced37e53a8d93b4e755b693d56fa8ea6dc56d07b49d3bfb2e51da8f47be8592f24ee1b721d93ec56f531f7e53aa1f94e9a6ccba8d8fb76db49eaa7d6f5cf547745b9dece765372f94b73db9cec9e51ed6fcaba9da73a39bb6dae751bb0dbabdc569ddae753b3fea8ecf6abdcbed47aadf4dd37b8edbeeca7a63a47e97d81da6f6ef1be43d0dd80faa632da0ed2fb2bf49da4f5f773bd85d53ac720ff07a39fabc93b8fec7681da2ed1fa8b92f40fe4726f643b459fb196d076938fb74fb (by decide +kernel)))))
    (s 125 (s 138 (k 7 11 0x63ea3752f4ced2fb33f67dafe65ecee99f9fed47b3bf51eccedff68bd99fb3fd8fb3395bb03b4fda8f5ff737b56e9f65fc9bd41daff517eb1d52c97b18da3753b406cafaa3f99d03f9dc9fd65dd3767b446ccb67dd52ea8e46dcef53b67fb9fdd37653527dabb3797fba7b3feafe86dc8e51ea7ee77727b (by decide +kernel))
    (k 8 13 0x52e9f64ed25f52e9f69eda9753f476e53b19a4fb37a43705fabecefe4f4de51ed5e99d3fb92dc47627487753e7dba4ea8691e9a6e4bb11a431f6edb68dd8ce9f6eb376dd90e996cf727fd4b73dbb6ed5e9dfd3758ff3393ff47bc1edb63dc9ff93da7f58fe9fd5cda76a7dc76e0768dd50e9f6abe9ae4bd47db6db3f6bb68dbbee947d1b33f653286d3b725b50ec97d3bf25d46dc16e0bb47f99ccbdb0ec9650dca6e3b685d49ccba1b6a3d90ea67d8f621d93ec869fdc4e4edc4f61b761d81fb2e9fec0fee732e50dca6e7b709b (by decide +kernel)))
    (s 130 (s 132 (k 6 9 0x13dd93fadf6afe9bd51dcfee07e93d27ec874f775794370bb85ecaee4bb3ffabec964efcf6d43a8d947ef7b4eecf685dc7ed3fb3dd81fcf763f69db94eaffe5732f52f4f6d43713b (by decide +kernel))
    (k 8 14 0x2e75eff13d7efd0f6473ded27b57f4efa07d27aa1b3cc4fd3dc83ba9ed5fd47236e0773bd8fd23fa1d27d9cca3b7eca3d47ea3663ea8eccd93ed47a9b9fba39b46e93eedb68dd3bd4f93fb3db5fd57b36ebf650fa9751b67bb81d986e17afdf91ed0e7bdaef63fb3796f693d34fc7656dc0ecdf725ba1ec7767770ba273f7d4bb1fda0dc2e8adcdf62750f69b4f76af71fb8fed3ed47b37d8fca3dc1d93edfbb219fbaa3a4308ed47a4fbb6dd3f527b3db50eafed5b55ee7fb1fa9f1eee4b703b45db2f547b1fb50cf7f5cea37cefa4ff3dd25f4edc0eedba55f34d4fd81fa96dfb699b (by decide +kernel)))
    (s 145 (k 7 11 0x89eb1f64bec7da0d33a17715b8eea87d2f4af63f42ed7fb0dd4bdc4ee13701d3bfd27e2bb07a776add88d84f6bbe8195b47ed1bf33da3ed7656ea7fca766fa4b71dd43fc26d1ba99b50dc074eff3b8dfa99943745d9bd11b4bdbdee6bb5dd9afa66e6bb1fa1371dd8cd1fa6767bd8ac13d4fe9aed032b646db576bbead943783d27faef6af66df63cbfb2deb1e65ecced4725ee4b703b (by decide +kernel))
    (s 140 (k 8 13 0x56ec4f6174f6e43aa3a6bf1d8fbb35faefa66e43a8bf63ecf764367dba7dcf74cbf33b45ec8694ed76cb7aa3a7ff3799fb99b27dc2f6533fee4fb01d94d3fbbad7bd36fb1e51d5db9bec86cf7725b81da4f52fea1b43a1bf90ea97ea7699d27da5fe7baa5f50da0e81da87677ecba0f78dd9feccebbdcf76a331ee276fdba9eccfe67a6fb4cca3d3eda1f63bafd8a7496d0fa6fb7eea66d4364fd29d25f99e9bed47a7db5cea66d1b67bd4cfe0f51fa7bb92dd2f617506d076f7b85ec2f4dff1fd3edd06d0bb13d46fb2ee27b3bb9fecde81dc96d97b0ba07237e67715b (by decide +kernel))
    (k 8 13 0x27bb1da67f33d37da667bfbff64bb0bb45ec4edfb73dd4cfd3e99d3dd4dc69d45cadb92dc0ee13a93f84ebfee13b15927f0bba7ecefe7f497e73b3f92bb25a7b71fb81dd0f613f15d84cc7f5dcffb8aeb1f613713b89ed5f5ff53e92fceee4bb3fb94e926abfcf766b1b6d33ac7b9eec86e3f703baadc4f5fbf15917b4fadbb5bf88cadd52c93f8addb75ff1b7ed3f43db6fb1ee9fa9f9fb70bba1eade8fdc96e07737b56e9f64bea4fe17f27db2fd5e49fc1ed43b11a276fdb3eea4fe27f15ba1ebfe85ca1d89dc26e836bfb (by decide +kernel)))))))))))))

end Second

private theorem paired : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h112 noRed noBlue
    exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h114 h126 h116 h110 h112)
  · intro c h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h98 noRed noBlue
    exact not_goal216 noRed noBlue (Second.force Second.closed_root h102 h113 h104 h111 h107 h120 h108 h96 h122 h124 h98)

end Pair96H1

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H2_R9_H4_R9.H1 :=
  Pair96H1.paired
