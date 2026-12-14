import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1

-- Credit: @kimihiro64
-- The 338-bit lane validator, adaptive picker and decoder are adapted from @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293649
-- Earlier propagation and prefix construction:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230059
-- Our previous two-case application: https://github.com/lefttosolve2/open-math-agents/pull/294084
-- Related split for the companion colour: https://github.com/lefttosolve2/open-math-agents/pull/294296
/-!
# A 216-cell progression exclusion

Use all of the prescribed colours. A binary decision tree covers both
possible colours at every split. Its leaves are packed in parallel lanes.
In each lane we propagate the red and blue constraints until stable, with
fuel 216, then use at most four extra adaptive splits. Each surviving lane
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

def initR : Nat := 0x8000000100000000000000000000000000
def initB : Nat := 0x208228248208208000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0x39369cb1ab5a26251f283f726c9f2796aaa584372fada7b08b2999335432907064a92eaca08a973ca493342b7e8d423e488c78a34038319d4ea19e9b95809186583d3b98353a4a949a505688926e62475c836a5e4c447d41774f8f7c5f6b43747f538e8946824d857a656d59735b675561527679 0x292b84a93c90a4933e38408a7831997e8d3a489d9580426a58a14e91949e9a3d9b88985e4a3b7c564c7d35868e6e774683505f44438f9247825c4f746b417f6289856d5b5373524d767a556779596561 4 g 216 216 height code st = true) : Impossible st :=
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
    (h81 : c 81 = false)
    (h75 : c 75 = false)
    (h135 : c 135 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 135 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl
    · exact h104
    · exact h135
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 81 ∨ i.val = 75 := by decide +kernel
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
    · exact h81
    · exact h75

-- 127195 leaves in 1106 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 69 (s 108 (s 84 (s 97 (s 115 (k 6 8 0x451af5b830dbe13b9d1f32c9de54f2cb28921e331928ffcbf23745a6ff13e5697ede98a54b4529a8b56859b0da67b2fda0deb (by decide +kernel))
    (k 8 14 0xa4a1d0b8deb93ef6bd7a13f244e0c2b45ad7dee29a4c2e67c9ad4d6697c64c94ef426e54af689f83d52adebd188d3e13353a9524a41a9109ce4eb894161d12b4e73447c266f58d78aa5c6f42f6b0b1097830adc68b201bda9377194dc9af575cd63788dbbfaf5219fcc6fd156b91ad128f9d09f05830ad868b4efea65a64def43a6d5bc469578346cbf508d7eac1856e95aea98291839cd07f72825f77974b3752664c99b9e173e1da6a130ad36c30f5775cd635a730cfd25e1952e95eb43d2fdeb54a27bd655ead8539ee5ea0b74a2f991d5fe374b9cff1d63c12f0663 (by decide +kernel)))
    (s 89 (k 8 13 0x8929de2374c9dd329b2fab8508094227304bd735a0c3267fe64feadd34bff1b63ef25d992074de9a9cd6b9ad0f63544de093aa7dbaa1e9c32637f21b0aa535c9e94cb7ca86192ef56a94de75d4eb5ea4fff60154b9bc792970c0d37e3c198c128949a9cd6926cdea371b2d34c0a85e14e7359ad2e68309a4b77916c0322cd9b198e9a9dc7c31aec6f1ec30319f2a0b3509c95eac769538e35c29cde3d8c4e9dea598e6ba8e9bec39297e466a563c743 (by decide +kernel))
    (s 101 (k 7 12 0x16f863a4da21e677a0d52587c7d645a8d15faf0273d18e54695609c1ee50fb009c19cefa6c804a7306ab4ff2708b0e25825388739a47b0c19cec69ee6c1fee4a7322c3f8fb36fd55b55ba8d7ea4e6cb48bc1aadc38f2c624c2b7495e67e10ed42949dfcb358563ce10ee9ca5a658dff554ffbe4e64234c98673b84e72703865e3d5a8c1c94d5f63ce69b41a6c3fdc660af0663 (by decide +kernel))
    (s 109 (k 7 11 0xe4c33581e09eaa499d3935852d6dd2e795a248ae15ad37a2959d18ccb2be103c15ad9928d36b88a3cd5ef66a9762faccfffb755f9daf4bf69b5fbdaeabc51bc54ee641404d6b05b17865c7378bf4ff3939fc6f5b5679623ca16097aff78972b54bf56e9739963984c5013628523d0a12a5825eb0523d2a2b91cd66b756bd6fdda8f691ebc12d26c29cd5320cbaafc783 (by decide +kernel))
    (s 85 (k 8 14 0x3ab9e142bf4adee78af17c813aa479cee15bc48e70d3866f127c319bc799aa5967c7a7a172d9be088f12e4fab2762cc78344c9e162d36f978a27c9c1275d8b54b56a99065b8c66ae61c1f8c969ce54c82dde70dda33fdad35a6d6ec69a3386158d629f0c54a7dfc1891aa5cb4142bf7c5d2d0a978ed412e4783a4cad3e6601f1ad6e870ba7ad06fd4b5f20c919a5256eab937e3cd0a1a637f004d9673b250bdaf12683 (by decide +kernel))
    (k 8 15 0x846f0c990f107e1d377865e879b5e8b468e71bcd685253f5739cedf25592d5bcc8790341d965bd82e55ad865ef2cd5702d6c6659e58a52858244bd1bd5ca53baa4d9a243bf644beb39f824469d665beca9e9cc4fb0aa53fb3da37b85b77de19ced0b91cd76b2559a7334d4dd2fddc1d665d292fc4fbcaf59cee16286c3e37b9489ff55eb39da174aab5a9997b994c81e6593acf9b0e1235f923419a85aa44bfac2b99a69ba6e24a36f5be6d4cf5e196ed57be113ec5fb97fabfb27fb0ae4be4af05fe2fd6a30c1d55ee65b197f4f99a499799fef72bdf494b91c30bf33fd635c6c5f8f0663 (by decide +kernel)))))))
    (s 120 (s 97 (k 8 13 0x8b2983d5275c9905f5ad197b352f9c9d373a2de2c530594d2ed558a04c53e76a566431660351284d56997cce8b71269b3fc15c97f364a0f2912e0b94f11a7d369306b21dd6e983c09d2e73aeea7505996e90a7498f8b2ad06a2d023bcbb6caf4acee9368de4372fd24351bad31bc53410b14c15d78a6351c2a1e4b7437bd5566af41b4c8358a91cc3a85ea8d65db19b877aaada9a4d2561951b6d469bd2b25827aceb4552247fbc5eb52abdcfd750560e01dad43fdd0d19afa4669a9e1ee86bf19298d4625e85fdfe34723 (by decide +kernel))
    (s 89 (k 8 14 0x23592845ae5377826734de41f9291e0f8f4ac77ad0e22164fd7bcd86cf6b7c2eb6ea4eb5fd619b1cd68739a3493c269b32f0f56ca6df2a730b8cd37e364e1607703b5d85fb818db6436078cbd9cdfac69a4de067b91cd7833182991ceab408f36f69939ad0709d6529eb2336bffab959d48f07e355a04ca4dab4519731ae9578549cce607d58d5ff64fd789016ce6d2b26ce63353ee73614b31cd6e921a67818319b2cc1cd8436bf10691e0fc743 (by decide +kernel))
    (s 101 (k 6 11 0x2adb3b05aff660e65a1eebd6c41f0f11a75cea960b32cab1c9105fea73b5583e076a546580df53a82c66f555e8417fac0fd4e7725dd7aa6314d995e2cde15e1783 (by decide +kernel))
    (s 109 (k 8 13 0x34dea066b0aacce486e16734c7f5ca99d6b32caf35355a3184b5bacf650b32d46f93ccd72be39512e6083b27f18bedf2a7c5567c68cd92b5846c534deae47c9a5a7d996ab56bfc46507a591cac8acdf8ca37d9b581a9f0c57399532e544beb862beaf5387ecd625adc1f52b46cbada6f5ed35abfd29723f199eda6c9ccb80df1953c1a6d4a3e12cde14e4ce7f2a6587d212c94cf7cc1f8f5ad091673585233b4a17ba9564932ebc1f8dab (by decide +kernel))
    (s 85 (k 7 13 0xec9cd42c6bf2cdea59274ff29f8fd12e1d2fc60912e099bc69f1e2b69a134c9ce67f0ee53ccf3586d0ace681420ad6b5b3cad1a983f1d0e1a502fd7269d6b5bccb9e13accbaca22f969a923249d017ab2028e96b7aaa971a6d3accbf1a395658d74b0799ffb46f148d31270c1a0fd4e876a30954bf18df14191ab2dab (by decide +kernel))
    (s 121 (k 8 12 0x6a95faa090aec63349b9666fb5eaec65340855996190a2a5adf27548bfbf95f355aad710352d16c1ee9f337c8fc7592af9ac5e781864c82adf78b8b35ca8bef142bacd8eed934b294aeae46737ef0ae72ddd68e8cba52cc0e4624efacdf8ca372b2b35cad8a7da243303fae56c5aff96ea41f3f199edf2199bef3be30abdddacd52eed56f42366170936fe02aeb24a27505c2d32fd5c3e542cbd87afbe09b3a158ec12e354aa378da985cd723bcb573a83db8872cdaee1d366fb1fb70d373fbc9b97fb8d6fdc3d9a6127031a783 (by decide +kernel))
    (k 6 10 0x904b904b5449d0dab54afe3d169976a09e2effad5258d7fda5986bcadeafeb61a73f122978341967ab0fcb55eb54b5ae8a9ed4e87e37cbe4ab43da6eba6f16e946e738ab6aecb (by decide +kernel))))))))
    (s 138 (s 109 (k 7 14 0x3b2a7edb1588d02eca9d4b2264c8506cd1254a0adcc89345c0ed3b69d32dd063a352a679712dbbaf072bf95195c53563974e0c46ad6574abde4e4592a8f3bd50cc9e248f84e7fe3128ce2bead36bdee7c5c8a312bdf0ed5e3cae1027bd76c9ceb11aa109916f90e288ae6b0ce2d1ed3698d400cf87d7402b (by decide +kernel))
    (s 101 (k 5 9 0x7cb1ec8931580dadc25fc61c16f50f7426bb596e57d358a836b99ac69b1c2b (by decide +kernel))
    (s 97 (k 7 12 0x235ebd39942d4ef94263e124c12d448dca169254dcb64b97b89a618d623583e0351bf8c1b9d734be06bb06c965f62378796e5b11b2ac1b31a3484f5239baf06c30af56f922a1f493bca975817eac1f847865deb8cdb2dbbe07ebeb271e40cb7a4026b53baf0743 (by decide +kernel))
    (s 125 (k 6 9 0xc99773e5765f2b5f0fb3e415b5f2a8ce647cb1cb9d09a8c6b85ad465c2b921525a235de908c384cbf511683 (by decide +kernel))
    (s 89 (k 7 11 0x4d43f828ea9a250fd09bed969decb72b0e64b9795147eb596953a2fc6435ef2efabd50725ca42193e1a0c1536d07dcf9464e5f62d53e1e3350c1486a0027952a87512fb01b432e65b4cbcd39fef32d527f8d733d2db0e89121308d9d65cb51f0c6b (by decide +kernel))
    (k 8 17 0x256bcd1250da86690f519f154d1afd3519c8c6b648f0c91231a7306d126234e77834180d5aed4a3f8c1273fa5ab434f0faa5ca192971a906434e712bd16acfaa3707685fadb0cdb6977a341989ec4fba4b4f4ecad3d033609b7fcd13ec09da5077933f8e50b4a64a842212ef379c39b37239d8d3ccb511224b98397c4b61261f21de90d3466359252b0ebb68321372c455fdcbe2b0cce7e5f5d1116f5a92736466296b60d826b26dd6984d6a783a1f8cc68d7c5f2d5e1e0c6685e83126a3 (by decide +kernel)))))))
    (s 66 (s 156 (k 8 14 0x1f3f2bd4c71e0cc1295f26c82bd633654c5acd65deaf2b0cb07f68cf6419dacaca955b4a92e922dd20d59bf5eaecba3dd7999425068a6b36e4f146beb04980aed4ce65e1ec1315336334be31dac965751b24a139053f5b248f3015e64ce65cfed09b8dd3e5fea45aa84df390c050e8b86526349af7e8e866605add7de6c67ecb7233270a475e42d948e14059147e0ab369921080cc98d69931f994a263372301856e306bbbc3b509b5dbf58242741b87d6ef427440b6432d6a20e0b066cbea15fabaee833b481e8bcaf1b18dab5731e0e26c910dc6c3 (by decide +kernel))
    (s 183 (s 97 (k 7 12 0x76d33f8d7268b076a0de8342758df0a83eda67f846b05a75f93759d60c2b61b0dd1eb25e563b5ca40dee93278d192856e374a1327ef2ad6b1327b0d82c4b524b34dba5498370b8f066329b0404e913d1375e0fd60743 (by decide +kernel))
    (k 8 15 0x22448d5e8353cd4519fedadd8d7a34958683f0c953e521993fcb3a94b963a326659e50a03a6c6e9e2dd9ce5a869f2da6415d8370b4fbb8d8615ca4b604f81f5bd20cc7eb2a8334a06aecb3cb86bdf2ecc180d3a76e1455e8e95d31595d2e8e539780d22c72556016e0d861588d2bd0856d409d64abb1de5abb1dd319bc198c464ae7ca71a97fdeb937f9f31639f8637ae5193dd60c76ad361bc781a0e550e734e69d196c1d983319cd1db19f76667e48d5298767c3845bc67c0a078e8643 (by decide +kernel)))
    (s 174 (s 97 (k 7 11 0x43870bc46d11de37b2a1307bc30615b0e1f5427e56a0346b31aa5a37adc7eba2134db81acadd267f5a8cbde85951a51323864fdcc17639b869b94c9e336e306634591074502c768549e0b848549dc699ebaf0743 (by decide +kernel))
    (k 8 16 0x273476a87afca872aef68939d5bb1aff6e1d066be37cc1ef95acb4ca846850cd32e060b697ef52d068732ced9d0a05aad6aacd227967cf0315ddadfbc29b99a6f13c527e2c9f237a8cd96439e785ac30a71e0cc76b56b0f0af438250ed5d965b626ab3eb9487355a6599d73230f6b5698674a0683e4c649607e325c49140dd9d0d1c3d0472a878c76d2911cd71fd7c31ac87d34af7caa72a41668aebf19a643b3c19e5abd1ba9de79cac9496fb70990dfce6e1ce764b03e5f1fd643607832a57661ccc78a035d9e8c56f893f2f4da3dd6b116337c72857adc24d87092a55b19b07f9825ad25633185623 (by decide +kernel)))
    (s 192 (s 134 (k 6 10 0x267d44600af4da3543d447634c88d06a0372cd4d78b04f4da19d62b71b1df19b8f72c271fad865bd5e5703 (by decide +kernel))
    (s 127 (k 7 12 0x59f6b742d72777d46637aa4e709107e05516aecbe58cffdfe30e634dba3bcc1eeb6081b85363ded42304415ceb7cde7a879a13118e50fc073e2af08a3dcade1f5b2d1fc96c0fad0f64956f4d83a556a3344b91d2d6aabeebc1c2c7703594d2efe28603 (by decide +kernel))
    (s 92 (k 6 12 0x16a4ffe2c399ec89609864b15c9ce6d250869b33b5025b60f61a0e17cb0fa22b81b2479b5a2416c1787448d0cf20ccf63 (by decide +kernel))
    (s 155 (k 7 11 0x54afb12a67c182039ca10ea4892c324da6401d656237a6d3e5e52b41f0f1d1fe56b21c41679601a6e18cde0c018ce774acbd5c9ce6e1c419dd98e41c1b0e146b74f1e6701a16ea87d000cb609deeb7dbd1ac0ce09d614c56f9f9475258ad833f178ac06909ab3 (by decide +kernel))
    (s 169 (k 7 14 0x6299f4201a1480e1e2aafa2ca6ef75b84814d15009019b6d75aad8a892b705335400cc5b74a15c52c019d86e56992535b84814ec6c10a4a36346a0677db39d8ade50eecc95abc6c0d4066a8a01c635926c52808f6901996c369df41f95a8fa10efbdae59d9853148a49b6b406c72b63c60cc94a9c81b1ca64719b5670a47a3e845a3e8766c15653b54301a66146e031ad0b (by decide +kernel))
    (k 7 13 0x29002901838e9a6d7064e1400d08d07583674ce82ad9274bcddb92a035e2e920e0fabb533e1d5343f1c0e942be152f162b4ea4b068305772fc925757599244298315441d664e470b17e2db5b1e1cc6c3549ceb2f4e8d60e386431ae46e299f068bd74ac77035c3091e743019f3 (by decide +kernel)))))))
    (s 95 (k 6 9 0x3aba8d76515c74cf969b6888f6dac1d400cd86159e747eabdc946ff0156db1db4437a642bacdce68986e3 (by decide +kernel))
    (s 128 (k 5 6 0x660e9941e874d811ae6021e12e5e8a8643 (by decide +kernel))
    (s 62 (k 6 9 0x767896a0e6a8086295a01b252bf4de234dc1e130928d91ef528fd0e956b7cb493b5589723c1f2406ad7d0082cf0c1bb30a0c80cab (by decide +kernel))
    (s 161 (k 6 11 0x17ddfdab5e3eb0a8ac3f2be4ce0b00af06238511a635a0188d3e1975e4a6792fd6c349a5c0ad0619adc82c8956b8e438480c6b (by decide +kernel))
    (s 172 (k 8 12 0x1641247fad9654061588d439558dcbe64feadf243c198cd383468a8a21b72f92d825d9550f1513e688b38647ada6f887e4b9d6d113ec063594de501058674e358a502a8703949a91dc7c364d2c966701b95f2689876adc39f99671e0f530555febe830a5e69f0c999d12569933b0d61b806684c4b7eb779574db1e2c023d0c1c388d922fdc191c6b1dd826c98228071d2f2d175fb83a21dc297302c517393bcb3628bafd8a4ef4ac4da3f78a5ce7cf9215c2deaa2edb7834c9893dc72586234eb94e10a5c695f0d146f64b841e2519a2883163067cb588537790cd3c5a2458543cfd46b0b42651b (by decide +kernel))
    (k 7 11 0xf934d6ab5d9fd4ab33e1d178f1ac94a8ce23f512e27252cf8570ad1f289cc60f25d8c1076b686235c9c214f98d64384c05aa0935094a958d60334d83ee1c44ab1a6c1a6edb73904dab6db6db8da9a365d73da6fd5a9c66e47ebc594790ae1cc06a138819bb3d1a84a2eadb6b074798019b0f0b651b (by decide +kernel)))))))))))
    (s 57 (s 156 (s 150 (k 7 12 0xfce8b5f3f339583c592647d5aab9e28cb4611ee6321a47a180cf319954cb60cae56b5b39a671ee8e8e476a4781735e25df8590d779d92c399c0695287e385853141b0419824419c0209ac56dab57958642844996adc6c3 (by decide +kernel))
    (s 141 (k 8 13 0x19265f478b08e9ca5c6d77993dc0260f929ae462b6880bd570c3bca54648f8ce5735d24a979cae4b74ba46b325ed060570cd6e3472a8b5c8333395b861956d13ae2b5c6d609c2d37c8c08194cdee34af19bc7395928071b0cdb7199bdd5c6b9106019a2b9e8a192f161820597ef540ffc9092ef6a538efb6099bf572b6660a0b2f0859d242849066948b97cd7440cde39cad86b5b (by decide +kernel))
    (s 168 (k 7 14 0x46708eba6dbadd647a97591d56c2686484df959a915165b72f90c35ad82a7200114c00b2acd82e1ccf43c6ca036b478a41179973f135665bccea4db56472a332dc25db3660d07175be57855f26c0a5db5666a8119a7ac36e56b4e0b4db458b0dcb64d064db35c35b886bd6e38cdfe7156b0667b23521fafe4c62346336d00e4b (by decide +kernel))
    (s 186 (k 8 12 0xe4e5e0c9f88199a912570f5ef4678a9cc2bcd39a833a60a172322ed64e0b6df5ade573586495ea864545ba71a1c559065a8fdf6bcfd9a0dc56f97aa3ce3366392eb23592f3a7ac0f5c3d0e1c8e1adcf537ea768d5448cc9c215c66f538996d60e1c048e0b25339aba4c6140392dc75dda0fc26c3f44a79732ba9a34a21596b764a6740fced546342bb852fdcd70c9128082dc6c3 (by decide +kernel))
    (s 90 (k 5 8 0x9c82aaabf5ad65735b2d95270e20c7259a91517aa2b231ce56c3 (by decide +kernel))
    (s 54 (k 6 10 0x7ad12274eabf7b6cbae3dae1247d96bdb658cb854d38e4649a3c0b0499e166f71a562aa116ebb5ca70ccc14bf764c3 (by decide +kernel))
    (s 78 (k 6 10 0x3a5148bfca1cc62115d203105fb448687bf548b10ccd922b72f2202cf39525e66cbf55929c77db21a14e792a202b2d970b (by decide +kernel))
    (k 8 14 0x1597232fd64e9ca5f2e3daf57c88bd669c723d50a65e454405ae4bfeccb261bac4ddac0a124420bf689cd9ad9992440d0a7c45785ca68980159625b75a0fea5d5c48ca3799bad560e30f2332de65191c66dcb15a9fbc6671b525926e33c4aaf791082fda20f8fbc2a6b66799d502d191df6c06c93002b2d18ac2cc36099bc9325d16a76a438e26b94930cd9d77ed64b8809923cdaf1f3d55eb052045882fdba837ca0cc9c0b2f6135e3a154c6e3666b92af79bdb27f9663d5a2ccc9795c51cdaafd9614a56e3bedbad1490159649c3881ad5f03515e1655b (by decide +kernel)))))))))
    (s 192 (s 101 (k 7 13 0x872a1ba3bfc9eb2501bad920fc6a6da2accd7f5929169366f8af47ab2746eab6ef7a67354bc39670e85da741927bac3a0c97a6c8d56ed0f3b1fdf0e1d0a55066598e46ede3ddc9af21ed52163357383f7a6b9aae1ba41e0e46e174d41f4dc2da1e6a991d8c2b (by decide +kernel))
    (s 97 (k 7 13 0x29a6795e7370f2314817dac94bbfe48a3c9175955adac8dc6f99119b84a6d821e7b5a81fd82a72a94a8848f32175c6496ab21eb27c2b8d0b919a6c9340c716b94a39af58a509ee4788798dcb (by decide +kernel))
    (s 109 (k 7 12 0x1f344bf4d62d36f9656820e597a11a279d385b5fb44a172387af11be3baf0f6b5fbd6e53fb387a1e3b2ec82d51ba5a8d12f0715a8c4ba5584f93e1cf2e0cbd5cbdeab32302c1249122031a0d7ad6b655da6026d8add6f908d42795e2b8dab (by decide +kernel))
    (s 121 (k 8 17 0x113e086c5f6b02148f12feb2cd2a56098cdda6f66c13a947ec6c66e0a46c358beacb22b7cf6a7ac9e3363bb0b70952acdfaf1325869a6ec634c87e4346ba1e4ffc5e2c46a932469d8c4f6237c71055dee4bd511b37a33b9b37967c60cf17abcadf2fdcf38a15991a6f97974b55b67d252d4624e16cad7272b71f695afcc9f5a2979d196f5e0d92536332d6c46ad7c46f17e95a19655fe4ca07eb67d4f95add7d34b3ec348bb1c0fae1aab16b0352df327ba7af0683 (by decide +kernel))
    (k 8 15 0x2e7a65dab913cd1250d93d7e50d7f932f572fb061a179178341c2d5a51fc73356f2204ad09690d3e3f8d5e3e50936ac5e18a1782787d5a6da5e1e56358e46b9449fe48f13c6b86830dad45a224b9c3f14351dad42397c9587ab27e222f8e49afd8a5c02f941973d7ed47e941b270a0396a70b8aebe18d68f1dd36b50b7274a136eb8573917e4a384f5113d517432192429af24a9c6b450bdd2245a0ecb (by decide +kernel))))))
    (s 165 (s 107 (k 7 11 0x54e5325078735ebfd46ba0f92e44609f5069eb434f87ebd43372bf1a8c935ff24d7ec1bcd4186da1fa476a9f888b478b0b35acf83066b8eeb95bce9d2ebc1f0c8764935158e8a0471a13c003 (by decide +kernel))
    (s 115 (k 6 10 0x10b56879e1e2bf73cbd7834d98d074d74c0c1e8dd209b8fbf309be444f469bc57190c36a1e400733482e74691f064a4712dd66c96ce4be7d2c8146ca8a3 (by decide +kernel))
    (s 131 (k 6 10 0x113ee8a1ecb39bd34c8abd9b599782b5584543fb15c5ed8fef95b2732f4bc198e92b9cafc6a31062a6560c62331a826fd5a0d967550664c06cd757a3 (by decide +kernel))
    (s 83 (k 6 11 0x1d44e8985894373abd52a7eff7eafdf57869c960a34f024d122344699756734e6e96158d3418ab6de9b35e0fd5849e3cc46636da69f2a33e1e2b (by decide +kernel))
    (k 8 17 0x32c54ad8d2490e07d6eb7c84f93aadbac0f0e155e80461596743fe47f1fd77fddb47b875794b937fa0e147f08d21f8d342cc6f8c66a37410b6ab39b85ccd849a6eeb1198e951220c60993c06a7180dcaf46aa8931a33928547f11a8cc87649d0a5c2d2a75baccf55f25106e65ce649d9b0e1c5783658bd5543560fe60942d3b511fe5410bad06cac34d3f07e1a1d954457c924cd679767a3a4c94a7ca0b93b0ddcc9759ff51a775a831e0f4b454db65a1c7365a305c3c572b466f0eab0f1798d6b (by decide +kernel))))))
    (s 183 (s 101 (k 6 10 0x2a8cd0aed6021fc6997462e72a08c7837e63942b16b0107b59258e7599856b7d34bb74a4ab5b36d853a285b27bac3c092df3072591c1669b550a74a0c50a92cc719b (by decide +kernel))
    (s 121 (k 7 14 0x4911bb95acafd1a244fe436afe117eabe4c9a9709810a25fd777b39b14a52bf5ddfc86a10d719a336ce65d0bfad269a4c9d9d4b13dc9659fa2c89ee6f13eb0f2b75b38d0166f603ff048571a1a7cc9c56f950a589311a23586ece532cc68d1197bbd0f5e0d73b9ba7aca897ef81827eff5dcc67c88c98d3b1a0c544f21b87fabbee1d4b42ed40b00cdbddbd603 (by decide +kernel))
    (k 8 16 0x169102da1aa7286bfcdde2923f0683f16356b897383e3ba4fbcabadd645c341ae50b8e44f54321e28cde1c2d3a73b0448be390c66f872fb0eae93958cd04b81ac96c0937c8de3b48f21f0d075341234f8fa378f9424f0f158248e298a123e609f1d0d4749538dfead5cab8f3de8890765ba672f5818f69718d749c7eb50d60c2b25f27abdebde24cc829123e74301e2a7b578cbf15c6696a05b838acd274429389357ab40459e44b9e7ab4507d35c01657e5da5e68930aeb07b901bd7a3 (by decide +kernel))))
    (s 101 (k 7 12 0xe9a17a1e5b479a700d5faa8dfbfd2158f3b1f2a57ccdd585a72340f05f283a58f73281a0c137df042ac7762ebd6b77d37a6d8e5375d8d21fe24286f609fbf13f41451b33c2bbf5bedc8cd37e9758a0a3278a53519e8e16990518d94dc6cb259888d37f598df9ca6c6108d85a6fb338548e33783 (by decide +kernel))
    (s 121 (k 8 16 0x227c22740b5e96b60457e8e7204c213e443f11bc04f13dc2a1fe443f8513c4f769b7ca9e4362b31ad45af1a24e885f5ddee476bde189b8efd6fcc46d8e6e1a6f9518a3cadf2c02bc10dabcd36eaa7b8f178466c87e5995eacc82bc5decb38bf5eed521a7c397efe552fc19313dc978a7932c29fbe2d8fed6c7edc32c28d3659d3fd6c6a31272b68f18d461a6dc62656997d9a3c8cfaed7787d7ef091fe0d370b8cc998d52d1bd78364b244b324dab4b194de3cca07eb67c4ca996a5a2486d8f532503fad56c149fb375bd78341928a8964a4aa5964c9f5a170b4ca1bac1bd603 (by decide +kernel))
    (k 8 12 0x35bbe890131592b1f94359a8f714a97d60d07c304f565450268749c3c5e24e1691726864aa48311ae5d19c9ca4034c6be1a8dd476de6f222f8e137ca32f590df3e297322e864b4095d3432e74ad411a194034c8be18d64324f90535f49538d6e939a84ef3be445a0ecb95a647bd12553d1982a17c1c31ae114dd684f20ac95289448b9c3973f2e86031cf9dc4504d8a4ad105a55e15d61e12e7b57b901bd60b4d519ba4c9f962a65c95e8cbd8efd7ef74a0326e4c83b79b0fe31cf5e8119917a3 (by decide +kernel))))))))
    (s 48 (s 156 (s 150 (k 7 10 0xc9649e70bb4e1196c19b25c2575992c4c8e315d0638bdae937925a1a08f9ad59d24cfc581699a498d578a4b2bc66836d92ac66cc9b8e47f378e5b4ce0ce1829ad96c9f6b2b85c6c3 (by decide +kernel))
    (s 186 (k 8 15 0x254a3f04f971e11d747f325ed60e54df794a89be599ecb2a4bd9b2504e391daa55272829d1017ab27710c1656c3248312893279ac1345820dcf335e6647968b95c9759da910946f5710ae4b1c8082dc6c0ab6035c1d7c8e996f52e7aad80daced02c8dc719b72bccd666438e8a0b4cc22bfc398c1a04325cbc479990e45faf2ccc0725896f5355f93c3397c9e6ba2cc9cd8291b8f130b9e6b4ac92e2d646c336d80dc8c65f46ab719ccc80be69c719bbcc335b8a282e102cbdcb25112706800d0f32a20633e15c975db (by decide +kernel))
    (s 96 (k 4 6 0x1396005b53970c2466df (by decide +kernel))
    (s 141 (k 6 11 0x1ab2724c3e5d263338e8aab7699bc0b39b9527d110d9a0a1a7183305c2566961957f528ed7ab2302d57095e2e7c149d866db (by decide +kernel))
    (s 159 (k 7 12 0x1798cc89ad2a9355fac980669525d15ac264e686b10adc68b0cabf794a478b08e9ca5c6d749d5c592f2bb2ed5671c8c0683958168da64a46c3aedd6592ca17803a755bacd64cb6740668a56c90017e2a332dad9369cac0b6084e520b8555b3aec97095a6d920571ed6c2d3c5e405eaa55ab0e12f9c1b8e466db (by decide +kernel))
    (k 8 14 0x15906e9465f478b08e9ca5c6d749b59be4b2b21b55f5db19acb6e391eaea99f2b02c92e2430ebbf794a04c20595cd609a2f324b8a63067c90aaada54970a37c28e7eaf00d5aeabe5b54596cc9928f26bc70e602b71a2c32add6593ea74eab6c9c2ac996eb274c1983c7a57f90bc52014665b5d26d395816c109d666f64a8c2aad9d7648d7d92a308e9a569b7f325b8dac06e5e05925c30e73347350f71dab0e466db (by decide +kernel)))))))
    (s 174 (s 85 (k 7 11 0x3ce8d408c572f8f295e0cf32f92b0b86142c16c9f0785e58a50397f563338c16d87fea2b42641d34dc76490f18deb46c22d9265a74593d0df26c2c86469eaade43b9a47b1e391e0cd40663 (by decide +kernel))
    (s 92 (k 6 12 0x19692bd6208fb27c9d79b46304ef708cbe7a3ce25a927b7306631add86ce695e75d69d2f1e4b2599d2b64af369099cd70671a0447a30b (by decide +kernel))
    (s 134 (k 4 6 0x1c9073dd44e45885fa1098f3c2 (by decide +kernel))
    (s 127 (k 6 11 0x729571e0f9711cd1aed86fca832f9f05e0e476bab586e581f3f93199099d3656a63af7649d32aec024a35fb0d9766503f972304a152b04208f6b1e7099f0e4b2788f0b (by decide +kernel))
    (k 8 12 0xb573ec50d4ac39288d1c2e46ca3df8bf3a370bb59291e0e86f900eb2e7e209ded493f072332d873fcf161ca81b191f4a986561c0923553023f2558363948d76c369523faf46f10327e1c93256267f2e461cd59de4520def371b3a6eaec7480cc76b4cf79757a97d80ceba50ae0c53d12e74b49badbb1a9de613adc4b6cc9ba441d745440664ce98693fcd907c38031fd76b68e4b37e8c6a174d0c93a3257a3180dc98327c23cf0b0ed5f99043a572d246729b27e56e0061cd0b (by decide +kernel))))))
    (s 165 (s 126 (k 7 13 0x656520f5b27d4ca0e8351a5a29a54306cd2a1699e54e04d6b1500c923e2acba31f2ecc4e3518d78a41c8793e6add08cb10ad9307366167b60947ebf5c0abc18a6294e43d44689502a34cc763 (by decide +kernel))
    (s 114 (k 6 11 0x2941e2138454337af7ab1e1cc7640d0404325402384fae1e07090ac38d12d0e464ab45580c56b24435a27454a1c2c56e3469d7890c6a3 (by decide +kernel))
    (s 54 (k 8 14 0x14970eb44c93af53221beda3c465b3a724ae26b9414e64f6dd4ae2ceb9aeb374b0a37a5653703a45d67e1878f75bf2dd267227666ac089a9cd765da273c66eab68a5f44794bebfbc0ebacddef6964b86036337298aeab699ca8aa59231d96c399cdb2ce7608d87eeba1ccebac83c58a5838d2bd4a50394e24739223ae161cd6ccf330f9e95ea52893239ae8987564919a674ac95c727476b19bcaa0d647833af1c0c3b5f3ed3958a681d605853 (by decide +kernel))
    (s 42 (k 7 14 0x432942f01285eac4695c18d470815a4a349e4b6085926838c4d82870efa225a511a0d1a18c29d86cbb71933b09be88f3098e4b870ee34ae52e00b88150fdad538732f92885678c9e8592a8e47e5ea733c583c7ed0f35a68b96d01666c40e2c8bb5f3c57acde671192e8ca6c248743c521470520e31af0b (by decide +kernel))
    (k 8 14 0x14902e8342958a116c01331ba4c2f79242ff34a74e2d92059cd25d27b828f82a20869d2b05e723c1fa99e4fb51efb47b646c311e640bd60e0a35f1645def6cb1539e88a985a649746205234d55c8ca34d299e54f644a2374e015b9d8ab93d18966b6420f24b4351f8ed2e71bdd70eb41083c5e1432192b9c946f61c27050c06ab6d4bf68ab5de49633f25aedbbd92e56f56fbace1f845566eb387b480c852956bce52e233f934e6833fbf268573588d4ac6998c4b775f (by decide +kernel))))))
    (s 54 (k 7 13 0x668f84a74c8e547a045654fe33cd1fcc824d3279518d37e78a39b2f402df0233daa34df0d6a34a639c3f8b2d0221237a8c4b550c8d7b3a0f86ad05167ea9f2085a24e07837c8508cc64b991e76b42466a87b0630a3fc927cbb5aa860db9603043be8d338f309a45c5c30b96ccec26b7550e521c643 (by decide +kernel))
    (s 114 (k 7 14 0x6aa7c58515e034d53e31228ec843f34c9ed1a51884a78a2aa3b21025c247d93dde92cf2a424deb0e4a23870e3c4198c56849c1a03cc868d38c876b271bc269d50d83b0e0c2b55a234ff727dab593ebee4fc55daa5ddecc603 (by decide +kernel))
    (s 150 (k 8 15 0x6aa735538ad97c356813033c993d188858bd4e299541d9634cf2a721ba31024d54d547e37e62be073658e7478a23548dea34a78a6b14a33cb8d18815b2c4b1488470e208906e9f3f0a190e13271bd8e4af481d3a371ba6bfe034a80ce8603870f6b632593997c399280d5f0c00126f132d9f3dc81c84204c30f038c80c38f0ab840b8ac6acd14bf12908192b1cd54b7a01a167b569156f9acd7c6014663 (by decide +kernel))
    (s 42 (k 7 13 0x361c3929de6392ec6c9e659c78bd42a306ea2371acc94e503394e505331ca72f74d0dc626f17ac0998a6023c4a2c9ee019d2c90105331d86cbb60bc54a3ce136146d6ca0afcfd45761c418c1ccb8e800e47e5a2d1d962be5aeb40a6b71f93292cc695ea506ed0f3257aa498f8b5a6eae1cb6809140a0f636b8b22c146fd00ba0c60c14be884709a390f0b (by decide +kernel))
    (k 9 17 0x328d74aef95165a294462582ba5ab11e365b243d021ba7c9cfaac3a00339b27e25ebc4b37bbdb2d538732b31c2a9c56cb04e8c43f705b21025a674253446f100941d021ba7c9cee961d001aed79acc60db26ef20ce6c96f589cacc68ce33c4d423c0d1fbc6557062129b258f7a9212e539480c7c9063321327722edc3e5ad006294060867ce16c932991034d29c2c28d355b2726258e583aa3f1ddf70e2086fde8331864cf4313e4e3d56180e570f3aec0963348c088757b54f5f89298faab748edbb4534f5a3c483256a110ed3801c966b2931da5c6436a6994c8d129a6745288c4bac88f1a650f40861b5ef108f9603658cfc9f8966f77bc4bd789cacc62a2a206ba531c88f1ba6484b94e52031a260b7ab4a1f25860314a030433e60a39b2e9245a310391023bc60ba1298aa9ec840964a378841408729cbd812d0c06bb6f3779067364b7ac584a62a6bcacc68ccf2a7b2446ba5354bd10d720d1072425b2f8c549444964af598dd347602b24f46301ea83217190da9a6416ca16c842531a70a2a34dd324e4c4b1c88f18a443aa0e810dd347259bd86e97180dd6f3aff92c86852ef6f493540732b31d5ec1b775f (by decide +kernel)))))))))
    (s 39 (s 156 (s 97 (k 7 10 0x18dc017c6746e34c8e9d1ce45bed481ac36856e374a1d15402f1ec3745aae0f98d62bc28f19fc146bd4dd60c2b618ad5fccfe4360f422a7ad14a96b86ea0b06638c91e3375c278f7004a372bcc6643d7804892dd84d6a6424743 (by decide +kernel))
    (s 121 (k 7 11 0x666ff0198be56fdef455e8dd38b969d264df303b55ad634190d93b0802dccadfa1c9bc17c743219264f0d0e3243429c68482f16124dd77d0869804991956e4b04f92d6c148e1923c0faf9604565b56f0e193d7b9c1fcaa8a3d82ad682b1f8c577f949a836a8cbc50ae0ba0190a45a7df2f8d47abf7a85adb33c1baa104f11b9537b05ad9cdc3c9fd479c9623 (by decide +kernel))
    (k 8 15 0x5280730346aa23148670e8057b3d5e516d5a25354e502506258d6bb6b7eea8381f0e54c89342b438aa81aecbf511a17896231a66b77deacaa0ea83846f4103e1fe4c96b21ecbd50a95ea32053f307eca946ca8d443bd18ae811a3315f5758ad47c9053e4d7a375ecca7061588c498a444ad1be538711856199bc1819a2f2f3db8364654e866b14a76a3c90772bc1e8fc7ab6fda1aa332a261a1e1e3e531c14f83b54fc3718d7aa348bd78b8702cac52037c654e8643 (by decide +kernel))))
    (s 174 (s 97 (k 7 11 0x268de2997de5802bf5874795de6c3e1b42b14f97437ca4f83d5324ad65a5cc94c98d7a1eb71ba50f0ba459c2dde97a11474435b2fe509ca70615b0c568f2d5ac650b7c956f5fa9276fb631d6672793e09f214dcf06639cf921f6ae902eeb65a8b61b16e1c50634542bbf0743 (by decide +kernel))
    (s 89 (k 7 11 0x434bb9245bf0c40e5d50765ca8b79532d0f8b279ed91e3eb9560dc42ff327b70cb0cfdfabc29f7737c6a3c198fd2f5825f232ff75419735c87192b5976fd137d2b0f235182459f0c6b1da8447b8e7b786a17a993b0d3a5a7dcb1b351e2d17839ce9ee5a6f05a2f181743 (by decide +kernel))
    (s 121 (k 8 13 0x4337bb192b5bc6ea3ce21229a65ae788ca07d34a69976341be56f8bd4e4354f4620fbfa6993d655e8e15afc274f21a142b03faec0f37495e846588e15a8b9b065f567d7d951b2c00aed64faafca536c17d5af0cb75a74bbdf3220b955e60b40b6c9d7925926cb6dc67ef09fed42d6c9280d9df6e1bbc796abc32cb6af24fa0a09361956eb5be53ffc6683e8425466cd999ed9065f0ee852932e5215e2c9f294785c2559f7a8948572a5481e8cb6e783 (by decide +kernel))
    (k 8 13 0xcb735d340c9e8ea6c9d5247f579419c3c564ab586f41d4d2541c0e5693006bc1ad47eed5d9609c385e2342f12c4634cd692c7a3232541e50d777d1bc7381070321aa79541ba5abb2c960fd7cacd6157983caf56640a7e7336d7e0497d80877a3555583929937e624234662bea43d5bf0f15a8f927953d14d64b41d9e8c068ae974dc1b1c2b11893f5252cea370ac8b4daa9918371a6dcbe2be9a0447e0a1c01cd966b150c375a8dfa81e0e72f4d5e8d5707a15e1c47e3 (by decide +kernel)))))
    (s 126 (k 7 13 0x39766d665e60cce79d14a0972dc32efe2b1635aedacc674beb305359977db31a87457acb7bc1810c183634755123e9ecbb78d3ef15121b16359f32cba8930aee347be8df2e3395f574ae12bb0d8a78e35d32234233d1bc71bc13c7b210832192f8c5432641163e1a8ab5f8c198feb24e9e8b9543b2e86af4f5a5c81f070a8cf0a7441586031ac2b (by decide +kernel))
    (s 90 (k 6 10 0x5595116434c5229818ad962094425092fcf468cc554e2b80460372f8ad1893248a440573922a1f8c5616864334bdeb40b4365b532eb483b1f2997c390a16a02b0663 (by decide +kernel))
    (s 78 (k 6 12 0x15af11a0ddfcbf6156360683d3d5442ab562a437af15ad94cf6305e3d909e99467e126a1c13c321a2dde84c770031ad83be730a714c650b019ed1ac502c26f0c8743 (by decide +kernel))
    (s 114 (k 7 13 0x546bc4ad121af8d464a77c2b8e26c2a8d060b454321d9084545e52ef91e9fe4bbe532cac32327335ea148647d2ed635ac46c9e15e0c94820e12642331ae50a111ca8d72e056b56364e8582e86b5ce1e8603 (by decide +kernel))
    (s 42 (k 8 16 0xeb7c8958f75e10a6832b5600ac7765363247baf0b96d70aebe1a3444a3723c1996c73c4ca3ce52a9baca83267b19e5840f06acd33a040d04882a88253266a4725d97e250acc62945a180d0bd503c1c18093c658bace0cad0228281821e2035081a043c1a24b058278b07dd66d14c1e682283acde291e6a63c2d8eee125c2c06b83ae0c91c5946c5fb67f3e1cce82299277b08aece1dc6358d325446b6ad46290ac3e139e28e6c9e690eee374f83ae53849598ca6b0ccb (by decide +kernel))
    (k 9 15 0x65d009448dea3b221e925f9e8d57008d198a8dea7e38ad96206992f1d0e8f1c6b84f1e86430514c560c146f101594d5a2521d0fc64ae7251bd86b942c1430196d32ba470bc38025bbccbe6484430cf02af5247c2c3d05188d5490d816d5aec6632535a2eb2b45ef992ed9d10b256293e139196c15bd1413e31acd407aae247aac351e65ce0b878231c54e58665be578c90ad9deb9c232da3c419c2ce9b2649c6d60372febd7805c676814ca0b61b7344be5810cc22f80c98f0b6eb6538465b464e74ca367362bd446190a4180e4bd65507c192f86b1a719476b6ad5699302a60cdf44093ae161af324da6741288d552982d943a310fcd56e7e259246f53f1c7365881a6ca6aa3f1bab561c6f45820e16864375a003e513d73b4c4695e725e2687cb85870105aad3a49c948794a331896c1b775f (by decide +kernel)))))))))
    (s 150 (k 8 12 0x4cb97210a84ccc8cacb2f46301d67d3699c0f4fbc46f5ae0b4c0a5e806b582080f8664d36d961efc40f96abf7e57d59cd7cc546632d832b95ad6c139ae3918240b9acf3a76491e0a84cc60a0ab584d21d0fc64a6714adfc3a1ae4e398a0da26b3fc7255398c19b2d1bc0e4bf79f1418d04d6e9c0c18176b2572e14fa69020fa14bec46d1357959e5968d7348a00c566c12d464dc6c3 (by decide +kernel))
    (s 141 (s 90 (k 4 7 0x1299a9383420664340cde0e56c3 (by decide +kernel))
    (s 42 (k 6 11 0x14993cff532466f3325c28b2792c082988d21c30b36d7202e6b8cd167364fa2d50a1a7183304eaea8d6e34aed6ef948330521832b70c3 (by decide +kernel))
    (k 8 15 0x6dabd3d4a16290121470996f66ccd82ccb4519afaeb2a1698243466b868e530cd9e28902a53200019ff97e7a2047bd5f2eaf96906dad9265f64c91d3478f23c502d190c335057e6942002ff60cffcbf42f59023deaf93ad66fab29a4d8cb6d637b71b873af0b23c502d190c374c235e343bfdd64eba0d02d822adcca4647bd5f275acdf56534cb6d643b64997d069d3028591b0953ae04c394df48eff76993cffd17af29192c8f749ead06ad0e9b5926c4b7a921ae7dad16170b647e50ad9a71c8c08126789b2537b8d2b0573278305cd64b958a4038d866db (by decide +kernel))))
    (s 96 (s 90 (s 54 (k 4 5 0x754a0583ae57359268b (by decide +kernel))
    (s 27 (k 7 12 0x4b44817c643d26301ac32aa37399aa2618db05afdc1529896ab03190b7d92d122049f1fa4c6c956412ac8f1b60b5fb82a531221aac0c76fb2dbc505ab23c0d866c144bbf7a1a0c924a6244355818e7344499ad8636c06b0caa8d92d1212325478c81cd9a31e06c1b60b5fba504bd6cbe478c6409689782062eb70f116dcaea36c90a4902854d649a2f03625b (by decide +kernel))
    (k 8 15 0x4e66a8984e66a8984e6889335b0d2dce66a8985eee97609130d56195dd6c06b0caa8dce66a898636d93220a156619b9c9266ba2613924cd744c2f7603586500d61957bb01ac32b3f751b9cb005750ae6ba2c0dce66a898636c1b6c90a4916dcbe6b24d1625b19a246be321aac0c63344957c64355818c3363344873a7f190d5606306d9fee7345a9cbe6b613992a22db97cd70b0c4b667b (by decide +kernel))))
    (k 8 15 0x669af8e144b054a66a437501ae4cbe850ab3d499647bd56165ba4f57b4337c1a8969420190180d6065f42d49970ba15991ec86cd30b2dd27ab7ced637b2db2701a05ca668189474d932465bac9d702d5712385877fb01ae186a438ea63e2c2d9a9892eb2e4f5c4d5665647b21b34c2cb749eadf3b590ec4bf2939a672da45e549e6bf53a7acd48dc744797095c395299ae128fc938d866db (by decide +kernel)))
    (s 159 (s 126 (k 6 12 0x65a5c04c1f35b8d2283c13c5b285e00e9d56c06adfc38b0ab26c05b065e1766b32dea9b0e983305c2560bf932f6b3c9802ed6d419dacd6c3 (by decide +kernel))
    (s 174 (s 36 (k 5 9 0x1f97ca323610c2c3c2d946c54544600686995232ebb5b566b27029be898492f3 (by decide +kernel))
    (k 8 14 0x39709c8cbf2a00e9a3b58266f02e73ab95f962669c7235ce1c2fa23261d974ebed61748f71ae391a54e6880bb4dd16d3213dca46c336dc66411f379264ba2d51a6ad1566dc68b81866cef6a54a7d5c674c1337c96ab8e468ed78bd56b35816b92531a061e2c28966a43000a9eca428f761178647b6512eebe37eeea6385800c5b709501cfab5c015d96fd4ca8bab7571b58def53b409b58cce39181252e6430cdb629859afc30456a65a23d03447bbca523237cb530c5b709501c750afeacb623428ca8bab0532dac87625b (by decide +kernel)))
    (s 54 (k 6 10 0x1ab76aabf27ca7d41bad91f95239af2ba15e4f0d96c86c66aadb8d102a2d133a578f2ed3920ed64b0e42eb849280faed40056898232e46c3 (by decide +kernel))
    (k 8 15 0x1a9a3f1307bd3d4a16391229b05997a951daaa5ca4665b4cf023aaf8d101a2c0c66cd1299e0430da34e00385fbc3814630747ad1657e344aaf8cd4868b001dc765f28b2e91e7198c6f70a4755f1a2c00719bbc14bb622128fca6b37833190ec06bacd6cd71d06d1aadd6769191c66dc9e6e2d6eca6b8f6a3349649b12ddd7ef20ecd1a3d189381117eaa16ffacae6b4aa9b49ca7e7b519a4b7488d5bc04d6358993040056e3448a8517eb07ddf87b041132d8655b (by decide +kernel)))))
    (s 186 (k 7 13 0x7272facf103335224af92f4678aa9bd4c92382f56630743d72722fa6ad0121e57358671d159cbfc74322a2c142a211afde936a0ce3366732f5418cd857258664fb4e9d9b271aeb36e9ca9af53b58e0e3c8cc9ea6a6e548c2b71c2d06e4dad1795a0d5cc960a1e49f20382e12a311065b655661932e4735a264e51a4b182dc6c3 (by decide +kernel))
    (k 7 13 0x860a6fbda0c2a46692e7224d57af5576833cadc789248334a02a2d18261957c568252b24cd6734c955f71a95b8f12940545eab8b5729be46c336dce723b053584d8cd25c668bf532557ecb031c77b75683724e4c3aedca5928347b85e74eab76b24499232dca4e983364c92560a65b5c4dcbc0bd561a13352af799acac13428b066f93eaab7cad86b5b (by decide +kernel))))))))))))))
    (s 114 (s 101 (s 125 (k 5 7 0x548b0868772be5f113ac8b72a15f81c366916e63 (by decide +kernel))
    (s 131 (k 7 10 0x1f2d45792c0d0266a64f327503644becc7631c8b7454642d31d8d4b41b879915e6970de2e1f2b7c58ff6d837c43a1a299797fb53f69f24e6475e0ca9e2aa6d3eef23d1db265d1bb65c378cab0db4a65c87e909a9c3268cf06a4cd6e1c4bc6dc063e9a0b5ab2fdd6dda44b572b7a698c84becc990d46e2485837cab5b3daa9f3db75c8c1d47697ecb4c989086c4e169d52b5307e3636a336ac8690ce7683 (by decide +kernel))
    (s 119 (k 7 10 0x1a7143df255bd33499efa6d0eb2635198d00e0b6820d54fd2c8c06c5a93355afc1128062b4dc9e92435194360dde51bd1e951947b5270be64156c34e9a8e998d625062c4995369a07d284ca16c9c0685be709ab911571b5f699156d58b3 (by decide +kernel))
    (s 121 (k 8 13 0x4258699e559a99e60c6a2354f3bde999e03aa6d6b1ed72ec9b76175bad27d19fb522c8bc8c867b553ffb754d9dd76344fb5d2ce7f2319b999169b066a9d0abaac7a775c0f0683856b5a977dabf660f9391643e9b84b954dd982c874391b27c2322ac59fed6392dc10523754562e95a91b3805b5db9b790c146996c1d83b536e73700ed82e464334c860de16c964f6b2721b06b4deac02da739884a426b91eaa1fe4d461c971b4d6c1f6b358291ecd6e0bf7e83bc1785ea4dbdae09190d86c1cd857c860df5763 (by decide +kernel))
    (k 8 13 0x18bd3616a510d07d348317d370880b3bce29b381634532e435c3233b3b2daa6e41e4741b2d9bd3b8b28949b0f132db1abda3048b94025d66804663b488473264a84c5c0680d66804678b648664eab97dae4068b247091c89997c4d5fe5f0936a68a01120081931272d4d97d85119b736c871a6833b0fc0d221970e55ef96c6d821cbefc654d83ab5983ab598b49b0a33e560de3d5a8c153e6032ddf4d60de78da035a6a99381da990de5f186df2e120797d90ceb (by decide +kernel))))))
    (s 97 (s 115 (s 141 (k 6 8 0x19995b3d8ae2ec56e2707a14cff72a8314a12332e6a34dff6fd30fa7183aa9b3fdf8f56d28d63bd2e2170f540d4b (by decide +kernel))
    (k 8 14 0x7909ae3c6d34ffe80b9893d70f25c4d067a60eda69fed017345acdaefd47ba1799c1a338cddeb943c79c675269fa2d77ed0f3c1a21ddc3666ebc2c49a5709bdf892e7a4b55ae50619b4ea92ab406b4a8c2e7709b3da331aed7a641ffd5e6ff35b57ad7e92ff9fec32a5c4975866cfbd47fb60df8d15e5299eee6a97eac1dd6d124252e7fb754e5de832e72fbb9b41b07e1350f72e1c52c14388325f9a85c24b94f88773db3d2ff1ac95094b466f3476d16dd8ab50fbbdc3397b9b59839953127e598dbded1fe734bbc4dbf4cbe2697755fe68f74fb21e2d917343bf563de2bacf5e078e7479f8f7302142ed7e8a2dca352b17aecbcf7302c690edf6a98c9a9663 (by decide +kernel)))
    (s 127 (k 8 13 0x4e4f8d7f8fa9c97189c2d97c4765a5dc79bad2397771e0ed78f4a80477c9f05bb1ac546baf154575a35f0c9449a56a34af1af1d5eff2878d7f0d42b579e947b84a5e61837d60aa9926c8c6b06e94983d3af6b75953fcbeddaf0732dda1e5d7c3c1b0c54269f3aeefe6b3697953051efc9530f4fb65a2386ba566ea5edbf736dba77b3752634d164f627f5a33bccbe14d3e1a15314d3e1a256c3613b5ae70fdb50b1e7f5f0c547283ebc48f72a60c26a80e0a4bbec48311dc2951d6b120f1f65cfcb (by decide +kernel))
    (s 107 (k 8 12 0x24d8da95d2b9f0ba52aec1b448ec1ba909a2a90b275d2dafcc9996a70e2bccaa6a591953cca2b0640a9b427e592b060590a9bcb2554fcdee1a154de588ed869b51467c30e9b4cb813c5b4b9154d9f3858bd83a54d1596a0c5589a1396d90d70c4bc361c2c4c4c9d49b8d6a09a8de5f6a9bf2cb76c1d83ae486a94da04dbee906a3d4911ce4735a45d49a4d42e83a4b06d5362a27ddf83548efb5e1b06ed4aba725b11375a8962fcb919a6da6c8e3aa4eb1dbd56aa9f41a138da8b2387e4c3a54e66b553ebb55985a978da8345990d532371933 (by decide +kernel))
    (s 119 (s 66 (k 6 9 0x1734b887f6d1a49f0836b1754fd685bd3dcb5e0b50b33dfed21c240221ae369a241e783a4a12d7a25ccf61b785dfc87093063b409fe6498318d6b (by decide +kernel))
    (s 122 (k 6 9 0x84fa49b6892aa4981ffa17493047bfae1225c0947ff4fd667b91a9b7c809f258318d6b0ced02d3a153855be650b1e60583 (by decide +kernel))
    (k 8 13 0x10d54d23446ad76bf09a24d12a19344c76fbc4fd08db5da26309a64f0770b4cbd2e39fca7e96859a97991e7de0b706c1d520916be183f791feb6c07a60fde47f8583f84f4cab056bccc908d8dbb555c06e7058304ffe55ab412ae94ff7d647b11a77953d305a67b91a63f204d6b85a6b8c087983f2c9b71b5488ddc689153ea4e1c8d5bda689307c7f2cd32af5c12afeb7c988da5f809ad661d7ca93c4992a6f06a596ed36e2971c6f0eaf64a25c0834e36a84ac11a4a97e60e956f4d36985ac16957703c02c19935c95f0a16f5c15ac36f00af0b4bbfdad4f06a59a5091300ab33207885bd3fc99ec1478b5a2043cc1f9669b (by decide +kernel))))
    (k 7 11 0x4227fdef5da6ddea763b108e67b91b2f88eb590d0cfdf038da1981a9767d33f88da3d6b21e2be6b2f4e021296c5e554f94f8d6b2cf6d15a0d9b207c97ae4784b42facab30e8f7bbff244fe878d33db77f858309685f5fe610efc38084a5ce67369b1e0170753fc04db50f21b41fa2c79d3ef56bad34fbad267c3fac86d8d3e6a590f0663 (by decide +kernel))))))
    (s 89 (s 115 (s 121 (k 7 11 0x255b2b7d2fe6b4bfa8336297ea79542d87f902fc90fe8f7f9aaf134bf39a64ec6735668654f4bb4af874fb65b4bf3206697f5dd5bcc9d46d0e436125dd1edeb8c90e8cd57890a1b240643bd2ff1264c9f785db9bd597eec7e3d579ac4d76f8cf6b0a5b35f0f153be27cf45c2d1e7816664d4b (by decide +kernel))
    (s 137 (k 7 10 0x5297eb3817b58cc05d2b39a55c2bd52bf560dd5eea6a9f4f8c8f16ba3d2b4335bb2e464c990ede680d3a2df5bb2e1cd0232755d1756f15fb06b1cbed969916fb1b47b21a6fa56ad643b79b63568c9d574ab790d27dd8deb (by decide +kernel))
    (k 8 11 0xe9a9b2fbc5ad5db947b25f225f55aeaf60356fadfcbed738739f992d4096b7aeabedb2facf65f6f738d326f5a0ee6b0d1e52fdebfcf96a5966c3df2bd5d2539493ad89b2d9cbde9cf72c482c1d635b6d01a3cdef250af41f4afc876f2a8e8a5f6c38da87c23df068dd96e0aaebbb87a4aa6ec615973c4c25cce690d062cd0a654dd583757b09ae356b6a7aa97a9531dac31e7e5ead4dacfb17761535cb775a0ae1b5a9cae1d56a163cc2b056eeb4b9c00a858f361a57c3 (by decide +kernel))))
    (s 107 (s 133 (k 7 12 0x49ba7ae4584cdf3a7ea6ef2678322524e7e93546b932502b5a873bc1dab73b2c3499993f222654c122df94e95df3e60d86436172c8fecb64999533af73841b7cfa49112ba9a35c66a33fa9ac3845a2d25b4ea30f9aa6f135db5205321a4a5cda9dadd3ad54fdd1d7b18321a44ebba4ca4aa6d492397d8576a0a5df6a76a6ffaafd6f7b19f226236971cedc942d6e346bcbe3e1d6e3 (by decide +kernel))
    (k 8 13 0x52f291374a2d72024bec7239add8e5eb45a75e0ed2a371e26cecb6b7ee30ac1458144aa782f554ddd5777a859976c76a2dbad568b116dd627b5cc834fb0f53a266e4e8be5b6168c5ba56b683b7ed5e7fa4fea04d96b50ea1ba0e397dcd2a2dd3d976e88c995379ac3608c9d8f062342a5f2ad61a1bd2ffc174a6fb266e4e4c76b95248f6e5d604e36eaa738da9dd8b35ab5bb573cd51664d07ea55dc56ffd6d42f166e1198cd97cbb4a9ea5434d9938da5bf8da4df2a6972db8dbe5b920ed363519f3e57a22e43408e797df2f2b8ce946bb65ff57a132f2b6c28cf9dad8b49fec09857e3 (by decide +kernel)))
    (s 103 (s 133 (k 8 13 0x36539437c8e7e4cba15a44ca9b645867049a6fbc5691f199cb054b4e65942735b2dfbf4fc04bf2539dfedfbcb273fc1fedb1993a4a91cfc46e1e0f39fe9703e9a24f4d2fdf8339dad6ece133d4d39fe0d4f09a9ca5fbcc669bfdaa9f161ad91c0266a933b96c4c13547c1fc69bcf25fcc8b1f6deda55baa5ac99865cb9cd6fff297aedabc9791634c66b37327d7a5856b373f157c86b12bb619620ad3256ee925cc129782d4aabd82dd3f0634c2bd523d39dcf5735db23ebbba78f3166c3 (by decide +kernel))
    (s 121 (k 8 15 0x2511ab588d31a24cd6926160d3d2d96d1ef533c6b56bebc49acd72eccb5ac28f6f582d1dac5dc9a96eaea4bb81ca9c2231305ac40ac69deec06dfff0feba5a2d3658e5245091e1bb5adc962e16c1d724c16e4491e2dc1d8aeed1e71b2fbab5ae8bfaff359f6cd0635b65b22d66c245c5951b97dbd66b42bb514b327d37a6fde1ced6c854bd1938db04e5a7311a65e4e44d16c1f2775a446cc59d2eeb6c9c06e081cab175ea59f3 (by decide +kernel))
    (k 8 13 0xb1b9fd33d9ad161134b39fb11183d9ba775ad732088bb5841ee139fed620b3a5dbaeed63d2ef1758d626a3bdbd46b599aed2a566e1b6f89ecc22cc9dad04d25d9b11969119391d25865ce184c9dad09b2339d9f30cdefe6697fdb3a582508097e6b5d6eeafeead91ee4557bd3c69a2dbff90dabcd5e93a930723fb75c5a3dc8aaf7a58d3c1f28171a0cd01a35ccb933e561f960cb9ce6af4e4a947869f659bf90e7486997307493210daaec67cc2b (by decide +kernel))))
    (k 7 11 0x143244e36adfe1c6ea43f0ac32ab57335853d5a4590d21a15dcd5bda935b8fb337824f6c8d2c9905d8c66fd5664580261a74441bba7df6498c5e3269f84c9f4b9ad8176c334bf4e69fa933dd8c09991ef872b2b2a49ba2cc3a43589aad266436cbe839b80ae5641a7d0bd4d0d91930cb1e663 (by decide +kernel)))))
    (s 85 (s 115 (k 7 10 0x183b57ff239ddb702cd42fb6e042b18d393252ee8cf94bbc38760c258a5e8e730744b726eb5bf1bdeacfb5fa329ce1224a9b2e68ccf9ba81fd7acd60dc5e635d747efc12466f598e56d6dd23fdf26c7392efbd02a439af5e16e9bac0b54e9e8c54e9ef4fa6aa419983fde0debdc83205d8d837e3 (by decide +kernel))
    (s 103 (k 7 11 0x52e5c46bd2edf2add97119e0d3272857ebe7990d3ee4137d4e77a58d634ee6a918f7348f60d57b4b623a8d7c19729399d3fb3e5d241375d9c1b0f3f673b60ea26eb63b13fcb50ed13e9766b69711664deb1274919ac3c3d2e97f789f2b61d3c4b2ef9ce55ac31689e334e77a5ad6d368163586decc9c69bcd1a25325a23f63b969096ea4df19ba59ceec7c3 (by decide +kernel))
    (k 8 12 0x49aebc321fb4de39ced1b7fd832e7dfa69971269a73be18d375e38109360eb075e80bc1be527c1be4f5b8dd5d3a5d8cc76922ec1a8ffe70ce004adf8166bdeb5807ff5bb21d865efc147b1273343273b73d8065cf81ac321dbaa570c917f19feecb6ac94ca4fd4739d24a3917d8fbaddb93f5b7ed832634cc3aa9938ea17e96e913cc9a33fda4346bb92d35bb21dc0d70f4ed3a48cecbe9a05a913ee689e89465ded6b66523a5a73a9689e73869a330699604a4f86a3472045bf96da8d73fa6e98b5acd5a5b978c6b (by decide +kernel))))
    (s 125 (k 8 12 0x3dac1fb4ec94a4877d366fbbdc8dd64f3fd8ad956a76a64b7c0ddae4643697ef5b8f3377f2283bd0172af985ac327f85497c91cfd5fcaba15e248b91825130541b7ac7990d0c8138521d90f69f2add24a1931a64378e8b64e65c87625fe64f60c8f678723bbfa2d9390ecc715baa24cdd6b70268122d71a531a7d985126e94fb2fccc9b2d96da3360eea76956b081a4ceab91c2b893bd5d625c2c194987818d76922f2b5ef97dade4b466b9cd6a139d29aa6da6c0f06e960c194a6739d2e1f74b8d4b2aff68b1c83347bb48b119ca8b0876d35fb9ce8dae494eab0adab (by decide +kernel))
    (s 121 (s 91 (s 131 (k 8 13 0x61d26271f8591dda26ef659a7dd0d43d3864c046cb6d89b6d6db59b6db344588d5a1d7f98506d4ce77ca2b148b74ac63bbd534d4b05bf345b47a72ab5ae96a2d4e12eff269f7073b5da3453d18c4f86fe5c1cecd6993130bdf0db7ea91cedc6b131af2b69f7c34e751ef3f7c9a3f8efed5f9ad77bb59a8ad46d620f3acdd775382b51b5dbd9b1a970a3322cb30990f370759933559a95cb41a8f63cc66a37b7eaf28f605a274acbba7d16ce7f6a644e6ac41dac67e68cbfedf2dc74bb (by decide +kernel))
    (s 143 (k 7 10 0x951e2cdd54e7630c8f732ceb4ba44c32ec725be5c55e6b5536968b4cf3658cd6825c5dee06c1beda6c22eca11fedc3e6009eabf910f394ad68221f9cd3293d6b09eec72395abfecda0dc6d22c7b893ccc6d363091a5dacde6de4308586964cb1b0d39fa2d61a73baeda0d2efab0e7313d51ae9ce0683 (by decide +kernel))
    (s 119 (k 6 10 0x394cbb07cc6d9fabc5b2798d918138c5a7460c4348f91f0eef7cbf9b125b0619a699a0ae1cb1ee448683cd12e39190ef138389ff418887b893 (by decide +kernel))
    (k 8 12 0x60e81fdb42a4f903ce160c6b513d523c4da7fa983773d1292c4f6eb23af8583773d1292c87763b7ed1e1ee25c1685ebfffad12ed4e7a5a0e5685f0b0601a1483d2e532921dc2832676375e38f24f948f702eacc68109342c69866d6476ac3b590c1806c96036139da0f4b1dec234c99b0765321c0170bbda8d26e6b42acb6eb91b2eff658693ece76ea73f4e1328b41c0ff36759b018368826c769dea23c79c8dd723f658bbeb5812093266ffa491f271fdc34bfd2ce77448312ff699400a1ef624fd5ae2c74d121e72342feb (by decide +kernel)))))
    (k 8 12 0x2cbaa9e4dbf4b960356f59a6ced295e46c1bfdac7d4ab0d98ef5d68effeb465fe44f5ad605ee68bbb4c761a244cdd6e9673bdcad655d19bc382918f3fcd26324ce66893968b64e34ec7693602587f991e242bb516bf08f3aad4b3da8991f28170b4ead6da6a368ca5dad6dd56a40f37acab2c9122db18674846aa6d136360d80dd3d1357f21a15bd7aeeaa6d2ec7d65bd34db4a5d2aa7fef8dba78d35a7fb74ff5fad66aa652eeb1e703 (by decide +kernel)))
    (k 7 13 0x9925278d12d2691233759a12749724225d24f977dad0e624e868b44f04d6e5adc9e56e1d4990f51b8961d83635ae48926937b1f647fe7ceceed3e2d322ff69f2eb1e669123f73e49d136360d9ad99a8cc46ea9a7ce8f4cdf7aa734b12cbbf7fdd24eec7bfef6dd2c2bf52e66b54b12641d35b87bd3c6bae46b8c8f73afacf6911befcb7352ce778341f8 (by decide +kernel))))))))
    (s 96 (s 121 (s 103 (k 8 12 0x84d54babc43652bc139f236848c4bb5ccd96e97ced29755c4dd2dd265c12cc7bd898976a7c4499556e7baed6c9133d4faac321445a5aa6f06f900b36cfff423adb658660f7067d5f0915011a968993a24cb3da89919917ed12e0075b6a96b7acabf5eabcd45a1028cdfdfabd5f7e1c9646976596d323be894b7cd12cdf5aa9a8bfac974acb2590a9bef2dacccc94b718df6cfba5ad5ff74acb32a5e0c8b81fa9928f39b45f5c6d5bdcf7ad930a5754ce5f264ec5fb3272640c4b22d66812a673c06fdeea64a5aad5a36193d6dcf72f7b178025b8eb69b246aad6f7bac852e8763 (by decide +kernel))
    (s 83 (k 7 13 0xccada5cb7bf312b5ece7d3919a5df8e14bfe6cbcdad26e5f9599175ac87473da5b64627aad56ea355adcfb24c3a61893e2896da122b11b151b499e313cf6a8de6f9c4f10e6e6b35b69578c4f508b44f10e6e769b44a83dadcdeb71a217a2d3ae65c2d12f0345d2e9acddb869b5ae4b8daccd50a567c56946fd6cb6e47834d9d0f07ea69f80ab6964f819b0ab9023 (by decide +kernel))
    (s 91 (k 8 14 0x106c4d93ccb9480cd8c356b40e54b267bf5ac496dc2a179aedfa0ae3dda2d35caab796d9179953e15e78e86690ca8c56d2fe47158169358e69c4caeb3a71344aca16d9f0362e83a924eb853bc2acd44d645ba9a64b75a56125b16eb200b8af86f964ea5866cd16b137215daaa6731d332f12c449b1539b3666b49957ad775be60feca97930bc9d3075d2d8f6ed3af539f41a018ba2de2a92133a6a37cec373e70ac99aa6d1689e4b58e1469b549b3dca9fe475e97cf82ccb2ad16a72324cb4da24e806a700bc50e512702899dded169653990e072a096660b05e389aa22b99ba54a61bf5b4555996093aeb3553270ff7136ab12e46e3 (by decide +kernel))
    (s 115 (k 6 9 0x654f16e07b1aa78b7dca92de058678643e9b2b5174bcea58b3adabc55abc62d8fd9919e5fb90d5aa5e35ac0b0cc5e4386a3 (by decide +kernel))
    (k 8 14 0x112597eeb5aa6974e6d2c446daca841a6188fa74ea9536e3b550e42cd66e1eb364647d44bd35a04ecfec08a9b3fd80e2f7cd654fabc4859da8939426cc46c0ecfa8cc5c6de2cfef56a95ced6b02e935b5d2b5c3039ad169ada2eaa6d4b0caa64e126f26adf81bf1865cff2b4cb6f21fdccdaa8157bedb5fbcfb9bbec0dc9b6d9bfc919a96c4dc729dc8770cc5ea58b344c08ae1e29e4bff69a212e96072a67b9561b15b6de212c8f7f5e2a96e546ddee2b6278a5945b859876a9cb8ae02d74b2f91ba93d6e301c2c5f4e8de152c5b88cab (by decide +kernel))))))
    (s 97 (s 115 (s 103 (k 5 7 0x1792ef056a435d4e8b9896a3a583e4689d24d3bc4634a9b (by decide +kernel))
    (s 118 (k 7 9 0x4ad7a2922646a3436c518d7aeab3cbd603e2966fb23ed9e5265abdc4faaf1c6d51159fee36c6dc2721ddc8d51a7fb0b2fde2a9556ab60f54c435ac76ad303dfb935b94a43fd97359b814ba5f5a64d18248ad0b (by decide +kernel))
    (k 8 12 0x11b54425d538bce478a749c2dfad6160aa98ef614b244aa9986a4d8bd524f17eb25ba4f8eb2ff33da143849dd531fed6919924f2c352e92a9f6392d8a54ccb528ff69cf162f84a530dbe0ff78a7ff8a9cd9e7cbcad498b331a1921dc6d7a61937c84a5c2555b887d1eec6ad2110ed06890ed6a216f4e13c7c929674e36b163b48f4ac24653609690b0baad1284a71489ebc3ca942d1617342e470b03a54da0d42f4884252f0b3fd953 (by decide +kernel))))
    (s 119 (s 118 (k 7 10 0x28d51ac5eaf634ada67bc5a3fa31eb19b4bf791efd31b4effaf768d189bd3a4b033d9fef720b68bfeb5ef327a359ad4c4691e33c4c5208d62675a17a9366e4cf30d05c2499c2606898291a0d13d5244f26d5f07996a9bc1ee60f54fda9576a2ced553ebceb696f7cb26617237040d66a90982df7245e468b354da8d2fca372d6b (by decide +kernel))
    (k 8 13 0x2e6c9ea79a6d5537221385933cc937cdb2f249865915a846194d4211cadd61e95537834dfe2b44b8291d5654e162f578cb9df4a65fcb95b834ef32785ba56127c2cad541419d1ecbc39836f38788ceb19a234390b6d765cfcb527db468ab7e8690baccffccf7c33fdb4d0ee0c226edc9a2433dda50be1d644f500ae5e56cac5c9fe0b04a9b850b85ba0abb5acb96e92ffa8d6bf2c59d258f49850eeb9f2f0725fad4e02f97c7a4a93a4953226eb48bed3ad52e45e5b6d34ebc0ba33e4b3ad8b (by decide +kernel)))
    (k 8 14 0x1a6c29d33fc69721666909b830be1a4a97407c65b57c3b5a335caa7f6f3a49bb7b33cae18971b5b9faf1e00645988d126e316e58d6c34db2ff3a7bd869d21e159292f8c2f92e17efb48ed627d2972a08cab09a4cc1e8c06c9c55528198a4c998aa4d2a6a4618645bb0d22f2106e58d69cdd3e04f2ca16a516bd7e04b91a2df0a503c3ca8918d7af06865cbf1ba5d382ab25e085c2606a59561b6a8331b4b9990bfe1b4c922ab97d829f0b9557bd46f6a5cc4b3ad064a42b699fcafc1030dad5dd6af1d685856e3 (by decide +kernel))))
    (s 89 (k 8 14 0x2ad5e02917eb738958400aa3dab1c6203217f1ed707ebc3d35b4732a6bbcdf6b954cb5f1c8984d3ef635727dc4be1e0d86d342f6c9f7c1a731afd27b6ea08c9c655372856bc5cc16036659aab0b58935ce0a4a9f61536c7b1a2de36d2e0ec635dafad97fe0aae128cc955358c2b2e7234f6ad016e9495367b45bc17a5965532ad365d783dcdaaa671ae40b5ace6c6d0bcb7cbff16adef5d6d02644d96c660251aad3660ec7e3d4aded92ffd8f9772741fff28117ed6be537c8b4bffd7d9ce8b5813dc9d16f33ddfef95569bec1755c654d4d5056b5d5ed16aa6baf534daf3537560d9e0e94169d029161469b5e30d59a75911b342f8743 (by decide +kernel))
    (s 101 (k 7 12 0xe50bf961b3da7b12cbb37d8c4980df01cc2f22cd315c257a972a4aa0c868dffb265e0773b69a79166435d854ecfac5d66c1d39a0c499e58b8ab1735b14c5cab1dac5c57eb81bf3156a3cb172ac8768cc92e92ae2c2afc7a37534f9b3722de4709970a54a972a31359a43919c6d63c9c5bc254c4b42e36851a7cd922c743 (by decide +kernel))
    (s 125 (s 95 (k 7 12 0x132ab5cbf38d8fb9c38566b46b1522277d5ca24ad322e2956c0c1ac432dc7236b7eb4da8a29b1469b46062a9c1ad298d325d0444efaa45c556d0aa4b032c9606e3f4a0a4a046ebc1ba7028c876e945d2c334d82b1c942b5e6b34570703751ad29a336ca778a1db156952caf4663748c6cbe62659b9c2fd5a30a3dc560dc7e3 (by decide +kernel))
    (s 103 (k 7 11 0x7a9a4bf64b038db006b85ae745a65e4e15008b86a82869469ad1ae0694c69e66ffb49c1e8dd30e0e0116934bfff7bd714e960fb36adcc1c0c8764a4bf0a749517ec68960694d19825e6b328939f249766b46be1a6b46bbaec6bd693ae1f481f7c9bffe1e56bd70e964bb31aac72e094665fb5189f49726d2fdbde558a61d2fb28ca3dd4acc1c0c4b (by decide +kernel))
    (k 8 14 0x725d9090ee169f2264c69c2a335499773f8df37409abc8bd7238521d03dc99f75e369f19246a368f5df787037262794d3231156f140f731374b93bcdabc8f693d20643b11b2751b77a0694d198bf7e9a88997e221faa40aef70317eb5256a97d775d2d2ec69f262a6fc65351ba0d53fc6c9f212cc6f549f4b25f3c56a34ff39096a3342d4709a4e0d569330f2fbc6ab7c6f9700e6cb7c3bee4c99d24625957a335ad362b2aeea9c4ae7402f56951d786a9b24b1ca8ebc3badd78992c70acd681f0a9c8a62f06f344f21ea33d1c0c6b (by decide +kernel))))
    (s 85 (s 115 (k 8 16 0x5ad0dac7b3f0dd5d9c721a7ce2f04f53124e6b48f619f0b9a4d7bd66c9e94f8c32e6e4c4b25427eeeafdd4f21a47bd71b58e145ccf9c24bbf0d19a24d2278edea5e69747b19eadebc74e11b1d347b926cf0819bb392619ef02166d522c41ad4d5259f3630d2997eef2ec5eeab6d32374d2fd7988ef4b3da61dea066ec12cff6a95a7eea94ae5fb85ac273e7b58b3ff897eb589f90897a5bd334ad7ad5ee3bb8cadfbb75681354af0f988ecbf68358fd5b824e33bddb798ab7f8133e6011de96a5c6716a71481469bb9aa444d3ecf2b5b39a07ce6e478b6735cd7266cd96f0d2fcf5813a6b2d7a024e6c676736a697eabcf405c53f35aec7e3 (by decide +kernel))
    (k 8 12 0x3aacd0a3e38fd61ecd80ac49a24b6c9ec7c322c32c484fd68aded7a1297097cb9dabadda3759a4594fddef45d35b94b2b6ac49f641288937ac92b34572b22727f58968954951c6978711e97fc48ab1daa796d5ee597eeb5b8d38d5f8f470944e9f2732127697ae279ffe66ad6d354b4bf18678e35cf6af1698fe9d4d87e665893755bf485f0cf56f3fd82d468f763f1b570ba4edd85ad61eb553270c9baad64344b3e0d30c9978487e6596f50688fe9f74a64f956b61893c1a8d8d2d068130c92e14bf1e0e2b (by decide +kernel)))
    (s 109 (s 79 (k 8 13 0x570213e5ced5c2934d9d272f710352e32c443673f5bb02456937022d5daf6b7e937055715864323fbc12fa0643b0c926b77678f6c880a590dea6245781d32ec451ab5bd679f3d48d87991c019dba5f315be569abedb2fa0643b126ab5d2c5f2bcb24b834fb4da194e1ebd4992e71ad3231049c5723b9e9a7dfbd5e55b2fb7ae8b7070312da682636b8c1308138cd372db8c90fd13275a80f4c99ead2dfb50582796d83cb7f85c9fa6d5eb353957e16b5dcf588d9d0cf395834ef806c35a23ab25f9f9ad6e372f565b5afed7a958e4a8e7caa50e45757b3e4aa265ad7fa46d7e8d5ed6bc0d9adc491739ad7e79abd9f2cf779b5fe04a11a7cd19a97e3 (by decide +kernel))
    (s 77 (k 8 13 0x296a33dd911b14f5cc9f0c188dd3f021c52fdd46a1c6a5f62a796a7d3d3c199314be53983e1dced46eae977990f4aac1ac86933c9ab726278e65f30dddbbb6df755e908d7a78391ab7dabd741a8d04c52d635864328324c50d77fb429c964d37e5c5837e76954810d6197a0feb5fcbe41e0d69a4cf8bcb0694d19c658bb6e041c8d99b5796b3ce0dab1276aac55ae4b58240f35ac580d324e38f07e3 (by decide +kernel))
    (k 8 13 0xec9e6ab4a0654f8a59bf5bf346e19357ac268145624cd6997d6b04d01ae382fc6497079714bb24b8627734c8e972624f0a4cf2a5c92c4c336d92a69197a1c49cfb6a90e880b3ae32662590d8bd368d69446ee98a126f9d4fdf152369a358968358f52e5451a64bddc7e354d8646a11aaad287961b0435bf346f09e4cb126e98a361908d6a701ac4bd5be345f7195ae169ffdc98bf5a87cd1fafc775a27c39ccf248d66c0cf9f6ba5c2c55df497efc75ae08cb1676a7799e437154b4e74a45ea4cf71aa6c96ae489c3f346e7b4499240fb516659d5bdc7e372dab (by decide +kernel))))
    (k 7 12 0x5cf526af109498fcbd589321b2d919e1c66cadabdeb67f1a6fcd6f1cb70d6ab04bb1d4d1a292770ac1a0e149ae44ae8c2da25f164a81e6a53b4f1e8119b24594956625b0c9519158d6497cb8f0fe3 (by decide +kernel)))))))))
    (s 90 (s 101 (s 119 (k 7 9 0x24dfce967f9a68f1abfcea4e7e8df53534ab8f0c9893a18ed05b9507dda94918f331a162b7c8e7f2715be50325b71f84eb5270b583b0a9e658f0911ed3edd6122423b327231eea0da2da8d12e8ccc21f031e783 (by decide +kernel))
    (s 115 (s 89 (k 5 7 0xe5151665350ec4e163df6d8cf6c841aa6c269d49dd4bfe04b1fa506966fa0b (by decide +kernel))
    (k 8 14 0x2569ffd4baa553f0b64654fb269f51ac7c92f3fdac5a40b0f14c35391ed0f38da4aa99a6e1d53326f124b438c98e814da6c1053c6159a6dd2b5c2bb3e5e9c5326603f61fd64cc3c50af0659d3a326618a15aa6ce76ea59d30d4c57b39f04966304ce0b9192e914d54c8399a80928129c166cec64a4b40815fcac6a55b5d69d00873b4664b553e0c3da13647f95eef5ea929b1312729ca39fca448c4cc68590f508c6a1ea561299be0da3dd37c5f8c9bd319e92d43f53a590ee123dc769d319ea507b99319ea507b8737a6a5d9ecbd03f76a95cbf763127f93a0ed1ffe9e1ba8f7bb58fd48ad62cdf6a5f6467f5b529d8ff27fbf180dd5a0b6c614f56d80e6499fc2452cc703 (by decide +kernel)))
    (s 116 (k 7 12 0x16fe439aa486d96a5ff6a0ddada6a24c053f9a15e085f74b6bbe1418ed17f5d285e6148c391acd53d18670a818f3c1acd83bb2caa68702b6ac56acd0e5ceeaa54eb12e8b60ff2cafd2439294c6b9825a7de16f5751da3ceb127c905b65bf2b5aec75a8da2c3985763 (by decide +kernel))
    (k 8 13 0x12f2e1cdbbd6ab6ce2a4fb09b1b5aba0cbb7fb46bf8e540e596d166d58572350bf28701aecca7a39d8a9cd82a2f2a462b67283367633182db3a1e92c7c1fe7c49f0f65b4dfdb67418d764ed7e3d6e9e1dc7bf8d2054fc6f2cd7d635c820f2b8db230ffb47ba1765fe4cbfe6c7164941b0c2b91b0a1e561804fb15a034398563cf066347bfe7068596d0cfacdfac7b90d9a6a727cc9cdb1f80dfac79857091ee8dd530912614d876331c963b476a1ce9c2d72026ac4efe3717ebcadaf8607edd54ee6cf56ca46832ccdf85013be529311a1de4f032ffdbb40364700c63cf07a3 (by decide +kernel)))))
    (s 109 (s 85 (k 8 14 0x1e6f874b97467817d8d75ef0ce566da9257ad0b38cacdf0a5967ef6a3d317e93ed8b35af36cb05af5a0df98a796f960cfe2cad32bc68d3659f3d0e327fb6c965698dec5e2af72bc79a6d4197ed469fe41f340f1e2096d82d31034689b719522034df96d346fe2c4b15b215c3a96598a1266b62ab7e5963c5881f9c8d720a5ebb2ce770b4a31e48f53d8b1e5a9fe1e2d18859f8e3234634ff4569b4529df068312f4b (by decide +kernel))
    (s 79 (k 8 14 0x2662876f9c48458aca8f31618dd25fa0025c9ba5c97384b4ce52333c893fcee44859a031ba53244e4c928cc931424cb68f1f283dc890b3318fefcb69ae91233a0dd267b522c0bfda27c0338f3448f00833f92ed9160adfab503d6b4c46b5168a402c199374c67cee912645ee4792a0598d4b99a797ee24c724b55c039d82606e0c4bf5803dd128331f9669b2539fc1e112c15240d7ae46aad5e795816a348fed9d9a73b7a17ed7b90f7808de5ad4de98963cdd2bdcbff035ab1241933048fff7c2d33b1385af58f707a9eb280b2ceabf75becbb5a8b589bd66741b96f3526c5e8cc869f78bf72f589374e501f5b6aa00f3acd5e2cfc743 (by decide +kernel))
    (k 8 13 0x666068f706c97ba0ff6f04da74c6fd4af336316a9bd5b0b7855e3cf73648311ad41ee80565b62bc5a66287ba65064cc4b99a258ad5f81fecb269f44d968345a27910e70f3d2c554819f45ba46b5068b4c9c4a4fb2a5fd60c51cfccb4a539b5335a75d3325f0d8b919672f11aa46379b0a8cc87f65c6446ad079c2dfa7a745fcd03d5699d083cca699f2a2a9fe498a067418b39dfed28fc26994f855228db169ce1255499ff01ceec76a990e4c96aa50bdaeccfe4b74a5f66b58fc1a331ae0699ca39fc0d04936fcf35b87421a6f72c474f51e64cd536536324cd0bfed22d529de323c39de0e06d9262a507647981372d92b442e6b72889ca8f7823dab59162cdab (by decide +kernel))))
    (s 121 (s 103 (k 8 12 0x165e97957ba44b93d26e76e63364368b39b81533d70b49be59a36b970b4cbd17f59ed21b3523323dac352ec6b3626ad7b92fcb7d975b6e6b9556f5fe4bb010abf699bd825354d637489655f2b7759a67fb0d4e154dab5cb5ac86ab4596a4de470853961932f47b26172e33635c06cb6e20c997a3c99aad5bdcbfaf55896bbb6d2ed969937aec67b5d2c5dcb2615644d66b9f192ff90daadeb8cd6d5a82f55536eb34a5d8e7351da5fade647ad66acde18ad6a19352c8743 (by decide +kernel))
    (s 91 (s 133 (k 6 10 0x46a5e47fe58bef8add4469f22f76ec18b49b17c8e7f7835811656ab7cf8cc59b24cddee031385a6b67f40d6a6b11a2b4f9b0e4b (by decide +kernel))
    (k 8 13 0x11b4f357fabc8a47097ee69b6bf6c57fb53845c0f134bfc4b53d593852a58614c87e2b61345f590d6aeea14d4b13df2db2fb13ab86b5f190ef15cbf909ed4fc50e79580df01dd26ca488c9bad3ef1430a66b48f83c1275e5c2c28e14d4b126093ac7ed0049930e74a735a9a96f5d8d56c1d89d6cf8ab4c2078a450762c499e646af287e73a22cae971347bc76b2df22deb02c93aab4a69335670c042c56cb626de782d0affb54b61aa641cfcd3645aadc1a842665961b86f971685136f2cb2a90a6c33c89401eeaa60fe9ceec72a1dc9f7890acd3725f2aad55b6739dba629d9b861ddf2ed31dc3165a923aae1daabec78d66d1768ba3fb2c9a6ce7703a18f3 (by decide +kernel)))
    (k 6 8 0xc9b1b539a39eb84e4dca8ac32c41970f9e58605bd6fcc93caf5f8e12a78b795422cad605aad9ce169242c14ebad7c3ada59e1230582366534abe534eb27f9641bc1e045fb5aec643 (by decide +kernel))))
    (s 125 (s 107 (k 7 11 0x2a04e7c25402c1aade5ba58b1d205a8e06aa1d1244db215b640b5495198920cd364c32ed943b969cd46f9e6419bc35390d44f0f0715b25d2b5c5409a128fd56a062bf7c6502531ae2bb78ac9eab12f06c3 (by decide +kernel))
    (k 8 13 0x153632b584d0232619a3ffe4c9a5385ebccbd6e467f902e10bc99232643b12c93e3dca2ad71b7c908b7f644a4f8311a35d12f595725e64cfff922e8939c84f4b85a73ffccbe466347adb2847c912ab5295a5fb5bc32d485a73b29a4c12deb2ae668d7eca33f59cfc24cc4bc1b86d06c92af52fff872cd293553687020c8521d298d78c9a55320e5487619c1d494d199a429d5e968af4daa9b419cef923dc0bc6e1b0cf9e158292145fb2581b5bff2c296992baa93cb6664592997251afc38adab (by decide +kernel)))
    (s 89 (s 115 (k 8 12 0x17361214f948be55bf8904bef969f71963c6d76e1454ecf74952c54572f66485a4469f97d7bb7ad66f28b20bedb2facea9bd4ce65f0162cc2ed4592ff46ea40222c26812a6b1a2dc0b16d8e0b7afc6d95bccf52456c417caa9b026d9f22af4922caeaf61937d57a0f522f6397d866c5a93ec3283850ea46fb7ac37a8de92a5d842cb984d4a22fd95af2c26d5eb4ea4599ed868a9d16b7522eb34b8495f2917a7b02609a4910a984d5bc2babdfaa9c15b9829d6c9b8fc35bb5045a17c3 (by decide +kernel))
    (k 7 11 0xc8b3d5cbecad3d1930dab7a4df261a147eeb7aa616213e1c974aa7c4bde5966166ef7aa64cf9a0d269970afd7127cb1b2d5270b593e93fda2db18b12be4f1ec9909b6541d7c322e92140a7cc32a95191ebb66976916937cb026fb50133e1b0c6b (by decide +kernel)))
    (s 85 (s 115 (k 7 10 0x3c8254be52e62b9459b3ebd65c39db937553de857a294e6a9ab76eb39f4e2a62e68cc13178254b14d82e6d34525c39db9399a37b4d43cb9a33e18a5d3a59cfd522cd3e8f719249d05985aa64e45a96e95ae041db85a50bfe092249d26e0b7ebd623bd2cff64ad99182488b7b53ab09b2db08890916a4c76ad61ee348bcaf06e1e45ab53ab09b2d80b7aec7e3 (by decide +kernel))
    (s 103 (k 6 11 0x1e68d10999f2e954f3211139bae64e829c8378cd7229684c88ab46ffdba59f3f5b80b2f7a130a126e1b (by decide +kernel))
    (k 8 13 0x2ada9b63a9ba5daf91a7c1327d2d80970b54a4fd465d6a969904b54892adb1e4dd2dd42bf969126f76e92f339d8d324dde13cb3c0c834cf98ad8c8add2b1ad70aab4b3ba5d8d8a47cae1ba1b4b94acf9962d8624cc68add252c08569a7d872548a5a5d8fc7eb53647d427c2f4c725aa79de9cdc9ba914835b3fb7a32050d3049ad12ccbc0dd2d19fed02f14a34e7f4912c8b79b4a478960960e4465dee47f3412c5aa48ff4b0ce76eb218896c9c12c5d6ec76b1c098d3549918e8cfab752ee098a12c122b586ea04dd48bb2948aeb7634dd519a93e18ed81ba7a333c9e4c98278bb1aa4cbc52a48b3bd36810b1c36a5f8c6b (by decide +kernel))))
    (k 7 11 0x35a89461973e66b70ed5b4d0e791f156a9171c9dcd2204f166b42839893a1bed75e2e06e0e2d4b26e262fabc5a4c24e8b08f13e12c746777b753a23c4faddc8e0685eea455bb1aeeaeb1443b466a4c6b05b674ee7cc3ccd1ffe900d0dd47b49a9de3345d4a3e51ece775580d55b458e775368b4e6d529dd2b549f352c16b90e7f45d21f91ed5687fc87fa5d8e87e3 (by decide +kernel))))))))
    (s 120 (s 78 (s 101 (k 7 12 0x59ad97aeaf85a83d58bda6d0cff62a75f1bac66a1d585417d8db2e5b572b473fffed64fd8c46b4d92626d97ada6bed226bccabc2c568fbcddea4df6b4dd1c5665badf044ac3da47a1c1360f6e974382c128742bac8629d03c67f15aaebbcbb339ab363313edabba549e3daa182d43a32d6e25005673bb54a2d158e50322f52d7b968f8b (by decide +kernel))
    (s 89 (k 7 13 0xd4b26773ba91343a4d2219721a7dc2b1ae72f443633e63a1ba91743c294f4734c7430da2a147cc6b2ed8347aada9da4b2a345a05c2b1bfd3398cf98e5690eaad3cdf587ae87e3851ae60069976649feb6210755bd8db225deb1521a7dc2b1ae16174fe04e54d86369af59cde3dde85d0c8b751bc8b946c6c9d506ea15dd739221a0a4f98a91e03bd6acdab (by decide +kernel))
    (s 97 (k 8 13 0x7934a07a6795ac55eb55ace56e954fc8718d6e973c84da659246f0c8dee3c2d99acd6c81742cb6877b7eb4dca7a466b58d6a975ae3148a50705aa6e1693fc86976c6f51a8cac8122b5ad46d95bc96dcf4cf64c566d5b96e98498c2bd5f263718e747c5a244bbde2342bd5aa28fff537c57b9408c5c857c95ca0d49358d6c3f5a1b5e9d355c2746fb58ae9a9ae4df1fef1c8c175a27dd6a35c9f7302ad5fc2d3d6a9b15a978100681f95ce44980d79be74adebada35e73da95a3e77ad49e1743 (by decide +kernel))
    (k 8 14 0xcee508cb69a05071ad16b971e655b6cf122ad92b4265ad03f548fdae2cc76341a6df38de29c51bcc9ce65f68f3a17667a5ba91eea1cb4f9f2b1ad06b054aa4bb667a474302c12634716a3d4d9d688f8af0d9e3b67c0d78bc22b5196d438ab90296b14a1f4f51ba56f5033d65a877a5aca9d3a4a4a37e68cc66b1765ab5bd2536cd1fd4e552346b9f1e906093e05673b450bdd02865cb227e3b2d76a9c8699133049f14bd9a7c51c586558e5e8dab (by decide +kernel)))))
    (s 101 (k 7 13 0x2f245ccbb64e9d66eb3aaced491133378a400546db21cf49d3c6eb9fdbad36eeb6680645d498b7c80dab595b834684f1377c4dda9ae4bfda6dfb27382f21d9f58bfd05ef40322683d5a6a05ce9e1eaae93be8705e264b2a76a4559b521d5fb444cf69177aff69b2018ff6da90cd26cc2e8763 (by decide +kernel))
    (s 115 (k 7 12 0x90d6ca10d6c0fba245c8bc6614607a24eb9fe866f14f9dc6c5a24ebe29fedd6917da2ae9cfcbb48d8b51c263c186dd5be30dbe0f99845c90547ab68d7dc8f4d532ff6a1d17fd06f580e16977f1cbe943d8bfd9171962b063e5a39d02d162ec3d643 (by decide +kernel))
    (s 122 (k 5 8 0x10ac58709a0425e6b548bf0c0717b4d0be686b (by decide +kernel))
    (s 80 (k 6 8 0x22a705076b27b806696f2262aa06b2182a177a73b578af78df5489e4bf605b658bb526ee714fde9444d0603 (by decide +kernel))
    (s 143 (k 7 11 0x1ab61f7a73be48e9363245f0f54f8f973bd64b3791765a0f148ef59936f239254c9c8b7ced1d35332f96a725eac9c088b4198d52a78af55e6990f987239576d4f9a8dc635c3379d353cd9ad50668dc33871264ae7f1a568a37a54af19f3dca11a62bccf7c8264757a160cc7a3 (by decide +kernel))
    (s 157 (k 8 13 0x4af4843a34d93b4d2267fb5585b752731e1f568de436c8de0374b56e3bdb7b6bb635da2de1ec3fa9da925a68ae7456a92eebd4ed213b55bc8e44d06e95ae842940072044c0b94ba6438d53c78ae10c9b2418ecf74a8e03a5b94bf11a179170a60911a9eac9c884590d064a24891522e433e6a97a29f727c7a21f8c6bcccbe3e11357a5aac29d3250c8de431480dd2d5928a406d474c52077a6e36c8df2991e1c52e701b16791a03817fb6cfd12a630c91785a4505937c06e1c69eaab858b218e65f3dee7adab4738d60341933 (by decide +kernel))
    (k 7 9 0xac9f7942707e250f27c8c550b81326c7247c51d68a876a0bee7ad5a3c64af49965ad5a3aaf086b95a378a70b14a974084f14c77bda8e973301b56f1adeb01b8e17d6121e371c52367b560be7738d7fb7f69f304f0c12f424d3217b9d14ca4b31a0f4b (by decide +kernel)))))))))
    (s 119 (k 8 13 0x6c8290d46f47806e30500758e4323cd46f2589aab52d62cf1460f7b4ed1fd180771bd7f9d5c7cb166390cf9f065bd05222d7491660371a9328db2a8daa64d00424d6af468949ac9b4ed5e31228cc699fe46f9d4bd5ec410d6da24e8fe8a337ac065fb1cc960be7c398d3fca76ac16981198d74a3721a1b847e434698edf1d1edf2fb4bfe2cd4b5adb383e4a916f3fd80c09eaf90de64d4a741a3cea6bd224c5e6ff68918fad860d8b (by decide +kernel))
    (s 121 (k 6 9 0x25227008c705913802ae528dd4ac6834ef3a1308e234839d8b75e54674a65fb0a5f092f068b19fb5dbce94bb24c91365b2d1cab2e020159949683 (by decide +kernel))
    (s 116 (k 7 11 0xbb6c3ee4e3c2e0250bdc10c6bec893d456e9e4c3e643b523a29939552d76f5eec23933e192d39c5b94f95239ced2c9965a0c56a3103cd39f892aa16c7ee415522336663b50f2db6bc99a3c1cbd1c0d1db058256a926f120f3d18e46b89086aa5092cb74ba913d06c163cc2985623 (by decide +kernel))
    (s 118 (k 8 13 0x206a1e2c0cf9dc351fd472376f32d159bb900eb2437cf77d2e78b2fa7f603c533fe2cbec0e5fb1aee1f06b2d2ff99346e436b3ea580f12c9f351bd68b733193e6a362f5200df58d21a74ba2edcbeda97264d3db24cf0e434e803b4e92375251f8fb24cabed217e1749722600d6b218d6e9cc8d62465a747dc865965a64cf8152b548869a6c769f099bd6037cbe469828dee1929c64c9f347f14e93936ace7642cb41ba5061f56bde83f6a1110d372dbd5cc8a4e99538cde58a7c61e122c6af14c6bd6032660a540212d5b97a3 (by decide +kernel))
    (k 8 14 0x3145787f9e04de176b00f9b1fe1cb70b086fe7076592dc57a73912d4b8562345a0716ea5cb2f4a416e072fda670ec58d6ca2c460f7bcc9ea34ff013622a7ea84d7f0d46f0327a987d882309be5a93d1cab261609c06a86bf32b56799799b3f460e17409305ccd96d78d37e6ca17e6546d7e66cf46e0a24f0783440f34a6fb45824e0a79cce7a86b7ad1f647b995249bb57658e6c7ec98582339d8e54a9269aefb56e1331acb2392fd544ccb7a2c11bd60341b86e14010d1cd812764142321a2421a15d481589e4b95aa42dc080f8e251b526d99a03bd64ac5ae696f1ce9ea7520337d55b70942f2271d6b218d6c3 (by decide +kernel)))))))))))
    (s 57 (s 90 (s 101 (s 71 (s 121 (k 7 10 0x72d9fe2ad69e66b8bde2db3c4b15dadcdb358545ec94d6cf6941da3ff6cd17b049d45777b9192e277f35db6cc94f86c9ce804fca53b3de2787e5b36eac493d5717b92c97952992db3df2f06cd17b856cd15e57634cfff798d0be2f7ab78f0ba854963cf073fb (by decide +kernel))
    (k 8 12 0x58d9dafb4886fbe1dac9da6c1e41d387cfca6cd964cbd8de1d2dacdf55c9c69d29d20919b17838bc76b51d0f764ec76cde6d3fc492efc3f4c9e170e049fdd8ef133922f23864322c73b5e366f121e725857f9ccf0fd6cfb178a9c961354b2bb8ed168580f7b03dd3fdb5c3eac6693ff4acf4977bde1f35385cd49d8ef56e1c92edcc8e9c6dca82ecfa5c8bc04c123c3a048f0ea96e363db09a3c223aa2dc8d198ed23e145b91e3b6c61ec7b71b6cec348859d16c8743 (by decide +kernel)))
    (s 83 (s 121 (k 7 11 0x94bd3a49777ff54ed1b107535d64b0a7297a62653768b2c596d366eac7cac8eb767b588c24bcab3dd7f64ea9da2c9b341c214c24b15cacb2c7ed167548d99ed910b598c5d6ed53b500d925e3ee535341345b14eb30cfeec34db164992dadf6ca559c836767b4a67b78693331ad988f62e15b3370590b96d66cb6e4ba4e5717b (by decide +kernel))
    (k 8 14 0x125849ec358f85a6cf69cb67b47833788668f3dad849e7b4eb15ab19bc7edf25aa74fc3e6546d9b4e67b4f6906eebb17fc9eb1f95a58d77a78bd7cfe05e221a73cdadb5523cc29b252fe19b6c8b0af9209b3ff269f73fb5204e9e1367f77ff523262b67b9345a59f3848fbd7d130c9215973a55aea98b8096e31e6ce190c929cebe0e4949ac79d7232cced922a6ecc13c72a7a4875ec93a289fd8530ac69aa4ef938272953b475b0d16e15ca9bb3d5b67f3efc754cc34662b41baa61da15f06b70968b3d2d499edc3e64fbbb0ff78981e9f9586d0af4ae5bc7ee1cff2a6da25a6cc96c0f4beaca6aa641f8e866b74b4690d526cc1e2b97d478a7f9526cc19ed54dd0deb (by decide +kernel)))
    (s 91 (s 77 (k 7 10 0xfb4d42f11fa386337c06d1a3d34615294f2dccd6d3fc8b24877d1f0c12dca3c8d37c8c31a361a611915a96c5f25489dfd6f965649e163f46456a37805679a7f830c6d9bc4e5f29220ac724b47fe4fa9f6632c9647b6ab58b82a18f3 (by decide +kernel))
    (k 8 12 0xb3bd47919d9de3dd5e55649d19576d6f16bc22c66f5167c7baeb25d5645de222c4b04b00ae6be58134485fa34ffea9026c311a15c9ca0787434a9ced41b0d46797a2f1699b50157497317a58247baad56366d06e796e9e4588b62c4b2da67f63c09c8e0b85a6a6386edc468564976e144ccd69a85053f5f2cd6dfe350a64cc09fe7ef6a0315c3248f1555315f0dd9c285625b970b5b8e5f05cbf46748553024d31be12ed6e9cd3e94556e1bee56f0404fb51b1693455d9b96c55485ec4946d378397a370b3fd9b3 (by decide +kernel)))
    (s 95 (k 7 10 0x43291e66791a091ee61e9857e35a96af41663b6c7231ebd3ecc6a9230199fed1824f96fdadc5cd26d56a34ff61b49327326f5ec76437420fb28711b178f85c0da0ffb1d9ad9db25e6d22c69bd30af13099fd06234cfef4235eb7699ef4708ffeaf7a45ec7998c4b (by decide +kernel))
    (s 77 (k 7 12 0x1e3da6e51851bd71daf4d3a8d3ffa8ec7e8cd2e16153d269b25b70d8b25ba29363b1a29fc079b4da3c3378799a3ff01e7a5d8d75a37f51f1da6977d4f4bbd01354aa3b2d8bbc94fee3d9ec6998b1b63479b4d51f8cff743 (by decide +kernel))
    (k 8 12 0x4da6cecf9e0bfccd0b785dafd74f8bd05b0d26aad1eccfec41db05a58d166e969d19a73751aef4e5b1daf5dea176a160b31bc71674a459b76bcdb05fcd902cc69e9715da9676bc5b2782da7a64b7ce8c2fdfcdabf7235808c5c6dada94d79baee5d9bad5e3fb020abd3b70a5a7f93a2f3166eb716f8c89d2b5c5f6eb4c6822f05fb75a4f959559b33fdc2aa65a00d5aeadfd5d87fb1660963d06d7091fab7805705e9743d1b1b72b4ee5a0b8db59cae36c892e15cb66ce14090b539b9661ac3166537ce6dc768133da59467882cf68b00997ee36b1e6fbb55af2754cc7aa586a575a2b3f51ee917058b3d2e8643 (by decide +kernel)))))))
    (s 89 (s 115 (s 131 (k 6 8 0x1db8b2db2aea996fd11d60a24149731a7aaab4af51e302c86a895b6141732ce8d5361902190d20455b458c994d2bf4947e3f48b3140bd19a5091bbe5d4a9a965ce0b (by decide +kernel))
    (k 8 12 0x193a0c9d5c6f8ed351bdc77865cf954f84b9aa9712b0563ed459f8c868a45b86647c354b1745a6597329a0dc1589fa60bf1953c532e13426a332e70b45269aceb5f0c2b59b0a95b8d02e6450e37a8b9aa542a672e18d33ac89ce78e5c0c9530da75faf1f417306c95fe33dba9538fca5ceaf79365b177f5e18d32677346b94d54ceaa5d2ad0d74665cc2685377d1aec0bd6be1967868c09b0db8ff1c7bb0a23fc1a4cdf997342fcb8cf9d768bfc4b8cdf1d1ef369ed2bd680baafd21b46986d42d19828d70279ec76a6c0ca10eeda68ad3ad698ed84bb70215df25b9b245bb0ed6e16ea3ad2b61aec0ae2b529dbf162cb1f0c8b (by decide +kernel)))
    (s 107 (k 7 11 0x76f2a9ed98ef51965e8987dd071b6013764daa55341fd9166a7fa5cb227ebc7fa873b9ec5fc2849639da245272bc7b66f9793c7a57eaedfab8f426c96ccc972cebe191749120660b876a6c1620f06b669582f2d46e5b853bc8fa49d01353d240bfadf20ae3917c5c8d024146db06cda6fa4a9c0d936c3 (by decide +kernel))
    (k 8 14 0x872fe225a542dc8bd5cb644f9334a79924f4ab4ecd92640add5b367b56fcbd81ed0ad868b749a6cc468173676d22f235aecb92f14cba812e0b4e8f9baf9056ea5374b42f8459227c372da0c3205cafa4a0e143955a458d795113c254f01622d41a134e7694bd08050a97b5166d5e0dec8b3c1a4cb9ea5697e405c2d9b3da67f45aec5ad26e97c32ac8b85024af9e9b4ff3665bc09c2813665be16920599ef568169757b1dad980b4f3e7196ccf59576b879b755be30f74bb7f04cd16997d6f02655fa9b30fcda04c59a0ef22dd4f5211769a458ab66026d5e57a3 (by decide +kernel))))
    (s 85 (s 115 (s 121 (k 6 9 0xf37cfab56a2b3c9ffe07999bcc8d2a7c0c66bb763de6f1eaf5aca6d5eeb6067fb8ae7f6592bfcf00cffca04f7302c60f2b2c88fc27b4baaf9fdc5465d6d8c1bcad0e292b31db34a7873cb2adeb (by decide +kernel))
    (s 137 (k 7 11 0x6d2cb6eaf069dea4d86f64cf604cac26fcd83ed4eb418a976d077f56c365b0b149913ecf5f95b9c5a59f25da5c8f94d9ee74bafdce965705ee776e929762078395b6394ff76b47f52457a2b694db04bb7e15619ada57a0ca697e3fdde55857d8c4776b144b478ff68c5506a1cbf7394e556558feef21c2ec6da5beeb56b95f3594d41059a6e36b1f05234bb0b722f069661ae3b6088b1a5a76b83d2deb (by decide +kernel))
    (k 8 11 0x4b072e5ad1a69a44cf395837c8d3b1eb727b999a3597119df77136dba28729e88b5490d7beab2e1132cc1cb98304e9ea7c54247e0ebe06492cd8eacb9d8ee9489ef81a44c0a79a61c1a5bd755bcdbbf9a67bf26bd0d760b9a33e571b0f572b72b22cd6cfeea22719b1cb3fbcac1f668ffd952f33a78d6f58d33e6336ce1346903f563fafe49dfc94ae46837d22cd49916797ee5c2cccd9fda9036c8dc9a30f6d9e1d2e7ff0f5634c89ee4b3a58cd76e14337ab5258cb3a79e7abb5b579e74b9fdc17836ce6cfb3178d326a91c9c0f07c3 (by decide +kernel))))
    (s 103 (k 8 13 0x2d42f3661e7b70699460936f4da9b60b8da85cd98eddaf2c9b689acd2646aa652d09ed69b54f96c6cd339415059a6d36ab7a48f754b5a14df5aa799ef0bdaeb2440aca29adddd98a0dcff4e6d4884c59a6d2c94d7678596489c17a5b86f76b6605af7f0d2e92379a7f97cfc217c0d7a5a13ecb669cf1fcb0adcb6d912e37c2e8149f3321a6c768de85f0190955244d4bd2ed5b369cc536455d6ee2c1db65a78d6047ad32ab76f1e7af8dc378ae5bf1a2ccc8d6b4f3237d97802684cf6f64a905d2f0f36f8f06c3 (by decide +kernel))
    (s 107 (s 131 (k 6 9 0x81a5df472ddbfcb0fe977d0b79be63cd37493a4c88ec1697361aa55255d540b1e416f3448e1fd02cf4b (by decide +kernel))
    (s 145 (k 7 12 0xb563e06d8d8e7961b9639662b63cf2bce066b5831e6ce92e5f0c9d30d06b11b68ae0bc18ed09b05c5fb963d39913ecb664ef4bb34db70e2bc2f3692e0a797ab67c7907946cf6a8d1e6d72347b94dd3c59c165fb69b3998f4b58eccf36a73027834ef29bb56187a1946d514db1d242bf0c4bd08ca553db327362c8b (by decide +kernel))
    (k 8 12 0xccb1d38935692697ec8b3da17d1ae7c5a6934683fb2278fdb20a51acce1a66c6f0dc9824f96434fc01309a758bc08bf1a55f96c7c61a4d4e7838ce9ec9d51245e1cdb0258013e1f28ad8bdd93654689116c786d70faa58604f8634c96e8ac9117ff4b52467036bfe6b54fd1827882bf1f57bb51bd7f74270b27ddf845aa8fe2cf91f3226792ca73c1b163b6d489f2e0cdb6992cf8c09cfec96975963f40b82706b36af7c3c1adc1645e454961c2d8bfd6ff859634cd6d90cdb3f8274be1a33ac916de6c64e90b3f1a93 (by decide +kernel))))
    (s 109 (k 8 13 0x44e9366938a4df63ea94b05b2329b3663a4a91eb6c982efa25ebad3d2d33fd92548e5da6f8eafe593e60b548f5e9715925e9b95ae06bf72fcf5acd7ae67892b5c0d7add2b5d5807ba600f37482d7beab121663fbf2f72f7c8d21ddad83ca36078f0d37f92ff8edc3dc691644cacf24424fcf8debd2c120a4d305fb126a4950ac3f2b6cd957792aecfedb8ec8beaad6c82cda592418941ff9be81bcda8fb718f526a9f9a69f04e569705817aac7aa72bcf20927362b7670590f416c8ca82c1fb59f28cc5c0db3783 (by decide +kernel))
    (k 8 16 0x297a9d847b664ec7925dbb09105f6db7d03f2f5616d3e64d2efab52257d924cbcb5b6363f53d7e53b76123b2bcdcb4162b58f12b06cc699651274aae92edeb731e1991a9029d2eb5a45b9381b6b6558aab0a67b58b7327eab1db533e7a972c55d96c0924da51792762f06b718f122c9a7d858cd9eab072cbc82f5361b366d0492622c941fda9317031279b6af1ae96742bf5644c79b2c6a954bf737d9ed24f8ce5aeb26c1fda97e3e5b0ad984b3cc2897aad9faacb36b62fe458254a2bb1b16a912e3aad2cb0ec66cd0681f19225e31717c662f12d56b1fc7a4b002d52d9b8beab82d5357a928d2cd9b68be2f1edcdb14c593ee0663 (by decide +kernel))))))
    (s 77 (s 107 (k 7 13 0x123de931444c9b3ce0c958f147b48bf5e3c7879c19b6c12236769f361ced63d8ec09f5679f9a97f9153ac910b3a9ac7aeed9fd8e94fe6e96c98acf984d0e7a3526e061fcd4bc8b0ac4988d0e0529301a47fcd04a118b9fddcde163ff9a8cfabbc9fea1ab6977c2c7ec91e60466a4c76a77127a3f5d0aa6df85027d5b2478a4ecb (by decide +kernel))
    (s 91 (s 109 (k 7 14 0x42d16a2ec8afc7713e1fd0b04892ccc59a6d53224816c958ef167f63db8cd16d36c2d475b369cf36c579443b35a536e37894e1a6e337e68b6ecc87bc09345fe68b6dce9f79b68b45e0b67f31e63f1bc3eb2b29aa7b66e09cc1994d53f8277a2d43 (by decide +kernel))
    (k 8 12 0x26f269f4e64e74bf590d8bcdc9dad4cf9d2d24d9e8b64970c7cfc79354847b4d3ada6c90f319b145cc3d8ef42a7ff9377255a965c8a7e6090bd38934c9f1070d3669d2dcbf37269ba2d47b19a947c34fb4da2da9647d7269137ec9b3b1f8e878b6106c10f3b5a4dd78d9bc5b1517827a4f80f1e4fecdb78b62f4562d3fe824de3c573fb61af37ced9a2a9f67caddb16ab499676cdf96ccbdc999b47905946cb340db745d7e024d36c5e572b54bb69f78beab6cfcad29b57a9693eeab49b57f52c79a4dadf8918f05b944cec647d1bc75fcb56b7f1990be1c8f72a9aa460f354932c6c3446d5fec0f33cb53e1c9663 (by decide +kernel)))
    (k 8 12 0x13945be5e24ea8e45bcd4626dd2e83cd24a33a0fce928433ddaecf26b70ba53cead28da93eccfe7619e9191643da8fcfe52e84eaf79b41bd268604e53f7bd733c6351ac431a8c33f8268fef4c2b51b47f8bdd9f2340963f12233d34fb99a043fdda6568f75271684e76de4cf7e5e8f1204a990a582dca910a53751ee04d16b86e2c9a94a5a7fb463cde9d1ee56a90ed02c9b9589a292c79bd3fae969fea4b94e6dd5536c94e0b38bd9e6484be53ad93cd3e3cc16c9717793e1374a4ed02723b198dab (by decide +kernel))))
    (s 109 (s 79 (s 59 (k 8 14 0x139f2c3c88635c3e458271476fd684c46eada0e4d182a2a85c92458b3f1bf34ce1e4481a84ccf76bb4db4b48bc1ebf713feb35a4425d4b81aa5e49cbc578360687178142cd368f3f1d5ef36e25c30b3e03b478e1ffaf2fc9ed162611246791278b97a71067ced6e5e07dad6cd88d420f3c1e0dfc9131589a6c70fd97196cd15d041b55479488b7279b459f921d9fec1a25e6628cbd57036cb0de9fe11c491de916259e4cbd5783bb5a65e3265f2b81b65d6ee06d9e8b72b41d8ec76c55031aa4458931da6348f1e64372f41f8deb (by decide +kernel))
    (s 65 (k 7 11 0x4cd31334f80b131db83f7ef57f84f998fade9e2dae11ad49b6122eaf6fcf36ccd32f9a7db320cc6b5c6d45a7fb4cd1ec7baad262937c90f4bf3b390d9bb53fd6b2df5e6168350964b4ed6bd7266837ae52e979a04a470d90ec5699f29494bc3062fb9bd5f5b66e4783 (by decide +kernel))
    (s 53 (k 7 12 0x1da6cda3da179eb15161b0576b7a780e6b10ce8795a2cd6bb529ab5ed66569c36d930b79976b55bacdc4bb77af6b8ccad166b58fefcb058b8e7696be13d6f9028c97622ed6ad315022afda90ef0b5ae32acc19a6d668257bc8d66acd7acb6e0dd9c2a7d919c190ec7ad6b6cdd65a9c312e9c2f85ad22c26cdad6e59282506e0d4bd5b1922f078ed6dad126d34c3ee482f1bd743 (by decide +kernel))
    (s 47 (k 7 9 0x1edb5f2c9bee44933fc0d3c9f1d9bd64cf15ea86e9f20a1cd6ef65da5598b74c386dac7996dc1a7c33f9136d32c433fbd1326329eb26683b5b336332b391a7c300b4c2f78ccf5c176a14535d9ed6d9b (by decide +kernel))
    (s 95 (k 7 12 0x6fab41926196e53f934fa961934fa0d6996492058edb2c87a07b66162d637b6bcda797ae59bbc99fd16d16ed7ef6a466d798a9375a32dc6487e80cfe0442f23568c7b588ee924dff4edeb434ddad425927099a2d827232cb7a2d6a60dcd42146d698160b5b374926fb66166fcc925356f26146e16e2fd7995ac8769926f0376b1e72b47ffe78b321ea309224db3617b (by decide +kernel))
    (k 7 14 0x226ca5cb94ad3d9bcb49843b03c58d98d5e8ff6bcf569240b24f9137c599264366e33178ed22c7690eb481e7fb41e37cb67d0681ed99e98254b4024f07a65b07b5bf7a6436b7e3ff26391fecf6cdee194b03ed6e0fcff366e33b7af106637adb28decff77d622962aa579facb2b7f8ed7655d167d290132cfd0ad9ed6f6218c76c9e3b5c365940735787fb31bd765bf3 (by decide +kernel)))))))
    (s 91 (k 8 12 0xacd24ff137d8b5e2a44b15627492507859b38cb66b5a344c36353e10b5af851ac09e6d81a04d9887ff5b5036bb71ae189655d24c54fef52ecdb8a97a33c51a7eb22595817aaeccbdb36799bd53178d6ece1ad6e5c2d5a3f252c7c14a58f1edd56a982f3825eb04b1f043db29be0d9e96496bc09aa4b317b93f3aa068be7f952a4d0356092afbb18f36696b5c29dfbb5b3e83ef4e6197a21efd6d9f41b448331fe436b66f2bb49d7e3927579199b371589723 (by decide +kernel))
    (k 7 10 0x5494d6236703556b860fdc0d23dc16d71b40b90f4a31300b6cce5acda2fda4ce7fb54a9305072321ec899b697af96925cb31976e93b96222d0867b648feaa72d22262cd0699cb6ad136549b6e2db37a8f34b1679b60f54da2d1ef6ab46741825e949c8c4b (by decide +kernel))))
    (s 121 (s 61 (k 7 11 0xabb1b58b75dac3269f63c8faa5b5a53356cd5b4b3b563f2dd25f83237d5bd4b2cd632eddad61675665592d93a1664cfe8409424dae5ced4652ef56a91a69f68c327936bbe55b46d1eecb5ac79c4d2efade57a0d530376bb4b24ff4a4d36c5ca5c36d694c16e2447e7cc68636d2aceaf56ee2f703559b45f98684e55a55b21a75ad655d8dab (by decide +kernel))
    (k 8 13 0x94d9f3689ee7f466c456698acdbe73a75adde3e8798eee76f2c564bb3e7ab5d285d4d84ff78f36d6e323d627b74a1014fef36d4d43ec717b7521ec8eb7eeb47fe878d3f043697367deb2aef285458e6a1f458c9c2d9f023e715d57294e09f64f1a6ab0addd8d52698bd5bf9fd23cafad52eb95bac9673559934ebb17d70b4f9c8e2be1c2336a877fb927dd8c86f8add6719b4b8c8f5ca6cfc374ad59655a0f967f13e8cc57cb1519b05592e25b03bb3e71b64422ccf244eddc3136c7ba7f896d47b67f89b62a578b2723db1fdb0e18ce1c7fef42acd378b6c2093933aadab (by decide +kernel)))
    (k 4 5 0x197efd91a767d1efab4bb19ad4deb (by decide +kernel))))))))
    (s 108 (s 78 (s 101 (k 7 12 0x4cc5fc7bb19a1855662599ec8fac5de8ff6ea3dc968febbdc3d2c06bb07bb964e62e9e3dc2fccd7774f1e7c361a8c8fa08f727fe8bdea5347d6f4ca68f7d2e068715a2d3daaa7dd4798966b406f658615d921f568b4ff34031c2bead46d59e7d2eb23dcc5ff4a4b1ee15a16c36cff7956eddd29ca62f78467bcf949e0756f59bae405763 (by decide +kernel))
    (s 97 (s 121 (k 6 10 0x22682de2b94a3568b7e64b2f72a5bd157b96af27357a32dd23cd0b15bb7b5077e7dc93ab7ab51c6db3ea9efcf9295e97e4b4c98d302649ea748ee2a327c9a5dd5763 (by decide +kernel))
    (k 8 14 0x1ad05a804f85218dec314e842fd455d5c0d6431c99fe2f1566a5bd0aec62913dd46f21c2dd055dcdf56a763bafb685e6b6af0d7290db7952f2ba1a167cff2a5aadddaa46a9d13e6ebc341dbf4f89c72d37f561b5cf958d77943f07165e669f59c56ed0d60b54fc93e6d582812cf091fdc27872a155604b9d9730acd2496af4684d56f32784de497372d856435ce6992ecbbcc64b9e5f292ee15c24a9d0fcbf499785b672a3e7095a738f7daa1c24fbe250f2e635865a9ce39cafcacb99bb54032549b50b71e8deb (by decide +kernel)))
    (s 89 (k 8 13 0x34fa4485bd0279cc9b0d3e7d99dbd5bb0fbba81349b47ff399edd5ebb2d26e8d91a94c31e7aaedd0bf252a2fec461916d4e1a0d1523fce913de923d91f512f59fec15d2c5d0bf012ccf69b538e2f395e968335ae26f1e14d42cadabb5a6b41393b62667f44b72aff6b4f9a1697ab489c3d655e8e1450b39b279bf55c645f946d73c667ae869362ff234f83df870adc1efc404e16efa1ca8970499fc4f6e70f548f6ee9c3e683fcf1d8f3946faa6c8cdf1dc6eae38e8f1c8b478e7ceeb49b178a6f9e6fc5026e3bce56c97047f0d09e128c6b (by decide +kernel))
    (k 8 13 0xa923c26ddfeef02e339594d8be8126b2675be2ba005ecd0bf0f54d23d2f46b5c48ccb2af475975a19575fad12e47f16a704f1f031ae1743a6cb13fd3b78deb95a428deb920de31fdba8d752b55678ccf7a58cde3f88523fc19ec4b51b0d1ffaa827c66a633e2d30240d136457a26c1375a01207c5c289e5344fb2dd365a3b0537524cc090332d069943c1d26a1f286fb214b9cf9648749b9589169aa466b97c2fb241f2ea8d7d2e2f2a46baa61ae2849916a38da3c71ac5d38ddf526cf2f51ba75294877a7e6e96233d9172354e2a55a177a5a69b538e10ec4f44ced58fca0cbd685e8dab (by decide +kernel)))))
    (s 84 (s 114 (k 7 12 0x3f27527fe4e90691723c399c728781a6df3c1fb464047b50e0b5882f05a8322c3204dabe5a27c9fb327026e7490705e0d46e97392ade3ce18de135e8269d70d074a1b5eba5f2e8643a4bd61f56d64e75e1cc6e9308311faa834fa89136a0e0b6ace6c12d60ab48d8f6b5cc4ddafd3b7d6d12f204b82c79a4df2a386d0acc1d603 (by decide +kernel))
    (s 150 (s 42 (k 6 9 0xb1991a38be325474ddf8f9675d0f1601de45ce413435c8a7460f864ad402121bd6d341922cb71a367c52235b0d9716430c18142800663 (by decide +kernel))
    (k 8 15 0x2964bf2c35ef135d3e0ce75a6d46b3f39bba61c176a65fbcfd116f0b651ee0a65aab560b86003dad7205e646be5d9d5c4e6e5295ba4a9478aa531f9645d5ee0976eeb918d748ba759176ea268f361babaaf35c996e4b1c9b7d391f40c1deca6187058270e35af245bc2c547b8ae86ad5502832dd4c00f6b55b13579758168b01af8b75949b64a6db2ec8b01adce6cd62a94c7e5bac53289f24a0c69592dd7230fdca917cea48d245fba148f361af7bcecd34c6a65b449a579916ceb05af4c382f08547b9aa9ccb556af6b552ff9a90eef02dd28185908d13f0e6355c3c57eb7151e5dd50e4667b (by decide +kernel)))
    (s 141 (s 42 (k 7 11 0x48afbac383c125bd4143a56181053c2ac815248b1209ce466b6ef5eeb982d87359acde75458a7419e89d542e4fa754a27498a0b51e0f95125580e13a754a0d723590dc76ac71390c3a2c8d150f803ce4b (by decide +kernel))
    (s 126 (s 51 (k 7 12 0xfc91f8a071c52a98d836df270e36ab4d6e3598e9a0d9d6898438924819e06f54e87847a2a1f40071c54a5018f920df9335b0edf78fd821e626497b8ff3a2abfe5824eba55ab0c0a6b71b390a333157aa0d9d60dab6d719841d6486249206763b05b41f2e7d3ad6e9bfcbab47c8e829a2e6609b6b8cc20c66893e4c960ceaf68f91d52e295d06cd6d67cc8d698eaff2c306769b (by decide +kernel))
    (k 8 13 0x3f30541fd4a5ee3bdbe5ea6b295dab0ef6d0666017358ad15accfd40506cebb530e0576b0bab1212c960cc86d57f5599d27aba5a9b55b31b5b92ba0d82de12940a5aad1ec19fade5c679f2d54eb0a7abea758f08fd561a2a0a5f201e871c50a98edf7f94be83e0a97b8ef6f97a9609405358ad66f418eb2cd67f41d0a6efe87ea920a60ceaf739a0fbe52f71f936d0a1d79982b50bd8661b6b8ff325833b4de23c4be83e290097b8e33e588d3af594ad8014d62ba0c1d7c90bdc1805c5e6f7360d6a0c29f0a3c0ce9761fb (by decide +kernel)))
    (k 7 13 0x2ab9cebded92daf121404826ab735c8c091b5225a026aaeb9ad866b43bc335928a4864a0371a56ca0941e2e7d1e2e1cc64a0286758a9df07faaad03ac0829e12ae1c5468862923957e5d275d8c06e344d4c1d725a27545d2c1feaca0340ad0ceb020a784891bc8fe901b8d1353ae4b44ea8b33d933 (by decide +kernel))))
    (s 168 (k 8 13 0x1a808546eb39bc284c9f0b4e8a85a71a71b08a4acd6c9e69df4732e5cb2019cd4bce9cfa37ad147919f82738afa857d19d645d2a77842b9de45c55a8f186231515fca1760472943e974729e5b55236212d5337c9d4783757082400cc76a0983cef0a66a77b09ae960f02a2f327455a74918ac87a82dc68e168b08f04725e30a8f0a1618539ba1b39846eb1495d281f43d68acd4a3ac8b1535b37b8829192c9663aed80dbcb0e48722960437480dc6aa3c65d183c560439cbd00ceb26667b (by decide +kernel))
    (s 42 (k 7 12 0xb553fa80f0916037a2a139f464ba78ad2b1532e5cb2038a86da1d910f5629f3f48b4df07371e8deba5bdba733c953204f124cc06e305c3c57e5c264ed5a780eb07b5e8cd31f27a56105e0c3337816a384e9d00d421b4ef71d0c8645eada9d69dfd64e45d2f00a61eac562334e9d0424f307a8f076ac72593cd7d9c3c97842334bde800663 (by decide +kernel))
    (k 8 14 0xa4c1e35f0583d7385fe64b32dbaba697cb71e11d3fc99356d6e94ad3a0103c002b4087b9d2207912f0723c64e4155eb02c1709141a2292bc4f34346f58ad03e95c715e5aac08409470816110c8bcce14811a9322e9df24c17bde48be65b0b0da67d5f842465906917c14cb675fe587058a4dba9c8ed4e7c2c56f2ab4a8e0b3a7f90532e95c0f1abdaf57c813ac0b42669804ad5e30ad386da3d92cdd190e1751e6235c9d217029140c5e4e987eb45cb57ba0e301933 (by decide +kernel)))))))
    (s 72 (s 60 (k 7 12 0xe541a2b05e0cd65274cc6e821fd52f32192cdf24db54bbd61dc675dcb9c9763ae9b4bfea729a8481c166594d29b6322e9d10be5ed5ea4d285d59997b5da6061f1b192c1eea8e4302db6e1f2b96e1ccbfb5cb70e65f2502e6bd1ae334d82f45521daad510c96aac08d540bbac940a0bc2da6ad74a308ab4f4ad18bf4b1e74c53b5a135382b44acca132acd245d0221dd739da02c2f8b (by decide +kernel))
    (s 132 (s 174 (k 6 12 0x11972c2a85e0f0669b48854c675dae16576a058535aa6ce1b44b53eaf811e8c3816a977c980a560374937c24ad522c87233ca5e8415e02bf598f8b (by decide +kernel))
    (s 165 (k 7 12 0x215e86976f3204b4f0992674ae3337c6481d645b252f65d593e0cbb6b4d522f572b0bbadd672fe235252045c9e6b25e531a2916759b6c560fac8e76bcac13ac19aed78b4270d660b06e1c056f6a229af10db833adcb60b5041f59acd2301a1cc972bc70191d67360819cd0ceb9cc97c5933 (by decide +kernel))
    (s 147 (k 7 11 0xa1a5df5a0277a5785199bce88ba5b0fd2a560e16452db65b0c5df5a6a9d2574b0cd645b2619af2b0b36de2456b50ad66117359d396ef319a20e79408573ae734a63e2c99da8275d666bb5c2dacac54cf15c5a13 (by decide +kernel))
    (k 8 14 0xc683715a1cf28eab327060b06e0343980dcae5208533ae96b234d28c71769b86081b80d0e794f93ae96b234d28c717083701a1cc9406572982e2d54c1d77bb86081bce68839e51cd9282e2cd702511183af0f7083701a1cf2ad78b3abada331583c1bc319f8292e2cb6d660ae75f2466853cacd6d42b98c39d8eed41b8319f8292e2c3685706657393ac10e757b8cb96f4a083c19bad8294b56d64b85e57293ae3982dcfc2b502e6b1caa802ac369a603d8c85aed28ceb04c2ad62799c40266fd1e1dd36487d04b4321814e68e60efdad00391d66f2744dcf99e52b424a952831f176fb (by decide +kernel)))))
    (s 114 (k 7 11 0x437810de0459d61ccf4b4bc3c3c0f5410e70b17f298d6b951a3acd4cb04e06ad470cdf6b37c9f0e63c5c3d062385d4a8cefa5ba8551b8c6f74828970d061b529ea864394a6d30b5b51ac3747cd090a9e633ad36b85659d43ad91ed603 (by decide +kernel))
    (s 51 (s 150 (k 7 12 0x6ac9caeac14c466468e6b3523b578c7280430d9247acf128c6ba5a3d2e871c95298c078b47c24c81eb3a37add4474b61f5a44d4a2f2eb319a983bd2b149df199ac8baedd2f1ec88e0096069b4c28fb6dae226498d15ebd1c2236275964a56882c168b75996ed5865b4178bdadd2400bccf8d573e8e4739b3c8d7c2452bc743d71922cf32711a93 (by decide +kernel))
    (s 141 (s 126 (k 7 12 0x938741e722da24b5759cca8f46db4886fd04a00c6758af9f688bd66b29ab34a8d18280d04a633aedf68cd557d801250ada0c75ba8332545d173b14e0c7d829852e574697aa23b1d88dea9cd06e168f03315739d053abd86d45fae17ab0a5af16d033bada73 (by decide +kernel))
    (s 66 (k 8 13 0x94ce5c649a2d14eb61297049a2d8124c50039d751b4574a0bfde317bda450264961d5dd6f15ce0dd14aef34582672e36014e55fbde4498214ceb94d138bc9df4571b5500fcef315da967646e5e27171853bade4ee968b1355b452bf5e3dc03311a4283e540029f2c04523daac5ef6914098e429d5dd6d399cd2a05739a8e560cd14039d2b472a8b1491c96080700ebc0dc664b1719268b6139b (by decide +kernel))
    (k 7 13 0x226a2b9e3370c16035c3960baa15a3004923c633af541925eaa5e14848334590f5246aa7b083bfde2e71a23dd291688bdce76bbcd069aeaf037abf7a54e6c7fc283e1cc06cd75799478b46d40ce528029a73e58041479c8ad64e05a364b570f16d739b (by decide +kernel))))
    (s 168 (k 8 14 0x6d0a031cbba9d7d6090ae96c36ca458545d2ed71d2f557ad15ceaa75917291191f62f18edf68c67c9305b95e64b9cd8e74237db661e70bc4d5466b03c21a70a77c5304add446cb4ba37ac56f8d04a00eb31a241d423ac8baedd2f1e8f64472581825eb464a8bd60355c38031ba88c99a2ab1cbe2b01afae89970e15b25c1960b6b3c443ddae741e528d1558e5d9263eb250ae88ca269d369475db4572e87d11285629fad132eb2474194a3b7da319f5c996ef2c20b72929cda13 (by decide +kernel))
    (s 186 (s 126 (k 8 15 0x2725c74fd729ca067abd5b6d2e4a7eb0a4a406e560cef39535d5d8ed1e165a08edb66bab0541bd6ab97a2cac927525a3394fdf3b66819e298eaef25cc14bd17eb15b418b99650f95240cc1e199caecfa0c9afabb1da7315adb4b9ca7eb2ccd65e0cc93d5d2b552a8ccb39125e90417248cc5697794fd64906649eaeaf76fba5bd783753db6830b9d2a5719ab36a65b649d39aebb62953f9f8590801c90a9ad1a93 (by decide +kernel))
    (s 66 (k 5 9 0x53c7b22392c0cc12b50568e1118674353a4c1d603 (by decide +kernel))
    (s 138 (k 5 10 0x62e8850034c944f51a7151a785a3e701c12b870b0e04d445aa807aeb397d664623 (by decide +kernel))
    (s 174 (k 6 12 0x16079f800c58ce8e102d3df6d9939b1525d18d30ba523f0a3a578e87ad570ed559219162b9587a50198dd5d64623 (by decide +kernel))
    (k 8 14 0x657a75b74632235f3984ad32f7ea917898eb223b1de2a5ef54b3445bad22ba31d644757bd5fbcb8b933880660372f07c4d7d5e2f04aef6d069bfefd50a6b93388066eaca35e6bb0dabf599517578bc014c695d8eeb220d52ba52efdd2518e95eb71b379d1168cf0374a45fc2354ac43d52e89bc29818c96548645d65d6292b7511aabd6f9e22efdd4a52b31aa5061c09aa548645d8ee152f557ae32d4890c8b9488c920dd10e663abddbee16ca15a0a7b48b59c1f8e19bdc117eb94d580d716b279af4739b (by decide +kernel))))))
    (k 8 13 0x95f3e150d11a28011434df68deb253bcbb02ad364dd663652e49f0ed55921ea81645ba9145620537c97118d2bc5c5c2cf295c38587026a22f1b1ba37ac93ab852311a93c52f22c5ebc4c6227244f5898c44281e03a747088d89ce48955ebc4c729a211e4eed375922d4a011d2bd673494eb31e222d2634af037594a22557ae111a93151ae274ac566e8deb4522f1c063aed9336499616363f481e00835a49faf478314d922746430dbc06f8541e8302ac921e556788e8c96adad39d28332f404189e6709578b52757ba5e037a030a58851a13 (by decide +kernel))))))
    (s 141 (s 24 (s 156 (k 5 9 0x115479da806b8d1916d62683655d4b6e7249618102647b46db (by decide +kernel))
    (s 165 (k 8 13 0x197025f0931caeb63b22d832edda816d2d32245ca3be0a4aeb554ae5db0bd5aafa2612b02d5ca61e2a081d7ab55f020676b8d2b24b0e3380ebccd9297ea5c39bef4a142d1b1d8efb2d4854ad583350163b7d80dc5ce95a2e252b0675da6fb2d50a16393ac1aada0d40058eeb66dbb5e28c9b6a5d0d8e6e9668d37a90266755d77973d56823aacd86d061814c5741b2506e7595a13 (by decide +kernel))
    (k 8 13 0xb57591dab85a66a60ef2edd87e1e270959270b04efbac899245f616a65b02c52edc9d1c8d93b5e775c4661a1ce0e93de856b970620eff6496045d5d2e8228bd94d73ed625bbadd2d1626ab7193a0a608844069580d9aaaf82e12b0261ca0720a0eba8da27561f64c84ac9385913adaabae5b7b9f3a2e02efd51d68a4592a8d1c6789abdabad9b6e53740dcf3a7229ac94ce75f15e4cb324e9e3b5b8f15a81baa9d795a13 (by decide +kernel))))
    (s 33 (s 156 (k 6 10 0x9521e7224515519568d92d5ca5c716d7794a927049a2d813394a214d14ae8918591cd68e530cdb78edfe1a88b33200b472db (by decide +kernel))
    (s 165 (k 8 14 0x2b2b63c62a00c1d759dad148b4512c39568ed789abccc8026009ba3ad1a0c9580da50a64a34e135ead664683695e06e968a327414c56b8acdc90e68d06d2bb4da33555f0260eb6c31163759d62922608c5740c25751b15ac036c5e73a57453990c26bc4810d154a615833aeeb66db65014ba30689d4b96436a01b4a14dc6d064acd6b0bcee0e71f0a3c0cf037299cb8c9345a29d6c0960e63408e501a67410f3f62ba0400a5c1aa90d92d5d8ec06e2e74ac06b0ca06789d781ba8dbe78994eb460e76af006aa27ea5cb21b25abbad93325051ac14820c406dda0192e8d92d5a13 (by decide +kernel))
    (s 192 (k 7 12 0x1164493d5aa0ed3c4eb6e88a4717b5cf9e72b4ba3ac89a88f6037281bd06a8ed56add35f565370b6b1509b83f3913250f2901ed62a3475ea40b0fa3a5cab4c172bc5b5684ce68ad4adcfc9cad36a5506c46a5e0e81a0a68be7450185506cebd4b27092b649d6c01317f1a48e6b36d8ae8112a758ba3c1f29dfcbb580d544f75a7472c874bc4d5933 (by decide +kernel))
    (k 8 13 0x63b7a2f8c891a2d1e240eb6a9521e7c76b22d08a00eb6abadda60849a91ca6da143af93940cec7684d7277b004dd61556f552bbeeb8db6dc64e829824eb435556ef7719614348ae8ebacdd11556c54c25763ba5a26db55a6b8c85315a095d5edb69df454a14db6a5769b9ce1fce456a073acd3a36a2662bb7f8223ad0d539ea9cd06dc6a9f47819a27414eaf64be715dac5280eb2225d18acd657135763b4272a850d8f148b4325abeac97ce7444d447b04e86a8bdd678b6b6da950bd5852d78b6819a1364aae0c044d7221b5133bada73 (by decide +kernel)))))
    (s 156 (k 6 12 0x65848bf8583f3916ac9c0b46c96aef3bf4c169b5ce649c30472a8b2672960887029a295d13249587226b36de3b7f86a4746452db (by decide +kernel))
    (s 165 (s 126 (k 5 11 0x3942152ac8f09e8bfbd1a74bc6c6a8c6b71abc35a37983af4125abc1aad9a2a0163 (by decide +kernel))
    (k 8 13 0x13e97ecbd92c59288012392aca9ec1520c561400d62ba321d4da3cab414be0821bab180db6e9de14e16135ead664683695e06e968a32334eb0a62b4ef0e2341b4aed360ad50a164953f820c1b6d9aa002c751bf4e1c722002174b8781a24314eed37d8351b6d9aa002c775b36de26abe8a60101884ac06a539c38334eb0a62b70a978b31b45a2b8c1980dc5ce958ad738334500758ada2452b750668a073aedf64a544df64ca646c59a4960674ea810163cfd8ad2483344c2568e55168beb833aec7751b15b458b9d2b4585123958331523eadb0033af0364b0731a0922334c66c603151ac74643bad933 (by decide +kernel)))
    (s 192 (k 7 12 0x195092fb586c7e45b065db225a4a4ef22d175b8da0d95858ad9dae74ac9345b27092f61226b11a97d474c8bb7eb9acd6e1c298297dd506ceb36d9cd2a05739b8ae7cac19e2e74af1c273f165516092e8c5243453ffe082019d64cd069530f7941f9f1e2dac8b1408a359d64a3bf8bc54d18a911df95c4d5a13 (by decide +kernel))
    (s 120 (k 8 13 0x2456dd677cad8692aadd2a5729aaf813004dd1d7aa95e1ee32c286915d1d6b9c222aad8a984aec774b457b66ba1b4192be4c9200a757b6da77d1626ab74a14c56d07d2bb4de2877bec77d14a68aab68a5789dfeba30664b77f9c9d506ca800532674a049439223ad155ba1b5981992f9f6b14034759112e8c566b2b89abb1dce7aa7341b31a0cd13a0a757b426034bf1289ef2f9262c647ca5483151ad0439cb274ec96ac19e2e71ae9fff8b3ad921dd06b8c299336da950bd58a7851e0661442775b (by decide +kernel))
    (k 8 14 0x1b69df44ea4a75853449408eb4ac1355f02614348ae8eb446f8aa0612ba8d84d6015c18eae12b24d178903ac26857a26dae12b75ca0662923926818019d751b26709c009de5db4569d87c13be97c38d2b353bf45d649c2e3245cb6d1acd67b6f15f18275b51a98acc9f2bd1c648b0521e775a4f80e75914244b0e41468e1dacb3aa50249ab36db2f9d7207c7018ceb4522e13c92af46c96ad970969b5896e53794a71b024d16aa6001d64ceeb60b7941f9f173983ad9796f3a4fb01ed644490a6ad938405378500d1a13 (by decide +kernel))))))))
    (s 150 (s 33 (k 7 14 0x4ba78c80c83deea23055ceb6ef32161c018d926a60eb4ad14ef70aa07cd6458a62b40a62ad7b83477bb14c512e8ec7685cd78e95e28e8deb25d39022c1633f8700637583eea408d8992a2958cdcbc468bd7aa74e08b5269b5c567f6f3cd962630a66a63c6456bc4d582955a494cb643256490f5b6db5597579b20c692e6034739b (by decide +kernel))
    (s 24 (k 8 17 0x9dfaa34080dc9d2a275340c34da6d9a04ebacdbad5e1be8292bad570fcafeb2545eb10441cd5796050e8b458217304421468870cb356a95f1e106db223d0dbaa3b8b201a361fc54b2537de8deba5c3d280cc6219209d695aadba22ebb72ba17243008a021e2d299e742174a557ac8acf6c99582e86a1088ab453bc0aeb5e7aa1c8cdc223626298ac2452b45008e8deb2488e3269fba22d49a6de3e43e5c799e3e429e836e930e70e62b5aab3234795867c7cdd1dd739b (by decide +kernel))
    (k 8 15 0x52b56102801bec893a34260b17d04af145d1bd7192045b2633a7223a9bd860c56ba4eb0198cb6dd3ac16eb23118a62b168785436e80e411b0fa91bed1bd6ea77f8a5d1e1e86dd00cc70b011e347c4c677a564a0440ef75029ac8baed9ae10a628974684e152bc4f2e346f5aa9022f164cd0723364abccc6eb07dd3ac8c46c4c5315848a578e87ac66e5e23d58c9d6e08b526aac951bad22c4b8868a170182f1e0b833535d190c56e801a53040105e6c964c810dc205e1c1ab38cd829a90ec9369168ecf6b97582f17448c4739b (by decide +kernel))))
    (s 174 (k 7 14 0x196f3a74d1aa80dd385f9a22caa2f1a4014a01f11d769925bed32347b445ca41e80e7583ed16a6d067b494c920080ceb1ddd66e170e6780c905b835186de1471a219244634db682d9206674335eb2b2a68abcc9275e0b89ab (by decide +kernel))
    (s 156 (k 7 12 0x118cf9260b72c44496c97097d5601ae019a32302054061863db9cc9228071a2c3472a8b267399aa255c3a65e886e3155121866db94837759af8ad4db38ef68336b2b2db740dfd66b078bb536ce3bced65781b041bbacd60f176b2595da9b6ca71deed541bcd717cd71de76b2babda13 (by decide +kernel))
    (s 147 (k 6 8 0x7513ded9a7ad54e8c66a612b44569d645aabde21d5727598c569de458af1c0080531a566db4500979163a1eb5500637511933 (by decide +kernel))
    (s 192 (k 7 12 0x2b3296023d57ad54e8c6236892ba522d139a0caccd6e4fe81220ae96c36e910458545dd6ce6ab1cbd285792faccb941c18574b8b8f2a8b2678a1ee5ef27595f5e367c015d132626b8ccbb5d4f17848e56d6a342609de15e89921b5c719b75a2cbfaba5fbe892b05cb85514d66db (by decide +kernel))
    (k 8 13 0x32e10d775a11495aabd6ab89d6634514eb22dd426d0e292f7511aabd68ae722c9740800a0c775b85c2a1a2375c53bca943658ad2b5520f590744f42c380b1caa331d2b822cdb7591035cf38d0d2b456a22d12388d0f592803193384b9771ad517b0ff5d172856c9ccb8ccb7532cc93a63376b51c25cba3f5d112856c9ccb8ccb3cadf3b5ab0634a3bddc25cb8a7937dbb0ca3b59ae27065d1227595f58285763b4ce823eaf576a74837aa5cae964bbada13 (by decide +kernel))))))))))))
    (s 66 (s 132 (k 8 12 0xc81dd5abc2dbcd48ed4e95a214ad580f13790a6568a359274e23d4c67fb8cd8372e97882b47a6528588f0f290bf890f018650f0a879950c872321b47751bd369773e397c2ba53ee64a180c86c2588f9a07480cc7eb693188ec6234fbf0d5bf789e2378b4199d13c7b24390d9c953874321e8d0bec912347a64d966301a2c9f68ef24ed0f109929002f46558ab242b1533d178b566c9239968e1684142c111ed9204d9371b3c9802d9b2505c59a6c699319bc1d2e8e3d94cb06afd04780971954d3719b0609a390e4703 (by decide +kernel))
    (s 114 (k 7 13 0x1cbb91e30cc9d42bc399d868d45206ae74c3772d4ce8c78781c28f749bc7814a3c3a5b74f9f1eebc18dee975bbe470d074a544af20daf5d0c870870c8cf8775804a42468311c25138725022d10eeb451eec5f9566d62aa4d5ac24bbaec6b9da2ac115bea4fb39a27c1556d4cd54f49a9342b2e6758f24603 (by decide +kernel))
    (s 141 (s 60 (k 6 10 0x94917f49cb0eea378a5cb21d6d1eee7a1629302115d4ab685d1c1ad0080763b4ed0275f1325c6c016e505655be50e0b9031485e964b717581524d4eb32f0703 (by decide +kernel))
    (s 51 (k 6 11 0xf5bbdca16aa478733e884d811da643509e3921ef091a16392ac5222c60385438ad978ba3850fd0a6fb0027ddf0a744b7038dcb1ac87eb20f3e7c5149d64fbb5aadab0703 (by decide +kernel))
    (s 33 (s 156 (k 5 10 0xf5f3c3975d718105771ae12b35bc7db76b338c19a3954592515c6c3 (by decide +kernel))
    (s 120 (k 6 8 0x3170e6785a8ab464a23849074ef6ab18e4ab01be50fc7b21511c0f92871500359a74643 (by decide +kernel))
    (s 165 (k 6 9 0x1c6c5ec399f43ac561c466b2743ca83688b180c551377e2e58d789968c86cb29418d12f9e8703 (by decide +kernel))
    (s 201 (s 186 (k 5 8 0x4ed40671c9568c950ac08e12cb632a01da46fd164433c8d20a103 (by decide +kernel))
    (k 8 13 0x2f2290a6e5edbf4accf9214c2ab789f23a06586c101ac34540e3acd8a99f47a8d7f023850f65b1ccd2ac062bc2c894470315751ad1cad190ed376dd3be8806d56d9344eb599c60cc18a6dae34ad32622829aa9288e125403446f24e8c86791a4142078db7592a2aaf9668f125c60cc16dae34add452e3311414f036b9c39042c6c789565b5c6081a13b4db7cefa2452b64b806749bcee17d7834718536a763b01a8833452bc7c051d6ca0186db6dbe036ab77b408e980534ac50a600cf036bb6835b7ed6b37ebd59930c5cf070e25c912c16eb14d5e06d09a33 (by decide +kernel)))
    (k 6 10 0x1c6c2d1e45ed019e16a2ad1a270f60950b118e5cf9087ced1df88352e76305cf826a2ac062a89bbf14786e58d68c395e8c864b1788251ad012f9e8703 (by decide +kernel))))))
    (s 42 (k 7 11 0x6e4ebb3e3c399f16132da8ab4689c3c285d811c387d4b139ea99da7fb91a16a3703d15799338549e291263350883357aec6038543a3e095e80665a315b2f113eefa572c6b219a6c190d0820a351f3906f66b94113eed4abaf2abc18ab5703 (by decide +kernel))
    (s 156 (k 5 9 0x106c8c4c960415dc68a5c6959ade3dc6b8c19de5c6551779ca70c3 (by decide +kernel))
    (k 8 14 0x2533e825b08423f4f29063af96142c7992d42e05b5f2c23dec216544fb35d1b500c55132732d1bae1c039e8dd63590c5280c78aa4522f69aa062362bc61cce392ad1a270f610846b9c3ecd1eee7c842c36b922f61cff0158d1284d560ab01a6486c9ccb470a3dc039e8dd63590df2342085a652e542d49f7e31eeb81a3af06d503c0d9e7c61ccf8b6503155cb971c6b21be42b464a95cc9a047ab44f7a98c1d01ae4c91fffd6818c18158c074bbc5c399f94c869a8f3e7c1c0e132d19288c72e7c884b51578b70e7f8ef6ab180c86c3d5a1f164e65a31a21a73 (by decide +kernel)))))))
    (s 60 (s 186 (k 6 8 0x2533be747eb6711be469810d7319b19281396ab5cb681e2cab018e55486aa65da6ea4fc2248160b95d38f0703 (by decide +kernel))
    (k 8 13 0x4db40688fea27e0eef1c9047c0d0560dcb14d0f4d2fcc9490be81730198f511d8d158fca735c397b4990a31c580cab3523992b7712348fe0cb4709b6ed6634c3479f1927ab4e7237c69f94c7f5d4d3bccbc1c0f73e7c399ed2d79568d06dde64c1723590f942f6023354ce572b8fcb7511ca5b6b8deb85b27b0710b548eb3180e32d440b69966a22952b44e8c78381e1efd70e67b4b5e55a3555e5de64c1723590d73870bc468ab078e792ad5d6436e6d56b91dc5ccabb8009ca447635ced4e53263e2cab018e554866579cab49d64971e0e0751b (by decide +kernel)))
    (s 51 (k 8 14 0x1e9a05dec88f73d42fe417d02ef49b9fd970a1fc301c26901c2476af19a42bd192fac9d0b06c623464683cf9f4553560e064a6785b1a2577fa7839635c2d0ec8870ae70ed5e30ad1f2a6d0aff3432ef0e8d738713d0b8769b2c064beb2742fd4c58c478ba7c389e5360bc5b558772d55ab81d46e170e679dbe9aaa197714f0ec886296adcc579f85a93fea8c78381ae48e8982c3b540c2b4769c38f1d70f610a462325b0487a270ef45dc459396ab46b0f695aeeb84f1ecb41561b4458c0775b (by decide +kernel))
    (s 42 (s 168 (k 7 13 0x23e8efeafc399d1304545e190d52a0d3bcc66a33578638af1e0daa06435d7876487b4a25cf758d61352826e5383a1a787a522dea8643255e354ed91b1774a023ca8efeb3e54b4af3c1cab9357e39cd119615a3aca1eb2e583ba1e5a9de4992e46230cca50f62b1a2a6dc1a6d4ef63baed6ef078b2add26b449c9397699cce4eb1a717a4603 (by decide +kernel))
    (k 7 13 0x18a6434d54be08fbe720fd518f070759a651941ae5f8f0e4b2028ab952a74b96d5e8d3287252e4a8931add34a45d0e162f39c3bd78ccb46433524ae728298ad45ca066ccef367b0a0da319b42688dfa12b85ce1b687e58a99746cb4746f5c287d83180e55a90bd5cf5581badd72307ea62c623 (by decide +kernel)))
    (k 7 12 0x3f3c7848efe29d62f755e1cce6a4b41074b87e1d940dc6b120fa991ca99787f52ad669961e0ee454d5e8e578f64870db69e18d64a4b8cbc07497394b8e1d0d668e6afef5e332d190f950887e5ab3cc1c2a532394c9d878311e6792c1cb2a25b80cb3ab872e0ad5c95bb12d01f713495cb34c163bbacdda60a2f6bc74b9dcfb0aa55b5603 (by decide +kernel))))))))
    (s 114 (s 138 (k 4 7 0x978ea7854390ec836f0f3d28062a23 (by decide +kernel))
    (s 174 (k 7 11 0x270e671cc0e140a3854390ff3294084d28d4bb993cbc5a942a3180f1c080469925318e5028c9447793a49e801f29180e143d90d10c7b70b8733ea50ed50315518a88ff3f992d0034be5c8c062b64344324d8ae1cce3943c0e140a34db0f964b4a8c603110a1c8661b (by decide +kernel))
    (s 147 (k 5 8 0x4b643981f25028e16ca4fea4003250080462a43 (by decide +kernel))
    (s 192 (s 48 (k 7 11 0x176eab84aeefb5ba4829d27ab5dbaff93eef2edaadd5833452f666af56145dbd7c92006775bd5049926f666e346bfd257090920a68b8c97599083067f99bc13e5f5763bd9a69ad4bbe958559baca50f3bda0cf2f669a675b849559b29b84943cef6833cbbddce4a3e69a738559b9c8ae163cc46d57c19e5dbee12ef947cd33ad4ac2acdda977d69843cc86833cbbadb53 (by decide +kernel))
    (s 30 (k 7 11 0x82a3112941d40315b221ca8aa8c40ad0649fd40315218ac1c5546221da93fa8062a436a76fb15538a88c115b25a007ab0190b1db6d0aff4db6ab528532e749ead14ad17ce9b7c879c275b5033b4dea997fa2e0327833c573a57d551b (by decide +kernel))
    (s 54 (k 8 17 0x21a2b4b9b8d9bf1a0dfd7f99bdc25749eae7359faaccc15a0dea853a4f5775b6da5de927535f5a2a03275366f7014fa866d062ef4a63eb454064db6cd380a7d56fb08eae4736b91adbcdd9a94e2f076ed3057429b5c8a7c730d60db1445bc529e317b253385772613b05253192d2e00c54861fb15b27bd0ad3220fa85761b6f6d06fac54c98337b80a7d443bbddb5346ab54dacdd065db418b9d4d1af37a5567e929555b5ccdeccd96837f58266f66e2b41b327090d9a7483d592c29eaf975763b15a737ebb6ed07e9429973a4bad06d2ba4f5769b15aa7fd17355c257d551b (by decide +kernel))
    (k 7 11 0x54e2a2394a0018a90c554e2054062a4395155188151aec9e4b01a2436a76fb040f277a840f25f54aae546832163b19e88ecc82620daa47ff9956106c47a4db08dda76ab32344b320ba1b758a6c148080edaad565d481adda6c56a9ff5290677993de8b98ac9257d551b (by decide +kernel)))))
    (k 6 11 0xef4aa2f61cce089f24876a819ab52e5abce8351be70e23848961eef076fb19549fca55d5ae4fb9649f166caab31836742f2e460374c9d0f644ae78d643 (by decide +kernel))))))
    (s 132 (s 174 (k 8 15 0x19277b0b4c1196e56b255b91d355b9405c270524bb18f0a46a99125b5bac2609c8cb76a05e2ad61f2a87203cc95cb3a623495127442ca371349b17696d92d0040634c9482f391b8d0439f90f36b18d92e12f24e4a74c94092756657a2ca4d3e0393ea5cb42f522b2381b2673e48b808b91b175903e924534052382c7220193c900f6b1edc26b2bc3a40eb275cab2dae5b2648bb1ac240634cd50f34fb172dc3ab396da2af391f2643d496d649b0554d8e9581d00a07a9560f0960b72c96b2048182d5eb5a270f05aae1c83e40685c8e11e6d66db (by decide +kernel))
    (s 165 (k 8 14 0x126bd793a66f153ac8b64c57ab2704f1743250199823ac94425616a972c38002f57920cf8b31dab0f950fc00711259a60b32b4c56e5e1c2510602b9d761bb4ed25719e2864bf2c56cdf5988b9cf9f940cc2c56aad56587cbb7995a67961aa634ac94af80a057048fcba4857a215b279ac8b9cd14961655b1edd272b3355f92cf2c931a57a94ac3c92e9c38031c8e6b8cd164b474522c66c9c8bc18ceb872f619b6f324992d578f15a75cd116c22b668d179d7a031a13 (by decide +kernel))
    (s 147 (k 8 15 0xc5686735c57a31e0f142c408dd50ae888b654067c2f143e1a3b0c1c387004a000be2318811a15444580d06256178a1e6ac307848a45e64474ac00b0a720ce2cc7a5b15b61f2efeaa57abc467f2f32b4c46d28574445ce4cf85956c7b7893ab0fb8d3a4ac1f2c069176a8733e172db04ad373a507c9e7244e5e0f142c41e41442031e166db94facde7445c530e4a031a13 (by decide +kernel))
    (s 192 (s 54 (k 6 9 0x29339a56665ce104e1755f9bcc9df752facfce6a37aacce73599135d56feb4555c3900123959083a592c2980dbda84f2fcca174af2fab (by decide +kernel))
    (s 30 (k 8 12 0x2f6fdfab59829f50af565033d53aacc0cd53aacce3419deeda986d5dbab55bfafa993840ce13082dba0c3ac29d8ee9297f50500685019da6e96b3e15fa814a06751b01a75357b4b999006f5719f3e6b33047585329b8479f2c19d26692bc6dd0d2efc337a564a042bc57048fcbccad315b448b27029af888ba4e561655bd5d56669414eacce5e0cf575599eaa5749eac282b99cac19d8ef54b8cdd282949eac573395833abd8adea4a3c9e4b995833b4d8a8379a3ae48332ba8da13 (by decide +kernel))
    (k 8 13 0x424db96814d745995e60345728eb04b0e0b2593c96092982edf908d2e1de45f16098a151063c2ef36bd5c97e7888b6114494063bdacca4f560c0a6ab374aea0a12419dbef54e88f8ae4a031b092b1dde6948b8a602bd46392abdf2528f399cac19da6cc36c98395395e72b6bfcc1ca9c95406d76fb2dba20e834ab725501b5d8ec564a0e89922adc95406d757bd594e567551b24da13 (by decide +kernel))))
    (s 54 (k 5 9 0x64b1f6725dcad66a0742e464b271e312141396c93a30021591c0c72036b (by decide +kernel))
    (k 8 16 0x3a7cb5454eb22f564fc543bcf1f15e339c2f330475928002ef3c598d06c130f1116525aedacc237aaab7aa33408eb0a7c94159cac19db7723be7d56d994b61ba4bd5e4c759b6a64ba7cbca6a530e2a9343bc8732f7a4063e4b8d0a645d8ed572f8a29b439c9d117aa0c31924e818c3abdba9d5152853a4e1033a5f24aed3739a3fce46980d9abeed67d2bc48335d56feb01bd5baca4127582c391bab2983af6ba50e796501614d93840cf4b608572da15ec3e5dbccad3d533a57e92bc9647e5d2857a2840a6be222c1c2cab63db24c532b0d570f4301b6aa322c94049dd72b7a406396de649325d2cd71116c228c213 (by decide +kernel)))))))
    (s 150 (s 33 (s 138 (k 5 8 0xaa821c75ca1ecb84a56001e670a4846b9da91a3 (by decide +kernel))
    (s 156 (k 7 13 0x11761304e465b75bd5f95e665b5ae40bb5ca70c335d1239cfe4cb0b8b192f6b0255a10bf463918a98618f6eb3240ddf3c4e3192f6bfcb84ac0b5729c30cd494018e4655b64a5ff92ed27b8daf5729c30c0b133e84019a1c8cdb739fcf5ebc32dac0896efca70c34cfe7418e4649b (by decide +kernel))
    (s 174 (k 7 12 0xacc9cbbf0936ec6c10d6e163d0a0b68cb71358011ac5591891c204c3abb1a47b89ac0964604c12c0c6d63db9cda996d85647865b5d28174a979ac6682f2e466db41b8435f32dc902d33e79e529a0a8c723b489356d649b (by decide +kernel))
    (s 36 (k 7 13 0x2379327d76bd33f80e6bb6e3f6db07b71fb2db934c88d145d977325db3a948339161b85d179b8e993fac17ac222f20e6aa94abe5987266ba28b75a7529066eb23b0dd8ec86f0fbe540526461ce92aa63726c9bbf0a8b94b09161bbdda37b599f582f5e41cc1345d2417418dc9d974187522c3787ba5b0fc2442566ae0c5d60e16891751b (by decide +kernel))
    (k 8 14 0x238a031f582650dd216eaa3b0d829b4c33399b7798c045bc27278887a2274f961cc93428b75d5a5acdd24c033158a327f583f9ba829085d29970a8ec360a40068c742831b93a48325a0ca7a0e6ab428b1edbac805c98317915021386c36a3a506587eb2e4ccb14c2a0d94018feb8443d5dee9f2c8839aad0a2c636ebabc0c9f5bad07fc8eac368a0340298dc9ba494018c39d2d166db (by decide +kernel))))))
    (s 15 (s 138 (k 5 7 0xd4eb8e2b65ae7000f33397a91e8f33258423 (by decide +kernel))
    (s 156 (k 7 11 0x8bbcae465bb561aa8801b58162674143448ed265f60ca036b2da058ad047472330d82881ae0ba1c98a8d68219af8c578f02870663bbe9041996292f33232b01956d9297b01c80dac0856848cdb6f9e3c8ba0f1755bdbf120d59f9a0668a56042b43448ed3b521863db (by decide +kernel))
    (s 174 (k 7 10 0x41bab85272ede664136d06c834814882ca6ed635b44e149d55cb32ddaaf2126ddac9cbb75983a1311a406d635bccb94832d986e726598528f7dae940b10e92e12c2919b6dc6f1e97b032d2961b5a2816eb41bac9385d2a564a67b2f2e463db (by decide +kernel))
    (s 147 (k 7 13 0x2d788ef649de0c22dda4cb6834160b61a28178a17e57b87332dac950b54bbf75e148c560e0a8c5243a50a19c076bd7a3183479992c211956c125df5a26d03a168ba1460f330423070b30d8ac1d41035a53180dd628c08df202468c7b759e24bd9275b002c7abef321efb5c26eb0a466db (by decide +kernel))
    (k 8 13 0x19294c93bc1845be5b572ccb6834160b61ba480176ddea151eebcff2c332dad73b43c5a75b75a391f260eabd549327230cc83581f8d18aa065824911e6506c31a65abdab400cab68347285dcf82f9601571784e92005cae811ca5403dae138213618bbfe49463c291986e93851378b4bd9275b0027ce120dea321e7b5834b61b052b25f2eeb0a466db4510ea271a0bd82f8d14400aac950356f9008dd48f463db (by decide +kernel))))))
    (s 42 (k 8 13 0x9365b8954c1979183a24f08140e6b459382ad7cb4207e35573c55032c728215739588d868a35a3779d48683334991e579990552580c560e4a614629219a82d918c06b922b5cfc7a31893201a45b24a1199e0f475992bcb0c46c4eb3240def683093c5be5c66903c97b5fe5c256b902e157335e53861a3a724952864bf90198e4739b05f38290e186da380d72870165b26efda9cbd48f4729c211a93 (by decide +kernel))
    (s 138 (k 5 7 0x628290e1d66e90f65c26eb000f32e991e8f338423 (by decide +kernel))
    (k 8 14 0x695107ae78f4af93c7e132608eb06116df2a764b1f6314b9665b41a697225bae0b61e36da523dd79f50a8f761ca997b5f25e88016898a3493eb2019640eeb56947435c9841c26e9e894c7a391da4ca0fe264a560aa9b1d65cb32db0fc89c07de1c32dad140b2555baa5dbc53bdc586f0b1bacc64ba720f59a9de95a2a6407e5c8ebb66a0017262b655943c0c8020371a23faed788effcaf7dac0972f5e5230e66ac28b75da9065b2b1ed78bc2020646a362645d54d9dc8cb76ddea948f75e665b5dadd017aa4b75e53861e267753083a1a24739b (by decide +kernel))))))
    (s 141 (s 42 (s 156 (k 6 12 0x12b279d7aca562bc7e17e42f92c19e327ed739cc8f2b3e07320538f192cd517468a830135c8c06cd016b906665ab2b70c3 (by decide +kernel))
    (k 8 14 0x11c9568c54c980ae091a8c158e2334b12110c92833325d293eda1e689180cc6bd715d2ec0d02d0e064b27ece0a0a782c96442c5a6dc2c3c16e5e367dac77a27d835b0a3bad54808e5359180d0b559385002af946866a9e8703a5d9299e1c3fe4c8abd1aaa0321cb0d530519bae8fa1048d464a1792a86188cd30b16844325bbca886664b404b75c374592172301a8d15d2ec0d0a5050e0781b25b102128fb528fce0b0343931513c024d1d028c69ecd8bc1587318ac3a31a21bad3ad127ba01a73 (by decide +kernel)))
    (s 126 (s 33 (s 120 (k 8 14 0x5e4e9f3b581309c830e9f3b58130c0dead060a6af5694c906793bbc9d3e76b0261794a3a55dac098606ef6a5300215a75e66ea362b7a929d419da6ef294c93adf3b58130abddaed5d391a60ae9fbc52214dcad376b84e575b557bb5c2da72baa5ddab1395d546c6362b7a92846853a92aaf62b7a92856f525606c56f5255a6f568305357ab4ac9dd2ec97efead54aea366dbb4dd3276b248ad71cd506b8e833b4dd0e76bc6dda6e993b5dd6ed37469daf0374bbb4dd0e76babdda76aeaa3649b (by decide +kernel))
    (k 8 14 0x3f275f520cd29727588d5a6d64902d87e4ebc4d3a0334a5c9d7c95e196d64902d858edc6ca9a6db6833abc5799930b4dfe4ebea419a51d2aed64902ff2c3a8d8ada0c5dc9507d6e36834d2570b41f759afab36ddaf69ff7972769b0d9264baaab7c90a56ecd37489dad172ec772a54e58e8baed2d5b5d5edb6c6632c834eb92fcb9751b24dea6b3c495c4d3a033fcbe78b3ac0bbf920daf0cb6b24817f961b8d9534d8a40757f95e60b89acf265f266f618c6f520f1ee12b649d7f932dac9205b036d9289ed4a2f325d2b872c9374bb (by decide +kernel)))
    (s 15 (s 120 (k 8 14 0x5658a09caeb6ab3b4e5756bb4e57575b24b89ad53af33751bacb1395a60bba5ced757b24b83a64ed033b4ddae1395d6d5ae1395d6d5d6d13a64ed033b4dd65cad305dd6d55ee977793a6005b5794a3a6005b581b75024a3accdde528e980103a36babdde4e9f3b581309c830e9f3b58130c0dce41874c009576babdd2ec56f5253a833b4d8f6d9384e5b48f14d032d3b585c575ba5dda76b0b8aaf68f166419da6cc36db429d4942b7a92ad362b7a92856f5255a6f92144ac0dd2edd408e914aea366db (by decide +kernel))
    (k 8 14 0x4e6f245b32d2a3ddcae8e9de586b96202d97400daf93f475d9295eaf50335c9d78f5ebc32dac102f5478c31edfe60e543983c78e5b2e801b5986c66d064bc56d062e6641531f5c28568eacdb6391e1d71c8f0eb83364e1256b93ad53f920daf0cb6b040bd51e30d93072a82d48e60b1e396cba006d661b6da978ada0c5ccc82a63ebccf9f8d06dd66beacdb781b952ad48e60b1e3978ed64a17f280cf2359e4cbe4cdec318d8e47875eb3c495c4db48f0e98335cf11d605dfc906d7865b59240bd51e30c7b7a964b84aff3c475b002e5dacdb74bb (by decide +kernel)))
    (k 7 13 0x3285e88540c6a5377ed00d18a32ef2c35cd66b6ed6634db6d2eff4bcef3c5e595d582e08a6b4628cbe4cdec3a5da239ad6e8a9f9c52e5cb0a2a8e634bf38a5cb974a14db6c2f574a14d29c6833c9da2398d2fce2972e5852eb74bbb4829541774db6eb6babd925c4e68376bb5c40ced3769da82baa8da73 (by decide +kernel))))
    (s 54 (s 33 (s 156 (k 5 8 0x6a593258495a3b5ce66f2db74e39180d02d73226fca70c3 (by decide +kernel))
    (s 120 (k 7 13 0xbb4ef701cb5ed6ea0dd2b0acdea528e98015ed9bd28ea47b557bbda04c056870ebc4d064af135368374ac2b37aae054ebabdaed3bdc072a6d06e958566f276d4f53b52008137475eab0d19aa0c95e66f57efeaa50a6db52bc0dd2ee968a32c029b6d0e25769bccc8027487715bf59d7aac3447335a5751b (by decide +kernel))
    (k 7 12 0xd4ed4801a05ca9a7e44d1d62b7a98789acb8a0da56a90582f7387baf691402160b03badbaba8536da140e1d745c9acf87012e283695da6c56cd51039971a56ab5792092626b3ac9541e646c3a8dea52b6b5529cf2302c5c183af13bdc30da9b264e8b24a5a27544a7c335993a566f41a1212414cb99e4c18dd5acdb0febd5a261d5aed9bea3b1415c5469d66d1a0da5781b (by decide +kernel))))
    (s 24 (s 156 (k 5 7 0x327092f476be48173973aacd723866fca70c3 (by decide +kernel))
    (s 120 (k 7 13 0x14a1c71c932566e120828374b4534bb6832574a14f3355f0260eb48ae8eb550095e66c36b6d0e7f589eaf320414f4b74ae0394b59b86836d4eaf77ddb6d190a755919a74a02075e4ee968a6a86b312ba50a68a6086b93aade36e1aaf8130cc977c8ae8ebd5a0c95e66e977893be8a9429b6d4aed372ac5050dd7b551b (by decide +kernel))
    (k 7 12 0xd03f9337b0db6850eb14b075eaeab7ab41a86b8d2ba1a09decce9446a5759bd5a0dc20414df23414c2ab6d4d52eb54f05aac9d0b2551543cbaf69469be7551c0eeb74bc9aadd13a9d053c4c25769b54c14285c375829be7a40e576ba8dea64313adf253c16eaa7baf1b3ed759c78b05d789091a162aa2074bb (by decide +kernel))))
    (s 156 (k 5 9 0xd4f278fd592f092b476b04cdf7b529c72301a05e3378e72b70c3 (by decide +kernel))
    (s 120 (k 7 13 0x1d6ad0892b0b1baf137d8efa26db358cd5521980155b8c85344395902a0da5757ba5a2a50a7894aed377ddb6d190a755af68130bdb341ca0c143af134192bc6dc3b555f0261435148bba3ad19aa0c95e66c86aedaadf5eaf574a14db6a5781ba5a2a50a7894aed374bb5c8773be8b9335baed01053447335a5751b (by decide +kernel))
    (k 8 13 0x23b7a323a4d1016c1b6c64299d6bb6c35064ad95146b65b3d82f8c16ab5cc9f462ad5dd6d16b74aa0c56c96aaf5f5353c49dfc9aadd14658053a50e5064aed360acb67b1485ec16ab5cc9f46d551b5db4b41b85a77d1433599375a275acd4181aadcd7f5c337b0a2eac8bac2976b0215f3d08048c29a26342b9d6bb7aa6ba57141b4af037a962a4a9e0bdca9eebc6cfb5f281d1646859a9bfc08a2074bb (by decide +kernel))))))
    (s 210 (s 33 (k 7 13 0x176853ef15a5ce9439ead130eae96b2e34af92832819e20f8e106e15a28d6037ab9c8318769bc41f18d5e42bea0729c4d7995ae4494c3a8dfad1e2894018e171f26b3f67d066c36a68a234dd40916494b4a0a6bb67341b6db59829973758a31f5ca4d3f35ab2394e530c19eaeaa5506d7327e1033eaf037a9aca57aa0cef327ed77993ef6b8e6a46499bc0bc1e9d750618739b (by decide +kernel))
    (s 15 (k 8 14 0x14b47f0eedb4b9aeda0df5ddf6b7490531571b958338cd14930eaf1451aef2158ad0678c06f574341ba530ed378d6e93a64868a0d55ebc56125f53534565b3db285ed1445570e8cc6b5751b15a5dd76853ebacd07d2b24c907315ca0671992a261d5b8d039a98f186d06056354993e8babbca530ed362369439f538d8bd77e10331480326095d46c146b82f8c55c9a2c086ea032500636a74bb4683fab27a552d2829aed9cd06c285cdd62a7681cc7f5924d3ec99af564729ca61833bbed7e9be7341b01b99ba92f0819f5781baca5faa0cef327ed77993dc5e66b9183378160a618739b (by decide +kernel))
    (k 8 14 0x36d4be9683e8d1ec39aedacd41beb84820920a759cbc19ca68987564b8d6e91907a71a83d56125f5353bdb448a57c9600cdb6832f359b0a769bb5dab0f977f3295aa76969b8da0c45f246b0b84bb6aad3253a64abceeba8dded5dbf5b6d4ac93241cf57ab15ca06799025541424614c94056e93907a4506eb25f5353a5a2452b87a980336da0c0a769b35706012b441b758e6ca6b16375bf32cea274dcbbcc56f368303029d46e976c9c24bc19b4499bc0b442b8301335c8e19bc18e3298739b (by decide +kernel))))
    (s 33 (k 8 14 0x153456b93b6fb331355bb0d436eb0ab37297a4047a1ba8bde2d404c56f56cad5b5d5ee94198bd495d2b0ed378ab93ad9245c3a36a55daea37293af59067594aed5f3c59d7eb27ed759cac69fea5e54d9ac0b23ee95822ee2d4f850f048f32b5d2889874bb6db55f01abb66bfac06aed9acc980d61d5c2c01337f90164b27023ac2994d64f968dd7840ceb20de836cd8bc3471c335a5781bd4c9f55f06251afe406811747235cf96501783d3ae6450618739b (by decide +kernel))
    (s 15 (k 8 14 0xd54e6a3422cf6291017b152022ab5c9149f462ad5ca4eb832538495da8266f32e2ceb94ed64934faf09335924c7560592a0d09901aa90e4653732958e48b61d2eca6a511612add60a35c16078dc84a630029d043abdc3618bbf0ed257995a6c922d93758a70ba5d82c0f3b901440d32531ae406a921d46f12143bc198bd495d2b0ed369cef680d9a326c9a0f9df44db6b34d7f5c666fa261d5ca64ec01337f90162364e7585329b0f9649baf0819ca4ef866bd4c8c271a5781b475325d57c1895290a02473414d60cc52b91ae7cb572b02ef394e18739b (by decide +kernel))
    (k 8 14 0x3520c4a5cae60b3ae53b5d66dbe69f5e4d127ab02cd503adda1e00c13a391ce56844c3d48312992b982ceba5daeb3958d3ebc9a24f560582d1cd40680944f7e02487a39194d4a2261d2ed557239b64c148c6eb7e714b972c2959ba86e87370dd153f3bcc57a982ba72c294bb55706982ba5591bf3bcc576b74e5da853b4ddaed177d690a56c922f089405d757b29b0a56c922f089405d751b4e779da46681895235cf9650170cdee3298739b (by decide +kernel))))))))
    (s 168 (s 33 (s 54 (k 6 12 0x624ba386872a41072a4a42b363bbece1cce2b035041f3f90ac4634c141d18300422f68aa30a4153455e699b4ed68dab (by decide +kernel))
    (s 30 (s 174 (k 5 10 0x541d18386876a74252159b1dd9299e028214a231a6ab4c9815315d0d5fe642f3 (by decide +kernel))
    (s 126 (k 7 12 0x273990667404c066b93c180042af7c94a71a0ced37c99ad54af337aa079d72419eaa57aac3e4a95e4b9de68325769be4a95e4b9a295bcd0a9aec774bb11a5c759a438e72b920662b24959266babc0dded4a060130bda95aa0cc09855ee724971a41b9a06604c303739b (by decide +kernel))
    (s 210 (k 7 11 0xbcba43991e158380d0ea23dadc6f560c5ed946ba314c12bc4d06acc45aabd78b8793928573b70ec30063a5d9262a86b0c4eaaf592581d18c8846d125781bd524c977902a2ef321c62a618739b (by decide +kernel))
    (k 8 14 0x63272124f447af3d5e2ea23dac18bdd0d1a09d15eba531e2984add4569d645a73651aeaaf594dbac231ba9d1163361da8bd951a92ba5dae70ac30d04eaaf5eab03a31d29168cd03276d06d2bc0da355f064a709c256db7280b1ccde0c7194c39cd84d93bd0325824c45ec8f127ab5500236b651ae8c5304ad55eb9cb6d0a74445faced91b00063a5dd64a6b1c46aaf592581d18e96888ba1bf54495e06e868d04f99d3a568af5baa5510508b84018d39ca6abe2b24135ab2b06729c24af540bccb0e73655b (by decide +kernel)))))
    (s 42 (k 8 15 0x159151ab28ad084cf3c7d095a6741022d55ebb5f592f0846c964d67c776348bcbc3180d01a1452db6c66fac7337c5e066497a2e765df5a29ae26aa6ea0b92cafab94837b0fc298fae892bc0daab974c881a6cb03c62ba068861b442500e76c9c018d39aadd216125f2ba08116aaf5fae1f4284c80cc7996185f992c46c4e1ba6a5c8cd6a19dae44b51ae4df7a9a0c334a955b14dfe76a4466e132dae558c505aa5e884872d33f931c9739b (by decide +kernel))
    (k 8 15 0x75a4d8e839d7232dba9d7e5a65956dd0f0e9d66c7760c05040944634f330454ed305b4d582208f2e74b1a7a5e71373274e26b93ad252074c4b0db2a74d4634df2c0a9e65abd4c8ba5e649bb56272ba2cde4b9be58257d5c9064d6f96097a95e4b9de66bbccdf95d5dd6df2c12f522e755a6e57ef755186d0ac9345a265d8ee977aa9459e4cd6943bbacfeaa521c6869a67435654fcaf3aedfe57b994e40a6b60a9acfd06ca75a745e5d7a91e757b476f0232df93a75db9cdf2d32c0a871a1a769da6aca8f9e3f6a2f6bc24da13 (by decide +kernel)))))
    (s 156 (k 6 9 0x1941473659244634c7367eab102b46e4d544328a8d36a519cd92438881f8e1438d12c5e2a49f464394dde65cac0729ba19b17a4602102d578b9cc81e663 (by decide +kernel))
    (k 8 16 0x1aa9fce2a2aa321c39ca1006097ab2f938a45bd68c131525996188c5446ab00ac1a6672d41a6bc8bc0331e279c2e150e356515a109e29e7868e8d2b557ac16cbc6e8c8116098afcedec311ddf42ff551e8c3ba8f7c2118cd5e45e0198e97679425145ab45290a6a580d6db19bfac171ad535c5e066494da224b7a2e639a26165806cd77b57305c9657d5820a0b0ca374b9ccb8531f5d125781bc709161149592b9f4ef5aa8ac0e148645ddf5eb0f2a83bbea00198eb325f96188d89a6743974c881a6cb0066b528fc62ba068861b50ba50801b240a76c9f142bc18031a73 (by decide +kernel))))
    (s 183 (k 5 8 0x290156ab2d3681742c003a4c248b1c907af46098aa5ca6188d55060113b4a80663 (by decide +kernel))
    (s 165 (k 6 10 0x1347e0a7201b42f1aa4d0c068a02cb456a3502684f97af464922fc85ec38a11f2e1d4e0b80473b4a80663 (by decide +kernel))
    (k 8 15 0x12fdf142f1d1837ce9debecd05392e8d320331d664bf2c311825fbe285e3a306aaf592e9d320331d66f2c3064b11da6c96b749c8753299e4b05060e87ada9a38a1e0a8ec360fd62ba054c6e4e8954405684cc6992b33545e24a11c301a62b4c88b0420d3862f6796acd4c0042ec369b5ea7698c926751ca483d216e4e9294e7609b41ba5755f6d36bd3937506fe4e0eac36659e49365f650080063fae338e891de66b2b34d8038892d0056f972c2a2f0370aa7208a876ab2d733942f000c3681734e0e550bd1ae76f11a93 (by decide +kernel)))))))))))))
    (s 84 (s 126 (s 101 (k 8 14 0x3526cb1ae93fdc2a534b82d526cf523c7bed7ea67f36272469022dcb416a39da6ff23fe8dbdc94c1ba36268d4645ede9e940e562b29ac42def2a4e1f72c871e6d72b5c3e443dd48a8aa14ab3785116e590705bed9daf5d93013557ae67947eb03648c63ce076b036482fcc9168cc0f312dabd489fc7c9aa5f8317ea8704e8e182479aa95382fd27ff6cb178ba35307b8622d066cf076ad341a3dc0de185e3cc269ffc11e627da2de9823fdb178342ea6b1e6cdaa522e9de16bff0accdc364a3c22c2bf4f5fa964c4441928f24b31e2a0004a00c9cd1d3d763 (by decide +kernel))
    (s 109 (s 80 (k 7 14 0x6a4182daff49b69ffe4d6ee7cc596dbd7aabb5c37e918fcb6fd2c4b7cffcebed3730cc10b36ac326d83347f7acd224c07ab2da569f3c1a2c6ac769f11ba2d83c887fb1ac86e384d1fd1909a0fbdf2df6e1f1c6a93181609238de546b48b07c3 (by decide +kernel))
    (s 136 (k 6 9 0x736012ee67fed5da90c6b1cc1e2c2a01e21b7068a93069f0a9b56e1b34c043c6631f25481354983bb5ad7e0addbd7c7e6b1016541daa4eab1c811fee2b (by decide +kernel))
    (s 66 (k 8 15 0x9cd07c282a0cc56aad20ce192b1506607ba1a5481ac5d284941b5262b483a95c0d0662ce944941fa2efd51e4ae7254066dcc12e1fa5f1a5e637ce24cb93fb851bdc325e6b5c30333e60b4b939ff5e0e1f3a4ac28134c0337676b57ba5e99d188e6b9ceadbf59af345b6e68a974a450662cdf6b83a52f1991bd2d07cb9a54fefd572c98183580bcb86cf9928070f8a9d6ecd99c0d00e91664a14e18f2030da4a8cdb9fad060b39fdc0d01873e669c0e941bb3326895e87a2eb5e00738106d902de98e48065af2180a98120aacf691dcf034a9810e68ba6c21b9e06953440b0fd84d0242223b33fd82edc0425c363ce330000ab56835ce431672db (by decide +kernel))
    (k 7 12 0xd9b24823251f92412940dce7f669423e7f940ecff28b797bf076f41cbde29219fedc68b867af793fd95305a401695302251e73b7e86859a33e08370917092b3a9c9d0d6d724732d8120f56957ccb5e01c60eded7a0f323cd17bcdb2002cd372db (by decide +kernel)))))
    (s 97 (k 8 14 0xe5e572da9e43432d474e349a4dd39bd7995bdc3f73428b7b8e46a9c568f39d6b6ac328745af7acabb2d102fd59970b7d9ed459b1a0cc61b4c06df2e4b0dcb61b59b8e63364d2e6e5b8c2bedb839449144f0a6dcd178e8977b2e014e148e5941d2ed6b7552acf852e9685ff37cc36c7f36d506b5ed7b929aa3b295a279fe3e74973ade7f8b9b5635dad045998d5bf039cb265ec604f57c85bd24bf017d586540b70cb8c36d9c586db2fc19738b076d8c0989391a39166db695ab9fda9395a7799795a779737ae2b (by decide +kernel))
    (s 89 (k 7 13 0x4ed49a934c990d21be39c91f17f66f6a3cd3f055ecf9933f22c8974e02d22c86cb6f3b8deb0ccb64bed6a969ca5b566e64d2c8be1a289173b64bb2d06f3697f790ac1ae4a535a8c542f04c5ee56c1e178a8b72a388bda8e9255f0e0973a8f73009ba3079ad227a5a0dc99f36da19a4a928dcf05d6d32b015fd7c644cb982b118ee59b2c76e78358e2b69761dcb6b5da66f7045f0c6b (by decide +kernel))
    (s 85 (k 8 11 0x8d1fcf94964c7424c32e7e939fb2f4e774b86dc9c5eb2d12897682fb225e7f2d0db7aae7cfff32b45e0f30268bd75a316632ccffdcec7da74bced37b2934e862ab52d8b2a4578395a34d1ba7997465b7e37dba7a90265b624c73e3b3e7327e4158274ffa04a97c3d56bfc8d3025f6b86f4bb2d076996dd9abdce0cf26a9fc92cc572db9adf6e0720ade6d5f49affa33c1be483b2cb3e5d4f35eb7c81164a98362ef3353b4192db52f2419f37ce004a0e468b149f570c6b (by decide +kernel))
    (k 7 12 0x6347baa5c7c0c6b89cc5fc7bbac5ff075bbabff255811b9f36af32874cede3cd11e216548b447ee5f7652fcf9636bc0999e76d9f4963e4b3269f6004c7b9518fb26411b61affcb26f95af3ad1b2d99bf8dc78347bc966394b8c1bf99a3223dc5ee323cd2ecbd1a07f2b0dd2c79c0d32f86835ca1f80d703 (by decide +kernel)))))))
    (s 120 (s 101 (k 8 14 0x16b8742f4e1ca874df69109405072da2de490920fd9f76cf5e4249d99ab96f86935d94ae5b2a67fb355cc111e8fa5eaa9d931d76aed7d6eb42c59fcdc39171cea9b622f833a68a84092260e0b62ed4096a2c625cbe60bd2cff10cf691352678ef72d05ed0e429d82cd46b35af3281a0d56e380e99077080b8258f42f9a6cf067b5ab9d00c898ed72f9ed42226c9b948b02f94e0f7274dc01821585dd763 (by decide +kernel))
    (s 97 (k 7 12 0x50d5a5d1e489d654b811d72a9209136029913bfead715e1f5a2ead1ad2b14d8dc70a970215ae5bac850ebacaae12569931bd38d998e472f5d96874a0c76811178acc993321ac36ce7ce16cad4160eb7acc50c534ac36eb3e6137d78783a57ac76857b38ed02f57aa2fe191361d2cd1d734d0543494c25784e9acf977e0899b8f73c2468b2c6a91af92e148537a7cac7b133044dcb (by decide +kernel))
    (s 89 (k 8 13 0xf549b01e849cedb2f842e1ed48b949f7224cbd64cd9992bd6a916446c911f1e899a4d223d1a6cc9a4d8489f1c16bd6a5a1c54fba4d6bf008d4bd0688b101f08999824f864c99e2d5ec5d54673ff7661d2b3db873e6a5aa70ee5e8df6dd02dd296c08be893734d8ab872fee5ce8b332668b969350fa14b61058ad712b5269feec3963b7158b53a0d5ba3c5d3e0f126a5cad52619131ad86b1e5985a5cfd2c7d8f198d4019b1d5ec36e4778e25866c7e90ca8cc9e31a644e56aede18b7840b29acc12e836cdd71ec64590de50263b54765685fe8cec78c140859195bfd285a33f4d8cb9bd743 (by decide +kernel))
    (s 85 (k 7 11 0x4289f19176c9d117098cb247dad7ad068912e2dcb21df6b22e35bab26ca69a98ccb45172f26d16f134e752cce599be4f193ac8b6ae72e7b963ae8b1e6c22689366e58692d65904937e6ba262e46eb19913fc937820f56a08cde967925f8d05316e973f072e14a825c1783 (by decide +kernel))
    (k 8 15 0x1b966fd9326e704fdfc3ecb37323570951a653c99cae5b5e04ccf09353e70953cc667da51b9f3564fab0c965483948b32ccffd6ff38654f32d16c8dc663d553e4e45b569348889505255f24da521234ccf728464c99aa5088b8a553e3d5062334ad5219065568463149915748f35f092ddc260b91d46e952f223b3dc9ffd08f9a96893ae7fb148bb17436ca4d6e38ed6f0dcbc1e8c175a779168703e155719d19d0e658aa11f722e53aec985648ab9db2331b5703 (by decide +kernel))))))
    (s 101 (k 7 11 0xd5d5823ac29873cd025a1c33fdd28e40ee9c1d562b70ed474ca9b0d23d1d0826a9c0356c5e291cff51d0a9227d901f19a93a266a4e1cd48c6d58b309b89d6a992318381ebb1eab11168677d246847053e3d6b342bf0ca992d761b2cfa9b3e140cc683 (by decide +kernel))
    (s 97 (k 8 11 0x728d5a8178ac36d1d8056c376bd4ebc2cf23362fb296da654b22613516dd30c6fb2a55c95056937ead8615aa507af5767a19f3b5ae02f09b152db09b14a5ae46f1db0415b0d2b3cb57e6c75679a0b786476d8fab62d13872a4549ab91865af352658d06630cf25058d86d9cf2675aeb3669ac9cd704cec7e98be81e4c6b5b0db3ed74bb255db3404e2f49b8008159664e80c6d5a237d01dab951058562a97a918c79f29770da159854e0eaa3fca5622b3afcb (by decide +kernel))
    (s 89 (k 8 12 0x74928971ae0b47f3e7ca7dc998cde53e664fcbb34bf96c735ce64f7265d12a28c49aed96c4ca3fb82a1f37ac1209d2f24ac2ff576310a9f0d074a3cb5a779131afe9e5a5dca19b064c09f656947e36dbe952f140bd8cb9bd7bb56f1e0647824dc6ade3c3a2e7e5d0e920b541f014b9ce446f96b7da8f3e1b8e72f40b781f3f22a66a336c69f31ee93707c36182a5ff9acf8512fb54bc8be1ce6d7cb2e6bb4c325e3df56bba95917c79cd82e634eb37507ce4283dc99b9337a9b77b0ff2d5e59f30ac6b (by decide +kernel))
    (k 8 13 0x1ca3c93ff22348fe1c8d26d522f5fe64bc9b57864b761cc48b345b57b8e468b58b6ac5615a7035cb2deb9316a93fce7ccade3cd0bd48f10156a9da73d1267636bc0999d52ab4e83dc0992dfa4491e8bdc8cce4342f04b0df181e69fbd16d8dabd5bab76969dd0107998c1221ee096ee05f0d06c350e35c0ed2e7b205be591524a3f20bbe3b5e8a3f20cf7abe7e647981331fe5d205990d6e9e045d7205d0c168129217ae4a9e66d6c16cde5b69fe4458f3f5bbd93613428880b41c27c73a4d2a7e9dcc5f23e1c2e9f07a0f06a3 (by decide +kernel)))))))
    (s 114 (s 78 (s 101 (k 8 13 0x43c7c253eed7a51e6ae44a73fdd26ef90137cf0591c14ff7437522e3e2bd6a761b07b1d6691ed4e1eaf9deb21a0f56e9f178cf0b4abb0d4e7478570cb427f8af537761b7bb4a729ea8bd98c06e925b19fe0b92aeb4e8643748292d56f6b7cb6e663c2ec729a05368bb199a9c8cd4cb39a5df6e51c8685ba66f31b17acf7a226a751aa35473b54f6580d05a94d04b1f05897024fd98bca9ecc8c39a8c77ba494c52be951ec96e93d3b9b17bb198dab (by decide +kernel))
    (s 89 (k 8 12 0x2257853af2f969b6cb0182dd3d4f006bf2813c5c5b19f345ac47561a4cec6ea67ff5fab034f94f9e97c375705971d95ae09f05bb326bb6d4c9e9fe4a312643548f9bd6835cfa8f370b98582d0eb983d47a5ea7523ced6d599a8dcb85f48d1e849a978cdff904c176b758576ac36eb61bbb46b8108b5c9f31e7c3618d7d91ffbaf1fb2a333db0d026c3478859ad84810a9b0d02f6b50b4af153bf2d2a78a158d3226137d5c35391a843cfcb0506e7366f327f932e24cb362a8b9bd743 (by decide +kernel))
    (s 97 (k 8 14 0x3c8d61eb3568ab3cd8cf23931b64c2d7099cab26d8a6efddbf91fc5baeb4ad72fdd0a46936c7f2e54eb981a4db2dd63a5da1394a06dbd4ecaed86796d8e9766361c279409b670b95fb8d38533df281326dfa642cd5a518fef979469810b7717b8dbceda6bad88720a04e163e4d9cc9f2a964db59b2b62f6b45bb84c5065ab1fd98ee7a1b6cfe9b3dcec9b70ac5e2f21e3fb056bfd2334f9d8cb7615f97caa3f285f2faa707f2167cc16c1e73234c3247bb3813fca17e5ca46bd9c86a88ad26a9663a18a8f7915905aa41e72362f5091a17095659d6e66479828432d6b8586d01552076dc3619da49a6f8497251b6a6d47fb69a5bd418163993ad3b1933 (by decide +kernel))
    (k 8 12 0x2144f1ef62e6d5e7c8697f57c27cfcbfc86647f7bd3ad5a132c664dab33c27c0bed3e43c91a949198c68b6ea4cf21abc249ba785e09048d33e013863374fa16f988631e68381da583a6efa1825d264fd5ebcb74d246b976ccf11f49c2e9217a13158775817eaf4cca1e5d933f8a78609f1b0c79a0d32eb6a5ff91e598d76fab0fc9c6a502db5af5c8f2cc65dbdda9972327e444fd7cf05cb5da2a61875b4af33f963fb040f82918a85d87920f4b33db56a3 (by decide +kernel)))))
    (s 101 (k 8 12 0x13b54ed7a12e6442608fc3f0ce9ca4840da054f18bf0505267fb35420590d5b17d933e1f6bc186e178b5b83366f60608bbaf9691f23c192b4d1af17ba0f4a3ecddf4761b894e3535cc822f86434182d65b99ad6a7a956105045ed22e666fa24e70953a19cd64ce55ba4efb4dbec569c3a5247d5e3844ffbdea53ace9683cce3e4af0b17b6a85a0cc2e4b31cad30091301a47a1a6d3135bd763 (by decide +kernel))
    (s 97 (k 8 13 0x254245f650e031ce50882b2a06b49a84b2c722b87c8503fb253266305e5c035f8717d65b384a31aec8f364d4632ddcb6e970f3cc285695f24b817d91f3f50249a834cf0d09c65042d8cc7197037c0de3c562378e7c3198de165cb6c946ba122fb2251592b198cc9933a56e61c6ba506da5c84e2f0ce1e4396b77b18d7cb57997e57ee7cc564ad647c331c2d45565a974b4b8b7e040da47dc972c6a12b3cd2feaf516731a25d9b8d5f68a69d7673e743 (by decide +kernel))
    (s 89 (k 8 12 0x7af66c01166a6d4a1ca81a783127cba5ca64cf9baa839b3464d12cd16ed6a70c99a54624e9449347cdebecb0023a99ef56fdea10992a57aac012158d32cd8eccdff59f3e1a0e15abc29d73ae168650b91b57aded4f175a57e9aa71a64f720435a64d478e951ba972db19737ae876953da4ebe0cef0ca0c1aa371faa1dc6ad70e5c166ae7f5e3fcd1cda4daad06eae9a19d345b63bac6b (by decide +kernel))
    (k 8 12 0xf9b5378e7fa470cfe21af45bbc9ba5f7f0d07872dee9e8793b560433a2d61b8b05e16874cca4afb398dabc5a4561c62d6bc7207f57d78349809d2d80d325ba4a5a0f526ba9126a436d8a681d70265923cb24793e9fdd2aad6e6ab67f7a5bac5ed07c3c1c0c1692d7bfc6c76ca4d31d4f54332c569ad9d03533a69a8973e4635f35494b67a512e47437541f0c5449c2f56731e0c5455b3e3305bf96d82a472f94a98a8361b56a3 (by decide +kernel))))))
    (s 89 (s 107 (k 7 10 0x2a5126c6271964a3656a72494d261fe22604f1d1887304917b4d0d1c5efd255bb3032ae824abea4d69a8d26e841ab3f4ba916c350e4cfb37dfc5222fdf65b991382cabb040ba2d499a975b52f9cd176a44e87ea85c1305b0eeb (by decide +kernel))
    (s 115 (k 7 13 0x186b6566c1257a32aec16af0c088b8683f6bc42706795eb201373d83c09b9b0dd844d730427b5aab75fabb1b991369b44d94ad66c06c8d7e1cd645dc6c7b70a2733cd9e10aadc897467b7a7583dd78623d2d95e96bdd0f7409d8db267808f455a8ed616a17ebe089dabd6e37c83713b2d570a5c6a7abc72e11797d2a34a33ece6e3208a3db2d8fc719b (by decide +kernel))
    (k 8 13 0x1cb54d40bfd4968050592ac89a6d7a71d9ed5ead26f17f25b27ba82d2db27c2293f64cf28e46b17566d594d33f937c4a8ba7ee8347f757f4221aa47cf4b2af460925ff1e018bf0d4a71eef6ce882f4bdc9170bec6232cedd11714ec67cb3382ed924e6b039af4ecfb2178536a1136e69b516ad77aecf74c91f36adb259f260d731b17ac1f349a0a34c49a6da212ef5e2536c669aecbf55616d36177d924c6e7eb2159d92edb7327627bf5ec89383d36a9192c356641be1916bb499c447b27d499a132cc3f59f345abcd3ccf08f4683 (by decide +kernel))))
    (s 85 (k 8 13 0x4e5e8c365b29b48814db9b656b5c911a9b0c56b776a62d56157e096b72eb3335019364dba965811e8305bd791773c1691715be32b52e16917618d78b8a632241ac153232274302e123d32993e11664db241954b9825bb19aab947ce131e96a5a39467f4496bd6d34876eb4bf6c444dcbe4c88bc45d86d586509091767a32731a6492996e684f94c603d55af2723c132731d0db26df91a3e2f1c6866378e34a1a5f25ebaa8529733dfcd62d2f130f5b56e92269ac340743b1eae2489cadd3b26e16800d0623 (by decide +kernel))
    (s 95 (k 7 11 0x224a914e00fab606285ad15197ea45d81300e5b496c1f8b5231ea454b2f4ccf9933cb41592d2cb815ab311d8c87a6d90ff9a879250f4a7c5b6498200f0159a6487ec5a16b72ca696fc99c5b9b226e0384ad7849f722183ff833d5349136268b62bd1aa91e620723 (by decide +kernel))
    (s 97 (k 8 13 0x2ae9d73511759cd65366ca7fb7cdd13345b2196ebaada9ccd3e16fd73559cd4a01310b9ca8a1eec66a1ae46b0a68f15d3536e6b9b532f0ad70ac5c7633717595c9be3c813b18536e783da3dc0d4fbf0116399b199c427fbe05db21ef0f488b1b73b565bad16c8eab6a6ca9467a2da123c2d1a168b777dafddc68e13a791d885ac315ad96a7c59560d5e0d2fc09bab90df40b983c346d756dd6c361a7f8999967352829666793262972f0b71b17e8b4fa62fb1913e2d6b (by decide +kernel))
    (k 6 10 0x3e4cf099cd0e727cb553cc7a599fa3f4d8e3237a2d04824c60991f1799ece8cce65a0e07d9d9af5f4b468733f09a69a99685ea85f8a17b9113b5a05d029287ab593e17917c2ec623 (by decide +kernel))))))))))
    (s 63 (s 108 (s 97 (s 115 (s 149 (k 7 11 0x66516f97e3546b5349a27aa6fd479dd7934efbce5641d19a6db02fe5def69716d81faa579013a5ca4e1f3bafd694a94bb9cca460dd8c76c1f72d36c624c1bc9a77c1f21cb4a81775a8d26b57a53e58ec76da6c269d49d452da6d8366b7ab09b63f09ad4d49f2ad771a7dc59e5685c26c7ed454db9baf124bfaaa525fcfed530404ec783 (by decide +kernel))
    (k 7 14 0x259cf9adb9b7fb99b9344bf4a1702cf67ce134bf4be953897faa723374a4f87945d9e66a88409fa478a129d9ffd689fdc9c5e42e01f335b4a54e89290913fb9349ac1a2f664c698289307729496324fad60d82dd7b9c396f4cb924f9d8ef764fb25f4dbfdc8c1da5db074f9d8d5374a34a64ba3f192da5f9f7b3fa4d5197a9093e73ee334b7e64d42110daac4f6e4e36d67cefca324a98e7f72b734f885e8d4b (by decide +kernel)))
    (s 121 (s 79 (k 7 13 0x327b272167b174cc5ef5f307485a8b7eac1772a04f634ec6995bd320dd2b696a977736ce2df9547ca2ddb9ed02d9d6b0a6194bceba7da2f247690cb768b6588e520a365b12fb9482a5675b26e68f6cc332539b739521616b9590cb02c7b5fd6ca15da82df32334a305356643db3a8d4b (by decide +kernel))
    (k 8 13 0xf4f5f9362f496a1d6cf8bfcafd723adb47f3db03eb35a47dfad8991ff26b5536b5a0c1516b06e4926e568981e0418d2fdb290ec9f78a64abf93e0c804c66d2fc468b1836c36085bf5623b9b57810f8e4fd40bf6d3e605db697e34f93136090b11deed299ed3da2ca5fd56c345bf9c76a771a74bfc5a7fa91f30268b586ab716623a593a1e43d62dd69b375626e67363df29a6f867a438bb64fbc54e62cd4643451a4a69f556eb4bfabd391a7f4a375abd6fdc1df59f38bdd8d16c10f749a746ddd6e2852b2ab62e6692e19aa555a17233db2749ac5aa6d94f89c24fa25e9ab194d6d5685dd783 (by decide +kernel)))
    (s 109 (k 6 8 0xcb13cf4252c9f068923972954bb22ad151162a6daf84abb59ca2f8e47834e7f96be468b79055c240fbbf144f91e0f2b (by decide +kernel))
    (s 125 (k 7 11 0x2d602cd94c5ef6f91acda4c5ec79e8d4a170cff17946c1d23f977fbcc699fe2f28d86b0da3d99fcf6a178bd90d36f92d683fce664f3b7c879a17495ac6b4da2dc09cb18d4da7c8bdb2e56c305c1a835210cc907de9e5b8dab91acb7447f97fa2b737ced7f58cd424be10cb583e210993b20c4d36f90d7c5adcda3e68ab3727ac3b3da2fd72fb8bda2a175acab (by decide +kernel))
    (s 127 (k 8 14 0x316cfe4ee4aa461c8de4b1ec7db456b1e7f7935120442e059ec6b9db3b50a76b0d1e16eec625e2d2a81ba88e9f6498cdf99cdba857daa5ae5fa5a21863cfab1a67cc524a357bb91a878cd43feb073fb0543d29a2646c0cabe1928edda1e58d668a60eb36bb217e7f2cbeef77936cf8ff65b936cf8360ecfe42ee7763bb7e93715aa9b3e6e5be560f92509f2a141edcb9a7c12f06e315b63f8db4bbc3b6d06213e4d9e5f62b7936fb26e4b629777954d9f36dad5f6a736c361b67113b6cf9364acf4bb42629656ef633e69ccb988d50b9dcd9fc6ba4d97c23d69f71067b35a34c2773fb65a7c105cd26a1043064a763a583e967ff07aa6f73237514d5273baf07e3 (by decide +kernel))
    (k 8 12 0x66a5e85ff395b2a12e9398e4845fc72416b65fad86334f88bc38bde4b367f7559c82a642739bae9b62efe5dcd449333e6d34870e9395be4f96780a9a36cffc80b3426e3f5b2a27b71837aa84c96c5e9da8b398bdd86c59cedfaf86235bbc117315b5187b8e553220b067c91ee39067c321ae360ec6d9cd3fb9db6fd327d5cd73b7021f4bf60e9084c8c999d67cd86436e6929916f45baa6cc9de6f34bb2e684d73379d52fe96e908b9a563b643576e39c72d48bdc245bf27c48e6bc9b02ead5c4d48ceb3e69cc6b (by decide +kernel)))))))
    (s 89 (s 107 (k 7 12 0x292ea9cf2b4b8cc992db9ecffef34bb027aa9de95c6e4cd6b83268345a7792a73604b44f4e7a48f1e396e38bdba4084921a7ddc783c49d11fe974993a573cf9b8d07e3a54e3035a4dc67507cd35a409b8e9395aa4b7a64ac36783fc812162cd69b335a05c59c5ecb9a6d64d477ef3e49ccbeac3ac8bfc9f7d523c7b8b3618e4f68b04b49a935592349b8372dc7c3 (by decide +kernel))
    (s 109 (k 8 13 0x11f64e69f13f52bddc91e2bc9d0599b30ce940d522c5af8917635a4ccce7b5587c448b3d54e72354645c8d07e93aeb7b24589df28d991f4cf48d022d7036ad131c7aa636e7b7526dd79e771b978b3799f54e9c794935424d62d084b04e502b8dcb21e99ea8f8c769ffe27f64367335e33e69ce47838cc8d2b3ee0d2b1d965f2f5993b3ea951eeda9997d98d2e060b08b3338ef59b9ed16eb4e112f2bd593d47c589cd899ad564e5cb6e285acab (by decide +kernel))
    (s 121 (k 8 14 0x1ed1e0ed1dac4d5b9b72ae126b4e85b499f2d9256e5590f545cd323172dda162bde3aad27f892cd21da8c2fbe70512eab62e476932c5bd93a16bcc158ba7086c6589d2ee12acd1a379469c9bf564f841cdc1160a37fa7f96f4c990de0a1899d64b4cbeacb48eec42ad1dc4ff51f8cd99ad3644d7eee78aecb6e4da5fa73aaed34b49ff879b389a678872a6ab91a8d6bc1caa4d63d328b439adee5864e89991bad93873d4c6d919f336665b87af9511ab5cd70c0a8fb134e72b097eccf6a4bfe237c7034b4cc9d1906cdeb1672349bbb73db03a693791f8c769b7910189fad96ff65e92b622cd166c356683 (by decide +kernel))
    (k 8 12 0x44968116879a2e5ea809b9b4da6465bb32649b1be385f86f8c996daac085cee693355cbf6971f8f15cf739933e6b3536b96f5588779172364f3791e2364f83e4a134e7f98546ac8166459ad73f06c3e1b0da4ad6448bd211863b4cf90ea44092fdd8ee15adf2b7c0fab7c8264717ff1afdfc68135add643d664d36cbfd6913ef47b04cbffebf1d9683ec99046dcff47b7bb3db93b6264991ba483b2dd50f4ac7c1bd623 (by decide +kernel)))))
    (s 121 (s 101 (k 7 11 0x3f3673ca8ebbbe10b9a41bc271255cfee4b5cd82a0bd723c42ed546c334dae5d81df13d5934abebb5d2c2bc3fe512c7bbf0685af391a0b7563c2d1a49f3e178336723786e960b592aec7d9a3cc4a9b63e551b60c9f8c9d8aed562f2a05d3ec763bacfa8f385be7e1ec4cb7703 (by decide +kernel))
    (s 91 (k 8 13 0xdc96ea5be0f985f3923cebc48dc59fd90d2df857cb19facf9926e7692d7aabd8b32de4d4a12d2dfdcd1af55c5ed0b91e4da7f9f77af52dfbaf83e7f5c29f096c9cb7685af3b9a2364e1791edca5f96ee13c3753be2692e1dde33e66ce143f72241ced33991d5ea5da74fb4af126a775648eab84fb897e3d1b077158b24dde84b358b61ae45fa1798b54e9d4be1ac4afee4d54ddd3178f4be1ba7e2daaea6d7ffca0b75a4bf21cc5d8c1317fd204fd7734f9e312c130bf437d6205ed2b9db631242e478b3ff8bdf7bcd848f8bdd8e97465312166ce96f8dac96ed4b19b5bbe692fea877393f1a23f1defd643d1a7ab4bab7717bb1ad6a3 (by decide +kernel))
    (k 8 12 0x27319a6fea60ebb3a96f59a85eab12c7324b77031a773593d5b256b4d70b64ec4e2b248cda0c77d6efa6871393fb950a01f2bc5f567b6431352c66d2e806cbcc8eefa7b44f6e4d9327d2fc72a84a3749d6b0765b697ab17b91b24d9a6d75ab402d6b2d7158660f164844aa6955a5181777d5be5641672b6263b5eb5ad957a3f490d12e1f1be316ed7d7c5fad8e8dac4ecce6fc7eb74fecd1eecb59b75eb569fd63ce0683 (by decide +kernel))))
    (s 137 (s 85 (k 8 13 0x1262f8dba3f83c59034f31bf565a0d96e9eb96ae29f357e960f476b48f8497f87b1b1faa47b077096b1661365b177d2c3e07b9804b6336659806cbae86c1dc1078b34f43f650ed56592583f15da9e56b367660f5afd9f4bf58d262c3397dcd2a739b60df2972d6c570e9645f2aa74bc1d0c4776b742b6a69b61f670fa7412359a8754d0d83f8388d9a5391b8046d96878a19ba7fe46bd9ee2a862a0960d431ae6358887a067b5554d0f0763b25d39ad54c499cdd0cf992c552ec4b (by decide +kernel))
    (k 7 11 0x2d3697e659d73cd6aa6d29a4de4bd6bdc4b5cb5e836ea46967b5cf6bc09a0d73ed493abceeb0cd8e24a71c9f8d6a1f391d5769328da6b48bee59b37cd8fcd6b539189783d3925cf75f57eebceebac9b3fc85f631196dba4269daf19af5fd369fbc69ad76bd13c6b9f34b249168d968f7d3ff3a7d1ed83bf5d96491ee654341f650fa04703 (by decide +kernel)))
    (s 65 (s 101 (k 7 12 0x9582bad3ba8f741b5e847983993d77533d8e62b4b51bafa9242986f5f0979a8d81d2b1ccb2ad55d4d87dcc9eb84d531c882bc19a5f275e0ef92ad07eb078a91bc7618f334991dfe4f7e804e4dbbca98615e0ee77e349257d96498ad46d674b8382a17f9ca2acd274691e6c7c9a9cc8b06158d3 (by decide +kernel))
    (k 8 14 0xf57a71fdb446dcfcb758e7e7eb53963bb2354bb1a683156afc6c265c2b9233a0634e8e436058e95a5fd8e1a68784e0b1f97749b63869d0f86a304a1d26d0e13159ed84870f9233244b81dcf864f5e0c93878ae9a3b64664f595700f3946ddd265c06ae130f8d1bdf8da39937af0e4a5de2886993d6559ed8dae732e035773b4729f3e36474329eb45ef862b2adf27b62b51f66855e7e19e819258bc8d81ba53865b56e4f470993de578d10f42f1ae334cf297b1dccd7a749932ad36b9751a67824798d381a0ecb (by decide +kernel)))
    (k 6 10 0xc5a5c1bfd6a707393bb1c693e68360eb521ecbe5364520f5e18e6cb3cd654e55802b34e05e759c06cc4709b1c9a53 (by decide +kernel)))))))
    (s 90 (s 89 (s 107 (k 7 11 0x1f6c80bd16b93a4b9a0db36a97d1211072aa4db36ba5b90b3d18678feb2385d3dcbc906e5bc4817f4c5ecfbd9fd3a7527693bd9297b25098ad4a22615f0c8b7dafb640573b429017384f82c848f0af86c3 (by decide +kernel))
    (s 109 (k 8 13 0xaf5f94fa140998a4f66cfac4c4e7b509a737499e7216657e973d6f2da2c7acc683f4a1f839e5b5782cc32a799fc488bd93672b74a1c76a966369a5374f16645c8c15bd3b8b206d5f6d83a2d52abff8c115e8af6cff2fb3047ba4932cfed94e591852ccf6c4c93e79254b69a444226d60c44caecfa45d5efd539c72ca93027b9a7fa918d6b1da0551d43acd5ee1cd48c70a9722deb65ac1d221332b41a85eaffebe0f9a73c536f008bd2cab (by decide +kernel))
    (k 8 13 0x2cf1e3b54f25b17f5ae1c8c32e7c8d5be2f257850272322f65864a9c70cd97eae7af774cd0539eb5dad26fb9a3dcb9198d26c8dfaabfcbe62e6972cbd82d7c391ac4f4baf0d6b31d6da4b53b1f8532da3d837ebf1d9f7e8d88b647491dfab3142a6889b96b5d9725fa4b87c49a5c7afc69970cf8d32604cf863ec85e7b640afd18c4c46996222716be1b96d06a925a47c16179a7fd41c485e45a8cd99ed23c2f42c12da6dc5925bada82b26cd9b96d0623 (by decide +kernel))))
    (s 121 (s 101 (k 6 10 0xe584a8948574af6334cc301a14e7ed61cf22c5192d8a059fda16bcc57861cf22dcd62b86a33ccfee38b10b24a9ed72fbdfa53b19b305b39acfef4429250b1645703 (by decide +kernel))
    (s 109 (k 7 12 0x3b55281534816253b4a1c09e299fdea96c5ec4b31a3dc32f4a2d382c819ad5be40676b6bf32a991997ed32756755c6611e625e0dd2e9f1da6c7e8c6265b40f162d60474896491e40cabfcf172d83e00f1d22cfcb3ca96a3 (by decide +kernel))
    (s 85 (k 7 13 0x1d696b1d0912853fb758bd917cae1bb9b39ae6ce60a6c74a759aa2c920366bb3a10d3a9ae49fc49aa5ad8993606a5d6d2abbfe4d2a5adeb8c92fc56812917eea68d273f4b89fe619532d6499cfaa6819672f62715d6da5f9ed13dda8b00f49aa5c56497a2afc743 (by decide +kernel))
    (k 8 12 0x43579240b25bf36497992d32d2394b90258b34d8f304c970f4688d7a2ad07734962f5825f9f3b9aea4bfe1a2b84774fb04d9f0193e18ed1ef0509639a68493391d56d5865ef54c9dc309fe14a7c36c7eeae1a9f717be1be51353845d73c8989ed36b9ed94e48d534fedb2e1a444dc7dbad917bb4a6d9e38f22f6b5ced939b1d62ffc725da16d581355aab556b951ec976ab4bb69345885e58f794977fcbd6d1fc7ba4de192ef86976027c58645bced42e4703 (by decide +kernel)))))
    (s 65 (k 8 13 0x126c9fd48f7af271afd5cb40d2e70d0ea385384b7f317b61b868037c327fad2611773dc369c6c8b0d8e1f51c0d41a447bdc3e64fb3e32ad07658afe607f90bd0b3dae5f43a8dd2ec8d38ad4769b4c9ebcf46911b3c188c553bc57014b664e9de29ab6c91e9cc192bd1574bb35a1df8602a3e6e98bc972bb26c927064a3b47b6436f76a4c93872a267bb414cf7813990ef8689e6bd66bde559e5466b72b074bb31b4ff32152824e0cf9b937495ed58073335e8ab45a65f222730643b0584ab1ee4a059f3f18ed8bc76c822f28f2a324c8d16f158d40f14f9d91534fe92d315521337acab81b67a8d69a44d411661d056270a9389a4426795e0ec77a3 (by decide +kernel))
    (s 137 (s 77 (k 5 8 0x3ad0234dc2cd492040348b35aa109957a31da85f4ed59abada38f087623 (by decide +kernel))
    (s 85 (k 8 15 0x1b9b1b95615659e1b870258d8bc5a5caa2cba69776336765d02237ecf64cf604a5ddcdada59a5da5a733e62ce8e6b4954f46747abcd4bf70af05be97a3351db472fde2d6269a2cf4b41f6786d9c974b65a042fdd8ef27b57ab2456bd60dd5f6bdd2c7f7534a83b6106306d49bd61b409d2ecf6d5ff92fc5cc76c56a9166967ce8e3b786e0e2e747118edd3dd2e5b3da5c2aa5fd9eabd268ee72ee9a5f9f0b997eed459a5d0d0623b1dba7b87d0f14793db83d1c0d75acb86eb6d53a88d79ebee0f75a0470d13697ebcc598aa90be69a5df5ee3b70b2fdeed021f3d28ceab15e976b19b3a1a53 (by decide +kernel))
    (k 7 13 0x91b690265b4cb31f271ee90fdcb6ca2d1536645b6a2d39e6b76b24b4d4e7234a65963e4fb50b56900f1cb0278359aa5e5b1f09519e9ed9c08de86c1d0fc8dc769f37e7eb49feab74a8293ecf6549a7321dda487f57a65e9f98132ac9692d266e792ddad7bda4476a54bbf3c1aa5d0253366ab496092b9b3a3da9b74af47220aec623 (by decide +kernel))))
    (s 49 (k 7 11 0x81b67a1c92e1f6059f52e68cdd4b317d8327ca158d321ac4463077a8cb850d3e1d0dd4542bd459faedf8321ac4a39ad6fdd985216bcc557bb15551c26a951d0bf5a1830485f633662341bb467f3db25b445f14d8edb26592b696bc1966c947a3 (by decide +kernel))
    (k 8 12 0x1e432a595e29c1965c9af0264a4a6dcc80988d321969bc7b2649b237a7c71ac44ed35aa799fd6b6beefab7d1e2ac1393f1af4703f515c43539f0c5b77fc5a0cb1c5fb3208e8e1b44e5ff419ae0b2804a23d1a8edfb0b27c190d60e8b2ef56e6276bd5acabb49d75bdaf0269960ef1eb7a8d91f1c6b64fa48f3a6b7da50bf91569b4894bb06f9a74c13231af4703f4ea997621b7c1c0118259348b21bc69bf3 (by decide +kernel)))))))
    (s 96 (s 89 (s 107 (k 6 9 0x1a36c42b97dcb0cd9fd5cb21beb178f9a731da3b786c3226c34f94adce1b0d820bf8e45f172a55c29a69374e6c3600b1860364a92d459da71255f80ade0859a7345a640e5a9b17874c5be57a3 (by decide +kernel))
    (s 109 (k 7 10 0x266810c1ad221db034b7a42d15e2ad5ae0f69ae73660b9f852d6e2a6f942d537a95bd069b3c6e759bc372f060b05e315cee7ad63b4d9c8d5622d5ae06d5f6476e5f4b07a7369be7719968e529fdb6cfe67b45a9df298980fd6dcd32f93361aa149d291f1931b133676926f0305ea0f34fe2b9dcb064f89b059335acab (by decide +kernel))
    (k 8 15 0x18b7598f27baf159d16e0dc6eb4be5b96c95127cd5e46e0f1b70ab6cfa62f41dc6a73db836aecba5ab7987538995100cf6b5f5b9e96dcd93febe190f78eb7a9657a2dc5ad5fc22daac59c281143168b4d9d8ed4db81fcb6a6ce1b96cd3c792c06825a8159a407b973d79da82f072d6bc5b39f89a4ccd9b8f07690c8b089de489cb4af9d838d46d598c14f6b9601a12679614d370a6ccc7aa0759bc7b0073618dcb7ea493664595623 (by decide +kernel))))
    (s 97 (s 83 (s 115 (s 101 (k 6 8 0x2e69f06861d0a0cd25ddeeeebb41876d5e857bbdcf579c568d3c7da53cccadaac924fb89bb7b702773fb0fe8511fd0aebf4ac28374b3fb2969973 (by decide +kernel))
    (k 8 12 0x1e6946bf8c4fa35c4fafcf19e6e7e794a0d3308aa7c76946d29e30264b7bf9cc4b7d315a33c58a31d574bb25b4a55e2f6a5898bd48c7735496bdf4d2ee736c5e351e2d33c588b5532339b8bc66c5ec09b2d1a5efc63ef916176dd5c4e6eabb9aa4c59cda8cc98ad549de97c661a6f3466cfed4b19aa952cb339af713edb6984a7e33e68977e7325326896eb4fba16d147e94871bef268964bb19b3ff35acb50af7643b254668d67c6854a5dd5661d4e42a4d0ff5a9c3e6a369aa98d313332dce2d15258e3e064ef4676bb61a5d959987706a934e136c09973 (by decide +kernel)))
    (s 119 (k 8 14 0x216cf0afd1ca026d9162831ecde3c2ed6d493e14c973786e4c9b5355a45ccbd5f03c625835934fb06a7e1474926fd64d370bc5b73a3d90dabcd6c0d16b7139c319a614793fe1a5baa857e604f78a5c33f9821d9565bdb5fc2990b7ea90bc5bf518d361a5bdaa5181345adc50635ac37a942ddc7044f19a94cb728d922bf1ae0a6325aa3324bb42c4f7db518643043b0db2786546d36f2ac466dcc09c5eef7be369739385a679b29c3bc3f62bd1aea3e196d15fe4fc6b87f7b6b937e74a04cc99660e2bd752652eeabdc89ed76d5e43bb9a04cc66fb (by decide +kernel))
    (k 8 12 0x16f50bc4d49ad5ce84b84ab1b9b0c56b3295869cd92ddf73c445d399ad9bd8ec37cb72db0de3dc6ebc972cc971ae6ab64b7397dba9d775d63ed725857736af4492ec869f009a8c501b4ff1a496e09f749a5f817f1e9fae522c0ae23c51a00d93c477bbc53ee04aa72694f15d6ab74b7ea4feac46d165b4dff54a5a248fb7349f75589ecb29489a9472d89c57ac5c9f272ab2cd5ea321d9560342b828285702634c15cb24de1024bfae2f663 (by decide +kernel))))
    (s 91 (k 7 10 0xcc88f76f1ad66a92736df55c29b7da6ed625a295cdb09e035c196c26f082d0b3511f8df540a90a825edfe92debf06bf54e11246996eab3533f81ad32c54c4b82d53793d24b1296084db7ea93cc8773027bb2cb7b93acffac4bc5044ff93acbcce5f89d9ae4ecb30a5d5655e65886ad4cfaad56a1625c77594d0626a993854cb7adc4c96fdb955b0d42f57ca4f4ce8e8096a4eeb (by decide +kernel))
    (s 79 (s 119 (k 8 14 0x34d23efd733468b58cde3d97de4b84692e11e64c4247bfbe56b1312d56882de99e67b7cad75589ef33a04e0f0c5ce4a5fee68f667b85a61dea3aeb3c461f266d733586c0ccf799e3d95cd2dda644b23dfd6cafdfc6a32069913ec6c0df837b6513d5688aac8f72b5467b626334c7264f82fbf8fa1f9b4de281c6d5155ad699e4f1ec9f98945ef2776bd45ac5e2f1ad5bed76fcc8697047e354f2cc1ea9c663bbdc8d83d53f046e6c6bf3e499ec1446a4c14ab82e32cdafc429361aa27362bbb3e967faaa939b2c026643b (by decide +kernel))
    (k 7 12 0x372caeb4926396d46f1ee381857b911029ff0b5992e1406b8e06d901ae312feb9595faf728c0d89a966369b25b7f8b9a67bb1afdd1a8dc04bccc0d86c1ccf7298572dae4112c4f6ea5df6e39d0647bfaf72254b9132291a7d124cf56484793b627935cbecb69385c9717bb2e46caad767da7d2aa5b136526266554b71aa6d12c5e47a3 (by decide +kernel)))
    (s 85 (k 8 14 0xeae79da5dfe9cbfc3a4b80aec6ddebdf90eb1a77b52c76d37852fda909e39d70b09e39d6d41bdc5ed06dde8445d05698cd30c5d48a9beb858bd9d6eb39fbded8efa8bca9ba488626d4fc3d30692592cc04d06a918e0633487a04e36b10c755ad715a0d9cf82c5f9cb25df16e8360be4966a552c5f65349fe59d522edd2977db905acd29a4fb521b311d88ecfb39f25a5c62f168edc2a5fa5311b4d706b4b860876d345b96ee2bb530fa90b7b4b89f6a5d560af7aa41b7786d97f9e5a9f816659b12ed70aaf6e32b11d655f72d49cfb138eebac46ee745dd49a1743 (by decide +kernel))
    (k 8 14 0x112dc61aa9b44c8dcbf63586c5ee113f27ab34efb1d96e37dbd38da9dec68b3b1adc32ccf715baa70bbc51bffe6a8d24c4fbda12cd69bfdb985aa89f2734d74a9b1acd46954b3b6fd7ee4fb2dd9676ab02456c362f81e8db3ec1164b9d5f431da8b54875b9669a4c16e9cc6b25a5919a8ccc4cd3262bd663f7166d70cb7799160132dadde0715e16ea9dc6fb1b493bc882c82ed538446e7158a476d2fcc91596fc76c5e04e86a9b5ad7274c5b05b0d81a3699485dc97f546b5a6f061b4dd3b4dd3deec63eeb0ac9d183364bb323dc56d35a69337650c4b64d0d3ed00d3accb6f926f0b4abee4eb8669b85a2ca1c1723b5f2e235a35a6409b7d974ebf5adce2b61a05c76d5743c2d0b (by decide +kernel))))))
    (s 121 (s 77 (k 7 11 0x462fedb8a07dde6265588d6271e1459158282e97635cbf637afa292cabb188d56b916d26e9c51a9c54d9ad72eebf5a9c55a5d8db2a6c0f8cb85e71b5382cd47236c0274452d7c3412b5c2b802717b91b570aa634bd351a57b8fef19be3e989dff4bf373ce6971f58ef74356b58cdb2a3c6b5cff5e9683 (by decide +kernel))
    (s 85 (k 8 14 0x2267f5ae97e785bbe36c1723c5abd6b59a279b344cffe2f5ab169645f6566896193658dcb74946b68b33630e175a7d9e7c6b57dd82ba939b09f739bb4daaf3767cd73cd341f2330d9e5cfe75eff35cf0488b3918ef67ff179163c56b5aa6c32e7a4df3a969cdabd5a222fc56abdc06ddfe34b7417231c97e3c98654d55ad605c2795e65bd2dec56b58b33cc9f7289919b26b1cc6d8ae404f5cf5acd9e371e8c76b1d787962e6cc465962ea9b1673f69163132fd96f6c77083fd6ee4db7ca5dbbaeb6d8e627adf18b391f0dbbfc6db1d9e5899e40ff1af3b9a4ff621b3c560e9f05fb30ee2a73aad526df30ed2ec76ce6f545ba73b1ad743 (by decide +kernel))
    (k 8 15 0x8d3ea3de754d22d6aa645b23aac06d2e7bd73234bb4adf9991b57136d2b5c655be2ad6d196e4755e0c76adf8333a507a2e5c8cab04bdfe18927d069ba01ae7e2dd6bcd16dde6cd32a986865d89e0d53b926c5783832dc8f0649d32d2745a6cec67b6ceb9825eea9be1be5a5d922e65a7364ffbeecbe16ea9b25a2dc9990dd3c989ce46d5896ab62d516f9d838ed3449c54d98748b9274cb38e4769262de5b49bb1eeb35a5b499c8ec6d58133da57ae5721469b2db549494dd66cec623 (by decide +kernel))))
    (s 65 (s 101 (k 6 11 0x12e5bb25c638d036a33a18cd63c56ab14344629dab05d0b9a4b24a9a91474342d73c78ed3ac2a39ab96ccb2aee7ba7557ae57a8dd251c5703 (by decide +kernel))
    (s 125 (k 7 12 0x7b5132fb2a5d53132474b4c8e4c87b836c77e3c3d26062ba6c77232af4fb924fdeb44e6e5b72a4e0c380359edda6ce2d1708d27372f15ce294e775b4db1f9ad72e43fb1c8c327eb4b33b3c6a3748264e64cc6827ebf19573b676bd30504a97538b13923d2c6a0683 (by decide +kernel))
    (s 109 (k 8 14 0x35b5a87c57092ed4fa4e89967b5a6aa62648deb04e50d78384c3a7954d9a6cc3a7dcc9a5c314e099b56e974c548cab91b0345a37a124bf2e613488a6a731ac768a5537d901a4cd169177346fa4cdc64362b91b56e98a1bd272ac7267ac7f0a771be97703b9d92539094d71e53d68e51735cc10b754c6b74f462899c8dab3cb50d57b8b374cd193b097e8345b9b189ad3519abd4549cab14a77ca14d5fc52fce133dc57037271b516a6b47c925c1335252d6254dd8ed73042dd5322d91b56034cff4b7071b5387cd4649dcf550cd4b7e6a4c23fad355bd45bddac9376b19b919566921f9a4cf58ee07e3 (by decide +kernel))
    (k 7 10 0x9a5fa3046b97c86917c3752ee88d7326ea5dd53f63bf1a7783791ab350b21d977e1be5786c41b7fba8199a5d9f8e8688d732f63b7274c7a532e5f9d9f0ef27dfc78aeb947cdab8ac1566a8d72da0d26bd73c8b3938d703 (by decide +kernel)))))
    (s 137 (s 77 (k 6 9 0xcac348ad2e5b21ee9e0a43a8fe45d968359a69d2d66acdbdf8aecb3a54e7adecac4d19bf32cc9daf45a39a2c589c72c877a3 (by decide +kernel))
    (s 101 (k 6 10 0x41a55cc6d8fe9703149b55aaf769ac436683b9a5ff1da59f065cd36e4fbb3d96745419973a388ecd4abaa78f61927330477b0a1b9632c96a9c168fc59b32add4d3e0b746ce8f63 (by decide +kernel))
    (s 85 (s 49 (k 7 10 0x51b4b47b451965b5f735d9a7b96700941b21c72db69ad348b72cc341bad025d4e7fd2c5fab1e69bdc850b79cfde5d84bf2ccc5af3acb94e7d8b16d56f3697f6336743b4bb019271db4ffa2357612fcb3316bcc57aa45eed358b367a3 (by decide +kernel))
    (k 8 14 0x24b854ce68aef244e5bb264ef2e72296d825cb30d066b4cbcb6ecf13b341ba7f16545033bcead30e8dcf8a5e8f73637327360b3babc977249ad3a65ea5c2bc7662cd06e0d52eebdcdcdb19b39cd8edabd6f361566b5920429bdc812f019f0d2ae5366a5b6566f16ecd8ba198da7f926736497165b5f69b9ac330eba6977a59a429cb7b98dae9a5d9667669645a0ee69b735b4bf020b33da7ded6c1e6c2ddda4b3a29f4ee65906b962ce325482f7360d9d2ee736e92ef8b6cf61b697e1b4f99ad2ee04cbf65bd7258d56995a579e96c5f66af46da5fbd6042ae8623b (by decide +kernel)))
    (k 7 11 0x35ae7da5f996749739e94d133e0f6e2a679a7c83e4659d72c72dcbbe416756f45a6cdce04e5a5389b0527dc9ad919b1cee5813c19a906352ad96f6d539a590d3aa1c8da69b3b49b0b7ba79976b6d68e0ced2a5c8df9c30a3a7d032d89be49f7995a1619e3b6469cc87647d35aae18bc87679a3e07e604cab (by decide +kernel)))))
    (s 49 (k 7 11 0x86d8e639b0368d02ba3a019aea145dc6690d723b38ad569b2c74341c304d8ffb28c23c2b43f8d21c43dada59b61bb1abb2e17242464ed7c365f8d35ab58d783f585ab84e0b2d47a38da554bc28e4415faa12f359b4753a15836623 (by decide +kernel))
    (k 8 14 0xc9d1b3b4688b41c23409751ad076586d72c8745a35f650f65faa77e14759a9dde90741a8c32a78662b3e1e6469f14b9195ef364f67ae6442e4b5a96b91af06792ce0ed2d5813454869c09cc96cb15e91271ab518299fe5f28d85af5ae2f01381e8dd4c9560ea189aabe4afaad56062bb852ee54a763daa9c86b128fa0ab32cd3178a95317d1c0d39ca933119ad45ae56fb5bed569a699f75b91a9172efb4da2cb339b91e0c332753c336bd627159563925b4b56b58501314e8db491683b25c810ca41376bdb8992ccd45434e5e8e06ab99c282a19b2c0ae88188df9a33 (by decide +kernel))))))))
    (s 84 (s 120 (s 141 (k 8 16 0x1a44e2b031a2abedc0e41a28d2992e8806a4a054711da5147e355148178ba7c1aab57c936fb14971ca82312cf6c8c3c3099387c6236c45e81b56632cc9f14d982e06acce7b70e23f4f0bbd698bfdab3772dcc1e23d2c2becc0e182d3f03d19341da4c917fc5c1e8e76825068b489a383fd41265d07a246ab07b13ada0f9a682367831ac864a67d16b75006b553a44db8b08f00bb70a1ca7d9522c5db7454298d686664a67d13b555c6359932669922fa046d9b21cb706b61fa436b1723a9c6f517783a0e8603 (by decide +kernel))
    (s 153 (s 132 (k 6 10 0x5a87704e168d34dfcd4074e6b1db440dc386aa535c8ed4946bcbe4a0a64a408f654ae6bc4f5e430b3af57130adb0fad315a4cc7689d2b45c2d9366aaaa5e2c31da07ac9b311913 (by decide +kernel))
    (s 78 (k 6 9 0x154cf35538162b071033d3af0799a616bd192d1230a36aed41287d12321a38409933cacdd188fd586ca628603 (by decide +kernel))
    (s 60 (k 8 17 0x2140baf6c90c17ae550725c9657adb2439201b17a334d20c4b7aa75d7b64868bd72a836cc97cbc00baf6c90d17ae55072581be5e005d7b6486f52a83448925e36cdb64354956b978b0e944684e32c9febdb24345eb464bc4c4932c0d0745b6cb6d64c59b5552e4b1066aa6484a206a4d53d7b2987adb2438c9110724a9657adb2439201b348312df29dfd782f5da90e48124441d16f1023bd9375ed921a261ebd53aa241c91b6d95efd5eadb243d541c9576ea36cb01fb828972a636c8ac164375a0039fd8ac1c1518a90cd406f9acc100c46e5b (by decide +kernel))
    (k 8 14 0x1ce080f980237eeca25caea9924614631490d721083657242e29c095e8c862b629b314d997c60d3664c41e469860d0c068aed72c152f1619a686ea00460d926483960a978b0ecba55431511d16e554293962c305014301b37ca9d62336dca92e8d5486ea03c49d08c99e2452e5aa9852f1118280a182b0ebb6aa60844d3201e922b968ba730a5c281d878d0df2c207800239fd99ee16a0cb5e04cce2b033533a8c13c74390d969832e0d0d800c199a24426bf06dd840a532cd4c00c46e5b (by decide +kernel)))))
    (s 165 (s 132 (k 7 11 0xeb61925a729d3984ae19bd14eb22df6e17599215529ac89d6644df390e65370993609c23af330484c444cdb789b3951b205b291c01841e26ced902ca9aa6741d5ec10ef67022a3291c05a98d075dba2de2653452364d0b87825286814ceb949132676a8b6819e46035299370ad3a80c898b3 (by decide +kernel))
    (s 78 (s 159 (k 5 10 0x3289fe032634708f347a2f0d19310c2b220c50c06ea0770aa37a0918a8d41643 (by decide +kernel))
    (s 168 (k 5 7 0x66b28966be3355e2d18d76d060fb488a5d008c068aa8d20918a8d41643 (by decide +kernel))
    (k 8 16 0x89f0393180151a9390d544ff1098f928006d982151a9190edf78a393180064e446cb8c878a639280068b549849c878a39318014a093c110cb760ba7b072a1aa2336d84ef14c00759390f14c2aa021f248200196eed34354466db7da447134dcc3f689f03931f25000c193c110c4b6aa27f830eb58a4e4345ea9ca0c063dbc9d92d1aef9d3896cbe315018a743a4420c86436849f568979da682d663c6db8dc4a5f45d5af006b5ebb4c9a5a95091993658769b5cde7af0391364d6dd5e1938d1504d684f14c331554b7204050db2c3c4aacd7cbca41b226c984799b (by decide +kernel))))
    (s 159 (k 8 13 0x154409e9965d190d3688614007ebe3474b15cb1140c6aa27b2f8de6ce74643351003d5d54bc3998d544ff0601d08068860342849d2238c06aa27f830737a928871941c093a447180f036aa27f830881790c4800689d0708751b2668965f18ae821ce4882006a4c17ceaa258ae821de4d3e65d80801e38ab598f15544b5521ba80cc576d113fc227443308a044003b4da1318da2986501a2986501deed134a430c98d940781b01b4bd5c66452b75a135e66f15b27443313901d46d13e15486ca03315db05174b32eab5cb118b0d48132390860a55db426aa27b2f8c81a80d49b73 (by decide +kernel))
    (k 7 12 0x45b2cc72d554bc586080a184d402305554b72c5860a0286135008cdb78914b9613446aa4752c101438593111875db44aa882180442a878d49aa89fe057410d968a88c88033593803193354f5ed921a2f5c9028354bd3648724d92380308312dea833af05eb9240ab4bb4110ebb78811dec9baf6c90c15cef5b664bd5419b6d97409e8f8db2435c80d49b73 (by decide +kernel)))))
    (s 45 (s 132 (k 6 8 0x79a95d544ba5f18e40873c3254198c46877e13ffc532077e1d58e4ce9911a0c067b593e0c9682291ce69499e10a91705d2a1c868735222643 (by decide +kernel))
    (s 78 (k 6 10 0x4b5544b8cb578f556f21aa5236bcc6f92fd0782093343eedaa52d1c8c878ba70cd97c326e1333155bde8d91acc98cd15626d98afaec08d94c50d36dd1118603 (by decide +kernel))
    (s 114 (k 6 10 0x96b28966a27f18a90e72d365f197e183c221a44d33c04603a5c3a2d93b56e72501c30295212a646ad0663 (by decide +kernel))
    (s 159 (k 8 13 0x18a4a25aad970c51a333614317808c0709d390f16d729ecb439f54070d3283c502cc6aa27b2f8d96d746436501965ce2366f4198e8becbe75512e19bc72e3024063656140076a0b93d043aede289066018fd304430084f14944b54c021bad001a9318d84d02406ae32c9500900201c781b2cd2953024008071d5ee334a54d00201c793b44ca98eb30790c062894a98ed486033378a252a63b52180c9da132513db2435c80d49e2894a98db3044375a003aedb73 (by decide +kernel))
    (k 7 12 0x312167a2973350ad0e3c65931aa89eaa436501b2f8e54d6466304d9fa0d42b438f1964c745b1ed86d13b950856182414baeda255486ca03842b438f1a935513d57c6d36420019094e2d5ffd2ccdc663267c963d95ebb521c9626106599495302700a0e8b7c96530f5c92075b0443aeda251f1b64860149b73 (by decide +kernel))))))
    (s 189 (s 9 (s 132 (k 8 14 0x3133964df2501d779227c990d921bd3664b049110625bc4d9ca8052921c30506e5b866f153ae73d444f92c9bb4d00e66dbb53591d652993789131676a1ddd64a8a462a75db764889e26dbe1464d933d59cb26eb275da91354da90e449024888312de26ce54024592e1e26106e5baca51dfaa44c56cd326f5528399b6e9489290e62b59364ced412c5895a723450044f130c9b16751bd4877159aef21c91a2d6e4075e275689584c9b159bf10e644ebb7c991598221bd3664b0491106a97a91240a43403db9550021aca14164372d8acde1c04857c23aeb2c9bc4b14de44cdb76b84d992e8854ef64c14c99b13 (by decide +kernel))
    (s 78 (k 5 9 0x1f3a713d95abc70bed8198e54086466506cb0f968297402301b664766c0d41643 (by decide +kernel))
    (s 60 (s 114 (k 7 13 0xc52000b205d7bd4962837da4421a2bd496aa0e97abccdba64b141bed2210f1b78a419406a4eaf729c5061360f21ca7141b659310e5281b304431edca7141bed2187ee538a0e137188b10c6f799b74c962836583c86a97a92c506d964c4318dca7141c2c1e430fdba64b14184d83c8637bc6de2903501a936278b2a6365ea400385324e6e376a0cc875db (by decide +kernel))
    (k 8 13 0x1b2477a92d5418af57c97a926c9d10c141b136c91dea48d506d4dd324d921b644e8374c9202157b74b6487246ad911a0da9896d164903d7508d2e2aa57d58db94b6486f40344e83e4c95290de80689d078db627c920f5248a0106d4cdb689f041b2035513d57c641b2036a689f0400313526aa27aaf8e54c6d9ea654180db243aedaa7af05eb92c506d96cc164374c96283a583c8625ba9b0b77b23eaa0dea4a95937566dbe482f5c92055a5da08875db5513d57c641720352751b (by decide +kernel)))
    (k 6 9 0xca27f814c2a0c8699661909bb065b43c5152edb508c060ab782c8c724de80801bad2cc69a0663 (by decide +kernel)))))
    (s 132 (k 8 13 0xe4c956e7a0506e9ea926ca0c7b7c97db22b76f5240a0dcb7537940bab927ac5066dbb5b6fe10a853a2922662a476501f830e5fac8573bd93111c6c28539aecba140e66dbb6ee14951625931d0532673fba9b4ac9839d5bd490283a9afb439d5bd49201ed83672a010adc2d5ba4b86ca6741b96c5691f849477ce439b26d52266dba5224a4398ad64d933a8d88d54c8add82f5b6418d90e7d5b664b450061075db (by decide +kernel))
    (s 60 (s 114 (k 6 11 0x18a40d406e992c506d964c43457ad541c952f5799bc2e91fa917ae4b933483c6de2905c80d49d5ef1654c7e9ea40032cc1e43aed8a91d9407aa6344f820ca035273fb (by decide +kernel))
    (k 8 14 0x458502eac52f5eaa0e49d2d921c96aa0c4b75348e1b66906d992e72f5d2b26eacdb739adc82f2f5c975576d124be36c90d72035262b24f5d5aa879215eae5281eba8db719ebc8493d6aa0c4b78dbc5200149a2f53d209254b6486f524804b75350493d751b6c97ce400293a8db648e0a0e49e91649b2446106f425be4b64872a610724f46dbc520d901a936a6abe79531f25000db243aede1ed57ce25aa74439501f2668c68920ca035273fb (by decide +kernel)))
    (k 6 10 0x22654c7e96201a83018a98553ac940e141cc864df14d44b0c90d769909bb0a02006a4d944f1510435da6426ec280e44603ac910401fc62b07ebc72030a0491e6b1cf8cc6e5b (by decide +kernel)))))
    (k 8 15 0x392d921bd4a9841c902f9d944b20cb0701a9345927a41d48b24f5aa838cf5781be4907a06020e49a9a2f5493d204264be720ca0352757b6580a3ce9910258ac1cc6ebd48006d921d76d12aa4321a0369b37912c6c0523ae52f4e3f1eaa1dc4aa9663a2db2d9eebc303a6597464345a234eca15f8d1400a05e3c331ccd19de7120da210e597211a321a651d1f04cf0666cb4c9937614154460385af00e7c787aa83318c6e668cef389364560b21864b30331ba88a0036e73fb25a241b7810d76b01167b65332fb326cbc30182b649bb01003051143f1c334cb4061488178cc6e5b (by decide +kernel)))))))
    (s 126 (s 141 (k 8 14 0x994388d02a34fb315a1d5ab53c01ce05388edf257e880fcfc7d9748f72bec4a707e711c254fb91af3e0f4694dd21547f1ee54e0278c84d70fb568e0f4625aa54e04e1a27d3ecb3e3f4b14940dafc9b240abdcd8c5e0d46e941d066344e1ec223592d80264ae1f2fc04eacc6a662f6396e0d68301a21781c43a64bb26c22dd69ed80c5b8d063b652e1798ac0cb324735c66ccc78ae75eee947066cf46eb4df0ed806c3a74b589cec35a9867b74117058d643 (by decide +kernel))
    (s 165 (s 132 (k 6 10 0x13b46f63b2bf746f2912c541bf8c567fe0370dda8e5c362a75aa881e645e4d03f9e75159e7475ea903f84fec83650663 (by decide +kernel))
    (s 159 (k 7 11 0x21b01479d9740962a35a086f92c91351e940e1b600b1580e7204e073838680c78a4aa04b14e8219e7cf10796180e3281c703199ec17d447e765d025824868c519ea0b244c0739024103489c370636e6aa27fa89fc6aa80862970fc0d26fe4e30cd8f3e2b01f67ea2f0e56b318b3 (by decide +kernel))
    (k 7 13 0x2068112901479d95974625a646b410cf3e7886003e48138e080c6085664cb68920610b44f205f2501082d478f9f8c66c89b2890070fd25c71465b731cd262f3c88da8699747d5a25eb5592d97ce880cc20c72f941a3078d643052a1389fea27f1864c6f91a21a2d70cc293158315d590050603b1d8b3 (by decide +kernel))))
    (s 153 (s 78 (k 6 9 0x46bb26783a84182b7b5fa315952a7e60a25aac1cc62304b843e821d258e239409ba882fdca04fab4676c56a4c5243050603 (by decide +kernel))
    (s 132 (k 6 14 0x293a1af95516b00060aad83e000ec7689316a03ccd82000988f5f860944b62e7f629614a3c22c86ab47f32113cbab7a5592c14980996da299305366ca55be60683 (by decide +kernel))
    (s 114 (k 6 9 0x94403140314881c88addb17e91c8862faba513bd725888c700d6438523ca68a0621d3c14683 (by decide +kernel))
    (s 60 (k 7 12 0x20698074b32f8a978e870f98f2c7242069d334ce582d78d00619e654018c14c888e1b11820e9193054bc5c3e63cb3c986bc68030c16a2069914e9b967999a2401c3729406311d8edd4471289df9b28960921e64a9cee1a2806796bfefc1178c73fb01a0b1c690b759c9d3082d540b51c0d7065e319ff281b41b2272db (by decide +kernel))
    (k 7 11 0x23d5581b8711bf36512c13697190e068a5c71403fc92b172480c64b2afb5863485f25c3f45e65cee18cb6501697390c89bac0dd10583079130251cb6e12640ba59e469cb054b151570d98f2c528a0361c0d22d115c992406311b2bf71215d0434629800cb3d7b33c8c73fb068f5542c9482240644f11164659281157ab20f57941a8e5b667b (by decide +kernel))))))
    (s 45 (k 7 11 0x79a95dd287538282b57a315d0f90ac47e369a17f0138e7068c4b2510e9f3a32565a0c368d6834d9a32196781e54f4cb8fa809e6654cf7996e6193cc0c59c8d6e1e45997ef333ffe516604d49baf28d38c870b3b6cf70da64c8e34180fd241894f1cb1e39c043718e58a06f535f25f0e574f1cad781888b297103fad0663 (by decide +kernel))
    (s 177 (k 8 14 0x116a1ecf94af73609dc894f55eb0faaf457a0c968564b74679d3d80a854508ec72802ad3a34a6a3557e40fc78b87b3c6f45ad7c0d43c8983d1a6552f464c280a3b4ab91b83526aa54c97412857c311896994386d1ac422d23c76b9ee3d190cb317d2d71a6700d386d5409ba8ad8acf25fb02757992fc043c93710c0cf6ab44306e6835c35262b26e79118a5c330c59a93f5a4931c6c08739e3e0db2dc3f836cf71a0c06ca0155c35780f20b3fba202a3f9e54be1d5a2d7967875604d941447e637456ef26b87f4756d5e062f92273da0452c73c392e524453fd49bb938c860348fed47b44e190279345bc0feb451db03d2d0663 (by decide +kernel))
    (k 8 13 0x22417440d0ad023f1ba9110f9241000cb279eae164b20cb66906636580fdc4779c4955cff922c8659f2738ab86fd31580cb2a920e3e080c72afdc4779c481243a4b868a6003f5a24546db48998db9cfed56e1e89150b81ae0cb65015b6d56b219136ca26782c0946895551e315851af410cf204ea2080060351489f24084146630fd80d4281a012f3a61078128e06b832cd38b83202a03226dce5b60be7251bf1506434cfa7ab1490d000c14431f25cb8086237c20cc6e5b (by decide +kernel)))))))
    (s 141 (k 8 12 0x870f4b276a0218ff3e743fa47bc833a06ae060b5f19a1e2a0d467b52b9af8c26896236cdfedaa4c5edd600518b20269945b670ac76fa98b18134ce2548c7890a056c5f5669c069c0630a95a1a276f09ad5e1e00d723c5a3c1d0603e5b2107b446caa9c0f33fe951edab71a758331c668fe67b1607019b5782bd2f062bd683c6142929c2e00a3261cc5726e05e54418d643 (by decide +kernel))
    (s 153 (k 7 10 0x870f0b5065af02663f499c6866d2fd66741c0c5684af2d1dcb5c3c30740c6a34436da7c8bb8563342fe1a0c54668565dc66ee707c31ac87e94187facbec570b0257836d7b17a9644c520b431571a3ced69773ae5f057e5caf51e6b3e75d78136c8b1448d018c066a6795e697ce0df9de7cb009609b3f0e8086135851da6c5603e503e0c5b073ac8b197de22dec206acc623 (by decide +kernel))
    (s 45 (k 8 12 0x4c89d2bfe64f871becf25118966aa7054159a188fc67932f592208f19e54bc841c36cb667f659eac56e10844857226a4ecb01aa4cbf9c40562fa9731af16ab2c86cb7c42d5a25af84078094863cc069d1085abc4811350b3c480f352f11eec79002fd3221c1ba612a246d5ddf65f35e4370643719a6401f070c944e04c513b2d2274f8cc990f1486ce6af3d7fae8b0a51b434859c0d0663 (by decide +kernel))
    (s 177 (k 8 12 0x7b44e95e1c38df6792a972a12f0c4625829a5ea54ca8623f192bd17743ca9771ac410d5317b28d2a6445664e93073be92c31a658ae732fb13e58565ceb2ab4669330ae44c944765b644264699697ed894992c8d070c06836c606ac9b21000f2681d8f1cc8d46f6459a0e06ca19b003c4866c5172a85b5604f26f65afc9a0362e15c48d47ca07ecbd2d357f9718321a0441a6c118ed81a0c8663 (by decide +kernel))
    (s 189 (k 8 15 0x214682713c5626a1cb9d90821f267f45e65c3265a807765b47a2cc9968565cdb24dd808b2e154c89fdca5fb5262921a0e180eb24403889c9108818a8d05e43f1a2993c001583811e9cedd2e4f821b2810cb72af4fd22b031ddd178864328321913150015da87072e30491d880ba5bc35198d324a65f80d04627cab8d3506623f1b2fafaf0d0643455f2b5f0c6b21b29a65a25c89bbdb658b65a20bf604f4910445e14a92fd65f560be791246290a2186df3c2f4180e148f33482f70023f5afea2cd6042cd0a078b501385c9f90ee8a05d6ef828cc613b (by decide +kernel))
    (k 7 13 0x968cd2ae2712fb217aa46be3d908218a7933fa2b32eb997fb4d26ea444c4596cb5b58949c82083860321b64079c9140cd546e9438d10c168e23f1e38cabd30e643717a39807e3b3033da0732dfa4cbf8803bb11b077a745caa1c2b0cd803c2b443227891c91d880b85c9e1c7c14663 (by decide +kernel)))))))))
    (s 114 (s 78 (s 66 (k 7 14 0xe4ce0a06be070358fb5a498d6966d8babe4b8660a4c1ebdd8b9f2e4bb5a44e5e5aae5f66963ea9724fb6a6934b6926cd354c5dd78ca696d5ae49b64cc4d5c8ec6ab7c2e069065a5d6a4b37b465a4d93bed5268796f4085ffaa5ac7980f95af2db85ea6e8cb11c3caeb6aace15c8db2c06d91190d426cd3a057b36c69d3e18d7e91ef691e126ddbd6d20fcab96b422f5259b35a5bf812762d0643 (by decide +kernel))
    (s 120 (s 141 (k 6 7 0xf9c2138ac8a3de6698603c560076ac7a99308d460921ac14a462910a4e444f15c643 (by decide +kernel))
    (k 8 15 0x1776a5034301f6583910cd4bbfcadcda80fc35932f32dac9a06fb4cb118ab1d174b7265a600f436c913522b5033e56a3225da8da007c23da0086645dbc70f567ca0764d88c558e8ba5a2b96cb4c01e86d9401b7c50d1786b37c02b1776785e66367f00cc623d5dcae9ec1cb1a1eac2d0390e1d0c536fca033188f27643b1c99c560620151833961ae70966d051d81180cb26775a45059664ea95e644dc10cb772a3951ce4c3001c291e8721d64cab240c8bbf59b04b512ed5039b0c8bb747be53297fb5033ac82e100d59ca9800a79cdd196c9b11a33 (by decide +kernel)))
    (s 138 (s 39 (k 7 11 0xcdf0ea14872190db2e0036513e54478d72d926dd0e5a02301fa90ec768965f1ae708886a2301a6428865bb156a538a8d10e92d5e25f00e938a0cd9308cd54e21d50e43a4b57897c0315a0a71490e924401bed11da6c6372a6aa31521d24070341bbaf96c9846dcd1405e59308cd9a33 (by decide +kernel))
    (k 8 13 0x1367a2f0ef3e385c6cb7da23a8de2973832d96d4ef3e45dd1787888b2db9b2906501a2807da23a8de290d480da9e290a4d04c88c06dcc6f6ca419406ca40d4400da9b28a90cf3e7d010036e62a4700fb44751b36db2faa1c87490db43e5a023018c6e5540a90e92b961d00184d7a6c95f65e31588ec772b8aa3c511ae48899c2d322301ba50e14432dda67c41dd7c21da94739a3b0858be142bf2c0788d30d8cc4483219a957a4b0c73aa072aecb61aa70a02b56078ac463db (by decide +kernel)))
    (s 147 (s 30 (k 8 13 0x25544ae1e6423a4d0151180d94cfd790d9456060a8e140a36ea4b0182ca67eadd50e47b2190ee55f2230547491127a00183d791e2196ee5440e5462a03a49108739b6d0911c556e164c14f3360a27150190a2d8ac1df6a8e5280074921d76c93f2aa00109556f47818c984751b54f5ef5240a8323ef510dd324eaa741fa90f336e9920541fa90e8b6e99205418a8510ebb6dcc560e205406caa3c5010dd9a33 (by decide +kernel))
    (k 7 11 0x9551593211d2680a88c062a15491398c86ca35fc3298cd64e8036c9603150a304345a4d001ae514c8ab5023b1da2d26800c14a846d5df22794a001fe488436e6caa25203b5904336793b21d9a4cf138ac0d44a6400c5428c10cb772aa2b264a0466a210f2403c5d28321a33 (by decide +kernel)))
    (s 153 (k 7 10 0x12a3951ba50e3443755cd0c0779f264c2315838e546f9118646a534301ba50e344324dfe50f071551be447c941cb2580e17c8521590db996472c31572c1687c34d4bb60ac9b05566233660b3132e5a902586081e86e34bbe0cc5a959eab26c4751b (by decide +kernel))
    (k 8 14 0x65f38a90e14c8033503b865a906365f3b298e528006e91a21b73c51c98f168e03d4c110cd982190390f2f16a4034088ec126db0d15cb15839051a5e34307ef7a05c232a188ec769913d97c72a2143518e52816f1a21b43018287d3ec10d43bd61b46b2196ed946bb2f8cc0a8d10cd4060b03ceca259835018a48f527ab0210c936ca279af8cc0a8d10cd406ece57ceca2598e4c92001da8f088436e6caa0d407ab04e2410cd99f3 (by decide +kernel)))))))
    (s 138 (k 7 10 0x18aa7050a44b9827868725903590fd41bc2d71b6d5da69bba3ae1409e9b2c2b06436c7177a3cbef14b98378695a654ab269b849991301c0d9a7bf18adf6ae407379a716e0f876586dc9ba48ce5ffe28623 (by decide +kernel))
    (s 120 (s 153 (k 6 10 0x43876ab213e00e501a4cfa1a8c5209e3aed321f34190e150036b4999938503150c061341b192b11092e1f670e410623 (by decide +kernel))
    (s 141 (k 6 9 0x3d54e95c6b82f8c1440964a6354951a5998a4c993785050c400d9473c9c198e970e35c6576824c9c8d172d0643 (by decide +kernel))
    (k 8 13 0x4b44997c75913a2707d98bcd598e15982a64c9bd010030da878566e4de15c396a4637da2321c2a01389fe0570f3b5ab31a325cac5811013715a188018aea88d7693745cb52106321deec66b2897e013c74390e724426f421446034c9286ff86474512c08a056d9d06af0c4663651ae25e095a84f022831c2b30c84de80801da91fc7438af1c46cb64a31e198c8793b6513fc4cd256a12c08caa331c2b519df688c6817da234190d33c1986426f4215008c077bb21d8cd6512d97c7089f8785ab506394f1d982a64c9b8343100314855910d438110d7198c865bb (by decide +kernel))))
    (s 66 (k 7 13 0x95aac84f1cc0c94cb0846a95cd9cef92d01a513ee4499b54acec6889e85c8c0639844b85cb74b26c732764d93bc1ad52774b26ebb68d172972a543b26d78540ad1a3f94682b1dd8ae0c3dca0f6525ae5b26ccb6990a03a166443 (by decide +kernel))
    (s 48 (s 174 (k 8 13 0x32f9c144b256a3190d5234fd01003651a41135418c878a248bdfd52480c62a03651a41eaa0c643bddda6829f14c0908c1a15934d8a88c072964fc80e19c28566bb4b8c8763b25a395388f1890e4c6ca046c9891c9200182ea15e2b8c865bb79aa74aef96a53f8c48c2a4b34247248006eb65ff88d32d517641f8c89a8867cd13007282828c07a67257e62423f4c840fb4ea4b01b28d44d50148321a33 (by decide +kernel))
    (s 147 (k 7 11 0x5a6829f14c08e528007899a906340326c875358f7a918c96ca01420f133523164d90ef7769a0a774c902a0c46ab4449f5934f884180c14ce1443b1d9289f14c28e5280062a672196ecb3400ee9924023b488a0a3850a21a33 (by decide +kernel))
    (k 8 15 0x26c66d56662a1ce33d5a2bd4932a0fa909a2f9c00809a04e2cb157a9231d16c17ce252940631592018a8298c872db05f3890e4c602142a26a83190da9e26690ef5242bd5dc76b7ef52589841bb309a099bd2999e1764a3362bd5e06d13535e8c60055cf60a4208751b448e4c60215c39ea4c0410da9a26526394a001bed704396ddeec15f80a94c144b655063068f2934d8801a21b50e002bb4829a6c418c8763b057e32a9d2989432480c7c9924003c4cd425448c140c9b156ae4ff2ece3219f344c015a0a399a2423e4a0e592c062905048568321a33 (by decide +kernel))))
    (s 147 (k 8 12 0x94cf0b27a001aa7af92aca0e070f53d62a0d46a92c951ebacc964aa10623c440d0298ed21788de3a8d0643c50531b28970b27a00186db2302bc32192d054701944b156592c062a15ea84a0c643b1de28298c5436c9603850a053190c160028962acb2580c542814c643b1dca82897290192b2632fa11972a8c8793b21dca82a31294c8018a85464c6432ddca80155192987be49008d946bd506434664fb (by decide +kernel))
    (k 8 13 0xcbe76512c5468410cb22a64cd3f40400f11187a8c1ea3b8cb282198d120a8710433c997b2e003ecd664289fd82c57ca55c25410cc643b25acbe36512fd301418cb22a64cd3e206698a180c524342bb2e570046321d8ecd44fe70512c94c729900365304ba4f483846b219f33513f9c4894c72914d09180c5714035d90a42b8cb83190cb772a6aa37c96dc2fd283062315355291c900d97d507ebc06b21a33 (by decide +kernel))))))))
    (s 89 (k 8 13 0x1b98cfd9f88ceea15a2d03ba4cf28cb6ad72c976d4f0a5331b5669c481e0b04db916b34cf15f8b556303fa95ebcc8988d76c1653a907cbf0ad5e644c15d54e5db91a074a6eb208bab36af12cfb708b82e36a7eb0797656324df3ab169951ea5bb5672384d991f589a50322d069b5abcf03168f6834af3278a5be0fb85703d7c40b3d83f4cb8e7c72b42ba3de96634cff67d41a2d33f98d9abde0958232ad89a2de29523d088354c9cbbe9449a6159b5717bd1b6516003b1ad9567a3f545ba345a148b74664ca36d9d3800e6d902ed96380ed48693372d1c5eed559e972c125dd86934cb80800444fbe8c99a0c6b (by decide +kernel))
    (s 97 (k 8 13 0xd3628d267f626ab64c6a937a715a8f1327c5616b96ef29aacd3737137bb4af736af2ae4b31d8e5294e21245d49a4d666d3689c19349b275a5d32b4d32659b32c9315c9ca8cf98d9822c6fb4b3eb4b5aacf0b2661b5a6b5395a979f34687c9d126055482351e2cfeca655276345a0573429894bcdb6cb4668530273fb6597ca4f0ba1de6ef9a54ab2e81b9e7af524d70bd7ddec444ec6995cd0cf3d5a914709c563c89e2d6afe0f2d5dd72361f272b9367f199f942bc542e179871b0d2efe0fb80df063c5adc11d0cb7a045023572909c56d36127c91e8f8b (by decide +kernel))
    (k 8 12 0x2de92d25d90d267c5276bcce6b3356f3019050a4694c96a0d4a13301a45c5c9c4b6af47e9021bc1723241a6556141284d1bf3466aa25f829bc7c9dc8c6d5c0e122addf4f05699566dc1275dcf81f1fcb030b95d3c2686b374f01f9a3764cad2be8625f832c472a7de123c89e304cdf2731fa98755e48f181679e3f469340f41e282b5c48d9c041b011b9864db6602f30b11c235dd566c5e34c4b4cb2b17d1c8d93e9dd365a5385438968cd1b3e2a569f347e364d97d4a6f65e27668964f9ba4b77e331b56a3 (by decide +kernel)))))))))
    (s 45 (s 96 (s 84 (s 97 (s 83 (k 7 12 0x2248ba4d3ae290a73d81134e7a91be924c0adcb6eabb581330bdc70b6cfe8c47c72344bc0d1448be07d36e13824dfa6df392cf624e9519d2ed13a33d173c322591344b907315a9cf87136e88b8a43989f4970dccb285dc0b038e59938ad116177d8fba25b1447f52daf53b7bad62cdf6b927f8963b4cb8ed11fd06a5dad743 (by decide +kernel))
    (k 8 13 0x32a1d1c18173cbd2d6af2a6a34eb8e768355f05b8f0e25a8d8bd08d70325abc970aaf6e6f9c3d5e6fb470722ddd19ea70fc323edac572b4a8e1ebaac4b44a8d418adcd719d3ac890b3267a3606e7c7b9e115b0d952ed99fec6977cf2dcf43d3fad335791fcabe47d7397edeb61a5da2f6c59566ba1894b9508fa0897022f718a70768362f52ed362f2a608d60eeab751be86262b16e6a77f9153351cea91468137c91283715b8d19a0d30d556b57e11560c53967981b9ed205e2f1497ea18b3b56e1d0ce3543d34b41b8ad8b52cb259c0631db23468f5d49a275d162e837159e580d7c304d7c6e365f3d7934cba771af46b881a0d6b (by decide +kernel)))
    (s 89 (k 7 13 0x2a54b9ae02a64ad7d071a0d83c1347f5a3e8d0b6a1ac1a9b562d720581ec7697e83eea8fa7c6458c54742c3768cd55afd4e0c76e002e836960f32f4b548b0cf6085d0c694bf533e1c6aab2575bae8e3563 (by decide +kernel))
    (s 85 (k 8 12 0x1cc278f431beb0d222fdad51c12d7adfa346679749e5190a96b5e8c49bf765d1d95aa188d04e9ef5d0418274f43b6d6a5bf46595bf4f159a748d3a95e5ab16a5ad7437e7e941b434b85cbf434f82f72a5a719aa7d0d6b11df8ed508d35aa1f1687a7aaa16bce0253474f80bdc76e9f058262b73a3a061d53fb2bc7a6f98aaacc3a79aaf06a357bd568dc6abe372a5158b304c535fc35af72b7e9e93f36a808834bb6399c683692e7725ace9b57337554fd2d6fa1b1663 (by decide +kernel))
    (s 77 (k 6 10 0xa929bea69b0291a5df62c9999c428d26e17b9cce22eb1da895a7199c40d48cd68e538bce4fd933af772d759ad7efe006b96fbc46b9dcff56e7e331ad683 (by decide +kernel))
    (k 8 14 0x2a4c3af473b122e5906b5b5ef9d4ad68b1eeb85aa73c8db6914de840cb8f062599c96be50808236af3f3c62af9928aaacc62350e6791a6119a535af07a8c8e93c3f5b75495aeab12f732b5f2e731a516b05a9402619bdf9adabca9ee66a4fb983ccb7189783f5c067c895b5794f7a35aa7c53d231577919f6d4efe37e63b4cf53cb3835488f7e38a31ad60b56f1dab7bf7f19853e128dd6fe18650604e15a870760dbfd6faaf55d8b7f0c4b2af46ab58e89a58aa5a1c1665f6756a858258a8b20b9195e89d3aa686859a9a7ec623 (by decide +kernel))))))
    (s 66 (s 77 (k 8 15 0x1a3512b5608b0da8dc48197ee7cf19a51c1d299feaa4f45b9d8c072905be08b11856a37012d7af17996f9f4b44e0dcf3b48b41ced455ae5473e0dabb2eb269f7aee762105792d7ae09700f8a32f0b36557b45cb7d7a5d6df179f3e1664b5a0ed257da5cf758655b8b1cf236ac46a921d868576a164eb6cda8d0380d61d28776a056e3c198d92e16f35afdd86976ebea8cf76303a261698db3ee295b867a700f63c1c564bc5a35848c552ba372512ecb2521a27d5cb715ca813980c6b (by decide +kernel))
    (s 89 (k 7 13 0xc5cb0ed56b814f027eabdcd865473dad5dde392dab5e086b166391a72f4b424408cf43b2159ed339eda1d6ecd583ad6ad06cc0233256394dc00352cabb1a20f691e89a65c86893f52e78344d8640169ba9b00ba194dc1a6cc18d763 (by decide +kernel))
    (s 97 (k 8 12 0x59dbbed374d9b51b21c604c9b17b72dc4ef19bccb1d39935c943ccd505783c5ba9aad93b78ed27d9bed698ad16072169ad3af874bb524b77929d3126b933c585dbaaf521c7c97629ac59d7c75499e2c3266fba546f23457156f1bad6e0be37d4bb7c8b0bbedcda32604e2bb1d661440eeeb25fb857e76b53917d2fd86f0ec64aa7c3f7e0e1c29922fb19bed46a8d1dd89d298abde73689c8abe8c84a70d9eb4de9cad47efe1e0cf36312cab34ba62aaf72d14055d4a0b3c2c95b20b7c83b6d92ade032ef36df52ed4685fdb6bf31dee0f8715d8d6b (by decide +kernel))
    (k 7 13 0x10da62ad37483c1c27990e75adaf85b22ddc7093b56998a89a7de898e65229f7eb7498ee45520c9e0c4b3196752ba139f0a944229a9412e47a913c06c91d3b772c1abd089681351bc096a7741d509723c1faf885f181a3309655e8dd4d99b55ba25b3ef4ca6ba8962ce46579a85157caba25f86ab4afe23591ad3b19a855a85e33b12f699094cd64e25a1623 (by decide +kernel)))))
    (s 138 (s 78 (s 120 (k 6 9 0x4257e9c40ac0e180add8bb2d7af3c5a3e85ad46ca3541f20df464335dccbef97c7a1927972e82d603 (by decide +kernel))
    (s 48 (k 6 10 0x7933e415fa710893c89e559e5cf23ea52c664b580d9254c48588d2b321aa4d40f41be78ad6b51926488855c71503 (by decide +kernel))
    (k 8 12 0x1e9f3be44b2bf4ef990579ad8d928588c56062a9b40b47198cd43bcc57e71228f3205c96977ea84bdca8d52accc9d7aa12cab858cc55f55f2b5fa0d1a715c2c5f6129ad699f175f0cbd38be0603556a1cd6eec292e4df11f50bad0e99aab3aac870a1e55a784af35b1a108c96fa62b2da7912cab019255347ca06eb4c0bb26de8f19b21aa92d02e143750115a8e5245142ae3818f6f944e7b642d28e079e13604f01554624cd36509118ac0c4b0c8643204c32fdcdf639b34aaf05ac8f619b094cb6af2060322e9be3a55f19a3a9760864fb (by decide +kernel))))
    (s 72 (s 30 (k 6 12 0x299a13eeb0fe92af4ef92bd08d6c6234ce1d040d55f88dd55f824f960013c62b6550694d464ba71a050aa190fd387d4ee44bb1f2d32db4797aaacab34c054d8cdf603 (by decide +kernel))
    (s 39 (k 6 9 0x2659529b2e8e54aea3127b9b027f4ad28e078e544b2552aa35b190f36864e9d51aa0f726ff3aeab43bb17e023c74d6b25a65f12ec603 (by decide +kernel))
    (s 21 (k 6 10 0x282c0120ced56829cd2236581bf305e511a5325b3c409629258cc054334a95568c872925b3c29cb70a75c14a98bb49254bb1c56798057a07a3cd8d3383719e796337828603 (by decide +kernel))
    (k 8 14 0x19b6eb0e5364e042af4e39648d7bb7020fc12a1ecb818e6e6b97f3d0c16f8419e44bf8d1a8f96d54aa0d8a1b188f96b171fb95e7846a0590c8fb003355b9cd2b4d9b0cb262f2ad8b35708375a698df3137226e14812ec60375baae4c4827dd61f14abd3a65a933c43592a0e0639407362bcf4399a24f094d1a8f9541d7d1b25758af16737d78723118a4d3ca94c0a330244be0e866946ea555a321ca7d6c9cb7ea69b2d36c041b8ce6e0a1cad5064e982b160b638ac0607b (by decide +kernel)))))
    (s 60 (k 8 13 0x189d7adbc5aa99e7903fa5e84fd1ad62a8c4d33d8fe3a78e16acdb2aab79e7800d18bccb3a619f5e3c500f8b62cab64b1ea7b029c2d0b46c45e07cda3999317a640ee3a0dba9e6736ccf2d8b4488d3f954479700722625a139619f3f2a12d22af30acd54e7911c6486c3d4b66414a74f5e2ec603bacd3a709ac4d98af3572c17d8c07b582901570e5b10a817ca07418592f285eac01ed703 (by decide +kernel))
    (s 30 (k 6 10 0x3538467c841a2582ab7f5900009e225dd64af92af4fca23dadf200afb0c59a74e6aa310410b4ce315c2c9f8800d703 (by decide +kernel))
    (s 120 (k 5 9 0x15681ad56e705ccab0ab0500b59d34480bbd0689b1ca9002f18067c6487618b (by decide +kernel))
    (s 21 (k 7 12 0xcb095a51c07eeca94d944b351a21badaa13d59695ad8806890ca14ab8de9ae5060b01722ff218165b4af80853360005af12025d5799b19a5c85243c6c6c5866c94aa122384ad28e05a6e96f5672b16032dac48443952022d302c00c4b12df2a1f27d4ea5b32f372ce6936aa5ee74bad576b34b94a90f1b1b1631b (by decide +kernel))
    (k 8 14 0x210c99672d12e7a1564532381af30543d46a091194185956acd125df0cc204d144b32da8d6cc800959ca70e55eaf256cd92a0c2bb2df4532d816bceeb656cfaac002ec6d72a67b95a6010f1b1b16b9c382df055e9e12235ca12d28dd4c8688689025deb4c4034cc3c4006b7ca145703b4da50ab32206bce130956acd193ad197c32ac2ed84dabc96db211b368306a2996c0b5e775b2b67d560017636b6495ee4834cb10f1b1b1619b25c52af4e2981c274ea3548908d5680d10d12b95ae5579ab2558b01956e1c39569f95084629110384ad3f74a28cd46886b913ed374b5ab3962f80c580c4b607b (by decide +kernel))))))))
    (s 120 (s 78 (k 7 15 0x42d799c14a210910dc55ab3f8114b468667a260fe1232af47aa57a119ebc11d6586289fc5ee6c68f2b0f95cb858bdcf85b1f16b580c532714ade034512b5e4e45a0e07d983f1c5a3e9f2380ace558b25b47404b74f6ad79e2c50cde3c5e038cc508ef3803143b58ad1ad6a38cd1cd361b235f8e7284c4afa0340cf472a459655bb5643 (by decide +kernel))
    (s 60 (k 7 14 0x16b007322a8a0d8654064ca962fb201957693551b17c345c5466980a20fbaabd7274c19b8d2aed1683ccbac9d3623aca9cad33fc5a99e57e8c15399f0306b9c5803ffaa72dab2573e02a788ab01b8fb382ef0cb96eab913f8f01de4ea0f32cab41b4ae5a0b81a0ed5c82f60a714e1ed2838181619804112e7a278fbaf52c580fd44763 (by decide +kernel))
    (s 54 (k 7 12 0xe44f5a357a53dad1d4e024757953b4c26ef2ae43a522157e0a362cb2b799cb327d1e1e5749f37792f091c052e55cb6ae10c96750b51d0dc64a991a0499f07033cd2a3743e86a32005a270fa75be4e2913dcbb56251a6532f952cc70b098dcb73b64e89b3f06458d40d078aa9a3a8ed227b12d00c82a44763 (by decide +kernel))
    (k 7 15 0x2134ad7449de65c160b07d1eeb1c927e4f75b903c16ac2bc72b58640820015eab60fba519533a70995726ad72a71cad674c338733867c68d4f1c8072c14010a1d56e30cdd397a60946f90107ab1556b2ad072b8b57f53e80134f4b0788c04032ed3017b90d8b0472350384f8a392d031a8c80178aa44763 (by decide +kernel)))))
    (s 156 (s 48 (k 8 13 0x4254ed963ec64970d7e9e326751b2e842e1305c8d522484e5d66c6d67970c36892e00b756cf8e5c7238182bb56f44cfb50248cabd19a50ac08cd62bcf54279e44f822ae56c5ee791762fb1992d603d48375af199068162982c870af2d5568016b5a8c5455a9c725150c5110d7031662a04e7b6583803b256b44cb2aeb6ad71f6324b881a267ad22032bdc99363460775bb5623a15715bc7d8dd5064902c16d40e55dae140dc745ba4b1f61b283020580e396db73 (by decide +kernel))
    (s 30 (s 54 (k 7 10 0xf6c13966d73c09e1d724344e9daf10410b1c817b4c9e0fd2cd4455ed50e8d0b519abe62bf4b10900c52438511d8c12797035b9c91f8a06a71c8f69141a24ac91aa4bbe45c5b0c1261c01703 (by decide +kernel))
    (s 72 (s 150 (k 6 10 0x29449be020247f16d55cbecd280ce135850fc78c5e636b1563c5186acd207c4d563d309a0555a8decd0aaf0776350b4911601352eb68d00e1a0d19248b (by decide +kernel))
    (s 186 (k 6 10 0x6baa1431b668153a209b258347cd6563b64f37917aa014f7c91f400a1aaf16e36c8e7d588dc6cb33595ce66a836c3 (by decide +kernel))
    (k 8 14 0x3641ba542832f8c917358268b9285a2b42abbda45e20b226bd1b8c73ac9225c6d597b54ee595baddaa0db0cd36103162488059e6f34360eb95953d5f50143e23540c37184dd4d8eb3c444608315e3d8bc49100bd5c687c46a8186e303d84d64911820fb2256362c49100ba5b358d0f8b7244c37190ed5249616375418138d75caca9b2412c371d46e141b452555b0201ae019a29596d90c36cde96e1f493e72050d3510d40a8d40c73579be7bc548f3d22f6ca3362f10e86cba066c5e6a21e9655b244ec9ba21a16a91265d2f12009119d3b18b3 (by decide +kernel))))
    (s 78 (k 7 12 0x464cf2744ab793b282e2809665aa5f3058ae6519a8dfae2f096032ac73a7844685e2d358a2edd509eebb4c5ba88ec7ca34bc5ae0dcd4c466e72678246b82c08870b7c5501cb6c8fb2bcd46295079138d71600b691e0b8d0703 (by decide +kernel))
    (k 8 15 0x1994550bcc134e8e1337b011c260947233cea569e6706caa20b32e1d3901ad12c45dfd16ac457d5603ccc12d115e60dd71317034550bdc184d0d4faa47f1e08476a5fff16a15e8e4799c3ad229b2e20b32e1d3901aed241bcea92beab34e8c076ab44579dadd7131703c6d82af7cca54e42844d8196cbebe3465b4afc0a0c723874e406b54977d5257e8d535580ca6c12f18a0655b052a1d7b5ba3af2a47aab71b24af7220c5daa9eb6f80055a0e16035000bc4458eeb6ebe17b82097ec1a7df891e299635caa9aa97df2f8f400cf262072db (by decide +kernel)))))
    (s 39 (s 60 (k 7 12 0x562e39248854c96890c0053b8db2837502c144107c80ec66df2cd9dd5068aa08b9532cb904da1b002d1224252bd418c14aa05801b8e8b70a5463eb3c5636ca0dd79406e3b5a0feab0bac15598172db (by decide +kernel))
    (s 72 (s 150 (k 6 8 0x6525a2434d974281260b47d1e335dce8c8649a01916f622b65ba1c603870101dae18aa94663 (by decide +kernel))
    (s 162 (k 7 11 0x5fb5bf35adc55f1a3b8eabd48131228071a972be7121a4c601078d1f18aec60a2fab7f6b5b8abb8aaf52c4058b8d4b3c8d5a74ca876305a737c660020c0f729a3d5ec455f52a7e2f4dc68a05e317b2d0ec78a2461101a0edf60a0026e0eeb73d734bde341340a8755a38953a3d8f15121a28c56034c98d4b14eb92305c66418b3 (by decide +kernel))
    (k 7 13 0xd4d5e55d891432a371ca9002f5583841e317829f08943b1da84d3a6c46b636cb041b640b054e439406e3b7dea588f342c6d92dac341b640b0521080dc607b04c94668bf5c121868b47e260e3a8dc337d16a6438f55c30db364b5946825ca89d4093e51392d518ac0fc6cb01a872a3318a4b315ade8ba62bb180fb2a7f64ebd566b63218b3 (by decide +kernel))))
    (k 7 11 0x109550183216af962d095307a12d6a33cb80482e391a8d6cfa0d41d53130d53b58a8d017030cca8820c58958d965541a89e231a6ab2a230ca514624f944e79ec81246b4a304a1e07e325a04d021133d0f03ada6427c06ae180aab5a8cc60a2aac828bc559e6060e95f4c56a5dac041f05acd6284fb180ed68e34a7d8dd2a38d5566a3563218b3 (by decide +kernel))))
    (s 60 (k 7 11 0x21b7469c02b48be112c9654ce9da9e489baf9e54e76a9f86c59ac9f88531e1f1763acbaf16693391341aa83e16f60a32029818166933be7469368e8c4a0907263518e5040c143247f2fd542455ee607a936feac5d8c06e3 (by decide +kernel))
    (s 72 (s 150 (k 6 10 0x8525a6003d3c5ebb8e5480168b16191c880041eb45a1c235d560b7c16d2218c020c14d432e30190844763 (by decide +kernel))
    (k 8 14 0x2ab9e3321cfc4aae7a0d8a6d93440dc1335c66e1a3f0b150e332d9e7564e45b015cadcb09ad99924441aaeaa0db3e4a814b45a1b8e0b6ca221b46e3613555c759b92cabe6a44979abb7ac9179535834580d14fd07ccb394930e1818d8c32a3719b6d46a29ad6e2a68ae3aae328a1901b8d4b350388b1c666fe2c214e9660b71a0c16b7ef5f07a55dc55719450c80dc6a5e222c77b453f04e51990607b45abcab864eba9ef471aa9002cd4cb81c458d1200e698d076fb8588e855cf342c60a2e8c0b04a0f15bc89f3340346e346745b (by decide +kernel)))
    (s 54 (k 6 12 0x32e4d7a116d5bccfa00225cb0c80baf064bc226991122b116384ddee560876b6358b423cf9c0185ad472922708a1ecbcda0587eca0cc64bca038ad1400d703 (by decide +kernel))
    (s 18 (k 8 14 0x670f6469d1aa42f2bd0ac08c325b588abb0035ca110e12b4a33c8d055ab9d8808c703f52be136046191a253c5aad18d47196a106781c2d799e00812df2350087cad4f05dfe58155e8451bf040b580eeb7895aba053a6aa5462cf36354b660b41ca9aa8c80a74605d2d038260f9af5251f32d24c3c42b71e36c3375593a6c455d1506c160d5403d30c9d371caa820191ad1816892a508365b1d16c33741c84d120d562d1e9a0d1226db66f17ae1b64f55b8d5602aa8c80178b176aac6241a258ac72db (by decide +kernel))
    (k 8 13 0x5cb64a8c5e2c48b55b8d560f41b2d8e55410d005a2f5e332ae3aad5208172ae352ec6a56883c1ebd78ccab8eab548205cab8d4bb1a95a20f1b7a9622aea35c60a9ef4aa02ec6a56883b7daa4e855d7302af719e6c653506aaa00b46631b0552e1396121e9ca70a42e4a9d578bd7860556e3b49062d5604a90d554605e307a0e14458d12cedd017b360f41a26c71349b3168d8b5418144d26cc5e36d96cf6a8329a05c4d62edf6190e5122a170996a1b3631b96dcac4d5e2d09b366e133ad5d066e8a9ae5c755dadd2d1d334b95d1a54416835c8a68cc8dde65b7202ed6019e418b448a2ac655b (by decide +kernel)))))))))
    (s 165 (s 48 (s 78 (k 6 10 0x3ad06a23a8148ae97033533e41570a1609a115630741e4a8c8f342c60399a0430d517ccdd18e762f0282a1a8d6b (by decide +kernel))
    (k 8 14 0x2132784b960b90660b25a428e85a8cd62881e58f01c24476304e28800158ae90ae0ecbd59075095630c886b448938f870139253ad4715c0e97af6ce50970a74ae3c92be5e081c0330503db2759454cd3011bd538f533971f0cd3010609e3ec751bac928139619255a01a2659578d8e972855c703bad82ed42472a002d6e59281ccb1d0b5956998a1a819e6c684e54828c22ae39c0e7be4015701c68b025546059a5c8130341aad3a02a00a71763a2dea51544179b6841e0cef255dc6a1fab3ac269137cce546cddc7ea0b07ed00fcb72db73 (by decide +kernel)))
    (s 30 (s 78 (s 186 (k 6 11 0x84143e8d523e88472362f00cabc5a9f2579ed6065a5d0c68866a00af37c8364696a315048d7031ce9c41042f154e41160031163 (by decide +kernel))
    (k 8 12 0xd2842a2bf5e978c5ed15ebc46bbc91e86b954b8ec7898cd55f24c9302495181130a68bd38da3b82a6e36837930d2bf5f3dc465c6560b97b0c19de409851769bbdb451966f59a5691f55b9add69315a5608335c395ca62ad687e585314b1cd2d4638cf145739e264db6c2969f55aadc150c19bb3f513a1e2a23448d01956135c56eaa52219a4df20dd2d47d91a81fa91ee314a03702e1435c81e2bb1b536593be556468933d1780655bada81286d5aa00c8ab219a4df43a5a8e11be0639f5a0233521a162963b825a0dc0b850f18aec751b (by decide +kernel)))
    (s 54 (k 6 11 0xd936ed956416e404c3ae48763672449107e96a36505aafd54e05a2d1d4ec5a16390bc962b25d2418ef50855598d70354d1d4e4226ede05c498807eb404763 (by decide +kernel))
    (s 72 (s 126 (k 5 9 0x72807227b8bf9a5eb456ad2c6b96caa0d1205d8dd2021d3c1a38c5763 (by decide +kernel))
    (s 186 (k 6 10 0x226951895e09c1b8ca874d7227e1d402606d9c41901c655a0e52835c7c4c58a70e27c02005ea7cea72079a0031163 (by decide +kernel))
    (s 210 (k 8 17 0x226d1e2dd32c15c24159a2a1665cb41466b82954b441bf0f12540a3841ca904517d816ea293add4e906044db0524964eb2ace9a30941c38b62fb20af582d0eab94c2a2406e3b1da6d14502fb3806a815095c6046a54702fbadd92d01a26c693a6c5c3a5a526db1014a4e9a964aa20764ab41e2bde340b43aac16f853a3243443350188b1d46d134e02a02f0ce9b258b4502cd300d546833cd05390350188b1b53ec8d50529ccd70cb6936cd4a955ca4af3c95fc32a1d364b16ab0080166a57c041bad08ab1bb3 (by decide +kernel))
    (k 8 18 0xf51df996452a566646b61473352824aa4342c94a90ad559a59ae0addce428a5ce787d926d82c044aba526da0d1205d295e74d8815efd205a1d575992354480dc763b4d92952166743569629a15bbbca570c56cd2965b74f26dfa70ea201576473683556a2bce9caae48605b10aa9def1a45a1d57292a4511303571d8ea3669427caa957a5d6e648374a9ae182870e94b95d3ca89b76a54aae14af3a72a5483626c817ab478ab1bb3853aec48a05caa2559aa8d066a458c566ae3b1b53 (by decide +kernel)))))
    (k 6 10 0x42adc4a0814a9ae4160bc4af51c32a1d314c1d7b82c168a8589016c92bdca540886c5daa9f160f33c0156835481fd44763 (by decide +kernel)))))
    (s 78 (k 6 11 0xd43247d44ad740abeca8c12e206830512fd9a3a9e078cf2b780ed40a8e4352c727933d6f01c237c0d470fb30791e8f558a49689f7243014344bf703c5763 (by decide +kernel))
    (s 60 (k 8 13 0x26b835538020a5da4d547c3057581a0e5545578c5e7b54f43b19b7c26b8251ae18a54b9523ead15683ec8d6383aac538c57634264b5bf45a39532571d5fa973aab1604a592df39a4c72a259a80d078c5f8d0ec745b8ce2e3abcd402960bc3aca84182885cd1c860a03b1d4d02c5c757e2a59e54fc305c24182883521a4d5003b1eaecd707a54f171d5e6a014b3553f0c15060a2086640763c6d929a85705add9ae0c1dd56a44bc30541bad3bee9c58db36e5b (by decide +kernel))
    (s 54 (k 6 9 0x352c4193ae8a05829a90d8b52f154c0c96828f860b8a020683c55be1e0e852aa7d2eab3cd0539ed1a2192ade24031163 (by decide +kernel))
    (k 8 13 0x1a95771579a910365badc5405c101c683c535218052d168e0a880e2bb1e0f4abb8abcf2e7620252d1260020c3347c62bb181ecd4abd5e0b5fb9a90c029689317901a0f1a3e315d8edf78a9ea9e18a4168755caa841b2903501d8f153f81ad578a841829011a901d8c0f70aa40b47aaf1508345106a03b1d46cd7d5420c17878a96e9a155d86cdb96f153d5205c3aa34a841e317d8f153f855564a9420cf2356303d9a709421c5383860b480052eaac366c73a74624392937ce8c5c3b5ed661229629aac538c5763a8da13 (by decide +kernel)))))))
    (s 60 (k 8 14 0x52f5e8a56c924b8c19d295702b014e734b469d5b8d72e0d3ecd4698339ca20cd999ad9024c614e12a7250272f1b1d654b106660abd5ca5db599c7034677b52ba8e6e50339ca20cd99c65c053abdaad56566b5caea3775b84a9f6912843950016b72dd494079932f15acabcc81ec6ea05b5034264a27e2b5a139f856a84a3c6c713558a08807cc99655baed0140e5b76a74622af69c4ab806b8a65a300a371d6608af72808345800b5894605aa70b6ac745b (by decide +kernel))
    (k 8 14 0x84a9cf2c7d8c73a7dc99d4704aa85c8d130a16e5d6596c7b59e46b20d2dbc5b0d102c92d9832d4e391ed40fb6d8a382e281ad572fb15d22a3cb158cd245c4f8220d9a89f67352ae574b2edd578c13cf9cc28cf2e79e4cbc0b19a5ce7432d068511f1c5f4146035ac3255600f2bc788f6bacd883a1c40a4860adebc5191709eca110f72fc5bd46534cf900ab5957a30cab0a997448cf2675bd46d58b3 (by decide +kernel)))))))))
    (s 84 (s 108 (s 78 (k 8 12 0x3d50f44c9cab403dd977227b9f4657d80ca1e06658a740168e81a064560694c328c0fc7ea271eea97ad1896d5ae7af7a508b516b13438d50818a503ad318a8a93eeb6a283a0d933ba15026b586408e70c8171105ba85f42ebb1da932b6c812dd28d06ec0215b165580ec6bde05f544699debc7a5b54a93703f6506358a97eadabc02e6fbc52c98f4ba1fa5ce07bab19668f271e21643 (by decide +kernel))
    (s 114 (k 7 11 0x4264f87338af0d069f6c4c188c5607b96a13c534206034a947954dbe3b5ebcf9857637cad60d92a44a082b2ac06b962ccfaa65b68a2477745da795050baccb7a93bf0f2b2332c106868590fd2b56374808c5c9c33d937c5df62d52f4027b5f6408007905f2d2ec6de66810bb316095af54e8dbad6ab1684fd374e335a2c960b3a6a3 (by decide +kernel))
    (s 51 (s 141 (s 126 (k 5 10 0xe55159029acdbb00532c968909f405702d54e35ba696eb0282fcb0cc6a6724cdc603 (by decide +kernel))
    (s 150 (k 5 9 0x6b4a458a48f8132658071c56af80063051beca2894c6c3 (by decide +kernel))
    (k 8 16 0xafdd5442536512c94c689821aa60806836efda34d882f5280c3168a85fe700012d19a0dbbd7225ba64a42170b1729dae94cfc0eb40705d8eed70af6a556419b8d7683792e880695182ab8da19d614ed362369f38d1a7aacce96171d06c26b00a6b9b48968364216eb64ec5d2b082c176bb7db5301a0fa91675de668e986ea7490e3a8dc668a4b5321c70b861ce6fb2a7c6c70f64df416c455aa60609042c15524302708014d5fa1ab0625956fd247dc8f30ed425e674f0228f1b18a6840e1dcbd146859b6c950ac1509f14688702958e15e8bd2e301933 (by decide +kernel))))
    (s 150 (k 5 9 0x224f31931fa6c09196c39c23c23a166b45a643bad20a4d1ceb32c32079aed7d902416a3 (by decide +kernel))
    (s 159 (k 7 11 0xbca2712633f0c9a4470033e34e354146fcc57f2233551b2a8c198d55af07460c4b55a00a2fb46e4b5592fa6050d4bb07b497f37f81a4190ed3a754b058112c8e95086395b430cd96f55084c56c01371cadb1c18603 (by decide +kernel))
    (s 168 (k 8 14 0xb541b047785335b40ef6135c668b01b3585ba4f6dd4120f524339a9c9c9d60982e46e3fc89c8496b9da34d85105c2c5c374258e441042d06ddfb4036ef12d54015f63d2a382e162c73088e121a17a5bb5c2acce6e86ce611aac25c6c2292bc743d6db672e315a759174b27029be0915038f920492cc78db1edc4d9cd1383a76a75fe57bb0d16bf6b54bd1002e727799d73294ad39ae5c739618ad3bdc11723aedb6d0e0f2b3399194d61cd79904dd48d8064eb90753bc8f692b71ba5682ba0c256aa97853d683645aadd6759b6e5345f90630c06e21580d55b212b4e684e3fce07521da750091e80675933 (by decide +kernel))
    (s 161 (k 5 7 0xd494c6a70fe9728e59c06321a242f34e03188d145f3a483570bd15603 (by decide +kernel))
    (k 8 15 0x4add38e74cb1118d1d3d9501531828a8cd4ac7d6e4ef6d864bdd367d3187317ea377a58fad36a97064b0449833c41263eae9f6f942ef4e7749d70af93ad2b8cc8ba52939d2bde955db0e6f94bdceaa979d6e90e65cf5439d5a2c12f948f62618f33a017c72994a331572759b7c9d684c19db762fe087346ea563eb667aa0904a72dbebce6b6812282ceba55ee8a679ac0ba4a974a9ac2fd62814c78e16d5df8ed011d64a020b4e684c174b5e4302730a423da75f6a094743709a69d79799d3984accb71d06f1289216188b05bf90ace9541b8f1c586d09a315b94620d1a57ea5dc1449d97960b54e6a43002ba397d853 (by decide +kernel)))))))
    (s 42 (s 150 (k 6 11 0xf9a2a4d8d803cbaceba3aa8ace74675a24cfd3907adf28565b8cf6c03bec88b4ca235b0c1518347efe2544b8acd380cb07734e03e7b913f0e20b24342f3320094663 (by decide +kernel))
    (s 141 (k 6 11 0x1089f8744957a799a942bd0bd70e2588ff28710d5037c8373a6107bab8dac96470902d472bca6fb857a5812cd6ce04c070973e9d11aec894c643 (by decide +kernel))
    (s 159 (k 7 13 0x1ca2705f18cffd30812777114a38021f98ac24471951c244f0993a8f06631499e19aa86afe1a3c1aab570b558711897092aabd7438cdacde7598fd3079d0f106ae60b9ad86e90c98c3204c1b8c07d936fca05c4aeb874f62fb23542060a1643 (by decide +kernel))
    (k 8 13 0x33df3a237d0462b1cc0c9446fcc53414fa013eac311a531ca3392291e0f4eea451587118962974d920f4528d25f76509eba190e1a480d32ef5d0f940bbdee9c1b8c9443d30c07634548ea34b5a652c90d0b15110cd4100cabb52bf4a1abd0bc542d78331ce64f3781496ad17aa0c9e3cd86cb529e99586cb717ae86f359897c9e6f8225212598d542b91675c3a744a831e1c1713094af4665b50a99d33ca04deb01ae414d9a110dc751b (by decide +kernel)))))
    (s 24 (s 141 (k 7 10 0x2d70a720c71de64ba27570ab40eb0a719a29271aa0c70c39cdde6681223adf227c305b8ea378c93aaf305ada42eb02d7385fe406d6f91e0383f480e0b426b91e31d7baadba02f0bd2a951dd0f36b1506fb4758b0e0b35a5f23192b8e472db (by decide +kernel))
    (k 8 15 0xa343bcad17190089c18576a65a32763f6913a82d46cba04f20cb0e0cc685b2b289319f86409999004a38021f9ead1d4e80432a8c198e13392b568dd30b5583118960ba4efa18657bb0fd2f7988706e301ae449f2a0d9c2c58341c9a250b4643aed82828906767953867c68df99a44e83018d9706e7868c4b55403443a583cc6ab0e960f9c9d3f4ed6e301a130505f38cec32041103332146fcc73834eab8046259ed43c27472b4321a0d9187ba41b23976b02603526894628c224cb61cd54c3acad529190d0b35a2f32e7c60b464665ba817f4b16d604eae0c48d472db (by decide +kernel)))
    (s 150 (k 7 11 0x39748d62a9408c7e91232d873955ee8344bc643164a27d832d9289f60aaefa2441037a67cd168f45b289eca633553ec10d0b75a5a194dc409e24306e332dd546d50a54bdac091606246a3 (by decide +kernel))
    (k 8 15 0x114944b14e9ea314d081e640b81ec72a3485de4ea0fbc85e0912e2701a281d60414f08524734a28d1bfc096301b8ce6b804eb92c540ee7c68e75d164cc15f8ca94d974096aa432531f2bd00dd229cbd5592d556ec53c314e052ec12817b100a90763bbda94e3c8569d74a294ae8362ddea05b2469b060f7065fe5860ced364a29aac53c3a4a964a05e01520f1b1d2ec5682e0415bb054be1ca802bee6c20adde2614bece0e1e1ec17020adfde786e36abe940c52e941814ed37c94aadfeaf0ef6a5297493a0a799b9fda13 (by decide +kernel))))))))
    (s 120 (s 89 (k 8 14 0x29c5a1a244823591b16e9a3e9ed46ba10b74881a6a3542c5f60af7d1f4f49a65e4ed5825ea8e85b166a05a3307435e350910347a85a63a183276bc148be81adb30b5eb84ef31d0d8b868e05a96a929beb758b726e099be81124ec5ae5286cdf22dc52dceb6d6d919b08b549d705e9609d5d3cf99a9bfd73a598e067b4041f5b5ab992f0598e4c9786c62c09a0c52c7aad37c37c0ed46fb49530625b660f53b64fb9bec6fd5224edb3c202f04824f98d705a0f4baac16e283b480a5b5aae48884615a2d83c49b28b60b6237d8d78a0912ee9f1d2ed869be039a63608db2f45ce8763 (by decide +kernel))
    (s 97 (s 83 (k 6 10 0x1e5112e35da9d02d1bdc6cce544bf08bdb225cf835b0fd285f01102f49a35dcde115b97b90bf14eaa9eb72c232597d4bf816a6ff0208d124ff6daf45a3733e743 (by decide +kernel))
    (k 8 13 0x26b1e191bda6a8c59864cba8800586432d590d12e038d94a8c78a633280ca80e6541668902f0762912ef5205265d56b7772c3343b4ade250c0de9b8db25449ae7d071b172a835e90dd096d590d8a74d0f4366331ab8d43d35ad469562cc53073c956435401e5ac0b4670dd04dc189e2981dac64a3f204b6cb1d66bd08d8b2ad5267aa3eecb6ed06520b37536fb658b05ebc1dba4bfecc26ea972c52c3466b5d56a362f3104f84ebc355e0c7689e249da5fb90ca618b2acd367b662b5af87e954b2af325af5cbf13381b644f04d913b16ca67f26655b6532e96675b7e8c8c9933f488d4a31a6489b96e9a1ad683 (by decide +kernel)))
    (s 85 (k 7 13 0x4246f8481f433eee9a0232cb52dfa359a647bd0f1459d1e5f5f6b1dc919be60f6241a90d624e162f849f703e8634dfba267812ab57d91bf4466868dde8cb558cec33a4047aecb558246fa0a588efc62940aad59ed3ae8307d963db3b7b658b421ae134302d29fa640e7156f9ffb5f814b72719668f0b9354f7271b56c5da7154b6bc59da54a801663 (by decide +kernel))
    (k 8 14 0x6e70f0a0e0b79d784c9d1c4a9f232ad8b6bfb24cec930ab44cbdd70ba7d64bdcc8dc78312cc739c21db5796f6255ea798ccf25ae485c969165940a3501658b02751d53eaff17aab31ade191625076c2e331a16a9baabc9b896d5c289f099c4913272a755fa77254e0259d3c9aa799eaf0220f07a344dde7b4abe593c88892a1d7b0c3e5406cf07ca6df0bbcbab1e579d7413592a12a4f907956759962346cfd1ae763cafba8526e6934ad644a5c8cc6353351bbe449cadb2fb6dde75bf5adf4a4405a2b79b1684c32cc683ac9d72bf94c61f75a2d2fd87b26c4703 (by decide +kernel)))))
    (s 126 (s 109 (k 7 12 0x465120048e35489fc6b734480166a4e52c4278645b80ca9c25885844a5e1254f0763b54bb6432a342c459b8f14039d12e1b2a71965f1adcc322cd49c244f70f953b7d82478892a14a16e38499e05a87b7316293cbdd564bea4b46b42e46e0fa2ac17e0021be4a4c103fab122d68cc940b9ed2ad6906b9c027fae000b592df48962302178a8dc0b425957c3 (by decide +kernel))
    (s 101 (k 7 12 0xf6a9e57c292aa4ab52f9257d960b7c7e44b8e44be185669c449637ad334a011982c012669b20af1a0dc36a953f81a6020ccea9b2d56af0d8877adcb7b926387ce8afc2b521e044b87c2f9db65f257bc0318f392e16cfb2e92dfce012f86891ee7414c2b22e56a90b79db8f9654c163c0003ce2b (by decide +kernel))
    (s 97 (k 8 13 0xdcc1fb567ccc1e25a2c0d46917a25af548f654960bb58053e015f2c05a6c9f14fe1d242b41b96f26a9e8b549eb74a903283bdea53158bd86604fec6bc1a3b54b5bd0f65b86c86ade243b528a4e56d2ef9acb5eb326b790d12e7f7cb037265c4b21dad9c86ad70126b2d326f5a0cd245c55a6d56658e4a976f9d6f418b3b2e5673788cdcbe766765d4be72ccd26c66dcb0adc619c1d41902642558bca8b7739116b4198e46b716f449534d5adc76bd33d2d9cb017b196655e9d5153d2b79d58ccb21b55735d2043268cda6ddf409a96b7f2448198bca4e077354bbd15723603a4c99b7f169762dafe68c9813b18b369b6ffabdb35b409adea5a8e2b (by decide +kernel))
    (s 89 (k 7 10 0xa9be0fbe2b8324488d9bd7d980452565a1e55ce7b74f52f04a5183ccbd4e29d4166ce46993e4d9813474f81a0cc7d983df69bec26e9e258332ecb489299ed826251eada913f522ed6d74b43a871f8ed4dff67805cc6b (by decide +kernel))
    (k 8 13 0x1f362b0ef93da84a35ce9952d03e786b5b56b92a442bf1c946fc16b47062598c96d9f0b27fab82bcb3e43cd8b3188d46e24e3b2d5bd1b867c7658e4769938ff32598d062a2ac9b1ae061973f520d1ee1971813c1be50925fc05a09de0df22c88ee7f70aa4b7f56c599d133e0e1476f51f119b0d52fd4e97da34cf9a535490d22e23f2cbf35af4bc635ccdd1a45c346e435ef126934c8178265bef5f8d06a3 (by decide +kernel))))))
    (s 89 (k 8 14 0x3874cb57e9c531a586d42e872a35a65af84d0c942fd3e00d64ad58b4eb8f30e04fd46ff5b5ba51d0f4b6561ac78f2868586ec720b5997fbd78f4f1da5c42e8693600d62fb4660f64ced592e9406ca8c6baac76e005ab14dcd3250f4ba4d1e060d28f28685a96e963f1548b1799285ea0d981309be02684d20d97e3e7078ed1dac5fabad51fa977c59c17235483e70abac14cb416bcd269260bed4e865b367a5fad5fc527cfb26381a0d95d7c80e15d24cb14e8d9b0d02e03a1a2d49b05fac1f55ea43fe258d763 (by decide +kernel))
    (s 97 (k 8 13 0xd24de162fb25ae92e216c82b12cf2b7893a4cbebbf091244c41a572b5893c1efaf9e7c108ccd2a5ba8558fab2fdd8deab3957a95fe5c8d6be46c5e2afb69b0bbeb5a24a9691b9a5694beacc73b6af2cf5e639db6595f60472b6a966a9657d8d12b1f254bc96b226c59ed3cad679c1a37fc9b20ae7be0bf3f22f253165ad6a5ced9ffb4d49bd5856d946527af32715d8c09fe6a81abc1466d589e0d01a81b66af2cf031baf905655c8d26a9e937c6e2934749aa38654c46b519eaa45adc37cc4b1b4381cab52d663a485683 (by decide +kernel))
    (s 85 (k 7 12 0xa4527ccd4466a35c71a64b178ad2ae640435a0126fdcd6a8535bb4676408838cd1d1bd5207e7535ebd57a50623bf18e4086f8cd0d526c8241a5345528b1e13b54873076f4f12eb5c6c7d57d98bcb5c95bc276c7c87a466d7c66870b9f0663 (by decide +kernel))
    (k 8 12 0xb32732c64c7be54f41535e9ad6a97a39fd56879a16d7ee64f298af0fb993b9e13271e68d6fdeb8ed027155fadcd022d6e93268cdab31896135a84f1da6c1da259ed70cc5b5f850345b9b3969a982ed8b18b32cab84ce642dc16bd8b42f14abb03658c46597057d26afea78f363f72194660952e46671aa59399f475498c469352bbf04783501a2c0a5afce0782428bbe4c5bdab1e18d0703 (by decide +kernel))))))))
    (s 78 (s 120 (s 89 (s 107 (k 7 10 0x3b2c7977ce6f0dd3d69c091aa99fc4f05d09b74efcde95501f3d2d59a2db00b17b4e5349883157ad2691e87058bc8346fcf4b82cabab46205a64d3e2bd655d6cad3823e7a594d26f056399a7c4391f0337d824bfe6fa0f61a445dd3691edc3e69b746834db63569d6df1a20b52c92dded48bb1813 (by decide +kernel))
    (s 115 (k 7 12 0xb26722107c10a556b360b46b95649cd9008bb56e5ae8cb6c8b53664589ecf689feb2f913d9a6ab0a76a3dd91ea9b3848f7e0645caee60bdda6780859318f6fc75bb2daca618b9b32bfd363064e0c0e330179e96a39cba60b81e76a38ef26706ab9c9720e1b64645825c6a72b6ab726fb19a608710d4676b55e96b90258fc719b (by decide +kernel))
    (k 8 13 0x1ea8caa6ce26af7ca9663dc85623052a41b20f4269f2b54812cd5210cf7b9527e771b50c4f47ebeaa5a342f13605e27b192d41a84effba7cad2bccf6c4f4f2b2b42f42d26bd1b14f2aecb11af42fdaddd54addf4e695727d2de94b31b572349bab200924d39abc3618f4b4cf64c6f489021be4499edf3034b2edca937d2126ada99cd06ecbca7cc2b39b07c58867b95720559e8cdc6958cdfd7a598c9319f50f5b73f485e8b6e966b167374f39a2594d2ad59c8e19bcd9f66064582faa5386b3f17b4f82d086950c4f4683 (by decide +kernel))))
    (s 85 (k 8 13 0x6980b4ca9b746fcd1bc301299e42b27ba7ad68fc72b579d2230cf57852cc6d795762bce37a065ba314a0d0ccf562ff39e4498deb3416c57a305a8352dd257ee6c7d95e7a362a062364d964ce49c3ec6e911312e0b48bd8d5acac2bc63592dc4e52b791e334f9cc743049f746f0b5d245893418160b67ce62872a6c11e8e2caba6df3ae7356bf2448f4dce0b1499fd0b98c28194d29acab462d29b65ef6cc790a61d5655b25bbaf158d962cdf78b4bb725cace34dcc09a8d46ed99b2c321bc3080915a387d0f36d031ad603 (by decide +kernel))
    (s 77 (k 7 10 0x1327b3d92595be46631a85af759ae2c8f99b67426c923ecbb4adfc46a5df261966341da99e877ce1326ed26b63e2c4639b1a9e20c9976a7426f634263bd27c67c831da5f28325b63119a9ad8e56ade35e1603 (by decide +kernel))
    (s 97 (s 79 (k 7 13 0x3526fbd6c6b36cfe1c2d5a41be6441eb4c555a278f9160b6931af59b15e3d03db0c99fc70ca0e1aaf7217c558df9dc6f73cbd5d972d7ef9646a32aac2d386c253066cb67ff165b932593d6c4d1265856109f26cf08652cd55feafad66c5efab2f872fb86c367d36984c933e2dc69b512638a29a27913d4c12b0b68a976c4b119e51bd678679b193344de4cbb121b3719b (by decide +kernel))
    (k 7 12 0x29b744b49bc8d142e62468a837eaf6eb5580ddc2935546e6cc89ccd97c2350f1519b22fc5ba89e8902196d0b9e5086b7591ed36bd0374a99b2f987059972b61633f159240f7db15933dcdbe21b19f46743c2d6bc56ee0b62f5acf3402a46811199e6c6c5e67b3cb775a02624e977eb0937c2ba27fd0c096a4c16e97e3637337d9f30cb64f9f5ee52815d662be1da8104763 (by decide +kernel)))
    (k 7 14 0x42649933df204fb6c2fd72721b27266035c49f8b6acc60c28433a53852ba16534529404b13e12312fd44fc22cd0bbcb2b48231fa8960432cabd1ae6d6dfa1425fa7d3b59ac56966cf0a1555f98f76b76d1af66a9898cefd3d7d1553f3127e1730463b555a175f1096659575b408e46df8ff4f1e33d12e604aeb32d0bb542e3eb26cec623 (by decide +kernel))))))
    (s 114 (s 138 (k 6 11 0xac1e72790a65b67bac09e5fad9c89d268e55ecb0b018a8ad0f1890f3e780d478b2a35e2b06c833c8a9d0e938a65c898578d964335c708a984d7ac16a9e2b11b178af03d9623 (by decide +kernel))
    (s 66 (s 147 (k 5 8 0xf9c213c8d83c255ad221487b180dd287954398f16d062e624c6c287885643 (by decide +kernel))
    (k 8 13 0x42d799e04323606f92ce96d6e785ad7592ac558381be809f62f00d2ac2b94c57630192d33c9dafc232118aa365b6455c635c2d7d5765e90663c51adcb0e335bf31b8a190ce6c9daf338ab5f0325b2714c0e46e1e55fe5bbe1f2a65ad6d960e06fa1298af32f344f7178a82bb180c468378bcd79916dc2c460800447237942b41af5a0d1b5b07c00ac6bbcad7852847a3378c1605028643c9dc2d799d46b5f0325b024e67c23211fe4cfe34f9c281d67ef2acb3adcc3e54cb5ad1cc95057156301c31992b83f9900ce332d32cec9d868d705da8170c140c875db (by decide +kernel)))
    (s 147 (k 8 11 0x212bccf6a13828781e2890c28f944808520cd387d892c19180d3245d12f7a0d94b285b0a1ccd420acd2a7a26020cc643050ed5077da57a07da579978423ac98acd0f970ff2e12bec08c0769a045f1c2f73a423519ed6cc862f523c12ec6d53f2c6976e0b3542c8661b44a119ed427aca264657b2d8c06cb2765fc98d0703b55e0aab3ec89ee98b519aa5009f234b4d78c40a17b9b1a0382c863db (by decide +kernel))
    (s 174 (k 8 13 0x1a499fcaac00e14499657a15811824440fd3672a37d196ad2d462ad909ae31aecb7280c6eb6a8794321f65af33fe4ce87818e5460b5f2b85c24a8cf40cb11bac559d724415318a6b28c8ac09ad60395fbc290ed5a7daaf3b26cd0ef594d6c91417006b39a95d72044282f16080ba19ed438d32a150ec64327d83f9c243b540eb207b528f94b2b540c74922749a18580fb2f4d7b674f0bde9065360410d76a05f0ad489fe50ba190cb6c87af99f057a150eb6f82bdeb25b4fa06f8cbf40d2c26bd58c4661b (by decide +kernel))
    (k 8 11 0x1d96bcce2b033540d4a384ced7cae166a6588e55af2a8bfd0ac81753f8205ac53422ac60311a87b21c9cd8291f6579a1deb4488eb799bdc213418d6084d6242066b5ca6d5f0582c00ba190c726713c55aa07191e21c16ad460fa79489e12973b568f363f2f970fa180dd26711af4831509a842260ba7b8c6bc5b355e150c8647d8bfe2bd709950caf3542c26d556d64d41199cd8083d2e195a0761b2d7aec62330d8e4ced991b178abb003c641915e8560462a479a88e072b034ab1537dbed6ad2df68ad80181351daaf10e2a4474b8c6b46cbec8be6beabb28331c2418b5c0a0635505d0c863db (by decide +kernel))))))
    (s 66 (k 7 13 0x3255a7fca264156856046291ee59d32d6f75b55a38fd72a87634db67bd389160ab01f281cc868d74fb0ea55a131304132e5ca1c66cd45284e3311ecd2b95e6694291a5344d8b1a35af0c9698110f940e8f91d77cc17d923ab341866ce438b4535e2e4703 (by decide +kernel))
    (s 30 (s 147 (k 6 10 0x1f9ada34d46ba590fb2a34523dd4c21c478503dc91cdbe6514ad8196091f43e4782391a2896ae2b6abda3180cab1491c008b1823c139a90d0b (by decide +kernel))
    (k 8 13 0xab50a89e47873a5fd65340e47f7a15e84f5a2bdf848a458d7d953c6487431491c008b1d6d1a1efe939ad43519a1e9643149be1c90c21bf4b51ccd1be808c281a2ce4cb9489e4600ab1cfe62fe23068e4342d92d4a714ba686430022c74bb39a34d46a3404ce6b562e2b93a18d69647b1b0ad443086fd2d475943b57de8b843594d23f0a87034536f1923c8c113c83a88ccb5c88062f653646bf3123d6032ac73f911aabe66a864342c72a7c5a38d10cd6e80622c739b (by decide +kernel)))
    (s 147 (k 6 9 0x4c9a7460a1e060b6eb08d4c6a384cfc2ccb1e284f84af42318f311ca4c3d2d71019bac07d95e32645d31608968443 (by decide +kernel))
    (k 8 13 0x1ce2578a74f51c25a85f68cc72022fef40a006b45a1d560b6829c96893560386e9050035c648f4352d068175bfd29b7526434b4f4b219a9bed251ce512b79d39055d64440d06ea8a85dc637c52280a1d8c129b84876a81e291e0519a1a0c56ad463904cf2af46f9c207ef8bc3cc4629b061e96b880cdd66a34b78130188d6ad3cd284696adebb0091aef2b5c06c66f140ba190e7360b010ed52ba01ba01ad68a6743b54265f18d1a25088f4ae9623fad94af3480da818cf90deb457bf09148b1ac153ae56f0192d0221d0c1452430022c75db (by decide +kernel)))))))
    (s 72 (s 108 (s 89 (s 107 (k 5 8 0x12360e5b64e2596d49a94f4b2cea9cbb9f30fa9c253a0d26d6546a5813 (by decide +kernel))
    (k 8 13 0x7c9ad1264962e5cf944f021934db198f9924475915e2d0b92cffe7373b61c19f38ce11ad9bc46e1e6f3ae464592c9c550b0bcafb284542344a6f32c1b8f47d9eca96c370ea7a16c370eb34cf029155929dfa14b2ac97e8469f34b94c032c46b1049b8acd16c81dcb34cf6bc4e68331ced33da932fdad60acf4b427cab10ea4559262f35765f2ae74f5cd8e8b19a63548b0da47e833db73b2aa67b6e196badc8d6e393b265b559bc007ee7f69cd5539a7acdd3eeb06efd3f040e101b3405956acf536201964b60a946f997cddd1699ec43ac8886aa54b31ba54fd1a1743 (by decide +kernel)))
    (s 97 (k 7 12 0x6b5cf851dcf4ba5591e1c4b14b539eb5da49693e36fe0e0649c3a8d63ecf11b03e2d9596ab91ba5cf2af5259d7d49d417b4659576980b4cc8131be768d05622e8925798d46934434d73e521724b8c18d6936ebac37c4fed869f34e69b4f8e5b4db81c615a2dc18b6af125abae8763 (by decide +kernel))
    (s 101 (k 6 9 0xe572d1a392272d7583a7e5a7433c8d9bc2b22e4783953afaa6961c1665d2d6269c92dcf0f630b (by decide +kernel))
    (k 8 13 0x264cf24917cbb7cd23e0b0c916164974a0eeb04997d58f44dfa522fbc87723c199c93a7a142e404d174a979ac925dda6bd6c4cf29dd0ad5e9b9774095246916092e68b5ebbd72312f15cf6ac133df38009957a345b84678d0acbe153acd628dbe8941916494077a8d3a2022cc78399a4a25d9786ae073b68452a8646fd0fcd19b0d3ad094c3295624f8437aacdf87c5624eb26df21ec5fd2f91a1f00c66b4fbe855351a1a6fcc55cf87e0470f1bf43f312689d20b5c2fc74b8296866332d36eded5a4d46e24f08e8e570f54bf79c9dfb494d0ba192d05a43badf8652824e1c56a35890f31f16a3 (by decide +kernel)))))
    (s 138 (k 7 10 0x2985b87f09592a022e0ef91bc5519a5073e314cae1d0624d47ea87050a938d74be3152b05b2fba190cb24ce597d82de095f2c5e1497facbeeeb3c8d1acbed14af0b4c9974ccb6d32a5913018ef544cd0187e19d77482c57418bc52af2b7c4bfdebb1baf1df6cbfcd68339a7ad0623 (by decide +kernel))
    (s 120 (s 48 (k 6 11 0x159c3d909e0b5061e07aae7a1ec61ccb0847ca69327cb84ccc9bf2d0c400df3828e3972c26a0b023519a40f416193f892af23c575b54d4dc643 (by decide +kernel))
    (s 153 (k 6 9 0x72043382d434820629404b4351e2bde95470512ef79f106430708114bb0999930cd8a180c978e75df2414316b97241dad1ec623 (by decide +kernel))
    (k 8 13 0x228b178b07518e0ede9a29cd5a4160ef171a281755cabe58f11c2c79a40b21a960a75c4f080f860a411680fcfc15235e8e23b1b8d83b8d33c25eab9f21ab33807491097652e7235aa126db118c8683858f45e994d8205adde2e34502eab955488e163cd40b21a966aa70562119a56807c3c5539a90d7684da180c26d1c476309a4702e5a05192a6bcb6da4d3a2380719670ed400d572658c6439ad164b41eaef1212b536a9472b87655180e19d3452a63c362d168e350a0371e269218166a470022c64a2744e1cc60016a8d26f64af3190d0643b (by decide +kernel))))
    (s 66 (k 7 9 0x39b213c5695060c16ae070b76826d840d5996108d72043215c2d5257c8d26a11c450ef4aa80576301c2593ea9aaa3953c42f2cd518e8017880d429c8574301b19f621adc6e91a5ce9e934ab32da2409e9d2c2b418a42a965b424a9d0ec643 (by decide +kernel))
    (s 147 (s 48 (k 6 8 0x4b0784aba0b023152be570b94a0b1fad9e460354b2d560b7866ae374d8d960f546f906a3c4ee66b9039aec0193643 (by decide +kernel))
    (s 39 (k 7 10 0x560e2b60460b4c28e53cb2304420c07b93552d00a6c64334d8139a6c00cb68521e060b71506a3dc9aa97eaa1076087abb7c95f604e4a5b429070305a61470c9366aff2f84184180e33579a9852c1507608751be51392faa0e072990038589028fd6af622ae0561128321a33 (by decide +kernel))
    (k 8 13 0x4af2c9e244003d4b14a9520ec08d1e161028e3357c670ea5d8f54190c54cf595bec164ab01aa5015e8560478b1fd7c97aa0e07ca8146136af7db814bb00a148321eaec16a0038303d4be58b34a0ec08f978205184dabdf6e052ec7aa0c8751b055267e02bec08c95040d944bc92001ea5958bb0814669abcabd80240434660b8c8c828d538071b295e6784d6ad1e0a320c5ca80b5ba21816a35e8cf876ac56b452ad9702b70a81b2c1cdf28d060a40f2a4037488ec619b (by decide +kernel))))
    (s 48 (k 7 10 0x132278e457070309b6046ca4a57d852f96860315a5a24c3b5397ca23549de67d0d47898ccd722336193641df3976aa7190c97090f07ccb5611908c54af65412563e5c2e400d526ff3a59c16d2bd654f06e38286e37da95c020d462b6af14e91a95763c62ac9f90d5bed22c875db (by decide +kernel))
    (k 8 13 0x232c4a7ea70fc39501d91232f90fd26f9468334c014d0518a6810eab953521a4da380dd223b1aa4094f8cf0f13490d45572a0087a4df28d060a40d406e911d8c0f6a9e3aa4094b14a2d0eab2da1dc88146aa341a2807488ec751b34b84573f03a7eaa0885b4294136c14e9a0df2d46a4362eb2400b450022c68cd105c1cf4f07a048ae3aaf13521a960bc3c480df8d0dd223b183071003d48763546835481228a55c0b07755b6d024571d6ed5204a5ea70fc3451bf1a188b182adc10e78913842bc51228d0751b1583aa5058119abf730fb529a8e532007eb6488d6cb4ea86434675db (by decide +kernel))))))))
    (s 77 (k 8 13 0x26412545e156c17aeac7678ba79f349adc61a6a7cd869f01f759b2a1970d971e359ac51a8cec4bbe5bb896ab5c1877d5b9b6d0aaac2986615e84fb94ce7c4955b5305a3df34b8ceb31e0c962f7546e2483f02b65b560e9e8733f091314335868930ae94c78311ecd0bece5ff35a6467b2db39fa25ac97d6c7ca17b931ddf2b77761ad1be7f7cb67b27d96d71eb75839094c151bc7c8b2e56b0de199fd66e6787d6f4ca6b70bfe396e19eec6159560365ba7a1f53f7e9e8785a758331a4d1224d4afa483003582572dce143fc10ec10ff97ff4906c35485c52cd6ea4cbecab3aae8643 (by decide +kernel))
    (s 89 (k 7 12 0x10d9c7234aa9349be9dc6bc192b552a03ee35e966b70f0a771ac4b44fba706fb1b963941b71d1ed929a6c4f4da04c0689c3a77ecab391a64c30eeba8eb174ee8c92b34493b45cad21d6139d8d5660335a9930acd8655ba991a90f436d1d89956d28086da1e8c1c8d0b (by decide +kernel))
    (k 8 13 0x1ebeb77af3326490dfbc2b91e1ccf0924acdfade84b93da5ab8489f8793957a3b4aad6392dd20aeebb4813c3a6d1ee0344f2fc3dd860fae96a344b448f3c291956d37287bba85f8b428c78791a176ac77593e0c4b8e7c617d8c463910e7fa8ef4cf63bd554a6f4dcf51a3d89691634ddd78712c96ef257570d5b96b5bcd114b179094bf01a64c562f62d12cdf1f31ad26d8d28db917c34ed6e68bf4f98966f82773fb49a3bb6544b1cf9c5ec2b25a5f8ef5cbbde64e76c649f0963bd37d9f3a1d8d36b07059d6a5a42ae5e9897831cbd42e644f7a765f16a91291b29f02fb195603 (by decide +kernel))))))))
    (s 96 (s 153 (s 101 (k 8 15 0x85782dd4f47b5c583f4b9dba44780620968306441fb2743b4c7a146d596d939b37203855a1b0f6930e9953ccdaa8c0863589a3c58396d061b40839d2e426ce960fda426db472198d9b96d89a933339b01a4cdb365b4c91680ed6465b5486cc59e30153f99161ad5ae8482ccb61a43e262cabc5ab4eaa136d2c58b00715d2d510fc830df9b0527aaca9b10276b53558b3a1a167b605255921cb7993a6cd95f2bb52a45c5ee13640d2ccfd9c64f05cb655bd763 (by decide +kernel))
    (s 97 (s 109 (k 6 7 0x16b87838ed32fb711a088b22b82d6bc1ad9917cb2ad8697724b262bb9d86dfa1a64c5623bbbef91cdbbfce6cbbd0d0b (by decide +kernel))
    (s 67 (k 7 10 0x26b97e55cf54cc3850220e368b713c9496976e7d56136d2e330ec139e2cc098edb57271c0f0693761c461d8272f8715fa636f0e2f251db15c0cc71b45b89f6b87a2d2eeabc52ffa36916715813b5ef845a7d8cdb57397342ed6d5c76a8954d8b37ad4743 (by decide +kernel))
    (k 8 13 0x1128951a2813046a07ea3b8af34a8c09eb0345a57a254679a004cf30320df8fd2a5cdbda497fc09409da6064ced31782d0d0bcda5378303c98ec6804bcda6de1499f29378192aa6c604e162f06860d00965db8492fe13c3848928c676758cd7a4575e1c01aed6d5135ff61c56b92ee87a8a19e4f3633185375cbdc06db3da70615d01af1cae1d16ad1858cc22496c4b672e536761c57e929a5de290ba19d755f2f289e7934b92164bbf5b3d565cf73676c8aa7312dd6b3622b0a42f87090bd128384d0d4769c3e3f4cf1577ca4e9c4c5d8c09a2da5a8fd78354b6642e9327e14a499d8df2851592a2db198fd46b81b73 (by decide +kernel))))
    (s 89 (k 8 14 0x1d5cf2b83c53602c0cd6e2b8d6b0cdde0b03c1b2d4253d2727f2f96b7aadcf2fd545be371caa5ea7a732af466904d3ff8e8596d2bd869121669b5cf9f4f425e7f35cb367c0b468b0336c5f57c311499a55ba1133367d9422caa6ab5af80ab32c26a357ba9d32e75fdf1e4fe5f5d75b33e4d24bf0228f1e4ef54185c35bc31a74fb0db192beeb4793f0da34d4b058db77f9fc5cdeb2c92fcbbeabb347ab4aecef3759860ac72e76fd1a7c342d6ba1c289eb445c33c7e2e157355c0c18edd3e068c6b (by decide +kernel))
    (s 77 (s 107 (k 5 6 0x12d0bfd704e432c3f522f8be1aad0c933e254a5364b5370877a3 (by decide +kernel))
    (k 8 12 0x62a70c9f3b593d4e310ebf5ac44e117d915a7455a2d33e2baacb314b598e1414168f6e725aa2921cf0765d24f3237cfa990b32764b628aadf64ccb2ebe5911a7cf92e2a737ea4dcaf1db2346eb54daed73cd2a5a7331b570955ad9b36ddefd516cb6c15b3747bc482b66fc832a5b1359b35e2337fb4273d2548c7f5b56537d2a7ad719b4df5fa54f7ca853d89967eb09d99cc3a9c83cd3eb7965521b60b6cdad369a1461f6205e99337e68a5e49f2d6fe193fc4a8b5dcbe21d956d35a6b5f9b56b65354f09bf5d16f4cb2c7e2a9ee34e76ac4592c9a6f49c6d98cbb5222c98db3f6abc71a0decc1605a8f07a3 (by decide +kernel)))
    (s 85 (k 8 11 0x44cfe8bcb9460bd2e32eae3162def930fd274a7369c2fdba9169e15eed527573d6d31e8f6f751ffd6a5189857a5d96d5e0d34b0c96e9056890a127e9c9be712f15ce8916f0445e9765a2786831dbb9d252e76853aea5698e2b4e989852165cf86eb39f5ad6ba3bd3eb6bf16fb5ece7e9f0965ceb25ffd24a1edb5e81e5ff7a5adf9957e3a192d6da3f8d16cfb5699cda6733d4faac16acab29a67a0d166836eb7cce7c46b9c0858c4d329ce0bd2c469a54f2cd0d6b7ef190bd29a17a3 (by decide +kernel))
    (k 8 12 0x8f08bd008da7c1baa966d97870cd2feb6baad7c36af94d361129b7858cbf6236b759c2bbbea1e36b8d1a5dba88fc7f70d6b6ac0998ed4871826ed9a36c80271b642538dafde14a685a2dabc33e156d0f3aa6c09e0f36f64abe6558d9b22df64598eda382d9b5a7a9a51fcd9959f8d16697230ceb17856b293367d35a9b3e7918ea976bdb58ac87643d2cdaefc7435ac974fa183681e7029623bf3f65ab162b21d864b3f598c09957a3 (by decide +kernel)))))))
    (s 165 (s 97 (s 103 (k 5 7 0x351386da3f8cd69854b96c369871d8d172c55bad1bc0b86daad6b (by decide +kernel))
    (s 83 (k 7 10 0x10ac793c36f9ec1cb767d6212d2e63ed1688edc62b7d2e58ad0a72d8ad69a5cf830c6b9db3f9e6c5e02781dabf27ac3409d508ee5586813d4dd1d5578fb127db69586e5e395aa9fc23de4e3ec49ba86e4a554fe12217c38ad16d5f0b65f0134513e52235c907db804eb6d9f49f68b62b2aaac29e2907c9f22d72115587305fac9c5fb8663 (by decide +kernel))
    (k 8 11 0x6a0dc33158a50bc00cc5679c0c5a93849aad77942451d3622a6795bcf255a6706e3348662ba069555be2ba0eb17aab72cb62d498662fa079610911d03a7492bd8b2a69934ad457f47921dda705017db8e8f60c55014d262ba04ba954db16a4d525b58bcbb489e5503066ab5b8dd5530c5e8588e18bcb887d0ca9d572b873c956ea55eab452bcf234b5f6dc3d842792ad4717298a72d0b3a73b7ead317a17698bc32c31ad548e4dcab1668c515e99751ac86795be9255aa6e53eae32236499b65c7972ac3c1b17c3 (by decide +kernel))))
    (s 89 (k 8 12 0x1a4f6c0c1ee40f5cb1dc619e19a43357b8f736311ac5e96fd2d7c3c198e93498cc1f0753499e45590efb6bb7e2f2e1925c12755c7039503c5997b1352f478933e8322bc47098543cbf7d94255aa766b9d3fc6bcf54a8e0586594d02abf83cd8551a9657966ab4b1dac404859b3b7e90fc269d7625aea9b574e05a96135680555a2a7cdeb98da0554a36194d1cca98ebb13b3e1ad74305ba14f6492439aaa962ccb3a72a7e9e2c5752e783b1e2512e7ea58ac5d644f95599274f4059f0c6b (by decide +kernel))
    (s 101 (k 7 11 0x4278f7ca14052cd340121fd6ef14c51ec1a155c243de2d499aa962cc73b993a812e2485ee58b850972cd1fc65595359b2707c0112855acd13d66893354afe351a0f544bf80e11ef5a3746c9cb6c67d89379b30a7a34dbeab97e461ccc763 (by decide +kernel))
    (k 8 12 0x2b1979a9dd06358ab1033c3aac3d6d5a0cf0dab55a65678568af73867871b572c33239a8c57c247636ac0998c33812bc237a1e1abc4ce36f96b943ad46504854cc4f0625e8e5227f1d8f32c525c5a3df04a767b563b487e25c4ac86b64f918de0e4e16e7627b27c8d6bf752d8f2cdaad3562cc49e8e07d973f9d726cb1dad8cb8abda2ccdcf8cbcd9bda8e3e0c347cb6add5ce43d0add413a7eed2e09fa4c37afc63952e1a0d920835bf21da0f2d4b47091ae60b25797fcb2b79b0afaac76c6dbac96c17a5f8e86a3 (by decide +kernel)))))
    (s 177 (s 84 (k 8 13 0x133414ecaa06709335c39501799b604633d51c0f192aac0c5745051c257bc01523e46234a6ea5dfc29ecad6e89bb5f6b74e762c1a8d1c2a04625ee4a896d55811d2d2cf07ca0cabb004ed556b5eb5a8dd5ce4dcaf508b45bc8f86d95d6d7c0cc6b9a3f9d13192d96a952e544cb5f41c75bb955a33e01aaac1a1779aa8f02976086990ae45d982972c46e46f61987495f8100a98b1fa9777ac7d9a5058abdb8d52e3815fb926f73de3b96b5c2db1c5783da3c828603 (by decide +kernel))
    (s 120 (k 8 14 0x1732033c76bcc729a571e2f08ad3289377231b5635034717b2a7a0dc55adcb31b568944f0c4883752ee279834891645be97e3a1a8c3300b307c199f154e5ca1b64bb8d6430dbc036f05cc102f1d860d939755a6454b9f299d03262be1b730a62a5dd5317f0ceb05bb9b080b98cde1cbec068b79a0d952a1cc598e70102a6b34038c36f0c94a907592292c530e3452b05cbc382dca8834b667a91620e2d521b41914a5c59b8e143d1e257a14260153c55bc1710b37c95ec5e307a9f12ad06c9f522ec623 (by decide +kernel))
    (s 138 (s 97 (k 6 10 0x1d456aff67b8c76910ca2ba02985c125bcd4ce56ca24f948bf0e2ba014d1a12fb3cd5202ef6fd8bc49f03ade6ca82d723d3b7da249bc244755b295f80d5c98928f63b70f918387a3 (by decide +kernel))
    (k 8 15 0x18b17a0444f26f27f48b76c303098b5b425a67cff5d9f3ab33213eebc1b0d96c24c502655e8c96cf6bcd2a37ce4ddabd1c29244be8c6b81f652ba3e38532e38522d074944b66d13a5e6de271e6dd222f470a2797799ba41b69f097e3a1a8e150051a79409c2546798182fab379a2adf9eab0350ad298930504d02afc63964a162b41462588cc6e2d92e6061eb772aa1697303068e515643b34ae6060eabd1aa88d92c71ad95479d952bc66c15bb1da5423ce5c21dbcd127852e8643 (by decide +kernel)))
    (s 147 (k 8 14 0x3b32713c4692559991ad965389189f834c891b3f099f4b2af4e693483416f365d605f64a859e9c736590d12e4c7ee5e73d5f61017345aba1f73d2aecb4cf0c062ad789e095216f0d5f6ffa533e4296676cdfa873874adc33f419c8a820cab0754db85710092cd217917633cf1e00b3c02f50d0b11e22340d22d56435458674ed7e315e2358b314b8462f01a176ad9f7187b2b5c0d4d9ff273e8d54045665c0c54d227c044318e4aaaf7a367d01a40f31e8f130807357f34977c7db67f8b46e34510692c90d6bada25e2a9fa5964bbf042e86a3 (by decide +kernel))
    (s 66 (s 192 (k 6 10 0x364c87263848949ed6c9f0655a325aa352e629bbcaaab464b6590c068515febc742ca6f0b188e964f2561b67d04268828bbb8f948b8570c0629d0297a68e8440685f299703 (by decide +kernel))
    (k 8 13 0x3c8e4c7091293a264f832ad1e2bf71db274a657faa571242c1b188d9416e8ecb7254b48b042f860304946f2e60d01192d1feab4659b2c86aa35cad43547bd30c8ded42cd5546ad45665e2e09690d1a1703856bccebb64f0e0cab463b4c8ced78d02edfc0d68e066be730fdd28579a606ab410b3499ec623dcd6fcce22ca3355a321836087a997a761c682cbad475a8dcb6e183073c973d1c31f6792efa336a0b2ed6e51d30e1dcee53a2284740076fb (by decide +kernel)))
    (k 7 11 0x34c0d3a89511de315a02981f28528f09711bf314e834a14011a3414694f944e4b4afb004ed472b5a8d95190d5e08198c76a129cf303d382aac1f07658812c7380ce340a22863b6051fcd243b1db55e8c870a5c448b9d01aac36ad614eb320a941d61b783831425f773d06f0784c8d18a2af4603 (by decide +kernel)))))))
    (s 33 (s 189 (s 66 (k 7 10 0x1e61797835e04cc6797ae6587b3e070ad2e70679f3956a370e55e71da24e07a334a1090d7f52bfc7ca6311c28de22125ded6d2b0f87430c95590831cac28d6ec0cdde2c81a3d2afc7a3218ed725bed240abdc977dcd97ea350b62be1a161b56982c67973d182f9477e6484dce0603 (by decide +kernel))
    (s 138 (k 7 11 0x1946b8a88b9c399ad3d939312d66cd69d554624d7387ecdaf409957a725a5788d9673a381f8f17068f7ce55e9c6a14b9db6b72ab93f1d0c867985a87d96792bd68c6b5797c85f0edfb55ffbe1438d5cea5f55ef1375dba3ae9f65ccc6c5e24d52ac2bd8686d72d6b8163c603 (by decide +kernel))
    (s 156 (s 48 (k 7 12 0x4de0c78363855a60836cf93aab302cd3001d00246e309bc18f06c61941d240b34c0c646e31bdde5298016d22c246d9b9c8130c5d123da9ced01307591cb6e57cf6ad59168dac6d8f6c14862ad00d93204629d44946ccb494168c1480640609119af108d184ec599afaf9f44638a95d3f80acac8893238986b5b (by decide +kernel))
    (s 30 (k 8 15 0x134eb8ad0e152c6d9608364c932586c5c3e7e343e22dac4c37182908005bcd1a32c0f1ca91eea2182c9f326598f525d933c2abf1a00775b055ee0a40cb355388d1231ab52ed54d5fc6801f2813881e36c1b382d5ee375da62e15820d068172db86cf1c9568cd285604629325e10d668517eddbc4205b65b62f6a35495e53426b86e7548580c1314aae381896c94828ccb158d14442b77aa01a17ca04ab14e3819b6f3274aafb8d9a0668a560408337a51177b529c7232533a044ab146c36cd82af7b58a32d128505231a0485fa206b5b (by decide +kernel))
    (s 21 (s 90 (k 5 7 0x19a4b678972ba75024d96078d56810c12d54fff1ca5415fa542d663 (by decide +kernel))
    (k 8 15 0xf3453c7d164434c8a97331b4fb8603651a7cab425eb03f1c2a2e8c423179466334a2ad729bbca9ca9518b06c60a35e8f391060b034016ea3ffd275e2dc78db6cdadcbc0f0a79904c8c893584d649122b224acb2228bc445a6c10d73c503cdb4146c3b54253d805d00246998ad103719b6c26b1fe9e262aa7183632db04839550400be5b571daa0d7205c4d26cc58c6f95b2837ccd3071ba816dce1abdcf0ac583630521a00b755a41896d520d8d54038d17401663468418b801066cc1605539d15c98b6531636c92b0d068aa00b36dd25eb87711aacf142c9345a2c0cb07428db372db (by decide +kernel)))
    (s 39 (s 90 (k 5 6 0x991af2be3555024d5633c2864305e512c0863 (by decide +kernel))
    (s 54 (k 6 9 0xa6a95c4635c1449aac1fc6ca35a214b965f8491ee864359b0228f224f97c76419e180d16c0654663 (by decide +kernel))
    (s 78 (k 7 10 0x729509e002a354af0870b56904bc5602ad60319b2be3120298c876d2ef2fa9f02da3d80c2764b44e35c492be335d0433501f290506336633554870b785900d54078c1449f248ea0c6d9b (by decide +kernel))
    (k 8 15 0xe6f1c8f4b6cb800d336bd118d3c7408f581f8d5445aa8cc7198515f198d3197ec132b0df48856ccc14160b7222d80d7185c2605978db0405539d9483160d8f330483050512c80168b29062c1b1a8d5083c530400b09ddf754f7dd32c92e0398a4468fac9345b66f72e7b08360906b902e26b171343ba1514307a8e132db3631be56ca0db2e37502c14c91fac9345a20444c276dcc668289395d3f8c14c683592c590d0682ab301896c144baaf8d9243050522106e48c7ca80d789c6033672db (by decide +kernel)))))
    (k 7 11 0x2e51781518bc6a9c78a62c6ca01060a400b870e55a785b2d04334d801b26408e1265033597fb523a351cb6d56111c05551aa578ac21e2ad6801b2864066921aac0d554637b461ba20db2a178a40b99ab900e48d9b286406b9e221b2606aad4b4a36cd8b3 (by decide +kernel))))))
    (s 147 (s 48 (s 126 (k 5 6 0x6913865080699d06086198bc75c5036572fe2e330a3 (by decide +kernel))
    (s 78 (k 7 11 0x39ac972e15105b664b4c98aaf9ac66f150e5c305c95d6d9432036490cd5472db756491233650a6cb6c66bce5659b4562d132d122ed3609aafc66729206abe6b19b64b972575bc4b690e00922569472db4491fc3294e15a60502d3649b (by decide +kernel))
    (s 114 (k 8 12 0xbdbf7ead1ed10e333464053d51af7b7eb51b3547b441335b333c8d503014c2778fdea366a8f6099bf171b33353014c6f74b55f4599b2a80a649b6520bb4076ab4a34c81c84223f581823f84505184edf3599c6c66c8b55c3331bde06d1610182a365e50190809930a309de222044d2e58518def11100b6a8c9372db048e0026f0b080468a0293204637b85cb698893775b (by decide +kernel))
    (k 7 11 0x34c063e54151b8e5482802c15060d8e558f453005aa803551b8d003631bdc2cde8f07724d16f951e48401c9e2f3747f5b66d06ab2544b6b64ab18b24deaa555604198cd3014c1359a6f4a04d56cd741806623429e06ef6a53cda3c0cc1214ed371343bd12b0c908b6a8e5b63db (by decide +kernel)))))
    (s 30 (k 6 10 0x18a5b772c595ec36a90b01e280b18a162334b1e6a8590c72ab8325218976a69566ea65204b650db4342d468b5f678d631592b51539f4703 (by decide +kernel))
    (s 21 (s 114 (k 5 7 0x6d03c2972c887092a11b0d8203c0cd411afc046a3 (by decide +kernel))
    (s 126 (k 5 7 0x6584c29576007ea846503553043074165c6a3 (by decide +kernel))
    (s 150 (k 7 12 0x1938d56e709ac5836305200586506c963c1b183400fa1c68a05b2a8419b335c544079b55b8ed2550083160d8c1480160ab4248300dee5cf6920c58363054e05865066dba5425161f5db5bf069f7478398272a8bfa8541ba3726d9b (by decide +kernel))
    (k 7 14 0x651ae24ab19a190c36f001f2ad0940f1a2f1f4085063a1baae4ea6d1eaafcd057299afac56d161b683f44c2dbeeb44bb5c765b39acceaaade297344a5c70d2b11aadd0a8a72659aa8c29da6e13600e24b921a340c28cb367c540da9a241340861b7800c322503c68b6233614663badc3c4a06bbcdfae7359faad9b6c75747b9ced489bd99b2da9b65ba3d89acd8537666db (by decide +kernel)))))
    (s 12 (k 8 15 0xd62a4b1c6ab71a29a7866b2454d8bc5316395506a4302c14020c94ab4f092ab00334f1f84d9f62b01b68fa00b21b0dd21556657d811aad1e84aa65c0c170893be5f50c5409c68d472db252ad3880c95f6007090ac4cb81aa982183a155c6a342608d71ec88e1b6c8066a01008c96d40703dc9ab9c09b9ad357c65f70c11d6996ad46e5b2da5789cd2b40329a049421e279d1c0c720e8d46f34686ba086aa035cb2d00e683c68aa0c775b3489e04e488035cf11821aaa8d09bacb7dcb2fccf164429abde460aab55b8cd24ace5402882dd98b3 (by decide +kernel))
    (s 78 (k 8 13 0x8a019469b2d0678d15418cf261f2c35cb8db6916d4c83a09ead78035c48d94cb04bfe8aa199d930ed36abaa45c522a8a1d248925bb36580a084e6407288880396daa91c05e439e345506309b446ae304bff64cc61da6cd4abd13022c5c6d4ce69ac166ae5c93b36580a0816d5a01cb6cd99a91c032df18298dd4298bc12b468bb4db286406c9218678a06b951b53c71819055a0a396d84d1aff4c99a66609674747bc4cd4672b0a6eccdb77b6336337c16e525794a618c96e232c28bb4dc2041ddd6c3649a2fea5b7299a701de882beb120cb0db536cdcac256807634a8868e851a13 (by decide +kernel))
    (k 8 14 0xb9e391e14069909a804634db68325f36d66073f1aa885063a1b443342b55fac06b0b6f98d66596ce6f5332ab78a344acb6e2858265aad051853b4df281c4972437c8540cd4c28da982881ae6a438501e27c60a63bad82d6fc0948a835feaf6f2f5747b866f6674a6365f6560b59b0e0537666db95064e236c86439d100d92c790cd4c28f72e7b00a279002c32834510c5a36112400b44ad20d958b00d82d87c43b35558399268bfa6cd8c6c16ca88f1988cf110cb6af168066cd9402e486a3508ca066a61466db75b0fa9c26b8b0d8b8cb24d17f48aa089b7396daaf9c48aa43f573c500df3caa331a13 (by decide +kernel)))))))
    (s 168 (k 7 12 0xced5c76b35e6c169734292c5d06046d86ed5eb97c030520004396cb3ac48997199122d93958b3b4c2bcd59b4c439d5622441ce26e562cd76c6622e4cd07372d926c66bcd12d5449f8f4faa8cc70b4734e8c86b5b71af9acdd5aacdee38999c66a57045aad11c595a13 (by decide +kernel))
    (s 180 (k 7 11 0x429518f06c682f304e365a0c02d92c7836340e0b681649b96faedd0d98cd9429b2db19856e5659be520c5ca99689170a47f85692992569b26060a05926c598ad33c9124e88b650115aeda3d79727a3c50a71a13 (by decide +kernel))
    (k 8 13 0x1548a2a8495f74cbe09aadc66729224d8b7e4d1fd120414d1308056d560e6ccd53600902d6f92993014e92e199926c668af57f54a0cc268105306ce04816b68b5ebb7c7893ac10a64449bc6dbe6b30319b22d59cb8d99f29500b8205ade06dcb739b6ecbfd29998cd43a97562a6340334cb2d31e80a684e96fd1e7009e135c68d9681614de6892cbb59b8747b45852e00e17439315f18298d99b2981a7abe16f5581b01532c68c685346b066603426f9ebd5684d649618d1af298d078d6b7c9b6f98d9aeab2d8246bd86c16bc8aab60bd76c896058ba30a65b66fe2d560e30caf159958337f80e6ccc9372db (by decide +kernel))))))))
    (s 201 (s 120 (s 156 (k 6 10 0x7a4cf007282828c7267c5a18d10e142ba665f7e006295bd181b325599a5fa416c0e5486a58ed4be69c50e578bd182af7b532cd3a701b260623 (by decide +kernel))
    (s 180 (k 7 10 0x7a8268e472e68b00478e56c09d40937c8104465466309a044ae3416580d92bcde54b16745d05a14ca99a60f34c0d66b2df1e0dc6f344883d1f258edb4eb65acde8f364c3931a0337559b73aafe030a7c3 (by decide +kernel))
    (s 162 (k 6 10 0x1571244df35983875d2e1e143a6aa44051746a5e24a9b16791a1062c60ca95fd9a9be752f07a355a1b8d336bd319641be01263441a2d9e600b (by decide +kernel))
    (s 171 (k 7 11 0x2896bcab46f92bec08c33c7652bf470a94d94afaaf940980c369af0ec8442dde55a32182eabdc7323b532d89825fb19a15aaad70a03518a628b21b7ce5972614e140506f15ceccf4703 (by decide +kernel))
    (s 147 (s 192 (k 8 16 0x3531613254c102c1d3807182830787a9622ae04ea83706981c31edf241953429bcda0d86daad925c3335550aa43c573e800c422c280f7688a0a38cc0db98662f5d31ecb630255e0830cdaaa85bf3225ae579ae58b18d84eef21479b41b0db55b64b866649b05b4ffadcaae4d94698ded49c2d911c0064ab46217275c50355110a03548110f73620613b4c91c00ae8ed78846ab031bd93345806aa30540238523c0ddac2828f544613b72dce7a9988a5f3541b71a4477cd7102e30a66db (by decide +kernel))
    (s 186 (k 5 10 0xc9d3d909e3b74e5dcd787644301ea271a6ab47fa5b41bacde3c57252da3d6bbe063 (by decide +kernel))
    (s 132 (k 6 11 0x2ae7b0a02033c5ce6695419aa980a625bb4d0100f1637b16ed93ab6ff149512a980a74b6dfe292a2553014c6f64cc66d1e662a980a66db (by decide +kernel))
    (k 8 13 0x8d1a5eda3ddb7669c506d98aa6029ae5cf614045a58501031b5dae7b0a020936ea8b974041b6dcb699238034e8c4465c40d144b13c50336da648e0340855818dec99a648e8ba364c0cd54789e211bae2e5e3c582d0f13c42300de3014681037b01aeb41f9ad281d014cdb62cf1104b604be5219aa8d102819b7e55cf614045a5850106dbb4b0a020036e5bbdb4494c99acc6893405301aeb35a518d12680a625bbdad90a744eb35a50dec06a53266b07405336d8b3ccda2a801a042aaac0d42a90cd78806200368aa00681049b6c913d253cd97db28d31bda93 (by decide +kernel)))))
    (k 4 6 0x852380a5a24d76f8c1440d3 (by decide +kernel)))))))
    (s 66 (k 7 11 0x1e533c1af4c8966386112d1327c19e4abd1e2811285782d1242ec08c1dcd1cb9c2612b59a4c635c3b23488f14496aef148b33da55e8c8619b117f9f1448230c9568e13659e4f25598d8bd0be180d9247dab7007650b64006b649560c5b2e0038ad1ca1c8d3d3a3c28c852b42cf4703 (by decide +kernel))
    (s 138 (k 7 11 0xc983d97a88c6b8ac278bd52ac4e7962e57be607a355518932535d20215620f367d3cd5ec735bbd1c0fc7aa79627aac41a126b9c3c0f1e9c168d0464b6589629751af1c287196262eabff9cb3c2afe5cc12e3172bb2addea8e72f626e4f46433cacdc114cbf5b29e60757b65a7df8d95c947a2f1264b02cba1b47f3ca5f199b373f0a74bf5d5ef8603 (by decide +kernel))
    (s 156 (s 48 (k 8 17 0x41588e854cd322038c135d1816795498ec6eab48309bc18f06c6d9e0b4c107497556605da95f0214692371cb6d5609680df168e62336aa05b2808acd3c364a8818b305623a1573c98b1aa9802c3283552be44071a2c280cd5460911c4d8292d18b34c9862e0c8a054b24b0e1e27cb2aa8a996de2223160d8ed56907497556605be619ad15860b406e396d8dee72c00b6916123d506e9404c373e3448f6a57ce8b56450e8f6b1b739da0260235848e5b63db6cd82881aecba140936581e34c92746258a7442d0c86837142982d720c8c6b5b (by decide +kernel))
    (s 30 (k 8 15 0x17275cab84d0a58f12ea14d06c99264b0d8b4551000be5be7e343e2bfeb0dc60a6711ac04b93a2a81065c24802546bcd33e3800d52058811c703bad82af73c9960a23448c693224e0d5fc6801aa409d5c703c6dee5ce0d8ef3bc1820e26b0da62e557805cb6cd3a734a15811ae46f325e10d0692e042b2fca35495e79abff1d0b0182628f22d9c70312da289f89042cd50f518288b182628f2e3819b6d1da949d3aafe20cd14ac08d7572f318337a51177b529c7232533a840c36cd82af73c99689d9b05c8d146b05758ae2e06b5b (by decide +kernel))
    (s 21 (s 90 (k 5 8 0xca35c4853034ea049caf8d56334321c25f89753ffc052a95e4142d663 (by decide +kernel))
    (s 54 (k 6 8 0xe5950bb4817b4d9e25e0ec7650aef72b04305b3ec9071f63f9c7a01a1a8f10bc1235c56640b4703 (by decide +kernel))
    (s 150 (k 7 12 0x72dab8cb3b7405daa0e2693662d730a5462d530d56e306c65b7182d068b01401619b06ceea83d560e37502db9aa41b1aa8164922e5ac341bcdacd4fa69838cd9e268b142e132ca6a8f14272f8997d59f5c66407324d168b032c7245a14619bc55bb9747eb4439d11942a3366d9b5534d8119a6c00f72c5600886ab0305547f62066d0d4625b (by decide +kernel))
    (k 8 12 0x651ae9912e14684594ae8c869931bc301aaadf604bd607e36500b95a2ab0436512cc6c5e5198fd402aad6b92a72a5462c1b198d72028d341a2a881a00b55a3b01ffe97138f1b60aa4a9836307401653507496141578b71825463e5267b1bad0e27196d5a20c1d005866f95b254d55e689006e3ccc120c160016dcd56af622af59b183a00b2da0a74d68832cf102c3719b3555c9d188a9964cf63053380c56a068dc60b678298cd74605b28cd51a0c4b745b (by decide +kernel)))))
    (k 8 14 0x4a5960102a7062f72e306c6caa106aa27c050400b252ad3c2d968218064c811c24ca066b2ff6a4746a396d84d0500e36531635555506302d95420e8b6ab088c3203c4c9784364c0c33a751c2270c80f15a88b410d930355518decd2270c80c84055519b365e501b2486c9818e56946d9b1672b64090bc484635c94ab4e22a6e9e07e3f51af0b178157b13cacad1ef46aaa3126290da09e1d0c325de168f649b2adde8c86cb0296cbeb2cc6f0e16f8d12fa8f09301f6db211e7655024d5797028ed761923e1e2ab761911aa455f0cc64fb (by decide +kernel)))))
    (s 147 (s 30 (s 54 (k 5 7 0x1689c80043c94858b55189699d0351503 (by decide +kernel))
    (s 0 (s 186 (k 5 9 0x2148e03c0d015944b93808bdc28b7b004aa03898beacd2945537d91ee576b (by decide +kernel))
    (s 180 (k 6 11 0x4cda0f9dec2dbf297155b3c91306dae34ae52e019a8da3d592a65a12aa8c2980d46ab6e37ca83256492205364c9c00331665360fb5d2e5446b091896c9ba62df32159caa85e72db (by decide +kernel))
    (k 8 13 0xa6c1f6ba5ca8062db2070591ab3952dbf4c24625caa85e7a943e09782ae04bb53a715d3178a1f04c4a368410962cc2696db1a0757202e97898bd571a95da833c728298a98aad8b37660abde0972018bb5a025e30146244799b72ddad8d62d940e0b235672abcd574b860f11af4c168625cb6edf7089c7274a35ca881ea56887e3020b7c8080c5c225caa85e7888b5125e28e95440dcb76ac508960abcc59b539cda66b065a853c4a03155b7668aa0cf0511ac04b9182af334a100d1d3c0e5b757b (by decide +kernel))))
    (s 108 (k 8 15 0x1b85da5b6dbb8c1cc1fadc68cdb8db93bc8275d86f5686a56bb6db74b55b042982c1e69b1018b5e6285be5094096cb0112a372dc26098a112d782cda9ce71214eab031d9dc768f85fac06dc7f16db61cedbabb6e36e4f120cccc83aec372dbabdd2b0b6fa355b64b84af16127b806653587d05324d1edb41961b29ac0870726537807307eb96db2802da431c896a016062ced368a0205a892b14781b (by decide +kernel))
    (s 186 (k 6 9 0x2148e03c0d014144b41a34430117b1db60d303868a05f57a92bcdf10757894c8f72a088f6b (by decide +kernel))
    (s 114 (k 6 9 0xc601aa8c544785d5db6db01b24e2ab6ea2029e66d106c6c404825b73901b85b5db6dbc4b8aadc2c298c29b2c08cdfe8bca36a6cb0276a8e5b757bc45446b981ae4caffaccd4781b (by decide +kernel))
    (s 150 (k 7 11 0x1a44e03958808868d08bd7f946aae206f36e3f536f374b6b75b6d3262ab7cbc101a5c759b045bb10205d8b0de1ee11380e56202219ab8bfcab17b519e60757b6500a94221aa8812d5680b7d18bda8d55c40ed362b795015364b168aa00b9dae5dc781b (by decide +kernel))
    (k 7 11 0xa6a1e0b020b055e719402583ca75dd71317a95a21e0b020b055e6aa07a012e96eb898babd84d15a54b1a0448160f29d7c4c5bb36db44c2dbe8d56d5204547095aa64f700ccb20b974a230561853b4db8d4bd56ab66a0cd54c05371a97da419da429aa91556eaf65350f825e315ad012ca6a1f04c50896b95e757b6a60351aadb6d7095964439300a683642a80e0033b4d8b3 (by decide +kernel))))))))
    (s 48 (s 78 (k 8 15 0xe6b25cb0582e48e6b25cb0582e4aaf6eb7070e7cd2a0cb6aa80b9836355e2d1e222d140326068d051e1ed544326068a8eaf72db050488ec813952df8292d1d16d548e0069790e78de698eeb62dd6121b3951985365b6330672b2cda2b172a65a245da6c1355f8cce52409aafc667292abddb74c6d96d3262ab76199394e199db74c6d3e72596c1aadd8664b875cad99e1ed9480080a2af72db39b91fc4906cf2634053dac491745b1ce8a644946ccb0355bc49139724993119bbad9cde047f0ca53c4a272b5a60502d3649b (by decide +kernel))
    (s 114 (k 7 12 0x17b7ef1a6ad1ed96914decce14ce14e113c005472db09b59f326ccd466c8b55c333c0d8a89e008d20a3a2d86d308d968bc3badb2ea80d32a311baa34f568f7aaccc10a799b952002d5694781b6cde26abfaaccc10a6cb0106a8e5b789aaf8214d16667375439913325b76fb65801951d16e17265dad8aeb649b (by decide +kernel))
    (k 7 13 0x6b2ac5ca905005ca9aa8dc669508306c66980c7828164a00d546e3400d8c6f74b61f24d160d3fe8f07307eba1b65866dc6dc9c25cb83f5ca9965621073a284cb054757b24d1f619568fe34b3e8337262b68f0738531f5da6db36835592a25b5b2558c5926c36d9157c5438d1540167931630ca0d3255d54038f14c0160a833c98b18dee15bd3285b2ed6c962c93745b (by decide +kernel))))
    (s 21 (s 54 (k 5 7 0x3944fca031284ddee56087a3741abb330aa6fb519e42b368112b538f4703 (by decide +kernel))
    (s 114 (s 192 (k 6 9 0x216c88e0201aa8c26f0b080468b035361028e15008cd9e222006546cb025407598251b734c81c4404c98519b34c81c4400ca8c336d9b (by decide +kernel))
    (k 8 13 0x450100d547088d10240c419b45100205a680851b73c601aa8c544625bb2eb9ec14a8083664a470100d5462a23450100d54621b9a28081bb6828d5361008c4b765d73d49850106cf336a906c6e00912838ca06218daa5c0162836e60d9d8809c02a0cd9a2c40d8c140b4025b96de307502a234cc05021b9caa81031b9505aa3e5402312da6602815119b3a2d9291e02800636b308d724780a000a88c3368aa2000c5008db9da5802d0c54466cc14d486015361008c4b775b (by decide +kernel)))
    (k 8 13 0x1a97731b47e1d911e14074a55d009c69f2ad0940f19a4869c4283182ca02af622a72a74c6ab7183634ce83005b2a841ee4abd66c68ba00b5500e305419b304d6af622a60d8e574e9901b8d33a0c0160a8300dd16cd41606382ab71c2b160a400b06c60aadc4969060b02a9cf2a54c5a28160d8d95420cd99ae2a2012d56e3b4954020c5829002c1b1e2ac2bd6849420c03649a3db6832c3663439e17557076e4e17eb24d1e63439e17557076e4e17eb3678924d178a178932ca68928c63785d7ce0edcb9268bbcfd6dcdb372db (by decide +kernel))))
    (s 12 (s 78 (k 7 13 0x95e27e50192d0221b260639d0a345000911a8a9ae4a3da3b7d9a74e6911f280e329421b2606cb743528eaf6498a60ab432231a633cc950225da14a3da33cc950225da14a3da300d9e64a8112ed0a51ed18dec9244e2906b55a33492b324ddbee113864064193035551d5edd9828244639b2c92695101c7a3a2d9274f64279aa6746430189ba5a41e3e520a0c775b (by decide +kernel))
    (s 114 (k 8 15 0x1324701088ed40f0365ad4a385b2238084474b03e540046ae351b534c91c06303e50240a31511e66e95158bc5c60d8c140b0541caa810d970c40d8c0912a741896e56d34147088c037ca048172c5926da9a280c60769a0a3e5402386e9c22b160d8c140b6541896e5544223366d96206c6040a837049bccddbed338c0d3261462a23a2dc2d911e002a300a9b0804775b5cb13806c68aa00b0541ae5881b1e2e345500582a0c4b6a906c60a8302706ce54842d900cb6ad28db3781b (by decide +kernel))
    (k 8 14 0x3592c413501d56e365804117866a54d8b06c6aa27c050ab408605b2a841c2d911c022a2957a311a23849940d1301b686a34c91c0064822957a315622bec08e12650304540a8639d0e351d5ecd4269af0d8b0580c4e306c68980a1548605b2a841dbecd64826a2f0d8b0500e306c6aa27c0506a4302d95420eeb72909ac59e4c58d55cbb8de6a0d1300d4860a8c0bc0dcb6cd412a3176a57aac0d44ad1e62aa01b8d9594c7634c867ce43460a6302d5442aa8d0745b (by decide +kernel))))
    (s 78 (k 7 11 0xe52a13c3c503518a6b1424c0689625e10f94a84f0145a6800cc698dadda3219b3e513800cf140d56828c168e4336dd2d0ee49a2d7322c37f571d33877b0c49a2fea869268b0e057d3b30c81c84050d4eaf74363324e039fd5e42bbca50130a2ed36d9b (by decide +kernel))
    (s 54 (k 5 7 0x32e2fa8938182a3e55025aa98f165c0060905a1d92e4c643 (by decide +kernel))
    (s 114 (s 60 (k 7 13 0x451002002a365800a8d96002a3ccdb2c050d4e86fd511125b757b450100402d51d16cd48e0195418eeb6cb0144ada6828c4666e86fd511125b68a22000508a214400199b01a4450652dbb7da6601aa8c4516cd48e6005d6c0364a470100d54620d988da20a01a14d4c46d14b6c1fbe8b10af036d9b (by decide +kernel))
    (k 7 13 0x85b22380c4478c0c322419566a3252380844703d6c8c28cd9a280108951e2220064494757b45100144a885157b96d82c22346cba2da28084470032a3c0d9a91c04298eeb64a47010352a384466cd14028108a2002896dcaa8112a2144b6eaf72ba95188a2d9a91c04298eeb601b658019125188d0e514b6db3631b (by decide +kernel)))
    (s 150 (k 7 12 0x1a44f095a01aa48689a27af8a1665033530a346c22480161941b2b17ca892005a25068ac5806c43b355583b9268bfaa1b65adb077fa24d1757bbcd87e8839f569b6cd8c6d560ec911a67800e2690c1a0e1466cc16a9cec40d8d12a1060aaa4302e158f06c6c9a2ffd111c6caa1060b000b00df2b6506040b45f227d38cd99268ffa6cdb73 (by decide +kernel))
    (k 7 12 0x6378e47006369f78e17c18db5d98d32206982d5eabe7300586449c76195420d5441062f953254d54038d54c0160a83e54c9535500e3c5300582a0c036dccd6af622af8e8500a74c16ab718363c520600b65508312d9ad5ec455eb3634502c1506aa0b406e336745b (by decide +kernel))))))))))
    (s 36 (k 7 11 0x2fba65f04d56e333949626abfd40853d570ccc72bb7c7790ee758214c8b1b6e5b05555a03323ea52336ab032c9658b2a38b115e66cf31a3069931a00ba2d91f43294c92b4d93030502ce6a5719a0c5a6ca022b64c0d1c1d241805d16ed3609a7466911da4a886195192c532da3dc301b262f8ce8e072db (by decide +kernel))
    (k 7 10 0x26836302e08026810363418db05894fc4a958f14a98cd8cd8107ab9405d16cd504de7932c92c31a05078e5b6aa44eb15d09275a2654ad54c05335e3b27460ced361b466c508e570455962fdbcfad108cc50b3d1d16d570036d80b0dae4d38334cf83119b34e9c111bcd01c56ca34e724700619b8d19204a3df0e5b637b (by decide +kernel))))))))
    (s 120 (k 8 12 0x26544a88c6ba6445ce5ce1d440d3b9312cd2192bf47ea87d0a31264bd92af4e6911b2d4decb331153495c9a97a381f8d06fa7954723f495ea2c1960ab598df267955a95c1864abd1a0d639942ad743951669c6b21dcf4c52db9ed1ee5f70d16e9caf5a65b73a07e3edbcaca55c5ea7daad1ec49b4d14a1155bef820b06942b167bc5dcd8e075d3ecb982dbf50325bbd8cb9aede2a1a372603 (by decide +kernel))
    (s 156 (k 8 13 0xa540245365a6546b3428dbc880231a70b7387301402d9ee3369dc98963b56fc054eac5cd3602b118a92746a3126b913f0e6a55e9ed5296047ea791db95e8e07e3752ee2b4898fc30da23c7470daebc31ac12e256ffa6cf2bd182b5f2b83b2c86e98a24e5e79b17b8b7da085b2fac65cf73a16f2a81e3e550b5f072d1e8ac498a58ee2d315f0c5307a5ad5d0bb2c064af990b455e2b121aad290d8c46009569f3a711c0abb0438593c2c45ac1ae5c887604b34d80004c72f92ae0f0cad375900588db0c5c28b2b5e0d4663 (by decide +kernel))
    (s 138 (k 8 11 0xc9b251ea231ae2983f1d3220698e703179ad3b9312e143ec6a956195ce0cab46aaa31268954dde27e0cd4abd392d2bc46391019a9b89727831deb1157a381f8c1572b5ae5e6c0f068caad11655e9e146b79bc77572e5cde6aad6ec4173c743219e44bdcf60e695ab9ec0ea37e3a3fdaf596f0f1373d83d1ee5f78f12cde76cbea2db2d0a65cd36e012757b05b65d0e1738512053baedd1773ad94af5af1d3ec569d45f40bbb0da1a372603 (by decide +kernel))
    (s 147 (k 8 14 0x86afc3f66830d72e63c0e8932ad16c9f17eb2f918330ab658970f811b2731c225fc4263aae14a65782d42fd55695fc520c763119e4f2237488b1b0db394d3beab2ef65c10b55e01b6ab5ac07b9a397709a0961d1cd263e1e2f91ae67d5a19562324dde2c04d4dcacc157a344e1d0acb2192e9dcbb28d35521be5afc0881157a7f1a67842d95aee96be6af65cd55c980e06235e8859702cd1ec86992d80dc4b60bb62057a85c0a08ab31ba50e1461d3a3126a3 (by decide +kernel))
    (s 66 (k 8 13 0x1e933c227e02ad18df64e6c2bd0ac08d946b9a74fe381c2d1cc31c94cb34f8d5780d643249e6c68156caf3145cdc67980b485c301a24ce4a55a3c5d3c0fd4af42b10046aa62879cd5870a3590c56de68f6d9f40cb5c7ebc301b2d0ae7786df512614a2d54466d3ae8806b8cac19b2d0af4519b65c5d1aa90e14485c01a565b6ebaba8dba8072eadc52010b09ac51988b2a8b4c91f40af001913a52ae80cb96d966ce1b6c88f00923415a302d96c893e7d1953c6c846841a2b1c2816b7762ca01b8e8b781b (by decide +kernel))
    (s 36 (k 8 14 0x1b3a0022dac58e7558887389b19b2b166c934ccdcca331158dcad09aed8cc44887372d924cbee4498cdc90343572b2264e530d6b63344887a98cd3e319a2440018d50e78c59dd6f92993014d1666f915a0c8cd910ad0e68b33badaed8cc448873a8db96d56af0ca92c3bccd62bd5a13abdd658b69172e13204f5649618b3b4de25dc1400936581e305abc89ab6acb0cb16d18e154957b5b344a07a3a2d9a55ba0d73e00968a095166b5828042e544b6ba4977f578b563172db (by decide +kernel))
    (s 126 (k 7 12 0x62b032551ad56990edcac06e34c9c699756a932d5e27069b66719a95c117d95211c595d46c153e939405d24a98e7406406e305b2f9c83441d16d06aaad60a658d525c0278b8196d34ccdccb280757bc5551ac10ad16ee1934de500c17065d27898769b (by decide +kernel))
    (k 8 14 0x4a8820a1e6b28d335d0430c8518d57c775b651af4b739c825aa893f18a14633534e8c8751b249a9852c5b966c78b6454c17420f57572b02e8b66b379e4cb24b0c6916078e5b6f34686ba087e31428c6a9e39501b1eae5e05a0a8da2c280ef3f414319e63378ef33434c069667562cca331144d8cd0595d46c53b979667562c8a54cbb4d8b36533a365e25cf87268fff58b646029a30a1cd99e66c55cf526142944751b72dba40e5de028958cc348a11dcf4685cb2cd38bfadc5c3ce080e4c76893d1d16d156f8137a2886182d32d33a080d6192af1aad9e2ef2f816d1ed55c980e5b637b (by decide +kernel)))))))))))
    (s 189 (s 21 (s 84 (s 126 (k 7 13 0x3662f225dae305166ee5a2a96898f2f12230f54468aa7c2b872d1f2d724461da88f1b76b3796489da4eb5dae3c48b8579661ba58bc8976b8d49cfef72e76cb160d8c7235a00b0ca0f95540b40835c78db6cb1f611546802d05bee945489be5c661b96dda8add033f5f2ce8540889fab8ed414eb833f5f2ce8540889fab8edf74939be444e9275fab8cc3769b (by decide +kernel))
    (s 54 (k 8 12 0x37140051d62b5874b672c39c85739f1b8d53610028169963b666bf18856e36a729a28488c3a5a0d0618ad09afb2c28056e39cdee5ced962e15005865064b756396dc29500ac2009ac560d506d902d76d6671b65b71b535cc6646ea44dd47fe4c074b71ce6d56af73b102816b9b1865072dbc6d84d6206c680140b75759afc2ed0adc7599204d174a14e96b0f18856e3b4dce4d48a6ba28488c3359be55861401c739b45b2c58363020ca0e5b76fba58bc5408ef31d0228522ec3f59ac59a96dfab331c806182d0dc751b (by decide +kernel))
    (s 0 (s 138 (k 5 9 0x5a24ea344375a0e73cb00a72f913af400fd3888b1ad2644b81e3 (by decide +kernel))
    (s 198 (k 7 11 0x252c1b345b854b66c68009d7c4a81c2b71b53ccb14166495078d16ae52e346891739b548363408a05cac800e36a63db4490a501f243863c5078dcb7b9738a4418b1a24462d1556828c0b44a9401f15ad072db (by decide +kernel))
    (k 8 12 0x5972f21119a1ea5862953fca5223d4d0f52c3b4dd2506b97088e334384e8c36a74b4525eae301b3971b0e52c1d68bc58ee39cdba857a29275c42b71b5326629acfe34fbc42b6581e38cf56c2d3ee5bf4d539f183f1226c59e468c58c1539002d12a5007c56b41cb6e934b24238cd0f52c3b4a9795288e32e18719a1b53750af45258a14c1c7590a51493a8538da9bac93668bf571ce6c99ca8aa8f14464056b820d492edd26ab5a01b96e95c23891362d9654c7635550400b055a03a0e5b76fb (by decide +kernel))))
    (s 9 (s 150 (k 5 10 0x9615e4102811e9aad56e3060fc489b168aa00b6cf66ebb1e2b483 (by decide +kernel))
    (s 138 (k 6 9 0xe4f88bd81150bcd06f5666e3868faac335638538e737ab739173f4999a94223f51ab6fc89aa19ab9d8751b (by decide +kernel))
    (k 8 14 0xeca9e8936f2c12e5881502a1ca5876b22d489dab8cc3729339150606ba4e3c6dba857c2a254c978ac1c6ea15f0a8a4b1f014c1c661bb4d84d3af6ac5829002ec1aa0cb2c2838ed4eb84d62ec1aa0d174017bb4d36938f1b6d4c12e782a58244719c5c7436cb0ea36d90af854524ebe029c62b70a8a49d7c0538da9bac9024c516ea14e39cdaa6c2002c7c0538dd649b345fab8e7378db01a6a070a3ae5245e430d76d0c586e3a8d93375042b1a65a74b4034581e3074fd5665ce72d82922a8a1de6408ea36e5b (by decide +kernel))))
    (s 138 (k 5 6 0x2d751a21aa42f75ead533580d95cfdaba81e3 (by decide +kernel))
    (s 150 (k 5 8 0x52b658b759a1cf8d4680dc6aa40d54605865078a02ac00dd763 (by decide +kernel))
    (s 114 (k 7 10 0x89212be028c70ae00613473e519769a6eb338df2cc370a2790a5f003e48e43998f1b62ba78ab96a4c016876b204751be4b00a1a15a752f8061981e305118931904714bb641aa968076fb2c82d0f1446c2a3769b (by decide +kernel))
    (s 66 (k 7 11 0x1b215f0a8a49d7c0538c56e15149628538da9bac9024c516ea14e39cdd65d429d149628538eb2d90a745258a14e36a6ea09151725eae39cddbed52d9316340058f80a71bac9517ab8e7378db01bea7580d22f21878b8b0dc751b (by decide +kernel))
    (s 30 (k 8 14 0x167ca5223d4d0d161f2df3f49c84504488c39cd8367408a05d2683071b53b56254ed2305ce6d528c1769b30dd254813242345a1a2c3b488a0c2737a9b08112059ab071dab16d4edf60a9e0911da8950db2c3a8df2df3dc8450d4b0cb3e54b2423d48150e52e18769b09ac40d8d02281749a10961b8da9e66098b32c48c1739bcca1312305da6cc37495204c908ef34394b86184d6206c681140b3560e36a76fbd2dc66c20622cf939085cd0db2e18739b06ce8008d612c371b53451b9ce582a58264846d970c3cc8950ea378db (by decide +kernel))
    (k 8 13 0x54951540bb080f3aa45d0318dba4e9025cb1119a1ca5876b22d489dab8cc366a3ff44936f4855cb118db9499c8a830ecd060e3b7dce6ed5d429e1512a64ba5a15e1838dd42be1514962817220a71986dd42be151497af860e3b7dda6c26b11aa0db3634502e92a541838f52c4801b1a28166ac1c76fb549aa0e536302dda69b49c78db6a65904b960911c66d5c743458751b (by decide +kernel)))))))))))
    (s 138 (k 7 13 0xf5138d7d595627a75024c94440f18ad9e204b959bc9244c4c73e3d388d52da44bbfc70950c3a1be4883590c16b573ad1e212d993257b1783b351a591e449d1ee96d2d0ee74e32562e5702e4a9bae1d8bb7dc2d43d6ad320ab0783b05b6547baae76dcf46b105de544093978ec64b58bc664220d96b5046b519988db0daeda3d5fb3cf5f3414c2a36236fb57e6a1d53ef8603 (by decide +kernel))
    (s 147 (s 48 (k 6 9 0x156d3336d3559576007895e8423e56cb97095619156432506c744f5f10ad0b36951c5832e0639b3dcbeaae3a059e160c6a3 (by decide +kernel))
    (s 108 (k 6 10 0x15e069b2c0e5b50b8e5cb221ae48eb7be48e55e8e138982ac4788928b10ad08f3a0954fb06332e078f1c48736cab69052cc6a3 (by decide +kernel))
    (k 8 13 0x5b428af4542dd48f4751c248ea114400aaca9ca8243d1b1454d72e455c362f134e9e06a212075074f174e0b5e80755b8d560e6a67519a74e69ba3650c86058a414c6088ec61b40fa0416d37d0a25a8d06693542c8f0923a845c380aaca9a29e4a9f062c144be2d4f5b8c14144b252ad3ae4a8d943218162910ca63b1e22048169be1251a0f5760a21fbf299f0799aa33182274a6ca2b614625e28660ef5dc76046b37a3dc37a31ae7e024f46d04180cd56f42e39d7054fe0c5aad2da181760876fb (by decide +kernel))))
    (s 156 (k 8 12 0x32b912b8a6cf102592d1a81a795d3a8c4992e9c42ac0fc639e389f0adf47fb0d781325b6711a8da3f942b46c19703e9bc4c1b3e4ad4e3e4b5f82801779d6bc458d46636c81ec40bc3066710699bdd909328192f8f46eaec5cf8e322b58fc3a7dd0df2b9b044c6b21e6d3a3122543aec42fb7541b093a6c454e5616e8b7db8de9baae43947b07153d487169c755828a50b462b4156795af860b77065f67919a636a679f1d8c171410603 (by decide +kernel))
    (s 66 (s 192 (s 168 (k 6 8 0x3d2671c99e07ebe347ea67f02384e02231c97c64ba06b21e0f68f12d560857b1b2dfbc8815c301ad9fca719a50603 (by decide +kernel))
    (k 8 16 0x1e933be5f344d599e060b4c4af8f460f81182dc1c4b55d1e042bd8f9446e4ec49c340cb529c60384995129ed9bbdcb86b9aac536321c28ad4a2a681140bc7c0538c269e6c78a0d140bc5c637ba5a0ff52295be688299b6d53c724953400539719b309b1982b8312812034c7d584d8cc15c18940931d58decc37c3796ab0388250221c2d90812e330312dc27143d59f5d29974a88330ac9345b66cd48e636c265c683800ef22372d84db0057941c2950f363024037b84e3f5d29961544d9be1b5407e512cd24351a84650312dbb39fdf2a28072eacf1b0caae4d0be52a0120a2f1e3a2d97a089aadde55d01972db (by decide +kernel)))
    (s 183 (k 8 13 0x1335284b47e242b328398d32204b95a3c4b55e24296305af5ec38d043c30198d44c3e742562cd40b52db377b970c5342ab06c64355112ac7f06342b31b26e8cbe84b932f948990e55eb92d572a678ab1d9779409b8d042786036a60c1f17478a238563cb3c00b25aaec10cf21cb3e2d3e71a001cb6e5443f74a096292c1c08202b31f24d586abe325d03590d4692d561b4458d46d8719a4809386800751b (by decide +kernel))
    (s 150 (k 7 10 0x18d5ee734a0e540b55bc5744462f13022c62bc05359bc69f6bb576d3eedb0ab8acdb0f940babb4c88163c78db34b1eebe1c6044a54836531633491f46288d92e7416007093281896d92c7813af871a03cca98ec637b14f5306cf8d6b661b (by decide +kernel))
    (s 144 (k 6 9 0xe5138af0019678555821aa546b8c0ac40f15eb877468bf4c00ad16140685aad93996d9b79b59b1a7dbe68888c37cd1757790e78f940e2200578db (by decide +kernel))
    (k 8 12 0x634ffbcb0c1eafc7a600566a4785018a88dcb6ea34478501e24c779a0de3458501ca98dc6833c68b0a03bcf8e180631bd986e561406991025966aac7021896c52478501fa98fd7c6d9bbadc29a95302b08214a9600900def940e25ca43e581896eb37dfa5b6dc25586414cd64b24d16d9b7678a03132d8770c88df180566ea475501a16ab45f281c472d1e81857893a906588da3dc703c2d910cd2434709f52aec08fd50b94cbc45fab4b431bd381896d56147f5001883490e13ca65c0d94d3600643d5e88465036cdaa81c4091a487ea846569827a70312daac280c41a4870984cb818decc3769b (by decide +kernel))))))
    (s 168 (k 7 13 0xafdd2824a97221de5ef1a3acbec07caa415c1863bcd1ebfc1b6bff61b654ac1f0025f74aa35038c69cb6cd54ed9219a80c4396c15fbaa60e634a2ed0e00ed24344085ff55c105812e6682a5375f0630512cd2e56086e906d763497c0396d9a81c802d33c0cd54621cb625b9510a1fba53d2a2018dd50e25c6785821ad6e12a7b1b4190a0055b25c40e32e0d3ee5a13 (by decide +kernel))
    (s 180 (k 8 16 0x2f6a5125c1d053755531833bda942ae019c65c580a637b1c91557d952b94b8067ca4414c4b77b7e83ba53af56cc35c531833c65fe946a34c14c8c614c468774a31a34eac66a2e4e8f0339c831c333dc957c57181580a637be4db7ecb08d0efd555b654ac06f11ac96e019d2e0e11edb6cb845c4c5b92a6e0081b185312d956c18382b5991e7ab858635e2d569083301ccd054a78ac0c60a25da708864b00d5c4170ad335700cc0625b54de609c7134b84405865078a62c637b96d82bf7554a624eb2f9f2c029e283331dac2b96036cf1653821a13 (by decide +kernel))
    (k 6 11 0x62e9e0ea043f7654a6ca25cac2a05ac166b61e0c62973e16a8abb04384b11570dbc4e3402b6351bc1ce801b18ded14084d06f120d5648db3603 (by decide +kernel)))))))))
    (s 84 (k 7 12 0xca35d46d570b272e3412c7254a049fa70e55a715b0235581f8c53a077a0453c33c3a190d5532e9d3893a3da24f2b59570c532bc047622c7cae7a08301f289cd2b403216a395ad462ac54f9af54e9156a07243b004d11cfa5af0ddd1efd2d795297620663 (by decide +kernel))
    (s 66 (s 138 (k 6 9 0x18b073489762e144a5503c7a3448d7f02355a0c91ac86ab09b2d3224a3d9e4bbc01163401999a942adb38712f8603 (by decide +kernel))
    (s 192 (k 6 8 0x215af33929568df2d4672cd568e06891afe3d4c62355a3f98d7186d8022c6d90ae1a001f2ab10befe5a2ccb7377b95822643 (by decide +kernel))
    (s 147 (k 8 13 0x95c531a304462a038563e540b06c64334e9cd22315b00354815821ee6c40da986de1644700892ad1c223dcd881ce6f72e7408a05ae4aa03178c0116396d9a98b223a3c701a24ab46a94057d811ee5f36381896cd22715b003b49510f73602f423281986f132c1dd1a2f10ad3285ca99699238034e8e111faa11940e7368a9901e88447ea846503b4db2c203b49510e126503766d9b (by decide +kernel))
    (s 156 (k 6 9 0x678ed799e1c055a31c99cb3a3818cd15f1ca98c46837ceec01a44619a996ea3590f3686f5b3f2ae3a3de2b72c6aa57ad70ed50603 (by decide +kernel))
    (s 150 (k 6 9 0xdcb9c95060888163e4a24461816caca03849940d8b4495072a059a603172a22c625b09bc18f87cec1c6d902db257a0d97d300c76330daa88216aaab4d280355818b3 (by decide +kernel))
    (s 180 (k 7 11 0x133c08e01128455a354a02bec08d5354f9b1c0cd3a7110a82c00e14af7221faa11940cc364a0732c1dde6b2fd6acd33a10b55a2f1d020c6d8818570996d9b55c5302311ed0100355010323ead00a070218b3 (by decide +kernel))
    (k 8 13 0xc1cd4688623da003e1a042a118a48f0a030607088dcb6ca27aaf8cd46886598398cc6a034f0c0775b85352a7600902279487004b76b857dfa5b6ddaab7320a66b25d1366d94f2b48201b2486c9818b37678a271490d55f2638198db083800c52478501830310e5b34b171cd4a9812006c7889107cc0c4b66a97b0649d66b25d1366e5215d8527892ba2068033166eceaf789960ee8d178f2c0c2b55b2732d33a10bc50ef13795e9d178a16aa0089c2d9f352a6801b19978888015e36d33c08f0a0384c9ee8ab47cbea5588e13ca65c0c4b669d38865a3fa0b1c0078c0e3303810c59b53 (by decide +kernel))))))))
    (s 138 (k 7 13 0xca35d5442ac0fc6695024f174e2280d10d334783225c3f4ade832db6301b28d79562fa7b272e3412c52a0499a74eab033488fc78ba710eb43648d6431da9962d56cf1a0928f6895a2ae1c2c01be1447622c6695a4180c336ca35d66a8126ca4a59d1c0fc60bcb0312df3034f406886f374e9997c0b74747b418b6344ad70c0661b (by decide +kernel))
    (s 147 (s 48 (k 6 10 0x34e9f14c15e842423851395ecb63018a4c6d80ad0b3320cb81c281dd224c326351aa5cf800e8aae0558a6c643 (by decide +kernel))
    (s 12 (s 108 (k 7 13 0x6268b10acc93285daa8d9385236a554416ecd9796400d9243849940ca6ab2182d4739ba1a2b69f0d28b0505d1b93040056aaa7d8e1f5e06ee3b4a6782c14761b05f06233b4b4c8700e6eb45d656be9f839351ba7e1f5cb6f111ea62076aa34584070072a396de221f3031ca8f036e5b11b4464ca002b060f51a13 (by decide +kernel))
    (k 7 13 0x6e5cf77dc39062c148016793163c5a0fd1e1a20d14502c328344d8f3377be60b62da9a2f9c0418b0555218160a8344b12b2c739b35dcb8cd30083160a400b34a8419e4c58e5b6b950e1158b4502c111630541b96f72e79520c5b270b6ac60a400b34a841a1311ee90855abdc72a4734953b49570d8b5583a83521816793022c6aa2016a8d0625b (by decide +kernel)))
    (s 213 (k 7 12 0x14368b10ad57eba1b44bb42b55facdb74368be8296b6cb03ce6a43358a70034580a0c68b0d812c151966aac40cdb78a6a439531ad6da982d55f18298f5361000d069add6c44365e501c2dde43054659aab10336daaf9c486014a886b5b9cdae78e47853af61000d1a0f832a687397de3652101418eeb7095161f4522653568879c482b57fa3c63e01cc1345c2fd72db (by decide +kernel))
    (k 7 14 0x17b222ab2aea36a9c72a41144153e0c5a24d486059e4c58f11250830612a2c3779f382893b2e01cd56ca8bc42b55fad12b921be42a063912f6a63519b6c16c3f45f5885684e94cf054761f050583f0b6969c6487c039aad17f52db9505aa30512e125790d6b6d9b (by decide +kernel)))))
    (k 8 14 0x1946b89154d2235581f8d94086354ac40fd602d28cc64a67112ab5a32cf05be870ab4eb758d6430dea644f7a747f34f0c328311e88b180c3327da32fe64a366b2722466f3325a0dda6272c06916cdae102d68fd669c547c382cd3a75501886cb9e43f500a37c86fe8ff540a9762078b2a195198de68d3c096a97221f28fe102b4301dd6e17401c430d2bdc886190a00a38cd1fea94ac40f1b625b5572e3434a8126cba3c7e980a0c6f92bdc9930321e6d85c747fe082c00e5b62b414e42156ff0030488c168fc423462cd33a0409e0a24e54478d56810c3337965058f18a8572a046198d6b661b (by decide +kernel)))))))
    (s 89 (k 7 15 0x66caaa98c3937db3629070674c1c3b175bb14828a68396a9bad6bd49b75a4e2cd355ae5275c06accab1ce3a3afec5e1aeb7ea589d0d0be1c4d1dfe1e80d1a9735ce8d73a7d2c95cf14dd604f86d1d0b2da6dcc9969f7a928fb734eb59566b74ef931c0d4b2da4ae5c2b5e39d1c656fd2a1c28d775929940de6d9eadb0ab5d0d56b77031882aeab2553e3c33da2333c28d763 (by decide +kernel))
    (s 97 (k 8 12 0x155695254dd6e85a83b8c96ad302ac0db3699549536cd83b05112ae4f1a3c5551262fb5543e12235581bd3a3da65861cd26991e06cdaad9084ce0ed968f654cf30705be34669c165b8eab4cad02df164a3419e5402daeccf2b8fd5188f1d8ecfbf5336aacb8a61bc35d6b1e94cdf67b55955d8f94f347f85a793ac69dced8688ee1b04bbb48cd8bcebd094c538562ab42d5294aa8beb295ea86b5ae136147c3 (by decide +kernel))
    (k 8 15 0xf5b253c2d4441789dc894c528b56bb7ed1e84a714b818ce254a7a715affbf74a3170a25a8598d8188c544eca94d4624c3387102b744b50f4009ad28d55af04e0e07e3355392a1ecb151189767d25cda55ad69459a94dcd8c468e8e10ba1015679e082c604d33e910d5d812f9697c7ded445b45bd311b5bf11be2c615f2d2c1ed9b59ae332c329cf9408b2236d76242be29c6d5fabcdc3b538c089477ec7a7754b832d4f09de8f9447032517fbd0d49684e7c5f6f46cd9ab5628bee55e9817c3b3d96ac458d4663 (by decide +kernel)))))))))
    (s 90 (s 89 (s 107 (k 7 12 0x155085e55d3e3548b7f2e1da4d900eba1e6d3daa7e1d8dca31eb64b26426458ed53a6d3beef21f36c5ecf9b650ea95bc0902865cf72a16baa680098db012b0daf5d8edd28cc54f989349b2780c796680b3d1a73e564f9f7649733daa7048b37dbc47cf86c3 (by decide +kernel))
    (s 115 (s 153 (k 6 10 0x46de16986162c59f0dc5c1f84e6cf4b6cc67cef594d3671926655c29de75d4ec5c14bf71999bc325da17592242bca5309b4a59422a6c4c68b4c5589537497a36210161b54e87f0d6b (by decide +kernel))
    (s 177 (k 7 10 0x2dfa05d41be4225a13616cdaa6c15bdb3e61d5bd8b1640eb76636dfa345a61b6078b5bf02c87619c5e88c327b553604eb26dd4683958c8b147e9221ed83a831f8e36e2f940c49d260f49519733daa980ba108d4b (by decide +kernel))
    (s 165 (k 7 11 0x6d53d8bbb254dffe334ad7a4c0eab8db0236c09fca4d668655374981a96c598d31b54345a669abc96a96c4e13031678a6c5ac5c51a6b4c32a189fa4dbad2a6d072a74f4b35817334a83182f4b79b0af052281f8c0b0c8bfefffa56b589d48582a7212b58d309aedd8312930352c4fa19e4dbec13a42eb766b4d37393a021628e9f7c3 (by decide +kernel))
    (k 8 12 0x18b551b6051e5295aadb365934d5605a2dc53678346fe5dd6b418250f35aa05fe697252f52fdd0b5af87c3782a56f4254d812a964c70334be60669b9502e82aa5f6590cf0e125cd476b7c55157c536f0ab5a0e558bf802cf6aad5ad0e035401637b84b3c146d9f85538174fb15ddeed54b94b7c2d25306e592ef0355752e7e00b2c8cd53a16b782ce4890b81f0c36e28d35ae1b58e69f18174b4b337b05af8609f3baf0c32697270a8597381eaef14368d169bad3fe95d8c16be1c295e6cf06950c302c36c0ef7643b (by decide +kernel)))))
    (s 109 (k 7 10 0x2b7be640b349a844ee190218c76a8cacd98a8644b498b93c3a78b31dea7059036ac159a9c76f9b58b996b37848d59832d8d3f1355807f966b488c3a9c761658998db36b5a6d2296da782a59b330e96d221d32481fe3e5ad980936ab7221d37664ccab (by decide +kernel))
    (k 8 12 0x3b40b55870de6cbe6cf0db263b2e16c9d68d264691291c3ab1b7c6e5ad66375f1b57d92cd35aa4b5f0cf8636cdacd5a0cd8ff96977734098666f6270f94f998eb6bad6a7c363697edb982b454d47ff1a6dc5fd9feb26ce36f072e155348d6bb2e4b0cd2ebded25852ec099ed3e6b34f6f8c36ad6f59ed1262e6b56be1b96d07a34dbe9f8a2c1dae58d981307831712d52c01748d9d8d6691e75273621623 (by decide +kernel)))))
    (s 85 (s 115 (k 8 11 0x695ab513c2a4e1a165984b67cd284059f369a87977e18874c25b368326c2646838634df9a4d43fe6b2a0f32232b1a649e0e4d2994dabdef2bca6aa6ac9115604daca6d5e579b395aa45ff0dad9a5dd56b5dcd95d22a3a6e9da258196489e8ab02c12b7b66dd2adcaf41bf3cc8de540bddbe0b4b24a9f034a7e3f4a9e59161650f6cdc8e5447813eb970ccfee86ce656fe455a97958ed8ca173fab68b7d55bfc01655bd663 (by decide +kernel))
    (s 109 (k 7 10 0x1328dc59c4d999289d2c5b8f06b44b775e1276bece5f05864b2492c98e0b1281b66f0659d2cbc92848390efb2493eea5f8f3690e1278ab351ba96b7cafd72b37f853c49e27cf59aa5bd6632af56b32db0ac1ba7f92132ca12cfac5ec7e2788d39cadccc169fe34db079b05825e5683 (by decide +kernel))
    (s 103 (k 8 11 0x49a2405aa59ed53c89da99eab6460db379942ef344fc1a26cb44dae0c49fa97e624e683f0366d867b7d305fa44a568936f121fdf9669cab24da55e5a665b669bbae8b008f7966c849e1099edc1b0f145bde549fb8cd1bfc59253daf168ae9cfa6d54dc16994da37e2d30d658b3f5b05897a5b86e16bf06ba3332c72261093c1a85fc68912ecac3c6f5ce50bdcd61a6d13ec082e313e1a6d63c2a3059e5856e5b (by decide +kernel))
    (s 101 (k 6 10 0x4a875e142f83db36ea49d3e7f79cc3a9c12645bd1ed27f82dca8bd98ec73b64e89300b48b0ad0b (by decide +kernel))
    (k 8 14 0x12a2444b67e76d8e47cb8ad9bcafb2347ee33612d9fb1234a7f34d69b7cbf7563b4d6b66e46f425a8d8cd6fd298d7a9af4aa12f76ba65ffa5a33b2dd5d4886b89e04fc689fd9466335d7b691625d6ee948f19a8c61f572304b2d0a52e63910d3ddba4c7466a4f87a34b29cf73630fca85b0e722de136322f46aed52e14f44592e65087b74bf1de9707be4fa73749526c395c09cc877490a72fd27d3e9e389edc9c5ed261d2b67d39b26b6c28131e7e92fd21b378b64e04b191625fa6411f07fa76b6cf82716e0d526c349ac7524e76304fa5863cd29893fcc1f0365b0b3d3f4691024eb6cdb65e69d69dc16916a5f8c6b (by decide +kernel))))))
    (s 77 (s 101 (k 8 14 0x2bfa74c744a246bf2893e2e42246bdcd127e30725926ce2435e14570ed0e59e9770a57b39f3127cbe322fd5382372b249268b05b6ad9be4a93169cf07a31cf67470a9df064afccd6fe78f0e8c598964b74ffcd164ae85f27927cf0624e2b2c84d1e05ee122ca3d6b54b1da3cabde5c41cb1dc2ba8f33e66b74f3b4977e529a16aa2dc79a590ef13c4aa4474df989321ee9f47fc7ee852fc743a9aa58b45bd8df35bffcb66b193b15d9aa1ff97aed5e6d4ef83c5a0b729b349253b1d8ed46eed75a3db56a349fe6362f76335b8346663 (by decide +kernel))
    (s 109 (k 8 13 0x18d622371260d263660eff90be5b5171631b25c0347b8b38f426f3448b348f467e5fe457f638468f70218f8311998e16235bea47e4ee197d90ed525196fe252f21f9a3735c216e9dc49d4d21ff012c6b65b39b2f69ac7a3712b2c46a918d36e6d27d8f629a8dde9e289087e0b69763bba2e66890d41b9b4395a0cd4b62c06cad52c06d510f54b4678c1363f6272b7ab6cda73c1d240895b364be48421ddad6cf8f2f7a43f46367df9893f51e78cb32d92863e591265033021e18cab (by decide +kernel))
    (s 107 (k 8 14 0x79a87825931e479a1efb640568cd16a2d7260963fd409a33ab45bd925fa172375cffcbe1ed39f16e9338553624cf9c3d47dda6c80ad26d6fe4ee4c268ed0a526ea9362bead198647b06499a1feb5d628f3354bb64ce6cc364b50f2667cc2687351b8b498a436dcd2302b12643b95bea4383690f62b467d590f518a4f52c42c0e10f42b04b712bb262b3e624df9fe642a643d33ee2c25b67ff9a9412ee4e06817d2c2b12fc6f1d2bbcd0bf93c369b216fc0fcf92a44a68ce56c3c312ecb (by decide +kernel))
    (s 95 (k 7 14 0x76b24ab928dc4b8fc19f3e3eed0dd47f45b6304b8652ff2a405190bccaf762bb1daec05a8464e1b1db158ad0e7092ec775362a93c581d6f9609fdc247bd8919875530f7b024e14c3aa9879c9631b94892f7708476f092c483fb52a7d82d64c960cd1992a8d1ef827fe3bb648f1ebc29874937838af26c9c4994559f331fa56b04257c3c7466fcc92e5da6f52334a7e07698d9fd9e4c3e4f9399598ecb (by decide +kernel))
    (k 7 10 0x1f9f061f7a4cd120244bb2249d78d39b24383353b853f349b47f01aa9a5f9f139a9659aa4ee14fcf129dc9310754fc4d6ec77643bf1d0cd28b72f62b1d88d048ffe9f68cc56f8dcf830dc0d264e634932ab7a67ce96d0929cf9328b51b4ffadfca497f9b56a9f68ce53e2c6159a4d64b15b3763b2cf9cf9d2912334e663 (by decide +kernel))))))
    (s 101 (s 71 (k 7 11 0x4ad25f90fe8ea35f38b4f363b3ca339192ecc70a150a4785e24f97c690e25dea44914c4cc3b670acc66b08b087f536d6ed7c325dc2bb2431384132716615af304ed1b34a7f9321da47b660be463b42f4a74abc1ee179bec4b (by decide +kernel))
    (k 8 12 0x3d57bda8f754da8d1efa35062a6ce14b3e0d57eb054bc5916c5c8f13ea83f53196d1ef8f764ebcd298b33da43d0bc4982d0bd29e657b8268be6998f8291e643b84d3a680d9f8e94390d91805bc0fbd9181bdd3ecf6c4dfbc10e7452362769fcaf36b93ed4d32f07b9170a0d72db36158978345a6b7c6966b58f35b05a5335bb7de52bcfe2e27762c09830781704fe7882f23d8b25b059a6d860933b20851bfd298118b6cc5e33b961eea570bc8b82e464a6f893aacf399c1215c24785fa5a539da0a0eab36763 (by decide +kernel)))
    (s 109 (k 8 11 0x8459081306095323162538cdaaa6c11e00d26e79e2d8b91eedd2856b8b6cc2cc4b861aaff3b7dac9312a6ff2a349bc2a938b62c32d9b918971b4dbc6d621e6d64b64832c7f8ff2d984b91813c1a678f9b459b175a0c90edd2c5d3697fdd2b590edd2c5fb6bd2d6fcc498ed1e517768787b40ba1c0d16fa5f8d668f1668b30c8647f7e5acd3cbd3b3c6a3189ad6d9b318e436a17c043f1272b76b4f70f825c30f34ce520fc75b7f2d5e6daacc604cab (by decide +kernel))
    (k 7 11 0x3d52899f16b7c177c19f92b0ab11b8a83e12b6975921cc3a4c54db94652ec79e24889ce1ad7ea8b768ab54c9d29d8dabf51fc3bf1be8ac9cbf6b55592d93ed0f725b63027ca37a36f9ec16be1b5e391bde0286fa15e077637d15f9e4772d6c4e196d73d7baa55bc148cf2b5d57837584a819e1c56618f69b94e7817eba46b46b73fd5e6f8cbbe295aeaa4683b2c4b (by decide +kernel)))))))
    (s 84 (s 108 (s 141 (k 8 13 0x69f5fcd578f0667860f3679c4b0fe92af476afc4a5842fca1e4b782702fc18962335406c251bc132e469f05f2642163902629025a8f0dbe6a5fbeafd4cb00de24e3229abf072312d46296a842f11c0c57417fe00361a8f6817b499deb4bb083f1a270ea1ce0ba7a0ff2c70571f0c6b218ab14cdfc92ec99a875bbc7b8de8e2906f422c10f3c1ae7d6ef61b966ad520850aeec625ba48e876a1c85f4307a35808fc2fa5be0c763027f91bfd4df58fd58feae5b6ae076a39b0f9be85e9c103f34a405e6ebd4fdd290099badd0d4c595603 (by decide +kernel))
    (s 153 (k 8 14 0x2533a646a0793429af048973273a274f0ac3225831ae12c99ccb0489f83a1be536916082f4f7cf9c09a0d464b496a1789f3817c18e7041e042ac32fdff37494e063b4a3f20c2dea3d1fa557c64b6ae58ef32cc7cab374e7455c07e7f9c02588c15ce895a53f0c6fc5b3d41ed32026b48305466ff0d5e8c26a73ce0951c274689422e749148d3e1d0c86e9b1d3ffc9b75f29373be0b0274c8f550b8b345403795196a1073a5dfcb0adcb7ea8033006b1ca01af2fd217e8c186d7adc739423d0dff942e15b0d95e8c62fd12c3817555ae8603 (by decide +kernel))
    (s 177 (k 8 13 0x7f2d7c0cd32a244ae0b5884b6ac335781214ee6425e0f469b4d4c667834744e8c0b84a5e2a2473b04268983c5825c8b6acd7409f27074f1282f06a3e57e72890942f1a694ed4ef2bd0ad540f3b5abec28c198e120a3c6acf2ea4415e0c4b1192a9c4591298f47be7b2d182996ad96f9e125ce9648c7431aadd82d44a35d5629253183070547f92e74352ec72b2a8b2d2cf6990137cad68321a241b9d0a837749d705de6f375cd6ad162cc0a442fa5ef2ee830a1dba3c7f86d8cd82d5479619b0f5d5edc70a3792aed4260b4b8230aec986eb57cbe349d63c74ad66331a1b40ba0e8603 (by decide +kernel))
    (s 21 (s 201 (k 7 12 0x59bd80ce12e0a0a33b11de36512c17018c96e877e9dd120432d8ac9ccb4284d40b5190c104c6d0e460816e9c1b91231b8cc6d8e0c301a2d83c987a61dcd68b3523a16e9a114c056cb32dd5d76b356089c398e46ea44600b51cb6f1045200cb61cd1400ee7a5172a159a7022d919968a85820d1ede88033378570d46e5b (by decide +kernel))
    (k 8 14 0x1edf380c500f4c3b9ad168a85e2211a1a315b2ccb148977ced629639891c25f88016a33540475022922007134c9088fea6403c44699d523f0e146f126a3abd8a4cbe64844769a0f5682144980f11183c05224d475db07140196c3bd121626583abc351cb6df284471cc0f13446980159900f111fe5124db7a52b9e8a08e9a8ed36e5bc4103bd30ef8a64776f4a2c1dca0b0032024659a436d8c0e15a16367f01a7a89335c06351cfed17ce03173ca98de98777481c40ad974592889531856eb07e8d6123f4e0c25531b8ccb4542c532701c755726344488499ad2d52c198d4751b (by decide +kernel)))
    (s 168 (k 6 9 0xcd95f1891324ba31025d2d1c89d3c1c6c2c88739a01b7470c188f4b9d83d60384997df247006fb45cbc40905fa54663 (by decide +kernel))
    (s 78 (s 150 (k 5 6 0x7c88556aff30991c2357590e1669c503003 (by decide +kernel))
    (s 204 (k 6 8 0x8c666ba2e4b0d552b0535404310b9302006e5bd5e4d061e73971c67cb4268ce68361c9cf9769b (by decide +kernel))
    (s 114 (k 6 8 0x29aa0218804400c1402a034260a6a8086229260400ebb60a6a80862314523cda9680769b (by decide +kernel))
    (k 8 13 0xd523d29ebd7cb85d01423e4830c6b9b59afc81603ce720c71a137c812ab56088f158428d6430416bd38d800e7370cde041364ba2cc9d0e687246e38411e6e1875db8c9ad1725eac3456a00e36a67930950817450c978ad7aa996e9f201b8ff2083370c3b4dead111e79d095e25ebd5f2dd447c90618d736b35f902c079ce418e3426f90205d0d58223a5b03c428d64375e531d001ce6e103e93359ad1725eb898d86391490c038da99e4c7247be1256b990059cd2a497458ad7905532c47b4006e3fc831c30ed37abb (by decide +kernel)))))
    (k 7 12 0x328ad021d24400c069a99684477c8500f111a64b88a631489351d5ed324701888df215034540a36264a67a111e56cb800f111c2d9181489351d76e26992111c7303251180df4c00acc8070a5c316a3789351da6d97cf2004200cb61dc142cd4ea8b45110c100dd2e7d1996aa1b4870a0304e0638dfa0499298d472db (by decide +kernel))))))))
    (s 126 (s 141 (k 8 13 0x738a158a158333897f98226fe427e28960cab46a9361edf182d2ff8af8df9e285253b04b50bada3dd0fc02588c56ef02d7ee245fb1ce05513e0e489deb41f8c16f1c4e4b506158cd7cb86e89fbf650ef494c486b51e8d1ee05d8a48cf0b14231a819ed1ca03215367e33da87d05fb807b70fb9b103945825dd7a93da5dba2518d643b53659d1515abc023d0bcc58c09c6458d7e0450409d8c4be5451ae060b555eb6583cd84b4971334195603 (by decide +kernel))
    (s 153 (s 101 (k 6 10 0x3b2a368f40c112daf35a8b65c5697e44bc1ba4eb957b51663c19ee2ca98e8b64afcd8b2acf3b980672ad0be4d6e951278891ebb1daa9c15f2fccab45a59af18002683 (by decide +kernel))
    (k 8 13 0x3979428d6992d6d5fa42ff4ad70b8312cce99a48575fcb7bda3d8937592cc63503ecbf74a40d36ff5066cfe24cc60e0f17abc68b38ea4de86ba481266965c3e95df9b5be7165b6a505e96835182b64b98291386379ed02e8b56b4190d10bcca06a0442b8a166d93281a6146d970ce06f8a304ce5b688de63cb9573caa73442b301b697117dcf28137db0316715b97a379263afecd188bd158ed1ffa9c4f4581d256b1ad860334ad22a05bcaac778cfed3b864a82b0c950b34542e12a1b32a542cd14690b2672db39b378d004cf5386c96cf31f97a3 (by decide +kernel)))
    (s 165 (s 132 (k 7 11 0xc6d50adadfbad1ec7995056952c6135884fe48375050a72f860a414b550ae3dd16afb005b2b87ca982d52d550f22280ae1aed5488fc9076fb5550d786ea3fb640f2a5562b4a96305af4501f0c52214b25a0462825a418b3 (by decide +kernel))
    (s 159 (k 7 12 0xa9b57e363f4a0f87af9d1e080c7a5fad07d53638014e6ea6e363e0ccf96e76e5e287d06318afcb9520636c7001b0e7682b115072842fba3da0d003dca955e2f563f4a821e70083118a91d4b (by decide +kernel))
    (s 114 (k 5 7 0x44c014a0519299db3c71ac150643e4b3057cb05bd4c301964a98a610623 (by decide +kernel))
    (k 8 17 0xc0d041c6832e770a14658fb8531a582d52507e33728a4070d99c2dcedcb0629146bf4d9da6f55cec06c30746315f9703496857b1f29e429aac5550363a3d8f3552a66934d56f951d7a50134188c52a040a486a5aa90dcd8e08006aa4397800c276aa420680c6f6aa420680c3368bcbc1000d99ca8af0b2667a5a2a960c5038c564db3c98267e5fe5af148649b6637813301b0c7239abf87a6c60372cd3034a98bea3ffe4a955d852ec811062306294a171ff73ae7a0741e5a9133151ad2c728b406c31cc2f2dcec06e584d848bee8fe69aaec297a50623b1d8b3 (by decide +kernel)))))
    (s 177 (s 101 (k 7 10 0x253bdc37a70ea5829a54b16669621c8b3e1d25c315384a242b7a70fa257bc00a22c950b92e1f80a5f031a262b1e62b54895c16bd70a7b6029663b19ed23f65c3efc364128c120b52b85fc1c376381a018a66a520b3615683 (by decide +kernel))
    (s 97 (k 8 14 0x364e6f5386e5227446489d2a8b30a326664cda681113d48869b3c8b70a32267e5e0f683f1996dd9f599832fb8cf03ad32e70a6e5b0d1e3530db20c51a6f2c76b9e28c1e7cbe52efc19993346c090c0a786e58a42bb50f1878fb0c8941367c8d36636c706186f68ff2a635af5aeab65a3798b1a6507eaa5c4883864ce942983aaf65a14a3dd8e0e5d5eed44ad6144f26db0e932b04c334d9e4bbd9f9549aad1ed07af29134e70c99c67839773b (by decide +kernel))
    (k 7 10 0xb49542d8daf12464a2a14c5963503c54a22636beb6d5297ea1ae929481a69b2cedff93282dc3e0b7c117a5a0d472a44500928968934df9663505512d3024ccc76cb6daf3da349dc8983267a3d573e033e844bbe81ad32a3cad69901726699d2d0643 (by decide +kernel))))
    (s 9 (s 78 (s 150 (k 5 9 0x73678e4c6ca0b40715cabb700e189b88d1ba480d7895f63d2435083 (by decide +kernel))
    (s 180 (k 7 11 0x22e1b4a06b3772d4b92070a70de5f2402f0c815c36230497fe414c381ba4bb5cb5281be582b87c462925ff90530f0f7d953f93e58e40397c900bc32e4b86c47ebe4c3ccd8a503a8af960375be4c9846e5b (by decide +kernel))
    (k 8 15 0x266aaa531c8812c82edf21103586032c9e7cbc5cb6149e023ccd8a500e60137d18a5010f9698db1c186a36c70404cdc806fb57b9940050188eaf6aa4018a74b8c0703599a2c2b33d2d154b062bd4c9c313326de5e2e59e4680ec3b52a7ef19b69408d5480a80e06b3395666968aa58314e1bcb3c81dcb8503b0c1b52a7e719b69408f0f7d953c18a26da5e5e2c31c8072d140789553cc623ccd8262954c78bd730e1b76739b (by decide +kernel))))
    (s 132 (k 7 11 0x153c754b87d93153b00c27463cf92f405a2d83d064a55a92a6c50b635531bd5907a1e74a44ebc83d0160b07a0c0f6a9e3c2d8c16bd101e68a05ba5c3e54d0186c1d0141eee920058660b6b876ac9f70c54ed5078db (by decide +kernel))
    (s 150 (k 5 8 0x3f4e443e0699e8b851bc8e2b600644d1406582d7a8c90ed506a3 (by decide +kernel))
    (s 114 (k 7 13 0x53075029404305a8006135008c530705aa314a021baf900c26a011caa814a021aed61e403854023b7d8a60ea011a40435dac3c807ca804607b14c1c16a8c5280876ac0062bc04661baed82242780a000a5010d89e2e4cdd87902d780403fb05ba5a2dced4a15008c530750292188f4070a8047abb14c1c723481462921d25800f95008c0f769b (by decide +kernel))
    (k 8 15 0x1f3a4e4cdc52e1bcb14b0f92945c11be6894296d98bc8adba64e3bcd0670dd2586a4fd4cb49c99bc0d11fab86f2e0699296cbead5801a6181ecc6f5e0c0a2274c9bc999986fd749172d9bc0d8a31e5b052c5002a6311b135da8c57978b0d4bd7808fd749c99bc0d8a31e58e468030d154bc7c7e4c62303dfab37148061d4da3dc10797f92a5841c0460a2082978db4553d56b96d90af2d14030e1456f974784661baedf641482978c5181570df96d970ce58e468030ff2ab14c9b2202b86c4739b65c5068bc71af18afd7c8468f5449291203397c59eacc757b (by decide +kernel))))))
    (s 114 (k 5 9 0x112298182a306146b404315f5326c994b6d984cfcbd2418603854023 (by decide +kernel))
    (s 132 (k 7 13 0x9b6392141e7c902c5683107cae902c782b68f20e5b7c962e3952c72479f240b31a83aedaa78e54b00c50f3e4bd017034c20e7364a55c781a54e16c6ab143cf1626cf9756f4400b0536e558c168303da2a2b17c7b0d91e68a05b2b87ca98658a090661b455bf8f601d014e03ce06953549002ed5078db (by decide +kernel))
    (s 150 (k 5 9 0x455c374792c65042d8c0769ba21913652085a280cb15c479f258016a3 (by decide +kernel))
    (k 8 14 0x1034c51eaa8584db081c19673606d06c8986600d0051e28902bc2e91d04e64bbcbd70bd5aaa01268b0bd5fe64b45eb551275b4971a65a4181ec14822c0070a23a488d1a93457231a23e4b0ef245c2bcb05320a66661baedfa9969394e4b823f51a70de5b8da7de14b9cfaf56c3f532d281ae5a2a97eae1bcbe4b87c4779f5ead8607b6cc5e456dd32718cdebe83386e92c352739a5b47babe4f90333c8d053d9ac9bc999986ed36e3579d4d970d9933176e960a414bc628c0ab86fcb6cb8672df35b5e90386c46290511f280d8739b0510fdd944b14e8218af06115eae7f938c068fe40a8f639c0a5f0450220cc73fb (by decide +kernel))))))))))
    (s 120 (s 141 (s 72 (s 153 (s 174 (k 4 6 0x576b977952d8634334c03ae23 (by decide +kernel))
    (s 66 (k 8 11 0xa566ea4c286a5008e959ba930a0205774acdd49863431055ba566ea54180827d80d3aec4540271a9622a013815d80d3aec454027055b5495009c13ef036d964c1ca5223260e0aee94881c64c55b6c871935291038c98ab708ad3ac88c9857708ad3ac88c989f787ba522326acc951050ab709d111930aeedbb8525454a14c9f76fb6c8719336438c98576d90e3262addb770a4a88284fbb1dbb3 (by decide +kernel))
    (k 8 12 0xb2e4c15205431059d5a1b6446c33376952a0d911bed61da6d95498506cdb7eab053336a965b1a002c3daa596c6800adf6eaa540458edd9baa9501511965850c488edf6a9b0048394090156d53600900aecb343544659a020ab659a02057659a0209f787b2cd0105961404156ed6ce0480576eaa541984fbb7dbb32cb0a18911da6dcb65961404165802d0c4606edbb89aade252b6da14ed36e3598d93aaad852fbad9b6db64eaab61415db8d664355b0a156db36dfd5aad851c6b31b27555bd50a787b5db89aad852c76e359989aad852df64fb7666db (by decide +kernel))))
    (s 213 (s 66 (k 8 16 0x54f1e94a9e2a541c6835205a2b280ec68aa7b3006d0c452b0cb2cca0c0452b37526140461ee959ba908a0c2959b88a0c0ab6893040007ee959bd060201b793b9fdea58856ab450163953aec5558d8f3f7a962aae1b63d4b15563632adca9d762aac6c61fbd4b1555806de4ee9774acdd154bc6862295876fb65f490e042a36301d5eda98ad3aec45402712a75d8aa914058e977cba962e1a02a01389fdaa4a804e2df781b (by decide +kernel))
    (s 54 (k 7 12 0x7659be2a96c1b6d0c462a9ec25687aa23a5da2a9e228309fd965c980ad0db223abd96585010591141864ef154f10c2816584ad0c464ee97769c552d836da188b7de2a9ec1c8568622af6d4ed2a42961d0116952612b43d511d2ecb2e4c280a88e7f781b6db47a21caada21c4ad13a0a769b (by decide +kernel))
    (k 8 13 0x1644308cb8a19644465c50d864eed38aa5b6446d961c2d0ed2a42a23440a86d961e4ee9778aa7b054a0a188b7de2a9ec1c6871cb15e1431511d5ed95f6b0e16868aa5a2a9ee42182205439fde2a9ec232c543116fbc0de2a9e21b6d0f55878aa7b6447ab43d561d2ecb2e4d911ead0f54e9873fb01b354352b450155b5490920a757bccd8adf3a9ed972e968a86d911bed61da6cb28911cba5a1886059614042ed73d80885a1a952ed154fa02185a6d76b9ea4c31a188b7de06cb2c1b6d0f1223b4a93005a1ea88e9776ddc4d56db68712b751014ed365960e52b4354a011d5ef336e5b (by decide +kernel))))
    (k 7 13 0x8a69fd253e9488e5b08cb150db2232cb0c687891196586343c488f3368ae7a9308cb150c4606d536b63024541bb372daa9853e72e7153adcb612b43106db1ce020d901dce6639e09052d822c4800a87891764c23aed92d6512f14c64394ef6608a003d4b11500b152a0e3c0db2c0208b3045001b538552143ac88c99d9933 (by decide +kernel))))
    (s 36 (k 6 11 0x465d4d582f3bac54db1d7aa53e9e4b6009ed7ca258281f610b4723225db952ef910eba522686d1b8de3471141bc48bf5f352039e347112961946d8b (by decide +kernel))
    (s 54 (k 6 9 0xae00211c944b45b4b00188b1fa7b204dafb305da4455e25a8d1632a342c171bac53424703 (by decide +kernel))
    (s 0 (s 78 (k 7 15 0xe371ead72bccb3424664c25572434406cc1499296e3438e5e34310d961b535dba7e343b5118a40396d961d76e1b5226c99d9a28debc2cb023c8e18232fd2bb58082ac0659a127f4b26e060db952073528072b090ce6a500f4b68b01101b537dba4ccf1b9ccc72d154bc5860b43d4c108c27659d3d86343721019b (by decide +kernel))
    (s 66 (s 153 (k 7 13 0xa566ea422852b0e959ba908a14ac315dd2b37521142958631b7da74cdd4a8085c9d30f0f76ac98e99ba908a14ac3b7dd2b37c446a542958763b7dacde83e4474ac3b4df2a00aec454027181b (by decide +kernel))
    (s 3 (k 8 14 0x55102921a24aac00d732056b26e068ba14fb564c74ccdf22395a180d0a30e554f7dacce5686834c84603428c3b4dd2b374552e568789908c268130ec77eabdc69164665ca03859340eaf68aa7b3286a4474ac3a566fe923a9740404d0261e1ed13090fd203859340eaf74acdd4b5223a013409872a25e921f280c3f659a56662a23a14ac318de4ee7f7a5bd485188a804836438f036aa231468866920ed8c070dd32681b53 (by decide +kernel))
    (s 183 (k 6 9 0x2a88c51a21c2c9a070a8073630183a04628d10e164d0334a1c09c00f4b62b588a8058a95071e06d544105cb2681c66efa24a0e301b53 (by decide +kernel))
    (k 8 16 0x12aa7bed6678c0a1caaf0c8462b6cfc0a804c3a566e8aa5d011793a61d2b374552e80860d4e959ba96a4474295874acdf1223a14ac318d9669599ea44743669d1860dba566ea422852b0c3f74acdd484505cb0e959ba908a0b96187ee959bd010b961836d76d010c07b6d4f2768aa7d2b33a1a911f2f02a0130ed362b588a804e30373fb858f3a22c0aaf9264c2c6a93a22c0aadd6c6a93a12d57c9326163cfdaa654e992d57c9326163c9db53c6ce15d88a804e30374bbf55ee8b23321a348e6c60345191b2681faaf7906434691cd8c068b26464703d2da2c9cc86b94068a32364d036a757b (by decide +kernel)))))
    (s 174 (k 6 10 0x114c3334f148061a38b16800a860a37c054c100dcbd4a0b16a4462c474ad9d3d4b148061ca8072d162400543b5b58074c476fb2cb90a4030f1a1daca9d311a33 (by decide +kernel))
    (k 9 17 0x2d38b0e56862a232cb93095a18a88f336597261435280468aa7b0a1a94023b4b01511d0b48861406365972c4478b0e8036ed2c28080cde4ecb2e35cb614352804781bd2dcfecb38b0e55cb95a1be600011965f6b0f96d0dca54008f33757b2c8280a1b9626423bcb0ed37d9c5860a02872ae5ca8011f65f6b0f1a1b94a8011e66fb38b0dc6b962a0543950023c0ddad9d0016cd0e316ecd154f05014372c4c846fb58769b4553d850d4a011a2a9ee4c286a5008f2765960e543111d5edd54a808e540045928f8718bc9df2a002d9a1c62eaf6eccb2c1c6b9740544781b4553dca8086169b9fd81ecb38b0e55cbc6878abdcca02a40623b7d965850549d04659a0218666ed6ce800a128f8718b7665961435223751141d9964430a0ea2283b3c9dcfeed2a4c2862232cb0a1888f3376b6740050947c38c5bb3b7dda686264236169b466e5f (by decide +kernel)))))
    (s 78 (k 5 10 0x2557243e52a01ca64ec9b4999e373998e5c24752e56dde3781d860b4305953a70423 (by decide +kernel))
    (s 66 (k 5 6 0x69d3be447e9b392d7e15603757242858b21ae5932a64703 (by decide +kernel))
    (s 174 (k 7 12 0x528a405ce663962931a14b3c8d30d52048287a9b562ec2011e24ea1269f0521a5a96791a61a2ba91701b962b8b160543d4b158402303daed8491e54c6a5c64545f71917fde6f8326a1d2c6546c354d84023a8dd2b9528314b14806182d0f534a1c62ec2011a33 (by decide +kernel))
    (s 114 (k 8 14 0x5a61586a40b431511e24e9c949f6b0c16862a23ccd965f6b0f1a1e28011da6e954b161a2b972b43c58000468a07dae2c605b3438c5da6cb2fb586e52b43950023ccdd5ec140a58b0d15cb05a1ca8011db76681295f26ab7294014f33659c5868ae5c65050f111e06df6d9d0016cd0e316eccb2fb5868911cb05a1be4008ed3607b158561a2a964a41cbc686a94023b7dda59bb052a0a94023b4b378511b00686a599b8513a9507676966ea4c214478d0d954986343ccdc289d4a83b3b7d964452d0ef2c3b4da33 (by decide +kernel))
    (k 6 9 0x9416069e6994b8c8df14c3152500c5ca8901743c4f2a09ace888e5ea6c20a52231623 (by decide +kernel))))))))))
    (s 153 (k 8 14 0x45c2c70a5f75903901da87e8d2bc5eb22b5c5c7246315238a5028fd5afc063d2c132afdd2895e9e54d30a74b14e84a6a319a0b553a34ac55eb2182f2606d7e00cb5f83466352c54d20c0c151b560a8c18650e43b9aa3811731734b9c08bdcec55ef30e76660372c53aa37cbe348662bdcad0d644de806c3ada2405d6f03d4df108ed9ac8b0dbc06986d7ac8719d4810c6c33a51942cbb7a9163a40ba7dc64ab51d0e960f34c034f0ce9ba95e75f12264b05b160ad7a162558b306c733749140e04d0623 (by decide +kernel))
    (s 165 (s 78 (k 8 16 0xaa29a7921cd29b2a4c070b26223b3ac913d3332668ba14b6c81dcbc587535c01723c051436ccab26df30588d57d2438501a28072dc2c9888ecdf6e1e44f4ccd145599e960a4752c72080dcb6c81d878fa45fe43a1b6655937042309daa8ac9ee886d901a2835780dcb6fb599b648eccd2c155486a5b640ee5e2c3c5545fb2722c8743d4a0d64dc108c0362a0ba7a96d961fa48f01450d172db2c98466db (by decide +kernel))
    (s 168 (k 8 15 0x18d31aa454c7203878957b4e933771d57ab89d4a22220e6cd5154ba0d8718bdca90164a05caad2475aed546837503e2cdcc7ea23b18e468148297aa75891372d52040a83a1e2d902786c3e5402314a0308ae5c2a0a1c2b0c548ea58a88dcb6fb438335982b82e76e598de08a83a1f2f061ee6c665890623c5554a7096221a975dbd5b2fdce73db337a9719c506c54361ca8046a4e3269860674d144556db438c5e260458c9984eed2e7dcd02a0e78674cb35405b668336439b17e9506ab5a0dd40f8b373188b19b6ecbae7c6cb11373c524752c3275e1223174385b26c80d87cad962c4649b (by decide +kernel))
    (s 132 (k 5 8 0x10a75cb3c214a370a1cd8b450005e262c67b569888faa630083 (by decide +kernel))
    (s 159 (s 138 (k 5 7 0xcafdc4bf8751025b648868aa95bd10d96baa56441003 (by decide +kernel))
    (s 54 (k 7 12 0x230a74db68718b050005e2836503d8d1471e19d36da1c62f102c1506ca07b1d8ec26f03af8962f102f141e363c9dda5ce13781d36dac5828002f1b18a48e60020f036293080524752e72e772f161aa48ea2050c544799b45800349b607c64b2e3aad10a5129e01d344b9c38c5b281ec769b (by decide +kernel))
    (s 66 (k 7 10 0x119858bf4c03a68a0aac56b803d8d1857074d880900ad7007b1e06e330b9eab953a78962e55b26403b1b53953af8962c5405578d8e54ebb16355e363c0dea5885405578d8da99b3 (by decide +kernel))
    (k 8 15 0xb9eb9ea4d9118ad0d80ad97ee739ea4c0b282862a23b1dd976e739e2283052c9d8ab9e205686c2724752f03659726c88f9335437dac3ccdf2d03d13a6c4ea22ab65b1da6cb2e420b28286c2d2c0b2828622c768aa7b9084686c32768c29d3458bc40bb1aa83c0db642bd16149166838ed3649b2cb8d72f161ea58a862a234573d4986a58a862a23366597211a962a1b0150271578ad7074d8ac1b32cb908e4d0d8126ed36e5b (by decide +kernel)))))
    (s 114 (s 138 (k 4 7 0xd416a0c8ea11c266506003e54023 (by decide +kernel))
    (s 198 (k 7 11 0x292a0e40703a68a931604088b18648eca0341da5cf0a74cb2c5bed02c1116314c8239a8801a0c03769738280e074cb2c5813298b1c247306a2006831bda219418158f4a9e06deb474db2ca51b0e31649b (by decide +kernel))
    (s 183 (k 8 14 0x26f03aed91cf94662df68160d8c52470083c4a9c0ebb6473f0a51b62c0994c58d14c00418dec26f03afc9d5b8d94662c1b181228041806e14eb8e758b0265b1a280419b37da2ff03c26815568c668b0a1d3d9bc90e6c5e2886531d8ed368b10132d8d950745bc552727dac305a63850f95008cb2e4fb5860b0287ca804637b2cb93ed6183c2862a2300dc2b92930c4f550f122336799b (by decide +kernel))
    (s 36 (k 6 9 0x5fb47faa5206c7aa0b8e4906636a9954b06c60b9e6a490757b31b54a40d8f56490793be5a88155689d36246c769b (by decide +kernel))
    (k 8 13 0x4d853a6d91cf94662c081116345008317ed1fea94996c789041d16e3319415582c000e7a20a1d3d9a1c62c11163b4df2f040a4e5aac354a0a1f2a011e66e14ebdc74a3316088b1810a48e0107191570fb40baac06850e9be4a3e1c62e5576b01003b1da6e3347f8cd56caa5b2d8c100210745ba552727dac354816283a1f2a011e66c0360b922a96c393431511ea473ac5813a648858d14020f036135c0155f7973d1050e9b122801163b4d8bf68ff54a4cb63654198daa5206c78984193ecc6d522a96cb63d592418aed5205898418222c619ba2d9b3 (by decide +kernel))))))
    (s 138 (k 5 9 0x272f4442ba5d2e365bb9ce5b031bc1050f54484750a5e245d8fb07b7690623 (by decide +kernel))
    (s 183 (s 162 (k 5 8 0xdc95731aa4e3dca9016ca62c7e9238030cde84a44683 (by decide +kernel))
    (s 66 (k 7 10 0x8cc66ab3481e01d36da1c62f131638c84d02aacd20b60674d162db38b8ec781b0cc03ae2a0555ecda0c1c62f13163dcca9d3d9a8d06c38c5e262c613bdc864aa01d34683e1c62c1016300dee4e8c48d8cdb78db (by decide +kernel))
    (k 8 13 0x16952c5871940c5431511f2d53cb2e5e2c38ca0a18a88c03799128ca170b1649bb9eb9ec14a3282862a232ce2c3548120a18a88c6f765d73d4a3282860ac36c88cd9965c9842740241431049bb9eb9f0ac3520c9d762a18a88ed30ac38541431511b2a9637b458f4593016ca62c6809362ae7a93054d0db22336781b6cb9f0ac35254a0a184d4023c4b9ea58b0e102624143a50e08c6f76952e4d0d8624466cf33655b2cce5cee5e2c354a0a184d40232ce25cbc5871941431511b532ce2c371ae58aca9d362a18a88f03659c586a941434438e58a88f1b66db (by decide +kernel))))
    (s 198 (k 6 9 0x3973e72f420a99aa902d780e19d3352a3648ea5b160a00d48605fadce03e2631163852bfa4c6b9725bc866a200683 (by decide +kernel))
    (s 162 (k 5 6 0x2fda3fc64a955c648ea5fa89cc58edba59a0e3929ca94d683 (by decide +kernel))
    (s 66 (k 7 13 0x254ebecdb1b471141b0e3168a22ab6cb8b1c66162e54e9a2880155a36300d9a601d76da1c62d1405568d8cd9a3579d1891b19b6c324df03e54e9965ce0482ab46830718b15a45cb2e3b1b53953ae8b168a22ab46c7196cb17e98074c5477ae3aadb2e2c601b854054022cb8cd9b64ea94038cdb781b (by decide +kernel))
    (k 7 11 0x10b65db9ce5c2b0e15050c54466a4752c56cbe2b73b73d154b6119620541d0c26a0119b32cb9302ca0a18a88ed30ac38541431511b2bf74a02d21a9781b6c857c28cd1724e2d3649ba54552d172cf30a0361aa5050c26a011d2a962c346b3e1c72e15050c5446d4e95154b148061b8d72c1601d762a184d4023c0d80d26f81f1940e2abb553ad403a6c48d8ed366db (by decide +kernel))))))))))))
    (s 177 (s 101 (k 5 9 0x16a57c0952a675db2c9a08599a40e45c960b62c96807a316341a6c3215a45c0683 (by decide +kernel))
    (k 8 15 0x1809943fa6ca018c868d5e82cff4a1cb9f0018ed70f5c321c16e547155f04541e8eb21b40e42a6d1e73a0d1a56897703d93d644996bf031029d357b1f00dcf89712598e16c8c696ccd524754e0d174f19f3a8e8f7e90100768128de9fa5420c15381f838743e56bc12671a819a8d04829a094cd7018d47b95100cf5bf15b2cd5ef2217321a966a34a7350da3590f94bbf001b0db2614e8c050d58aa9f078985c1fa4bbd93d6e97398dd436f063e3ef96af12abd82d15a4cc185dee7644c06997bf19a31b9d53b9625ac8990dcb (by decide +kernel)))
    (s 132 (s 198 (k 7 11 0x4d62853163a502d52b48306ce0481b2c9ace0480036a906c74a0586506a906c6041941806d53600832831bdd76e1319dae0b12c5f28120c4b1637b1ed88deaa50a61c36dd5ef940ad5690745b (by decide +kernel))
    (k 8 13 0x7db670241197db634013bb5b3810ad419b3d4b122816fb6c68232fb6c62b5066ccab7a96202b08294882b439b263664cc468d31347b6652b260a66db5481584541f28122a0dcb719b08099aa6c01628372f806d538817631419b6e7f78ea4a9b10a40016088b1e307b12d20ebb6fb4abbed22016cb6314804c9716b41d16f5255f668718b06c6290005aed41ea4abc2947c38c5e205d85db4782883abdbed2ae0d8db205825c1220e8b76fb (by decide +kernel)))
    (s 159 (s 138 (k 7 10 0xcf44b8288e19de36512d52b78105683091dd10d1663930a1a91180e55fb890ad86221a2d73eea000cdb60b417c625ca80875970cc6cb9741b223019b3057ee251962b080868b31c98506c88c0637b (by decide +kernel))
    (s 213 (k 8 14 0x16515cbc5874352232cb8d72f161d0cc9d74023c0db97fb2a7a640ee5e2c315a1da9d04745b044b1468870ae0078a6049720421c2c2e301b5354f1ca8800b7241f5e4871e06f9514a981204500e3a2d9332cb64474a4472c56868ac32caad0e39719a1b01511b532cb9364468d0d158799b2cb65cb61a94005431522e23c0d96515cb614395008cb28ae5b0a5a18a88f036e5b09a6aa4e302b18a0e8b608972b110d141c0060897a4d310e326ae301b53e5e0544004e303719418e871d16c999b365d39d0ab92d5ee36cd060e3178a802d156f41e222c66db (by decide +kernel))
    (s 54 (k 4 9 0x1974e742ae4b57b8d8b1500586506cb63 (by decide +kernel))
    (k 8 15 0xb34a4472c56868ac36c88cb2e34d3071cb15a1b010d4cb2d972d846686d964c23c0d965c85686c1b223ccd967120e58ad0d86a4475db2ca2b96c286a446594572d850d488ebb6594572d8501511e06dcb6135c0132d8f141d16c16512f9782001f2b110c112e5e0800641a9f2a0023503b8f03719418e871d16c99a2c05dba5a28072f161c65050db3993a623aefcae962e5e2c315a184db0804745b2ce9ec115cba1a911b96c1125502b083978603f4c8ba2184de1610010a42a720371e06f52c455d14038c0ac20a2d82242bc006b921b5326601b (by decide +kernel)))))
    (s 114 (s 72 (k 8 14 0x180a006b110e16800d5280468aa7b9308ca0a1b659308f336137803c2c78b8c0b141e06c1406b110e15994006fb48823b4d9675469cb61194143d488ebb60be73531970b3658a88e8b68ae71ce8718b06c604599bd0659726119414354a011e66c1454c10e159940072a03c08ed360be731642a23a2deaec1446a98c13e086ca03b4b085a1b644799b25a246372c4439cb3280801da6f5469cf610b43c511d76c14485c3059b2c544745bb7dc291e0280022148f01442d001b659308eaf78d3fc2baa9439e3b4d8a91d4007da23aeda93 (by decide +kernel))
    (s 0 (k 7 11 0x35539a90c06288d13005546095af043856140078c011d5ed130352a3dcb110e1598c2800f18023b4d8a5cf7dac385a1da81c46bb74f7dac36cb97194143c6008c0f7d961a972f14ea878c011e36ed341f69d046a4ebb6bb74f4409050c148396c0544745b (by decide +kernel))
    (k 8 16 0x1436f02180c511ee5ce8a018b7da058a6c7ea83451403160d8df6817ea83b7d8aa9c1e04385614007888c0f65960e42b43c6008cb2c1c996d0f111dbecb2c1c856878c01181ef336137802d20e314d8c0bd50781b8ca0539aa021c2b0a003c6008f1b70a47856140060b446a4eaf62aa73530438585666c2800f1f023b4d96452e5e2c385a1e288cb2fb5868ae5c65050f1802303d96615868ae5d0c6008f1b60a6a43000b446a4ebb60a242e59166818c544745b (by decide +kernel))))
    (s 54 (k 7 12 0xe54004e35c6bb6830a8534aeae502412a01c781be540040b5c6d4c0f60bb7a15d2303527193bd93111c3ed70445275db09a04e1004d0270800f6fb572e322293a2dbed3a2238d71aaa9ee4d911d06cb0ebb613409c20a2dd2b2670445276fb (by decide +kernel))
    (k 8 12 0x2959311317184d3bf171f2a002c5c7ca800b17181eda9d5ec15fba5048828d01e3879dec98898b8c566babda9309bc252f4e304058d140bd541da54a94882315a1f28130edf659b8e9a672c4465050d8293aed84ddca938c081b1de65f20c26d894bd38c0b14181ef94a85971811a8841dbee96b2c9b226341998e352745ba564c44c5c6a9aa2aea9e1d874b8f9205eaa0ebb7cae9718102d41d16c15fba5049b2434406ab5cf102b43615dbac9dec98898b8d52826babdb2f9c485c46cbd145b52637b (by decide +kernel))))))))))
    (s 141 (s 72 (k 8 15 0x2736da0f8ce16fb5ca82938e49b6f5516735c86f8a0a70a81f6816e0a88c67d14ad1a2ce8a969b09b4bc366f0ac311c9a1a952ef0360b904d11b0c4d0d154bc4d57f12e12b751014ed360371335fab5fe0892be4d56c5214eaf799bdc9570265b19a8841a2a9745b45438a90b1bad03c862cd37405cb6c15fbb2a536512c95018c1c5418d10c54e854e88362b2f8e8bb6cad580edf72a6aa3152182cca00354d840234672a0b44bc08c5546ca031498f4a0c8661b (by decide +kernel))
    (s 36 (k 6 11 0xc7154fb91bc87a96bc5b8140d79e2a1d4f00147303027b594d45d2d0b6500391ee02063921b164aa9028479928beff2d41bb4670b5f075021e98e7055629b4ed60f878d8c4b (by decide +kernel))
    (k 8 12 0x73642782d122ffccd4a15fe311fe74f3033f151a7e6294a6392ffc812d475b6143f8d16b169e135c71c4b1ac860a150953a8f331b5e2207c933c67cea9699eca5b6ccb51c89e3fbf5304cfcb5c89f039375802bb295a636188a0031c896ed021519daf81a65af1db271add34314851af8d06a3e1a0b448bf700d2a3c6230dea377a7034ddec56fa98467d58a449f29520c0719a3fa935f80cf0f9c020d1377b6d2af77c2896a31ac8613b (by decide +kernel))))
    (s 153 (s 72 (k 5 7 0x229819aa8c528015efa190c1f539a636664de800e14ebe2c583634023 (by decide +kernel))
    (s 36 (k 7 12 0x293253c019e98ba20552921035e683414410d2d0b7c8020cad7b940d8b4553c2a719dee402828dad633d28cb7a2800407deb441ab62d954e33ff3a525569af31ed78dd604c97d30c0cced5eedd205e043816435fa98f3c16180c3205c8e03f365b169f6e194743845bb108c4b (by decide +kernel))
    (s 27 (k 7 11 0xf499e133b5e358ba7a0f1686a3fcc892338d40f76a9f00dee973a0c146b86d7ae8643f54be5f1804d34b6c521b42b11b198c7e58a7cf30c33c817a180e14ebca99daf422a1672a076bd087255b176012610623 (by decide +kernel))
    (s 0 (k 7 13 0x7caded7fa70590968b4af1e3ed26e04e489691e129199c6a076960b7c075a4565b5e891ffba8b3869635fae9e83c5a1a8d109ac38637fa5ce83b9be7514b4bb29f1409973a48d387432183ea6199a247ffc9266178ac67cc7e5facbffcaef30c3c58a02f430182c1e85e983f81d3056bed4ab421660b5e411209560362dd363050623 (by decide +kernel))
    (k 7 11 0x3e6b7eb7b5e250bac96671a81fac0b26bf32247a7cc8c6bc5d3d078b4351828dee973a0e143284a374ade04e864307d4c99b933042bcba49861824c96fca85e63cb9cf918618fee72627260d3f2db85860ca857e588efd34301ea4ab82d7a10b334b51000c5d8050623 (by decide +kernel))))))
    (s 165 (s 72 (k 5 7 0x51492a031d2f85aa190e26910ca2699333a00381b40aba0b023 (by decide +kernel))
    (s 36 (k 6 10 0x1cbad5f80ce258282124bf54ad013a1c28d6431c8d40f738215c980d79941e298e14351fa9e4c60e041b75b0e800f3284248a64393a01b1623 (by decide +kernel))
    (s 0 (k 7 11 0x1c9299c4b81b9c0670ca0e146bf4f9cb88036a9613787432198de1a34aaf042b1dc86ba4dab9683c531c286a369b5fdba3ac16cf0e3363b4cb193338516e448bc2bd22dd418fcb955acbc19a3d92f0c1b1b0fd2a10f4301ee4f3578735217ed52975262f12cd0ca9d8748ed0398d0623 (by decide +kernel))
    (k 8 11 0x250219e042a0a04b40c6a31c99e15a4182d75e18d6635006d52f850c87ca1bd81c344d563b708cbe64ccdb22c8bc2b720416ea0c7e592d5e4ab5c306c6c3f4a843d0c07b9dc87352dca975262f1a054ec04d7ac45b98d06231c894006146b31a05d4b850c3245c588321ee61706eb57f01af15068be214c743518a86f6070fd6c206670b17850298fcb85b0c3f4a843d0c07b931b541cd48c6d52975262f131aa5432a763133a0c4613b (by decide +kernel)))))
    (s 21 (s 189 (k 8 14 0x1ea64d7892256aca92c3868b68013018a6ef32f9af1d02de44cc90887ea64676be7263c8070921c0ff20467120a80aee801af86a3069ff00669ded403f023f56bc493289e181006995c996eb6a0226648443c42f324281c64ce8bc3151bc49a8c1a7fc001e04613b352efc2c88fcb654922e15c30182f404cb4281fe408ce2a24d151400d7c351834ff814ad403f0231bd9a5af83f66ef32f992110e26910c82932625b6f90a6664de800f5281472bb7b56a9172be3119b3 (by decide +kernel))
    (k 7 12 0xe53225fa9919c6a0719b26bc6a862a0d472b47352e7c3d2a384031d910e16149b72bc2c899a6547061cad0c060a25c26d8a7dda80f97c7cb03118e44811a81a65af1aa081460b028e6a5cd5237f0ecb14156b80632182f2c0ecb800c26d8a7f80f1004613b14c1c55466a5ce164f9506321c2937a00305af6c917cbe3119b3 (by decide +kernel)))
    (k 7 13 0x1ead7892a6499b8119c6a06f9124a0de25cc6891af31a8cc6a96033e2972554b0cf0e861941828971da895a51f0c6b21c2a0f532151fd8223be522e642a3fb044772db85b20240abd93305120a97365a3ce1f971933d951fec30d5ae1b0cc6a0a180d1614066a34f97954b04f0d018cd363c623 (by decide +kernel)))))))))
    (s 78 (s 120 (s 153 (s 89 (k 6 11 0x27958815cf6c822dab86871cf0d31a5fb41d962a49d3d463594de005eb46894b9aac29acd022bfc6b936e0b2322e87e3566f86ae7222869b46b653e1562a04fc6c280d0b81a3 (by decide +kernel))
    (k 8 15 0x393392d5a35d233c0855e8cd35b5af7ee579b7e2f08169806ab0215e8942ccb11c239cdb19a5f377026ead99c845576325a1c5dae586dd0d9b14b0f86e8e2f7217977e0c9d1dcec36d5e1b74743dcc665582c4685fae849bc077e94f36dc763308eab2af73e973f8b9cb083ccb14b9fe9d143c2d6b01864f262c6071169c3c0e35bed5ae4a938b25aa4c38a46d5c0db3d941a0d612287c4294029d2d4fe264de2d9c2f419b580de3fb1513d6a860355e3db3392af1e89ea6cdb01fda0d2da62ea47a5de6694b6af95f6d9d68559b71cda95603854491764c55b34ad35e70046a3 (by decide +kernel)))
    (s 141 (k 8 13 0x1564e3bd6e090357f11cddc0981c458d55f225c46ebc43dd8cc23551ce811bf3654a6032af12e5c4c2d3c4aad9b6023b4c8ee64e8eaf7400ef9e211a170b5e2315a9ebb2b771a3163c9b6731c301c0f97950396c256862934d0d0016c98d78b748972bdd3634023ecaa897ea34f806d81b56a3552bf16afe22c6c95233e86aed6cd7a4bf6ca578100683c4eac5e4260ab4e00d643 (by decide +kernel))
    (s 165 (s 101 (k 6 8 0x25712af8f9542dcbf0ab32ebfa1c2bf0bc4d3c5e24af39a835664399a5b633789b333de666c6625a6cc899105763e5c520559b7350192dd4ad3422f380a3 (by decide +kernel))
    (k 8 13 0x576c9c9bc3c589ed7e8e3237c2b5703849918daa3cf0f0b3cd5f00096346ce85cf3c7c2d99c24c99685f141b46bb1b0f73010833a942f0b85d4d57b96e013b1b9759dcc0eb25deaf42e8709d3a25cfb044d32e78ad084fd263e2c062a9b46b69a5dc6f61d015d0a7b26c5259e3a0f14c50c0b2cb005cb6afd44f6bccf4072a5a3e2d463964b959f18cff1f8f6acc70a4de178b52c49b957a37cf1ee4c3d2a04fa9b6b76e1412eec770be93197efd20385d0a189a0f12a103ac5ef1f194d8024d369314b46358242689eed6b06212dbbc236836419401edd6ec69c7a4db8bf528acd86ce7e88a979a8e8643 (by decide +kernel)))
    (s 177 (s 89 (k 7 10 0x2c012e0b3b633013805cc6f64ca89385a445cea686d21da978e8639a0a741a7b78b41aacc466384d1fdaf05080483b2e558947896e9f47fa0345443b1cf64415755a6d04a10409e54c4d07a3 (by decide +kernel))
    (s 85 (k 7 12 0x65a85cc4e50829b177936d862a9b46b72e8164d285c89b36eb689cb852acb44a696d58a5cfa05b46fa1858a8565e84fb287a0458e6818c0b4dacdf4f64dfa986bc1a180d6bf47c5fad9eb689752010aba07b593e396a00d0623 (by decide +kernel))
    (k 8 14 0x96b309bf149c4f6bf4e0b57b9e95f69abd6b6aecf0cba8a6e778f8d7076f4d76b06cc3972eabf4a0c524b93685e04cf26963b905755d8cb9da7090f65bc7956c9c25ad93c36a899828472ec7c3acb31b350e2d180f7307e270b7c89701c595e4b5cb8fb5abc48cb42eb26de16ee5afb8dee5f9b0d6a6a466c0763119aa2de233d8c0ef9d2a3d8119ae1e071adf6fcd019d7900cbec152e0b5b5703 (by decide +kernel))))
    (s 201 (k 7 12 0x224ab4ef9e3fc182bd0ac08d3369c2e1a67456786b582dd0cbc32af144827b180df29414e1eb5ea40e4b4a3ec9bc3c398cd22e2e070a0715e02069b2496c115e2312719627031a8cb6dd69e0b170055a158d34f0c8f60a658a349f868febac5559b0dd06fb5a6691ce8f0bcd56460129b641bab0d48f312302cd60643 (by decide +kernel))
    (k 8 12 0x2113cab4ec932f060af7ca1760464b788c8d70b85d0c9c2119576fdcbec55565dcf373fb7ed5173b2d93230b8685f0d9db55810bbfa9811d8c06f35322069aaf8c525decbc5bff16c759e180e070a39e0e4cd78e89118d3adb0537b11e680c28c6fb789940624d460a29d1eaeab124639619a50807c3554cc66e101c323dc4d28d27cda4bf1fd75ab186916837dad385a0df15599a91e624605b64d3e334b17f06cc57448c02538043 (by decide +kernel)))))))
    (s 108 (s 66 (s 153 (k 6 14 0x2123dc4ef9557cba4798eed9694d1e7a09f6ca25fe5469d09f70966eab554a685aaad655b92ae813116301b2d63f1d0e2b65b0d6ad1c200ca87d9121ac87ca071481cca467970d7f1703 (by decide +kernel))
    (s 141 (k 7 12 0x3f36a05c0e22c72990fc1de926413ec9769403a1789570990ad801fa78e3590f520791c503c1ebd79db47b65e181d0f650055e2d1dc23f0388b1de6330a7860443d481e47140f2776fd9db47be00743f12ac47a07116315f394d0201a23590f19039e2e0739b (by decide +kernel))
    (s 177 (k 8 14 0x2f2953992e552f0638edbabcea32a2f93797095b0ef3085792ef2e344c2567340a0517c90630f1b6aaea23bcc660280434cf001dd6e732589a2c521401c719a0f820cdc30da9924102067890a4971933a5609a2ef394c37669923a365c006392055a3bc87212543ce408f940fc4a93291c0d898e74f59848f311ca970111d96e74643bce531cc5cfc36f0caa4b8cc63edd5f823a003b7daaa0d90642301ae0b3a87a538495585a60403c57895d06990d2d30221e305238a075db (by decide +kernel))
    (s 33 (s 201 (k 5 9 0x2aa0d90642339ac4e0b4024a00d9274562d7c5298110c33887329a47f1703 (by decide +kernel))
    (s 213 (k 8 14 0x15611e08cd7cec0688709b1cab4d76a1e94c08c6d8e10301a648e99019a747f99023c4f140d3247d1088c8baccb201dc7439c503c6da648e00d3a37511ea438b5c50385b2238034e8ed4792046ab03c6db2864aac00d5428e4fc21b2606d4c83b59f01bf415d5fe579b0fc99684ef77089d10192d0221e278a07089e3354940194d024a10f13c503c6db2fab80194d024a10d93036a6caf921bcd0a01c042757b34e9e1360a8470a995aec12d2ac070ab44a0110f13c503a8db13 (by decide +kernel))
    (k 8 12 0x2a3447d1f911f2c2529ad203a816036584d85a0100ca68110c321ce281cfed541118af9fa980d10ce6d16542e36003a8db8dfcdd2f394c8e5265ce68bab24b861dd6f14c09d18543d29ad0080673528295a6044365b8fe320398278b81d76e16c88e9901a29568dd47bc811ea438b5c50314f1ec88e8a55a3fcc8119a9801e32366f17037662a474c80e00872db13 (by decide +kernel))))
    (s 174 (k 5 7 0x2a8223061294f95698100c5319b940e34b4f102c878be60b91c503 (by decide +kernel))
    (s 201 (k 8 12 0x314c62b01a2198db083800d54111ba8d10f9507001ce6c1297d264ba271a4197921c68ae761b536565e00329a044387440d96d512b4c080653408870e881ce6d16047302bc00775b65c51a21daad00b800ed647140da9cfec123889cf900f111027f62a473099e003bad8a91c4428801da6c548e2214400da9b96dd68846a5789ca0a60cbfe336d03375a2554ad54c05365300ceaf6cb33448080329a044364c881cfeef20d66c388b5bfdaf2da9bb3 (by decide +kernel))
    (k 8 12 0x24710880d5444a8d10c532f8062a0b41bf97500dcb684d96181926e372cbec6807e95537d90dd9aa8223c51a21b2e25c6348d097d80e52c28814ac921c0a6334ce0cdd99aa023884ccbfc69c00dcb769b9cc96268bc5c6db418e1862a471029700372dde6f359b65a1cf1f2dd9b53550446ea5fa9f0af8e00d10c9371b46a1184bec6814bdc603a8daa82231597fc66f38ab0c16f01ac86aa1bf0c953d3418ad56334ad70c0739b (by decide +kernel))))))))
    (s 147 (s 153 (k 7 12 0x1a74f334af11ee473c311a007d9b085b35a8ab218e56f90391a82e067b4015eadc96c1fb5a5fe7c3ab5625d64c2d6a334e9cd2231de9a6c12ef868100344e92168d60ddcab21b0d239b700578a71f08a0258a64696b4a331a1495daf1a8193ec52a705656ac4b051163c442170e9c11182032ac73606a063db (by decide +kernel))
    (s 177 (k 7 13 0x2ab96ad4e6a62c8873942ee7a0191e18c066b5bfd223b256889af818e5468a55e8f16a56f796105e66a6ed28618f3d5929188cf225cc58421394dabcb3e3b928f9e22aec00f9595ab12d961cbcc68ec88689138d0090a3ac9108ccd1ec18e063db (by decide +kernel))
    (s 30 (s 213 (k 8 14 0x126b351e09301cfe81acfdc67266a62c37aa9409aad85056de7de6d6eb6dea830380f9755b5ce10298eb3779f28439d86da9ea81e0375321c755b29a44c30654d660355bb0c95e36c113f29500c96ad008878a8c16072dbbddb6d9bd2aab6266829e224534092843c6428f13c4a2078db7cc813808ca50870a8c16072dbe503890a486895182c0da9d5ed94d2031235ea8bc9923d90cb68928f13c4a20739be54213c2d82a01892a5596344b6542c870a8c12230a0751b (by decide +kernel))
    (k 8 14 0x214458c4ab1265a4b40bab25ab40216d92d23d90d12a3d4e21cf89440ef359a8fc439fd38db8ce4ef3296123b0de22205a8928e124585aa1c0608cc698dd9b8d4bd76d669ac28e36ab739aad890a6ecf5514af12e2ab61472de66c1139a407194a10c52a30581cb6ef76cb0112a3d5452baad899a0a6035c6a56db66b0a5566a799bc4b6a110f944b854789e25103766f9902701194a10f190a30581cb6eaf62b52a93840cf1355f750a7497095e66d1aaf8501f2067099404af0f6f990273480ca68110cb6c305a8c16072dbb4df2a109c0093cd8bf91e2196d125182606ca00a68110d12a30581cb6e73793b (by decide +kernel)))
    (s 12 (s 213 (s 168 (k 5 7 0x139bbd148b557ac1486160a637583c78bb64623 (by decide +kernel))
    (s 156 (k 7 11 0x4c91d3203452ad198d33a011e278a065b569544b518227e52a5a01ccd06336344364ad40cb6ee44b5a51deed9612556006cb65a08789e281d8d56eaa25ad28eaf66913f280c8fa73529c4d5a60443c4f140eb220c28f2777922fce41865bfcf16d78cdebc02c15860b32ca478db (by decide +kernel))
    (k 7 11 0x1657a226660dde45bc512182fdba48acb41b85d0d041bac8b6caf444ccf144860bf609b2d06e177bb24d1edb47be579586e17439305faf10ad97d40699d04364c0cb68a44b5a51d5ed099268f6db4b419f9586c126039fd024c3325f6139309ac3cac3e49a2e96873fa65a85e401c9deeff22779a0329a735298110c33032daaa25ad28eaf72db (by decide +kernel))))
    (s 201 (k 8 13 0x4d6161fa9b4fa8f07324b0a2fe955c9bad87e32670e66b9545fd32dc272757b75b0f925c07375caa2e17eb0489992fb09c9ce6e2683705c25688278bdae52e2468a643c61de7c80bb4d98d33b8df222f0996926371be445e155ee86de52bf2a49178569b76708f0141218203118db450101408b5903c76757b72d8243b8cda2e968d2c37f4bb65f613934c91c01a7460a011b260689c230214739b461265b06e8ed729c5c72344c256391e30c1406879a6302ed3787b (by decide +kernel))
    (k 8 15 0x28374a32faed97d65230561d977a80bfced6992380815930a3bdb41a9305e8ff3204739b476f900372bc8198ad02cf2612b1550c3b4ddaab21265b06e0e84acb68f38b6b248162adb479b0d09a648e99019a746088f13c50344c12d28f1b6092a3019be5d87ef39545a20df68191c205873fa454085e401c9cb6e113aa615664384ad00f13c5039513e096946ecc141218804076b2078ecc1500a80d098a91c411759599d900f1b6e5b (by decide +kernel))))
    (s 213 (k 7 12 0x12603b92585160358586fea92c2c3f4b4399258517f53955f2c8955eb758a1198c6dae7084329022cc698da9deef180a044e557cb557ad148bfcc811a2a831e36e92c2c3e0a670e66b9545fd4b6c66893c1af021804550636a757b2481f244961d87f572f701cf16ca8bfa05a62f2030ae73739bbd55eb4522d5486165b643a8f311b2f2a8cc751b (by decide +kernel))
    (s 201 (k 8 12 0x24c07719b45d2d1a586fe9d5c6a56636cb765dacd55b8488c2a4d6622cc3b394b0b0fd2da3c1cc92c28bfa96ddeec06cd62e3d570c305048623d4072aa04006a60a090c10188c6db96e125352846e348b05c2cc6850c6ecef207c930b0f8297e97c670e649a145fd4b6eaf62b6898255270819ca5c4668b6dac3a4d064af3374906587c56d06a3c1cfea5b6236b7024c51ec16d3ed322069e1eed36eb2561f4cd174b6b7073fa0a24b80eeeb61b75caa2fea5b739b (by decide +kernel))
    (k 7 12 0x31b4f869478ad1af0b4fbadd61ba5ae9add87305a602bfa19b478adcbfcac36634398cd0afe9d9b6d9260ea0414d2ac3e3342947a8b01b3408530e60b59bd061a057f599b75a0fba83319be5d87ef3954591741bb2ed60c8d140b0e7f52db (by decide +kernel))))))))
    (s 156 (s 30 (s 153 (k 8 14 0x36abee366a5323066036680b05c2560a80c30e101b55bd502f10660b84ad954e80c30f2777b5c683314b9d2b458769b468aabfaa05c2001982e12b056180daaf8a645669a067aa0582e12b05877bbbdbaa058a66ab3480660b84ac161dbeef6c359819a2959258769b3e70e23441ab34d4a6460cc73199cf4555b01a499ac0b9532051ad2b05310a8361e1ee96b9eabf083306dbae34af92499ac1918160aca63850620d8751b (by decide +kernel))
    (k 8 15 0xc2ec9e93278a429c755bc4691a2acdcd480660aab8d2bc5532302ebfa23db398c0faa2751b0d06a28148ce6c51960a35c2eae8ba0670902c06aa478881de6106f05a66337aac3871429000582f140e7f788336914ac091ca8c98e47899d030e5b70d568419823971a578af240162a618751b41ac902919e4cb1a29a948cc05c0060a47c0ef38c806f05a66337aac3871429850181789e251039fdde76914ac091b2ca8c98e460a840c396de4ed06a28148ca6c1451965354e35fa6ce09561b6cb821603d487013c5a881eaee33274532c1480d7e92a11ed0108580f521ce251033e643b (by decide +kernel)))
    (s 153 (k 8 16 0xd502244876ad4febe3466ba2150f406b21aa98119ab87498eb6b325f30c0673769cf65f01b55b47164b06779a29a02d1309582c2a0cc30d1b2f80daadead101749cbdc180668c5184ac1501861deed1b2f9cd73d1556f56880b65f3850333cb8309582a030c3c9dde64f4aa5a378538d1a2ef394e18769bd5d8ab529c54689254f3d0c87ebe3468f9ef4e93180cf2c04775bf4d64886fd2d4e2921b281d0b06c60ad504558e4146b819f35cae453f41b2da3c05c28daa3360ba79959196f132df912daa4b15adaa780d58e746ea60070596d821e39751b (by decide +kernel))
    (k 8 18 0x2a897f0ca63c5e97fcd69f7e173c71ae010c37a3942f1986832a37a673509048306c6892a5ae180f1414498298e14b94f812fdc0f03443e5405de13016acbf02484ad70c06eb65c08e0396078f183d28ea0598e16c840d3a4985a62a53800dc18cda64c017148a00c70c16c840d3c3d82ded920663360b4cc66d161c38a450005e21dd47140e7f62953df7c170c7b0d925c073148831f5bae55172dbc9db28d70db6429e190d161c196cb01f2c0f194d82e0a71260b8a4385a3fcbe0198f57643b14a9c40a60635c17c6ea37a9e00812662b6c015f1a23590e12e7f57a1ab0c3e531d0019f3 (by decide +kernel))))
    (k 7 13 0x368a7864785352e603c6cf1034e5456e887e3453501ddf8424cc6cbe03900ca8cc66b655b600d70c8e9901c2d9081a68923c0f1de597871424d9784518c526a5cec88e9944b980d9469ca90f1aa80126f9befe327b8020e60b5b6cbec694fac36ca1598ef7643b953540096ad472ba315a18ba3851ac86292a25febe5bd1801ea56bc011a33 (by decide +kernel)))))
    (s 141 (s 66 (k 6 11 0x112f911f0d12e3ded5292343ca8b3b744f9a9b8b402b180df6c814d86a01c0c72671a4043 (by decide +kernel))
    (s 48 (k 7 12 0x54147f7e78e48424c00d863941a58e45486e582d0e76c53d50c78623c5a900fef3c5473e5a96963931bc2c00d862ad4e5e2a286698a7aa023a5dcab5e39404dbf3c736b4ce03618e74b1ca072f15143d5b3e96c08ac475db (by decide +kernel))
    (s 39 (k 7 14 0x3ca01c8fefcf1515f2d4b4b1c98d14f0ec00d860a0a37a021b9740d446a91c8fefcfa4e978b0c55cba0d990239505aa33501907662a3fbcf11e8fe03b0c174b1572e802de0236e62aa7206a036cc811a240e411304a3fcc140dd9896c73414e294043e563d0018ad011926cb3035862ae5d085a0233675db (by decide +kernel))
    (s 36 (k 5 8 0xe49b79e39d2c72637800d860ae582d0d331423 (by decide +kernel))
    (k 8 12 0x724dbcfd2c5862ae582d0dd223e5be78ae96081d862ae5d0350023767cb7cf1ce978b0dcb153d0cd2a3182c46d4c554e40d4078b00008c554e40d4078b00008c3377b514ad1066140510ca03bcf910eeb60a40d4062a23a2d828a90cd4074911d76db98aa9c81a80e96f8800046d4cd54e41d6800ef22376625be5be7e962c34572e83a447cb7cfd2c5862ae5d07488c337cb7cf15d2c103b0c55cba06a23767cb7cf45d2c14030c55cba05940236e6593cf963900c372a06344639538a90c01a88eaf74945d2f161b9500511dbee93a58b0dca83a44769b6a637b (by decide +kernel))))))
    (s 153 (s 66 (k 8 11 0x95ac88e569223ba020070bb34e8b4c0a010c530704cb0847e99cf9173acd8e1c03c981180cd34740431bd8a60f593211d242f35f231b0018a685910e55f38423f5a498d800f1347404330d9a91c03e4008df384277501b65c10ebb759138035404362751b65f530c006b91e11086dcc036caf9018a90d9400a90d945203218db6505a031521deedb9ca9075018223a8db29005a036505a0321a5bc485eedd9b28020cbc901906e6ca2901907676fbc4548729039030db28020ecd89a13 (by decide +kernel))
    (s 138 (s 48 (k 5 7 0xb4f950538ad021faf9e0309af5650c5623 (by decide +kernel))
    (k 8 12 0x1d50f414e2aeb43219a80c1506b148c462b414e6a344335019a544811da6c53414e6a8086eb39a180c1446dce06b1c15cb65a47a1fa4e6b269188cd9829001088c1456810c00836d8ab55053baa1dd686433560034cc508c9368a6a0381a2314d0539a90cd5800e0688c9366aa73521faf9e0305119b6db996606b0d15cb4551436cb8664c7359348c466cc9f6ea876aa0a715a0437501a6718ac460a400422314d0538ad021ba80c8fab480e184649b14d0539a8d10dd406536038611806ed3629a0a735219a80e0688c53414e40d4070344637b6e63db (by decide +kernel)))
    (s 147 (s 30 (k 8 14 0x3570bfaae2db6eb55b7da440a72934a0ef3e443bad82c0bc88e8b6f913be46886ca030581d76ed2a4c0168799f0d44423a8db281c876546ca6206eccb2c285e448c9a408c1401005b6ddb171ba3c2330deae17d76f55b6fd5935660a6cb55b54f5ef5248085d6cd54f02d44745b058040002d0608ebb6dcf1216fd06e2376637bc2ef25996dbb8ed660e556dc685305152180d50e08eeb68b8c0d4664884745b051521801c9108ebb76952600b43ccf86a2211d46d940e42d546fb4040dd9806c72270db471c88c066a8087f913d288970d8128ff3220649b (by decide +kernel))
    (k 7 10 0x8943b55053ca99c7f06d5143018a86d50b961d0c868ad527dc8e5f9902ac1698a1b5e0d225ec9ab5188d12875382f66ef61d1c87bb436a8a180f94eb8e6478d5efc61a432ae15c3405188c9f769f2a0a7dda1b5450c066a432db05231abdf840ab85ccb86e0a028c4661b (by decide +kernel)))
    (s 48 (k 7 12 0xaeed050063047f6920fcb5245a49801b0c722a4372f728781e124351433570c6ae1aef60b4fbf100f3400623dda837680fcf14a0f252d2df285cc01c830c722a4372fd2078521a2a8e860b5d4c6d7e102579964056d16500311dbec554b930700670507e58ae263618e41418d3960aeb8a54c87438523fe67c386f52b4c72020b1cc540c475db (by decide +kernel))
    (s 39 (k 8 14 0x10a9d0e0f96a51953a1da854876a85cc137c7f00d862aa71521b961903c24084351431c95ea0bfe6be33501c011d27f374c31572c1686536008c126ff9e23d1fcc305d2c55cb45a1cabe5c36236e609638ab968aa28647d5a4011d46e545546ea87a0433501c2ac118258ee48aa28709d15823a8d896e55d50ed541462909ac28643dda0dd30c16860323ec2b4e008c936591cb0d15cb4551433cb86d4ad380233675db (by decide +kernel))
    (k 8 12 0x15f3d4812c464c305a1c30423b48244c352a16a23a8d83e7de7c9862ae5d0c4890182376659f2fca000c34572d16860b672c439b952edb2611b73a4a90a5cb04b0d15450e96f801004769520489868aa28777d05a7dc001e04751b07cfbcf930c55cb05a194d70d0046ecc0366aa715a0433501e2c01c80c466aa715a043350196d8211866c554e6a4375a003a4e20cc46dced2a4096182d0e1275e095823a8d8ad0538a90dd6800cf2e1a008dd9896cb3d943f960ae5a2a1c030e12478ca8e878c5eb470d004649b (by decide +kernel)))))))
    (s 165 (k 8 14 0x196bc4f80eb07ba816676bc668e44f1276961e3418207d0d460b647805e5547c71ac16a9c96a1009c37447fbca131bd89c341ba50a16ebec9502df1a3b8537d953857192d5a0118e8643858bc3204501dc46f0cc7ea8f031a01fda675287d85aaac1b38134db0365a950a84d99c2c5e15b90218fcb267497cbe49f684e8bb2f896d9c7b7b927d98c323de089fe85cb3a407b0649f66326dc2fa5063fb05b71f1a31bcbc397d933618a97797f86d2621e959e4b9e58298e8603c5d27c9042c15860b4c6be50f2aaac07159acd79c5449bd68b17b725780ecb25ab434d8c7cb4a25ae1aeb63912ea6cedb1cd61cf125ab421a0cc623 (by decide +kernel))
    (s 33 (s 201 (s 66 (k 4 5 0x5644e99e10b030194d028043 (by decide +kernel))
    (s 138 (k 4 6 0x286de1644375a00309af58c576423 (by decide +kernel))
    (s 147 (s 30 (k 8 13 0xd55db6dbc4d56d9429eaa5626ab7890a757bd54a5db6db04d56c10a77bb052000c688eeb60b992211d16cd20152435100144b6a78c0516bd0608e54d5477911dbecd227b551c0abdbb36503aa486a202e502812f0bb6d9d6ab61441aa70102af7ab85f46db609aadb6429deed9401080cb4146ca0081a8851c0bddb2a80102af6d4dd324894191f7a88775b9535518a88e8b6dcf1806aa3b5e830478c05022f76cacaa38157b76625b (by decide +kernel))
    (s 48 (k 6 9 0x45806aa37ce11050234c91e01aa8e13272a502324d8347727db2317331e849166b119b3 (by decide +kernel))
    (s 12 (k 8 14 0xd54e4000288e55d47fee4a32da23abd8e54e4000288ef760a4000288f180a1f688eaf60a40036df211deef336a9ebdeb192c1506b921dd6e54d5476a23a2d8aa9c8000511cada5465b44757b155390000a23bdd8290000a23c603ad07251c0d11d5ec148000511deef337c97abcc96ca832175b9505aa32ca011d16c4b72aa0d2a0460a4001a5408edf72aa215023abdca9aa8e12a50239550695023bddcaa839b275023abd896dd9a648f02d341470a85608c936035cf614176893d08e55412d825608eaf6eae54176893d4d08ef770358ee54215023badcaa885590423a2d9b3 (by decide +kernel))
    (k 8 12 0x5352180106a470062eb72aa04516f180a0d2a04757b95500a23c5312a942180badcaa81145b45010140288eaf66db050042554106a60a008636d9432a380ca1951c06a68a1951c0c6dd5ee55408a2d820085d6db9a2a80199502331baaccd94c05336dcaa8cca811a2c065519b6eaf6ecdd5ca84e68828237572a1088da9da682ed1a08dd9a2c0516bd1232690ac11e301412d11b5395510ab141508dd9d5ee06b1dc816869931c04775b4cc0500877524023a2d9b3 (by decide +kernel)))))
    (s 174 (k 7 10 0x59521801c9178118290350191f528b480237660a6a43350196507011b7305aa741a43010ab0460aa9218023ea51690046ecc4b7d94561b962d0c8fab44a40119b335539aa021bad0018ad22e581e3119aa9d52433501e648b96078c4601b3553a2486eb40063981be32211926fb2c1f6b968be7a1a243b89012cdf87342336661b (by decide +kernel))
    (k 7 12 0x46d1e1a6ab334c85180a60a400624460a4006244601b31b55fea0640d6661424dda682ed119b37666aa72003921c0a08cd54e40002d0e08c0360e0e1efc96ad76f8f92cc22c10a649bc6d82900073769408c1480039bb4a04613b052000144649b7dae7b0a0fb5c308cd9b53c4c59524f21cc4745b (by decide +kernel))))))
    (s 189 (s 138 (k 5 7 0xa1b452c7e1d910d32cc9cd0d842f96038523a640634f023 (by decide +kernel))
    (s 147 (k 8 13 0x42d911e03ab9505196d39b2350234563b962d0d12ac8cfbf369408cd99aa9cd406b9220f0876aac50236e68b8c0ed2a3349cd91a811bb3c4d4c2021da6828c540188cfbf369408cc36bb66f7ca57f922aad9e4c053051530430171db5d4784775b4580a313478475db4580a2d7a0c11bb34c91e02834c850236a795d9bd1b6d826ab62b37b262205374c920e490eeb60a090c05e4475db4c91e01ab928cd2a046d4d16028b5e83046ecc4b63dbc604223c6008aeda2807da23bade2431218dbc48576db9c291c0408446d4d320721088e03b3c486379f221b735da0720ecd09933 (by decide +kernel))
    (k 8 12 0x3379347bd54aaacccdd62ac8c05305200043b3355390a480f1223c6dd27120c3d2721084cd54e2b40874901e268f08da9f6455cb040ec305a1e244751b355386df3c061b68e82c814c643043bcd0cdf2f808ebb75913b2dc64ccbec69c00ca6814021d644fb35fb8d380182e08637bc4832f240641b9de40e41d9a2885c80d97920320dcd1403b3b4db28ac900c17043a8da13ac89e523bf954a6540329a0500875913cac52b077250a80708f2e88637baed933 (by decide +kernel))))
    (k 8 14 0x63469f5ab5592999a64c05345e38e6cb15a0c31e244775bddbe7a2da936d87a4e42109f6452e5a28061c2a8a182d0e08ea3608e6cba4821cc4745b05352180a5be200280c46d4d94800650041b9d644f03780100c8328020dced375913ba80e148751bac89d11a01c290da9b29000ca008373048f0a0339bb423650041b9da6c1238099b19b684751b048f0b6403a9b19b6846d4c6f6ca00832f240641b9b28020cbc901906e769b650042a3684c999a4cfc2139876afe85c9bd034d81180e52078182ca24d46eb4714f0c1785918c86c4c36f023fad061e40309af58c5623450165a93 (by decide +kernel))))
    (s 138 (k 5 6 0x2bad1d010d76b0a10be580e140e34f023 (by decide +kernel))
    (k 8 13 0xcdfabda94cccf3646029829a90c17cf01e24478db05206a0310ece928ac3d2721084c1456810cd407536336d62a311b532ce241862a4772c16873b7808ea372aa376f9f400647de3ad008d60643a4821cf808ebb72b593211865aae32665f62a35b801c2ecd3a2d3028043659521c280d94e680e3243c6d82737c8074921b29cd01d24878db6e70a0729a04430606ecd94e680e32436539a03a490db9be44f0a03959390dd9d5ee56147f500194d02804399b8c66f684769b29a05008fcbc701d4d062f49e337b4236a793bf4c0b2e007ac9900118a78e0ad3028043aed933 (by decide +kernel)))))))))
    (s 72 (s 108 (s 141 (s 156 (s 66 (k 4 6 0x5e52a4b171a39545b0 (by decide +kernel))
    (s 150 (k 6 8 0x2969ac0c1480d639d0035cc8f1e288d7d5346a63c68986193ed1d55668d66d10e78e5661b (by decide +kernel))
    (s 54 (k 6 9 0x199d59181025c2564970c3cceac8c0812e12b24b0c9f729aaf816ab84ad8626abe9569b94d57c0914ad864eef6a2958130b7da73 (by decide +kernel))
    (k 8 13 0x446fb08a2200e40647b24cd756ab17bda84d8806aa365b2be36a2223d9266bab55228bdca5c716d62bb65b0f8c8992d5a24010bfdd9f72ab3756ab17b878b6b4e68cdf799a5660366ae360366ab368ae70e6cb832b30deac91268b058271a394c325f3913522482a80eff6e37ab558bda2c9d80138cf16d69cf55553bcde39bbccd5c6f5559ead1566d9244e039a38793ed7165661b06dce6d64e4535eae5496734134fb1bc2a69c649a2c92e18739848a6bd5ca92f139b4f86b0a9a71de72fa2d1ca6193ec06916ad1656c9c00226c910dc64ac330da254f7988be8981f5b26e969f0bcc80221b04e655b (by decide +kernel)))))
    (s 120 (s 126 (k 6 10 0x75b758427e1dd2072ae3379f655a607b1e38b752dcdab0703e4a0c8c49a2c54ab2488c48a344d2e7976d578b06c905d6c90256643 (by decide +kernel))
    (s 186 (k 8 15 0xaa9818e700812c1613235a254a6eb01d66978b0244ab18a464319a95c16078f3205e429c9746204b44c0c398c54ef6ad06a205f68922dd8fedfb47ac7d62a57ad3e00364e112c8c08860db19a95fd2a7f19aa9f40812f170e63bcec20422d9a68ff63eb94ad3e0031530350e8c8655b0740e70f0311699027a1401c95639b180c53604f32de92a2efc872d55ab21933 (by decide +kernel))
    (s 66 (k 6 8 0x551089421c95639b180c522799672b4dd356431c89390260b81d2d152853452ba50af458b8fd7ab8b06781b (by decide +kernel))
    (s 54 (k 7 13 0x5c9df4b588451556f552b01b35190a609a5b4575e1556f56832576fbb6ed063be89b6cd6ea0414e968862a2aada21ca0c95cfee9689b6d569ae3214c5315412babd80d9a75020a78d3fd88451556c5314612bb1d80da50a70d569ad19a15b41b4af036db4efa2c4d56e958010532573a5769b (by decide +kernel))
    (k 8 13 0x2940981260ea561a4aab68cd2574b4535190a7437088aeaab68cd5064aedf603669d408298cd12852180aada34192b9fd80d9a8c85319a400556c5342292babd80d9aa5600414d92b5f0ae88aab688df14612bb1ddb743b9df4589aad8cd3bd801053a5b0fb26eb06729c214f871a5769ba58483755a0dec365db45e3e940b68d36b4f548bc2e4852681695033bad19aa5f014a0da5781b (by decide +kernel))))))
    (s 66 (s 201 (k 7 12 0x14b8733e82511a250ac1500e1227b53910fd5aff57a19096e42dd0bde86505c0d5496c0560e8256a81f289e4a6fb01bd3e5bbccb7ca54acd92010bb58399775b441be5e54441919bc5ce959268b9c9285325e141b75c50aa0de50333af0370a083ed78b06e2b439e54e4184a670a675bb3 (by decide +kernel))
    (k 7 11 0x12a4a231c893910db69df940325aca25988489ee4658860372bd2632a81d603a8dccd4a328966072f912dc8cb10c9309b0547580eeb789b506729e2f28d2072075bb3649883928976929b6301a25c88684c94cfa09223b4c813d08725588f4458c0629b08427ae5ab7221fab5eb912c927472ca6f016f85ef43282e0781b (by decide +kernel)))
    (k 8 14 0xbcd862efad014ac88d70b5da0dec3e5df64ad32271b85d2b84aed374a0cb0c5df5a6ab84adc6e164581b39b048ae5977e52e12b5a11626d4d376b59bc2e528f12568b80421176d684589acd85896f32d497ca495cb822edea609699138d34d85836eeb68cd1d5e66b13add9de5f3359cd71e275dd6f15cf347581b72de664020ced76a4177ec36c95a74a95913270b96dd65582ba26bc541d6e333958e65be7505c5a13 (by decide +kernel)))))
    (s 177 (s 66 (k 6 10 0x4a55a735a6587819a9802f005209a1973b235b7789eb36ef32de8c87790e654811fa785ada65f755ad424a8bbf08075c255a35c870eb893bb5603 (by decide +kernel))
    (s 138 (k 7 13 0xd4bbd911cf23409a1c0eb38a97a11c6c0886fcc92c8c1385a0e1c3e2cbee86a305c0497043c52490e5f74a1c25f1f55df604d645a2953d7a319b8775b74f58ab9d2b95ca02927084c0759cbe12a24623 (by decide +kernel))
    (s 120 (s 174 (k 6 11 0x10b634dbe63c3c1c068910181552e828df2d435d848bc1e8f37aa735315bb352e7640c9f464319a34f5ea5df85968b9dbadbaa180eb223 (by decide +kernel))
    (s 126 (k 5 9 0x22e02583dcb65a0de54eb83ccba532dac097385eab32836640bab15200cf8b (by decide +kernel))
    (s 54 (k 7 10 0x1434bbf6ab4dd34b83bac94801117ab45859cd738df15ca83018d2b6dbd54a14c1365d2ec2b449dd70e1735d2b80683695e06f56c3177ed569ba705d785aa8a759172933a57a5bb6ed07cefa2253bd801053149873a5769b (by decide +kernel))
    (k 8 14 0x286977d92b4e95848baf564e05858ad3be688b450037c54a4c695da8ad3be8ac3e5db9551c7aadcedd865a60bd5d70816162b4efaccd645ca4ce95e96ef22b4efa0fd86cbbf79c4ff1eb4c17abac56d16174a4582900037c52324634aed374acaab6c365db64c6768d36b4d93858ad65a6019f50335dd74ae37aa6b22d11be2919231a5781b155386db221a6784e4c6034788ce0348bd1d6446297480e5406d051f8f1e1d9027475911a2e02efd29174b75a3249598c1b63352baa8288c4b14977d16443257a100375b4437d053e811e334c87285465dfd522d9375a3249598cab775b (by decide +kernel)))))
    (s 48 (k 8 15 0x3ad5a0295aadacd85a245d0d2efad014ac899385bb3c4d87d684589c2d14aed37893ab0fa295e64088bc296d8266f3a7199cac16ab1d4171684e86977d680a578445434bbeb43cb8c2c14ae948bc0dba445a5418cbbeb44648ce959e5c61689164a0a63105df5a0295a3858a9022c4b6335e842d7748298c4176c14ad570b152045836eeb6caf40a63ccc8a51add86d92b4d14af3204458270b96d96db59ac13adc6672b0596f9d4171684edf74aeb2ff10797aed4c74b61b8494ebc4d976c14ebc1712d3249d773df3b58171213b4a833a571922e10534dc359b0e6175db (by decide +kernel))
    (s 12 (k 7 13 0x36d63d11d587cd744bfc96af0c6aaf5dd679318b8d2b3ce5617090e11743414efbac06917ab85825c450298d2b51a1de89598a1664cb52841851cb6dc691faadb4ebbaf570b462814c695e06e96c3eea7575916136d3a7095da6cdb60bad11d586c6699e97cf44c25f6f5758cd97d85fae1c81162a4515635c9418d2baed88d56e8544ca15d2dc7cd2acccb4533b8ca51a13 (by decide +kernel))
    (k 8 14 0x8a0340267c0f13342315ca51bcd56f88842eb345b28565352b08cb45908a0f294781b1aed87d9569a32ff3175b2e16440e2e34aed37434bbeb4052bd522c1385bb3e5038855b221be60739106146034069d05304dd614d6097114612bc0dd2db7d738565bc4d56c1bbf088829d2e2e34aed37434bbeb4052bd522c9385bb336db2e02efad2c3e79318b8d2b5597f96d5063052bbacf385eab88c87322e5b7435d6eb97faabd72a5d8efb0fe2416982dd6633c984ae123917aa099188ebb6aa8bf4acd0a89942bd513c032c5768c38ca51a13 (by decide +kernel)))))))
    (s 153 (s 120 (s 159 (k 8 15 0xcb2b75852fba59a22deb54c68a56eb756b3eb4dd262eb8ce17599bc8bd57095e06f13ab5ec3037580dc2c8914aed36eb568cb5e8c5d7854b3445a21c4af9365dacfd06aad35d2853452bc0dd2d132d0a7894aed366dbc5560707aab564970e5ae640e70625ae4cbf88a7040e0b726a6481734d052053b7589781b2664b8b2fb4aa59a22de8456440d75ce14bed2a96688b7ac9d92aa8097da5113d08c0da93655507860e063910a3551a21a329baecba0c2ef9d209cb95e2c0806c9707541a96b3fd541a6bccda1329bc30f07255bc52a7ad3e0a3ac88c46f05cf1012d301c6713f6190b8d2122d29e8875db (by decide +kernel))
    (k 7 14 0x19902607495990260749599bccb0024a15d075e678819ded3afb4c009285741d76bb5c40cc3f629406036f001de746206f60ba0442c6569ad00d924327dea769801250ae83af33c40cc87684ef3347594db5c6aa3497cf5c5a93 (by decide +kernel)))
    (s 66 (k 6 8 0x7648f77997cd3600692856650382c960f136ef21b56887fc0ef5ccb6285b972b877ae8b77996e142cc84b (by decide +kernel))
    (s 138 (k 7 13 0xd53aace578b8c178b4683ec934d82dd6db599958c6d565fe21e928884b65b509568b0a32acf128c876abf7d6533c5a8d568b320a27dc29aa0e3a8c1780df09c551d0c86394165b2d226eef9c1c4a36ad1c394234dae725a180eeb62a47804a87a0a365a940310e5bacae70a5f6940b2711e2f5a27445cb6d11bd05053b2d22d1c3942315d14068869b5cf40073fb (by decide +kernel))
    (s 156 (s 186 (k 7 14 0x312a71c8a6a0d82b9e337ab44c0cb7ab95448953990071b082dd729cbc5da6a92c9282c329d1b7fd8632d19afadd65335856887324d16c914ed06d18cdc265b7201ae184164992cab7ab44496182c138d73c5259b6e72099ae4a8a1da71a2c3aed93ed18cf99672860b9239a659ca182e484b68c67ccb393ac17240db39a659ca182e4abb661b (by decide +kernel))
    (k 7 11 0x333200982265fda464604c2bb6db4163370996ef3218416e52403512a12f718ab0d73c5259b6d132fb24e9a3b5a323021561d76d937427b55e58416e42bd424ca51a1315d82c67d193996e16105b9492365f01b55b020652e34ad81b6e73352565d0638e8855875db052da65926837d745bb7482b4264fb (by decide +kernel)))
    (s 147 (s 132 (k 8 12 0x29baa95911a9161653614ac881385deeca6a5111270bb4deaa5e446b9585ce4889385e96ca6a5111270bb4dd46e952fd522e1c2cdb7aa75799a3ab7dea9d546dcb62b379d65710acde7595c56fb426537552bd522c170bd53ad53ac3dea9d6a9d67ef54eb0f751b72dbad5a52a57aa459270b36dd2e5716a9d65715eef54eb2b8adf684c9f6537552b2264e16099bceb54eb0f7aa757bb72d9278b54eb2b8af77aa7595c56fb42661b (by decide +kernel))
    (s 114 (k 8 11 0x4500088d47a9881a28010a1181dbecd48e209441801e20c0e726146230f64fba50e6a9d5bee943987b30d88da20abccd1d380cdea9d186c5703e4068aa3bccd1d380cdd2986ef762b81422a001dbed09a2c280c9607088d729584a34500088f1310305468a001818223a1a6147a5b4500088c9606a33362bb45004b0315118654619ba8d828894891000c56810d1444203856958a30cda2c3c7018a88e1d490d464fb65200054828cc375db (by decide +kernel))
    (k 8 12 0x6c329d57eb320aa201a749569b55fbd13161893f5a8dc6ab0cba20a426cbb901c4d21dac0e544097391061470b644701a3133423949081ce4418518aee86eaa97244b61418d46a881f65954e010b055ae86966923025b260aea064fba1b09174b75eae1689d4d25619b36d82b5ec35d3a70b353095d2b822e17ef11ae70e6ab45824415e26c364fba1b4a67badd385d2917aa7495866ebb751b (by decide +kernel))))
    (s 48 (k 8 16 0xeb5680a56446b85ea9d71213650531977d680a20c2568e168916cb70f898c4177d684a20c256450877acd85896dd3898c4177dd22169a2882531a56ab858a9022c1b689d7165213bade2f5c3b9a6c2b3a2840216659991840f16a396de25f335e25c789d60a5dfc291b96e132fd644b6aacc882f128544e5a2c8450794a3c4cd1d617438e375b852372dc4dac896d50e14178942a272f1c0aa631f60a97ab9423a0a39fdba4c5865a25115ac8e2c2e5b75db (by decide +kernel))
    (k 7 15 0x15b648116087bedd8653c2f274663eb6dacca3c1cd568b64a9e4614ae0c2b349d704ebda60658ad958653d294d20e30e629e3e831f5a674516c953c895c185713414e9ed3032ea368aaa85ab3ef14809a0e7999185c4a3a23cb86065cb6c1716194f4ac2fbf618cb5531abc3faf548fcad5718734cd160b8000573fb0514a0a5a190c422dde052006e5b (by decide +kernel))))))))
    (s 33 (s 201 (s 66 (k 7 13 0x4ae288f174639721232c434cf001ca78895c64b5bf0a66395c51192f9f476932c4345818d33c00739be50bec68905f44f4d16ef32de285daab39532ebb64a2705aaa25f88183e7058634438ce081c9e180e7f6cb093221b29801b96c183c1bdac9717393afd68b2b358a8c98c39bb3 (by decide +kernel))
    (s 120 (s 186 (k 8 12 0x3344b924300b90e1d78c95ce1431a67811c052da3de3c5e1642069a3190a66312df248e019469b2da0c1cf1a9385d0478501866e8ebc70b8008c699e1a08e031d1e3c78e046312dd2d1a23805c9d78d49cfec66aa896aa438501ae439e394b8e20231a644f1a42d96821c280d721cf1ca5c710118c4b739b4c89e9904f0c870a0385b215118d3a9b37dc7d54ebb2e880e7e38cc6702d7f5c0c75db (by decide +kernel))
    (k 7 12 0x1b4a14e692996a53d11085279902604a75a5664098129d69581b9c91326eb5ce16a4eaf74b434bb6b40705d635d32db405859125576d544f65127e0c14de0036492c8c0886eb5690b82eb450222f0a540a292b15b19baa95863239ae331495e06dd6ad2570f75e152c335916955dbccd975c48cf29581309cd9b6d120a2049aaf8d33c3410e72035273fb (by decide +kernel)))
    (s 138 (k 8 14 0x93478562d2e510c0091322069da6df249a2fe82aaf6f9faa20aaedaabde9444c93a719569b74dde497185a51155ed96bd084a22aed81ef92c08e991034c02edc4d6ee9f78d946baa82f0ec8860057d6eb0e78e736ebc7b223805db4f8f347bf1c2d9081a75dbbadf2bd03b9278a8b8c9111f02b365008596d32e125e2f09472db4ce813d55409395f1826812b8d810d101cfec1436f0b2218800e5b (by decide +kernel))
    (s 156 (s 150 (k 6 12 0x28696d327551b93fa4439aae551689b0f40ef8b97fa566ca010b35d145ba996ea54640971a8c5768df7d4e64887307eb24d164fb4406d66e17387386c285670ed65661b (by decide +kernel))
    (k 8 14 0x99be4a8b3321c771d406186099be4a8b3321c771d3081862bb89b199ca3305c9186f564a8acba94e31561eac9516381c60a06193ecdb6890dbc2cb410c57478e16c8076aadc28c89546634486de165a0872ba3c6990196d0a32506312da261745910c03ad15c7c3883c64970c0c75dbd592a2d5ca61daa8719b6d946bf87ca832c43004b6082831b28d75581e37cea546658869901925c3031d76c66b2c0f1a243010d8506336d93ed12e78cf996864b24b96496105a319f32ce57992e3305d76cc3775b (by decide +kernel)))
    (s 147 (s 114 (k 8 12 0x114040109930a365210b64035ce128c3362368810e64fba5b0fa51161186e148e9901c0151182a3852380110016985193ee95c070c3799b15b378303875793a0e13ef12099ace8c36ecd153203800a8c111e2413359d3b3450406213261472db4510080e7384a30cde2413359d6a9d38ccdd2d87d288b0a5b661bbddbe48e9901c01511c29851d0dfaa2c42b27da28800a0337aae0e8c3781b (by decide +kernel))
    (s 150 (k 8 14 0x212e5c1fad54407365d145d64cb7cb851d0d07807335d145fd13ecb6b9707eb448734c88d145993a9851866c1b0fa5116270b30dbcd89af4420e7f46ba28b9c996ca61460a640942001cd568517f44fb46efc2220eeab428bfa55726ea0911d761b0cd8361f052b22c4e1661bbdda2a1397bcfd6887335d145ce4cb4546ea740cb0f9268b7488301cfe89f649a3d54c3937498bbf0839fd5e438093aec3619ba1a94458461bb4dbe54587c1220e6096145fd02441dc66d160fd60a5f2f9c9de58e0911d761b0cd8361f452bcc8111789c2cc3787b (by decide +kernel))
    (k 6 9 0x15a1782d162342a8ad36eb5680a564449c2dd6ad128889385d5ed927569bd51af47998993014d93947569b75ab44a2224e1757b27dbb3 (by decide +kernel))))
    (k 7 14 0x95b21024cb03c64a2049e29ae82e60bc3b221ca89385900e1327852aec42e05198d96887a4633e74e50463453388c161b7488c4d977c1569b2a2a831a57990222c56d643851f161661b (by decide +kernel)))))))
    (s 189 (s 138 (k 8 14 0x469268b0ac7c091322069da6c14c957eba20aaedaafde49a2cc82aaf6abf79268b0a557260b54e2374620d7410d7203aedb24e9c655a6c17408209b4bb5d00eaf607b79aca34e569f0d10d33c006196db71bf5bace839e38523b907367881a69901aedadd4faf3a01c9f8ed36aae5c1440d37555eae68870a0344997e55e9ab0cbc75db5572e34e4cd0d10d3203d5b4e57e39cddd6de689e24551103c62ba2810d36e073d001cfef12aca23247efa2bcd82973926542cd5c00e5b69923c2891462172942006e5b (by decide +kernel))
    (s 156 (s 186 (k 7 12 0x112ea356588f127ab218e4bbf0b201a24cbef44556665e3443b99128564aa331c291e57478cd5c00f12146385238d3c0298c1700396dc2d911d55078cc680d1783031d76d33c08e6ba3c6880c14c66db27da21c46b360372b0da0159c3c42b214e2504e365c195836f564714a64ee32593e575db30dca65397d16e1161933 (by decide +kernel))
    (k 8 14 0x5e5d66be2715906fb595a2453507cb6d068cdc660b72f592f15c90d4196ebb77b514af69191810aa8619b6e73352473669c7448be0c30c66d8653b8d561968fd7440a15a13d4a295ed2323021530c336d93ee128fd61c35d145e2788cb6499600ac99eac9514e5c60a061eac94668b4500e305030c9f623689132e52158a5cea314d8653a265aafd7440a1593ed92a971e5186d09aa82237cae4cb64324b8019339fdc25cbeafd6887355a2cc996b56851e2446ab3650085aad16ea65e6581064200a315da2eae31beda8f32c0cbfa44399ae8a2c9f68be5cf4559b0e43b595a29774200accc372db (by decide +kernel)))
    (s 147 (s 114 (k 6 12 0x85b223c280f181822315ea1228e123c010027384a3058486200576d140400446a3037799a3a7084c336cba990430109051986d1614078c0c111933 (by decide +kernel))
    (k 8 13 0x46855108da20a427793ab0ffd1ae8a2c2abb60b8bd32eb244840039aad0a2feb12b91dcf4a2c9794a886acd9402172ba04196693270a315dc28a0109c9ae4ebeb89a0108399ae8a2e5708cbccb1dc5030a30cd80d455670a166489851986e5b6eb5680a56446b85d0d4a22c296dea9d6571213866fe23aca0e1b6e86ad014af088a86a5111270b96dbad5a0299d2ba522c93859b6f54eb2b89098aedd6ad014ac899385d0da54ac8b0a5b74b95c484cc3729e3c569d60372b01a741cc99bb3 (by decide +kernel)))
    (s 174 (s 66 (k 6 11 0x22692905663903a178d0d145f28e70615997ae2d8d0af1a2de9ae4cb70f12176aace94cbbadfaf1e083028759644995821cdd9b2be4871360806e5b (by decide +kernel))
    (k 8 13 0x16a0f26fb665de4eac36abf59ae8a2c10ad337df538361afb19789de534838c398ada3d4582d53c865b830af17eba8d8cd05e3972c8861b4068932fbd15865e39cdf7ccf65b61ba9b2fa8f0730a31dd6d1758480beda8efba65e2a1000e649a2f17eb96ddf754f799a32e32670e74408560bf5bb3d4c171586a5822edad194ce95913270b19aaae5c6825c2d96821c29700771d0e2a9d683c64ab7b0052198eeb70c361b2efad128899385cb6f521de3335e275b8acc8dcb661b (by decide +kernel)))
    (k 6 9 0x89d0e4280dd36d06dc1d55eef2845b7eb71ae7e1516c932c1683724f571982ba8dc2557eb32441b8578f15173fb (by decide +kernel))))))
    (s 120 (s 186 (k 8 12 0x1e6b28d385d0434c973800d12b563182ba81f8f556f01e0321598d946bf2486ca5decb800fd4c619b0b981f8d946b8cd12f92430dbc007ea632513ec40f1836c66aa8972be3c5603443c50a31daf65fee4a7d478064cf92474c881a61b7800d1362078d49da6c6686de165a0866ba3c7535c93798de6d3ea3c03651aef36e7096aa430db65c006b90e78e72f36b74d66306dce64a89c3026739b (by decide +kernel))
    (k 8 14 0xd0a4d2532d4a7a2210a4d96a53d11080511a0c14de0032084eaf708125308514ac09861ef13a5df5a12dd71922f0994c25799b468b1428eb6169b15b19ba9965f11189af55c25781bbca54938a261794a927144c30f6ca89f103751a21cae002e003b4db2a27c40c52c3a8860bd2500f0364cd124a24e57c6f35470d0438cf001a241449caf8dd7c10d95e80787b65a4494f40a2069e06d49dcf5c827f8121864b821867956990e00379a27f81218c5a0f957021e5f7040e003c3da22b4eba0cdb6ab4d799b4273fb (by decide +kernel)))
    (s 138 (s 186 (k 6 9 0xf359469a6786821a67800c33631ba81f8de6b28d375ea2186de0030c92897617303f1da6de6a6440d3d51a21c280cb69978e5b6f359469827410d32030caa91c4bb103c739b (by decide +kernel))
    (k 8 14 0x8d24d16148fde49a2cc82ad36f955fac93458555ed19aa0c0a6a431002af7ea0dc3874e2d36e5b51a1de89570eacd9402165b4cbbcea100518cd04b5682189157c68ab5c0062bb19b0a431278c480c9f6e91179d018322c230d8cd127835e043a1b740351a1dc9345aae1d59a116d32ef3a84014619b65c0458461bc3de34ffc4d12b0cbc7d48b0ed372db19ae413c17409395f18ad0e1a08779d5a21c0078a2435e0432501bcd13c492be3c5604395c004030cd82df00a25a2434da0330daa88c560438c80c99e1eee7aaae4c4f8553893f099d1c08719f5c180f0373fb (by decide +kernel)))
    (s 156 (s 186 (k 8 14 0x19a2439d0430dbc2c806191281e32da64a0c6890dbc2cb410e57478cd5c00e26ab0c9418c4b7ab19a2f5729868a01c66db19a1b78596821864c61b7800c06ab0cbc72db651af0a4395d1e331a0319b47a5f12fd66319b0a43006be311aa0c72db651afe21486880d16c28319b6c9f68d660e22c85660372b74b9ee3e8d66c160959a21ce26c1396560db30dca65397d16e1161933 (by decide +kernel))
    (s 150 (k 8 13 0x10972e0fd61c55a2cc8968851a2ab0c943970e7d4edcaa2ea370972e0fd61c35d1459932d6ad0a3abda8d0ee8ae5fe959e285cedcaa2dd4cb552a3205ae351a8d0ef8b97fa566ca010b55a2dd4cbc49519027438d4757b440f59fa7dd41368bc64961da6c576f94439a3f59268bbeea9cc9145cafeb44399ae551787bbeea9cc838aa63eb35d145d5ee9681faa146b09b45e324b0ed364fba1ae446b368873876b2b86c2856603617159b0590acde6d165799901ceaf6e3715598732ad3661b (by decide +kernel))
    (k 8 13 0x94cd515ed4a7182a761eadeda1a95b8c468530dd68b27d82d06eeb35f13a5c779dacad09a229a83e8c66e126525fabd1586505b922dde65b267794a92708b0d3345ead17acd38d86ac9512280718ab0eaf739a270c2d36498584d60ae3c0deac9512280718281864fb7571444ccdb6234b6997441489851c2689132f57a869461557b64b8ca64b8caabd986ef394e38af3c44b95b8c3d88da2320aabd9334273fb (by decide +kernel))))
    (s 147 (s 168 (k 7 13 0x50d20ea1000e6ab428b0787d7889424864b0305a0b4c6a336da28084470011228dcb6ca00d4c10c15192a881d975ce97ce4c5d649c2c8b127561b96da28004478c0c57a848a372d8aed7384441de72497062ebc2227264a67fadd48a8bc49d586d73208e02737584a372d866cb6f1ec88e9901a2747899023f5423281933 (by decide +kernel))
    (k 8 14 0x2148f0a03c488e002a3852380110011228c9f68cd070c372a40002d51ca9000a03368986ef274e099a1384b97a531f5e2841cd9745168b00cb34993851aaa139707eb20e80420e69911a28b95c232c32aa25ae559ad14619b7ca8b0fc287335d145aa98fac9f6f37eab21cd568b323570614661b96da2a1397a531f582441ccd745172b8465d9f5282146090ee3368b07eb01ac313aec364fb24d1e0fd6e3598e4c3909d586cc3787b11aab45854291d32035cc0c54460f01228dcb781b (by decide +kernel)))
    (k 5 8 0x113a79a8796dfae941945b24cb34d89015d46e13f4648837a58cc14c2bc44595173fb (by decide +kernel))))))))
    (s 201 (s 132 (k 8 13 0x1d6ad128899385d0d2efad128881385de668e9cb757b06c3177d68944409c2e5b60b618ce20bbeb46499d2b2264e16088c05df657ca831a56b4d522fd68656164fbaedbad5a0295e152916eb5680a564409c2ef76eb568944449c2ed37434bbeb44a2204e1757ba1b4a95911ae56172dbc4e977d68ca2a634af54e88b24e1789d2efad014ae948b24e177bbc4e50215cebb4dd2e262efad128889385d5ecdb7799a3a9c914de757bb15b37830387557b72db13060f06f6a1ce5395dac97164bca40c675933 (by decide +kernel))
    (s 114 (k 8 13 0x510b932fa11942745190e33201bac060b379d380e0361f4aa522f0a5b6736883bda66b3ac4b8eb323aed986e16c88f0133c146b9c00310a4d1400303109930a38523c280f122305b2442072a614799b05002149ae6411d3203100a55d6128d32474c80d7262060a8c4666e5540800a4edf7091c101884c9851a648e0c0c11182a3ccda2a8002149deedf24785018303d511d0d4a252175e128f036c4e12644711eb654a6301933 (by decide +kernel))
    (s 150 (k 8 13 0x8491c47de093bc95c7e7066b0e74b45c2a026fbd2c28d1f3972c8cb6530cb61b2efad19295e64088b04e16ca611b0d977d6895990222c1385d76cc378d3fd161f52acd6a35581de88c9478d49a28045b18bd30e78b8b9365fad59aa91c02166ba28b44cb4581cd106351ce6d94c587dd220c25789097fa516d5063bac9385d6701022d15e81dc46b9159b2a16cba28bac9973910614757b457a07704fd39159cad8a2f11085d64cb9c8830a3bdde24eac3f09100a634ad96a518bac9385915a6d468774572eacd9402166ba28b44cb7530a39cdb13 (by decide +kernel))
    (s 159 (s 138 (k 5 7 0x28ce12e0afdc4778d32204be4f8d3d01a21ca8160e003 (by decide +kernel))
    (s 66 (k 6 8 0x16512dd7c0d10f9347c664a0182ca25e28d10c06b801ce6d138a3443257c90cc78a62cb800eeb7334c0225925c00d12e4658875db (by decide +kernel))
    (s 174 (k 7 11 0x19e89705f1a644097390186db2d1c087895f4101648b066311e8cef3b28934c8812c12e285910cd5c00c46854a996a0c64fb0596d6c318cbb60a675a60a57990222d154fea83e2c2cc360a3384b82f8d32204b955180c6aa61d56fe190e3345250b8c0739b (by decide +kernel))
    (k 8 12 0x2f9d944ba1aa52500873901eaa518c146709705f1a6440966a8046821ce4070cde9463c0d82bf7122cc94021ce4064a63e4850120dd78535d2b84af0366db05f389025e8869965e180c96166f0a2ad018c17ce241b6cb47021ce4072bc008b38331896c17ce24097a21e2f001a2fd70255acc655bbad828ce12e0be34c8812c95418c14cf37eaf1756c3c0d10e33c524e0070ba08feba3c70b654329c00f548b29c30318ae8f39ae8e0432520a0c729700312dc2e823fae8f19ae53801e24302831836eeb60c9e6fd571d162984ac1c3b0cdb739b (by decide +kernel)))))
    (s 156 (k 6 9 0x25a9912c53c7b2d0437488b3f800d556fd492ad771bc745d679a3f873250bcc9066b9587b051f8cd681fc525eb0cd6e3259bd8663 (by decide +kernel))
    (s 174 (k 7 12 0x1130b64292e6438501d65e88b008f1d2d5bf832fd6630581e7127cf9cb9c2c886334062b65ff4fa8f32fd66327dce70f4ce87af54476aac22dd4e8bbec94ac88c661b44f266a9f0d10cd4e6a0c8ed5809223f1badba4a01a93c51289a84ac32219ab801baab70a3231933 (by decide +kernel))
    (k 7 12 0xe4cd53e1a23890e6c40ac8851f8d3339e180d33a3942b55a3c10ade9a2dde65b450085e3ca15ab3ac996891490e1406493a71e39cb9c286344ba8d10e1406499cb8e7275f8e72e70a18cab689e490e14074354a4a9607e39cb9c286306da2714688699e003c5cf5342998c99a7344baaaf564385018cd662347ba7de352769b (by decide +kernel))))))))
    (s 156 (k 8 14 0x4e6681345d8d312771da609875930224bd5a2bda94e3155121866db9cc938472a8b45864cc16ca419bacd7c57b448f4e3b54592f2b4268e555605aca43bed997c7229893ab5bb12196e8368ab7a0d19b24837900505dabac8dcb01a1525d76d16efafe807a073afe80fac5c9ab3c78690d0b55a2cb6c1711960b785902dd1b298d472db05be1944b95c3a8318e55b99211ae832df246946432499e832dd0e301cfed1229e3e8b2219aba7038c06190c929d3b8d9268f56055d609ca0e65b4c907e38cb80ee8b032d160a3750acc775b (by decide +kernel))
    (s 138 (k 7 11 0x19a252b4f868868d001aaa9f63c70a477226440d3a5a031523b2e0ec2e607e3b4d8cd12e4cd53e1a21a340064af92196606cb63f1d76cd48f0016a8e73800621cb7434bbeab75cbfdb6b84ad55eba5c50e645c22396d82df02ba280d10c1456cb102592495c740073fb (by decide +kernel))
    (s 147 (k 6 11 0xafe807a07704fd2ab93566ab428bc442168b00cb4c8863b8a0ca6351aaeac811c2adcc90887a97cc168bc5c0dd4c28dd9c278f644745818a88f92805224d46e5b (by decide +kernel))
    (s 66 (k 8 13 0x46997f132fbd28be5f3b05678a16644b4c000aef274e21264471002a3709322388a501da6dcb739e3f28e866b24c60cc106f956b25c5aa9d751b2db201b8738ad72b3aabdbb379aadf1b0ce442dc6b9f854596d06fc465f2595d4c60cc2bbcd067075797189d751b46f275da6dcb70984ab3eba532ef215e345cfef0378e2f4c3ba2d8f3b0566ea010bc6868a2cc8d322c056ea474407ea6389aac3223c065b1f8eeb66ac01bdac9717790a1d60b72b8c99c39bb37c91c42e6400dcb75db (by decide +kernel))
    (k 8 13 0x852e3ad9647352ee0301a6415f5e3f55024f164a8c29d4cb3182f1cb8eb6591c36f0b20188da20a32f1d0d0cb032fb6cbea3c1cc28c775b8491fefafe8335800e74b458201478a65cb6f1449a9e290433501be429418dd9d0d5a4a52b22c2a1a5df5a25110270babdd2e5712139c914de74e0394a39fe49a6d5959b037799a3a7660a77b8426e5b11b44c932d4217c4c804eb7161b47892bcc81116c9c2e5b7ab940e03ae53c5b2a5f8523448a78f65a0868d00192da48702c78c32c1f2a08663badb298b0c5df5a3252b2204e172dbc4c666bc4eb715991b96ebb661b (by decide +kernel)))))))))))
    (s 141 (s 66 (k 6 8 0x9913fe6e1e3360ced5c0eb380468942f4e11940e12ac56afe22c603a51be26a0f970e80c643 (by decide +kernel))
    (s 120 (k 5 8 0x16b22541404352d80e6544b06890dcbc6f3ad4e0814743e5c50623 (by decide +kernel))
    (k 8 14 0x4d45e1a2b8aad158b0234a841da5808b19aa9c5468860026d8402312d828a90dcf8561a95009b61008edf64a2ae5a90e7030e872a01190ed96042814602146f31895fa48321ccdc513a536512c54c602146f31e932ca10643b7dca82d30a305a2335018a6c81506ea632190ec55174b66266e7331cb521cb0e872a011a33aeda247382063973e828e1401dc49c0466a0314c4d5083b498c864b211e0048216e762b453c3666e5a922e061a2a7a1b64abd84023a5d8e7041c566849c0460055cf1141462a6793b81564d90ebb661b (by decide +kernel))))
    (s 153 (k 7 12 0x10d961c0867c5a67e533b564a35c0f76a031876a73c55874146b354faa47a77e1a1c178f83549c635b0da5ff84bc15eb0597dd0c86799ca125f057ca63aee987d4879953193396dce4bb81196c252b30a3a180c976f2286af2a639d495e659062c72338029c86922a80263905626004b41d2d8057b5f8210199deac623 (by decide +kernel))
    (s 165 (k 8 12 0x12810cf0b876a819282d6a1ae17c20f970e378a5a84f12fe106c3a0a30535ab3547c343a2d724eed4b353ba8e3e0cc7893a0573d49c6eaa7e18d6534090266d3e2e7397af1a2a74bf8739e38118e8643f4f2c0d164610363aaf95125db3a5a99a241bb808b55f0e331962e1a0f52ee63858d99c25017797f84dbbc26d5f85a84acc50c06f9200b68296695045dc36e68654c14d2c5c4ba2a9fc6f5a2e031a0db33b41419f26837699ac29dadac8f6839e2987aec623 (by decide +kernel))
    (s 33 (s 201 (s 66 (k 5 7 0x254132c2c0236546cbacf0c06891dc9dc8fa2485992e4cb643 (by decide +kernel))
    (s 138 (k 5 7 0x4a8a44ba8cd4bb8a7876443010a75d158bb1aa9dd0623 (by decide +kernel))
    (k 8 15 0x25415186de062c886015361b2a1062311bd489020a74a2b35c2980e6ccd53b9622a60d8c0976d1e41bb30469039e8aa5b0955143e540236a78982cd97ca544023a2dbe4831e0d8f120e3022da44508396dca8a5039f41461b7859264c64301ca0a0c13c311d76cc37886de1644304c0f5361028f52c560d2248311e241c3e483160d8df691c0b658551a0c33709e3d911e00ab1e828f52c560d224831193ed1605a6828e1612a760d2248311986d8982091d4b4580a2860a418699318720e5a2b1f6a67b1acd008311a73 (by decide +kernel))))
    (s 189 (k 8 16 0x22a2646e194cf63c58b7da4702d9416f02e28d078a64878c0cd4ebd840a354d8402315d8373998e7a922b0d96d0f12232c829072d1586cb6870a23abd8a5039e8aa5b0955143c4f011b537c9063c1b1e241c6040a8396da2e3031573e828c1b395100af0c46c4e5455cfa0a3c530233501c2b27e4067c38c875db30d82d5386de1644354d84023351003148975386d14f0ec8866a03c469e04607b0515a04335018cdf1c0462bb05352180d5e02330da9395c525323188cd360dfe3bd0bc88ac82f94a8cb603e1b77997cd50b3221933 (by decide +kernel))
    (k 8 14 0x4ada6828cd414c6430041d8bf84d401cf808f120e072418b06c6fb48e05b2c2a8d078a67810c55478b03d4b158402315de30a43c6060b547a962b069124188c9f64a57d813c244e0380089e828f1275f164dc821986d89cad64c847093221fa9115907f29bef94a8cb60395ace03211aa409c20b003c50f3221e06d33c00e99e04309a82c08e524206c4c9982c290fd49bd001aa62f7a11928d7f0400596a4fd26780396141461b7859264c6436c980599b2d2ef4301c29d74562c1b1acd008311a73 (by decide +kernel))))
    (s 201 (s 138 (k 5 7 0x18a87a0a735152e66a35c3b221c2d9137a003c78e75f162ec02a710623 (by decide +kernel))
    (k 8 15 0x4b5944b25106365019af9cc172c817864385b22380c4c40f528941a8f95008c4b623633d5ca4566b667537aa4829ee4abb103630231acc41bb3850520e5a93005a1f2a011b534500ea632cd97ca544023a2d8e4c8831f2933d8c0915c60ab43401072db060ea0d4b9c2c814c64301ca54c507c0475db30d83c2545486a58ab0d17ce60b9c2860e1e1704372d538a67b1a011a730db64ab4ce9dd0b86479c911881a3631506a334d5e55cd2c5836319a578920c46c4c94cf077ce011aa40f7080d3b9b1f0c06b9459368916df299c7769dd7265b423221933 (by decide +kernel)))
    (k 8 16 0x39347f94c2a09ad99f26482984dc2ed6e7a8cd9cd4a059ad99c65075781b2ca2b0df6b378cce588426a906c60481d9a6615c012072d154b4561de65f50f13c04751b0520e7a93005a1c288da9a2b1e0d8e120e34502db2a1072db060e2ae7d05180c4cd7011ea64065a88993619f0e321d76c18383e046017265f42322183077c90df6b139c16f0d000c26a0e023c0d830707c08c5406b932fa11910ebb64cf105b250354d8402346c42a0d46b932fa104d32f95d78e27a0d46436266a471491f8e2a37893518afad92665b6cc2674006337c63c311a93 (by decide +kernel))))))))
    (s 141 (s 77 (k 7 12 0x39750bcaace03b527faad6e6d58384127fe0e0f5ce13736ac5b550792b73256ac2b16df0d716a4ff6ac1d15661706eb630ac776cb8b4078b698227dd560e52240be2b0ed5bd334c20342f940ecb158d0d56ee60b31e0ccb (by decide +kernel))
    (k 8 12 0xd237d0a87c62599c94ab47ea95d0a6685f631cda7062588c723bd7a28d91aa477f75b5096894ae43d82e169d225283cda9cb42dd40ba249713efd317ba5e21bcc0eec47e6b40b8de62af7334476384d8b4da9d7a2d3c4d5bf365850b4a65580cd6c36387cfca040192a534f8532f82d8bdbb4df70c77625e0753885cb6f0c098d775badba1591a64687764a05ccb7d914d9ea809ab372dd4bf07f6d23bb4ef69566032ac6fa5f8021643 (by decide +kernel)))
    (s 153 (k 8 15 0x5ad9c0be0339ade386decab7e18d64a05fd25ce12ec1ae1d0d930a83b2c87eb4119cd092ab8e9a6b1a13d1be585f6990878d74b70e27a150cb9866142e13ead5957c301fa496ef90b5a16255e8ff3e3f2c305cf01994a55b991e50b9188c95a955e945f0d71a156e0d16efc216daa8eed3314631746b9c2c70416d42db551dde38392d5bd3b1da662894c78f8d1ae709bb8b6d547764ae424d4f4ea360e89fda73556bc52234aba498b1e2b9ef5ed5b82dbc180c2bacca40f231cf1685e217e34b8331d2c1edcd199703 (by decide +kernel))
    (s 177 (k 8 15 0x94ab4e6be7304a67aafd237d02e709ad5a91e37668d36a1daacb21c24944b25b058009a651409aae1c4bbadf38713c96d2d2ed05a172335a05d183eab1bd36f963fdd6e7615977b1f285fead7f0c32d573fb2f41560355addda98eeb63050bd2c97f95e6e5e17e6123dd79996d6eaf5c2fb5dcc96acd1265be48020342e462325a0d40e1f92c0070ea8720b4460d4b06c6c9c225bbf09b9e205c50592b562db17ed6feb38e0f8639c3a97607764b0792b9624aad5bd34e6990491c050d170b4745c207068e4342ed5b867d14b87a199703 (by decide +kernel))
    (s 33 (s 201 (s 132 (k 5 9 0x109aca572ae1c189f45a4a908870d885d05580c921798d0bd9439bd342a499703 (by decide +kernel))
    (s 114 (k 4 7 0x6de1644735818a88d94cff9fbf876403 (by decide +kernel))
    (s 159 (k 6 9 0x156b217b0322da64852311c288d1870221b2e88cd07816084f0c06c37182d86856ab444a158eef176680de9a662a81978a1703 (by decide +kernel))
    (s 186 (k 8 15 0xca35d33a04b6565b877ae6503f196df38d42586644384298666c1966385fbe8f53e7200cc6b929f01c698517242bc51a11a03a5a2f1439c3d4802b7a6834cb6cb0a0342c960a4f636a930332da9e28c9566fd402f34485f88d2168ab3919ad0a24d17d5b268a93259960372f70c39cdaa98db01592f9cd3001b18572a028b7a68b60cb7f913c280d0bcc9a7f14048d1400861ab3358ae5da319975db (by decide +kernel))
    (k 7 13 0x4c8968106901fadc6f5bacea06992388d04bc006b93a81b240ec3ea968b4205a802b326a6992388d00172750352757b84c4d567d6296145ca9561580ae54cbb4dc2694c7d6eb45fe6c600af976a01975db (by decide +kernel))))))
    (s 213 (s 114 (k 7 13 0xf92388a5beb47b7200de6a1f44658c00ae86b910fa20a32badb537c91c47ad11900e7f6f37ea88132d96980385751b852380114b03852380c44688540f1b72a40021385b22380802216c88e0200223c6da2885c80d09deedf247010a02074a23c0dc2982380250023a8db1385b22388f5b201a93 (by decide +kernel))
    (s 186 (k 8 13 0xca35d96cb4096a34ca0fe37cf9fa9810e168ff4f955c980de6b28d37521a67800c32256112f5cca07e3abda8d32cca010b326a6034b3a243b8cb056ca03406859af2ed18ccba57221ff579a2c965fe4420c056099751bc0d8cd5512e732fb0f07f1f2580d10e7367d85a3db925f603e5f38518c66892ac1fc6cb65c3410f1428c66365f1700757b19aaa2592c1fc78ac068878a14630daeb588aa5f603a8daa8820b901b2e2947e084a0663406f4ccb06d03a16e373341b32da9a73651aecb65a04b35d107f19ae579cd7ab1a6043c50a6063b5ecbff94bbb9365b2f1c29f653603f74ccbedc51ec0739b (by decide +kernel))
    (s 168 (k 7 11 0xc43274e442e26ab3eb14f2406c28b6da083332d9681f43a8f7a5929188d369d466318560369f01df249a2fc68a006b24f568d97c1815dc75f2832ca518d8739b34e9e15f3a3b221c2d900e964a958623c4bd7c42bc50b3281b1325f3c1fd473e3d1d64470f5192a86da1f8d80d10e124a04bae440851dccdc36c9620abf52ef6301a73 (by decide +kernel))
    (s 159 (s 120 (k 7 12 0x658cd501007192192856881e2c1d57810d940a000d49b241ba54951381561ce6d13ca0380c97043426abc08e20a6816001b243875034c91f400104a15a206a4ef2953992e89c0ab0e736ca42d203f5d10342787b655513fc40f1580d10d7320aac42c0c0769b6579a27f881e2b01a21ce5e997818c0781b (by decide +kernel))
    (k 7 12 0x3e6409d4689fe2065b508c887695bd08a836d8dd6840c06aa27f883924478ac0878a049b4440c06aa2315810ed2558b837502f960603bdde289d13e2078ac086f9c5c1f2817000757b95d18a23c560435cc2e0c08d60603c6da93c50a12acfaf11165459a9832d9794a806a37c008185781b (by decide +kernel)))
    (k 7 11 0x212641509fa75a2d56f5300ae54cb84bad16cbe52f82b3252769b84bad164a15992a92487ca540346062b7d58033554ad92cb95f578db55beabccc9875293a571c48b82eb6a69ceaf69912d06901d288d728a75c0e12e5fe9568b320a11b2b458519293a1b0932726abf5aac0a2c10af1b74b479905353bddb13 (by decide +kernel))))))
    (k 7 11 0x420b7c40ec6a2e580d13f7996d15cac634711643bb5cd8e581bd3a2c32ca5586d038223b198d4da071163818564a2734fa977116301f66ef0cb965443566a93cad4148f693315a317461e870332cd48feb40c4365c3c301e2f93188d0b (by decide +kernel))))
    (s 189 (s 9 (k 7 11 0x6a24abfd237d02e65b7876447e5c5e52e604c72f5d015f65867d4abe180d12b48455a325a67f52bdf9c319be561b04559a6df3b588ed5a9b9ca3bb0bc37b47f4552ea90b1cb7394cf058919703 (by decide +kernel))
    (s 132 (k 6 11 0x2d3215ba171ec88e1942f5b1f2a148d325580e1d1f295628588c10bc10e6f5ce69d326e376a1cea6f9665a298d01a1703 (by decide +kernel))
    (s 114 (k 5 9 0xa6ef32fa11911c36950323f5b3977e1657580d8685f42c80fea6463818223 (by decide +kernel))
    (s 168 (k 8 13 0x8a03ef32fb2d926447280ccb72af4e8b0cb8d01e2c3566ea8af40342c16065b295f888b1e24a6381856f355bd7f62f63f5b910bb4b24ea0745b6d7506665a6d10601b927ab4633615e06f10e328032fcabd3a2e1869f56601da586acdd6b6907a01a169b6898196aa2136d13860030ae7378caf9d101bd70e68b2771a03c5cbb0d59e3756146c0e8b75457a01a166b2a6332cd207d1088d8681e5263818575db (by decide +kernel))
    (s 186 (k 8 13 0x267942b01aca602b7a68bb4e560cb7ea880d59a28042e958197ebeaf4d14cb68a010b353065b5375238932f1c072a17f8e54cf0a31cfedd48f0d3fdcec006cb875c90ec3e607e352789b4d84c8eef183bd3a2d103b0566881f11ad82160cac29564a20c58c06159a9832e736996391d1605de163f0e9222cb01e24c828c70dd61e189aacbac865981e300458fc75db (by decide +kernel))
    (k 8 11 0x4271c50b567d72904eb15ac332ed3028b04c6f001856f98399df2842596d423221aae5ecb4c74215876b277180e7368947cec08649609b7038e800d49c271fae9581972b45b2812005789c605178a166b2a6332fd3002b6a689c560432502800352789c582b3c50bc5a2c16065b2e204e005739be4877c560acf142f181459aca98ccb99a2702400af1b793b (by decide +kernel)))))))
    (s 132 (k 6 7 0x39508484e4b22c26528997e65580cb6b9e546ba10b21e24c6d80adebde6e3e1cb5b0da5e59968503 (by decide +kernel))
    (k 8 14 0x1d7a88f0a03e551a6503f1a24521b5864315b3cd3c301d2d94f56c04685663255c90d96c6a36d4cb81f8ed36ebca031aa2e485609a6c4001bd34532da2b280d0bb593d8da07efb3d420665b53448a516190c56868f1f27c053031ca88d183d86ab4165f001ce6e16c05f8b8d178880218d28fc0c2b7a71923b96d5832da2b280d0bc610ad9586acdd6568715298398ccbaed82df03dd34d878398d944b07af05860e8f18d10d32eb2711e899ab485c301cfed7265f4232239a78e03c7d4c8c70325400046e5b (by decide +kernel)))))))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H2 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H2 :=
  Colour216.excluded
