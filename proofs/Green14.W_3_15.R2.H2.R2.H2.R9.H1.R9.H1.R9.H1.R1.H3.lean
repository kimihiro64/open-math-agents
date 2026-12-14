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

def initR : Nat := 0x100000000200000000000000000
def initB : Nat := 0x8208228248208208000000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0x1c2793b6b2ab9c339925ad37af782326967eaca7316029b0393fa5902c2ba942a0404e485a542f28843daa3538a49870329d95a1a33e8a649ea62e4c41344d9a3b434a92444758509788917c94499b5c865e568c3a4f5362807459466e7a5589658f7d6a8e83616d7776525f855b6b73827f7967 0x38aa5a90423495a3a648962e4c98844ea13e9a7c7064a4438a589d5e3b9e4d9788413244943a47914a4f92564650499b5c596a808c8e535586617462526e658f6d767d897a5f825b8583777f6b797367 4 g 216 216 height code st = true) : Impossible st :=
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
    (h135 : c 135 = false)
    (h69 : c 69 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 69 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl
    · exact h104
    · exact h69
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 81 ∨ i.val = 75 ∨ i.val = 135 := by decide +kernel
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
    · exact h81
    · exact h75
    · exact h135

-- 145135 leaves in 1375 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 141 (s 108 (s 115 (s 97 (s 84 (k 7 11 0x40de3a2548866b701ad5a528009da5a6e7c3ecaf7fbd49cb63359539871dbc00b2dd8f341b9754892cdd4973c4dddcb743d5ae5d1dfd175cbf5bb02d152821bc79830e78b4e70deb9e3f17e5ee4e819c8df249ba66ea523b56566e0733d97ed9548cff6ba5f66b7f81698737ca6dc175c331b2ccfcc3a1c2bdf96c3 (by decide +kernel))
    (s 85 (k 6 9 0x1491e7cd5ae1c02f130f8f1e350d9695e9b72b36e636497fc46d0fe6ce7c78f1b2b667a9a1a9a08a07b99dc672f2bde4d1e64da1d247bc167fbf2edfa83cfe52ff98f26cdeb4234ff61cd129de8783 (by decide +kernel))
    (s 88 (k 7 10 0x680d35a4fba5d96df3f8ee5a970b0dae58eb6e74983de9e7b9619a0982d998f301ae5f03d846776b1187e5ea4dbea6074b9168f366673b6591bf4e5be52df8f321a94e03755819b0c9aacd06d5ad8739b (by decide +kernel))
    (k 8 13 0x5a99723c3699ed212ed44fe51e72772da77dc9be60cb6123ddefd96e09cddef6eb15b0765a45966e2cc79358e4972f924c78bd618eec56f149cf6dd75bb24c4d3fde4d3ffc170b93c1873e561c7e8dc694e7eb5946c77661d83d08c928d9beaddc6508c928d9be66795ea506a5739781ee6770cff502d64457b8746a3079c2f1b3fdf97cb496b738f91c0d2dfc0d78ce4cabba066359a7c5d02df061dbaf1220600ed79e3034e749d6bd49160c82ff33791031c9c0d93cdf499045d0e4b (by decide +kernel)))))
    (s 85 (s 107 (k 7 10 0xc9b7b6effbc8643d2bda39fe91ef33f8bf76b5596586dcae466939fea4aa6760350ea307b91a9fc43766bb54e4b5fbb930e8347a6f9795c0d10244098260f448359bc565f2d1e65624e1d0538e712d93a0f2f970743 (by decide +kernel))
    (s 72 (k 6 9 0xd4c227a7315bc5871ce1c124fb9cdbaa5e3972d4339da28e74bbda35d10f360da29cfc1758f5056ee52876670a4991f96cafc82c1c0c13c7d1d17cb5db63859bb50795893 (by decide +kernel))
    (k 8 13 0x116c9523ce975ad8a166027da28f0cf64b4750ea05a2ef773df2166eb43076fbe5f2d0cc454ab1ccde2b24aa6d3a6d459ad5326606cce6771b7c9cb19e72eb07dc9f0d7e684c1f0d0e3a7cb4cb37d183f8ada6e9dd205a2a53c654ccce6761b5988b4a94bfcb07dcb7836a6839da64249ce719a99076d541ecc91a966a2cd1d5e23fde0d321c30f8f2523def766aa42c409984ff7839cd8ad53a5e37d27c1cce76c1b9da4217cb8cb930703a5a42c7a2c41e5ee619cde0fe6a039d89345cb4ed2cdf14ede1b39f5272d830e68e56ecc6b (by decide +kernel))))
    (s 109 (k 7 9 0xb546f6a8324925536b4c36f1ff29cc1345ad7d49ae39fd29aa8fcbc035c0c1259a8986c8221279637e247a2d30de7c6707035a695e337ae5cf3b5874b2752e76b1e40b31af9582839fced76e53bf24670b62fe599dd4d35df920ecb (by decide +kernel))
    (s 125 (k 7 13 0x74ba5cbb6d3fdb667fa24dd86bbb2e76d9ef912033c5dbb2449aa41998c96d9eedc1689329b678d34660374dd01f83552fceeaa76d36c9d233bc4aa693cde7bb99d92dc2c96c0d9be4715a1f07a33f99f98d66acd99d80dc2f769cfecf5a4568cf12c1f85a7ba29b9a730743 (by decide +kernel))
    (k 8 12 0x21cca8c7287a18267749244b80dd6c7f0339d92d8f6e750fcb45aa783dbf50f43c2f129dd76a9e80df4cf1aff86816fcf3263f03eaf4170a571272703c183305b694a78b0612296db752940c82d1980d76e4408305b9049927526dc49a3344ce7c6f6db35fd68991b3b673053767f7f25b8ede46951b71268cd3247cad9febc6c92dcdd9ced12723b2e06c9e06a3312e6bf437bb30666351a07f2416b3352edfaaa05ccdb29fd98f9592a3c9a94d4b94c6e3cc83016a9649522dc799b6b9381b2331fd7337536ff5aedfb3f8c6aa73f53c26b971a0dee5b51a332dabb5cba8e9267fc9aa98ff605e0e0643 (by decide +kernel))))))
    (s 107 (s 121 (s 120 (k 7 10 0x557a04c0db6e060e00da5fe3ed4b44e8db6a9ec5b2c0d2235f853022270774fdb8cddfe12ec558180d125b599d8daad798cd9ccd21196f4899ab3c18ecc920388926db81cfee06acd3640060d60b5d9b9723 (by decide +kernel))
    (s 84 (k 6 8 0x2d2edc92c944ab342f45e4d7f80a9d98d62b5f6e8766977b743b06be2f468dff34df21343e495746a16ecdcb (by decide +kernel))
    (s 156 (k 6 12 0x44c3c344f09aee7b6fd3fd4bb34c1637da4499e6afb0dcd531902ce76eccd6cf25b27b254e314b92e98bbdb77fd76aacfbd8b0685c2546bb3b3e7fa47a17a3 (by decide +kernel))
    (s 66 (k 8 13 0x173516b061aa9ae435e5c92d65936f41953748dc88dbd55882d56afb193b555da6dc49d2edd9e266b122b6cb0f65bbc49e66b82f0fb69f55b25e66fbb1a827f7975357bcfeb3d522b6cfc3d96eed3abc15ac45ef87b37da4d52ec4bbc9936ea5d88bce7f4169989b6591feebcbb7daa526d9e6ddc3d96ecb2ec9a2ca972ddfcdb223dc1773d828cd66cb35989f6678df7c989a9505f9793b24a720f894e396494aea6b9ea6a5602cba5dc8db6e2c1fc1c79d99db6d01d97a3 (by decide +kernel))
    (s 57 (k 7 9 0x28dbad53dde8dd0eb6cf82f1f0a70f00db1220b02d8378fd83f400f54f7ec9d1b0523d0c1b64e874b97c051b64e833da53d1b27d003c0d92da75c767baa05e6994a6a37400edfae2cf5e7cd73a53d501e3ec394bb (by decide +kernel))
    (k 8 12 0x5cf54f364ffd76c964b0781d133fbbafa2604ffc0156d1219819b6e470960c37c9ea6917c16b05a85a30ceaa15dedcb10db25778936abd5b06c964e03566594a5583b92553ec46b9e95c5c27cf5537d9a46f0135d96a95526ea922e6b4cc237d97e5ad6e97af2b1ae5b9c56a278b627634b204d55caaf695a1783d3fc034659bceaa0f232939ca912c9212548e9f7ab257358a7fb2356217c5865681d1ddf49244c1b013363373b076027f723b2cc374bb (by decide +kernel)))))))
    (s 125 (k 6 10 0xe9000dc6fbe437d3fc37d39db2893cba9dc2ca033e77985a05cc7e7380773bdda63ff202002ddd96092da24f8e5b4e7ee9e38f391a2a29f36c92d6278359a7c21dba43bcced07097600d0b (by decide +kernel))
    (s 89 (k 7 10 0x169bc95e4af1b9192cff408fdb2503c950a7f60491f0f94dfe9c93daf032e726952f800d877943e06c8ef287c87eda2bad038110b74d1d873925a2ce9fe0c160491956ab5585368f03fc9d0e73724763c4c0d9181f0353bc9e04f86e3 (by decide +kernel))
    (s 85 (s 137 (k 6 9 0xb9aebf592d123b0afe555027c97ef3fb78dc8d3341f5a59afdf123b0ab72d3fd1a938f1e368384afc8ebf6ee6d13d70893e550993dfcd2920e07c3 (by decide +kernel))
    (k 8 13 0x2ade4c6c160305fb72a247498639c3c91956aa9df2a0f31b97ab39539d23816331b7f896ce6e2bfd05c66cb2536ebd66405f0c0681ec48a53b7dbc7b333ce4d1ac523cfcb14950a5e980d91a2de1836e8aba0d925e36fb569cfe5f2d30c8af1b54cb35a690ed94078fb02666659a4d6f065b95e4cca0ec2ae836036768730229de5caccde3733becd0a0fdcda0fc8666c52b6eb959923e1b6dbbc926dc0fd4b3391bc6c96d1e97fb9c9a35c8ec649baec8d61dc19bd0943122abb32acf9a0e13cec1fcb85dbb29e7ee9eb15b2b4f37033e6a3 (by decide +kernel)))
    (k 8 13 0x6d93c1ed5fb4812e5586d83d8db6eedf281a8f82ad25aa9fa0ddab4d7ed890ab45a3c7a58e12358981a359572b40fbae9b6a5fb33e1929875b835d8e4709f2e3ad6eb5efb9a6df73631e2a6c52e5d96f929e558a58b46b33918d6f1b95a739fb49da6c93f7f13a96e0f06b919577b7129dcdb0f287534c3edc1be476324aac8e468df25f0dc6d364f64b2d891e2f1bcdc6fb352bd6f78c6b23f2e72a56aace4624df9be4f54c55e264ef1ba1b0f11bf154d88df259578d2aa7e4be1b4d1ae392d1a52f132378de0ccb (by decide +kernel))))))
    (s 119 (s 91 (s 85 (k 7 11 0x5ccd3de352924d10734a39dc28c85a9aed701b50635a9372e0bdbbed5fe7f46d63d196fb25a37ad12bf2ec7bf47358b461f3f1b6da2248776dad4d06d95a6f479b8dbe5a4e3553396c36a2d23c73b9ac8a868b48976a03e697c8d27f92dabdc8db04ffaddcfe8adb2427f01783 (by decide +kernel))
    (s 121 (k 7 11 0x52e5ec7be3449e6e1a2ddcd60daa46fe3c0d7edb28dfe5ad6236d46b11afdb55fae13cd85755062a84d52feb7270dbf4e84ffa5dce68553634f46f934d2bd83b8a02c1896c96a397f18b6736ab45932d4c6fe6b649557ba5d9cfd936ff148b6edfa3791ec268ef6dfe5186b553a74bb6e6aab4993a35354dbb3 (by decide +kernel))
    (k 8 11 0x159c9aec026db4eb8d311b431bed2fcf3f87d82a073a676a37e6a53f9a2ff19dc2e5ce7785e64f3a59b3a7975b45875c36f0fab3db6d53e7358e722536da05e0c19d6d99fe2f4d710f555c6d8c4774fbada2cf0b69a236c763c3a08d5a6db569bbaa678c35f9759553dc026760d8ff1778b682ae166bbb7e95feb26bb11b73b09c7e59cedb2a539b07e35572ebf66e799b3bf643aa6f769ae1be12fdf9ad6b69b37a8d24e1e833258dcb50ed50ea9f85b963500f339c35da419bb324a1ece0b5d9de50f45bc6c2b (by decide +kernel))))
    (k 8 12 0x4b5594baefe297a82c3bb6db39e46be9af791edb699ee0f0da73a298765ded71b4a61f1e0d785a2ddc6f766d943d55e37035d9bd695aa50af237a1e95ea866528505873acf8424ad83d7c34168720b6159424ac69ca439290ef05b0ac91d092b76603dda7b8e7fe70cdab178c399ad9de90f14f8e14cf705dbf70f21ea699343e12b4f1a56a362f11be5d8fe7287161f354d9deb0bb5c1f9d87439db3b7077e0669b2c7e7c41c399a3f8e76d8f514f9a0e2b0e7737402dc3c59679939da0c0ee03b9be382ed70f03d67c764db4cf1fe37fe2da1a29ceb9dcce65bf373267b41e1715b0c2b (by decide +kernel)))
    (s 103 (s 131 (k 7 11 0x8519476da8dcc9c2787e74553e16a1d182799384f0db6e2f5bc6c2b84ce7d7697ff86a0d99aaad38be128cb2f46bb4d22cc969ffdfb4072ed3ed54598dec949f1bfdd837a30e76e5e6692e9dadf354e4d52a9b8db5246f1b69acde4fc3cce254f1af17b59823e61cf1233fcad36b96a912f432accb (by decide +kernel))
    (s 125 (k 6 9 0xe483de4b5199e4820ec7ac40b5c8861cc728b33b45baa7dca50a4f41068ccc91e56892330e6c4c169a60690d19a20dd14661ce0b (by decide +kernel))
    (s 133 (k 7 10 0x672f5daa4e5d64df3974f98377272ed2fcdf210161ce55c68d15ee5dad46295d0332cdaa31e9cfa7dcff726d6edcba7ccd2e587fb4bf37c4372ccbc6e9e3ee5b3273f218330e70582dc205a73b8ca9ee5bc7ee6a072df2ced9383782c8703 (by decide +kernel))
    (s 127 (k 7 11 0x19cbe54dff84159e5a6a9e55b96a198d06ee5d49a7c2ae86e35882b95bb933cdf6d35cbe67d0d080b0e7a342f9db935cb19743454272ece7d8bf595e1905ac39b1394d1f0fb85e1f599844345f1eedc24afbb40b5aadfb31938180b26dbea5b153fbcbddbf4cf3133e685a57991c84d766f1be00b416d5fc0b19ed2e666434ceed02f5340f9ca599a1703 (by decide +kernel))
    (k 7 10 0x16dacb103bcff6060cd26e1e9592cffe56b136672a1dd8bc2607c35efafc5bb9554fca87762700df605b4d33dcfc6e8680ce768efd98e479d72e491a7f35b8f1a460ce06d34cfca64d3ffe69fe2fdb2553196e5b4d18c4954cf1b0b29b379cee730330e621d05b6f86f67b4f34d13ec72ecabdaa94fe971ed05a79b9a27d87ef126eaaf40c7276fd46e6cf0b4ae0b (by decide +kernel))))))
    (s 127 (s 95 (s 125 (k 4 6 0x3a6af3a50aaf06448c4c39bad1bc35c48c3 (by decide +kernel))
    (s 109 (k 6 8 0x96aad1ef633255e14dbff94cf6296da64d89e64527bbabd873ccd2e90cb796bf3b7eb8f2cabb57ec64d86635535266ba4dee23d87b0ffc0d1e0def6694fc33e599ed2b (by decide +kernel))
    (k 8 14 0x1c8a47999052636b759caae6aa60ddcceeaf72981ab972c07bb7dae5cb61e7cbfff913ec7360cf70343fe29148f3148d712cc84fb04b97553f241bb14b8ccf6c4e529b539eed0242e4a56e122dc27eff2b7372d952a6eaf61cd16b513b89ef1f09b6434c5a079efd536e5b54ca46992d3dca9b5c9b66e1b766b4e76381e6712f5c46daaf3dac2f76c8ec7a969b71b13fb4d6a6b4f1bc5bbbf7da6d8d5224cab6186f58b87396a5153f676199f294ce1e5586dd1b14a5a66cbb18d39daedd380b5a8a984f05aecde37636d6ede9c08dd6ffa6d3ea2d90f5526bb4af9b15b53ac96e0e013b1c0c2b (by decide +kernel))))
    (s 109 (k 6 8 0x4ad3efe5c343815fe4fba17c34d32761d963b549abc0d1e0d6eded496bc7da9893c496a94878de4d91637ad2b (by decide +kernel))
    (s 101 (k 7 13 0x95f2adaf786d37f8d33233de6468cf0e7aa0364f89c2f558999ef1e0d978db0ecb6da39a2c6fb221ec55961e34d2b9ca706be00da1b69776b99f2e97eece56ee7cb91e23413d54f2a4a9b35fc0d526349acc6bb3c2ec6abe79e60af2b7063454aac26836e4667236c89f2b556bf735aacfffcb5af86b924ad3b205ab439d45d2ff1afd88d54d13d66bfc4f9a530b15ae5cf348f2de3703 (by decide +kernel))
    (k 8 13 0x12b7cf0da3b4cf70d267859aecf2b40cf332735f831080b24cad1bfcb4c83311a62fc2dd61bb3ea93f2c4bc72fe39c6de224d6b0db4b9d9cedf2b5cad0b666aa1df9419bed4ca962fd723f26b23d9248fe1dd2a976aaa98d7f136cf07307695e5f2a1783e50cc83ef57f33dcadd1b9912e49080be9b4bf25af190b3e61cf16e4d19c6fb4da35dd6bd7e5b0eb20dccfeab94aae7f2dc959caddbe5c8d8765e225994e09f5fb11b9b89ff87b0f16ca67310a5de0c734bfcad93cb37c9c87ae04b78d4bb6578f82667e5784bafdc4d707df0b0662346bf2d1ae795aa7d833cc94dca69a3fb11d235a667888d1a6c399b33b07e5c0ccb (by decide +kernel)))))
    (s 131 (k 8 12 0x566cfb3997b578c6433d299492f1fe12732ecbd5b0978c8b6545f3fd6391caf28d6aa59ff25a5958de3193555a1af9367ff83553fc056523e1c0c2b35b3c6b0f54bb795a1a296db2f0b5e6b96db3b4a777b4ff6bcd52ede4826ae4ff743166a5e654f425a75ead6c9d9c92b3354a92b3f96bad54dd0f0bdaedfa73f4cd2ed56f9ec564dcc46cdea9b91b8d9ccd354ba38a4e7e634cb49a05c5596134691569a565592a512d32f9a7386b4a781c6c1d28526565c8d92c931d212b11b22cb9ad332b65c97c3ace2516052ecc37a9b22594d2eedf50ce768a6a4525bb27366a9587d9f2792c8c96c9d9b73327e3 (by decide +kernel))
    (k 8 13 0x52a35ebe1a4792d23c6b45eb84ad3c1f9f183ccba660fb1c65085fe6f8cff3f8ff3c6dc0a50f71a3ddd83561e378702679fa72fe016d9f09caf13cc0de7fb9591ef96b73668e43be0d5366fbb9de27f85b8df45db7d57a4ef59968dabc7fb075fb149949f529434c77f2ae59e74680cdb68be37cd36af773d37fcfecb2947fbc1c16aad35cb99a95e1d0b21c0cb6a8d81ca81613568cfe1ca4f66c7e5cff439e7d3ee0b8c8f116dacfede37792499e4a8105993c1ba4c80902e1cf4743 (by decide +kernel))))))))
    (s 114 (s 107 (s 125 (k 7 11 0x935350e0ce126eac652211ded10450358b49aacb07cd124dd588911ccecc770b7f24cd58c7f2d1bdd408acf8645e5c0f12541c278edcdda5bb5668992ec4ed23e1698e35d86dc07fb11d964ba5c4448983d013a26c68992c8768993ec0bec178eec65104595ed0b (by decide +kernel))
    (s 89 (k 8 14 0xab606da6c0bde66bbcb8d9af87eb69f04d91a1cff2fdbb004d0b149bfcbbfe5fbe0376679d2a92ef22dc468d13fc0b8b70e77340b806e60ad497c349f0cfd76b7248674167937d8172334a179bf0fa6fff2256e2a7e498819bd09d0dd69ae9e01a82ce4933f5a1741b11a79f11be7a141dc9ce49b822ccaba0f1bb4b3781bf42c62e069bea005c8d066aa4078616271b9325afb569c6559cd1e53fd0624072b49b88d7ac0b91bad9203c025ac485d0d87a34f9a3554dff87ba12343f28de9c93d032ee69cd567d31605d332741a1783 (by decide +kernel))
    (s 85 (k 8 14 0x5e6cb2ac6ca8135e7c7b2d37cc7d802e29b4d862f86563592d9f80f38cbf7d1301ab8718b0186d02e5b59204d19bc7c949ff42c93395d8e76f91948c460ae096e5e6aecd57b23ce07e5dcdb1b41f91b236eacf6aced6dde5505b8ee68cd00c5bed82718b33e6a3b4d080db5ce95e5ee4d36ff167f479d91037a06867cf2688b4bc611037adc80a1ccecc681f8ac63c5f58832d06db6039d128a2739d9af9753b84917e55bc95839da258f357aca77ab495c7e59f344bd59e41b39f726548368733b61dedfac4aa6808c66fd689fabc87317db134497fc0bb66cbc5a1ccef724457b44bd25783 (by decide +kernel))
    (k 7 11 0x2af9f0734ce7e4f2a61bdd9d6d922deb718f5ac191b06d966a13451906f193e7b962e1e5cd0d7235505bb86da5c1cc999260681e836f1953f4381a4dfea56cad37dd002e4683bcc22c563c6db30d2e2dfccd24817058d723a1831492de241aa7d168f38e844394de123a2c136372a9fd24e20c569d7ade2e463588ccb (by decide +kernel)))))
    (s 115 (s 97 (s 130 (k 7 12 0x2d3b533599ad71c69337cf065066feab5eed8a66e47b7a6cb79dc396fe087982d81b4366e85191ac0674c968d2d78facc4c83d99b2805af2bbc8dfc5c78cc6553634019d7f36269fec769771db348ce677ea4ff93c07a2da283169aa7d9576c9e01fe62bb4b4d39c4ccdbc9ee2c6b69a6ffe3c5516f9ecf1634c0b (by decide +kernel))
    (k 8 12 0xd4f941ed36882b0cb9399a8902783a079da139c1a3378fea4d680f33f9c1816094660b59982338029e6700167590f76c1f7fdcacd685013d5bd3529c150d06acd661b302ef274ccd022e66aa7c680bc1f8d54fc640a06eb4686cd19de6b731076b106996d99a04c79811d76394ede291ae95f5355d6edd686d0670ecfa94ca1a6ccf73b7a2b28733a6d35bbf1e94f060b6dfe7fbf342012d54dccd0675fbadbf9ca0669723680d36b36745d93d81683 (by decide +kernel)))
    (s 85 (s 95 (k 7 11 0x2da940106d8a9d9ad43c253ba9ad453f66424deeb4673b99dce5c68f386b764b6714d4ec59638ff7f356895d8f45882677e5aedb1fe2b44649efb3038583715e6756a538b6189d54263cc06fd11f3b52b3ddccd3ae3dc8983783 (by decide +kernel))
    (k 8 14 0x1d4bb8e4cf02a5cf371254a700736ae76a5e7bb75b45eab2d3541ccefd690f2b766a9a545a43dcb0d19730482546043dffe5abba97ecffe1b6cb4e6cb64f6576322d5673e998da9c1bdfe6df673b849f6e5fd6d2a9e4b7ebb1ca6f333b419e6fd6ea400106b35a8391c8d44d8e111dc50cf628831d723dc8d25b63f2e199b33f1e70f0c3980d99f9feb2e139f8d32569a578360dc65807129335fbcdb9b6ef7ab6ff93de56997114e5ce6dd6a31bec9e160134cf9f83d8ac36b1f426599cced0703 (by decide +kernel)))
    (s 101 (k 7 12 0x5c94dd3f8f4259735cbc780422ed5a1722b92f145a6dec69588df3f135de7e273b1bf87a939fa56293a1b7569c9fce7457034cd9e95a6c8c6b60de2495085e67788decb64f45f3b458a799dbac80a68cc06ab69908cf1c181609f5b6375ba391b5bb354a71c68d03386a94269b70e8c3aecb875a7f95e0d71582dc46b4ae8b (by decide +kernel))
    (s 95 (k 7 10 0x666487bf2a537349ac5fb205dbf4d77640ba9db2d40eb50e43b1fef8db2ea7fb93dd9cee67799dcf2d4ecf737360d83cc82d23db6c903069a10877890611f3b6cf060d35ca1335de173b64f3b74262e0d6ef60bf7eb6c206a69b5afecb7339d8d3a9b25c57a3 (by decide +kernel))
    (k 8 13 0x52c205c2a3e5b1ff92e54f85833b1ea0066a497ea372b8e83d48deb1fb28d10643b99dfad550ef953919da0cb68331af85aa64f336a74333be18a50357d9b5941d664f635e8d2bf8331a645e5e2d35dbb70839a1dc6d87e07793dc57a35560cab959fe83edfe6b667f5fb95b5792f99c37a37a9ac9b3fb97bad3c6835b8d47534d68d7e5a7356b4ac6b02c877b52835c1be641b9d75354f918ed538ed06e0b54634d19aa8b753813e518a437a57eb518471ae0cdc603 (by decide +kernel))))))
    (s 103 (s 121 (k 8 12 0x8593b7e8da5d8527f0a759626e5929bec262ec9aa93d8335495e05a37b93fced4af323bf21b848735d96f4df6103381a8ebbbc35899664f7eb6063933c3be2aa34e4f799affc0cb772a67a54cf313c64f6ab0337d817d364fe59ca93fb6d6aedc81e66441cb775fb2cc9fef6837819becb2591bdc9ffd6e5f034aa5db33d4e6419dcd09ae3c40b72e572f11a67f2c92d372f1c5cb21b352434c1995efa6aae246983395a5caa79d15c3b4b760cc9f6d356f95a5ff92c4aaf6735cebb589850b71fedcb0e6595afa9721ad76dbfedfadcabdf6469cb2393dded5db91bb4e1739857a798eb91a3439d93ec19c0dc6fe46bcc9e7d1335833e526fb71569761fb4ae0b (by decide +kernel))
    (s 133 (k 8 13 0x35387d8f43b9ceeb7eeb050b0ca764aa7a5a2cc6fa52e64b97e258694833e7594ee84d5e4bf324a59a5e3e4a13539b718ba552cf393426b1667b93d8d679a7d27f348b778f9cdfa6e3f6d8a0b19ee3059be02d19d2877f5ac5973fcfd2664b43e94df723648964f48d61933c2d06e5f28d772a9b8972caf727f9db078d734e1e87c51bc16e5873ada5bf4ae3319abfd8ec1ee1eb1c33bc2eb2134dfe13b72fd681464df04ece770306619120234d1a93890161de06e5f4f8b32702e4f6590c833172caf76b5a976e56c79a46f78d87382ccb (by decide +kernel))
    (s 127 (s 97 (k 6 8 0xd368fe3476bf6e9f7997ee8ae59f369a341269b4302e06aa7e8e67b45b4a2b9e4deabccb4da18161cd89badfbccf51c32c79f7667df95ea7b235e86392bd81727b (by decide +kernel))
    (k 8 13 0x163409e855ec685712f96466b6964e4fb252a78f894e40f252672319dd7ee26c9ff2680d26f2361f4d1c93ef268966ec399bee5329e54209ed8799b484d1fdf4dcad53703f9b01b697283ef4abd873a1fcda7cc4c73c9f1849ee94599e58666b36e4f5a55d5ef0bacc9fd14cf6590e74bf981432572e2b2cb57259ac95c94b9db14538d2c1f01b031a1f3ccd5ec469a7d9a4f99e46730dcb0e7cb5e30f24f19e2cb0620734a92c99eed63e64a8969f6e5fe66876d02aa0de25a834cf98b35c9cec6e9561ae769eecb273f76353a0f8e516b30aa836636976a5964cf070e70d3fad0b (by decide +kernel)))
    (k 7 11 0x12a9fd9838332593cc5ca667233b589a5bfbcc0cbb8d317f98a46685ced53eb32118735abc92668456a5ad3c5c8ec8035a4d8bd964bccd0acfd2e1665cd5646c8767d9724881baa9eb5c66e1e73953f245ce86159cd39fa9577667fc3d6cad166c5973b1a7349fe3c1bdf2851775239df2c9e4f6b4fd6c9c9695635b96c3 (by decide +kernel)))))
    (s 101 (k 7 10 0xc4c5f29c293fd9779023cd8f40b1bd98d31fa8dc2e668139f15c9ee06cb07d176b7f87c9eecfb1e81754e1727ff5a5ce01ce2bbc8f751a35f08a81a8d152a2f84825887916747c58fa2cb9e35993c9ec06b1307c3b2cf2797acf235c9fd6ddea991f0e06c3 (by decide +kernel))
    (s 97 (s 127 (k 8 13 0x40d54fb4d03d86f6afec4da681fd98a1ae2b776e1635e06f16a9babddcd1aec4c39c0d2c8d22b21eb70b315d5ecf3f59a5d6871b981727bd1addd17e916c6434fbd06a59d15b9d5eccf799421beee7eb6a7134db3f66e727be505a35f813eccf18d43cff72b5e31ada5e31f342e8313453e1e7eb4502e4f7a346bc831a85d0abd873cac16e55089ac4d1416c9e801727bb2f3357d646b89ff91af438acd68d7451af5786db3ce79f283161cf36f270b73e84564ce53b7b371cd062feb95b75992a6f18468e66b6b1af8590f756ed635f3315d0ec655d05ae535fe46b91e12ca86344b28194bbfcfe44f1e5d60c1afd939c3bd0e635e2ba181703 (by decide +kernel))
    (k 4 6 0x16d3fcd60b6602de5a74e5c1f9993d7ec0b (by decide +kernel)))
    (s 95 (k 8 14 0x2517d5bf3fce34e6fe50673b4acf2c0aadfb5789f40e2b43c940b92d93dc0d8117c9ff0bb1b800b81129658996409e650b3303256e45785c9ee76b17acd6fd88458130cb992e1f398bd0fe9a3dd4f948262fafdab36b627892521d9ae36ea91e499c5785c9eeb333fe9a3cd864b4ffc1ee13949ecf317b12af60c09b572994ab362e79abfab30bf5b0962d6687780f434c09a4d62ef43c61ca7d6b0b2fd6c5f0302e474b0386c964bd9420d321f9ae0e745d23cc0b6d1764f61cd46b07ecf421a40e2bcce666766b9d6b73ccc978b5820d0e7022babd92d4252ce729b81ce00d3b1ca4a9f91a65954c570302d07a3 (by decide +kernel))
    (k 9 14 0x14df3f27b33b5ce170dce9dadb49883c2e2b49a0404e543810f863bfc937567968348a11a61c5661763496e0ff1bb59a677d3667016235abad1e8e84cd0715e8fa6e145264721de2b9db85144fb727f94cfd66dd0ef159e6e26ae489c7e7a270b61a1c7bda83923c74e2bbad0bcdb9991aae49414e9f67ffccb171cb8cb6d7eed333568d4db96fbcaf5583e35658a5e82bc26676fdf55467d91a6dff5f66cef42960db6de9ae4ee9b68d31adc6a3b4f4d2629ed2ccf40d335b5427d2e75c2d26d8d18a4534bb424ac298a7e8598d6741aef55abdd715966c68b30f7963966f4bb1da4cd19669fea3461634f6b81ba71670d07eb5cf73fd153449c8f3773502ab8c26c33582d71d9eeeb2cb061a70fb6ca0f4af36e88adc9b25cef7c25836e5eb458e71ae4639551c8ceebf60b5cf24bb06b82f191b22c6ed683d18d302c8707 (by decide +kernel))))))))
    (s 96 (s 115 (s 97 (k 8 12 0x6553627f9b25fb71b441cd3685e7f936873a3f6b8af16aa678c7ffcae4890936ba4d802d09b4d69a6ffca426d90e7e5537022b79a85c4869c035ea4c050a96678fe0d070ad92aca6e0cc99ad15ad36eb55d2a2d7982408b76d34d262f7e359ad23f86d5261545c172369a0981d8cff63cdb20342bf280d9e2c42b04997348648f723f2cff78924a16093ffd17cad995a8752f0745d99cc354d8730cd13f24f364ff7032be1924d6f6439279ac6b35a85d28f7e12153603 (by decide +kernel))
    (s 85 (s 72 (k 8 15 0x1b9b204dbec1357b9fd0e039baa83c16fb0419ad432c0c0695ee31bdca484fed769a97ecd5d885f691b8def7694fcd2c7f2c59eadd1148365be54228535392bc18aee7368badf2e73c306eb65205a2b8f8001eda2b9e73c307495ada91866e4f789930f53fe5123ffe1f476a0374f1fe7c512d0b2c1c9ed96a30c7388153f04c1f472901ee7cf8a54e0e4f63db99b87a9fccd4133707a3001b5b6e0e4f62bb1e68b48f7adb9dead8f52b8aea3afc5007f2f09ae66c9e8a05c9ec96f02bd1405a3c19aa640b2193ec36d90035b822fc616e0d598ad6ad2bc44fe4d8c524b236ae8673b (by decide +kernel))
    (s 82 (k 7 12 0x173194ac0a59a6528ce8bc9a6b27bf2c95d52b65b278ff643fca545e43d68b6bfde5ca4832d65b63b8593df9647bfcc295c5faa4399a5ff25a2cca691683ffc9efcb5277bb44369b6ed34ce849fee4e32c3c67b46fa7f8bf7334d4ffe5fb99a006f763ba516729419564a9407a025a1dd2b4fa2216fdf2cff7839cde317e02cca78262b4bc9a9790dd986d7552eea691dbf4e4c9364fb4af948e1ced40673b (by decide +kernel))
    (s 62 (k 7 11 0x3a8778db444173444039d24b36ae97292191ee9247f9cde59fef54c943b512456acb6eaa97457bdc578d9fffcb1e68cd140889022192fef3432b52cce6690cb37a924ebf10bd0f4b75b47ca15a9423c7fbf2ec7f9c5a7ff0e2e68783f8af56b4dd1a2b3399d92d35a59b99b293ff873d2e8b0683 (by decide +kernel))
    (k 7 11 0x266e1e6756dadb83868456cc2cdee439f349763d8874b5b6bf0f318efd690ecb65c1bd46d88b44d1effe47909f968993d38a5dd9caa0ff2972a949027df162b5d824b2d534b74bdca560f72edd4f6dba5c56836a7f343ba511f48127992f0e28c6fa6d90bd0d12e267e894c84edc9bb2cb4cfe529b6966d4bdcd1cd24792bd2edfb874becb4196d4be97429642c9d6bad04afcb46673b (by decide +kernel)))))
    (s 101 (k 7 14 0xeb6cf35ba40370e25ecb69ad36cf4aec6d4db68a538ccd32a9b4bf239dae64953511d38c8f725a84e53274acd69cd99fd96a375b14a9b54cd635a6d9a50bb45bce62f41ccd8bd2b075943e087061eeb68b6ada47b42fd437b94a1e7f63db9cdce408013ee14649ed5528e76098a54ca4ff6098ecd98262fd3aedb117a0e4f7495ac46d928c79ad3 (by decide +kernel))
    (s 109 (k 7 12 0x38d40fcd12569299a52e4b54c6a45cb7873378b82a6d127fb4b131d2642d34e70384964fe796db7d2723d46b10ff0f3c40bc1e4d464cecc6099382694a77334d772596f4d7fa545ced29d95c664eeb4269fec79f0f5ba7c6646e3f2c6b9db33fc28a35fea46f44bb329de325c54306b4ecb (by decide +kernel))
    (s 121 (k 8 13 0x4cd8c9fe35d6fb029391ebb509c8d46e295552cab8cc8dc6ea7ba6689335bdfce603d4729ffd41eec6bb48ed938ed467f56fb01a15d1bfd5feeafe0348a66ad615e671adfee0bb4c802ecb4ad46b2d5a4cd1ae4be25569a8cf4f15a25c2d49fead64eb4ed2691cfa829ff29aedc635a2d5a34e2b5c16a119a5603c62812e3646e36c27304b264635916ebcaa0d7767db3f1b3e0b51e5b8f36b24560bafc7fb5ca371bfe82bd9c494769b7f824ff605a5703 (by decide +kernel))
    (k 7 12 0x133cb6754c949d6bc9ec269d046ad341d0dd6e2459afe36a10123ccff78e10a98eedfb979ced12a98bfe7386f53da6a338ac06493fd17825469cec8f8ab2dc688db1b8d8bcff6a066b924f35c96236cf215374320e91f296a78b62f5a64b4c40d1e58daba2782d34e6cb14d5ce8a9b0da2b4e98304f0c9387c47bc9ef2c8b1ae07a3 (by decide +kernel)))))))
    (s 119 (s 101 (k 5 8 0x108dfa9f1d64af46439b001aa832148f7ab4061e47893a3795ee4f6c2cb (by decide +kernel))
    (s 109 (k 7 11 0xf2f4897ec3bad1bf91ef2cfff27b049ffc030cf23786d3fd9e406ab8080161cf9691e93fe242f2d76261e256bb149e84c161ce872b558edcf203127fb5ac13339e36cb468d6df1e5c0deeaf18e0b55555a15ee66e4db7d80021bdaed31c9ecd58765b2e4d7618c92a99b6d968cef691e19e1e0d469e55b8135365f3db99e4398d703 (by decide +kernel))
    (s 95 (k 6 11 0x36a512e0c132e99160025a8309b67a656994ecf9da51bd25c58fcbb9a24f7a044d6fdc6b8de6a5763c2e66e2a578342e9387a00e425061f8207a3 (by decide +kernel))
    (k 8 12 0x2b25792b46ac111c3ba503334b574bc39f90a390a8f9e5f60a469530e4f616859af9e44edd12024bc4a2acd101f5e8f134b9b6ad59f7b5686bf2d2b05068df3f1404cedc78b25a155d990c1998e3333f14e531f6585c8d3cd75e586dc1fe6cfe46345385f97e6c7e73f5563d698593edc9b2a1cf37ca999cda6599e0d0bcda83a6817e9aac31dcceef6fd6176fdfbfcb44f0c1e8d96e699de9b6a5f09b09cc92e06be9b659aec29b6d7ef867862561c99e48a6f7064baf54d7fc7e9a15ddba1257ab5df54d57f9fc05e0c8703 (by decide +kernel)))))
    (s 107 (s 116 (k 7 10 0x3126ffe233c9680f1ee4cfe5b3fc783e4a56de04d3468cf01a0dd2ede834100d1e31d6b31ae425f120543c7a346ff5a3c1bcff6d972d2f88cb91b8c16a177caac8c06b912e6dd6f54bb30db74a97282e46e3c6cfc5b4bb748d3b701a3525c16bb4e9c6d59fe5a5643 (by decide +kernel))
    (s 122 (k 7 11 0x1899f89e64ee5a0e560f74bb3c5a1966bba6580d74990534672371bad025a4f377507da6cf3cece7e4f52e12634ece3359fb4c15d590340f727eb58f22fad52456b42bb8d19c8c876b8d9e470da42064592a01e7a3 (by decide +kernel))
    (s 121 (s 83 (k 7 14 0x206893d69e76cf6e6ecde32a9e76cb92fe68176dab364babde4d54c961fba5dda5a8dc6489309b27e562527834f37678df407037d6b532fdc0db3c0879d6ee5f8ff5cee06d9e0591eee7b67d9e9db67e0c3f6ecd540f78dba468569e6b3c3f725c175b44bba4e7f279b8e96dadcd6b81a79f0248e4ae6b264703448c5dced932579918b3b2eb6c0bfec9ec69f7659fefcb (by decide +kernel))
    (s 89 (k 5 7 0x36d4201e1b5af49ad7bc6dd8490648d8bc4bb2f31902e46e3 (by decide +kernel))
    (s 77 (k 7 11 0x1b6aae8d8f6da79b54aaf11befe695e83f13a301a24f367944bf1d2c5e8cd7604f5648f2739b8ecdc9aedb554c34c5aed12eece068b0f2acc09e37759af9e0e9c0aeb35d1b071a01f2da40ab36d4ac22e0b44cff5c975b720e5bd12371d98d31723 (by decide +kernel))
    (k 8 13 0xc70fe6ff75b279bfcbf4172b60b0733410237db3399ac57937c7f909f9789e75d9da60f76edb60f37d2302d571a7d86de202661d55764e6d537d661d93c26e7f8c16f1b02cb7689849e5c796359aded22dd9b5389ac7cce71e7f12268b6e7abc7a8d64a8dc1dcce62f121fb8fcb127b9b9be2668160c56b5776e352322d769375daab2382c0725d97035e8f3aede06c8fcf71f116f5b9937435322c36be58ac7b0445e8de312766dd6c7913891a73ecbf7d5378cdea4a36438ff32778c45c0d93dad968dd97b5e36c58d703 (by decide +kernel)))))
    (k 6 9 0x45f3b92a5c80b163025556aedc92b2c95cbbda7ff548b755566c5c0d9242665e0ed4096aaa4c566d6033c8f107a3 (by decide +kernel)))))
    (s 109 (k 8 14 0x18d0a420eeca7dd97cbb5e39910b61fad9cca7192dc6047971b2763f13b5c572a05dedf3e4fe81c664c92652902b1cf493d9264a2fc1c9d0b86c3b2e26866af21c39daa1f658badb28bdd9c2d3e21664c9321efb5929a1af86c301c38212a56447b93fdbf5896b27b8cc9ec1873b1ebe56bce6d4b96d92911ee4fe79abfc9e11b9390be0c39b8d949cfd09ca4090b0bead792d52847ad8664c3324c75afeb7161a0caba1a2815af2f16f902e04c5e0f9555e8c8490986aaab6591fe96c809e5f281039e0f861b4f3c09804c349bf40583326090ce1da6d93de346bb02c8703 (by decide +kernel))
    (s 121 (k 8 13 0xd1acdc0a081bf2e2712a9b06f0595ed46b4d9dac4829bc6bd1b2996699da37aa6d1b4de005b2b13f9b51828c58f0e0b0661cd959bcadc9aec05dc16934e8a994aa0bc2d2b03e8d953fde3812b6fc703168369b8e04e61df194bde9ccd761362f72d280bc77387b7c7fbd505b05a55966b6527f83be0e7f7aa031ce835fb8d1a5c8d7ad9adebb065231c99e6dd4e58dc9e4dc9a33fafd925e334d12e0b1fe9feb2d1bed550ef35a178302df681ecc93864f3a37272b741250bc1a0f8703 (by decide +kernel))
    (k 8 13 0x63c705a25d292f1c19d978ee44bd8cda6ff4202e4fc335e4c9f8655e57794127f614a8455e8f14a324ce2a527f54a57b5957ab295aefdacff85c9feb327f0e657290fed2ed54b76e34183585a57c343c3eb7d681e65dad628495e8ad072384bc7e4b060954c8d2be3b0c2b9563ba58f71daa31068d16c8d83c1681352d3359d0e4e7207ad795dbd8b254a6672341eafe50b95b37c9e7bc9287a0d96e526dcbd69b328bac59972361f0d56d5681ce0f5cad226c9ed550f4ad060b64feaa87a56e3b51be85969d73c79087b54666b653242c52c6b42ed5681dc3233fcaccb6195603 (by decide +kernel)))))))
    (s 120 (s 90 (s 115 (s 121 (k 5 8 0xe505beb40b5503f070365b8742e7fa47a5126d6b57dab2c073fdc4068cc67a419320735d9d663 (by decide +kernel))
    (s 85 (k 7 10 0x1ca5794fd982ac0a7ecca9d9cfc55b39407c2e5ca98653bb1e97fd018addd2a08646cce676bb54ec3f2955bb3481e6951b029dbaa53338af7692a13880b750ef15b648317ff96a9510733fd87f46f1fe04ff9d86b662b20ddd25783 (by decide +kernel))
    (k 8 13 0x1c694dc569d0eb341f207f29169507c183369a091ee5484f7303049ffd46a137535f84d3fd838aecbada1fd3fc07a1edfa048c3194ee67eeb85b4d2ffba94fd0715b4da4e1ec3fe4aa06f71b518d7d6d819fef0695f8e14bfb263ff00cff52ba9d9cee96ad72fc7391bd899dae72f42e0b52bc2c9789084b53f21ad5d72b4fc637d3fc63b4af076a67b490ed5ed51bf0dd2419cedb274e922d976a00285b2787998ef4802d38ac2b (by decide +kernel))))
    (s 109 (k 8 12 0x264e698d54ce9904c72302c768f31f05feb68e605992d0da95d8e5353f01a626763943d2f2194fe168562b4296cad4231dc52567cc0b41f2d92a62fc5ddafdb42743b530aa05c5c0ef267b9fe24ce4cef341058e123557a8d321d7eb67f58f36b171e605a578385fb0aa0460a52b0a64a8449b612b99d98d467270605ca607ad32e4cc0ac0f351c644967d53d8fd76bd53ee3327b266ea97ba6450ec68b73a2f84f9816e3 (by decide +kernel))
    (k 8 12 0x179b9ffaddbc084cdafa3ca705d41e26a5e55cab15a4b686d5e2d1e068dd33362fa3b8d81b56c30acd6d4d7ee4dd69cfe29c90ee2861356975faa1e46a81352f6ba75af29c7c2c41d0cb6b093cb5c68d76d580fb2879cd6be86b9dda2cf003714813029771b75a1759840bd1c0dc6c5e5489b2993db001ced03f129f440c81856a39cc9c8e0704e275407b58287b1e4689623ca560c964326608710f2db438f420043b96899fe91006e72443166aa6ffa08773f0fa1ffdda7cc067b4398d7231bb972d86894a34f178391a17eb6cf5491eb9f80d82c124d9a885cfecb7a55d09cb04c8c4d8758d64302cb3b94a42d0e1963c8ec663 (by decide +kernel))))
    (s 84 (s 126 (s 63 (k 7 16 0x8584830c806a2d781031cacde9c4265226a7251587b8584830c806a194818f0370b6af40c3201a82da4731d2ed5b80d44d3fdabcaad36aca92099c65801d40ed99c4a641ce55a9c918c598a8170cac0f1d8f14a887854297202b (by decide +kernel))
    (s 147 (k 7 15 0x152542bf9803e0d4ac2bde742807d2cd78bb562cd5af90458af832440f01f0c46f2e87c0fa5a66101853040b8bb562cd5af9045ee5103c07c303dda952ce43499e2058263c0b3956be40563cf96d42bb0496ae12a9cca831b24caa73956af814d522a643b24caa73956af814d2a64fbd9a5f8ce0c3a3d0340cb2dda13 (by decide +kernel))
    (s 159 (k 6 10 0x31fa8725b9fa9d4b0bc2692d5a7797094dafb5a54e1919332525b0732b8db0d85d2d79c2b1f152a84d39d8cf36b948041c11ef73d9572f2c06a1733b0da0942d8998c59a2899f87200b (by decide +kernel))
    (s 51 (k 8 16 0x424c933790198d5be22a946a356592a64ced58f2271631dac403b1056234a92380160a844c6ade16bca9209980d9005e215866c72a0751b97c817a7c0331fed6a49659226bc12a64cd9640163350ac76b202bc0dcabd08d066b0e6caa922da9cac562b73a4bc52a432326708163350ac76b202bc3de249b80d90058657963b59015d76e6770dce871f617c295241330221b631e7081d8bc125302de870921c439339211b630231a13 (by decide +kernel))
    (s 39 (s 78 (k 5 9 0xd00ef2ac34a21a534b758b2d36a172ba58ad9aed4b3634e663 (by decide +kernel))
    (s 138 (k 5 8 0x71a54904dd94cf4a03166436c6ca05ae6415216ac2b (by decide +kernel))
    (k 8 14 0x6292e298c0e9414e10ae074571e97c4234a9d952d8bc522c55480eadf5200598a817c30795c6966b099c069414c102e2c66a772a7654b62cb6b86bc8b04086756e08b32c99c0be181eff2a903b0d53c7c65898a4cc08580331925a8a895826732c783d6ca0059ee588998540d5340b3c46335e103452b2da0c53de8c905e498042c3180ec76a9a10a958250193d40f178f60e463750629ef46480b693058046301e06dd43baadb203b0c1f095fe56bbd1940cb38bc5a4d160100cc787bc493765002ce103d0300590d6ab1bab00aebb733b (by decide +kernel))))
    (k 8 14 0x1da07222da0756e2ce190de0a4c59cd03b8d94a8059cd33993d585cf111311cde1da6f06e97111311cde1d8ecf3c4442a65c35662904e9831e8cb7200c63db85ab8274c18f46459e2006321d84db38274c18caf5996e4018c637893715166156194a80586539670489889996d16614ca5402ec7693410e450b33cb8b185329500baed82d7a326531ab3148274c18497ae94cb6531dd6cf3607bc5e05445ad7a70a963bc5e054a5d8af816e4c21b63c50ac088762a2dc98436c6ca05e2c80ac937ea6a8006a3c32a918c636734082ac1cd26010558aed8a8b7020ab175b4cc0314bb3cd8f3 (by decide +kernel)))))))
    (s 72 (s 138 (s 153 (s 159 (k 8 15 0x49a08b3c50ac0ac022394937160158c50ae168011dbee8696695000ccd9881625434d80c0212c50bc0ac0833dc6d360300848ff7888d2afc5039d8aeca6f50654994dea1ac5aa37ab52649be50ab0088ccf6536e86b942842932ddb66e868f6a9339d866d268a8b38502ec42856088c877b9e04494ca35a5fad64676e464032ade4ec545bb6448998158c5f0158223bdd8a8b72601580a1187b (by decide +kernel))
    (s 63 (k 8 13 0x9bd79d316f1f4b20eb515e1aee5685aa47b15e90603e81add5a93556a75e7465d2fb2579572b6a21b40676436811ed55a80fa3ab425275db5c9d09b028cfc6b628e6d49e0d3a107467e39b146b6a4c336b93a2aa709b7137286bbd582a16a4c876b93a2aa709b67b509498aee1400ad55d2c8f78bb4a494cf72add65424dca8770a3d6809b1422c828064fbbdde2967cd80cc40b1229bd47b549866e86967e13660c6502c4857709b7c780160c1224da28268152533dd752a808f62b4a990ec1b54a67baea548f62b4a993ef0f61374856b56342b5398ad2a769b (by decide +kernel))
    (k 8 16 0x7530adc984350e05d85c857f900237530adcd501338502ec0542d0023b7dc2c26350204695fe2800ec76ea62532573bc5904ce102ec050223550ef152992b9d82d1226763102c2811184ed96c3e6cc780160cc512c576234a8d4034086b0cd8640f92b02028ab787b7dad42a13794a1c0b0a04a011d8b4decd8429ca8737a874603466b332da4cc064a641df10a66ac1000dea101a3aed88d25c4a8a658738429bd43a3d3ee1590500edf7b3494c839ba8537a87467b6cb085602930a01deec4692e8429828737a8746334dbe2547093301e1ec56e971db2d58d03c139952d364fb (by decide +kernel))))
    (s 180 (k 8 13 0x18f09552ed58d42d04e654652552ed5b29d0d6ca9cca843b16e8d620c59a269aed28a5264d8e76ca2b5ab7c8d62b53995194954bb56f91ad46d04e6ca54c87699860709930c522c31cae01196eedf729a0fb50a84dd96401614f935b23c3b650623b067b256bd78a5d54eb3a62a728b1205020501e059f0c9f72b01af26c740ae334ebc54e51625ca4a23e1c9ed9688e82349b70a07ca88f142b5267fb (by decide +kernel))
    (s 159 (k 5 9 0x1635e86716e3b6884899b28170b6321ad415c2df3e2b0a9566af3c60b2a19623 (by decide +kernel))
    (s 63 (k 5 9 0x7b74955384db3a52c030d42c817144a1582428cf11a93 (by decide +kernel))
    (s 147 (k 5 10 0xaa8408a2305c3c825f1d016d8b75576b95a1a5a2a73bfde2a5365838d5d62b78153 (by decide +kernel))
    (k 8 14 0x2a2df12665902ec628572b80472926e2c02b008572a6384763b31a294153b3572f1c1fa8832eeb6ca9c2a0ad6ac569361ad598a8b7c499de40bb18a159ad82a08e524dc590b6302c50aeffa5411d8ecc6daa0a9de38349a1420cbbad9ab2b0f15472b8046acc8768a552057c64b8345c18a55c889be3b1d98d86a760a65e383bad82c7c551d66a7196011ab339d826bfc702932a0c855d6b94237de5e3a1882549826bbb8ea70ab042aeb051537da17978e810ed330c0c1264c36531cae01196eedf65b40e1ddd52b87154703f504cb61c27370fc331acd2a4a4cf0e600464fb (by decide +kernel)))))))
    (s 42 (s 153 (k 6 10 0x3caaf164a958e5a80608108e1b2950688b14e9ee75cb16958b50900f94470d14f7e436869645cfed738bc5927492bc501fe45b8108e1aa4f7690d1164fb (by decide +kernel))
    (s 33 (k 8 14 0x1ab6c3566b5b8bd3b8d9cd1502ec08a9db2e1ecbb5b123c6b973806222e511c3c0dc2db9de79a81dcbc7069342841962a208775b3ca56280c8919e2e9ee7c58b009445ca238769b3562c51201e295917288e1b935cb9d892af68108e1aa48bd1b63f0217e01b6512d52029e2896750a0782447c3b4dc9ed72abc59252bc5a84806137f2acc08470c868d117b9bda042386458904ac1549641403726b955e2c01252b21a4582d48502c470ed364fb (by decide +kernel))
    (k 8 13 0x6ac4594ac5408470e548ba56a070b325850801ca8dfc7f288e192a572a45ca850801b9304b91003e4b142b5cf108c9363b4d824a7fb91af2c5403960a4335039960929faaf960b960a43448032ed370a53f55f2c172c1486ca4400cbbddcfecb297aa9178a19d2cb235f17ea5f80803c2edadb6d98d72327a6144cb800c4440bc3c0db2a51168d01ab3254bc8814068cef76d91205e1e275ea9650614ed3727b0c9f308814ffd7d70bf5c19031daaf9609966931c1cbdc82f0d7295ca917f98459880a01b93c5e3f94470d7295ca917eae790f5106580ef76b955e2c929580552a11613408470ed364fb (by decide +kernel))))
    (s 150 (s 153 (k 6 10 0x1da0ed6c58a35c5e28d70c868d1172924a57c44bc3153222d14a98f8ae3900327da2aa0047277562ce81d182a871b2d3181867fb (by decide +kernel))
    (s 63 (k 7 13 0x10ba15783160b233a55e3ec8e9c6635cb030cf3b913c8d13ad1d182b8c12c3b7dee428c4aa458ade1e06cf20b2347460ae36561d2ed163e402b0f7364e3057120ebc3dc291d8f0591829d60e8dd45b82c9ecc9c659c0c3bdda2c79d48d0ea2dcc9c60961b93 (by decide +kernel))
    (s 33 (k 7 10 0xc4e91c192e8dd60e21c78b2013c361a28044c66aa3c7008c1264c3b7d8215c1dad88946fe2f16e86b86aa45c9ec10ae0ed788d317c4ab75c3c52a0d1164fb94a56df8ed317c45932e1aa9160ede14058be2ecf0d548bb7dbaa500dbf1da62f8894cb86434688b27db93 (by decide +kernel))
    (s 189 (k 7 10 0xede0b17c5c0868d1169980898c1223049930cb77d9e3a70a9d952357b91ac93729e0aa4580e2652215a35c5e8d0196ec46f02a78db8cd5e8d1ac93727b076f058be2ec8d70e55af2a0d1164fb (by decide +kernel))
    (k 8 13 0x4c80dbd8b8b810d1a22e560e898f73273a7023049930cb76ca9c2a76548d5a8de3c6b24da6782a9160389324400568d7165bb11bc0a82b5abd1a35926e4f69901b7a658bc52c8d7c5aa92dd7c321a344599ef103ede0b17c4ab75c3c52a0d1164fb4c80dbd32c5f1705522e95af1adbd568372ad4d385424da64e69940d1319a88c1264c32dda6406de14058b251bf8b2532e1aa91667b554a01b7850162f8894cb86434688b27db93 (by decide +kernel))))))
    (s 174 (s 153 (k 7 12 0x1891c489ba32006d548418170b63042ba5408ae344c8c478c9451372530c059a240fe1ca80170b63a50af66ca873959ac008c9f6ab25144dc96131b01668f802e16c70a15c2e09681948c467fbc4c51377583be4c6c059d28568c802c46952c70cac8c473fb (by decide +kernel))
    (s 63 (k 7 11 0x655bf1786d70d56cac59e66fe12345f6a5046758e4b2cb91b526736480ac53ee946acb4489cebc1a37f178a15b934515928a954a5d0731663b5af90244cc57c0162b03cf631cb5057b965221ad84a80c477bb (by decide +kernel))
    (s 183 (s 189 (k 7 14 0x7e618ac9b92be4c62cc5680170b63c50acf6907fd549f8a023158a920e0b7fc831593315a00590db1e2857f937c093dd88c7b60b1e152b95410347818fd6322cc188cb764a60382df1641334565318170b63c50ad132c02324dca49bfe5d6066059c2d002e16c78a15a246f61c400464fb (by decide +kernel))
    (s 144 (k 7 14 0x4a49b92c54907059c284d318178a15d8449efc6b88008e524dc94c0b315f005d8c50ae73c0884643bc49be2628382ce142698c0b0ab13922e02324da6655040c13261be45bbed0201760c66bc0465bb1cc5e4de142698c0b0a0781108ec19ee18bc9bfe5d6066059c2d002c2ac3e785a7c393400464fb (by decide +kernel))
    (k 7 14 0x268b7c268d6c83124b37d9a04dbc5ab8293c5885b9305605002f142b7c88ec0f6d16e0a7c079302a1c023c45988d2a58c9368a898c0f2612981678a15d865b120e8465bb85653a3181efb4a84cf142b7cc81194db199ef142f7da4cc1205c2233c8b311b639fdbed26f0b400bc50acf32059e2093ac46436c64fb (by decide +kernel))))
    (k 8 15 0x218bc9b8a8b32cd002c46d8c2a73c088462a896ae542674a0716659a005c2d8cf215ee76b81108ed370c5e4dc5454062ccf2e2c615f94a3005a2d6585fecf7150477bbc4c3159377530ca0316659a005c2d8e72d7856b343bcd0011cedc2d6fc9431593775002ccb3400b11b630a950ef2b358011b93c62b16a65426e7970005996680178a15b2a24eb902311a54b1da6c9f78d062a13745b800bc459e2856ca752046236c73fb (by decide +kernel)))))
    (s 6 (s 183 (k 8 12 0xd26b946f8c86dd639a1ca4f7efcd2526aae4240a0315a37f1727ba512d5ac04aff6aad494c569eed96ebf52a659121a1cdfed56ebc54a6095393d926c168913725a005c2d8d66807cf16239c85667b3485f7c66ba810dbac9549ca49b8a801664b400bc5b1e2856aac0008c876391aa5bfd84d4e25315a7bb65bafd4a9926d57cf65c182e58adf115c4d32c94872926e2a0586459d8c50ad1321190ed72a49cd06bfda50f74e6eb2a126e7f63926e4b400bb1b900230a33db93 (by decide +kernel))
    (k 7 12 0x12926f08b34502f1b1851cda9cc411fe6289b8a8016659a005c2d8c10ac8688ef767926e08b34502e16c708568b4a823b4de26289b86459a2d31800b1cb50578d8e94ea408d16e003f12670b0902cf142b7cc811ce6458ed3689a1137494847bc54a78942a07bbc5bafd4a9b939fde2891370c8b3d542a005c2d8cf2002b04478a15d932179891d72e22cc470ed3727b (by decide +kernel)))
    (s 183 (k 8 13 0x10a434d774086dd7cb141539e2e0235272926e4a2cc9680162be2c6cb6475c423c50ac3f6aad46bfa12b41c949d2893911ec72c2ff70a677a253c40e54d56eb93d8e472b98ad3da9335a7daa80b2d73c5e28574a247593ecb2c0481617fb354a64a20f77ea54c86dd63346f60254b7fb250488cf766a14224a60a1454c86dd61fba5120585fecd52992883dddd7a95327dc2208225caff78aa494e960083dddd7a9539fdb93 (by decide +kernel))
    (s 33 (s 144 (k 6 10 0x4a49bc22cd140bb0150b588234572354a68aa423da29eeeebd4a99fee12454114b2a4c8f78a94e54f778b75fa9539fd9648a81aa5315ba447b04c1e8191eef16ebf52a64fb (by decide +kernel))
    (k 8 14 0x2524dc5400b32c8176010ac8688c964a289b8ab0002cc57c0178a15c2b572a58d55800119fee971406252ae44435d2dfec569aea047b556a4a6095355bae4f789858ac9bb2801668a05c2d8f142b59a541193ef130b15937a5e3b81660f82005e28578d8e54808e7f629dbd956baa62c5a5491fa883af13144de16120598af802f142b6590742321b633fde28575e09129101e23860a75c9ed96c6de89e3ad754c50a03447234712233ac9f739aa655ad89b38bd6a70e468883ae7f769b (by decide +kernel)))
    (k 7 12 0x25411da05b23d4fbe58a6511a9306cb55527160a7590db3b505739a5e1ba877718b7250ef25144cc57c0178a15fed44b532a58d94f77130c40623bddb2d8dbd13c75ac76a1eab626529cd523451688cebb4da2b90edc571a53f5a06447b2595119eeeebd4a9b93 (by decide +kernel)))))))))
    (s 63 (s 144 (k 7 13 0x2325144de14c016ca87702cd1488c847d96a0af16462ed763c591250c564dd17c226302e328f881be4c62cd148b132c47d96a0ad12c563aedbaaa90d8f3a0591b290d1c241864e365b80c30d599074cecb4831960c3a3d0ab9e6435a13 (by decide +kernel))
    (s 153 (k 7 13 0x18c5491377c99d80b3471f1816150b8959188f06fabf0a8e98958ebbe8aa88e4eeac59d03a30550e365b80c30d59829ae02f752a2306592afc504262a0b8c161daf0d18af841c2a8d150f0a04d86a1a59b36230cb118f3 (by decide +kernel))
    (s 180 (k 7 12 0x12d003f1266cae195872059e2d415b25f69b246893ac4643641276bb1a26db3e4186494f150e6314cb6a60b273a6734940b01b2704a50eb118d78f07aca69d58ebb6cb483030c92b9d1eb9440d78b8a9cdaec684fc6b5711ad509534a6134133f4b3a6f5291642816f933c463590db18f3 (by decide +kernel))
    (k 8 17 0x329122030454070c89a9c9450b725001de4a28998ac1e8016396a0ac924a35a6d2a6eae7226aec61b62b01004cb11b2950f72f74a0a80d80b79cd535f204899a2f830058e5a82b7c936349d312b1ee51235ca80d808ebb76b0aa70490d8b044f23044e758a81f464a379938cb38186accd381cf45a8a845d0657ac54419684fd44fe0522731d53ba5baa63b3e7098ad14f2a462078321a0730e58a50eeb602cd1bcab4e02428bf1eea2c46658f3 (by decide +kernel)))))
    (s 144 (s 45 (s 159 (k 8 14 0xa34092a2815aaff66aa7b525355323dd8290bafd44153a5b87f5f2e172e13159290d66950cbb7da6656072ac3c4815831a22321d8a4c9eb82ccca9ebe794e7262c81cde398d73c444f5c110ccd958b05219cde398c0f72af5d98548562c94878aca3598e6770c1d2984a88d95946b3190edb9d2d25f385796405215538d8e582659e78817860a45929810030dae49581ef1d263f8817860a458a880183212b21dae58fe29cc84af1448063b48b05e1ccecab60b52f602902b3d0b157239b1acc7293bd03011a13 (by decide +kernel))
    (s 39 (s 78 (k 4 6 0x22c1e0c23598e5586952a23 (by decide +kernel))
    (s 153 (k 7 11 0x163a51cd0a81e240ac18e1712b624623aef92a263112ac34cc0d531883c9861dbed330255872a23c51a31d76c9754c620d640e76b61d8ef1429294a62f8b810d22f036acc163a54ac0c46295068c60b1d295606ab446aa63bddaab2946d95a9b2d66d95398a953c0d82c74a5581ca88d54c763ba54a80095ee23878e63b4db73 (by decide +kernel))
    (k 8 12 0x1b900674a75819ab0c116e0411a6554ca0609930ce6a205d831c64116623aeda6606a98cd4462a64c35660b1d54ca070a95a223078e636e68b07ca8061a54a8d40ce6c958440b31b2da7e680050468b0782c34a95819cd92b0881663dcda7c97f34002823060f0586952b03c4d80231824c8808eeb63db060f4a80f9d063c5c08c1260c986acc183c13261a54a8d40d17a08c86b28d6636e607b (by decide +kernel))))
    (s 51 (s 78 (k 4 5 0x21297caa061ae6546b4231d299e23 (by decide +kernel))
    (s 153 (k 7 12 0xe49b8aa002ec264005629e04423aef8ae0400784d92e16c60856ca44232adb2da7c0cc00a65a26365b4f8198014cb44c75db3cf11170c0d928df61ea94cb44c763b5672b63002a0c1206315c0800fc499856223c6c769b8596b37b9d2e051b656a6ca9cca981b04d83244c6ca83b1db73 (by decide +kernel))
    (k 8 14 0x10a600f1cc82676010ae322345f0600fc5904cc10af1b1826a7e048211d76f12c9002c26c967922b182159a8011956ed5eac02edf830532c142206356709b18014cbc7820c120636e63992862b26e8b96002f1b1821583c2324588d1928a26e8b90176010ac1e04423c4c513745c80bb0085719a5a9d88eeb63dba5a477203c26c967922b1a6400566a004655b957aecc858b052192b28d66395b0f5d990b164012063b7dcad87aecc858b0521aa98eeb78b209b9640bc6c608568911d8edb98a5e818ea23060a65838f8086356607b (by decide +kernel))))
    (k 7 9 0x8b07c295aa9940cd6d13130d52544552c808c172602b473e539a86b31c64161c2a57091a3281f282500b331a24c847194a553281ea98cd446d930c35672a820f0a572ac3118baa8386636e61fb (by decide +kernel)))))
    (s 36 (s 153 (k 7 13 0x62c826e4a605980d0250602f142bc4478d8ebbff90a3d68ec870f700d59b28a5ab1a454e6aa54db9e2c826ecb200b0a652211e363aefe2915102db0f57590d3a6ca45c435ab35cf12ab500f152b22e511c32ad99ecd58872035ca5645ca238655f7cd10943c36e73fb (by decide +kernel))
    (s 33 (k 8 14 0x2e7882839dac72c5ce4a8458a990d70cf68d6d211a4db5c9d30533990d2931cf5ecb75b2e96b3549a24e9836eeb6d915badf69ee1ad94e9ab39c8de5415a24d5c809a741ae1b731cf5fa4893a7eb75acd3a293c49b92c54907059aa816158d8d54e823aedb645418f575bed3dc35b29d3567391bca82b449ab06465346b86dcedf70922a02b7488f76a94c569eefd4a9b644b85d66b8b163901a5117288e1956c66a973a1d510943c36e73fb (by decide +kernel))
    (s 159 (k 6 14 0x853e62dbaa9df9f80172e13159290cc8a6bd6a8d689f3c8452201cbbfd80d4a6aa7bbc5e175fa95306ddd7e1440579f09a053b1572c1486ca65956f142b9d51091cde1b73 (by decide +kernel))
    (s 39 (k 7 13 0xa5121a0585feed5a929aa9eef16eb052a60a14641de10a6f4cba3050a01836eebf893789a0c0e2a49d4398b34502c28a68d1908cf24563aed9ed22a205af5759d2ffaf4006b566b9c78b0a0a76b622255e1b73 (by decide +kernel))
    (k 8 13 0xd2b90bde3552a1aee8224cf1a5276a25759077d401aed57c74254e9291ad498e785d60dbbafe24dc962a48382ce123405852ab57029a4588f1b1d76db2192067063d5d6434e9f8d65a0d9ee1ad59ce46f2a2257814126ac19184d3a0d70db9c29803f12678d8e94008c29940fc499ee4e84615607b775f151bd28f407e24cc2955ab81108f1b1d76e7214ecb16a346fe2f82aede5422d59ae7881406b94ac8b94470cab667b (by decide +kernel))))))
    (s 51 (s 78 (k 5 7 0x10b178284a04ac46cab56c3554e2118d141281819623 (by decide +kernel))
    (s 153 (k 6 11 0x3193e289baa95384802ec4e4005649e023c4924d9a8059264b85b18215a27808cab78a1494ed6998a62f9237f160931c3c51a2a116ace94419f8046903182a0c73b7c8b1b73 (by decide +kernel))
    (k 8 13 0x93517c1802ec02d3211e215e26289ba2f83005e285760968191108ebb61340f09b25e2c79158c122118215956c52f40c05dbf062b40f40cb06efe400863566294706790a7041aaa70c63bd52e41a8196dcc73adfc64b8a26eaa190e6196a72405e363c59a0ac1e04423c49509549b7d96a6059264b3ca51158c16522c461455b0428998adad46a545316abc58a9970d548b5668b6c6031b96222e181b87001f8b2099e215b29108c76edf22c769b4c82a00a6538669536947244ae444d5dd6e94cfc6c60bb790c19e429c106234c76fb04bd1a82b0ccbc6c6234c679c50a7c10763b6e607b (by decide +kernel))))
    (s 15 (s 183 (k 8 15 0xc81f191678b22c679001582d1a11fae289482664b89318b3848d01689b1e8dd211d76d33b785014a62f8894cb86434688b567294adcb8d88b265c39522c54186434f4036e6ea0b538a9216ff9928a266790ae123405e36305a65a79be118ed94ed6f9d2d578b62229552fe386dcf1768280a53162b46fe2c56f8e190d1a22d599a483e2bea20cb1a52609aee55ebc741554bd3ee20abaeeb63dbc5d3f8828c44439e18cd4a393012f5100306ddd7d73c41462221532e1d76f721462e044acd73c41462220499fc36e679b (by decide +kernel))
    (k 7 12 0x43179378459d80a4500600b552211d77e524de11668a05e3633c856891a11ca49bc22cd140bc6c6790ae16b10463db845b96680173991633c856aba788c1b775b042899dad32c5f14af0d548b566abc7caf0c88962b4642572af4ca746301b73 (by decide +kernel)))
    (s 42 (k 5 7 0x3f20b0c16a5673500de650385cf00c3f23598d148b4699623 (by decide +kernel))
    (k 8 15 0x129afe56029325bac7fbe3a12b37a8d1ac837eb8933848164a605982d11d821ac78538b8112b3c5aa5786dccf36ea0b538a16fadd0ef25144ce14c017090af16c6aa0cd1a6588c10a4a76b05298be255e1aa916acd54cb23297151075e2e29f6aa02cb15a37f160b105775b14831529c31e2c1c6bd9a3b9a95200af665bd373348a99ea4cd75d427c741098f6e524dc26c50b325f005e2d563842b448d08f5bb25144de14c0162a0c0dabc53a8731678b50578b63448246b11d76c10a0315b5aa81d298be295e1aa916acc52a94e18d520cc1838d7591140cb557adb99a454cf527746b933e311b4342643b (by decide +kernel)))))))
    (s 153 (s 36 (s 51 (k 7 11 0x49a4361e1c802c2ad6408d12879e539d8ebbe43784803e482b11186539632ad8cd4aea54a639ca72c62aa3c08c1ab37530adc0689133452a21c0b950ac12c771b98a4188e72bcb18f3 (by decide +kernel))
    (s 39 (k 7 13 0x2a4c064a2873c0398b315e3c802e942b86564623454ab1d77cf691510ad87abad66d91d3046b56639ebc5691744234a975cab6529d87ad2e56c8e992dfe7a00358f384ca16531db6dab84d3a63b5af4a6234a963bfe92e0035bd373 (by decide +kernel))
    (k 8 15 0x152602678115248991c0398b3c40bc50ae111e2518a89cb1d77c174f73ee7498bc51201ae52b9c9160877029511f0cab62af54ffc4420f1c1ce529d815416df7a15118c0c6b9ca531c9d58ed36435aa1c1c33cf091e06d54a8d4737860a024751b6e62a2df1266058a1590db1c2d0023fcb04a49a041503148b0c76b61008ef76ab4ce2df12660414436c608504787be5c4998a8b30a21b6384c8476fb15002dc98058a15d895a9c002823aed8f3 (by decide +kernel))))
    (s 39 (k 8 14 0x1160f9500c309a2de49b205d831c2a572905abc50b30a819aa0449948c475df8c82c34a951a81a3c0c6cb625646236e60c1e94ab037ce83183277023049804cb61ab33c9525508c60b6dfc7ddabd75e052e36d9e165e6df1ecd751488c2986572446587355e0f5e8b526587ce6cffde98cdafd80ef772a4b81429865724465873657ae1d1da9517bdabd301dbee54974a89cc05311a341cd5783d64ba355a6b4f715179c649980ec768b6c057951a0e76a741a0183a3657aebb62b6e9ab9d2dbefb76929bd028d739b1da6c79c643235f99ac1d2cc609a0c34a44d03211a13 (by decide +kernel))
    (s 159 (k 8 14 0x624a609594c61cc598a91c0b09b3525cad8c10acd5820959188cabe8b07c295fab0e17bc68ca06893bd885b815831cac9d008ebb68a020f854ae55872b038541a78b007290cc62990236e719854ae116e0560c70b0cd582011a134ccab0e5606291618ff200460c1e95021618a45863153211dbee15025f2ac395818a458631da02543988ef770a97cab0e5606291618c321df10a6004799b060f4a9561cac0f96c42400b331c223aed8f3 (by decide +kernel))
    (k 8 14 0xa8705bba90f005e2c9669ca6a4e58c10ae16cd00dc800a6232afc64161c2a56caf78d1940d103c5960c66a82d64623aed82c7854ae123465038487031e2bdf805046dcd332b03b57105ea98cd4472b6bd31b0d59830782c3854ad54ca076bd16011018f66d4e8429ca80c463cd160f84f9d2bf53261aaa207a0cca0779210906ee1c26724fb40805866c6630c91f420056e4ce87002942e454332c4667b (by decide +kernel)))))
    (s 39 (k 8 14 0x457203f12666b2059ca85689908e73632c81e4c65da902cf142b9511ce6c751b35d3f893214c5321a9b225ed64443643164a2dc470cd74fe204298a5a9112f6b22551da54e43160a4a2cf876fbf57cc802c8693365902ce546846b95e0b246d58ea36dcd13381f8a15e24ccf320599e5c58e54808cd74fe24c90d718531cc8dac1264608b051670e127439ad4ec31607baede2897001a95c68884b82d6cac5d2a0aafd554467588d36f2bb5d8d098adbab6fb57c52c95333831d6d119694e54e9bd10db18aa1e5446358f3 (by decide +kernel))
    (s 159 (s 78 (k 5 7 0x85855e6ac36b0540e342d64378316ca20eb (by decide +kernel))
    (s 174 (k 6 10 0x1881fb9227180d9014d93c39530836b04a031618b15c007e285789331540233c8b344b862b1dbef122c40b44b8c0682c8c29b27872a6106d6094062c31607b (by decide +kernel))
    (s 42 (k 7 11 0x1e366fa2c429924684bc4ebe109e70fc053b25f3857962ae58ac0104304cbb7dae58fe20dae495e28900c868d1160915166238607b24d14e456b560b230a60a75e28960915166238643b (by decide +kernel))
    (k 8 15 0xf5c40b26622ce544760b2078cd26788b3c50aee3a679011ce6458c0f78bdf80c01e334999ac81678a15a2239cc8b190ec1d3f8810a639b00c8f6b21b218b2215b75e386aaa5c9b0a7df88a59b148d146d9613359e780d641b00dae78810a72bb59162345462c12a4f1c31ed8cdc59014cea884855ab9d2146be1926c53aa5c43a298b363fd09a53b1ad88d204db6594f00135ca46b20db2ade0376baa6562cea14808918f6c66e214cea8848178649ba8da2782df554a836b55e075b65e8cc0521c8f1c5a9d0614ed65462c0f7294a45c7880d54a9218b21a45cabe4c7c321db73 (by decide +kernel)))))
    (s 147 (k 8 14 0x395c6d3108d2a3505339a208f15387cae3698846951a829c281e2c11c321d8ed14af31205e19d546d3215f724405be5c63b5794425b5b1129970db2bc3a12d5c512418532532e1dbec93458b20298a5798902f0f13aea364944b502c8c29a2642f3c68b55dbc4bc4eb2532e190edb994da2449ab560b230a6034164675aab5096734470cab78342baa9d33ac591458972ca88f863cc53378a91ee464d5caa73951ae578653468a9a13 (by decide +kernel))
    (k 8 11 0x22c1e09930e13e74ae1234650304dffe55e990118670ee42b68197a92198e329473501940e558709039bc331d670364cb20238ccab0e152b39a80ca06881e2cb06304991011d76e32952b0384c986092ae232ca4d1644d002332cc63cc3f6092541966969de433181e035783792a1dab25a54e1919338551098ec74aa296020c2b44e1c8389501929915ee284667b (by decide +kernel))))))))))
    (s 126 (k 7 10 0x4ab0f5ac2cbaca1fc256a0b2840b52b61b77bd603f56382142344b2a41fad53f4749524087a8c96c9fd0f924af1d0e10e164173c398b30cb5f79e1b2b734543c39ab344a90972e18172be1a8b2a5d8f725487c9663 (by decide +kernel))
    (s 144 (s 63 (k 5 10 0x9823b24884677a2a18bd00ae3058b882c98e14d75d256830c89dc6289106c3 (by decide +kernel))
    (s 159 (k 7 13 0xc922139dfa396c19d8b854bc438c162f09f38525660420f16c21e5446c3d54489ceb8553b17ca978871eacd1b705aff51cfa7386b5b8508385c4a88d8637bf543a5ec295008cb3658a85d280d2c68c65bbd51562c14eb4c887196d309421066a825446c35a608519066862a003343c7de26c19c3223a9d8a5a8499e50264438fc66db (by decide +kernel))
    (s 39 (k 7 10 0x2dbab4144168a84adf383432adea10663449de81c08cb2142a4d8540665b0c46b1e0a75fe6492f10e32db89318841faead5a3065b0d69ea81e841ef9c1a1d41883319aa5619448d62385cf649832d865bb (by decide +kernel))
    (s 51 (k 8 13 0x50ec5e091510b4029069580d5184d7b8f56bd06c3064f12f2a35a2a162359a84434c3fc4f43582a73319aa80616473e592adf99ed1cfc96536578734542cdaaf172ae54139ba80d51e37ac6f6ea812fc5708186191190d37f8d692118cb7629c3829d62358bb53271acd7480c6906aa9c121ab56c3d511ac5829d76a64e359bc40069072a378923695356c315dfedd3c83a359f988d26dae539d59253859b74b92931bda28062f050a07d80a4afd5af61fe49b01f2560c6e94542c460dbd5151075ce538c5da9938d66f1001a4180dda6a61956d69c28525e2255d28301b2488c709d3c32e49ce866db (by decide +kernel))
    (k 8 13 0x43bc295fa990061ca88d529b50b1a754e6638ca28061c2a56aa230ce90d18cb76aaf4072cb2d42cc669f06bae92bd1b15a49ca19b6c86a5f64aa54551215083655ba68b13441c42d926772d4996428d77eb75924d8a1c78e962f8489304a98225a598d5a0571a84e7438ca2a0520414834ac13a206c92de8331c2893adc08f150e193211c264e361e1ecb6c1226aa3850aa0834adf3801d1b25066385924475b811d6416bd065b66721e64239571b0f3f637b (by decide +kernel))))))
    (s 72 (s 153 (k 8 13 0xad35d74592ac06b851e31fec5ea3549a064c9ae0e0e5814ef4ba1de705d164ab24b851e3c51cfc5e818dbac048a7fa59ab1c4293a1e1eef2a9c1dd164ab54a578d1317d2a9334b5206e9400969743cfdcaa9702fea6b94983ba2c956035c282dfa6d51d5c266b42f186d2afa90d5411206cdba004b4ba199eef22b83ba2c9564970a3c6cb5fba1ea5c329481b84a125697439fd8ad02f2a8467c1dd164abada6de69c28f1ca5d2fdc169ced49a650361921eb0e1700312d2e864fbbc8a88c1dd164ab2de8842f18654ba061c80d2e867fb (by decide +kernel))
    (s 198 (s 63 (k 5 10 0xeae25447475c8d58221ee8d6d20cd1cb36a46af0629dbd48abbac4d1cc9e849e3 (by decide +kernel))
    (k 8 14 0x1535ca4c3964abba4da0366b70a3c70a5eeb05983561d24008e862ba90a3db6139ba91386ae8699d3dd5abb04583f5756be890bbac86a2ed6a45580d9bd32e384a8fc79fb4ce1ee8b255925c28f19ac1eb94acc08053242e361d0f0f62a6b949872c957749b619adc28f1aa4d5af37da0604996972ae49ce8667b15d4850a539cedc4a6d42e2ba54065b5743a515e1990410c1b65c8abc5121510fbac9263547ca8cf01d22b8fc727b15f5ca5ca7394c9e9484d5d0cf6ca91c2b4b1ab04419a3986af0709b711ad439f71e2d87e78b35a2a8fc629dbcb2a5956e921a85dd64fb (by decide +kernel)))
    (s 207 (k 7 12 0x25449ea2a14cd772a2795abda9122cc7830cdd689722ad5294f789014c197e3044b4f0bd53a59590d522adf22436f546b634e6bb6669b74630e9406c4e10f9dba7a56cb62f37d25b5743 (by decide +kernel))
    (s 180 (k 6 10 0xafa866881449a93026eb8931aa9ffccf11e0c8695619bac5367a53de0a658224fc6b940c17ae72b2a74d85dae04687ae52bd1aa492dab84c8e1ef948f726d63c90b724e743 (by decide +kernel))
    (s 63 (k 6 10 0x9535c05e55131e0cb255c244865e315a194ad2c48194a6ae92e0411ee920b9de9b30c2534c953a1ba6eb (by decide +kernel))
    (s 39 (k 6 9 0x2a679ae02f2b2a63c1dd164ab4cbde2432f18285f94554970f7a1392735ca5e6a85b5743 (by decide +kernel))
    (k 8 14 0x548ae0527ea6bb2c95619bac0680d9adc28f1c6528c1ab0e544743ecc2d7d0f010d2ad26a9fc6a340b8aa560ee8b25580d710951f8e32946292e1878a149c11d0ebb609ba2c956035438f19a428529ccd5aba1ce6c552b0f74592add255fc7194a30cb788c800461961d0eeb66a07506394ef7023b5b47c054c356787b6c8914b81715c1866eb2a84d9e95e37485f94552993e5716c5685b578b61439987be5247ff242dc939d0e4f60a60d70174c98c1dd164ab053095e37561b7b5fe1d48f2530326eae3949908e873fb (by decide +kernel))))))))
    (s 63 (k 8 15 0x3e496a331399e59021aec55e9c8142b11a3dd96a16342732f0689c572c168932aeebd5ef053065f8c46ae4e9830c1a991eb0532e860ad983c284e679ae026d91399f0b66ffe230ae54c783f51572cabd4853de2a65f8c46f9ec509d2cc1e615efd2cc11ef96b30c25311a849454e86d9f57aeebbdd82964c60a658561fd455cb2aeeb5214f78a997e30594e91d3061894bd66543c6dde414c60ee8540050ab9655cae2d2dcf5f8de6c2a5696b93ae648594d7a328ae8733b (by decide +kernel))
    (s 54 (s 153 (k 7 12 0x65a0704399074aff10a6bbba4afb3e32b1fea14550d968298501ce94c6564348315f09f1c28835ddd2566a80111d0f3f70b745f80e2a07501cc2fa57f81fe9aeee92b34f8cad72851543c3d8a8803821ccb3959074af35d75e12b8532c54e21715439fdea614292b8501864811ef50a65b918e13a788d42e8667b (by decide +kernel))
    (s 189 (k 8 14 0x2a05d4b9ae1573cab75f1a25eaebd9a6fa2b153885d0cb224f0b347f15fa9f1906c12c98d498a9aee1375ecd37db94e217154305ca05600395724231bcd1a20c57c27c66bae92bc543d29930c88c86b8e879fb854bd40834f8ba01a2a480c7194a356190d1198a1e1ec6f60b94593231c2dd00c83a579aebaf0959a42b2a55ef4e6293064e494d5d0e4f7a965b946334dd78019a4d75d427c695ca810c92ae3949908e873fb (by decide +kernel))
    (k 8 15 0x1515026a5cd70ab9e55baf8db2f575ba4a82b29382a942ae5b57437490d12106caf84ea4837e3d4964c6a4e152f35dc26eb8c9a9e506c330228663589b7ce67225f07a68b91b82f344d80a6aa4560eb95ecbd6e542abcfdc2a5ea1322344a803fcc958951198e32954970c335a541198a1e1ec6f60a5937f964bf66385ba2bf8ad37d80d46955d656095f75e12bf55ce56294e62a656129c9aba1c9efd52f512a84238796c08dac326404cc70b74030db0a8583724481dc1974333dea6152b101923de9c8c8c62ae795fe2e80689aab1c9724a6ae873fb (by decide +kernel))))
    (s 153 (k 8 11 0xa9ae02e1913caa118f062a1575ba40e602a133b9655fad1e24c5b8497bd665e304a033bcdd24ae08d586f34bfe51b88d4066b53f00c311d0e330d1d86abe74ac4426839197e50b31c2a12f4561aa88e540b925420c148663cfdc2a12f868ec3951a11924b2f435cae9649222cbf342cc667b8cc2a12b4561ca88cb281f9a951ad1365924156b2242cc73fb8cc34761aa88e123495c268027c5032c32e598c9f65bb (by decide +kernel))
    (k 8 14 0x4583e568ec3854aca68d1908c3387200b968a6598dd60f8543a84aca6bd1930c130b962932f948663151a3211c28de87509794d7a326182d3a0d1908e10e49014a88ec18f3f637b95f5021aec1483ea95278374a20772cabba94d9e94f79978c3682e0ca6bd4574972d53297047b32e8727bbc9afe13c71a2a107c5549e0d1224722aee952094adef32f1a670fe50b84da440332dca8667b95150ae6bb45019f07c97da75d82ac542aebd4d125ef79978c1dbfc465819395f3a87188a1cfee15451dd406b9a391ecaf59f439a2c16535e914cb61c2a84ad54c84619c3f94248609964972cc64fb (by decide +kernel))))))))))
    (s 90 (s 126 (s 84 (k 8 13 0x10d3392dfa54929d752c69cd153c7673cae5cec46331ae58b90f2e5b0df6dde67b4871cb719e486b130e40ccb0ef68edfacc7a301d2d9eb9a1b9c12c069ca458294a7f43cfc65cd0699c96d2d3a2d18e6282538fc655e8d63f88cf9913c574f1a71703c55cfde79fa022dde2cd3735c913533180c864b50e17d025a43f28c24537ef1a357170324a252829b8d6bd493315f58f3f1c28ae452e76da8f3f553e677e3f5b3b4f9c56121769c2e1b00c297a3b5fa1529fe899d8110c06a3 (by decide +kernel))
    (s 138 (k 7 10 0xf584b1dc17701a4d12e3b40854e12542e66a55cab318256b825062a55c654f26f6a94e1faec6a925c19a58749b3e865cfc64a0e8c940057ea534fbfd68719b634c836598e92079485696b4fc6998a3079d1a42a4fcf280729c2e5b18381a16a3 (by decide +kernel))
    (s 66 (s 147 (k 8 14 0x75a3964c6146be385e8b80345842b35f1ee4c62af45c019e6c968164c70856835cfe3157a4bec80649b55abc03d1f0c4c57c0071f258b7540f950d3230a68cdd68e146be3dcb918e125c01a28578dc98e1260b8033cd820782c4f3244e362349b79014c542bc00150af0032773fb4544c7e02805eef973244e3623122bc9014c162f992271f258b01abc0a7a5bf531e0064ecb681225c7c962c299fba5df282c4c171f258b44dbc80a757b46607b4545c18c28768ab8fc70bd170064b4210acd7c7b9318aa5f64033cd92ead0d17063842b1da393238fc62af497d900c9378db (by decide +kernel))
    (s 165 (s 171 (k 8 14 0x436ce09732c98c18797ac123a00aec4840b70c4e4d52c70e254025b231a28500f0a9318dee12e031e896c8c631b842b9640b05c62a5c62cb7679b2c81e0b1305c689b785fae405362466eb070aa0a931aa69589853c6a901896f947680d89c137ccb138f2dd48bf561d2b1784c053f190ed06f5f94835ab3541bd26612e40fd4078619a90319e6ff20b0c5295c360b90309ad564797198c9378db (by decide +kernel))
    (s 51 (k 7 13 0x26a1ec171e836b91031825dc94018f321441bd01ec77bd4a91a656134b8d5bd096f94029dd2558a90ec664b9c25141d82e2cd806303db9325a01460d7c60156af00f620ab8ed6b1614b4d8cd03d880b8d8ad32029d8ed1428c78019fb2c81f0ac4e17ef9040298ab8d8914c05780169b450a01e21600031e7ec0f68cc968421598358a4af1aa40751b (by decide +kernel))
    (k 7 11 0x1f9754afd680061c2d5ce80c2e40e15c81b9f90cc74b094ac16972065904866384a5e7961a0d0640d52631dee57504d2e356f425bd490d2e7568971ab7a21db93a584a56ea82065920633c937ccf967961917821d926f0f68ac74a857521c0cf200c73fb (by decide +kernel))))
    (s 174 (s 159 (k 7 12 0x5a53506436c6f409733c91003182d35008321b637a45005ccf24400c769b18f92d0842b005b5c78cf200c679b450af000f200c6134e8947a85fbca9632e10ec143987a19b632e096fc6a51eac17267649b450a010972c78d3244c400c751b (by decide +kernel))
    (s 171 (k 7 11 0x2121b632e164c6a9800cde886d9cb9aa41c8c66ac4440cdead3631ff5004a01462962ee3c69922e200633cda3e395894683406a944b536a05c9c6632db09038537520058ab8c525c62c876134e83b529bd10db19704b68b5eac664b9ccec9370e648607b1110a6835c6c40953c240e437495760b825b854f092195582e10ed12ab05c99db93 (by decide +kernel))
    (s 51 (k 7 14 0x109b05ccca0cb200c62b07f2b33354a68809014f1b6a9061d10f61e812e74ae400c625bb4a1ec3d025ccb200c733b84d82e665065931c26c170d5065931e36ca68310f61e812e65931896ed3631f054e40aac172126941d82e3a6018c0f62a81eac172676e4e10bc54b824c72a00bbc933b151b (by decide +kernel))
    (s 27 (k 7 13 0x1350e436c60c05eb2e22e4633cfc36018f45c2c8031a66c8e887b0f45ca5720063ccdaa4e887b0f4097331be58083918ed3631b8466d8de8b90a41c8c6134e8f560f25cc87649b86c3d172b6f96020e463054e090caac1704b60a9caa1243b05c21db93 (by decide +kernel))
    (k 7 14 0x8a15e00164018c269d10f61e8b9b972006312da2857841a032c8031e36e1b0f409732c803194d43d87a04b9964018c4b70aa00164018f1b769b18f94d0621d1b1bd025cf7200c679b09a74438cdb1bd025cf7200c70d87a04b9ee4018c8765350e336c6f40973dc8031896c9370d87a2e12d918dd412195582e096cd22a43b05c21db93 (by decide +kernel))))))
    (s 159 (k 5 8 0x1d48f07a1085600d58e294afc699458b220063 (by decide +kernel))
    (s 195 (s 27 (s 150 (k 6 8 0x52f45cdcb11118d0682633cfa0d04c6834131da6c525c04c799b18da0d5498dc981ed06ee4018cf3e8377200c68377200c769b84d82e6e4018f33631b157ab05c72625b (by decide +kernel))
    (k 8 12 0x750aec4dc91016e189d42bb13724405b841ac5824147844b80063ccd8c6c130a09487e0936ea542a43b0b91a1737278af5edb2f010a70d87a2e164018cf36334029ca8548760b8e4c4b70d87a2e1e40383184d3a3d10db19709365350e8d8de812e67922006318d9a61243b0b91a1737270d87a2e1e488018e17ab1992e6b3605918dc9c28d8de812e61b7418c63607b86c3d1737200c6eb092195582e39329a87b0f45c2c80318c6c4b769b (by decide +kernel)))
    (s 153 (k 6 10 0x9a7443d87a04b9964018c950f61e8b9b900633cdc2f563325cc96c8c6e4e1b0f45c89b02c8c649b (by decide +kernel))
    (k 8 12 0x2daab40b6270085386c3d1737200c679b05a82c3d1737200c649b450af05931a0d01b9314831e8b9136c8c6297a2e44db231926dd4a854876172342e6e4c876297a2e6e4018c52f45cdc8031926dd4a88585c8d0b9b9386c3d1737200c70d87a2e6e4018cf36ea2af4432ab05c7260b4e887b0f45c2c80318c6c4b60b50f61e8b9b9006334a1ec3d664b992d918dc9a285780059006318d81eed36297a2e6e4018e125c31092e2a4c649b157ab05c72643b41a60f3e834c20ddc8031da6e125cdc8031e66c636834c39303dab3 (by decide +kernel))))
    (s 168 (k 4 6 0x7a80460e01466a03c70b805c88663 (by decide +kernel))
    (s 177 (k 7 10 0x131aaa34490cd7c70d87a04b9d2b90031a2c2158035f1ee4018cf370aa72a1521d82e393058b853540b458b708cc4b6880f00a8cd4818d1f07951a0d01c2e0818cf360902500a335f1c2d6218c9378db (by decide +kernel))
    (k 8 13 0xd3992e759518a90c970f61c424e4004b76b4b6b8b3d9e6c36eb5bb21d8a4b87922e231a0d3c9118c876292e6e4018c4b68355263157ab05c21d8abd582e096dc98a4b889e231926d59a28500f119f2a1a0c64b4028078d531b93450a01e233a0c68cc10547e117418c6360981521d6d0041466be321da2c21580f1b90063ada014e2af4432ab05c7270ac5d56af00b1571f258b0a23325538035f182e46318d896fd7c0044028d131a21403c02a32db538c649b07c02a385c10318c6f1b769b (by decide +kernel)))))))))
    (s 147 (s 57 (s 78 (k 6 11 0x215d3433531803533d00af0006f7ebe0d4c6005766a67f000ab68dc57c00f5a1e000dec57c0015dad3 (by decide +kernel))
    (s 3 (s 132 (s 42 (k 4 7 0xe50a0d78522d89c00 (by decide +kernel))
    (s 0 (k 8 14 0x228578dc98e52032dae0d40b150af0004b63b58809c07ec542bc001bda258809c00f5f0600096c76a2c58138001fb44a2c581380037bbdd9e428c402703b5162c09c0012d9e428c402701fbc9dcfecf2e292e00be5cc91006262a01c76ac58504b7cac41500e362cc85315df282c4f3244e3b562c2837bf5f06a6300790270006f65b58809c0015de4ee977cb8916c4e005d6fd7c2a4c72901e648a102d162dc0015d8ed840b458b05c61fb448122c5b89480c6f757b (by decide +kernel))
    (k 6 9 0x332442a05a2c5b85480d142917063f09901a2409162dc2640637be5b522d162dc264062bb2db990a62a05dab160b8c3f679b (by decide +kernel))))
    (k 4 6 0x228578dc98e1262525cc0679f (by decide +kernel)))
    (k 8 16 0x5b46ba35b98845aa40b7520c5b84541700799d5ac422c926402d069062d53e771ba970061fb1da35f56b108ba4d9016ea418b702af5292e60315d9e48a1469baa56a94a01956cf3e5b46b9152456cb02dd483170ae35499c8ea153145cc0649b1da44ea05b138754bd1b2c068cd14c8170ae344b90b37970284db0ca569619e2c0669529495322ed448d45c62d69a285782c9af16631523c24c28e525cc0679fcc8ed22dd4c016ea418b2c99fc38d151292e60324de6489d40b458b8571baa5e8d960346625b (by decide +kernel))))
    (s 30 (s 72 (k 6 9 0xb24794c2d3271605ae5c72923a6d26da2848d97a5f100f13495322f14b8c5a329e202dc0022c52e3167fb (by decide +kernel))
    (k 8 13 0x22616f1e443402f32440189ae48868e385a06000531c82a32e3172985bc581e8b0ac4c69d2641174b7cbcee344b8c58abd2a6e8b980f1b68b08566076b8f1803fd96d1ae445902e15c62aa18b0ca55900d12c5d1214dd40b15f3b8d150c58aa5e848d960312da258be6429ba8170ae3b562d32848d9603c6d96d1ae442a05a2c5b80cd900cff68ce158b8d72da45c2db2320161b7cee31550c58a91e12898d465c01e6476916ea600bdcb919e96f978dc62aa18b152394d7a44c6a32e00c4b649b (by decide +kernel)))
    (s 72 (k 6 9 0xb349e3c0b5cb8f14b8c590d22e525dd4264d7ee443019669205b81cb164348b007fb44cf4b5cfe38501a13 (by decide +kernel))
    (k 8 14 0x25a0ea15a642bb8f192f1e6384970078a8b0ac4c69ee40b853045a2c5c2b8dd4cef45c01e36e1300cb4af7b190d2e78378989eb3fdfaf800834818d09a2c215f8a572e2318aca4b980d1610ad12e3c74ae4b9e2cc62a8bd7292e60312da2c2159af8e95ca26a93571663157a9497301e36d1428d7c65931803fd9e6dd610ac33c7b072319aa2d120a7e3757bcc170068ceb3c424c41ae5b48ba4d9016ea418b8571f648e67ecbd65c01a29a54056890a38f1ee4c62bb97acb80312dc2ba687b972318042649b (by decide +kernel)))))
    (s 57 (s 165 (k 7 11 0x3a877754ad15d4b80361c2824404a381fe648486b63023196d605dc0e40163f8ec6a041ae702cc7ca014667bd580c0bb81c816df1bad09a03352ae1b19031828a5e0029b10128eaf6090a5f1f280518a408c73fb (by decide +kernel))
    (s 159 (k 7 12 0x20a8cd7c67900633cf82c5d320029d240b7520c5b84c800aeea418b85a6402dc10ed142bc224c62a5c01896c151e37200c733b24d824114078c132ed4a374d80231d46d123b40604e314b8c5f2b138224c80ea369340ac228518f0003f6ebe0c001edba98f00093733b3541ac5a510d22d320321dad3 (by decide +kernel))
    (s 171 (s 72 (k 6 8 0x5240fe50a00d72e3c4a845a0d62e9207a215c062a01c64348b44b8c590ed14bdc20d62c8a140733b (by decide +kernel))
    (k 8 13 0x7aa0d019af8cf20146895cf1683406633cfa241f3b134ca0d018537562c54038dd4a80b854c9118cf2a3157a2e00c8770bcac4a3dc98c55e8b80312d83e37200c78a5451ccec9368a15e006e4018fd7c003503c818c5768a15e0022631bda2857800b931c63450af002b6e918c5760d6fee8142d6972631bd806d32342262708bde5c01956cd25c203b40989470b5bae9096bf2249231806c12ee6a55901da04c4a31ede648989c622402c0156c8764b4028d7c7b960e46344ce8bd65c01896c5209732a04876aa399db93 (by decide +kernel)))
    (s 72 (k 6 9 0x3d4b693335b1e26402dd2154920e099ba6c74902f1b68937b5b18124d12055ad8c085772926e240ab5b18107edd215600893733b (by decide +kernel))
    (k 8 15 0x31fa25f1fa870acb69331c952802cd54ac751f7485133102ec02472e1510d6a51ccedd2144c02b1ab6e90968c6ad42ba5a5c98c576c97a2a1507ed92f4542a1edccec1adfad215d2cd31bad6fe15ad0aeb126315dc2b7a15d2e4c61fb03d806e154164c601d215881762a370aa0b2630133b2adc292a8cb26341a0312db938562e88d0880053a58262c171ba950168358ba245080c29a3d951b160b8c7254a00b12dba71fa870acb693345af405dad8ea360f82551ee5c8018e67649b (by decide +kernel))))))
    (s 171 (k 5 9 0x1134a35c8989c30aa31ae440029826140160964818dc62aa18b (by decide +kernel))
    (s 51 (k 8 13 0x3950ef4e95e58c12e6e9b0046387ab290826b56797acff70946c60973e57014418a408c607b750af00052046387a906b5794840bd67fb054e2a432a04685cf32a56312db9304822a3f02902318241151f8148118f3f7ea01478148118ed37ebe003a6c0118eeb6036a72f02bb11d40b1571a2c59fedd4c01f0ac4cb267718666ac9c05341a418b12da333485e40043e33c810051ba6c0118cd21790506be341a0374dad8c08c625b24d8af8217384bba8568915718026639152e6a00b352c90d126752ec751b (by decide +kernel))
    (s 63 (k 6 11 0xc5a2798e0873854ae006dc0e440c7f9754ac1f0c329a5c81964818ea36292e31e152b41b0304b91031b93fc82c3854ad06c0dd20560c68cd1155005c2b8c011312d3 (by decide +kernel))
    (k 8 13 0x3f2ea95a28061d6d1490e2a06e94cd8c08c7f9754ae14030cd4290374815831a37fcbaa570a0186ab548840f96c18dc9fe5d52b4500c309a0c2e40dd299b18118ea3607bfcbaa57cbca8381c24b8c3749ad8c08c751f84a5e8a01863b4586c81ba6c0118c937cb0ae362224c80d69e36ff20b52b8500c3350a40dd20560c68dff20b5e92b8500c341a0c54b538192f1e01c8c751bfcc252b8500c309b0374815831b9312d8a52f3cb0c26f140d16b072006305af497f2b0f7303dcb000e46312d8204b97191629718b5a62a078429b1116fd38dd58b0224de1eff2c0d2a12b04a9c840d12c400c73fb (by decide +kernel))))))))))
    (s 84 (k 8 13 0x48d53c0e5931e077a4dd894f1203e8cb9c0d80e761e7b1fa92429e33055964cf0132d7e27e8c603218cd54905ee35b657957d82a72b4668f3122e6334296715b71d3a6bde8879fd60aad07a72912c133f821cc131ca40e243c81e8c5ba072a12b8c5ba0721c16a5a8c32538c74cfc3383704a85870c831c7a5ae432e1ab34f81af8b9db07a5b33fc2c1e3548332095e21999a63f2fda298e67f84b366a8e73bd1a6486034db67826473588f0ebaf3cce9d07bc80a69b4abd9d53a320758d34cfe74f03016a1dd0b55ec892914f39d8ad5a615c5623 (by decide +kernel))
    (s 66 (s 147 (k 8 14 0x126889bc5320e8ea97cd6bce8b723462abf7234da3673991893058baf7aa557a625c2883ad114f8c4a86c9eb3156aa6c51ca4008c29ee7af408a84ad7b8a4d80abddab35da91db6c16af44d9ce64624e144b053add50fe15267f043551ae004614edf78a4d11626b074b8869b4bcf93228b9ce658aab9c9b39cc8c4996d5ef55397a625c2883ae148f895603546202981ee52e794d1f462b07750190c96c9d4c8431b1a57e334a85c95288461582e5d46c1692aa62fa1e8dc8142b154bdd46b9d75eeea6c9014ceacbf18f3 (by decide +kernel))
    (s 183 (k 7 12 0x8aeb43726373833adb142725abdd470794d0d5203d1a667f6e4ce3342bd5e6b6c6a3818a94ff2acfb9ec1e672488d42560321e240e4733b966921b45070608e92a30ad1629d60e35c92e5d7cb200a634ac55452d3e60b8365a35e5d97e3 (by decide +kernel))
    (s 171 (k 7 12 0x2cb1717660f4069c2917140aa1d48695d6629c8b24301fe528b6b130d06f8504206990afb401c08cd588891720198c87649a235daaacced48c49f2de6d3f89d234c53b5af319b550ba7bd312f9588eb4cd4e9a46cb454ee30483781185312d82aa4ce0ddc6ea220f4346e40b6884ea02b4c8d267c8669d3a5be44db13a614ceacbf18f3 (by decide +kernel))
    (s 51 (s 138 (k 5 8 0x2ae706eeb07a00346e4ea0b4a944230ad57969809be5a574b70597e3 (by decide +kernel))
    (s 156 (k 7 12 0x94b9d14068dd4c0021b902270ac66d87097d978f33e053046e3c6ba6dfea65aa4d0379920d92468547e6f366a146b2cdd46db2c35869b3126295e6336ce4414c15a84b4614c99d625b454501851298f36d0c2f1ca44733b (by decide +kernel))
    (s 165 (k 7 11 0x1658b4f3cf17ea34e148117142950ea434aeb2e441331580d1b9c25cd2a02b41a54a00b749b746464cf12163dcc53a4698011d46dd3038ff51a6891714e91beca4806eb73d21a5625b (by decide +kernel))
    (s 153 (k 4 6 0x228520d500354f8e1fa8cb8cc7290023 (by decide +kernel))
    (s 18 (k 7 12 0x1c9d4e6db66bb4bccd480536cf2449ce5ebd5097cac475f2ee5c7b4bcc66f823a8b5a55853b4db6414d99991893864ed56179a220ebdcb1097398cbabd30747f5853bad926891906c127397ae2596d361d66bc78d0176b5e6880d51e255853b1ddcf44bba856ea540580d904cd15e48b1c22411d46db26b27b16dbe5da70bcf920bd312d11075baba4ab0a73fb (by decide +kernel))
    (k 7 13 0x34d819aa32da23bcb1086ab6f2bcc0f19a7cdac55c6c50a2189a36b4ab5014ed375b7caa7f0a7cfd62b4ce0dc894c390021dd6cb6da640530446d663703901709062e8b659050ad53e3257200439fddcf44bba857aaa01218e4c9933d52ef8956a00b19bb442458cd468004751b (by decide +kernel)))))))
    (s 159 (s 156 (s 168 (k 6 10 0x4b4029d406995581b0f1a31423308a14ea034cc061e3d5a0411a263bdd824094028c946f7af1d64808d131e7edd2ea1593292e00b856023b1a5b (by decide +kernel))
    (s 204 (k 6 9 0x33428336c739aae92758cd1c8531db6d979639cd57493ac0f739abf1579d24ebb4ed05312deab968d05d2c2b55b2f18f3 (by decide +kernel))
    (k 8 15 0x3f294c156070ac046a931a658404446898c0f7e3448e8d769798504b60ba98f2c982a45b074892214fc74b6b72d5d18d55c9be0adc882662bc637b07c8980916c086d8f190ed183b011793196eca6a0d8035bd0283344c63db03df8d12c55e6741412de96e7357b6511266ccd76979a275ba900a6292dac5b555ba4d99aed2f344eb34a82014c0f7c9b16df55a259aed2f344ebb4ed05312deab902e9e6f82b4c8d5978c79e4ee7357ba4d99aaf344eb7510402996ddaabdb2243666abcd13add44100a607b01b62dbeab44b5e2275da76829896f55cb46856ab65e31e77bb (by decide +kernel))))
    (s 138 (k 6 9 0x114039c1d1b9028562a97928d7e34eb852cbf183a772050ac552f251aca6af70a597e3bdd9a83a372750ad324a358edb2fc799b (by decide +kernel))
    (s 165 (s 168 (k 6 10 0x1d3ba40056e4636cf2a18f19290fd61485cee140b2658cdb29f1b011e96e17cf858af0b03910cfda661586ea4206898d1258ac4793b (by decide +kernel))
    (k 8 14 0x1ae872050ac812d92578dd42f7221cbb5e3cfdba98f3c94c1331da7445b0250db65a578f4b68b9028566342bc793bc55ef60f3b555e676a4689d60a6dff2f0bdc176b0a799b04898b98dc0e405a25c7c9125e6d6ab58b01aab482f305dac29eab9028564a4325b24af1e96c36e160058adc8867ed32c1d4840e5240460c9c818f276336c2258b6aabdc8d36a47493ae16af0176b0a799b03d96d70c56dfe571b4bcd72c5d7b9e5e989689d649b28571880a625b (by decide +kernel)))
    (k 5 7 0x1ea834068a140146a94be030f1aa5d254e88808e152f62b491c8b0063 (by decide +kernel)))))
    (s 156 (k 7 11 0x2cd04406ea15aaf8cf3c4446341baae41474d32f5e64aa73e31ac14198ed6222e23181ecd21780208a8d3237bd78d541823448031d46d172a0592003050ad3237bd78f7200c625b (by decide +kernel))
    (s 165 (k 7 10 0x3f2ea95c28061aad62108196d8bc808d172319a834346ea15b91290cd7976bf190eff2ea95c28061ba5040ed6b55041b1588c1241c8c751b05a0e8dd42b722521f2b136bc625b (by decide +kernel))
    (s 18 (k 7 12 0x19b79d7a6f9acd9a44586cd4176bb6d9268b9224e72f5ea84be5623ac540f45c7b4bcdd429da6cb371f021e56b308a14e57fb053094ee876890a9dd6c93456df41a6c9024e72bcc158b81311d7396212cd36951853b1de225dd6af8646d5617985111075a0d3209751b (by decide +kernel))
    (k 8 13 0xb1b6df19b67bf5adda222b36ea22c366a8a0346e40a15ce7c61360e608769bada7de17cb858ad3244c5837221a7b88775b058bee4880bc50100a7ebe36b41ac5d16c1208a8e72e3c6898cd733e36b11d8ec1208a8c3695085978d26815831a29a5045623a8d8a4d4ab505b4463b58843058b825c80b5c8d089c68a2030a2da43c7b5f258b4448a94053b4d86d3ce0e142a2b7259a5421dd6c162e5902d10a7ea4be3dad06b1745b04822a32da43c78a2374971aa418ea3607b (by decide +kernel))))))))))
    (s 138 (s 119 (k 7 12 0x75bcb68b2e017948171cd157efeb2532eaaa5ce907cab2ed26315b07052e66a5c060d3b8ed8ffeb9cdf67efa2d79faface6d06957ebd7dd5c741339b3074d79da6cfb498d9814f3217a130c97ea2cd9b66dfbf79ce8acdbf79f399d035542f1789e53a3060b0ad4b (by decide +kernel))
    (k 8 15 0x244956b1fce4ae731d8c5566f8cc85ce1432632ad169b05904c42da1fbe5826219ecb6a5380157be570024f7aa4342b71a9407a1f9983e8c964f157a236f9302b31dd4efa6cff4a829a6d61fa8a98ff4703a52e6e26768be21f5b630ac168d2cf1568f0b4c94d3ffd969b6c40d1516ca07a3bcc1c2b4cd9e99b2a26208f4c74e6cff685f2f12541c19e0fd4dbb6610ce0c576b5c69c685f27b0cb64ebad02b3667fb2e6aa140dc45623 (by decide +kernel)))
    (s 147 (s 57 (k 6 9 0xe45497c763858541e82e74b67f9cd4c6558a8ac0dd2670190e15101a8c12098ac16a1213d62b02f9552d4ee908699281fb931b8fd40623 (by decide +kernel))
    (k 8 12 0x12ea8960983f9f52c0c7638494c68cb9fab8d9cc97aad97e335319563b58bcfb50be2bc0a3f5cca2b8c0616eb552541a78345a24581f2800ae2b11a67cfa9118678f3cb9663dc99d46982e7e20799f1231267e4a8e977c90a1530190f544f25f386d8398ec70b0a83d05cfd53365e3305586df58af028fd732030bcce0e15d50b550ae2b11baf9cc0cd1bcc9850372157235ae54bb2a00c862bbadb0725556a327e304cbe812e1500ae8cb9fa8edb3fc66a632ae163fcf042f8af028c5672e0061799c1ecd2a12d965368b8ac4739138678f99a6f9cb31a0df1b931c0ef321d71263a5dea4a980c8619b (by decide +kernel)))
    (s 156 (s 57 (k 8 13 0xf541a03a5f1ea902a35b198c920d962971e254b5183992af05384f5c6c131fe50b11fa92f8d069001c2b1e028d3253f4ca16230c87792122a5c58e94008cc607b05ba1a0295609aec142fb3d8a88c19642a862a87d0b281e30fdfa8054b1fc68951ad8cc6a9253270aa5b851830a54f91a669f027b5494eee37eb15ea34d140745b31990ee8588ccf7ea834074b03c60cdee1494789125831e673255e04f653ae3e84898c473fb (by decide +kernel))
    (s 21 (s 51 (k 6 9 0x3485e4ac0bb80c1c9e8081a8e97d50783c6436ce490e7248ad4109331aa680276b0215718a80df2830030698256b8d45623 (by decide +kernel))
    (s 63 (k 6 9 0x2c5dd60b855095a0d03ca7078d86abe71285205ce07894449a2e2c663f584c14e854231dccefd49738d0bd07158650bd25425634c1d248623 (by decide +kernel))
    (s 183 (k 7 10 0xf5004252c7f186dc04147690ef24889321b6331a670e090d17d507822b1182c5e09d52b07c30c66950bb8d03206aaaa2cf003047b95eeb35cb14fde94c15876910033181ecb6c14290509583e18629160e7325cd060c81b260b418dd4a7f80825e6a87c1158a80d541834c461fb (by decide +kernel))
    (k 7 12 0xf541a03208a8cd589e305bb7850682345ae49791710031bad9fd2f6241428061f2c9092c18c1240131588d09fa8021cbcac3f1824828f556a08c7cb870486098ac478db86cfe9782c4e0a14030fd4a8e2c40c528ad41093318ef6b3f4116ae1c0b5c6a2b11d46dd6cfe9782c4e0a14030d469be85418ee07b960e400c60e1e99c1824345c1ea838ac4625b (by decide +kernel)))))
    (s 159 (k 6 10 0x1535f10b73ba9de5eaba857ead5e38af544f85ba98f18334b96eb07b4c9090c6ea604643 (by decide +kernel))
    (s 51 (k 6 9 0x3d50680c872a6588835532e556187e3a51c8081a8f97ea481238939cee7ebb198eb253f19ea171a60f3263b0487ea37c5623 (by decide +kernel))
    (s 63 (k 6 10 0x3d4010043bc295c0f532f60a987e3a584d04ad461b697fe759b85f01195e643d0630cf80af529d867c18ee67fbb50bdcf6974125634c1bad8fd072ed2d73dd838ae92008623 (by decide +kernel))
    (s 183 (k 7 12 0x170f05f10a97a108ef070a60f2e147e5b65a82815082bc40cc76837c58f7022a0c47159a5cb25071fa0dced7998c11190fd50680ca68320ea341a0c01adebc708b300de093a771dadc0cc465942e44594af891a1e0066303da0d201403d69234a10351f2a84be00cd7e5861f8d9305a0c7b97529fe13adce82c1904ac03e469ecdb1f9aa0e33838ac461fb (by decide +kernel))
    (k 8 12 0x3d4010049051a3636ff1d67010862b119652f2201c4637511caa3060b6481b2e86eb75babe44634cd4ab058b8166d71f8f1b7ea00872a061e3049051ba6c18c77b59fa0d44ae16b8d1722b11d46ff3048a84ac145f1b0eb263fc040d62b11827c881a5cb31a13f541a0321eb0751f2a5ec460ab03f1ba78f60880cd2e598f368385e04c8021e28551408ac4625b (by decide +kernel))))))))
    (s 57 (s 165 (s 171 (s 78 (k 4 5 0x10b0b4375200374c958318edda7023 (by decide +kernel))
    (s 18 (k 5 8 0x297ce4ae762225192f1e63455015f69c08f54454ff09cb548603 (by decide +kernel))
    (s 3 (k 8 14 0x136a6d2ff906c77a59b3da47b29c19b24ad5a8515946d1602542d964dbcc97e20f9ed23d864a7729b12459b0cd912c57ea344aca3699649881c2d964db1bdfaf835518edda702344f118d96d17d68c2100c876089cc0707fa47a060a9590d2027301c152103054ac8760a621e570a381ca686aa9484031bd9b6c146845ab4280384c805c261c6ea5c62c148868002b82c4e102f320916085371a25c62c6f6891a000ae0b13021580e344b8c590ecf362a218b89d442570a3b44634e1541170a37a55900cab729055095c290d118d315504590d3164400619b (by decide +kernel))
    (k 6 9 0x7af8349035b198cf2e1463b53315b5b811ead4ff09cb548603fca5228a8e07ebe106a801b0c26870d224e48d6c663455097800ae034b9b5bab8c4643b (by decide +kernel)))))
    (s 159 (s 204 (k 8 15 0x333088dadd48b14853170a200b057182a820034ca2a2070ac374815831f8d2e28702321ddaa2d265b6c72a4f4f9632e3da5e70b6f3bb5daf85e614c4b68961e00f750aff5da933b129003411a6615861981d2dba4211a24018c6f61b4e6d662660aa5b025f1928022c8762a087355428182a560a1c59a2441034a21d8a80a00b50a060a958decdb6798bdd52b851034dd7c116ab6494030cdf24e94ad5e9ce429956f92a439527a7cae36979de776f6278da9ddaf85e614c4b607b (by decide +kernel))
    (k 7 14 0x33245b48b160be00b057182a820034cc2b0d1510374d80231ce44643b04c78206aa3e1ad58442284751b853551a2528c7cae046ea0303dc2d1c04263b513d7461084684c134d831f82049323851d2d4ff08808edf609a6c18fc10a4b851c2dc22023d2d8269b063f04292e147cac2a7f84404769b (by decide +kernel)))
    (s 51 (s 78 (k 4 6 0x85a3d280dd360c66b0aa5b596d0a70423 (by decide +kernel))
    (s 3 (k 6 10 0x7af800098d52e146b91ae00470b4a033551f2b01af1400464a00c62bb3cf1ee9138d3155045baa56194a01956e1506900182633551ca4b68d30c80c4625b (by decide +kernel))
    (k 8 14 0x10a0394c66aa30c8d7002307c0a4c66aa30c8d700231bdc28054a8c11ae23fc89248c62bb75604de92e00b35b19a8011a297b89c85007eb618b1491637bdcc5250280f96c1162bb5a70a011b0633551ee62ab2c06980118f6cf3a792f16e90a09c698aa822dd52b0501956d56e6d266cdd26af20b6c891d2537573e64066ce150ea011185324dc2d298e92e1466b146a34c474a6dc6689253442980c4b773d12eea15d2a82663b4bb952802c55458f72e75481f15aaf117e1a6004751b (by decide +kernel))))
    (k 6 10 0x4500a03ba504d53c0e1406856c374811ad8cc6ea340af9b506d6a9300592b8d10a0188ff2948a9e070a01878fd12eea05d8318aaa62bc184090c4607b (by decide +kernel)))))
    (k 7 12 0x69a39a42b41a03d5dc809fe80c7d90d3204e0abc5cf6331822b65a30334b1d050fc61921079b739a473238aae33633512c9458d5c943992c5724a5a8d5235d280664a9d42a86a935f8578c1f027b54830a7771b9482d83b8c942a80d3f54ad1406d4f540f67a56e41998d142aeb15355053bd0a9c1a1623 (by decide +kernel)))
    (s 171 (k 6 8 0xd513d174e5cec42982ae53853962f83119a9f3028c177297b918cd54e82069950600643 (by decide +kernel))
    (s 159 (k 5 10 0x15f3da6c42a9ee7753bcb252e0a7c6834bfe804715e10ae0f55cb5499cd54e620643 (by decide +kernel))
    (s 51 (k 6 9 0x3a04fa48ae8cb98ad8e14d4c6558a648ce4341be7e01490d4759cce0c82aa0d2fdc5623 (by decide +kernel))
    (s 63 (k 6 10 0x2be76c85e273e18ee17d546936c18fcba5f3fa92ef52fdfaa0c4715ce68fb2b1f8658989cc60c55cb4c882c98d54c8020643 (by decide +kernel))
    (k 8 12 0x1f9754ae14030c73e1410818270a18ac12188c36e020e463750ee8a84ae14030dd20560c609ada9790cd62b11a1334905097ba873852c80d8639f04012414703444b816242c663441f567e8353666f808ae32e45623a8dba877754ae14030fd6c79e0a07d08c7703444b811ad8cc609c2b521e28551408ac4625b4500a03ba2a12b8500c3758a31cea4381e251126045973d8cc7594ce0c1509790d16c7f8295071588c1501ddd52b2dbe700c3850daa375404381aa70a28860118a7cfc00a0721b918c0f76fb (by decide +kernel)))))))))))))
    (s 119 (k 8 13 0x3728791e197ac86e64cf18d1c262687054387cce7715848580f57f285d0f94d7f3781f884812629eb5d17ac97f79218304c7a3e5ecf1fc314e1c79d5fd96b7f14009f7690221b71b9fda170389ac0c4911eb34322a034a0a7594be67654e66808ccceccfee352ba1d658f048531e5ed6e4cee07e30db1519800799fb16ac90f352e76f94262bfae1064ce62b8e92af31e60b60f611364f603c2c2b (by decide +kernel))
    (s 121 (k 7 10 0x132c441d061bfc0bb8e3241d2ae6fb6504a1342c0bd4bd3921fc599d0681e5354b81fc373cd49b3240f1a6c425e8df2e394dba42c57479912f8b81f29bee5bcf831e1489ae1e384d6e18ca9964190982e12058979906e67a05e6c9ebb2e48198f4603 (by decide +kernel))
    (s 125 (k 6 12 0x332078941c9580d7622aa1f29cfec7a842a313b56262073d9b0365bc34e76c3b58cad70e6e358655fe58402ef7b7e94be18edc3e40960349adde06ab3dda7cfac0f62d367a16ed03c0f8663 (by decide +kernel))
    (s 127 (k 7 12 0x5b7722454a005aa4a83ccb2c45ae540190da5f5f2c067ba1f8c86a2a1506cc68b614c1504a977856394cdedc03b9ea9b56498c06658ed020ac5598ddc55480e956a34e6be4d07d4909d0cabe50c86459d07c96f2b96b598c322dd925402c07c3 (by decide +kernel))
    (k 8 13 0x2f3191e097ad2e74321ac43ca0f9678959b2433c5caa1397c3952acc7f993d03552059564b788f3aacb1b4372e06d1f9341bbcb5eaccb992d72e186794ca06d062e7432acc71993fa54af940e8f7b4936517714c91574731f8dc78b9f8996a9ecb1685b2d33c968778a52d7337ad32ae56dde55210fe1dedaca0d0cf0f2f6c5fada3d9c369968a73ab34793d9965ed16ce1b4cbd0db8ec7a5ddb9156b631e72a0349b8b0b9cac024a9e6a6ce8763627e33c8f3cf88e6400f96cb35ac47daa5e6da9cc4919e70ba19730ace6a264b349a786acd0f355211ae7522acc6b9f1341b2e743e5bdcc439b41b5acc6c3 (by decide +kernel)))))))))))
    (s 147 (s 114 (s 101 (s 131 (k 8 13 0xf25cc4d1f0fc3c4d1d29af1678499aca55062ce68f32e0264f4aa3f0e2b8cf0024bc86998c91d5467e73bcdbe9c2e2b766499da2de67256a9adfb5385917cce65c2e4ba1e4d33cdb5e31aece752fc8bd66b26bb71b87a53727db509618809aac8dcb01a0d54f83c314d9c97e95a0d306f1d1299381e436a46b243b5a2b0a6e0f86f594d63daf29b890ff03d635c339b27d05ce8bb2d130ede7f4956f3a61b45e369733b554e596ed6c87211ec546c079351d3c572b52b02f26e81e60f9f87df2a133bc599e4d7a6ac2d8b54bdeb4a3cf6f93df795a69cc6b8703 (by decide +kernel))
    (s 125 (k 7 11 0xdb5b21dd55dbd11138ac96f5f2755226534f3789e61ae3b06e8acb55fc9fe8bdd9ba9173fca346fb2e8b9491789b95b962369b25597bc96c9644c1595eb99a2725a51889c971592d8bc082cc536f85aa6f49738f25d974331b339c85bccd73e66b9e05e2c26462079c56591a2eeaad592d727bcc3ba435c8d8b39b33f71a7cc7bea7cf1af8703 (by decide +kernel))
    (s 119 (k 8 15 0x2468dec19968b76586c9b3e8cf95b25533f76e15963cf8b9cf0d11e7cd19637d17556677693fd99ea9b55766039535a3544ec11e26872347bed617158299e3782d1adbe8b4554d11e6debe1c8d9516816cb87b06c58254f80d6b69bc23205fd6fdb19a37a51562b6b0502d15e34664f6bf6676bb46cb5f812676678f3b58a78f8805f3c6bddb67eed92e87a98a766034672954fbb1b6881ad1553eec018281eaab5fd306cb6bedc5898ed02733bc4f98f39cbd3d76db95c240b9f247793e0f3fac2d8b (by decide +kernel))
    (s 115 (k 8 13 0x1ad53e55c96b03ea6c3f458d6cce82c0e2927d99fdafeb2cbb00e8ce8ba74f9fae529dec3727e5b45d4ef27b0db1745d825dabde0fa2df5c9e469b7a0d218b99daed95ac5ee6c3f2316633653c5232181745da5f812c6c1393b3ce6ce8ce7285c059ef2f1b3ad16d692d3aa5dd8d72757b5db39b45767d6db717f97bcd4254fda9e9e2b963b4eb026c5e173973e4a2fc4bb0c7efc8bcbfe04dc6c5e5ff6c98fe2f27d8172973d12fc3f8098735c99f34a9fc64ba1e388f733d53789ae03c184b62ba2e52eccff6cb27b069496e654245516d562f99dc64ff745d9783 (by decide +kernel))
    (k 7 11 0x2d2339b3678d416db7d2e5b25dbb90de0c69a3465c8c36c94654f766e479d9389197f580d78f8d4a489a434e5dacce0a55f59a7fc12d63b6efeccdd9a3301daf095b0497bed8c8e76b6a71952c072b787f5f641b8d4641b8d257c22a46aad5db6a960746703 (by decide +kernel))))))
    (s 97 (s 127 (s 149 (k 6 10 0x86e5e8a8cfb6c572b4df128964adc2a64b4302dd46bf2b12a8d15300e4799cbe015309b97a178bf67250feba9bcb45d037d7fd33dee58305393f46dbcaf323962c0a0623 (by decide +kernel))
    (s 133 (k 6 7 0x1f9c3e0f037eb2bb4b1f5567b1c9a60edc2679911a54f3397a17f5c172b60f99a5d95ea6b7ee454c0b (by decide +kernel))
    (k 8 13 0x16bfe1de0e9b44f959a52b92dafd55da58ba182daffa6cad46133bfdcadabf932a688eb76a381b57f45a5c3dc99a2a2e6ed150a83679cbcd27543a5dfd67cc868f731a55d4e48cff28c2676b97f96a6039623ccc83cee7ebded2eeb7783db5fd6ea5de5ea6d7f9f9cb1c95019e650943fae0b31a8a3fb1ca6d2a75fa808cac16b941e22840c143bd01c8cf43854e0fa1888f2b55ad9cffd082ebf40eb768a2b9148f0e46b8731195a8d65c6d8e78156e074bb02d7690d262376e639dbd8835cc6c10d795b07c8c07f590dcda63418e505c8c0b2192d0d5aa334a2c5757b948cd3e0f334b123326779caa16aa3d5b0588f0b (by decide +kernel))))
    (s 115 (k 7 13 0x467efadf8f2670b1b285e46cce6640f280bc9a05e333982abdccefaf0b99a05e8bf26b8c011ffd8378335b79bcd1783c263ceb55a3c979204a2d8b78c8cf53335c997c17d35b395b06ef333bbc8b369a8c83e1760a8b65f33ffac0b75a3f27e67fabd93d3ff99feaf306f269d21013c1c8dd4fff9435c137bfa5db5cce35a05f2b971be46b961b4f30d301b4d648dea980739fbc69c8fe68d7d4b941e0346643 (by decide +kernel))
    (s 121 (k 7 11 0x12191aff960fa1fc31c8161975bf3469897b5fd7b94ae348cda6bd21307c3235f1c7235c434e47cb27fab4b9e45ea4a88cd4d3e39d231a78bc6c9a35c0d78cc1b54c640b1a464ff625b8e066b518591be8df3972feb12d76fd2d60b559393582c0bb1e9e6fae4603 (by decide +kernel))
    (s 119 (k 8 15 0x46a1ff78eda5d6bad7acce67328b389b6bf160aeeaf64b553ed792d1a1a1573373237873a2da681dafcc8d1561960d85ef27a001c2c5767ce526b7ebb5fded91b45bebc2ccf719b5fd5ff3344e4c1421a7ded4cdbae46e76bd03e676ca34a2ffdf85e579368b5af726d6ef56c5e3bb42c1ccecc8b3027535087350f01d66d56b948148ce6a26b7ec4c2feba2de361b7edf292d99bf780d998646f11ad403648163e942feb60d8b331a2df15678b15865fb7d785b1729264654f02c334bffbf076a19b0f92d82feb666397ecddcaa8859a33 (by decide +kernel))
    (k 6 10 0x949bfc0bccd0cd0c57729c71afd9fef46813a067b84d4da2f52579cd13de5cd0d64a0472ee6817d5a1df2b42f9752c195b816a4ff6a44bfad8bc53a7ed9cd563c6c06e3 (by decide +kernel))))))
    (s 121 (s 91 (s 131 (k 7 12 0x348d3336bf662b7261a4682cc72ec5578da64e7763d5c8d099e5765b01a6606c525fc91a64cf520072ec41d2fe32252199a250bfaf33641b4062ce677bb488e35c6d9eb7dda6677758d2470c5314db488527fba7d84d6e0a4db53ef2bd4b6d82dc6ab778d80f26b8debd398fb14f27e87374fbb2dc7935e9b6d9fd26d4e84d07ed777b5998ceebf7a97afcb957ecd397e6ecdf7234684dc4b328778d75bd68c0b (by decide +kernel))
    (s 133 (k 7 12 0x397b33b469d8f96c9eb54e5033f9acc21c9903f276db74f93dd3d97d35ebea60bb7dfe4fffa7d5cafc9fec4f74fb9cbd69e080b5e7aaccb7d97b6dcbc1608ff605ddec6b8cea9ffe9f60b5eb2769ecb849afd28f3b079be06605b06ff2dc52f6fb2f8cc64df40d6a656a4e73017d36ffb658ff6fdba6bf6553fd897cb7372b71a347fb5e74fb72c36b959e9ff4372f667a340b81a97b964d1ffb6daed93371a0c3cdc1603 (by decide +kernel))
    (s 132 (k 6 8 0x8999a34f526d86b91617399bc1640cd527673434c6b4cea9ffc69ccdca22dcbace4d062553ee1667696e36db1c1603 (by decide +kernel))
    (k 8 14 0x5bf529b680ece398269a35f46059ad0260f80728af97854d7222ff205e9baa2dea5caa76b5de6e50353b052a8b60cde9fb6b5c30d662267b76f429ca0ef7acccad1397d2ed927de0b76a1f2999d66eeb9ca5edb407c1c9b6dc299f9276b2ae76f644f39d638489c670a133dab019ea50379089a4cf9653b31ac69fd7cafb7eb24b73a9b1368360a9739d35ccd1becbe1bedb5f8b20ffa26fc2041cdb90983fe89be490e7096e679b54cd09e3545a57cbca679580ceb287226d375373f2adb58d63903deb1a76a45eef4aa9ae4f5c5723 (by decide +kernel)))))
    (s 103 (s 89 (k 8 13 0x12994e16a46b9cf2bc6f29699ad2ff9ad82c4819c8e56c652bc86bc4ad3b16a7fa686f75b94b4ec596c09878936eeb52b6fb1dad2a3575a71991a2391ad5cdf60cdd684dcae969fe9cb5378d8d6e3d4d16c52905aa9a419ed7f586db9fd2e649330bd4d9d56d2eaadc6c5492d74fbe1a6fb26f974b999b6da5fe164db2db0f1229ae6ce7f0abb7212905a33a5a537d9cdc3de5da59be257f4a02f161d7ecd6ed7de1340b93f6db5fa5382cc6c1125f965f61e1683 (by decide +kernel))
    (k 8 11 0x253c9ba2a0670348b8cea5fe260b71be5a574b646b892260ce8bafd8d7f6589066a9b8697f0360b36ef53c6e1a5fc1496abe5a56c1b248d59c531902c9b6aa81a4bf4d2d35c67b538ef507a4bf616a34df6c34a8ad76b83591e2c2d72ed167cb04e3b2de24483dfb66a9356986b5ed2c93630c6b7539b51f639aefc919d2eecb766aab9221ceb1a1fba5d8cf6769ad05de0ed96b329f705bcd41034e77e5d641553739567f796f528abc974d7208dc6d34abe1084673b4c6bf3ca6a91833f4a373546207f0b869f3ebb1ae419e2532ecf1c1d9fe8ca802118d7658d3 (by decide +kernel)))
    (k 7 11 0x1a97389e2904a5322fd38723f13e7e83ffead96e360dbad72f8ad303e527376f78c05913a2ead112c5d1315813358bc0bcc8276f8afa69b7d68e3ccc50133daf180b2265fb3da45d080922cdba29aa04af312766e375a4404cf6edef181284c0b37de64aff99627699005b8dccb57cdacdd0b726e3cadcb (by decide +kernel))))
    (s 125 (s 107 (k 7 11 0x14b58349f179a833a9a27c392d60d43d5a834599f319aca94c6983013bc887195b28b1c30ecb25ac066ca509b5f4311b4419f721e74dfee38bdeb89ae1d9a1733408c46531d9a9ab298edb9fe6f243b81a63b16723680115227bd5a3dcc773369f012810ec4733ba573d7e35cae72e7b2cd72f7a3fd82b289f2bfc8b7cda233fdcced96668b33e7e5b65387ff3cebde5198f2b5b86b983765c5703 (by decide +kernel))
    (s 95 (s 131 (k 6 8 0x54a116469ca51ba1794c921c79b576a2dc0f222e7098bd04245981ed350e3ce467b5268f799f9b343a4dba2e77b4083315bd7c3 (by decide +kernel))
    (s 96 (k 6 8 0x212879e4966a2f42d064b50ea78cd43de569ed6232ca6d7262d26d5fe532533b1e6d5e25531cfce887e5d3ecf7ad5303667f03067c3 (by decide +kernel))
    (k 8 14 0x3e4dba35d1982813070bad466e345719ec1d6eee7b17c37ff94d5ee676cb79427d3469e0dd6be51b8d336de4d9074f91ae8cf8b4a61992e3b174d36ff4d024cedd834e52edd091bad3254b427858650bde5f2a48cabd8d372dc6937ddb89bfd99ee1395ca4a7f7ffcab0dd6505efe52826767ce6689c1b8d749ab525fa5e96885d5ec79ca468797c8d34482d1a66dbc2fa6b8d15b64f1a67799c2d79b8d0610fca31f31e6bb4795b89bed35f9e649205d536c5b9703c51af79e18664e0436da2db3f5285b17d4a1f1404f8bddac4d781772e53a7d84d96e2f9256356792ee796aceb44d16f0b7ed92dac8f76af33231da8dd486ba0cab (by decide +kernel))))
    (k 8 14 0x1a372a8ba6d8dffbb46be56d5ea5837e9d4e8d226512efe68ce221be16643ba9b99a2c97e2358bd131e4423469e17e937c2ccaf6e344697ed03648984d1a221bee2b02689d4b9e34cb3a973c09d16cb40be532dca73f3294c69d9b57235c68d48e66e0d73c597ddedc6b930096c1b42e1a7d95636b2e595eed72b0db573350fccb936b40e362b71abb46bacd5356bdbf5534fb1adc733b9484d37fecd71958d372e10af634d7e94726bb46fcbc69e16bcd0683376e11aed06833769afc6b7265906e79461d0d634e7379973cb26fba7f9e5cf60dbb5f2a55bba5c83dda7fb2ce11bec39d67856469e5604e0627 (by decide +kernel))))
    (s 133 (s 103 (s 85 (k 7 13 0x55b3b52f2143cd88db38d3b9b75de42879f149ce6a0d3b9b75dcda58014021e6c960b8694fd861b60e634abac6813baed92b37ddb85d9b3dcec36c333b66795de4f3e89c3eeb7db33f0da79fbac2f13779ba1a170f3b74b4ee76c371a958fef92e7da72bacddf0355b0c778d8a733f5e5f6981a0d76d9fe9fb655b14a5e629752c1a00531502679bd48d340d84d112523 (by decide +kernel))
    (k 8 13 0x86bb0f30173cbf61a6236cef1f922aef333676bf6c699536d112445df281a8f37335fb0d32a09dd76c86bc64ef6769b7b4086b6a75999f8e46f726fd9b9e288c46c2f18ab85ab92cab7935a8a836a56a989bf934a9b6b575954dc227e4d726b44e6d4d55386df248de9c726fd9b9d2bc7eb28392cd777340f1069acb5725c8c36cce1af53468956bb449a5fb3961b64f24c1bf4a52648b0dac1b99a4472ed7653bc4b07e66b90b7b606f634c1746956e439795ced9cbc6f2f08d2691fddcfee6957aed9ae267a37c8a83cf0686d2dd8e4a8f19a9eed723f66e679b81833 (by decide +kernel)))
    (k 8 11 0x91bcb63b91b67f96db46bc1f85c51ed22e67fe1a4fb03e46bc7e448d760172340a066fbcc97fe335ba336bb0e653fd5a1de0683dcb5760ce5e4684d99ce424d8d3256a91e56e592b33cf0db27b07cfff8960fd9783a5b010ee586da9a53ff299dd8d4133fa9be5b333cb3772f2068e5e568582c26048f1469dbe8d8bdafe581c8f8697fc94df62372e66d968d33de506d7293c0c19e2e7bd0a4b2fdb27d81765a0fab18f5ff25f3f00a5fb39604cdf709a2b2e9667e4b5879795a1663 (by decide +kernel)))
    (s 137 (k 7 13 0x6dd93b0c78306eb20cf8694e3ffb5e8be9f4dafc9fe05e314d902cdf740cf6f90ef45d37dd0d1b7bbf497fe856ed8f7c96dadfed723026e592d4a6e438ecef2e5a26f2e5d162923d39967efa5b7fbb5c590271922497a40bb972301b6360da16234502e5c3cca64667f1dab7ab2401311de6f2eb529d9ded7add68afed21bf99d8af58127ca7457436acb24545de5e88939a1663 (by decide +kernel))
    (s 89 (k 8 13 0x5a6f695296792a9192d020063b4d1d0a26c009b43427a7a98145fa3ea796c0d0ba0deedaefa52441f9795a9b732baeec871ad5cff54ed875fb55abcfbe945bd76e0b41bed63e73f0b7969d7f5ead63d0923469e5e7989b9793e1a7034188e269a4bfe6922657ab7e6929dd5ef46e24af67cfa6d8cae06e5e7de06c558b3dc0d82e0791df3c990455db3de697646fcf91a736b37220b11b7bd81bf099d96c52c9a5d7bb237e78cda5c95ebb133f4c9f05ccec46b71a8e849aedca5fb6ac62d86bb6f7a4de734bfa7dde6856efeb78cf9cccce82d06eb5aba6ce60687d708ed6ace809d6ef3397a2ccec0416c588f0b (by decide +kernel))
    (k 7 11 0x229ced7ed5ea0c5cfa6d061aea6d05a6e34aba947272b583e79bba11b9434f524dd1943b1e24fbe5f53652d481d0d14cff01abf0d9af1234d8683a5021e76ced5c6bd6e149b764b21de5637fc488d2e75346b25bf7c8d2a0d139b06b195ef16206298629b7fe2c4c0306e86a3 (by decide +kernel)))))))))
    (s 120 (s 90 (s 109 (s 133 (k 7 10 0x4560fe2ce6e53477eda2eadd18179a2e1e7370a550bfd99ed16cefdf6a4583e67e0b078154ef96d1f0653ba9afd95340ab1fddaef76dbf707470004f553233bc3d720dce76e98cd054d63f2d5363fa5be5538e73139cd9dfb1d4e6f0703 (by decide +kernel))
    (s 103 (k 6 7 0x638b06c96ad3f6ed44807c9ed56f46643454a3ee8ac1be54bc870b4369f395a67f224571923d6d3e69585683 (by decide +kernel))
    (k 8 13 0x5dac18f8634c76eb53bcb5583a15918c1ae553e3553602168a85889291d40c0be2e66d254e228f2085a365d0d5538805b5a251a174012aabc90a3b2c79fad97a88e86d715aa68628928e8cceaf264c18a7d68e94b08cd1448296307b5d4db50bca919f27067405e2a9e52230bcc68114e610b84a92d1c69131262a06e872975b5d94fdd4a7e6ba819ec09658f3427ca65c7ba32d7ad903cf9c8ec7b1786da9db664ae3b141592d126d902cf9f2f298eeffa04adff29f38ae676836489e871cd26460590e938a57c593f164b85853ac992c7e8b8a533a6266079aed1e48b1b58ab136b93479932005e0d2b (by decide +kernel))))
    (s 101 (k 8 13 0x173e96a206e14bd03f0a9703eca9ed443901268ce516816832ad76e36be94678922eb580fe6a90d6d7fc1a5d91385b4362e56d08cd0167843cd07e9812925b25d0f47e975a45d19f6da8eb331e2ed5a62d060913732340715b6606b4d86d5e317fa4969b6e28adab85afaca1d18a5f0d8bd5376b17a0692c06a3b5939d0276b8bf951be03a4278954c6b6467403066680226eb449ee6078b330b1c1c563cc33a492cdf1152a6c5e45d6945925537b9dc8167f819b1623 (by decide +kernel))
    (s 121 (k 7 11 0x54a8dcafd32b70f35da565346b66c1e6f889b97e9f4a57ca6bf72f4a44ecb12f1cbd96e26ac444c064951b1444c68df78e56e5e207b9652162339a6a940dc49fa4680b94812ed9024cabe5cbd46825c74902c1988e06897dac7dcd4ac89922cdb9cff54f2ca17008cf72a9019148c47db444ffc2ba949c068524ea4fdb02d3237829565c9663 (by decide +kernel))
    (k 7 12 0x54db3c529c56b283d4a1ed7a67fcac2c46e58664e67548141e52e5dff6d70131626ae5253afff6ba528dc09d17010b11e0cd6a9312135e8b4b7299be072e96e56004b06c13035e63b5998115837443370e0de0739b04c541f4699ff29cb2ac46e3749cd1249597a5526cdd22c41a1371ae354884c96af74259715b574725426bcc7a3 (by decide +kernel)))))
    (s 84 (s 126 (k 8 13 0x18696d42f8b8ecb228ecb03f1c0d0211a54b380dcd9e07e371b27001713919fb2a782d03e46e113c7eca962bd494d5ad6038512e560dc5c38190ef24018850a6358b8f7e1d0e53a4e5c4b5de8b3472264b4c703d192dd539a05ccbe199c28d428d55bde4598519603619aca56f51a240590c0e692cb5615fad2f1da8999969914d0c1951e615f8d064b4cf6bdc6b11af2a6164b4cf6bca8830cf8048f31b65f1e665f2ca479857239575b1451b2fc3dfd7d4cb01f1296a3 (by decide +kernel))
    (s 72 (s 138 (k 7 10 0x25605d352d6efd2c97af8bcff092732a4a82e9fb9bae07c32ca77b53a2ac1dca9356e69522963344e758cd4e5570e0635ae78e25ea1342819dc7416a72599feb97c0d498ab1ccf0ad1b3354bf5703a2dab (by decide +kernel))
    (s 42 (s 153 (k 8 14 0xb955e2f14a8958022e06a3953e43178a544ac03e48be511c3c0da3e12fa51262f148b01c28b6d9b6fe214c48e8178769b3caaf168a563901917035b590c5a295e2035522c178781b6cdb7f10a624740bc3b4dd8eed6a9f85f45a4cb6deab070f4ed4eacb7434f80813aa0a799b5cf10e5c92b9522c03e556a9614ccdee486b52572a4580c9d9ab110d6a4ae548b017bb5cf142904ae548b016fb359cb16435a92b9522ed4282403b1da33 (by decide +kernel))
    (s 33 (k 8 12 0x2e5ceb962f17d66b4aef68108e1a267917ebca43bdac3b1f8ed52e004cbf00d72abc5a295da8900db24582f0d72abc59252bb51201b648b05e1e1ed578f4a1c80db245a20788e1cfed73c50a412b1c80d548b060e0788e1dd6dc994da244b572c8c2989029d6881e238769b9ca5e0ac5e2917790182f0e7297b1115e407ca238775b3cfa52bc522c002f0e7f7b9452bc522c032dd1c356745b (by decide +kernel))
    (s 3 (k 6 9 0x172abc35533dc88b65ae4958ad4542d2c143835f17eb881e43607990e18393356169b3533c80132fc03 (by decide +kernel))
    (s 183 (k 5 7 0x5cae786594acb2458ad0ce960a1c1af8b2ce2d8ea502665c2da7d59bd6c760a04c8603 (by decide +kernel))
    (s 162 (k 6 8 0xf2f922c140b870a412b65a0401a65888b94470d968100775bdce29174bc3452bc5800d59e291e0a05c34a013fb (by decide +kernel))
    (s 144 (k 7 12 0x194d7e048971e2412bbc97e01a8d63dc629512b004348b05e1e06cb297f02255e2d94077bb55e3f148b4a01c27f67955e2f84a9163923a5639e003b1dee5c8698328976a25c00775b (by decide +kernel))
    (k 8 14 0x1738b41b6b8b9522c72e495de4bf00d578f9522e95c00fd2599ad2b567b9221cb9256cb408034662b7d2459ae0094894a008ccf32a45a51cd0211c3bc80f3373fb5523c54470d14acf2c295c603c3de2c7b87c9177953c060bc33cb84abc80df24582f0e7f68a5e7901aa917c9e1ab335621c80f122c72fdd54736d4e1e66f036b94a71ee57b4f2a5f01af95c2ade1b0d944b65b2a400980eeb6594bd57865922c568674bfc8d7c5ded12e089f14bb1fdaf00265f8077bb (by decide +kernel))))))))
    (s 150 (s 162 (k 5 8 0x44d2a721233a9cf093b160d9746796ce1dafdac94cb86c3 (by decide +kernel))
    (s 198 (k 6 8 0x6cc9c269d2c6394ef8cd7d584d2a5d645b9123501caedfc2548b61b578a678a91d8396937440c6b (by decide +kernel))
    (s 207 (s 183 (k 5 8 0xac9e6428f16221c2a8104306cba3c50486e3359139226ae5786c3 (by decide +kernel))
    (s 63 (k 5 7 0x62a73c90d544e7921e0d9747796a2521b8e72d7c8e0e0942886c3 (by decide +kernel))
    (s 3 (s 195 (k 8 13 0x23273a65c18241868b8d1747aacb83e501c1868b8c3f789d32e0d97460f061a2c1c789d32e0d97468f000c345838c3f789d32e0d97460f061a2c1c60dbc4eb432e0f17830d160e309d99ed1939d6884f0c1a253407c1860b5e41c64fbb50263d1919d6e5c84b067902da95e1b0e955243718deed58f75919d63c307cbb5c187a3708eac9c63db (by decide +kernel))
    (s 192 (k 4 5 0xede211ac5e29178a3445c3 (by decide +kernel))
    (s 159 (k 8 14 0x124b3ea40da6fbab44df129136a6897e67424967d49d4d4ecd13f33a16ed10efb9006fb6c913f33a0f6f469aed1bd588d2101a9a9e2f1ee424fcce837bd5c0e186ae070c03f7ab81c3027d8cdaa3e106037b39dca781648b854ac56b5e2b46be2f17003ccdeae0706ac3d5c0e0d5861fb2c91f1495c46a0304e845c66a418619b04e845c68b0c1b667b652c9162b62b854af146b8b35018decb247c2a5715c400b77f93db295266fb44d15d3f33a0f6f276ea434238345874a41c775b (by decide +kernel))
    (k 7 11 0x32d1244b9635c40133c1548bd1a03e21ed9644b06f52906b55e2f4680c6f68973c48568d6abc58027de2744a4306e0946b830f5712183702b600d706187ec970fa1c02439570c31bde2750a4307a1c6299386193ece774a24e5837a948358ad1ae2f160e00775b (by decide +kernel)))))
    (k 5 7 0xab17f045327222c72e495e2928d7c5a2c7c8f4a273b3a30e95c603 (by decide +kernel)))))
    (k 8 15 0x251bf8fc51a8ad14ac94cb86899e45a28b172315c7396bf830c062b60e37f1f2a14a710c4e22bc59a4ae55af22f722435c3458f915961b801eaef978f05627115e2cd257d96a1ae18a99116199a09b1415d59cfd96a9737d9d00607b251bf8fe57115a295929970cb2d932c8b3535f9ab037d9a4e980edf72b2753e2c790e1441e487834747796a0486e32c9290d867fb (by decide +kernel)))))
    (s 162 (k 7 11 0x728e56b43dab16695390919d6e5c8684b0649a23a12e0c385833733ed5690ec02b64f2c8fc74acac5c821a261786c5a3bce2ed6d9026291f288e1e0eeb72aa720756a4762f45adaad683e52262e1839cb1014af0d873fb (by decide +kernel))
    (s 30 (s 186 (s 198 (k 5 11 0x32824d83924a93a6a62cf14999a581654f21816696ac48623256ab18a5a82b (by decide +kernel))
    (s 180 (k 6 9 0x364d579e285312e511c3053af1a3cd579e28531209a2dc08470c14eb03de3479aaf3c50a624735560e440588e1829d643b (by decide +kernel))
    (s 144 (k 5 9 0x14a34e433715863424e447bdc8508929aadd60953 (by decide +kernel))
    (k 8 15 0xcb78ad7841cc86b12952003722ce280c48b24435f2b1c6849c88f74a3424e57fbe5b01494ee812a607b47144899d2a020e0599a585a90c0b85b1ee60e04202314893505643b2cb28d78aa780c49976f61aab90972b0c8f6aae42571dda61dfefd40ac25355bacb200a9eaed55c99586335c9c00c4a94b691190d624e57fbf53223d9648929dd164a9e2b1dcb140624591ae94cf0a23da2c7121a72bfd9648929dd2ab9002a607b65d3f8f25321ad122772d940624790271b5c187abb95e58a9294887e026fbd2d3da93440fb0229f6089596aacb07d2d57809293e2c14ebc50aedf79fb (by decide +kernel)))))
    (k 7 14 0x294ff572bdc8081cab0d26c2c81676a05e223218a5a82bc5150ef248b531664c34da90c0b4495e3364e4311e29ac0ec7ca01882bc3dfe5b3270e450178a158cd939d08f92444db44884481615ea5fb15b15b5392e493321b8bb5d8f336492a5a890d7396ac92541c8d739226aedf6492a5a890d6ab74889ab99d924a9a98035a25abb1da33 (by decide +kernel)))
    (s 33 (k 7 13 0xc59643129679d0b59e6460ceaf34b4ab05ab20e3c5e5e1b0cb3c47953f80d68a25b258b9646e0078bcbc361e36d147fe6b816831351448a641447bc59094c12e1b243b2db2dd6aa00a9b93440a4e79aa0261cae8e3ad629dbf802c8f0788504a14470dc67569b (by decide +kernel))
    (s 36 (k 7 11 0xdcb0720034258bc7caf1d86e4ca031a09a9c12f3f78bc7b93280d946b09a9c12ef774ae4b9e2d9406256a25c06bc6dee5c9940634258bc7b2b0dcb150f01b28d61353825e7ed974f14c8784d92c26da9d697d5a2641447b55f2f1b76fb (by decide +kernel))
    (s 57 (s 3 (k 7 12 0x268d7c731062cdfb549aa936c170fe0872c568c5221c74bc4e58346bf512cd4078db09a07a24c8ae564bb0888c29c984d1af93620d69b33d8d7766f567426c0c52930cd98dca3581a640056cae186abc424008637b (by decide +kernel))
    (k 8 12 0x1346be39883166fdaa4c9b52b9094ac01af88f3218380187ee95c848268d7c48b80199ec6bbd47426dfb49b01e2949866e9789cad780d68a259e64307003251bdc8d4068a25ca9070c3cfdb2d63f1128d6248972d17003bddd2f139328d6ca03078096e4f72e58346bf512cd4070b8e0c872c568d53c1838f3f74bc44a35b9124070a004b72667b1aef51d09b7ed03c529309a35f24f567426dfb40f14a4dc98d7766f567426d295279fb1aeecdeace84da268cfd49deec337abb (by decide +kernel)))
    (k 8 13 0x2cf15af01ac93c0078bc04b1aeb1f89c8954fe035804512f3f78a7df2972d4819e400576bc06fe21251a0321e2d47340b86c3c6dd2b97112a9fc06bada034512c0f7eacdfc18dd1f6d53d69810d5341460e53606688dc70b37f04397477991ca436bc1ca6c02e42371dbecd6f82ce8ed4873991c306196a45582c8011b8c0f7b9951adc8003c04bc5a98e4a35aab976bc0060f012f57689322ffcb500b09b25d8c520230a03db938dab96a0d6d54836ca9c1a26dda6d1b2fc5f29ebe690a8016099f25c2d8cd2d44046b96a0af1b667b (by decide +kernel))))))))))
    (s 63 (s 138 (k 7 10 0x1d5818d4185f6a8dfd6286a460b33f419976a358a7491a9ea6ca85683f1ba9814b1731e3c52a3c81329d2b03c5901588f060b2ae40304f8dc613683f0928578d4b256acfb9542e187a3 (by decide +kernel))
    (s 78 (s 144 (s 159 (k 3 6 0x109d3160c571b0 (by decide +kernel))
    (s 186 (k 4 6 0x428b16748e0f15c78ac3 (by decide +kernel))
    (s 195 (k 7 13 0x54c5f256040514d051adeac5a6e1acfb2b50e6ca3270a981b54c5f256040552ee11cb16758015c78ac31bd907548e8f40a35d81edb250e3962ceb022e36043b8588eb022e305864fb (by decide +kernel))
    (s 189 (k 6 10 0x1f2c481c62b0df2c481c62b0c0f6f96240e315861fb2cb02c893023de2a53ba2a0f6cf2758315c6c09f6f96264a0c15c60358643b (by decide +kernel))
    (s 183 (k 6 11 0x8e8c12ae37cb12005c78ac3849150723200d98dc041c8c83f65bb4572053223da52e8a83db3c9d600571b021d9e4eb038604fb (by decide +kernel))
    (k 8 14 0xd2d41442161c28e5811ed2974541ede285106043b31b94144116193edf2c480171b004a070c0f2748e0f15c6c0cf61fbb53a3d028d7607b68e1d038604fb34b50516486c0c6e50516486c1f281c3033d87ef069324ac0f6cc6e50542436043b31b941441813ef1b609412ae36009412ae361890a021160cf61fb3c9d238370c087673408284581ede4ee9770b0c12ae35c9ab0a0dd6628c9c2a0ed02e0c52ae30fddcf713e6b41bacd2a51b4e1500f65bbc4ed2d06eb34a946d38541eddaa1d88eb062b8d810efd5690ec4758315c6c09f781b (by decide +kernel)))))))
    (k 8 16 0xfb769956b43f654f62f01d6a40841c78bc1866bb7b1552a9465afb2c7bedacc83d49071a960a0a63b3af33629c38248ec59d5e4838d9586aced6ad21fb2a7b1674cb83610a59019938f037399a44ab286b0489ab2a23335c0d79502daa0c2b6ce821fad061e36e9596c6df833cb8f1782d67569b39aeaeac059b29338ae140b92c50af1781aa9623b56ac528da736ac733b (by decide +kernel)))
    (s 150 (k 7 12 0x2542a4f2ac5a9e73cb23bcc862c860b8e2c590f062a47619291f464a47004be310e3c54f3962b5029190dd64e3376bc4878347464a20011da9c78f0704a4dcd84361e36d17531a05c8ce99275a345867902ed96bf6b9cb148e56470f0745b (by decide +kernel))
    (s 162 (k 6 10 0x44f2880af503a52d68355440b9cad6c5ba9047d546a598d6c90c0b919d6a928de6086c3150278103921f2a53148e53248816238783 (by decide +kernel))
    (k 8 15 0x2a4792658ac9ba2e059c296486058e5a82b44f10011e2d4892a78bb5d8cc6c54e5c60c8394a8dec049c88f7b90a11253442aeb2c8d1537265993d1f8a14c52bcf1538258a80121a23ca4e51165aaf17c3053aed362a47658ae489bc2a25c8860596788022c3166396a0ac946f11aac82a3558f156fc04dc1238261862ce140b85b1e29011a6713a01b105787bf56290a7c3a16b55c8d4fac9c6cb23068a00c0530d94eba8de207ce5b323c1ce456d948dc74bc75acb200494b653af336496cc8ca8391ad7239dac89ab4678db (by decide +kernel))))))
    (s 144 (s 36 (s 186 (s 138 (k 4 6 0x9539a15f8c00f83488dc74a55a3 (by decide +kernel))
    (k 8 15 0x2d49be89526893a745c1944ba5722572221ae95c849946b23de2c84a76b7582851531edf2a5310e40644abc3a2dda9d51090225c32ad8cda23a1255e1b735ca72546bb1b83f622f2ff60364253c5bac1428a9967898764076bc06b6512c1b72b8a15f83cb09043b5e1a3a5dbf0745bb53aa212e511c32adb64e84811ae1b73b7d96587176406240f06af14358e58128d659121a23da52e8269531ed9cd33c2bc24da221ce706cb67a968e8b6d93a12046b86dcf1b7836e873d5b2e97d939f9aed2527b9223a635dead25c8d35014e64db653a745bb53aa212440f11c32ad8ad3a1d51090235c36e643b (by decide +kernel)))
    (s 159 (k 8 12 0xe54a1cb16008a1d18387cb0a563962e1019136641970edf72903d2872c58e40644b91ae190ef142b9d0926589c29673408470f142b9d0926589c297ca238643b7c8504932c4e14be511c3b7d956f142bd11d0912824cbe18ed3a122504997c3b7de2857a23a1225a08997c321db7355b6bc2f36a95232116dbb0d79aa6ab2d825c24d160832f44a952078c4685787bd53ef950ae009c303956188d0aef764a140a53bc3f57c0579780942a2b1cd4e363960a1494b2c89d22a665dbec66de6bcee167a70b548c845b6ec35e57965bb1d8f3 (by decide +kernel))
    (k 8 15 0xf5118a4db94b5392c5aac78bc099f2a5310e406440e9e741ae1ca40fc54ad887203225c9d06b878db6c8162a563962c72032287460e1dbef9529887203225c9d06b8643ba2d92b50b1b3c099c5ea902c26c9760d2d42305b3234e0563cd12143a10da2ce849560e8997c36e63b7168b3a125cf125028500d4b956a0709804238655b4488dbaf7213407a5ae4e98a49b352286b11b2b459542d5ea8881cab0fb2d4158f344850e94474252ad5ce835c36e78b479d096e52bd4400d4b49addc08470cab763b (by decide +kernel))))
    (s 45 (s 159 (s 138 (k 6 11 0x25c684581e355aa46584d4e0566ba086c0f1aad5232c26a702bbdd90d29d87e0f525f1f96436045708872d56a91976fb04b8d04be38581961353815d8ee17cf8a7232c175b (by decide +kernel))
    (s 78 (k 4 6 0x14ef458b35aa7a0cd241c78ac3 (by decide +kernel))
    (s 42 (k 7 10 0x146b2d6ed102d7244e3854ad144f360401c4d6535da205ae48b89c78a5659321cb1ee08603d5dfa9f3014fe142bcb060e43b544d9a353b72c186cb65432edf6b963f88148b9cc84aeb36a244301fe45804238643b (by decide +kernel))
    (s 162 (k 7 11 0x133b781114203c787ab831a221b17ca45080c13c304fa90d8b07102f162e1d1838781be522c5000f1e182483177bb3cc8d16a839cb0f064ef577ca9444031e18271a221b176fb94a5116280078f0f5707ed21b1643b (by decide +kernel))
    (k 8 16 0xa3545172a54511ec06c84a64a15758254d142946d128bfde294c942aeb2c953b7db6542517247b46eb050a2a643b6caf314299d0912a265f0f72e7010c570a959a9aec406950a222b27d8cdc50a674245346b8601b1c9d2f029c07b60de5c644c44a65c3c0db65798a14ce955a84b95e1d8edb2bcc50a674248a65c36caf314299d091e6cbf7454e181edb2bc3a129c85329a35c300db6448e9781421bc31ede4eca6d12f0d4299d090235c3bddeaedb2bc0a1d09024cfe1dbedb2bcc50a789d6244a65c321db73 (by decide +kernel))))))
    (s 186 (k 6 9 0x298dc1e3356221a26dfd5ab3591a532cd00a89bea6bb8a32c8f7aa05ea9a81215fedeaa0c808765b45801575eaa084a37292fd8f772051ad101953 (by decide +kernel))
    (s 177 (k 7 13 0xc592658ac9bea604200862cdd59486059a4808cd2d563042b3ce019ac3c512e0e3653ad73c4c52bc391b735cb1eabc5aab55289603f5f095b648b85a82dc08470cab60a77a2c5a214a7a0d171bedda19ad5b0d09da95f0b57099fe1c01385c6881a4d33d878d9f0138158f3 (by decide +kernel))
    (k 7 14 0x1ab026e592fd8315a3a384d1673442ab5136f3b4972499d81eddaf4a7f947c0a8486c08774b728f8144315864fb21a0916f54015cb84cb8472c59d22e3c561e7ee1458b3a718ac3c6dd2ecb26589f2c99146e9595c741b354159b2c99273550054f036eb6bf29f9672b3e229901311a15c24319a6cda61deec868245bd026878a21cb8581976fb (by decide +kernel)))))
    (s 9 (s 186 (s 138 (k 4 6 0x7ab33c60853488dc74ba3 (by decide +kernel))
    (s 42 (k 7 10 0x225cfd5bc71ad944b7cb0ce6a28566a23019e55786594ad548b55e2d103c58434f3f07d00acd4460303da25cf651ad8328966a2dd142b1003b7dae78a546f12e1c2aa60f21a562a208be51622856200643b (by decide +kernel))
    (s 30 (k 5 9 0x251bc944b6108820e5ca8de25396191ef95101b8224a64a1575836a35953 (by decide +kernel))
    (s 6 (k 8 12 0x128de0ae5a644b9cb861a2e00659651ac4b8a1483801e36f15cf60ca2584d7a5201e2b9ec1944ba5a08420076fbc573d8090d747340d2a20d80f1b679b31b946ba207b90501857ca8232200643c561a6489cfe2651af1586ca25d2d0421003b7d8dee559bf8c14a3962c86a340a2b469340b1446e385c01921a8d8ad1f29331446e3b7dfab37f18311cb1643e535ca98af47ca4c5511b8f1b667b94a51139fc56a8932e18d6ca25b0f49ae0cd0d2c0643b (by decide +kernel))
    (s 66 (k 8 14 0x236877c43424536c349b0d6c830774430a661a4d86b641b1b61dd14d895380d6c830774532e4a33506b641adf6234a33506bf8876c53106c6d9e6c15a9cf602439e03582f60f37d40400d3696628cd41afa6dd9a35bc53859b0edb0d52086c532a906f1b60ad4e7b01a128cd01003b7d8decd682e0fc0e486a362b46934095446e335a0b83f0ca244351b15a349aaa237181ee1740e48739c1e2b8edf71b43bf83443629892c346b6a0d6c83636ccf6f9750487239c90c1a2d4e36043b (by decide +kernel))
    (k 8 13 0x3728972d832896235a807b944b96c1944b1ae80edf7cac445c0146be03c6d9e48e8a0f423839cb0ca68a74830e6eac174b44804a1adaab5136f1b6491af9d27245d5aab5136c268d7db3d59d092344db03d9246bed9eace98a4dbc6d866ce77ebeaccfc1e5810e53a365c19ad43e8c18b110d8636cd6f894e8e5220a6856439ce0edf637bf566f2921ca7474bb7e0ccf72a6342b7541e3a56221c290d1d2ede430643b (by decide +kernel)))))))
    (s 177 (s 138 (k 4 7 0x244ed993a8c171de6142b41e81cb5ec3 (by decide +kernel))
    (k 8 16 0x296eae56435e8c88609930d321de297234d4e0699c53cf80c2bf4967e5251b1dfaa936c5ba4bb23cca41bd4854303551221ce587abb21ad4799184d3a70f14f32361a41f16dc3c6decd23cc347778345251b1ad906b7d9e6f54fbe5264005633d01031cf021ce58679e28ac54af13a1201911075a8741ae181ed950e63483082d14c89b699066558b07003b7db2c9ceb022e37dabc61ccec6f63371429d11d09025c1370211c333d8edda7ce97c4c444134e835c31ed8cdc50a744742441d6a1d06b8643b6e64ba4c7aaf178aa79d5289603259bca83b5ab4ac769170931a88816238655b (by decide +kernel)))
    (s 138 (k 7 14 0x32b50a539daf6db153656a14a73f1a94522a77bb656a14a73f1a94522a76fbc56cf04e6d92a745bd4851ac0d818dca0a86066ac3bddbae82541b0a2dd2d3e651ac0f10ad85a6d13744a358adea1a6ac33673bc5b52acd579d53ae83e6ea81c013c5618dee969f32a5409a4d165811036043642702b21dbe7168b12050a52ef3c32adeac9597e1266a902ec1a5a846d99385667b (by decide +kernel))
    (s 42 (k 5 8 0x5caaf164ad454f095da9d0900c76d11170871a84c0211c3 (by decide +kernel))
    (s 162 (s 33 (k 5 8 0x22c7faa9c448f47a8385a0eb3b443078ac3 (by decide +kernel))
    (s 183 (k 6 10 0x7922e14b4a4301a2c7a323d04a14836cb0e976fc18decd6f8a521a27868e976fc199ed163e456429078ac3a5dbf063db (by decide +kernel))
    (k 8 12 0x1e48b852a001be5191e82541a383e5618b74269661ad9d0f245d5aab5136c33673b94b1e45c214825688176bd0a23f80199ed3389d00df245e3c304498b1ed8b76368d6c7345d59d1549b68b1e0a4246f95ad1aafa80d06cb839c8130c6f7394bf13a01be48bc7860893163dbacb33c5a897021ce7860e53a333d81efd6949997e4cd178a08af40b746b62936c7345d59d03367901c08b95888b86274ca8360030fd9e6f560e08567cc4b28321ce4098637b3cba9091823483458739e183b5d199ee53cbb495e2740322c7860893062c7b78db (by decide +kernel))))
    (s 66 (s 33 (k 4 7 0xc57be2853a23a1220eb50e835c3 (by decide +kernel))
    (s 30 (k 4 8 0x42ba676b7ce97c4c444134e835c3 (by decide +kernel))
    (s 51 (k 7 11 0xd4720335c494adb3c22b3500c444c348370f0368964bf70933658af41268b35006b89295b6784574bbc6de26cbe09604cc29102cd6a011e363357c80d888986b64837c3c0d81ed73c4d98af152b7c80c97864348b99d8cd0a511d09364cb876fb (by decide +kernel))
    (k 8 14 0x6a00d7251ac560b862221ae8b620dc3c0d8ed5e63459d090235c3bddae788d7251ac56aa54a52665f886d17a317115deed12fd093365a2f462e22bb4de36f16a29bc321b21a8a6f0e97643643503c3bdde2d441de1e2c80483e2db877bbc6d90d3cc8da883ad43a70edf679b19b8a14e88e84a1e1e2857c579d11d0943c319b8a14e88e8491b6f8d70e6778af70a511d090235c3bdd83a7f131110b748370f03607b042f19b033e4200866ac3d48303042b84010e55a9877bb19b07050acf908021b6578c399dea75606790ac73c086c2d378db2da87a0d0a420b453226da6419951a80edf637b (by decide +kernel)))))
    (k 5 9 0x1238b73ce81d882b21b344da49a805a2d6a0d08cf2c099e2d563 (by decide +kernel))))))))
    (s 186 (k 6 11 0x222773e5247110365a182b5056036170d5b664694e12e5431220cb75a95141591ef540b9ae05e609aac66a97021d96f55c055d7f9356eed41660c564a4046990015953 (by decide +kernel))
    (s 159 (s 138 (k 7 11 0xab6d785e6c66b0b6dba8175e596d26af71bdaac3785d7aecb67fadd79b34af2a985b6c12bdecb78b61bc9dea412bde070a770acf90b80278ac3bdd9294ec3f57c05797801f015158220d9539cb39a202929eb65b84a99976fba1b546a81799f217004f158763b (by decide +kernel))
    (k 8 14 0xd9355e78a14ce84883ad43a0d70db38912f30a1d0912823465f0edf6d944af3c50a674244b40cb8643b51ac7f142a56634850d3e1e6c08031da4598d21c30494fe142bcb1ca91b2a739679e201c08689e4d96ca865dbecf3c4393a01c2a563b48b31a438643b2ad9e6468c0c941a2c33cc8d16a83c1cac3c3d9e646847076a83e561deecf3234238364a0f958793b21ac7e28006450e8253221f0f0368c9f45aa0d161e0b7d9e64684706c941a2c3458f91a1060458787bc7068b541c2c3bdde20790d62e101916aa0e1e06f1d083022c3b7d90ee8b6c943dab167580d20420e3c561a13 (by decide +kernel)))
    (s 177 (k 7 12 0xd30d566b2179bae83e6391a6a90437caf1865371225e66ad7853c68bc4eb251bda84bf1a41f6a1d06b86dcd9287b562c14eb45c6abeb61ab61a13b56ab0f9a60052f3aad53e7eb57ad21dc013f56bd863cf1406e2c0bfd957ea87aae17004dd617467cc73c0f2a590df36d98655b (by decide +kernel))
    (s 138 (k 5 7 0xc5b52af1539f385c2f3aab553b80278ac3 (by decide +kernel))
    (s 78 (k 5 8 0x655243dab16754b4f814430669021071aafab56c3 (by decide +kernel))
    (s 42 (k 7 12 0x1e7978b1cf0c148b850a4acd6c3ec0bf01007b963c73c30522d1f095d297e0200e8b6a358f70790a384ac725f8080321a4598d21c3c0db6714299d62897c921c3b4dae58f55e2e152b1c810bf00df245a3c399da8d63d578b854acd45b8e60a80562006f922d1e1dbed72c7aaf176a74fb44b01e29521335a56d922ef2438643b (by decide +kernel))
    (s 162 (k 6 10 0x8b1e0a4246f95ad1b254907ea4307390261e2a7c1a066d520cf2d99190e7204c3c6da2c7829091e8c5490759da21839c8130c8768b1e8c8f43254907396261ce7076fb (by decide +kernel))
    (k 8 14 0xf5c511d2933556a26db2895aed2971afd5ab6a61364bc5aac6d9a55e78a14ceb144b09a741ae1b6714299aaf33a1220eb50e835c36c9aaf3c50a674245346b8733bc1a0e97c4c444c3483ed43a0d70f0378af70a511d090235c3bdd81ee86d51aaf33e3644b810e55a987c95e1f0b690e732178c399d9a6a9787c84010f15874bb31b940b858040c10acb200860b51930ef778db29b8af3c50a744742441d6a1d06b8643bc57b8528b144bc4eb2504997c3b7db73 (by decide +kernel))))))))))))
    (s 153 (s 36 (s 96 (k 7 12 0x2d74f4e3514d1ac83a145591f0ed538d991be46bb56af802aaa8e15078ba3a2dae54f44d148d393953ce86b1cb57392670f0f6b953fd36547c8d38f99ca96358e5ab49bc3bdddada915148d38b9e1b506d29a858d763b5c947d17c2178ad492df225d5b29a88fcbb7d8f3 (by decide +kernel))
    (s 168 (k 6 9 0x1b438fc553a7b9251afd6289803d2cf3792a61b2e0ca6d170919d516cd5af0ae08d2967425f916e238655b19b8853a21225a00997c311a75b73 (by decide +kernel))
    (k 8 14 0xe58bc286688d55a89b7eb14d4e4812b44cfd5aac66ac58a95de40645f90211c3c50ae7425ca87e1da6cab788575e510978d1ae19d62857a2123a860e65c3c0d94d65126a76dfc529bd5821a35e36db9c23962cf2a7c8db225c18639e1833aa2dca800498d2699ea349a2c3481763c6eb6bf6bcd4ab0208f15382c0129a3e46158f309be7a243984d7e6134e9b294663b2f164a35be407a59e529f20322440f11c36cb5e15ce848178769b2ade215d794425e346b86758a15e8848e89514cbe1e06f142be345894adb66ae741ae19d636db982cac9d466b40ee331ba37502f95010788e5abe0c31e763b (by decide +kernel))))
    (s 45 (s 78 (k 8 17 0x2f3875ad3829062c52a7a0cd241c6491a9535fb572bc361b29d739aa5a854b3a31b94040a60ca545494601a5a739440d655b11a0b45b51532b0c28636637280814c0468d35152978655b11a34b96af81506373926e6b67b3a662827de66c79ce58aa96a152d94c71d76bdca3e0102a55874b4f804ca956188d0ac6376bdca3e01029958643bd49f25409b2b0c28ab63cef774b57a92d08d2a316434ebc0de29043a2c5e07074092a61e36f5776bc28e0dcecabe8972a06bbacb82094f14a8a315a2e14894b4332ec770dab16236af61b2e0d14c9c6ca75d46c9680da9a051ad12e4d5b0d1ee0068a9a33 (by decide +kernel))
    (s 132 (k 6 8 0x21ad9918e46b5cb5739e3f1448070a95be48b2ad90d1a5cf148c72d5b736ca9ed99195069b224d58f3 (by decide +kernel))
    (s 168 (k 7 10 0x26f9e0a37a970e643538d495526fcd54e990f7886bd6289803d2d578f854ae153daf1201be48ba516e238655b3c8cdc5a2c4b830ed43885233ac40983a2df258f80f2e3655aca6d170650e6337829375b3fe0e461353875b73 (by decide +kernel))
    (s 177 (k 8 13 0xd9ba227ee99e045e5ee5288839aa9d37cf063b2f1634f901e969370be39e0f4d56a50996db65523ab2dd0d021f2a8299e52ad5af120190d1a22f94470f036d9b6fe2a258a4614c4a1e1ea9d769b2ad9ae0dbea989956b19a790a6fb787233a6480d62d96467581be4ed312d0ed5e514af0e467569b9c8edc0c5ad1268b848ceb1b6dcf16d7e53b14ab2b84f9a2ba99604e55870937851660422069900158f3 (by decide +kernel))
    (k 8 14 0x156dad5644d4cb68a47ea54d563b5c2fa2d265b6ed4e849161c37a66a814f3ab2dd0dac800267caa0a655b35c1b7d2d56cab58cd3c853a2e4f0e4674dcf0ba936db771d52b2db2b1f4387a76b2029be498bced6c3e4cc2fdb6b5b2dc2c82a7a74354f9014eb2ebb5d06c5348d761b5e77bba1a4cc2fb2a93d3148d29596d26a52db7434f95414fd4458a0db4bce9763b4e8eb27a2ce8485695e9f0ed37eb54aad5da9578b225786c3c6d8f3 (by decide +kernel))))))
    (s 78 (k 6 15 0x4d613e794c04760dcee147f6593221b43166734398315daa97e3cacd72598df39002ec42900ac128ddc2f75da4b5a979857092dc18132023 (by decide +kernel))
    (s 138 (k 8 13 0x11b0b86aed6ff1566abcea9d4f982a0f55181335ac461878b6a55c27cdd4171a05e70a87aae19551813846a5786c3ccdda85e0ad5d87eab52150179a2e9d4203e78a9e1506e009aacaf0d8763b058551a0c5d1ae54f05a3e469cb53a1aed449ab9c9338787b5ca9ed991a72d4e86bb5126ad26f0ef76b953db3234e5a9d0d6396adf6933876fb5ca9ed991a72d4e86bb56ae976fe1d8ed8375368f53d1345232a0ad5ee743582a9f4424d5a33 (by decide +kernel))
    (s 42 (k 8 13 0x372e75cf13178a544adf2042fc037c91643498042387b963e152ba53a01be48b49a04238745b3c9d28b1640533a556a12fc6d0641c3b4d9e47237f164ad4544adf2042fc037c9174a1c35638b311c3a8da4db5aa7e16ed4e84bf22386f4c86b525e008a949823876db653540a59d596e86d64001384f9d5053ccddadc2fa2db6d8e5570bea5f07a6f902ef93e75565b31a0813aa0a7b973e3a5c4c5da951a92b5cc9ce806aa45a2d2931b98108e1e06f178f85cb653a1ad3225baa070740355ac3a8d9e4e9458bc991853556a12e9515a98b70211c3d53aed3763b3ce2946dae2d1f095e28900df245a33 (by decide +kernel))
    (s 162 (k 6 9 0x192c7838405233a1ce0e190d5c1870b13aa9e05233a1ce0f16ae0c3a8df28843aaa9ec5a2a7c8ce8732bc361e3c306c1b (by decide +kernel))
    (s 66 (k 8 13 0x7270ee16876f0a291b29d7c901ac59e6978723655aceb0375993f25874ae3e4e0d68eb1b7c9625a1db448bc3919d00d63d956ba5e3c8ceb037436a97909f3c487c95e30f1b763be4b12d1e66fa2e123653af15b2c5237cd570f036c1b35c1b7b2b1eab19bb9620a6b9a2f93c391b2ad6ca75e66f92c73ced38e7383a5e3ad7c96ca8dd6cf7c9a9db29b39188d3aea3643476e9fc52319a24d5a33 (by decide +kernel))
    (k 7 12 0x64937058e2ce148017090ac47a953558dd501f7b0c0970bcdd505570b208679a220618751be58bc2840cd0a55133e49135136f11a050a6af148b6a7244376ac799b11b8b61b754155825c2f384f9c2fac8c86cb472ac1eb2361d8edb3272a1a46b4dba4d5a33 (by decide +kernel)))))))))
    (s 162 (s 45 (k 7 12 0x6207820ed48f94405316a5e2a1e72c5a2746b5ea9d7793cc8c76d170daf066b4ce1420f321470b6b85b31076ac18a410e14410c1ee48887b5bb45806bb440b8ad1d46eb32ac4a3950a61fab9f6a65a0e9796464315f043062a14e543473fb47948f5951c8ce9d65223218347c02787a315dbe44a40886aa6447018278b0a83e95c361ab3 (by decide +kernel))
    (k 8 14 0x15904cb9562d4f793ce13640b9190d948af31589c86b12c78d4328931e43c1a2f1d40033c2a52952b4078b40b21b0cb26b6a712951a9a8743e76b858566b6d70b32c14af1da8e5a96b8c81643419cd022535df1d95ab8b225499e2bd194d03cad1f15b129fb36a052321bad1f17f0053ae14458c14724362f065945e3a80065850294ab45c22b0221b0ca6aa8962374a4ed517a5516881e21b2d415a972bc34188dd2f4c1e81aff863b78e34cad5f1644a933c08af4649b (by decide +kernel)))
    (s 138 (k 7 12 0x12e343ae1ee0cb349f00903c6a9acd6ec09280056d9da5e27719a35a2d1a6aca6c2d1723d5bcd9744638709f7b6fd81a2a799b6cc9c26f0d16b578b006bf1aab59894c6939bada2e054ea372a142aa3d44783c7d4a883f1c3a3a52ab3d1599951c775b (by decide +kernel))
    (s 78 (k 5 9 0x14b630f8ae3dbd958f558edaa62f1695019fc35ac14eb (by decide +kernel))
    (s 42 (k 8 13 0xd944b5124e9230a78a342580d907582d07e550695c33cdb7c4956d570ceaf309f3aa0a799bc50af8a259ad07d02570cd4ebbad94da2c59014c14ebc512f9341f4a41c39fde36df12e4f0ce9f380299e6dbf88533a556a12d33c39fddbedb2896a249d24614d55a84b01b20eb7da89920d2b878db7c4b93c33a84fbd501029e66cf36dfc429829d6aad425bed4095c39fdb671429e2896881ee283e8a0d2b866a75dd6c8778db7f10a78a34259cd11c36505919d751b (by decide +kernel))
    (s 66 (s 168 (k 5 7 0x13b7d53162a29970d6b19a145cd17c246cb20eb (by decide +kernel))
    (s 159 (k 6 8 0x1ab01dac5e2caf0d6b050af2bc391ea9ad119d73963b162f05ac1476daeca8048f5441d76fb35e4ed30c76b178bc16b751015f848f5441d643b (by decide +kernel))
    (k 8 14 0x3561b7d542b5b2b165354815e89f6a0e1c8c14eba5c1b7b2d50518bc519bc35ac93442b7070e4789d78dba5dbeab556b21bc18b249d28b848c14eb21d8cd638e5c7b78ed62d956ba5aadb3c178eacc0a723c4eb45a3b58baac5e0b58cd0485391e275dbee9472e314e0f6f4a52d56cab592785148ceb1b63358e3971ede3b58ba5aaf1782d6493a510ede1c8f13ac87799be5d5625aef229dadb3c247831cb8d9641d72bc7abd8ecab5ce596478315b4f996cb71b2c83af1b7881faac4b5de453b59e7848f078b8f13ac87775b (by decide +kernel))))
    (k 7 12 0xd466b0f6f62c5e0b58cd3ccd745c2467409dbea989956b55656a762467551bc5c5b1edeb50d5633669f6f0e8a467599bc40f45031685aef3b4d9e123c18ad71829d7881ecab5ce516c8f062b69f38ceb1b74ac5a16f14f045a2791e0e96b5051c67551bc40f858b42d779da0591e0e968ad6ac28e3053ac87775b (by decide +kernel))))))))))))
    (s 78 (s 126 (k 8 13 0xa9e385ec7a5e3a367816435a879ba52ff1a8dcbccb41c2df4c51f384b1da848cb43a654b12e395e5a94fd297c9313c1f8cb690d71e8d3621e04daf04b9e1204fd2f4c4f8619f1e8e862b5cb912e956f2b132a16d1605f84416b2c8af73f655f62192968381af9127794bc1ba13958c09c72b67865c9cef4e578e5539b6180f969204722d68aca445442f47ab2340865b0e532467f2a168af465c3c48cd566044349acaace4809e0cc7e96be553bca9932a3d7e9f3a56c922e6792df199725a67a9745824ab92dd1492a1be02f83a199216a3 (by decide +kernel))
    (s 63 (s 144 (k 8 16 0xf97510418bbcd1fcfa385abc083df14a32d71966296836cda95640d2c581ab71e2b8e490d030e554e40e99768860d97c10d1f24083dd5402972ae4b5a0db24b4ab056ac838cd4830f0f66b716a96b438e58b3a05e043068a20038fd5af70e921a061eaefd7cff528c5f980d456cae306c37886848cb85cbf51a611782b8c19045cbbfd8cd362538571a0d7072a2421d96dd375be415c654eeb6637cf856cbd0571582e59a9966b8395a3e369535ee5890873fb (by decide +kernel))
    (s 153 (k 7 11 0x629063ba52f3241d8d7cad2f339bc1f9c32d7867878942f1e8e862992211941b285e418603a545f3e0c818fd6a6d0f1aed6cc5665a8d46f8c0678de091ee67d171b6d70130f79a1a1623 (by decide +kernel))
    (s 198 (k 6 11 0xc5a57a1205e6444cd5af0a614364a1d18c02fbacd4802e59568ca85e41199d38f1d278166ff0294eb5d8af03e6d59530050ae54ce208783 (by decide +kernel))
    (k 8 14 0x85a63fb9ed4ef2fd4bfe34022b8512e43850a0cb5f43c1e2997e212048d6659a5cb8545d398ecfbc2b8d1e5ba96d3eef902747d1a2b8dd616a0cc6e8c2b8ac12be8397ea8dd158b25be741b832fd40b9938bcd1e73e63c7790a11e0c16968f0bcc889dd16598558298c1f821deefd4d615c54efcb25a87f3a2a168cf9baa0661f21f1fae25ea87a385b4771c57ab47352adcb5da4b7ce8394b8ccb3ce8322dee34c30d122436f548cc1327190d53c763eafae2ce6fc74395bced78d4739e042cbf17a205c918cb7be467d1f534cfe0420858d08f0769b (by decide +kernel)))))
    (s 54 (s 144 (s 159 (k 5 7 0x1b2f48a85fa9963ee1c0e0121d4ef1781a88c49fa8f743e071e3 (by decide +kernel))
    (s 177 (k 6 11 0x3e5d6f2230521b17a014038f92d43dcd3398841e692014d98a5b8f5725ad062346848aa2ae5b56c3 (by decide +kernel))
    (s 195 (k 6 9 0xa59138a90d8b3ad00bca0371e2adee193ea04ea886b563cd16ce21b29415a968384838edb17d80a12356c3 (by decide +kernel))
    (s 213 (k 8 14 0x1110c79d02e33541ce68362af361b2ade8762053ad1440071b0c55bd0ec474cae385c30f1b739b0563ceb4028071de71579a0cd29c6bd860ac79d680500e3f1b65b1579a0d864ec7384c79d76d53d078ae319ad7b0f3f76ac7e29529e833a45c66ac3c6dd2efd44e77828a90d8bd00b89d3201b8c668f735aa592daa5ad078b8abce576b61deecd2a7ee7137d92bdea83651ab31a636946a2da8a9c28f7b0f7d10ab970b8b628685a73c0dc2a5ea032e788e128b966463acb1d92837003348a50f4e66a946a81cb6ae876fb (by decide +kernel))
    (k 6 9 0xaea5911829821b16756b4731a3c5f3d1c41574c806e3c573b0d5afd40bd510d6ac798ed82662968311a3424edb17d80a12356c3 (by decide +kernel))))))
    (s 153 (k 7 10 0x2c8528f5a9af4a732c89de4d7e67e57ebcaa3c6958299ea74cb917ef28c6aa846a25e56b9655864cf2578ee93244c075348bca85ec1b4b1db59939f24d5abd540c1b3561a170b8be771a57258a87c539743 (by decide +kernel))
    (s 180 (k 7 13 0x952221e187c695faea4cb51de47bd1e3467a21dd0b34b9623ecb2d37d83752a687a5390ad37fe51966355123a656b9655fa831ef4a2266b7592d3a71e301c6d7e45e0014038daf86c306c52fdc389cd95030924b74ca85ec1b4b04992737ac13e1c2560a9dc4879739e506d5b9743 (by decide +kernel))
    (s 189 (k 7 12 0x3d28731a87201931f9f72087f1a56d90bfd265a8fd496992111345c8df72ae59588dd4325fb0cb929737de518e269a85e4be56b9655c4df54afc77553538f7a511301d2d8bf4ee1af15324e62960de8d225e4c82f60da59ae1cc939bd70e0f0e12b74c960a9dc487930d5b9743 (by decide +kernel))
    (s 198 (k 5 9 0x4294a032e42384b91918e554231690ec1c00fd692c3b52ac12a1c2535743 (by decide +kernel))
    (s 192 (k 5 9 0x29526b5ee3354a6cac7aad89f6b8454eec5a96e9e3eaa96645afd44ec0eb (by decide +kernel))
    (s 183 (k 6 11 0x2b2c50e85ac66e0d95876ae31510758a4098bd50fa16b05514306cb54c319a3354b718a9644675e66ed58f3a650041860b8d59b64805152aa2a16d5a33 (by decide +kernel))
    (k 8 15 0x793a653230c15c6885511522a1e94d5a33852947a447a931a36ab483bcb8c06696a6143e4b102ad67970a59d42783143a16b60337076ae3053ae736f915c182e33520c3567ea4288a8a6af10f4a6ad19e4ee7f68b41355ad1ad208770a59d4e6a968f2e14b053af4b68b11650fa16be4b0f93831daa4e31535119d739b14e1ed58b3a9520880d860b8d59e1ec13b7b122c7aac92645acf2e156d9641a962a20eb7ca22306e055101b0d59fab0214454994542dab4674bb (by decide +kernel)))))))))
    (s 72 (k 8 13 0x3cd4be5254c122d955295e34c98d1b59a43b00ac06f5fa50e5ff4db67b0c2fec91dc7801893a5d4d97291252a80adeb44dfe6705cac894582a9cc217b9f205cac6b32e1d0217217b085b551a737ac1fda3ff2cca48ac56956226d7fed52e24e4b04b5e55e74ac13a01255b25ac3028e53a771b5e4b6a873876ac5314c314f969cd0ba1a2a263f520e5d17062345a07e1a0740dead5a53c4e9cd133f89c6b2adcb (by decide +kernel))
    (s 45 (s 144 (s 186 (k 5 9 0x254b2873e0570f8e97d4186398b219e6c6df8315a08be3d1a2f9c022996e3 (by decide +kernel))
    (s 159 (k 5 9 0x1b3e9f10b8018938530f5ba50b94e0a1a2814688dcb75439ab0ccb (by decide +kernel))
    (s 177 (k 6 11 0x571347121a5cb15b9d956e14b26385a19aef54802d03f871a5384a128fd7c18a2dd58f71ea83bcaa4056ecc30ccb (by decide +kernel))
    (s 204 (k 6 9 0xa77d644f59519062d14c68c14abb8a94cc806e3c573e2b2946d6bbcd51518879c6598a5a0c468d093f69662a4e356c3 (by decide +kernel))
    (k 8 15 0x1928762d53ae1618264e32c89c831e75a014038c7fbea94d41920f15875963cead5066920e385c1a5ab61e7ee9760a418fc52a20833a710b861ba4d581332c85102fdc2d795101561c568ae5a3753145ccee1217c24cb7274bd05e41c8bf643499c2e1af2a20c22b2ce8c568b9cde36f5214273beb2a720c5e8d5a38800e31fe817ca0af490d0603473b58cd26356c3bddb661512afa500624e15eb448910b85a9f9f3050d14021cb35402ac332edf669dce26f72f541b28d59996802cff1364a3654c3244857ac6936f85020cb4e781b (by decide +kernel))))))
    (s 153 (s 132 (k 6 12 0x292818ef3552fce8e734b3158904566c32a4ee9ab2c95619044990c86bdee4240ae954182c88e8b (by decide +kernel))
    (s 168 (k 6 8 0x22d55953d8b0551a16b01a048af45ad140955b0f54eb8481cc8d2c286e37dbb4047183 (by decide +kernel))
    (s 177 (k 6 10 0xaba88f5acd913baf554d2a82266581385cf2afd44f83bc900af1ee406a6abb543e8c1894a71b5655aa159aa084c970d8743 (by decide +kernel))
    (s 213 (s 192 (k 6 11 0x114c90a54f945c382ab8617463dd6a9205f068ae36ad16172cab6cb931e27d0159a90d46d9e4433c0bc278f431502ee30654c3 (by decide +kernel))
    (k 8 13 0x8b12d1d5e4a986082c286e38510e30609dbc1355b2ad78a8752c54ebe4daf8d526d5828566a55c2e186d902e0b55da85755526d5828560a55aa4d2d5b861e4ec79d2ecd706dec54b558ed5ae152e94eb3ceaad67519f388c182e3bce02a61ce6f958f4742d674fb7ce20098304438ecfa04c054c3d2ddaf4a7e7c2ce570a6404c1267b0e5757c6158f3bddcab1f8849c812e01267b0c99c242f450b722fd9ab5e5440135a1b0e2bf5858f4372d18aa57c53a6caf5d178db (by decide +kernel)))
    (k 6 10 0xa49570aa3d52670014f58285fe04990d12216a35d707e2cf0500c97a5191332e12bdcbdc80aa4efaa15daa1f46070d5964abc5718a8384f0d8743 (by decide +kernel))))))
    (k 7 12 0x7482e1d53d942c868a1e54de8c75b5421e8a53d624f1c248fe007e9067a44e0de8b078ea1eb0af54fb98fdd5c79fcbd57115e2582702b074315118705c1a287c90a11d0156e5a20b87f06ff31800da6b80bfae0fc5966af902e9cc570e2c618242ba182094211de5094644ccb (by decide +kernel))))
    (s 144 (s 186 (k 7 15 0x8b9e2744c7ab4339b14490610c2b852bcd5ab35bfd99ff54f9813285697e28ce424159ab0c8f6334d894d926ac16b68b366a9cd578b046bcef5d96e1375c6d4e17e2aea9146c7b88d1acd4060bc5953 (by decide +kernel))
    (k 8 14 0x2e2810284e2a2086c59642f139d62ba3f5f3d5e041eee9b02096800ad4be4cab93568a65c35ad078a557f8102641c7593080838c48a4b368a9cdab6192d0034595a1cf9676f2adf9a27d68b46890b0c82cd6e5966f1473f25dad3da54c86966dd2fcdeba5205437f16ab2a6011af1bd7440b5b8a71872c5285a73ccd82fa89cebbc8509c1486c58ae8f92041efea3b67371b4abf5218114b19a3ddc8468d6b5a0effad79519ff28102641c60991a6485259b454e6d5b0ec760a593390d8fac89cebd069202735a040371faa802e8b314bbcb8fd57bad683354041873fb (by decide +kernel)))
    (k 7 13 0x12e4270ce9f028d2a2198d1149a449887180d53946b80be0c4887a5391332e95b2a32cb1e8c11856ead4bdc32d439a2e7365409aad32873e60d9250135da435da7415f8d957954c1f74c23fb10d595426ad794eeff709f35dad79508de2c01ae860d813cad50ac55af84f1e528332e5203438d8743 (by decide +kernel))))))))
    (s 126 (k 7 14 0x159533aa78e15b0ed5aff0e34c81e120c03f122c1f8e512e07a3707a956bf164172703e5324b58ed6202c198c87796be154b05bc3a398d1824707d2497be47438615e34a04ca8cbf08384d12512d7e112c216a3 (by decide +kernel))
    (s 63 (s 162 (k 7 10 0x465984b54667b2b1d4164592b4f9a0c2b25abdc8887f1c3ebb4c5d2c652a47d990c58166b58205ac864a8066f8e67f0a80f98ac564a4372d1b2e8a498e5546ab417844f1aac1e526321b2aa4c9a4d66317604783 (by decide +kernel))
    (s 138 (s 153 (s 60 (k 4 6 0x306b6549b67ab84d1fa5dd04d121d3 (by decide +kernel))
    (s 48 (k 6 10 0xdcc95d4ad16348b4992ba1e98529371f14d86f6979e66c56f1f25756b2380928b01a35e1ed522451f9572eacb325d045f085e224e1e5dbec56f1f747b50a8b3da8435aac977bb (by decide +kernel))
    (s 36 (k 7 14 0x4af853a005c1dab8e1f1a3c4ed8655bcdda8cd1aee362b554e9e3d5db6f55478bfdf2855823daa572c4e894acb739e12129c2c285775e1ee174fe54254c057a88c8f70b65b34edf41a4253850abaedf61b49bfb95261b74b0c84d92ce9e246bab75f17fbe5b015a90a1191ed96425320eba817a0a4e4596fd7c5d77bb75f1cb25602956884647bc529a2c8b5f1d96f57c5d781b (by decide +kernel))
    (s 24 (k 7 13 0x66e27d26e16ed4c961b1552b2dc26c0d5e6d16ad132db63b71e0f4ef3b61979dad96d9645b6f3370b6bfd5c4fdcedebaad5e5e6e13617b9b0d2a5c2993b0daa9d7c5e123ab55ba4e293b6dcaf8b2de1ed171a0c94ca6aaa734b23dc2d96e15c5d76fb554e29755eac268de9cd2f12197532c6b3a7ebe2ebbddaad0a2ad1da5561b5e64c1db41b75f17fb7da94ca688dd2c8f78f8b2dbed4e5d781b (by decide +kernel))
    (k 8 12 0x4d26f86549b644bab748d211d3dc937c32a4f123545d5ca50868e9b0d525d77bbd5b2ddb683484a6c34970654991ed86a92ebb7de0d1cd1757b94e0d2930c8d1d385baf037b94e0d297556aefce226ddd06d314474c068df45d58aec26937c36a6d42d4986d314474d56cbab21dee49bf8a8190949fa7ab09a74c6bb8a8190949fa7ab3a666fb2236e86949fa7ab748d1d3c3da2f93ed9094cf69d046a9323dd9611a24baedf7b94e29755eac269d385baf03667b (by decide +kernel))))))
    (k 8 15 0xdca7036a706b52eaad5df9c44db55eac56dd61b688c1d3dca70694b88de226db66486bab94a10d1d30da2b62bc1758def729cba1a52e13789f84db951aeac3698a23a643bd53ef14e4d9663118c19ed40f9d0cb27dea98fcfbdcf6a77964ba78adc8d6a9ccb65125c768b6663418c6c58324da4d0ee15e7d39f7f5f153bd58adc8d6a9ccb1519accd8b0631bada7dee7b53bcb35d115b91a9966b7131b160cf375b7cb562b727532db367dc7d98c4630661b (by decide +kernel)))
    (s 54 (k 7 13 0x42d31f9af966ba22b720566e8c500b8ccb35d2a2663118c19ad17cfc2500379938dcbd4411321ce5296196cb78a3169e9b2642f3edb74bb48bb1ca8b8cd6a560e4614d942ff00a47f0c1d57aa29719d769bc532bb4e8076bcc1558191f4052ad119705865f9ba4405113f5b1c2e5f66cb03e0448c66a935761c733b (by decide +kernel))
    (s 48 (k 5 9 0xa5b5acc623c8133ced7830571b0d31c85a36cc9da88866911c0d643 (by decide +kernel))
    (k 8 15 0x4914dd351e46b5272a379d35592452ba2eaf1b044d46a014bf81ad3263fbac9b6a35122740a912d58329bf943d49a66cbab23da8d352266a4246fb7a849e3b2de2d44447700923f0d299ae0bac6f7293e392a588c60d2699086899c4333ec993814d1ae1335906f291f0258a91d419643bb9ec5faa7cdc8c8f327021e76b71833dad44574f35a83590c9f6aaab25f5e4d8268dea4f12a4848de51b0da6b838d4e6b856ae379d3949e7066afc21dd631b6cdd2add136f1383780d7d5ee6eb06d97f686b526e9651ace9926c126fd97c17014f898b17864479b (by decide +kernel))))))
    (s 54 (s 162 (k 7 11 0x226529403d3c353d068d11a48fb7816b554c365a0cd5a70523f8193b183154bd1787871dacc52ed787ab0d1b0d84d9a854b3e605c8fd58fa0ebf4a1f19220d72b45faa5788e549ab72d8b (by decide +kernel))
    (s 153 (k 6 10 0x18926001f15ea604a74a86e3752c88cc5062c1433254384a774419c39435c0f8659a1011319162360e4925239979635ca89284966a8580d170070a30a12b (by decide +kernel))
    (s 180 (k 8 14 0x31bb7a52c22de3d96f19ca335a7a76b6c7090bcd95769176046b96e53885d13aa57230a72a15e397860eab35d075ce5296196cb78ce519ad3d3c579b2aed22ec237911a89185395650afc72f0c1d566ba0eb21de36dfc5916179e36029826ab1da895e68bd3aabfdb285f2a233019a191ef92f4c429a531cd264053baf1f0ab99bd52183ba0c3b6411d2b1cf041de647812765bb7df8d16eb57acfd80a727048138b094d56ed6b409aaf55c1d751b2506fa99a42dd325cab1fa4606b44d1688525661b (by decide +kernel))
    (s 48 (k 7 14 0x9b59f626509b6df1a91ed7392a93a533ac55ae16ab19a4493e871db5568176106aa2352c26d67cead6b1615e925527acfa97558a6991f04a6aa646a5ad94488eaac59264ed434a5ed7a5b9cc5e8ae3d498a0c5e25086807496a22fd482568cd568854735b6f13d58a88223332a123a82434ad59ba4690362ad6893264920e8d70b458e6f14b37c4f45539b (by decide +kernel))
    (s 183 (k 7 12 0x1283092294e685b2d37d25b2dc4df7008835d6704215fa48695ca52972e3b8e8918bc5aa45e9f0dd4c0244645dfecd74fe205a1c30c9168a5647b64b0d50a629702aa4cd711009a245cc624cb919ad0d94038f1d96d54d589aad62797eacce88c25345550640d14aeeb (by decide +kernel))
    (k 7 12 0x16b21162b25d4c1e86968b15b8e5433a58678bd1a273115b160b89a182d51a35c0f868a810608b851bc564b42bcc8f037c4d92e26a162db74d064165b3cb070add4aeb01bad2856090d2b05a1b7c5e8b17aaa141e8696e39535fe5e6283160a8e5011040f1343e1ba883045a26437a28924b4dae10b01d670057a980da0321a5643b (by decide +kernel)))))))
    (s 153 (s 36 (k 6 9 0x4e4a988f2a798d02e468815530cf2b5fae83ac73b7d0605a04c154313c18afab0f17c38c5717850f477933c1b2f1a0cd3618d6aa706bcea81204c46aa745ee14a212518f3 (by decide +kernel))
    (k 8 15 0x114468d41f498b249e654d0e2b11b2095abe2d15106e3503e1929164b6435240344292b5cb50d21d16e98bb531a05c8ceaf2eb232aa0c3cdac4a1a0c027836512125175fe9e3fa7c00c1245cd789a2421a3a7ebe2eb0cd83c10f6ac598d03e4675796551237495741874341805c72c4f0631b31a07c9eb354c3d53ad12c4b5ea85017620865f1e0db9a297dac9ce8060b412bce9701136cbf3e18248bb52ca151250b6d3247bba62cf3745bc5338cd0a8004118ac1e868c14038cc6f9d06334294424a33cd118618f3 (by decide +kernel)))
    (s 36 (k 7 11 0x5ba37b644b910cd8240f86d83da98d64db749e6e26cbf3bad86b537227a73651ac14a127d5e0d53f54733dfc7c2539828d7c38532951186d3cc15d16d9251ac49e968ac4fc066e58946aa459d3 (by decide +kernel))
    (s 138 (k 5 9 0x294c685f855b7c68331b84a395b0c04275063c60fd61a1ca7c7a3 (by decide +kernel))
    (s 33 (k 6 12 0x99e2dae0014f43a2ce56b35a948ab7ed20d4b62c9247c5ad916d91cd6a0d4b470b919d7ac24c10c132d87b903f158b45e1929168a5783 (by decide +kernel))
    (k 8 13 0x1120f2a9683476f020552d8b45029e498165f23c4702e46750d4e66fa086130e7207b11102f0c552bc183c14f43a2d798ddafb3400b35a47d1ea8352d8b31a4925e189288869923fd96239ad41a96eb85c8cea55f92b05d87261f2a5f8ac5d25a88b8511c3c181ec6bafdc6ba34746a6599104cb650ad9747d5ce62f5562f81104d4ac9b6aaa7a1ed58bb5c2919d1ad33c2b41a6410d87ca94c4440b7878306dd664fc9c261a25896bd53ad3244c413787836e69903f13a01d29d12d01183e18248b11b6b59b62cf3751b (by decide +kernel))))))))))))
    (s 96 (s 126 (s 119 (k 7 11 0x18f062f6bd4bf0b43d53c7d1bcdfa21ca34bf647b3cc64b7eaced35a6c27c9d9d961b52b2180dc6d1ce6fd32c9765aed99a445a70c78010bf1bada2f84d6af1c241b2a12c34adc241d1679db4e1f35893d78b706fd6d489a8492cf3e9a2fa0e187342ccb25aeb5d8a9806d349345c9196d366f3ce9128bb2c2b (by decide +kernel))
    (s 121 (k 8 13 0x1cbcb2732e1a1ec6d4fe09ceb9fbd2bb4b17e2144c161b5290b84e8f870324c1e6fa4fc7f00374e91146509a79e5ab9ac162e14bcea5783c4be8d8adc745d24bd7d96a456e4499a8b0df60c54d7058172364e2b4d5f2b9fca25d2b15a47b51af5765c1725aed74cd206a9daa5eb5da97b5249ab01bf501d21345375db3564bd01723a21da97b5740dc16eccd69fe6ff3fd634ff40f76824f341ee362b2f4663 (by decide +kernel))
    (k 7 12 0x3168ee72573e8e33473bcd68e831594d97c068b6527b8d868b27a2a12d411333599df5e0fc64ba712e54e6c9c7bf8c5496f8f06f974c160b4069364f25127e37192e8e17094f9502e14ca676db6838d0655bada9d0b4d89426416a97ac2f6382db3e061eb2a7917325a30fc7cb84cc9399f599beb3224b94ae6cba18568325c506e7924a12cf4a6f5d0f47c3 (by decide +kernel))))
    (s 138 (s 119 (s 97 (k 7 12 0xd9c48d66b50b95be7c57bfd333c07fb21e81429f38caf24eccf042e042f0acc82d69daf60f66eeb7067fbabd826162266d983c3264d8bcbb8eb2bd393f8cd6b0e8b663632f4c2c66b33aca0d83139369b59b9fd16d9e20be4fe59e63284eae3387bcb658c913c8f31fed56ad213a2e569e654d88e7347896caa9f9c9938e35c9733b (by decide +kernel))
    (k 7 12 0x29686db8ccc3ffd5ecb6813c58bd0ef38bd49a449595e01e1687aa4ce1951a67f3e59743d182fd3b754c2a0cd55d863703500b1c8de99fb6469c9bb1b9d64a7e73ab253fbfdeedc16bb04d2d99dd5ec462be47df0bebb2eb3c91381617e4f9b13acbd3fc9f7a4ded46604ec7685f8e148b82f9e1b40f8598ecbc6b55e3e5eaa0cd39b28055f2cfbaedf3ccec165b9df132a128a8b733b0bb2c2b (by decide +kernel)))
    (s 115 (s 90 (k 6 10 0x8607298c165f9c56534b6fff9565d0dc6af7ace01ae07a394ca4ff6fc0af53bb57bea667f1557bd1ccd2ff9e439e0d0ba5a67b2b86e511edd6f121efcc89cb (by decide +kernel))
    (s 144 (k 6 10 0x1966e19c1d65f6e0ec7ea6b5c7232caaa102bc3f0316c9c3e5333a0b8502d078aac9d39ee59539de6ed5944a8364cd6aaff6bb455928dfc193235e7a3 (by decide +kernel))
    (s 153 (s 63 (k 7 13 0x8595a3e546b4223d866ca8929aadd779b7ed0fd6ebedb641494d55088f62bb85a189bac334129aed8bcc88f607b6cb24d819ea46635ea8549661b5c8e7ab6cc90d186c73759ae8b2da2dae0240527a943f8bb20ac3dca8572a0f94335fbc1825c67b60f43474bb85706a6153f44a4d148f619e2c96cbd485679b (by decide +kernel))
    (s 72 (k 5 9 0x2f35df32e85f534723fb8cc73ad14edcef5589ba64687d13f32c9166aa7ee449fe72b8703 (by decide +kernel))
    (s 27 (k 6 12 0x549ad0c1b20cd0cb234591a0cd9a5099cef16913730fda2f9e4252e95247b1edaa68228f6d53ab4329daa433431fdd5ecf3aa9f7e056090262a045368703 (by decide +kernel))
    (k 8 15 0x1080b235b4354805494ec7f5aee572b0c8fea1870269b42bd4d081de7c62518a6d0c5b6d9bac9489298664868b3fe9a2cc5911ecf6bd75591d77428b58962d31c4525986c540b9e68656146a62062bb0fd9e7ef3242c48c28fb2f56f4d5689b3d58250b91b6588a462836134e71d0c84b348e7c26aa6e7698ec8a4ba5da2ce50bad647f0c98ee150f72a27e6aa45aa538ca35c0c7b62a4a659d036d9277baada4525ea42a8b15d9650ac913259cecf372b6b273278f5215fe50f2ff8a68619b2f0749d4b531785fad87c9579a2d5ef464b470cd960032e595b8cb30404336af68d0625b (by decide +kernel)))))
    (s 162 (k 7 11 0xcdfab0c48053859ade3aa4c9d8c562f06aa69b0dea68129aecaf68d8aeaf64ae58571dc1af3d19cd3cb33870b6554993b0c58355f5b0d92b961605e729a3d5ef4637b954173d8bf4619a4b119f7bbb20ac19fed26824c9b2e1e462b8762eb283adba409c272abda4d2ab0d9670b02f3d1ad3 (by decide +kernel))
    (k 8 13 0x19a1ba3f3fd62b325533f810cfc581ce42bc1ce71b0d95e6b74605e755099ee57fb64d5350647f76bbec88d73e865595e3a766606a04d56aa55c0cf3395ef61b46802b64e1e3370604d699e42f3cb9787929802e43d3cc5743150a4293864c9b159783d1a832a8129aec94af70c57a3548250b872a062940e5b8cf217a2b9787b2d02feb65ae4874550f0669cbe81ae252bda2c57a30cea5cbd4c0dc6b4cd653a3bfea52c3f4bb1553f448459bc64a72acf36d2ed1996d623cd4ed9825e0cff757b (by decide +kernel))))))
    (k 8 13 0xa9e3ca69fee0e15c9456e16d3ef17d1c9996da38178354f4d3e45f43e53ffc0f46199499fcf9a30cd165a4a5d9d0d0664fd4e6e9f572fb0f9d6ed82dc663b1e3474571b8d71b335692342b2e12a7d5fed68b743b55a626580d1515146f745b5a2a5f98e64a81fec2b61de5c939c29199eab53227d2ee8bb433eef9c2c2b41f2d941f1a5b2c2ba2ecce3fd290633391a7ddd6ced7daf5e9757b52e123346f6fb7697bb099db92cba1e8f86d99399d14cbc1f3b728cf83f6aaff23f18901b8e56b6aa633c07d35b345b93aa5d9b4da1f8d86635e6c0c16ad2cfa1e8cab (by decide +kernel))))
    (s 119 (k 7 11 0x7944070aaa15bad62a2eab19aac0da8414d1766a90611e6b0382474ae47098203a1603caa80c2bb1c2a1e1932e7284d284b8cd9e0754e8d537b6cfdafc788ed939246959dbeca6ed7e742c8b (by decide +kernel))
    (s 115 (s 103 (k 4 7 0x2a4cf390a41e1591c5217e1719d4a16e3 (by decide +kernel))
    (k 8 12 0x1b87a1b579b30e64e93434d7ee4d4f19a4ddabd1c64ffe2b6590f5506db5b6a97cb4e7e25aadc2f0d5e9d13260e46bb753d10248ebbb3f9abd3a2d78ad5fd147373349f6d95a723c1c57b5c28250f29ddaff5606152b29f38a70667bcab54015a130c824c8ff76aa991bf354dc5817ab3b769033650990fc4a6ca495350e1ca91a7f9537a90db95a58d7035cc54a66909b97ab19f3cbf1ffecb064475b67a1a2e50ad5afc5a2c56a9cad2e4685b8d56cde27ede49d3e8ff4a6d5a0e69add9a965942f444be90aecb15ae5c06e0c888589301b878728ffe6ba0615eb80cb1af550f4535c85dcb6ad8b (by decide +kernel)))
    (k 8 14 0x17b41937a65d981c92e98ab3f462b6ea4bb4ded6bdb9c962b1754a10d769940d89376709c522e130403c594bd63b7068abfeabb382dc6a936ea53d1b5c8f13197664745d4b54a60b91b8f123d5301c7a3b198dd68a8660645ce58e036db21176b45308b64edc0b99c84c95dbc8718ae25f2ece86db6440c8b6daade400cc9f8cd60e15a712f13e0ca5586444a478cb0454180c89d30a9684e6774353261e6c9e4a97e0382f4053d553f92a579de291a0c0bb515d195d87f1a9dbcd23b6db0e96c9970246639501c17c95241b8cab (by decide +kernel))))))
    (s 126 (s 90 (s 119 (k 8 13 0x33eaa964e164301fa9861ab4dda3c067bb47873bf1ced7e5a4861403042fcae56e111c0ef586d3ffbf771b45ea70f0192db5cae2c018d0bb0dda92d5a6a9067599dbe3a1fa4a37105619e3ed3e71e6634428062a1533f0cb8d5231e31e60b42f62fd6b24301e2ec168d7f5c516e8f0bc63cfd58bf52003d3db57a9b3cad39a57b3ce98c89140721e8acee4878a45e2fca42ea9806158edd5ac37894f3ef158f3b48f2ce9b42969d2d0a11ecf3180e92a7ad38d0648e677e382eb22c8bc8ec90a236bdb7eb3e603a4cfe3ee3cd768f297f05db6c50e677e3dcb170294b50d079ea6290baa60185683 (by decide +kernel))
    (s 121 (k 7 13 0x6489fa91ca5614c082f43a260f4be11af095bcc9c65e93283fac4bb54bd8f852f5adab01c64b9a9a9f8a41905e640f5a418970379a97c0d4812164bca85cfee56f9587f191b20f967bf0736d714ff1b9d82ed36b709ffe5c1697bcdf3ea7f619a856c8c6b3ff4818f37e20bb2c069902f3f98f8c9bff469fedc71937c495282a9c858171954c8401b9663 (by decide +kernel))
    (k 8 13 0xcb5c9af7a2ef0d646bee40b43956159aeed6243d8f4a0553fa541a1ee32e60375b8785ae772f476681d0660b739ae8ec64344877c139cab31e2d8da3983ac947343a5b57a000ca81699382e93646a65e736c48cd9f63f1c82d5a71739b41b6189c0cd263c1aa684cd13f8a07a334992d4b9034c98650953f14c1765b018260f94e11d6eb68f03d25c0167b2ea76e3549cfc525c8aed6ce692e753b9fef95ac567cd534463063cd868b579ab0f56f954e8cccec13e75dd625a7dd6ce6df9f2d2a37325b53f3e05763a521b33f4bf8b2ace6dafeaf41ec376f267f0f33e664d07e3 (by decide +kernel))))
    (s 119 (k 8 12 0x62c9e95e942d33879535c82786d5c7a1e540cbd6631be95e8c95725a8c42c8f1a78c168d71cc0d9adeb2180e136be9ac99fce7745b078691267705ced99fa0fc609f4b1006169c42e86c2e1516f4743bae866d770b50133c8f22fac9170e56eee7b2739b85d099de2a11125333acbbdb431adb0cc68ffe16a33df1c690b69ab7f339878b5953d983fb45c67f789fac2ccf6fb6afe4c618f328dd175061564b7b87e66d05a90a2dc8f76d0eb28580ccb868eb95e7998a9192d621acc305a35d822c92f7903cca361b73385d9f598acbf799e2e26e95956643df35c275ca9c2a9c2c6ff45d7a9da7df090667ba180c2b (by decide +kernel))
    (s 121 (k 7 10 0x99a04628ce1c0b33b9f097243ccf0937de5e3414dba42e07c5f2a1f76ee40b14bd38e46d9f03170312fd40b94df70bc195ef726ad964679c2e6b8cd77d8867e054fd504071ae5e2f589603 (by decide +kernel))
    (s 125 (k 6 10 0x3150a0fcb9b496d964b58b2b8497702e06158668b6a4e9ce342cb165cd06d17cabacd17f87439fee2d1661e2c1de8799ab1c978b2e68a4502c663 (by decide +kernel))
    (k 8 12 0x1496de1b28a479c0c3253a07d012550833c5f0ca8c6836c21fc790d65b0858f3e1a042a0cd1d596372f950f724590ddcab019a68f539ab86a2d4274725b6781c17e3718a514b9b26f6d16df6ad35667f0d950f708b8520aab34735dc332c064a03687096a91eed6203e165dc2b75a845ded6ce45bad4264ce62656ef870b516ce29c2f0416d4e381b03499a4d5a166141912b18f3f1b0cd616d2fc96f963b616b9016ccdf6d1c36d2ecf990d7c8531e6165dc92a782340a609f702cab0af947bf2d1d8603958ee4499cffaa96032accb450aabc96b8618ed9254b73a39568b4bfaeea528f05d8fc683 (by decide +kernel))))))
    (s 121 (s 103 (k 8 13 0xc7c72582a60f51ba88f14bdab6a61b55be2e1679a7f85ea04604e12835305c25078fd72f69ae5b56b5b4d73e16479f0495daf7136681bc596639fed5fc933a80a76b428cce130a8dd263cda6f9ab5ae16c3e85f69a959de58ed7e17a914817a7d98a1aa311d96ecfa74920beb2f5cd7e97a6786a8d5ae7392b0af2b51a33549eb3a111cb6af53a972a7dea5ca0b1182a550d0db05d96a325748cfee7a67f27de5a5603596d5fe725bbf2d993952e818d776598e9776352fbcc52528f52e423d4f9f0425d2f31953 (by decide +kernel))
    (k 8 12 0x2254f0ccd8adbd876598d1bd0ea9c3f6f61a57e73cc5f9559da348534ad0f6a3b469e64698b5185733556f333fc2f2bf9a6ad5c086fb35cadcb7554cff48fe5f8ff7a3722cb9c6995a16233543e26a1fc53fbddb33667596c30ca5e05c32978172fd865cea358f7004cdf71935a7c6fb3fdb9663549bef530a9a9da06ec6a063fff8d15616df27dd2ad39fda644f1971ab2f6b4c9ffcdf2174b034485cd558a9234c466a6a49becd4eec3157958ed2bd0703 (by decide +kernel)))
    (s 119 (k 6 9 0xe5e836d2e0dadc1ee7cd878cad562132af450d6ca16f58304e6dcefcf3e1cdf133bb51161fbcd0d52debccd03ee8384063f54f99f88e0b8ac2b (by decide +kernel))
    (s 115 (s 137 (k 7 14 0x2c6b13cf33bc6a517bd7edaf8272128500d99fb82da3cdab267395ee3dc687ff2db159d76925dbd69bcd83d97292a7632cd1f6461d2d7d1313a9fc8c16d9e54838668b3265902f47ce6730f356ccfc986cdab2c8170ad8b (by decide +kernel))
    (s 145 (k 7 12 0x1141bde728a9724b5c2a61ae2c16957d209b658d3549d75a45703d1d8d06ef9b3c6ba1287e3bcb1f79a2fe852e71e156e592de5bb5ca5060897da5af998a2a76306e350da5fd6ee56d4636fcb6a775bf85b4fbbdb609981362c2b (by decide +kernel))
    (k 8 15 0xd4c003ce76207b976ac7ccefd4d3002a2aa7e4a1533b02fc7cbeb6a3c1be0e85c592d62c76af069b650fc5a186472a9bbbd0331da2956a45b85673b99d96d83866856edb287d00aa4b8de2e0733b4569a4b4ff615c0b9dc57e9e5e2cd284fd5a6913a115b97a3c72f43c33034e9360b8ce843f2f31dccee72d40de6706632d4310706753b39df2c1e8457e94380a053fc5afa22a33db8d43f8f421a6469795b96e3 (by decide +kernel))))
    (k 8 12 0xa525a7ff81852a58eeb5296bd950f96a5f64dcc36e9cb6ce6c1b8d61c0fce64c97ce6bcac1bbf8d078b47a531e8cb9fa86ddbdf285a3acb179cd8381d66b207b4e676b7a7e5aaddbe0efc5a739fa9cc0db965b0cd553397a7399cdb0fce4ba312c143fe836c0f44e7e98663b19ab5e8116022c085e9ad345804a6bb19a94e736f91eef9405fb75a7435d97e3d5e5418560974b5f277198cab (by decide +kernel)))))))))
    (s 159 (s 108 (s 120 (s 121 (s 131 (k 6 9 0x1c976ef4d36527fb33b96140924c9c49c9b4daaccb7dae0295be1f102ef6caaad419891b9384d2489d8f4cf7b780b391b92a3b49b3c2c99a15b13c1d5703 (by decide +kernel))
    (s 137 (k 7 10 0x7afcd65a45bb032a9bf25fb135aa7a0cff63599788de7c3ffaa611b41fe4a9721fb6e598cb20dc69b68371a82d0826c285416846fb0c9fecb69e77c893e7fb31e5f4d7e8b595c99fee46ae643b14b8ad0703 (by decide +kernel))
    (k 8 11 0x18dbca536c890aff489705b6d7a33b338498f4c101c320b5cb11964320c02eeccc659110a058ed41c0d4b62dd2c507f25dbbd19c0982d1398667c9041688e66830c6ccdc9929250e4b04a580f0b2507d20c30e8d70352e320dc9345fe085037ae12e4a981966c8bf32db224db2db2c0db6d2217da166302e460b756cf1139ca57c4f30772c91352e0b31bb5634f904a5daf0b3f82d4a4168405c0c06a570c82d819adb8d5dd1bdd8d4d09cb52c46e3 (by decide +kernel))))
    (s 137 (k 8 12 0x195fbeab213823673665a65c6d1f033231e1265e94bfd36b5fb33dd8e81a0c2b6ca13640825c28f27dc0b4afd2c5d2b1294fdf82e868b4d36b559e63285414b3e7c9b139b02cd6c01381f8e12237cf43bcd9ef6b8f96a0e83e736ce0b506191bd550f3e7399c6a5865c3f03244cc9c0d474b17c05583c8dcf95bc4fdfb9aec95a59a068394bf7c8a0193a1b4b809fbe8a82072342d1606d5eacb2dbf7d7244b0fb4d52fc4dcd872b4e94bb581afdb0cf1c6879a0e56bf7d0f1a8064c9327966086b9199663 (by decide +kernel))
    (s 125 (k 6 9 0x2a5d8c9e3bd6870be12e57788bc242f7ecc4ee6854160394f1def85b1d0c87b33f8a95a3ddb34bf5adebe392d32663 (by decide +kernel))
    (s 133 (k 8 14 0x6d63d2e576b947ded4aa0b6103ac8377ef98df3d4f5a156697ec0b5caef644c369f7fc8df95d2dca1bd4f72e12e4fdb82d140ad667f6bca53bd3d6985be4c6957e583305a25db919f20da7cc36af353d8ad673635b970301da91740691bd687cf2cd2a7e1669024cfd4681156160ce12b4b5a3c89c570751ca95efd91545ded1589dad1cca8915fb705da837452260b60f53e3294e6776b614f1902b3ba812960cf0bb1a0c11a0c01dad851f977932e07e32c83753d002d1ab5ae7f8a2e7360352ba0754af0799c4b85ba509f90119bbd8d6e5a96559658623 (by decide +kernel))
    (k 8 13 0x166d60ec79a4ef72ccb0b1532e3dfd5554f83dabd64b33fb5c2c0bf1b16a34cc51280db26953c79795ad2f126993eea7bd7e38583cfbb322f6daa34a9b2ec3e703c2e16b30353e130386b5ca6a7128b38cf91f304c6c0f0b1e615d6476929f7b1dcd99fa5374cad1acaf82e3257853f6666a58ed13c96c63ce170bd4a999ad665a0cd6b4da3e9e44b0dde68373e4dcd22a3b3391f24c9c8daa2da61b9c0d99fda749fe6f9898b3c4cd5a7669536ccc4779723310667c265c732056c3 (by decide +kernel))))))
    (s 138 (s 119 (k 8 13 0x7e5038da044da6b9e8e8445c3283f1a2e8c16a0f3a2e8c2b542bd20c41e321dccecd69ff197a06858d2240d0b52db685f63250a41dcd8cbd22c022e85a964adb7c6db42bb1ea82858520ca76294033bc2ca69541cd45385f8c57464bd7e50566374ecc84fbb8dc6a0c2d0bf2fd2f4820f197a29aa7c961e830ae1f198d01433367f22f87a1c2bd188d428492fe46a0c7341c6a268b42c89c0dc715c2c2bd62a1b4eb83781a0fd3c7f4a578e92631cc5e87327e516bd6e381a1783 (by decide +kernel))
    (s 115 (k 7 12 0xaa618ef963f0b73da69fe3dfc09ca067c987ea70b369accd874b4aa9b41d25061665daa32d51843b323ca330b9516fb7ca4c9036c3a541f8f96e6d54f911b3eb2a1533fdfec3340876143f7c5619463967bb0ca0fbd83064ababda2aed72d87a3d543fd2e796742160c4a78d3fcb244effbf481ba593ed719e3a16a5c64af34867ebd1a3305b07d542d06e3 (by decide +kernel))
    (s 125 (k 7 11 0x39be78a6cf41ccd5a0dbc360f6115d9794870acb68721244e17859d8743b9b7358303311ed3ff5283d9b63f40c4ccf66906e8119cb4fbb87ed630e6c91cf0fae1361fb6592ac8980c33641b6cf04bf7d0b127735a6fd743b063 (by decide +kernel))
    (k 8 11 0x292878120f6b07d9c9503e8464e878ee50f7ede25598c96e6eade103b3c174795b74fdacfa1dc16b9113551c8338192837a9a65c17631499301b8d971205f048c4abb065aa5a6d93df4339b82461b7ab6f4540dc2d16f8997959579940fe53d12c26cb76763f1b6df38e5fb2d70c2b61dcd00097ef8e6078e061996d9f48b06989f993ffbf692c2be3cab4d83f64c6e9634c2fd48d7ccc0ccb12fc69f02ff0ecec683 (by decide +kernel)))))
    (s 84 (s 126 (k 7 10 0x8563c67cf6a0371fa9ed429bccb4195e6b8204654f61f9eb283b1ee7c3864a1733ccec384c24c7a3ac99e83e18250fd16b3781c2baca1fa02ae375953d150b0683c6a31cda6468407c1c9225099180c126301b39929870cc94852fe90643 (by decide +kernel))
    (s 150 (k 8 12 0x4b7983b8e1235d4e4d6c3f3badf3b1cab2573bad33dd6e2d95b2e733d7e361f0fd7336784e0e1d0e12036531e8cd58f902ba32c9cd66196c3118217e825719a886dac780f85c6ed2637030ed7ef71dab166354f63e02571d8fc6a3b5b063041f172c126f2732ed783891f46bcb0791fd757b5a24544ee5992138ca86029762ac8e076931e5609048170771a4453cc846aac7827eb31a1643 (by decide +kernel))
    (s 153 (s 90 (k 5 7 0x4257c2d8e1546aa6087b148311f27ef29a0cd72385af534c7fd29643 (by decide +kernel))
    (s 180 (k 6 10 0x44c2143a4223948735c8ce91938964b4a2ddeb44cb7cb7720c745d198c57073941f0e9502830cbe28763 (by decide +kernel))
    (s 45 (s 174 (k 6 8 0x4257c28087418f87098b1d2c640660932784c9c4b8190d9596e3789a1e3518e6191c25781087d29623 (by decide +kernel))
    (s 78 (k 5 7 0x177d22eeb2a8382d29131a264c3a5e3895a4829623 (by decide +kernel))
    (k 8 15 0x64e8880530d231ae88468d116536c6b9725c91eba61e2db2d6435f0e9494861425d6496462a218b23a875c1c24eb47abc7116921b0c14cfc48e1b4cb81a0e8b6eb5962e583c8c8709d1da513272e1b0c14cf9581a0c145838d1958e6c5a786f582c9c82172aa7a0ed3c73af036888a222b59be46750b6361bf943e6b29a353565817c5023dc8d6691eb23a5af87eb992189775b29b35273a2489799b1925191ad2225f0ea37d99382a9e35d111126c60a404b7ca112a0f86e4cab78ed75f4a0e8ceb148d657891d4587ae122a658e48f0341b73 (by decide +kernel))))
    (s 195 (s 162 (k 5 8 0xf5638a4cf41a2f1fc00d19e7cea3b5b2c4ac29f7658423a5b59192647d643 (by decide +kernel))
    (s 186 (k 7 12 0xe5152f558656292bd4b95ed6089e29514364fd71f46f5d2e83ac17be01920d9566fdf0047aa55a24cf008685b64e919be46f922f1b1966101a28c7c43930f87c96040284b12db654f2224c8ceb1b1aaa1f270dab5f2903669e51b89ad97ac13dc85cd7c3f5252189655b9c8ad8cae9741d6297ae5506dcdf6a1eeb43149264b87a3d5e3ad6889769b2f9ee11a13 (by decide +kernel))
    (k 8 12 0x297465e39b01b786f59abedfa91a17699552d06ca75d2e5f8ed6caf5e28582549060f1ceba8d828dea79d482211a5537d8c148096f940036aa4217c37273914981acaf54eb14bd64bc7b12b23418ad8cbc52f5ea9d64a0a65a0f0367b76fa5cade8524b23419a4578675d46db980d5263ceb56c76a74b5c3449e54b123a8707f6a43b1964c8d3f4c287c3c0d828dea78291674250d8e56870dc9a13 (by decide +kernel))))
    (s 162 (k 6 10 0xab28530d96c19e83b4d9f47e3f8b49500f4679f3a8cd20487eb956188cf2c2b2a5233db41a6a47d643 (by decide +kernel))
    (s 186 (k 8 14 0x169a2223a29a5348bb1a742084d723464e25a8d3dc37c4d450b7cbd7a5f0f1b19e6c29fab56a46292bdb5d2e83ac9414cb41e647235e561b78fa78d22e89adeb25138cdaa55faf86492ad1267c46f128190d0b06d8e688f6cd6236686f5261df36f968a06bbcc9ed9ad12a4ce98ad28cfcdf28a5790b87a5896d548f3a12ecc24e9a594dd21af86399ce8ec684e56b3328d0e9be5299264090d6f539d3c8b1b73 (by decide +kernel))
    (k 8 13 0x4691e2474b9e188d216344891d2e78760876ca9c1a0d2288d2c936234688f123a5cf0ec19ed127424abc346c6893a1255e1a36315da24e849578759d1631bda24e84bb235c384858c876391bcf6a731a4ad0e1926dc9be41646256b4e81b6686be1b2a2c8ec62348f1204f0ec21755cac92f58a65646833ac0db73d5616b2106579e5470c9e16234c8d4b119e7e894ca464355f2553ddf65f996605035d80d7cbd3459a7be47a5f0d26b1252c75db (by decide +kernel))))))))
    (k 7 13 0x3384a7e86057e2c7f3b6d0bed5dbf8f132d076315d39299e83e182745654fb0158654fe0e3b4b129f55c2338563f1a8df320d65507039553d0ecb0a96e33a2ac554a5507f5ca5c8c9862324d11ad616ff70f5feb6dac5d55ab5712fc6c1096dec701b836db4a25a97638ce07db35f5b8e1c22092646b54b4003bbe92ff9459c2489991ad41c0e4643 (by decide +kernel)))))
    (s 66 (s 126 (s 156 (k 5 8 0x21309b19256b8573b0514314cde9c84699924b8541012c173c68f5a3 (by decide +kernel))
    (s 165 (k 6 10 0x396ab0b281302ac32540dd2e5753b35208dcc58470705bac2d8221bd6744a27c866e1340907c2d56ad683 (by decide +kernel))
    (k 8 15 0xa6a32c22639503f57eb5acaf11223b0d1a9b0d9298a9daedb0620b40dea9d609a283b3713c9494cbc2fd7c2d68375d512041bc8c86f58a4c72ad6578b4df616875d19561b15a9d8a4c41681b04eb7520f58256810a32c2d060aa68baf482cf644e14ae122902ea80f05a28a8eb2b48381faf861827964e43d0632dd82d40898cc6d032e54c0b6e1a498c837c95a2afca906edb70e1f59b74837d531b2448cb4a708d73a64a9dea3a94a0c34ec6494469a281b7ac037197506674c3a265a2f971d8c13a312198dd7544a410debc70f850ab5a0f0f793b (by decide +kernel))))
    (s 132 (s 165 (k 6 8 0x3e0cb9ae86163a53055c2f9f81466ae7e11908d126dc95db88aaf5495d9d8c93534c40e4643 (by decide +kernel))
    (s 174 (k 7 13 0x124db897a4916747b684664bb19ad9cd6982ac4029835b0321c8f54d446a04b34ade0b359b712f4922c14ebd58daf492ec7e9baa1804b0524bd3b8d67b30c02d83c0e20c4021c8cb77aa40db897a4916748ba2c62984ab10490506709866f0321c8cd692fd38f46012ed37ca39fad6b2f40ceb61ebc449067479b (by decide +kernel))
    (s 183 (k 8 13 0xa40db8971da45ea89cebc4c1e49c2e94c68ec78b5f88c0d56492aca6b91ea9a88d4096889cdb8977536e885322c14eb464f83f0b458fb2fdc16072be084d723d59511a812c3f60344bba9b70a116748a8e1749d1d8c957b8875e814ee3a24d5335c8e922146812ed368ba7f01453f75d1e5aa68a2b72e48cd83ec64b2321bb3d55189d1208797924484881b75b0f59291e4e24838441d679b (by decide +kernel))
    (k 8 14 0x2cde6dc4b8ed22f544e75e260fc206818d1d8c15e971acf66188441835b0321c8e93a141a88c4b4501a705c6e5490acb6f9f0d97e3749b7acd8ea81699e048c86ecc92242440fbab8e490f2b75b0f5a3276489683053acf3639d59195a26c096ae56034298ad681ba9da26aac0900daab0245bb14895a6f55c72487958224eac174330c7248681b82c564e4779a34b1bd75910250ba01d3b30872341d2441d781b (by decide +kernel)))))
    (s 144 (s 156 (k 5 8 0x22446deab57ef6212c14a8eb35323175d362de83e1826dbf41f363e76be163 (by decide +kernel))
    (s 165 (k 6 9 0x139e4891af0e96c684d54c8c6363cae544e75ba82c520868d2c8ec6f5829de49804791b642f1532e070ef2c2c683 (by decide +kernel))
    (s 183 (k 6 9 0xa5f3d2a0ecfaae19217a0f874b0a1464832af5595c66c14f8d462a82132c460a0b5589027870b68b566a0cc7c16354b89a55226140e4643 (by decide +kernel))
    (s 192 (k 7 11 0x14da589866757ebb0d8e4d78762a760358ffa82d0992a506f44cbc48e63c6c7958e58a8ba0780624647519991637ae95974620eb44ea549449ab3590e464aa0d963f55c997038683 (by decide +kernel))
    (k 8 16 0xa58541aa9958410d9de9d97aa0ae5d650e15b3375a2dd443172b29d1e0318a74f242013c18be84b84884b85c948c868d80531d2b17d08dfab0dda5838a9d9e7ea0b426899f636b9573ea9091e57aa2733ead8cebf4e149c8ea136cdf88d3b1bd60a779afaad7c3ace8b1caf8d5826610e468300dbab64520a83b2de98a441aa8d89828533304d2fd68cc6eb088d8bacd56ac970ec1e7e84b05b024643c3d8ad81498caf123a8b0f5ea883ac526ab5c34646833cdbe4548f95be6324791ce6458d06880f0f5bb3 (by decide +kernel))))))
    (s 183 (s 180 (k 6 10 0x1174f0f8e942b074e15e58215e116038e2bd510e582c105288ccb453183c580a5c62a0a65fd643 (by decide +kernel))
    (k 8 15 0xcdb3c845d3ede75bab1eab44a35fb3638fae15c8cad3208605a2d30b5c2d1cc60d8689c13d44784bc60f84e172a239acd4841fa04496299566765aa632cb174387428b490fcb3505a94de9132d1d063e4e158ed384834531832ddcae36df3a6b96216d89d3acd8e7812646358e6ab81d2532da4750f59aa822b1806e86e5f8f5e81a0b153aeb2834543d679bc528f4898c73f79d6120e17078d8dd9d76ed2b409b18d8eae0b15b16199353bcae95956bfa753183427891ec3d60941d2a0d075e06e94964e05ea9d66348b4f39c2aa21fd60ab5a661686630745b (by decide +kernel)))
    (s 201 (k 8 16 0x5258ffacab4ad72c9c57eb5a40de554ef93231b1c167990475079b1bd72b87418260eb840a4ec272e384c120c1e2b5c260eba8ddff68fe4d9f44f4c1503337510c5e2c1c4307fac87aa2168c639d3d885b567f13a639e10c8c6b65aa3a4a7891d43d6636db03722515971d8c03629a1b95e3d7826c206e0b153ad150f5827090679b9ca51eb02263c4e9074991637675dbd5dbcefaa7c8a64605a38988abf426cdc7d6d916e9430b5c24ea09060eeb74a890fe137bb938174990c74075c2e844d7e3610feb0550b5c2a050630745b (by decide +kernel))
    (k 7 13 0x95a65fac12b409918afd681bb4ad65769e4d258bfa42769caec360a0b74607e1028ae8d6ba9d8e4f2c2ab472fc123c6c7059e41550640e4647518d8debc70fc083f563caa0cd681f4675eaa1c948e05c9f92c384d6ed68ceb449302bf639d07cf54d9fd7eac7502ba35ad16a086724332ec38d17ce8146a98f075db (by decide +kernel)))))))
    (s 48 (s 156 (s 126 (k 6 10 0x6a81f4a81aa77e93204e831a17c92253f05a548c7620bcca06123d67519f5320a60dc61e19e3bd75afb6dd1b06b89683 (by decide +kernel))
    (s 144 (k 8 13 0x4684941ecba344b28d623655ad54a3e34fa12d544fa26f927a30d1a7d096cab5896eebecb7dfebdd2f4d96c1d4d724cab5b0d1a6d5d75e9f5896caca51bbefba5e9b2d83a9ae49956b4743012f0f78916fa1c946fead572b6543aadfbc8685bd52ecab68912b1c0d3c041013d8283a3d4a110c950753b14f0f19a780939543e810411b0abc3a9d8e6c70c7d8a7878cd3c049e1ef532a834245c686541e3ee960eb4e08aa7629e1e3651274bb44892af0df281e9142c4f70aa80c454ed56cfc3c6ca24cb766db (by decide +kernel))
    (k 6 11 0x2c2dcac668020aa45d548624eaed705840dc17692cc0b3b8f6ba4b27068c12c5828de64e342e95c71ec3d7aa20eb (by decide +kernel))))
    (s 165 (s 144 (k 7 11 0x248855a2daf5540e46fa221e560a7582a85553ca4c64342de95b82c1d54968b16da1d3325394035f5629503921e56ca6a8146eac5e13fdb821a163974bf3aaa27acab7393aca2541a285a3b59484f58f0b083c7db283a31042a7688de4545e39ca13d62831266db (by decide +kernel))
    (k 8 14 0x3570952679191d124a624655a2546d91a53e41d08c1412a312f5304f47563051bfb2259d22a2ab1da7445a64af1501008622478a3b5d8cdb63b6c3ea5d72347e68953ce84aab74aa897f58a66fba220c8932aeb2471145956db294d9c6061435a3a11a271ed66995c1030a2c8df64434742ed11d4ef3224751af6b40dd2a8d059639821e56091159c0a32cb304e093190d0b053ae978e2ba304a8deb567698563d4ef2f4c86d722195e66c929037059a905085d2b278fa350eb898c86f59d5ab32492691d4f919ad12e5645d2d6991db03c2d06fdb (by decide +kernel)))
    (s 183 (s 144 (s 54 (k 7 13 0xd5951182c021ea9290c948e6589ecf6edfab95a14ac041d4ed948ac48f1ce7141bd210934532802b008e541911e646b878fb256022a768b15178cf6e2837a421265bbb515a255eaf6b55caf327592d10a90d0b7a5660a880cd223cbd62b84cbf5f49974b0321e3ec17418d219ac041d4ec14948624f1a262311290fc787b (by decide +kernel))
    (s 42 (k 7 14 0xce2dea922516c87ea9ae128594ed73c01127e582b96ca554a2332d56c28535c9064cf5581c8dd44424062590cb26449daeaf571243cadb2243acd64681521a16f4acc574fe028f8ea2106170b8329fb0dbeee801f960ae5e24afa5119967b71395a01cbd66995fae421643c3db6469979d1289106899cc90bccbd679b (by decide +kernel))
    (k 7 11 0x34f8dc4f9d8e1e1fa9b3c28cd60e5423d511094212c92ab039190c72a7b591636cc215f0cd60e236c890abd510197a12d560f2321896eebf4a83d7c28c40a8861a30ce1fa04093a469997e7342b9437c0e4643a2d9254842add50dfaa21bfabdaf5495cbb234e888795a289a2ba319902a825218d685829d6191bd4ef5ab3 (by decide +kernel))))
    (s 153 (s 54 (s 180 (k 5 9 0x1946b4acbef97a6ea4a43aaf32fdd3335c30391a6d9ab1aaa07ce9142c8b (by decide +kernel))
    (s 150 (k 5 6 0x6ac0131a307530321de405011ca4879cc8a3 (by decide +kernel))
    (k 8 13 0x1d9d2b2fdabd346ab31b37ad22b8e181c8ec32503f948a1674459ed92d3e64808ed295ea84b35e49170c0e462b69f1d052d775b44fde15cb2c7fd02c8acda96937eaabd511e344b4a63b4998bd35af037db5f224f4d1aadf245aad8c140508123467d9d2b2fdabd346ab357e4d4303919ad8e93ca424645e2685298d1e64808cd545b612cd6688a181c8c56d3e3a0a5aeeb7db5f224f4d1aadf245829091c28d58d19a27ef25918574a2e4146bb16b60f2352d110a2ab0593f05af0365bb55d29a2cf831732069c28802ed35425e3072210ed215e86fd55679059159b52f544253655af03787b (by decide +kernel))))
    (s 42 (k 6 10 0x320d0d1864afb562fafc74aa02b29f8641d1857960d288dcb3481dcec101a5808ccb7499c005029970e1e210a0643 (by decide +kernel))
    (s 150 (k 6 8 0x173b0450063466a7b76b3542dd28dd48c9036234cd1030a7fe514a32525ebf6b2540db6606576933a1643 (by decide +kernel))
    (s 174 (k 8 14 0x193e7bac875c2e6b31bf5c7c4ab20859ae890eab5c97ab0931c335b1a8a1e307ccc801d012fd2a798a532cd5062305cec2b2248315d1d2980db27128190d1224a36cc4ddad5503684eb0106232dda2a2e9c968bc74aa02b29d92d2a80ae2b0ce80af2c17021cb356080944665f2c9d8383ca976a491afeb21806c1a1a76cdc7d88c5e30a75d3b88ac1d3857966ae5d2b832dd5d68663078b071c91bfeb21da6c54cb2f74a06e55131a1609d60952c241928316943d679b (by decide +kernel))
    (s 186 (k 8 15 0x7506461b5084bc5192dd44b82c52a2876962f04c1b240c7a39ccaa06d17085a011a3424a0f5a8541012e14948723060f6063473940c8480465bb459283c5275a33543f69008ed235e86012c13146b4cb24914021c8f57079392d787b459283c5275a3b4d522a588ed235e86012e170455a4cb44c021c8fd7cb55cbc0b5806e572f40d2a858275ba6020f9344f59e6d1a12507be7476923f8552908e92037eb12c726c9cb8cd2426b9522e1753e44381c8ed6453fce8296b12dfab1d05a56b464ac7a9f9b4d9f590dd4c32d0f0745b (by decide +kernel))
    (k 6 9 0x131a7f561cacde0c8083252233d3343c7a0462a6c06bf1b26b1c8330c89c8b05120db238190fd6d4a7f15e3f51cc0c86a3 (by decide +kernel)))))))
    (s 150 (k 7 11 0x1a78e6765a382d60c6401b8fd69267ca9f3c1e361fe40e63460370fb4b07188e14f2e30bb5f3e0c968a2b2542f2d470b0732a29272ccd14ac01bfabdac941b92881aec90379993b646925896564b2a23e589b147902c936e92293b101e2fb31a1643 (by decide +kernel))
    (s 54 (k 6 11 0xb975844635a9e0b559d7644b050cc021c8e73206ac60a37a9f892388aacebb225829290e47399035632dda244957891d12edf63551a029042e4769b (by decide +kernel))
    (s 42 (k 6 11 0xca27c61f0b8329d92449e5b9029244855996ab5d3626b6cc972b024643acc294ff07197e1a5c763cb0572c5220a8cb24e26afa2c4843b4df6488d224c92341251679b (by decide +kernel))
    (k 8 15 0x179345829b79bc499d3250f3a22c1264579298218891bcd52e743ab18edc1204b1c9979593957aae2c70a4be5c56051eab86cc0c2c476b27e1687488c544409190cb774925a211d2d8e5399f2f028dd3e7e074996e455dac9f07e136448230c99e464300dba4069166910099bc4843919d424eac66b470a6ac8f009769b24895d1248b44a849a2228b3cdd77e971c22bd075911a804867cb31ab4a22b72d18387e86c89046199be048c8745b (by decide +kernel)))))))
    (s 150 (k 7 14 0x3540f3501ca88f55c00d9155f561bcaf54872b811b2b8102ba31521df6f16255faf146761b42c94a7ee40dcc9cf6a0443c4a551024a6f8ea6c8c6bead103f47a4c9c6c37860d0b95e5b1d2d4d2a11a978103705b28de39e17580d49a4771c8f6b6501ab5a36551bd7aa20eb (by decide +kernel))
    (s 126 (k 7 10 0x37219939566705c779acad00d93c731e8c72859940fe53d00f126b50b93e83190cb3a0ce152b97f8d86e34c566c3687b2bd76b8505a8cd6e0c265d3ee96b04f64698972b87e06b7010e4683 (by decide +kernel))
    (s 153 (s 60 (k 5 8 0x4a98cbf322440dcaa26342c130759adfbe56060f110a592e168305ab4a1eb (by decide +kernel))
    (s 180 (k 5 9 0x45102e4fc961ce5c6399183653af145a279f304c1c1335d7edc1b3eb052a51c16b (by decide +kernel))
    (k 8 13 0x2c9a81e4eb5e5babae172a880fc48e6b25e3e2559042cd4ea7275a306474a57a85ae4b8498e39ad8d450d183d0c48e0325a0a312ed65654af7b5d176086f40dea90708592a87083118a82e3f561d661646248306818d1fe4880731590da8523c44b8190d96c110928c9454c8affb5928de81b3542e560e831196eeb36a23470b408d528ddf6e113d07a7594488d4f55e19d4d74b80ea4becaafde34dd687804b84f9c14cb24a20cdc00cd3430505b37884221c0e46d913956ab071c31cf051ad601b (by decide +kernel))))
    (k 8 14 0x6ae16a81f1284639191d12f344bc335dd48cab44a8e1688492a42467423c49b74e923b1a2e0b48539025a2448cbeae0939560374ee2c789d04a07c2c18607c90a6d18e4643448928e1743270b74c8218e6438c465bb0534d55167b406cd624ce89265c8b85c19f80af15551200c872329a75635583855109601bd536e25c06f24c99166911592a356678076ed55643919d02a812f9397bd1d58ed364912ba0ccde45a3072a126e933d1679b (by decide +kernel))))))))
    (s 39 (s 156 (s 126 (k 6 10 0x1c699024c6ab6abaf24dd6f5df7e95c3cd36e243260ec3709e49129781131dad8e0b3a25320daf5d6b85ebdeb9b2e90b9264e109683 (by decide +kernel))
    (s 144 (s 90 (k 5 7 0x16bf7a9eb223bce8514f6221ce4ab44c68d763 (by decide +kernel))
    (s 42 (k 7 10 0x2d2a47b76bd5caf55c21639b0f59a54f95e1d841cad9e243acd4d7cb3ee6ae58a7cf831492a0f0b34c3c3b06586446849ba04b21e1ecd6e779e0e9dcb870b87060a8732df68a66ba512c874bb (by decide +kernel))
    (k 8 14 0x492bfeae56b91a42c92f5aaf572a8761b3457bd5cad723485925eb55eaf0f7137297285925eb5cf565bb55b41817ab5a920520259ed7a0a6836b524ab7425806cf6bd05341b5a9205202596ecd5cf353e70996e9c18e4861fb24db28254629d1ea50ba9e88f69424c9596d36f55d6ca09518a74639218e7858bacd6ff69424c9596f0f669b0aba791ed284992b2d8add65bb31b809253549924e839b55d2c8f69424c9596e5485d61fb12ddd7c72a716e9ee119e487392acd49283e18e7458e544e7921ce4ab3541c34512d1630fdacd60273c90ca8d5070c926563a5d8377d226ea820b4a853261b298e13064232dda13 (by decide +kernel))))
    (k 7 10 0x1d6d2438498fbd6811075e8fd7c42f972922fe73e60ae59cd2522660864a2dd990a40f9996c384917063ac28dfc352d160e0dc1227632c9016629f39032dc64be7b3954250bcea31543e088783 (by decide +kernel))))
    (s 165 (s 126 (k 6 10 0x16d33e1e95468bc90debbefa64c30e546ab7acb699f0e85e5586f57cee084167439bac3ca60ff7e06660e9f07a1e8c8d4bc6e96b04a883e1683 (by decide +kernel))
    (s 132 (k 8 14 0x1c9fa75200b2712b0da168bd76b05eaa8b52221ed68b64146b52cd6882a91d644b41829d70b73bcf85c688ac15cbc215c1a4d1be8a0ee4082a798ecb05308590dd9e2401ca4503705a36baa4340da395ed6ea4aa710608685c2d9d43d674accd5859eb2872ac12a3f49254fb3cc6edd52e5a34221cada90c4684e1616e77960b8582b962b8384419649a283bad72cc85707e6bf79a7fb7002cb053ff82589b842c8655b (by decide +kernel))
    (k 8 14 0x2b35963d47634fbf9dc9862925b3f8d45a88dc62a7dc52e5e8eb327fa75a6354f22f05b0e57d307a9719dadc643d520a0e69031e0fb6cd08458ea5ed4a90da460bcac14eb446f3244c685bac2d8deb56e4a8b0d32c5b687b4a2a59d0a4c6d683ab2c990e48795e282d321c10d0b1c928e69191deb2ad8a61e18263470e1f814629d38910e9488a7a0306423426790dbf5a9cb3842384ab254380f163f4a9f6301e6418fd4018b561034190dd9b93 (by decide +kernel))))
    (s 126 (k 7 12 0x23a11d1cb61bcac548fa3d26146eb6b81699902486831df6c1265cb80c761b42db324e494cb70110c2168e5609840dc174aa197b3f5e8f974e19b280024624437acd4eb0dab7b29ad21c8c111b4587c0c4bfcf94df099be885449f560f83231a5dd21683 (by decide +kernel))
    (s 132 (k 6 11 0x227d4009665e17c8fbb942658ae0caba4b1f33a37163d5f0637cbf58ae14c9835192b9ee764b8818588c54560bc243d13634767d820396d43cc72339b84e04643 (by decide +kernel))
    (k 8 11 0x4b40c0a40ee364b90530c11ca161197e1068a00c68e1694cb9bcf2c08b457253caf71d66171c0c460b60ee7d08a6b03f18528cd287bb2d58b04152c0a47c961826953f6b71e6d864fa0f99b2720771fd643e5f3b1ea7e510678518df1b0eb2052794dbe02aa61866dff61b6beb21c26c18d3a5a31e8d106e95f151c2960e024e4352c1b0c081416756314f9e948665b8cd60f63c1f56864a87bd28c33a00bba8b32063c1ab3 (by decide +kernel))))))
    (s 126 (k 7 12 0x6b61c2c92a58ab2917a0f5c240cb64892121c958197a5bd3a533de9d32a87c13d7d785bbace6a1e74830f0c1ecf18c3d66d1469cb83abba7ac12a012a30b70956a59b315c3d27830eab348a90c550f51916fb66f1cc1dc939a2c929763 (by decide +kernel))
    (s 144 (k 8 14 0x7c95e1ce56b91a42c92f5aaf566be7eab97147b509e88f694c4d06b2d9edbacd7cf0570e5c5065e9172eac8f694c4d06b2ddd0def55c603da74d21a23da51f6d96cf6dd643b12ddd7e122eeaea44d89c305a522638520c3555211a17ecb28d7540aa08b9cf031aa5d8cdb60a43b6a9e6cb5a0ded1566a74aa6c41f0d9613026bb1956e976eb5932118e58887392acd5070f544846f0a1d8d0bdd74af1bd4faa3ae48966a37f0df6be76b451252f858cdb61fb (by decide +kernel))
    (k 7 11 0x1d6d243044f22fbd956b053af46ca2de2f0bfd22c3e45fe30572ed60f2cc0dac8749620b76622f9cf9996c3b525b1c25954b2cd1ec644e524059a2b1cf9e72065b8c97cf672a15218654783 (by decide +kernel))))))))))
    (s 120 (s 90 (s 109 (k 8 12 0x94d5f27a8ea33f5abc091be164b645aa37252a3e48c0b51ee4ce07f251990d9359022bcea44e08c0f3d1df740b8b1c939076a0b15d5a7c4ac1933b52fd52f39a035ae16f9f19a9f8b02fd115a653317c167ce337352ba5e62b77a1d360f9ccec79a0c5613137bd5671448839189660629614d2b31a97a88cc654b6250d16a81481381981e699e283a64c7267325e29e2e0751be1bcb70f42e281a8eb359acd3994b3e605e0c5200459e0983ed63333b29fe08a22622871974a0e524c518855f3c36deed6980ab14a1c03f6c14d36a7cc0ba2d2b040825f76e129c47cb6b2a7dae0cf98161b70003fcabc5d8e06e3 (by decide +kernel))
    (s 115 (k 8 12 0x2cd43e8d9bd860b4a7e691ff99eb5d9eec2dcf85a07f2b9629b541c5ed35cb667cb79b0c399d94d02ec79d29f291ee8371b07e50668cf0b0acd2a7b1f8cd14e95785f2d4e664ce42dc69ce29ab4b1f91287cb5821715d4df49ee33ccddab59abb4cf6559cdb08186e5b8cf26ff00e7ce4b385a33250ae3b4d98eda8d81f279cd5ec3461ad79b518d214366059d663c7d3200f3aef3b5c44954db160b5b2fdd89cb71a9643 (by decide +kernel))
    (s 107 (k 6 9 0x59a87c459881685e1fd20e0026d78a507a30491e0991b54440059b73c48f5da0392d52578943f679b3c8f773f7cc882d6691e49427c5e927c5f89b7d9e26a68581643 (by decide +kernel))
    (k 8 14 0x16a3407a0e52ad76e060d7d0f174e994c917c103251eea5d92bb5e6ad6c5ca5c81c0a681e644dab2a4192dbc917a08cef23dd8b06d7b0c2bf5225cd71e884a02c929aec8ba96435dbe946fa339a73519fa45ba96e3f58c93ee422e7e8c485644d06d580cb6a561e87ca747e903d4f9da2ded4fb816b9f3c53859cd99d8339dab436e85722715b8c66ee5ce2c8a3540c6402d0be54a1481716640678381eedc10771b876be2b73fa70ed7e8e87e963c56a1e2f949136ae523dd8a064aa7dadc6c921de5244d09fa64b01856a3 (by decide +kernel)))))
    (s 84 (s 126 (k 8 14 0x5e68ff9620b1cb8832d792d6e78c09a6780f2efe7347bd2ec094b3182616a9f820ba3c2548c806e365a3e281739a3df8663d1caf2d9fc89b12d5ea0be5e53acb38331dab1e673dacab4c0b8190c970f8a54c2c97021e4a15992972b2321b87e299297e98067c8ee36991e61cf2012b0bf1a8c9699ee2564659d0a932ccfc361daee70667470ee59664b1532c3b820eb4578600cf46e3396dccb2652592b935e2a6790e1c8d1e48e2b26659e38f0cfe000b3351e19f636481cb6a91507985683 (by decide +kernel))
    (s 72 (s 138 (k 8 12 0x2559be129fb217caf8f09078a17b0e19551c26315f581f8f070a05c94c9abc5b8f82a732add4430dc6634a9868f97151c2fae1683614beabcd0f831da244dc598ac046e3a5d1b93349df87e267b37c251ca8530e55cb0ff0834541e7c546ca63c198d2a61a3a2d8a9e70f11ca824b7e0f57e35192a9d268b2480771d4e15e2371c2df5f9aa0cb0e6f4c32ca4d1065a0cd2c34733b (by decide +kernel))
    (s 162 (k 7 11 0x349df87caf893b128c12502c14664a600f3ac159bf67c1b0f805b1643452079e39e46f2198f151e0d9207a1292398f46d92ca576b20065980c59cd11c341927168b4adbd102f148bc440e486c5de48bc8455be0f86c3 (by decide +kernel))
    (s 42 (s 153 (k 6 9 0x2cd1a62d3e546f6ae2fd3a495aed406b01ab12559a6a9180c5416a021cc599291d80174a23e190d3dfa2d4d4c86d0d2c8b (by decide +kernel))
    (s 180 (k 7 10 0xb973ae58b1c80d7295be48bacb571502c470d72c7f1620324e9256f922c268a816238607bdcbedda62f14ac732006aa5422c94060300788e190ecd672c5faf84ac732006f922c116e23876fb (by decide +kernel))
    (s 144 (k 7 11 0x2e5578b8794c623860a6791695aae79a9966bcb232180c1253f050aa5a9d9b1cb4c9171796abc7f0004306948b05e19976fb5caaf162a23872a45fa7492b34b9e6a659a96646430181ecf3a7aaf167924c8da84806494ac104c0c5b824c01623874a6791643b (by decide +kernel))
    (k 8 12 0x173c42a2c253005d288f87f933c8b2ca5789539f8a0706580e96e1f4a2a33b25f053bc1aaf1797c9352ad9586e5825811f4bc309b24e332d46a25899640b2571e2e79900c87abb55d3dceb962c545bc29802e9447c31daa73020cf22fd295c2e0cf2ca9e43c5818580d72c79e78b15151662a0596447c3fc99e45fa7492b19eb942e0cbc40f2552c860303dae5cea37498bfca9cc0833c8b15151670a600ba511f0d72958cf4d2e59a997caa44301eaee14a761e6a8341ab0dcba5d0e3cb850ac1834a4582f0ccbdcf2f1f4b22b50190edf77bb (by decide +kernel)))))
    (s 150 (k 8 13 0x3978f55da2571c56494ac72d48b8b27a9180fb234d5c3446f2a02d591679539e4d6a33e53ac86f95ad1ba98c192811a8838cd78fc522d190c5ed02786c3d5dba8a81e43d02a4761a2f94510727532dc6ca9dd086699c87833fdc2c9d8ab223e5460ab16744345418c1fa4c68c940b82806ac838f978f5522f162f6854cb86c3bdde2a7e5623a21e865c18cd83810802d5b8f163c8b6986e4dd4146ec474433cf0f3e0db2ea7de064aa71001ab20e30682263d1e2ca8dfc039ce7162f84d7a1e98733b (by decide +kernel))
    (s 30 (s 186 (s 180 (k 7 10 0x8d531c09956b44ebe51161c78a73786eb23c1ce596ab638143a16b44eb02ed9290e9c6aad5cbc345b23c181ed19cb2d56c3c40b655ad13af97164133b0f911b8d9538f921bac8f0643b (by decide +kernel))
    (k 8 13 0x2153e94ebd55acb2400b0502d29527640a75b8d553884a921fe64783854fa53ae161a16b440b148871865382a4345b23c19fee153cea161a16b440b44c9c6236410c19a9d42e14b8586870b5812aa72410c181ed16240a7c3a16b44eb65abd68098608257be58196446e359a34c1392054878321ddeedf2e1832e0f559706ca4323d8ed224a719610b0344467bb55bac94982028a9faf9f0b15b91a996194e60d5494a7724d4433fdea8579feb159ab974ae0cb11b832529fc93510edf6f9d16ae3608e0d7214224a609d04a4323d929150f532cf778b75828515321db93 (by decide +kernel)))
    (k 7 13 0xcb8915f1159332595a0c31674b455cb02f142bb12acdcb2e37c90f0846cb89858ac99a2800ee2cd930729fb90176272d78568daa32ff64bfacd4ef19af10188c0f7ebe7c51ab966a659e6af5202218653841d7c48f067fb9cb1d1626005ce5c6cab5a2d3160ebc5e08c8f0769b157ce081825862df1449191933c50af558624302c86d8cf26971a2a7c8c4733b (by decide +kernel)))
    (s 174 (s 153 (k 6 9 0x86d58b848612205c8ceaf322af440b5a61dac522d2662cb511d8718a92a8c29930952fc783 (by decide +kernel))
    (s 180 (k 5 8 0x8544e5878a2c302eb38bb5b8eb35475c3c75ad55aa16463b56b8783 (by decide +kernel))
    (s 63 (k 5 7 0xd7cf858acd5cb85c19679abcb2a5929802c86fb5a8f2a5ae58a6f3a48f978783 (by decide +kernel))
    (s 213 (s 36 (k 5 10 0x18812ab522e9714e35cb16958a24037c9d2888bc1aa40516697c3 (by decide +kernel))
    (k 8 15 0x1ae0049338bd14ca4b2c8178a15a2628008f06d8cd701322f453292f142b35b1d64b2e3119294fd55cb02c3f66b8311226717a2d2997259640bc50ad1c2b540e311e36306d84d24966f4695e25dd5aaf026dfac52930cdba9e487a19283250a21836571eacd3d30d1d16ab48345818339b65c1c7c95a02da618aef13a23e814a9eb483250a2183b516597071a27825014ab8d861fb4da598e9a3497756a362949aa936c33673be55cc538d72c59aa56d93a1178916017e447c3c51246e818919182b8c064fb94ede9944c56c59cd11c3854f5ac2019294ff1c0e58160c1cc9c65bb (by decide +kernel)))
    (s 45 (k 5 9 0x51a89e15bbb5e392b17b5158252bb55a05c2c064a53f4572c0b060e0996e3 (by decide +kernel))
    (k 8 14 0x6a3926717a2994965902e16c7290023c50acd5b24ce2f2cd092c55cf02e16c7592023c50ac3f66a4c8bd14ca4b2c81759a9fcd00118cd909cb1e28560db09a492cdc4d25dd5a278e4db94a930cd8249917fe5a805cac970b6385b340046b90af123e8f553d6906c90261aab570c1830772327187edd7121e864a0d9204c344f0c1964041cc9c62bb4da598e813497756a362949aa936c33673b259bc6be2d9ab8a76268b6c837578b379d0b371340fc44b15a93053b928d689e1936c6f68ae7d3f89b3b7b88acd52b152488f87aa45a2ea42468b17a1002b8c064fb (by decide +kernel)))))))
    (s 183 (k 6 10 0x296e1f73e5ead4fcd8e58ad8ae36830cb09a0b74b35c43859b82b8c53c3470e0f55e8010ccf613766b5053106ead966f2cd9362ca3033252643b044e87c97904d5275649b (by decide +kernel))
    (s 3 (s 51 (k 6 10 0x1143eaad674c96182d871a4d8be4ac0560cc698d29d8670641c80bf566fe3032e8f94438cd780021b9315a59972d41adaa906d949b769b (by decide +kernel))
    (s 33 (k 6 12 0xf2814f8742d675c95a0261a207c5584511b8e183f47950c18474533f1a835f1cc419966f2cdaaa7726dfac1cc949b93d9ba4fc6a0d7d4859892a420d92f1c9b769b (by decide +kernel))
    (k 8 13 0x8792b4c30571a2e0f16cd0170f2569863920e345c19ed9a02ef761346be39883166522a936dc98a74268d6c83136b4dc3c95a6182b8d1c19ed929a42a005c3c95a61a2a7ed2d38d1c1a367f3a2d050177bb1ae8e620c59948aa4db7271b46be2b48364dad361fb1ae9d3a89b0314a4c6ba74ea26c33d5277bb1ae9d3a89b291c98d748316626ca4b4d866cd4e914382b8d4b0536e0c125acf245c3064913e823d400b45ce748a1dc297891014b5a2e762e183d54447400bbdda6d6a0d7c73106554e136d498a940db42cb6478b36e4c268d7c831075499254859b554e136ed3637b (by decide +kernel))))
    (k 7 11 0xc51620541a97aab59d32d5eb404c309a2de29102ec5a88dc708ad2fe0acb5143066b881674f94a32d57837c917288e1ad769bf5167843b07cb06221b290c1ca50fa16a23718245cc30d1b93 (by decide +kernel))))))))))
    (s 63 (s 162 (k 6 11 0x18850129ce685fe016c0f799fb30cb41fab0e155222ed32cc6a2d58a10262663c783c5f14a3dd062bc3d192f1d0feac3048b70ef1463b53a019ad6023558388a53a3181643 (by decide +kernel))
    (s 144 (k 7 12 0x1ab0971b065c1ee4284494c12679eed1341c88f66b8085d60ae72a6f96223be7468b5d54b45a859b8d1c18a701861ab3d53bd162e142882d20e1218334cab56e344430d09ba8a42bd7c683610937160871d2e8d55a9cea44bc3c18f3 (by decide +kernel))
    (s 180 (k 6 10 0xd4ea150ec34385ae52e4400bc5e4f0dd64783c5123aa5aacc694fc562b72152181689dbf82d6aad5c1191e0ebb6cac703e72e3440f3acd5974664b5aab54ad5fc3c1a13 (by decide +kernel))
    (s 153 (k 7 12 0xd4ea139b61111b8d4b355af54548605bab298d14af2042f1e0ebbfcaa7e5b562d1874434586cab79d68c13eea7f6469a96b5db193e297636b718a9e4c78f06acd16029719d02d843e290452adc6a582b9f42d60a2a4302e1455ab45e1e0d09c2a9d80ed02784183e1154621c7b345439928df221786f585306693e30d18f3 (by decide +kernel))
    (k 7 10 0x6a7429438a4438d4b8586870b58a91c0b1dbc2974b4e482521e0dd794862a4761be74689174459ba996e36522eca9ce4164c8cf0087835666be7c285456e46a658a886043b54e4a8d6d5c30684cd7479f085ee344566ba1cbc5c2032f142f5079f1b678ea463c18f3 (by decide +kernel))))))
    (s 36 (s 153 (k 8 15 0x8d2a12d1f60e6d810e3d2e1412c731864c8468c1e824d160118cd772a8adcc9680b325a005ca88f4be192937d3f8e598035b54ac0d3ed43274d49f1da8160e35d06c946fd2151a527b58ad12fcd810e3025c877951a6e6238651be2e548bc2850b9663f532bcb02063b2d86b951e0a43863b5ab81c572a27bcb918fa301031916b9a58571b57d9d22a695de4aa320dc8f2331a74b5a3452b8b066ab7160852dc64b49b8b10603 (by decide +kernel))
    (s 144 (s 138 (k 5 8 0x3c8162a339be7f5c2d06c294290f83840137160cd6bca9808dc74ba3 (by decide +kernel))
    (s 33 (k 7 11 0x767a9974bc56ae4db1ca571a52c4b5352679d3f8888e9aa92b577e5d7b91bc96eb526297a251afab65223a6accf3a7f12ab50900d2a725422c54e6b5339a4c0e604238655bc76f8bd2872c5aab50900f148bc48fa05706734420f8745b046f2a0ad126ae73c78a58b91ea99c57064a934419683e1b73 (by decide +kernel))
    (s 183 (k 8 15 0x3d7cf0573b970ba1c45633706892ae65b2828514ee49a887eaca53bc3ea8e78bc615e5ead4fcd8e5bed4e150b3eca059b22b21a0c36197cb53fd0f400860dbbafe3c312a7779ab57cbb5c7e8d01f01ac8959b291d162c123c8f42045863354b860e8b6ea230fc053f4dad93153b36396ca44940ae3f2f724bc32c80c86082f0e948b32cab60929f92f9c2bcb4c8280a9d9b1cb15a22a457e973dea18190c122e1e980c1c665b73 (by decide +kernel))
    (k 7 12 0x629d13345fa60ef575ca673c403e035912b7e5e391d162d191be56b46cb275241ea9e486c33c911290e1e0e8b66ba7aaf176a37b50900f152b9c9162a091c55a98b3d55660902c470cab608de54bda141273b57b96291caea98c570659806b7019683e1b73 (by decide +kernel)))))
    (s 162 (k 8 13 0xf510a7a1d92a4c59a48fa0ebb575c2cc691c0b91a2d5eb46923816c3e51cb1689161361429c8e1e0cd247458baca9f94872364e8c76c5eb7a0e559be8e521b0f9486b1689163b488418cfe2870f076fbb543dab16c90261bae1f23f56390d075a640fc58b2239a4ce1e0ea368a2c5ba82caa900c872364e8db217a9e396a5ad06734855eb404c34c81e2be18b2251a418cf40c917c7c3c190eeb267f893a9cd699e14c339a3b70bf0839543a2a0f1caf8519cd0231e0cc6b02ad18f3 (by decide +kernel))
    (k 8 13 0xc40f9cb8c52943ac73b7f05af17cad70f07cb276139718a52875a2d40b5b2e0edf759c40b9cb8c52943ad956bc5f2b5c3c190ef103e72e35a45b60ebc71e1e0ec69aa5316628321b6365c1dbedf2cbb4b5e205b2c8c1dd6c7b74b3971f27078a2bc35adb209e1c8f1e075a207c9d8381540b58a4ebe4a52f214f076fbe593b070cab5d8d4a583ae578f4b23c1d46c76a973a510928d43986ae74c46be1e3c0eb21db7329b4429139d6240a8759a8059f0c7689627584d1159167c3a8dbe4e944240a87e48b3e1dbec146f3bce944242bf9160160e549b8841f0c87655b (by decide +kernel)))))
    (s 45 (s 144 (k 7 11 0x849911c0e0a2d9ec899e7450512b1340ee5a0e0b8553a04ac52c7ded02f3b8f94876bc107033c91d1c1ea6578ea4438083d063252cc870d59a9570856aa77c82188d114a0c5337ca8d6239513c8e554bd905356c3 (by decide +kernel))
    (s 180 (k 7 11 0x218551ca8532bde646086c375abc95ef23c8c55860580d93e1eaa80cac6d6e30566e2a0582e1675b299ec739a37bd1938c574639f4f0d06b5c67d58767c2a56a086c8e143e4b5ec9556155f0cc783 (by decide +kernel))
    (k 8 13 0x3e70f85c3d472a14c385be71616599c64cf42c4a9cbc2d068be7409951daf0a54198f06a37726b88af6d2ab72bdf0edf62b15be4d6a9719c2c066915f3e062e32ab031123600590c1a045c182d828d008808acc7a3d503a20775a39ae8200322767b3533e55c9071356690226037535c1e3a1c16ead97bfc6959ae2f59929e12340790d126e2c41c0ef277b111c52a7c28f341f0d3e66d0bd0f8d0809e0d9205c868cc7cb0723a839bc7e521eaa0cc614c3e556eaa6484e5786cb68590d6c9732e9f14844a9ad126785100e7034af35b0dba8f75e6040a78b21c00c4733b (by decide +kernel))))
    (s 144 (s 138 (k 6 10 0x3c815ac851e039a6911b8cb2795281852f7dda4a158316556eb2a630a02683d0aa2790d4c3 (by decide +kernel))
    (s 78 (k 6 9 0x16dfda6323a2233bc13e710418b4cda88dc78bc315c72ad7f05ad15e22d026a5a0c52272c8519356c3 (by decide +kernel))
    (s 153 (k 7 10 0xeaf96221e8c00aa88dc60a4186add9289d70f9c948723557a3240e32543e0c157bc3b5c820c36e7eb07d263c94c86fe2fd6f3e34acd502a9d78b2301de6aa56010f862a20011655b (by decide +kernel))
    (s 33 (k 8 12 0x35a2c43b0c4e983110d94f20443c1a2daa011b8fd261868f153e2c443d08e0e53074446e3c512d5b0d59baf2f0e5919ad62c87a11c1b658f012911c341ca52b6fc58b2261d16d1d55ad57811ceb8535a0721c8e1e3e0cf32bb5b0e119d07014116065b8db99ed4107c562d2c946fe2c15486f46478b567912c07eb8f8d2b1526e2c1556e2c6a68a1cc540b11c307411655b (by decide +kernel))
    (s 3 (k 8 14 0x1ab2d87c5377b2cd82b9f41b3350660897ea634a7781c80b6c8952d220d60b564335f3cd74397aae22b59a5432ed7860d5554a7724cad590c7b75951cbc396466b58b21be56b476ab4833c9114da2e1e0f9489898745b3ca9f15562c87a197064a0405ab0521b8d170c35668c2b5eaaaf0219d72b0f8c94d680c8723878f833c9130d55eb020f4c06065b8db988d42250a19de1eb30ad5c30653b0ce83cb8f1857966ba133aa03a9dc207a511980a04db970910049a2c7199679e225e1b2b138902f829000c8655b (by decide +kernel))
    (k 8 14 0xd50571f9f0a23ff2c1faead4ecd8e582f80a8ac869b01865f2b862e00087aa15e79ae872e1d0e22b65c1acd2a1970981ea47b953dd950863dbbafe2a7c6d4c31643d02b832db2981a22371ce5162c8986ace96c2857960a60d4d9a64054edcb8531158ab9f01e8878e0617b594998b1c665b73c54f89ad62c87a2d56907cac44761e2a970c1d16eb380a7e08508306a6cf927c6153b72d46c4de1912542d288dc7e5a8d63d578be109880f403218bf4af11420349a2c7199655b (by decide +kernel)))))))
    (s 162 (k 7 12 0x4a4eb0fe595f1236251820b85b9f2960ff8c9680e065e2adea579b50a63cc2b418a92de3d6e42754516c63166cc32e16a0ad872a872543a2606f0ccb8da8c42cc61951a8d8a14b50cd91a578f0fc783f5153e60902654c34609918ed717e237d10931659c399e9408128381f0c14126322ed58fc5224663902151d7cbe01599c8c0643 (by decide +kernel))
    (k 7 14 0x21214a3be78e6349a2c03b8cf387964f7f07b317bb8c46bb606d81638ccf0ac5268b1c667855c6cf388178126b77b021c7e351fa954e5c1f3068024c604f4669c4b9355a9567bfca04c0d79c29eff2a5303aac12671592f923c26760f986601901341829cd3bcc605cf28cf1a251bb83a2ac181232182a1ff34c3968c0d9699e041211a6a72d08ccb050ac17471e86c3 (by decide +kernel)))))))))
    (s 78 (s 126 (k 8 12 0x8b54f83f00240be8e8f0921e982e5af495ec157528a5a56e301ba4d6ad2a707c75490d7a2263cc2b89a65aad621507bf6db0a5d656b01a0c189a4432defb522e67d17e942e152b518a45333f33c79ad21ed792cc023ac86ca74b5a399b65c7c4812968257c064a777fbbda04a7a4d419f3d5fc8662b92bbdcab7302709b244a1709e2620272c878331a2b2990890f85cb31b2a1c2bdda65e06e1f8614a246e041996c3 (by decide +kernel))
    (s 144 (k 7 11 0xb387f2f9d4780831f5913829806f6a7cc8675ddf48bbac16898f478bc3446d111332d33e353a2d4532c52167b22694032c95e414f11b8f36837e5a6ce55478a0de12a31e60b5460cd2596adc60349fe0a9373daffda9c73ccb86ca179522d6ac49ad68301a678acaed056d5e285e2a65a0e54c10cd5cf439847d333b32c46c3 (by decide +kernel))
    (s 153 (s 63 (k 6 11 0x22e2cfb75baa2634447740a6bb0a7aa07f48b18e158299604c158e0ae3c5d1d0fd3040710e72055c2a798d15d18f35da8b160592d5271f8e550f0b439551dff613e6c0c783 (by decide +kernel))
    (s 54 (k 7 10 0x624cf43fa4cf51867f287913f5f09588e152f44a164b50ec1562f92c19960972cc6aa84ea0c7bd2889dd26755039655aed1e38f180e170f8ba364b5e2186a2a68ad4cdd6d59502b0dc743 (by decide +kernel))
    (s 45 (k 7 10 0x1a81f540f6af7a8cd40e1cecf66b2a83506aa28705c2a05095daa1d5583f45a386ff19fed501f324ad2802783b5bda758110cc6197233aa70110cb652015de6f367adfc3714361c204c1146ec26be59561ad72ac722d4065c623 (by decide +kernel))
    (k 8 12 0x2542acfb75f25d441131535d85344cfaa030c99c54d764432e942b0272b435188599f06082610b0a35a0730e59569936f6a8cc1358321c067a528d3299518010e3f1baf8c38ae8cc6b5010a9c7792207f6a708d87439520156b6ebec8a9130a60c242b549afe948999604db2c1a8cf8335039a88dcf2ae5536e9fd7cd3d7ea071024fc76b87c5d1e2ae4ab71de5c0a6d3f53846c3a1ad3 (by decide +kernel)))))
    (s 180 (s 63 (k 6 10 0x28ed5e35e25636b1db47a1ce8e685e418755d285ecc750021c68a1517b968d6b850a8bdc854860588d446b1da05ea9ab35459222f9205993648a90aaf8783 (by decide +kernel))
    (k 8 13 0x1508b790a20033520070e767b8507c20d42572a41ce07355ac0836ca8e0bd55bce9102c76a247d57493ac93c3c198e15bf9360d987a3335a0423e11d6b34838c47ab47442b84d00491e85b918cd68f390266a458332d866b48e80170b0246eea448902d8669021dabc6bec6d6e345306b7084675a6594f9379118e92e286a30689abcd4c825829d655d9ae1ad6b4d76b2672b559b2a6ad5689655d7aeb7f0c76a31294bb5d8e15bdd715064119fa52913c0c78344b3720cb8361d57aa07440fb063aca2634658119d66db (by decide +kernel)))
    (s 189 (k 8 13 0x11360f04d6861cc3267a000eae28644cd50284ae1d1ca436c95270860cc6b361c202659438566a43119655215b25469170266b4365718332d874a992220fd2678528cd284152a8444fd2679bec36b92562305a841c4a5382d42222520e54a7304490cbf79463fcf884a7180eee7a515775094a22603d5650260e558779cad561b8e866dbd585ba7f2fd287f08a53f0ad1b88ac12be83970b832cd68119c559b8a81623f56190fd30c16ea8be34ad53c70bd877fd3dfcacad419f3608932722198f067fb (by decide +kernel))
    (k 7 10 0x1e4eb0f04558b153ac87cac4a37cad68f92993ee6c9551a97c9ba0bd6b41c641a044e152b2c95e4046e34550b94e18d222198f066973c1412e3a1b254056a34d489817a06b67d0c1996c3 (by decide +kernel)))))))
    (s 126 (k 6 10 0x1a54f03b9c7207c1c868ba395e385ec32573a4de199fc9b3f0fc70acd7c69953c800d061b598c544a395f12be307a2d40695fcb7f73f8202c8663 (by decide +kernel))
    (s 153 (s 54 (k 6 12 0x23891c0e440ce0e0ae706396890db140334c803f07065c2995640887031ae52076532c48e5424b2c853ab9ccba2c968004408468582414038c292b (by decide +kernel))
    (s 63 (s 138 (k 8 14 0x4d26fb0d6a1d30ca9361b09227200756135f84df556af3d0949aa82a1674d568bab15dee49be1b503715d2714986649ab9d361a4490a901f5667b11a34a5e546feac3241d1ace9c2dd65bb9553b041b345439f65eb0a60cd20710a7c26a731371c6588c0c68c6372aa7608214970a8738550f5853070a22d598037196d60634649b756081b2cc622938e142855a38550630661b6c967c17c0170a0ccf2a46cc4689679b (by decide +kernel))
    (k 8 16 0x14d51dfea4752e9742d70a400b14850160cd4e894c11d4b01ab5d0d060960e1441002c577c93bd152db259f060960c06ad70a400b1bd80d739d7a9823a96f962900580d525ae15418c196ecf2e73a05ae725106086a59ae85ae368304b070a205486058c6ed6c7254b06aaf40aa5d823ddad96d731b48136d487bb09a0952614b52ad29eab81ce0ed48775926f1739d02d70693210d4b055ad7259f060960c1696c578ed4c10c0b30df2714b3e0c12c1bed364802c06ad60905a8305ae3b5a546421a9679ba53a454b5a05f02a4302dd4c1e7c783a2df291c142f20c364e8d932bb5a938e15418c1ab3 (by decide +kernel)))
    (s 36 (k 8 13 0x1491489e86829b32039b71ee6ea89f9c64c01d28198e448d4e906f7583c06b818ed3a510928d1698c1608b054cf64d982ad6fcc14a066ca24d3c46f568dd6ca35c0db2a3074e43011745b01ab4fdd144e01c62a6a030667b416dd6ca35c0c14a51acd556a68188b567496a0ca52d1b1f9ea82830670b878183a722e16d5980319ac046e325924a0455599d06ba2518f3 (by decide +kernel))
    (s 45 (k 8 16 0x15984d8938167974d841a962ac341d7aab5ce45385ad22a1296e38682819a4dc580463c1e207c2a5eaad64a47d075a6794c78355e24db35022b059be070d2b19bc946b01ea90c045866d926c7eea963f862039ac1067ca4781a8d521808b18daab509d72fccf36791004d60ce523c0d46a9022cc37099381f0a9689d7aab5a64c60cf3745b35d04a60868b0d9207e1325874ae311e252a8946acc1515c6a08ff2ae56535a65f98a81c12958334cb91166a4206dcf141110a47b71c256f36228071bf38419d2b881826041169992a2518f3 (by decide +kernel))
    (s 138 (k 5 9 0x62e2ade6c7e60c04c0f548b45f38835a037192c94a8d69544a3 (by decide +kernel))
    (s 150 (k 6 9 0x78d1241cd68f022b354607c34513c56b5775c59a89cc284add441822dd48327476a41c603 (by decide +kernel))
    (s 66 (k 6 9 0x1161e364e6cdae54298f55c36782a862c948785faf8d02a4302cf34b15a5112d70aa314c783 (by decide +kernel))
    (k 8 13 0xace2059e4928352cea956b4cf01522f068b178224c1b1d0d604046e3aca205c9d6913af928816b4c34cf022c18225c1b18a446e31ed92aa9aef8ec971022b29b75c58a8525789d02b8c068b6c603045866c069e783e407358311c10304a8c06ad68b17c2801260d8c66d8611b8d16e0b0608b18da2dc3e26c02f13ac2e93558280d41e290dc2976a6c5acf3669b562d6ab2052344ebe4ad30e86830480b069b66a045fc40b37c0e1faa56a930492180d14069c811619bc56cbf354b1ea9e1ea80e6b4419ca4084822060a528c1d39a486458c6d3389d00fb2a7c86a62c97860922cf3745b (by decide +kernel)))))))))
    (s 162 (s 54 (k 6 10 0x1d4e685ec364fab3752d970b41829802e814f251a03e1719153ad8855860590f9514eb19ac16bd1a207d474fff35091e07c31520458ab1783 (by decide +kernel))
    (s 63 (k 6 10 0x751643179939333f02b17b968c54d6a96aaf931816438db8a3306090f7c562d122e36d87e112c870e14801783 (by decide +kernel))
    (s 36 (k 6 10 0x5da02624a0cd1257656bac90366fcc574e800e940ceb30b8374e9e342346aeb21c0c555407a70490c8b550a2a9d3124cd16a3 (by decide +kernel))
    (s 45 (k 6 11 0x176e1f0a67c1fab0eb297c2c57b7faf0eb2032ce062d06ca456ff050580456fb35d8ac08acd6a9f19c2c06ab74a79241879d8a81c8ce855860590e95b20b46b31e8d338d16a3 (by decide +kernel))
    (s 138 (k 5 6 0xae1d8165fb8260683648308b46193ae2544a3 (by decide +kernel))
    (s 168 (k 7 10 0x26d1aecde746a6598162b5b23868917d5f2c5fea95ee58b25e191136f556facc8f54ebe561e207b17022c1836f103d32c444b5a3a0ebe5226225e1e0db9b25498fb5018260fc3049176a699181679b (by decide +kernel))
    (k 8 13 0x136c0a55ac0ab3b7812565b4af0126d9a8115f11653b8d1aed298b24a28207c33ca9eb28315d182d2180c120e8c122dd984322ed497880b04a56a352b898bacc5192a90c060cde8c0f860e9f002486458ed55daf8bd52b4cf131759d58acc954860324a303e1a280d3e00490c8b0cddab1faab5d65102e4689d68b0c16b1e2a45e0c1b60c8c3cb2400be5239d7eba3c2d679e18a45e0db9ee40f7c80c15cf05a4362c9303860922cf376fb (by decide +kernel))))))))
    (s 180 (s 63 (k 7 11 0x622424dbc562f7215218172be2abe4912d66b88174922d8af294e1e0dd3b7fac5ee42a4302ea872b5f25af3248e18330dba76f2c9002e96ab9c991126cd6be5448b6245bc3c1926e727943b0aac14c45ee4400b35f3d562b725ac52e7448b62bcd570cb685702f066db (by decide +kernel))
    (s 54 (k 8 13 0x1393ca1d85562973bac8ceb0b85a7c39f8edc2c15cb15218162b0097cf4344a8f07c9123a5ad12cdc94948b027876590746ac5c29816bb641d6178e10ed02f6b31b2743b044a07fc28eabe4891d352d607bc76f8585566aeb233ac2cc682b962b159002e1c3f17cb7284c456b5a6597c50f076fb1da05d298745a6364e14c0bc42be170acb83aaf156b6585aadd70f5571c8f6b30d8a40f0af2704a53da04d563342954b58a9d751b (by decide +kernel))
    (s 174 (s 48 (k 5 9 0x12bb7d54ad873bac8ceb0bac9ac56e509304302c7244b5e2c8e183 (by decide +kernel))
    (k 8 13 0x12bb7d50e4896b1523b90164b046a23c2d32a287298f0759c40b1481fb4e3153acf244b5d2d1d2b94c78306d8ede15962eb2b4cc71b2415c7b5966126086058f6cd5402940cfb344fceb30355b18113191649b5cf17664e14f92279ab568c8f6bc5a98b25e1aae381a9916eb87e205d66576b718a9d679225ad368308b060db03dce517202ea836c5392d60a0507911e16eb4394c783a5c40baced38c527586d725ae968e95ca63c1836d3207b8d3f893200298e4d5ab91b5e2b164981c315061d06812d4c8b1ed9aa8052819f6689f9d6606ab60c6022c9376fb (by decide +kernel)))
    (k 8 13 0xabb7d562752ae3c2cd636b1644b5d65c8548605bad0e531e0dd48fe0c54d699a27e608252b0672ae735f1d648703d520e44581ee735589d4ac071e1688166be7b942c56b59ab11170c1dbee947205ce5c62a75c2622f225add6818c1d46c73236faa65b0e7907585e215ce84b80160ad7912d62a958330db7784c9ce745902e5244b582d5045837cbe40be49d2d78f0c1d46cd5940be53ac727444b5e3c30661b353a1523b9016f911a25912d62a95837cbe40b1c9d2d68a94630751b7cca45486e4059074e8f434b5a2984ac1986c7b775b (by decide +kernel)))))
    (s 54 (k 8 14 0xc81e1039f39be1d0074a066a36731582a56016b05c3fc60e5e3c50021c0c14a625183a725253190c8b2c917f4b9e8540465b482940cb2270095b8c13e6029f9a89cc397ab8095c7e5dae951188ad9495c6659a91117e58190edf609141c1bba64b44c842f52628b9481e150b325c98e521c0c6bac966284ee3c01495986c124a9ec5a207c385c8ed6b1e010fa16b15d075f2b0e52c5c0892b076b65fb56ac11bcca466b54ac6e3a8deaf9fab158ab970b832df22aa58110d14468d40d2b067fb (by decide +kernel))
    (k 6 9 0x53381e474586f9d1fa5d4599938f0685389ce44c48ac38783d5f3fd50ee34456e50fa6038ccb842f25f1a8a4b6646a463c18f3 (by decide +kernel))))))))))
    (s 126 (s 84 (s 119 (s 109 (k 6 12 0x2d38595e94618b0c858e70ec346122c0c3b02db030b39de672bace042e8b72a850166a57874ce161b568a4c36ac1fbccf69b185b082d321499dea61f0a7d0f38cccfc0683 (by decide +kernel))
    (s 184 (k 7 14 0x129839806103f2c5703c2d0fac8300f5940078190c169177bed28cc32630cbd50f47692dacdd0fa2dda5ab21a83c57a53d928395b403774fbb4da4d690beda17bb606933c6cb7f483648f05b2576a2d31284a5b56a4d95932079a00c816c0e764b7efb4a0c1865e9a859909cdf2d9e8499fd89e6607859970fd3172da1cc96ae4f77080e06c02b (by decide +kernel))
    (k 7 11 0xad771af5a02dbcb03dc98f0687e2f78300e09e3ded99dd658b248d372a58170321fa5efe1b27fa4660b5f6f1e86a33eb208598c32f543d1b2aed7aacfd21761b6593cd32486fd684c37b65f2db85a174acc25c2ce7745b95a4370ec0b776922ecdd1c1b042ff3030b6ad1cdb33b948ac9765bb1f48332e335940c4ccff0836ac4f0b0e7cb09c2c96a0e06c02b (by decide +kernel))))
    (s 121 (k 6 9 0x2b2193cf1757096662586787eaeb667659c3c1f8683d5ac9ded5f2e8e1c25009603d599b87628c816e5de409dbda74603d52da85f1663 (by decide +kernel))
    (s 125 (k 7 12 0x12d4241a15fa4a8339419abfb17c1bd70c12cb4a7ec4c121cc93a84f455c089813e52eec3a19a51be2b5d8b17a8473acf6c42e73b6c69e70f3c81673babdd6676816c4eb34ff1c951ceeafec44665b44b83d667b1ca3739bc77afa69eefbef6fd617d972423d0165cc8980ed207448f2c6083f43cc165e27a6e57d685a2d91aee8b8663 (by decide +kernel))
    (k 8 14 0x119a3cad03d89cfbfe87283e3cf8bb6970d75110d26ff9a0dc656b1e7c5c3652acc68b60fa3ca81e79b3d8777c811132ca56736b3200b6e15603719afa6a6c0a045d69834542e65f0fa6d174998b0b98e6d5d9ced426550ec6ca192efc3078943e83e8bca85ab3dda2c5af8e65a0d63c7819c5425acb6c9e1956743e1f8cc76a036d6865cc2b61824d40643792c303b3f1f25986b4a9e1056393295b05e3316395cca50539571fab700655c64d739f8b70564babf8659322078d964cccb2c9900f8683 (by decide +kernel)))))
    (s 90 (s 138 (k 7 10 0x1aa5c03864ab0fa0c68a605307d1e320371c640e634795d25f9a6a77a186990615116a069cfa64a9d8cc883f1fa5af8606eb40617e8ace883c126149ab4ca0fc729e553f0bd12902c1a16a3 (by decide +kernel))
    (s 66 (k 8 15 0x7aa0d01ea98f5610ad46ea1780752e40d1200c64315afff925e87f1a0d3197d24eb04b5799700106f48372f3562c3b56746a0106f569b18fa2148340608528f15078e14818cf362a2b6db6ae094074dd529bd0adfbca9635c8d188b9926eb3542a058ac1e759941bd60e93e102d751baedfaa0d0198d5518ac021c65a8172eb483f1d2efd50680f54c7ab590ad4771dba83826321da6cf07b566646b8c020fc739b (by decide +kernel))
    (s 57 (k 7 12 0x3485e6ba0bb80cd387d06344b1e95c7e3c7e99c87ca4401ab8335991a947ea6a5dc068360f996a0190ed48f63fa50603c6790055611200866394c1e48189409f062b20342d475dbf5b4e9f5526e9eafe94e32e603b4b501c868e043e0e99aca160351d291e4ae3aca07003f19a543961f478e50449c910cc739b (by decide +kernel))
    (s 30 (k 7 10 0x6a97703980cb50283f192800bf32d7f8dc6bd1842d470c1c13190cd217ea977019e4bbe1f418c144b0e33a385c7e3042fd1e78670b0ce0d464a793190e977ea6ba0bb80c13a0c7081eb7f0b138429a650ed4e3f1dcf4e6f8d1159f053caa5e16334950bc1a8dd4002d12f05c8182d63c88018c8739b (by decide +kernel))
    (k 7 11 0x3485faa240334e1f418e97406d8a41f8f57cfc22543f06a3253043f5d52ee0304e8318a9af5685496ac141f8f32002fd1996bd078dc6a0c3d12058342d47eaa7010c0d12a90198c875dbf5ace9cd7f22dc89a32e60334e1f418c128a03470c5f8415a8f3215e3245eaa001ead83d038fc6ea02181c640f24b5136f944998c8739b (by decide +kernel))))))
    (s 138 (k 5 7 0x8512a504290709d1f0c55c30d0558250ff1a029d69fea3cb69176085996a3 (by decide +kernel))
    (s 165 (k 7 11 0xd653e761f299f2a858351d298d18a9280c86199591f1d068c1dce2ac5aa6814d7a43e07c385504a6322d530a16030ca9d2b1edc28902d9054b719574ba1070eb38194cb518ac0004330d9a9ae80195f0f0cd6298e83c6a90390c3244c48917db1735d5901e359b0dc1016194ad4673b (by decide +kernel))
    (s 48 (k 5 8 0x3593fce248ab50b23d055824c9e9070c7307d53190f72f5cb37a17254494a3 (by decide +kernel))
    (s 57 (k 6 8 0xb8f389264d44bf164455daf9c298e838709280f1d06321c241bc9512240ab20342eb287a56a3 (by decide +kernel))
    (s 168 (k 5 6 0x7249121575952e1d66138351ea895264643 (by decide +kernel))
    (s 63 (k 8 13 0x6b5d7c60dc10a531a385d7c60dc32e8c4690f0f76902f69667aa400baa855aed3709e7860dc03a31ca110cb766b5d7c60dc0e4874a63470baf8c1b8c5e1a32187b64a1e6b4344f09189682dd9a81198ea400bc6aba4ad769b24d9ad75f183704397466b40987352005d522c852dd56bc3d9ab300987c54b75aad69102cb76b4cd6baf8c1b81c90e126346ebe30ee01698d18648787bb48176622e802f1aac72b5da6e115f183700e8c7284432dd836e9503af8c1b804c68f55088679b (by decide +kernel))
    (k 6 9 0x72ea90f0e334cae128c9486031523f6d6a51b168a8c4f8c8bb522195a7af7ad070c548e6a43c66ac40425a2432034a51824455d64db80d224a68952f878db (by decide +kernel))))))))))
    (s 132 (s 96 (s 119 (k 7 11 0x1aa8be30a09b410f71a45e02178cf98642bc38d039ad43e06e305b02879e676193e673bf50ce8c964b18388d0f35a078133b253e6e3f2fd347f3c0c7c5ed126ae1c81a178305b69ac8e078da60e45a16435503e276f23fa603335cd16e39382c958dd6b664ee312cb7a09a2dea48933b5a217554200f1e2d568a4e21b28442c48ff63cccb (by decide +kernel))
    (s 115 (s 133 (k 6 8 0x190207a69093a17a39dbe4a360f15a5759f2258ae878aa691a55212b9da6fb71b430caa6d3cf2959e4cff578845644dcb (by decide +kernel))
    (k 8 16 0x45d68e5c9e8e16f9d8e196390fc6a94ceda1e31d01e60aab0b7e709e58e43c29acd9f28b7e5d190e5b6c6cc2d3202d50996da2916b6db3657e5676be34d985810f6e67629126ae591e36dba5c2367ab5fb72729d39095c2f9708037aa43083f76ab9a2ddaa13b55cd16c6375902521edccec52d425cb2372625b870b148f759409999c47b3672b45ab23bdd92dd3d7ecb77ea642a85e78ac57a3a5219fed53763da9cc78179e76ad12ff06585d658f21c0e13299d8b53f63c96a0c66d17d080bf196632143c41e16e919a05dabe9a0491e8d6b (by decide +kernel)))
    (k 7 11 0xa9638572a2a04562663462b83e595ba08b619935480d399ec78837c7460785530187e3b9e86d39db7209b2adc4967d2eef68a4899bc17258319026022e46496c916a9acf07ef72033d198c87aa074029acdea81dc093048ee903a0cd982ab339c20c968130d4b0cc101dce423343469912e0741c8cab (by decide +kernel))))
    (s 84 (k 8 13 0x294035f8a0731aa63c20cb9865a98e83ce1460aba5dbdebce62c7cae533a52c794866a3605f8d52d485b943c877b91a0039dda40eb9e2dcb81ac0b2d5a2d0ae8a2bd1c2d4ff56676998ac53f795396e3f1ae10317ad099f933c68f0b11ca60e87e045d192c315eed018566360e87e8b4c2a585771b04a6d8085bd52ca42b41f8d460beb4b03256264a236b1a62a45bad655b9d3666f52c46b93fce7f118d8b0580e3c594853908ed72f83ded528ad4779816935d6598c0643 (by decide +kernel))
    (s 66 (k 7 15 0x4545118073a2629a80f89066662acba1e8f566f06364aa6738c4ee59a7b3bb70a060c1192d43de4c9a8c2b4cc2978d73b419c253f22e34f4978309589e974a4a9539ba57581b13f2ca80941240c31c2c76a62f0b548e93612f9240dd97e315750ac14c39739d9b356db6389232a730ccd068d78a41c0dd60e37c90abf7b2c0643 (by decide +kernel))
    (s 138 (k 7 12 0x3d6052d9fe70025d2f9d0e5cc104c1d527ddfb914061f8cc58ed2c7f3824c655c2e533816a1ea3a05f8f12aadc1499ffa4dbc5e7fb0668e325ce5f3c0ee7b45a1cb57c60cf0b45bf790d45b2f96d5e6ae8b471983d8db333f6ce1655b8c47697a3eec7949f2dff2982cc6fde6362b41c1dc6d9d186d3e4ce8c8284de9045615ca43887c1f06a3 (by decide +kernel))
    (s 57 (s 156 (k 6 10 0x1c9505faa5dc064a01066db3e734380c3f192809bc102326198380719aa96a344efe5f3950d0d3e04f79906f990165a514eee36eae4e7d08588c1fbf4fe1d32443c063 (by decide +kernel))
    (s 165 (k 6 8 0x3485e83407aa6387943245b0fc7cbe741a07e8f0b1453f59538c47692a73d8fcd4f9a65ab8720e87e0d46190a948d794916eae38189f5a8600643 (by decide +kernel))
    (k 8 15 0x3485faa5dc060d8d398c173e8408b0187e3a54484d9223f1f663150190c123c209b61242fd6ef6d4d160009ae154b4481003271909a1c8a42e0ee351f28b21681fe30c8510ed28953072605a334b9fe0861619538308faad592a17d6a92adc62384a82fd52ee03048648f0163466315d3f28648b618283f1c22df97c67972e05a304d2e5f8c2d66fded454e311f2c1d0f91abc2ab1fe08608f9a1f0771e8f16a15a8e14f2159a6a720b8f9a91353a5be485c0f1faaddabc911ec463558ad5316580c8781b (by decide +kernel))))
    (s 156 (k 7 11 0x1540c7f3c2b831ba3f2c1d382dcf4f8a30afd5abc7159a82e8dcbd5410a53f0208f0b85301951e0e95406446c346a6f9cfd7030504b1644638ca85498c0643e5f3c2c2b8d927ca9da3f2dd61688dceea15b2d63ba856d5e38ac1d3a0d575bb5e3b8f8104785ead1cd4ab72e97ce6032a3c1ba864476aa71103c491ec463bc8d3c00c863db (by decide +kernel))
    (k 7 12 0xaf9e15c027cd1f960ae01d1ccd0bdabc71582e17abab84e046e592a9cc60e66b03382a160b9415829e4c6e5ce46b9138819646f8ab20190c57cf0a1953f871e8f2f54b80d4e7023f5056afc715c3ebe04785d64d3f4e313b964a87a9f065942139641b2cc7391ae4401c40c863db (by decide +kernel))))))))
    (s 119 (k 7 12 0x214545a83c7a02bd6cfea83c2d17472d6625740859f329dc2098d4ae810b71a2e8cd7089684cefc70a159ceec7a87b9c33a3353599d8333163cb85c4a174781a0499067ca85c0f074969a234cbb04035d2a0a2c461b78ee378e35b0d2271e8b92d720cdca7781bcdd2a2c4b35b80cbfa70ec3f4b8d0b557a02ee60669dab8d99199aa98e3387a0c1c718ea90ff745c8ccb (by decide +kernel))
    (k 8 14 0x35307b0b3c2855c6245d1207c172b40c7cb03c1ead9e0c76e8483327eb09974941a731d8d16438b5c167c004d9f45d5a40e467370216a98bdef94e0e87334db856c3d4c01c856010709ffc2f99b0aa6c074af7ae6cac743d1f0c54171d176ff72d4efcec3fc8de07d1957490bcf27939dccfed4c457e3a4c832effbf53b46ac056736c71cda9df8ce6d175c8cce677cd37d0332d864a142b19a9f857e341c2991978cb529ec5b4d0bcf2c9026e5a0f0b5499d1446b976323c52190a8bd0661537ea8494315941ad7a32cc9f160b860ad38cb52129064598d7aa94e48394c2e5d8dc623 (by decide +kernel)))))))
    (s 108 (s 39 (s 127 (s 97 (k 8 12 0x27e8aa8f5903ed6cff4099e2ae8639a06350bcac398669f3332f25b57bea8657b269f7cbd66e1fea861cd89e4db9b23c9b87bf3e46ce7c36d9785e255f709b496b9ed37d5c371b27aa62af13035536f1ba1b0d1e50e2730dab90e667b5ce57d3516957956933f81c7939e3d861d06f940e3c2a60f4e87792a1bd4fb9b831e3c6cc74a60d3f4c039cdf696561de49699ed818ed4afc5cb7d6cac30e6a9b1182d6079a4e2a3dcf7397c168d096b054df0e868a090e6a9f4e1e700d62304f06ef4b279aed7863358d6f1b45061241b8d32aec9f00d69b6b3025e36e13989703 (by decide +kernel))
    (s 91 (k 7 10 0x117329ca5bb7e932a7311a2a290ecd25380985a9f26d00183371cad83c13e6ccc2fcd2d0ee37993f2638a70dfc598f0685b6db0fa1337c5e336de2db680e320c662812d4b750419058664333c586e4d468e7135db0dd419e1643 (by decide +kernel))
    (k 8 11 0x3f39544546a5789374bd117ca6c9006e8bd765f8dd3934494aecc86092be8885cd5521bd719c390d024d0b748333188d0ee891355127035ebe5d0ec7a0ee85eabde248ac07abc34418d82d4ff1da8a54f82f720b40663718a95e4b74fe0dbea92df1aa6c72e311fd619c3fe418677196d8233fae50f920e6a78f3c6fdbecc9e343e4deb34e76102d9e9c5c80cc76a9b7c8ae67eeb0f371e9d8743 (by decide +kernel))))
    (s 119 (k 7 12 0x2a91ef5e74bc46837457691e2b7674baafdb7ac062346833dccc165bad70b066e73cd8da5aa993844c18e3cda2307e3acb1edb51982d051bca7e6b88763983c06e339adb442337a6190e067370031cfa094a812fdbf1d0d1043957bacdaad68a3382ed70f6640eb342030c2b (by decide +kernel))
    (s 115 (s 97 (k 7 10 0x18fdf473cb9e3c0268b85badb49eec08795ab4c85c99322f2b02c336badf1ae03f53276266643cc8d72d26576da5578dad6eb49235c9117235e3fb5279caabc6c79ceddbde321386a9b1ca70929de86ca04e06c3 (by decide +kernel))
    (k 8 12 0xa5460fbda3c78da138cf3e0802e7b8c59c2c2e16db44802010cd6ea4015fe20b71e35920c5e254e7e257d0dc6b4d16da474adc889a97c34f739edb44887c4d6c9b742d3284dcb5543dcf818134499fd0ff499fdcb02e94b2c75a743c1a30addd1a5dd46e73a72c817a1833661912f4b43a572d6b34fd06486e32ce1f3b60fcbe838d524761de707034674b40f021292c150d89c6eb69285817c3a28071b976971e9b2ed29586696cb766bb5c72a312b91b65893549ada7dc0c876340012c6b1ecbd48cf71263b61d0f4663 (by decide +kernel)))
    (s 131 (k 8 14 0xa48b8b0e6f2db1b8d98e7e1f673ea9d5ae039f2d72f0b14f0d39aa9fd2d36d97c3b5ac5c59b521c3c6e86cb234f9cde69bbdc6b4eb6c9fb7e59979371379e3991e365bbc9be59afd4ed84892cb423cd9a92f8743c5a5b8d7cb13e99e236074372cc61b5bb8f06ba309253ff27eef5c262bb9b6772e922431aa676d9ef59ad9e6335b3d18f434c5449ddf4d45996dc21bc73b39bc73180e87a3849cef23584ad65fb5daedc48f495c262be4bde2491aeccc7991a03d8dcafa6c9ecbf3ccbfc988487782d98bb5769cee0fc229dc64b753ecae334b70b91a6332b2e064395200133e932b2c8e8a94c1c35ace6f1e55ea46647edde656cb65a1c0c2b (by decide +kernel))
    (s 121 (k 7 11 0x49123d427ebc5b19b045892068def5c8d92edc6f0ae032dc5ffac274644cd52b92966c94e9ba5eb460ce16320dfc99982dd1b13c42f91ab4f7a334604ed5fbfea0c83d4fb19b6f375acf745b918e5d9f581603b481e99b281690242ec681253e2f520443dd99357bb16db56959f58d7634768160478da0c9e4d54a37fa767790668c0663 (by decide +kernel))
    (k 8 14 0xbc864cf7f943df903b51ef07d0e5633c7818af4cf02ed26443c0998ec6e0dc82d6583e0c79e150ecfae7d2d0ee1939fc0c46c0066236032726e16e591382c064afdbb287e5fb90ce5f0079b950f72191e6e54782c09c34545022730c81dfb7630cd3e456572e0b2acc6e3fcdcd7af3983967fb499fdefabdaad14ce6c09ced11a0cf96873e5a44e0bb4ba5e889990e6fdb626030cd951c7b866cb8be3ba4c9ba595eb7ef80cc7a3 (by decide +kernel)))))))
    (s 171 (s 84 (s 127 (k 7 11 0x429250806f7a223c21e01d9dcd0661d940e9c1a31feb476b78bc743acb288c1a1e636d323cb21c0f9587e40597948d95532392cd267f65b0599ec90b25a7ba0e9b50905f5d65fbf8b0ec60983daf587c3066f53caba1da58981551f720f8cfe69605fb3188ccb (by decide +kernel))
    (k 7 11 0x8a8bc731b299cd2fdf01b8d97c01745a03bcd1f8e63d1e3e73119fca170303f369ad93da5c0cee0bb593fd6160b74603218af1dd6bd7d51cce65aa4870945e3e9cc6695c947e4a6b866580d87a9d3b02cb1d29a2e9c17198d52008ea592d900735bd5b484a1b1ccbbcda4b2c3a1e0c468b6ff42e6b9973a9705a237a2a968bc37ac730773ed6a3 (by decide +kernel)))
    (s 138 (k 8 14 0xca501f42e6f1cc76afd8c9f9f3ccf0658ec681303c8db3f8e5922b1a1e6b46fb39938496ec31b8e15c691742e12cc85a84f4b4d73f9f2cd569c16bb43b9118980f5340018f46890c8133cd0e32c7e162b7dda9cb59168c5603965f8d962b2006e311aa42f32e3c2d33f408d6f4590fdb0522ec68b1cf8c95e6581dc6c3257ec670661ee6c0c3a1e6705a03719ad1e0c33ca4180301a0ca1e8c55cbe8bc354c1e25c1df6d4e2659dfb639a15360fe1d80660943e3234c025b8ccb1488f1a0c9672278382db6060cdc60d0d182c34384a0767e3b583ed40ef5ed056a3 (by decide +kernel))
    (s 66 (s 127 (k 6 11 0x22db4198289069a7a1f2d02c284b2d29d1590dc00cd5b6f2c8c87035c8377c96dd2d8a868b65f8e5681f804f72ee083d2fdcbbcb65c17237cb91da5cbb83a1824474b39b95cb60b6cbc2ccb (by decide +kernel))
    (k 8 12 0x25a12a6364bb0cf49950658e0f01b8dd3c3c015a6b2c4d99a7f900cc68c9656b3632dadb40b7bfebbcd660b467197180dd6bd325936bf02e0b3190d94872d0b9b2ab5d9615b2d1d14cf216598ed69831cf99cda3899efccf9d6dc3dfb719c233dc9c603618aa30d4d6c3795e6d36113815e4a33a9d8a80d46782df684e54d4c7aae119e347c1c16c963a2e0d1467b588cd473433342df684df6b882e15c3d7eac706038f06d6a3 (by decide +kernel)))
    (s 48 (s 156 (s 114 (k 6 12 0x55b354fba90f24f9f292425ad1612a83c2e550f43b4c033d0f99039576064312d14c71f4609acfa514992e21818d623 (by decide +kernel))
    (s 96 (k 6 10 0x16fbfd7bd2b2aa239ae9325ad0244b29a947a651aec5a6fb6bd292a2ab22b089653255762d37db5e8ca64aac8ac52ec73c2cbef4a55571d56aa45aad8c3f66db (by decide +kernel))
    (s 177 (k 8 15 0xace811aa51bbefa2887a76a75626b149d4976a748bc35aff394a5c9251b45d2f3340f762582946bef82bd30553ceac4d6293a92e130474b592a129745d2d14f7625e1ec16fbfd79aba4eb7a60aa79d589ac52752586482d799b4853a1804bd2df6d3671e9355d807c1d769b65b2fbe5e9bad57c93a22e546ac6f97aec91bf8f65b75aac8a546ac787b65b2fbe5e9bad57c93a22e7363d2daade39d5254556491ab1da6cdb78983e95061799d1b2ad76932096fdb (by decide +kernel))
    (k 7 11 0x19a0ab44651f5513b2a17d5aaa9fdb5e9c33ab135d26c1d497096582ce96ba54580836488d4096c91bf8f65f7cbd3055155be48bc48d58cdb7ab42fbfd7bd01347d10e1735e64c925b2ad76932096fdb (by decide +kernel)))))
    (s 183 (s 114 (k 6 10 0x95b0077382c34531a32573a8c9672f37aa0b0190de6c1e6bb5a3a10b1183ab4346061960f82d8199683 (by decide +kernel))
    (s 150 (k 6 8 0x2a01cff9a398d1dac1cc12b9e0f0190d15bc88171b0f52c9363801d0b211b2dac17b4f4a3 (by decide +kernel))
    (s 186 (s 60 (k 6 11 0xf2e9baf2d9448632cce9b2fb3a5e6449c28b65acfb57c4e9da52982c852d95eb29b744563aedcae5f6a81b153ad94ce6485e64494483a1afcaaa27ac1b709224cd909392ba1cd1655b (by decide +kernel))
    (s 165 (k 8 13 0xeb4a435be95048c7fa5f80ea04b85450e94386347c9c06aa588d668ffc7fb65942a1cc3340411329dfa4770be25a03fb35d86728c77e94a31eac32fdcaa30313fb0d2fd82ddedc9811ec1b6c34c7f0a53bcbc11dfba94ec399111648148217343fb09a49d20c39b248fecbf799420532eefae50323d9b6c5fa8a1e27f20de27a86b6aa6460e439b29f8bf48863b59a51bd2c07365fb59bf942c16cb1ddaa89288a3f2b026b1fd8ff5b251b55fc8d7a025e961940ca4c8f655b (by decide +kernel))
    (s 0 (k 8 13 0x2143c32b586d4212d56a1d450e969486e20b91bf4b407314347993638d3a2504bb52188e33a26f058292c33c2eabfe35d20d73bb5fa82c4be55ee0bb582a96f4c9417456ed532453b022af0cd2410b91eaa8a5219ae820235ac4b619050f918644ba523a882e15143b4ad01cc66687a3456ba244c7274c06864863588c1b63964f970c9d0b4544170a8a1a2d03d0d1c380b2e3d0404655b (by decide +kernel))
    (s 210 (k 7 12 0xb9e89e8b0454241c8dd482d6ea403224e382ed2b407fcb0a1b64818f4603448808f13078a4eb4689b0460b66972a47e70c0c4b49a7dcd937b82245040e468a9f8128b5896c36a12d066474a1b40e435105baa0a18340c68c7240466db64c8f3d1412742e969486a20b85450e1c059719011a4d0a2534655b (by decide +kernel))
    (k 8 12 0x21f3e142d150b5baf9e8425c2a2874b4a431cb8e0bb4ad01e868c068d0b68964046886d4291baf9e8425c2a286ea3971d28910e0b91bf4b407ccd0f465b46b9b0f2b4a212c808c1b789f242450f918644b24c9d112d192e0b85450c1ccd0f47992da2590119b6e32279bc160a4b45d16a237a6ebd90a634c15ff19aa4f4dd6bff73b3582c4b01a934f9cdee0148b8123d551aa231de9821ad625b (by decide +kernel))))))
    (s 96 (s 54 (k 7 12 0x5510f91f1263552cde902a3cb74d169992c4890b458b486b74d168cc5fa672cc0a8f2f49544945e06d320c92428dba435ba68b152cc0a8f2f4a8b0374bb5c8a58bbd3cb5562fd38c0c86f9b06374d1769b (by decide +kernel))
    (k 8 13 0xbeef5f4a74f4fb23523555aca68df25daf03ab53a22d5237c8e6b4512f069461af9ed9220daacdefc06110eec332451a566b1fdca85ecc151bdc647b61a35f11e8be20d82d229a1dde24a30666b1fdae5723591ec1b68a4d8a30d7f1253f2fc5788366b606be4a2fb5514d91edd70e8129607f72a3fd0bde0150260b431dd87ef732545745352935da640d631bb4d8e488493574e9a2e572f3a426ca0d95eb06d8e488493574e9a2c3f679b (by decide +kernel)))
    (s 132 (k 7 10 0x1435f80b55a3f5f648b112655a2228ba1afc05aac1487d7d9221215689644745806d1215e8b136093e4c812e14ebb4df6488d224d111459e6df365f7cbd375aac88d40e2016072355b1be6cbef97a60aa2ab7c916690486e34808e472a35630fd8e4e8d6c24391aad8ed366db (by decide +kernel))
    (s 42 (k 6 11 0x325eb93129ab4492814e95408aaed6d86b2cf40a50df1b7dab36142cda80f098596ed769e9d2edb251f6c8d3faedbb5e354a559b00db654f90d9e1fd1e6dc9ce556a5364853a5505911d5769b (by decide +kernel))
    (s 54 (k 7 12 0x3e549ebf674acb6eb55c337b881237cc822d56c7db6d5e9bad56f922ed5048d56c7a5b55a95ed214e110a5d2885155da5682b8a529aad91603235a966ac1408aac3f76bab4497814d136129d2a81155e96f036b975f2d88d263a255b22c10cd3034f75f2d8894c6ab6458218e68b0fdaad52f3f498894c6ab6191d8218e68bd2db93653a04a091ce6c62a21455769b (by decide +kernel))
    (k 7 12 0x5add2e6eacb6ca74a4f4dd6ab866f8606e2476a8c8ce88b1cc958ed46f5cdd596df2a4f4e92a2ab84f937c3037123b5a6422c73256300ddadd766cb6ca74a4f4dd6abb53a22c120aa5a091f26c7a5b55bc7123a34af2476294428aaed36b9ba34c8ed48b34d8dd4455679b (by decide +kernel)))))))))
    (s 174 (s 114 (k 6 9 0x54d1480dcec1968e63466bb781c873951825ce878254a0bda11e640f42d691dc40e1364491ae323bfacce069a119683 (by decide +kernel))
    (s 96 (k 7 14 0x54c09bd53d5b4ab959d4960943a164a2592911b144e549c623b4d0c1685f7fafa53a7a7b9ba0c8d723051bd6b45ba12db284cb206b9ac3337ea7aa0f42da1ae4b0fd8ae9dc4640f393190c173b0c12a5436086b11c676946acc83a496a674b4a53657aed20a011231ad56c769b3da45a57479b (by decide +kernel))
    (s 150 (k 6 8 0x2ba71571929ac1e039ca118c87395bd5201c644c3c6bf11e6cd55ac17188e33b4f4a3 (by decide +kernel))
    (s 204 (k 6 9 0x32b647365bd2d932bf789775b27e993f425924429635bad566905b0c0c89af0154f2541e082c171c8f92099182a883d4b3a22cc6b8504563 (by decide +kernel))
    (k 8 13 0x8b07d2a08c83e5a110e46ca8b486a16b8c81c8e814097c34af1100e60268d287a304ea6c3753ad60b6504c8f6b254188d1a12507fab1e57c20f13e4844391b29050b5a2d83c0e47501903d0625c240e603234a1e8c5528a439c18e4d88311e96d164a0fa59a450ba5a1c8d150b5c3190390d15462586d1ae247a0398248d287a304d86a9d8a9416d9dac95062300db2909245842a0e46cb4a4350b5fab968f321dc0e94eb0312c53c7fa04a0e8769c139527188e9776a19b0dd2daa1681aa77882a5c160983ac5235d067b6eb9345a5bd679b (by decide +kernel))))))
    (s 165 (s 114 (k 6 9 0x8c81dcfeac3d0090c95ce41471940fe52108c323403ead0d181aa43397d00e660402db21a8199683 (by decide +kernel))
    (s 126 (k 5 9 0x1e6d4fd0994824dbedd2d4ed96c36f5a4dacfaf292a2d774a0c2218a9dc170a75f2a94ae1683 (by decide +kernel))
    (s 150 (k 5 7 0x2ae715d1ce4d60b0390cd40ec3c6bf1b1c08e33b4a3 (by decide +kernel))
    (s 42 (k 7 12 0x1435f8793aa2f1522ac769b3eb84d86823aaaf33899fbb2d86d96ab0521f5e24ab8580628b7276b54f2625286c13d1d5570d4fc5814ed6d86c6b3f6dbb5acfed596ed214ed769e9b9345bb4141cd155769bccdd0dccbf31cd568fd76a74b912655a2228b4668c9024750b5820a0d848e1a520035025967468950b97e64472b5da7188c06f0d5fae8775b (by decide +kernel))
    (s 54 (k 8 17 0x8a6b95d4fc15141550378a97578a965705a285b25ebb541c29d7a9a9fba801cd040df5654168a16c97aed5070a75e1ee52442cf82c147976a2431e93a68b60daade3d89ca091c29d6ab598c46a63aad72ebe5a658bb4ad10df263a260dda6c92a46981a58a54796c4693182a1010c734582a95ae97e4c4601508086eb45e1edc9be6cbe393a7a6eb55910280944723851ab1a33864f4782d74a82460e8c14a7581896899cb8d408dd3b5c28775b (by decide +kernel))
    (k 7 11 0xea435409854ec144aafb0d9ac8fa0552e0bbc91f110e3c1b5c2983adf3b798d5005e224214b41e2a5b56b5b4bf417b481ba5b571e566a410b7564ed70ec3d62a7598d5007be76b1c8852d060db (by decide +kernel)))))))
    (s 126 (k 7 10 0x754c6cac35019c252418660fe5d1da44ba4fd48ed2b5dd6f12bec10508cc1d53182c35003507cba7b48976991da56bbaddac82bec10508cd724575d4c1b0fde260fe5d1da44bb4c8d681d531d26430d45ae120ec77a5b (by decide +kernel))
    (s 42 (s 195 (k 5 9 0x23f56190f056153be4bd7c9b029c123054297058ab03ad112f40d4cb460683 (by decide +kernel))
    (k 8 14 0x56bf1968bc516a9655a2da1a6cd16853fadd6ab54d2e5753f1542f9344f5da4538246eaa5c174a75a29a4cb808300d80d0a251b3c75add6abb4dd0d52efc75aadd3f5a225cab7531459e6c56bf0735582897d6e92ae88769b1f355da6fb24424a23cda33b54a130d2f4ed7e829c64e9e90aab49a697a6390a70a85559e6ed5284c34bd3b4a9053ecd1557a5bccda219b0dda644176b6a63b153b6590f5eab03ae95cbcad002f110a5a0f541beda1e0ac2a77697552e44169b689eb156075d2e095a00582a968300dba469257439a2cf3775b (by decide +kernel)))
    (k 8 17 0xc6d23344a460aa14b82fb6d66367d586cd736e802d92c3a9d8ab03ad558601502c7222429683e4891d58a7ff56ab96aac5e644a0f06a768047a905a1eab07003508b010763b19b598594ffead572d158b15d211dd6e368adf2dd263d4e97448ce3683e5ba4c7a544c1b4564e9d83801c65466aa3181a0f0f68a2930a4038ca8dd6020f972b1a18ad85201c2546ab6c48c1f886241e66f972a81a80e12a3749950c60683badea71a1da80d412a9e83b1de96d16ad3ad568b56815455787b7c851d445568cc76a5168d445568b569d4455643b1da945a75115584ec76a5169b262ab0fdb06ed366db (by decide +kernel))))))))
    (s 57 (s 156 (s 96 (s 90 (k 6 9 0x1c9123aa4a9760526404c10d42aa908d098e4e94ac1b6f9224754952ec42bad3fcd80304a908d098e4e94ac1b6c3f6498da35a6d1271b452a4d03619b (by decide +kernel))
    (s 54 (k 7 12 0x32d97de80aa2ab7c9178912b1aada4a8aac8b12256321db2d97de9495155be48bc48958c276ab596cb6ea22ab355163a491631b44b2992ab65b1a2594c955aad8c276896532556cb6321da2594c955b2d8c63769b55b4951559ad8d154117db5e8ea64aacd6c74922c637db5e9495155be48b35b184ee977db5e8ca645155be48b050ac61fb (by decide +kernel))
    (s 174 (k 8 13 0x126484ba89324255b74bab1bdb266a484ba8876d936fd7d8ba65bed45a06b1fe8e624a9322c336e9a236fd7ba68b4bba651af122563a491631b14dd02206b851045ae6e9946b555222d96933458c636037afba1ce976bc06b01aa1c58c148b426b99bd6a48485692e97d5ad30fdd2b83a9ce0c12b47437b04ad1d07ec12b47443b154a1ad8eb28305c180da4d574922d96c637b0522f67a8051f3e3649560b830fd80da4d566a6cb18291643b4260369355915246b858c63769b (by decide +kernel))
    (k 8 16 0x849b7aaebd944b4bbab5e0358291619b1d666fd12484cb43858597cf708fb2258dec52199a1ac9245dd42a2875619baccde0e8e49084a1b2f9ee11b2d0c8770936fd7dd0254b4b651acd5458c148b18d8e406ba6abeaeeb93c712d2ed493c31aed44e458e4bfe4cd1630fda65131b05c8d5a91623ec866c644191035ea4889543ab0cd9247fea5d73d791efd23bf23c59b3da8aa4ca764926dea489d7e2dd2ca3631b04c0aa0d822446a95190ee97603695c55644cb637c9b705515582e1cc116cb631bdc26dc154556093045b2d8c3f6f936e0aa2ab049822e93c2c643b7c9b76532556aa45b2d8c63769b (by decide +kernel)))))
    (s 168 (s 90 (k 4 5 0x7c80d62e1701934503f343563 (by decide +kernel))
    (s 126 (k 7 12 0x3b3608ba913a4b9eac57689d211bd58ded7244b9eac8762b6efb044399ad2c3359fa0c64eac6368bd7c95244b24dd0da9c2b630416755941896d93d5258940d35d244b2adae48ba856ddf603207a1a5914af5684e1e177b269225cd696452a24eac6366b07d86a9c755941896d7375544560db61fb (by decide +kernel))
    (k 8 12 0x3ed65a3f56696135c93e70096caa4b5bed45eacd214c26b927ce012e16c11d2d787b7dbd5591135c93e700976bc0e96b0fd864468ebed4ea6b7cc97d9aab025b2a92d6f97af6588a958aab7da25a2c787b7cbd7b2c454ac555bed82d025630fd9b6fd3d7be53bc2a06e6b927ce012d95496bf4f5eca9dd034d724f9c025c2d823a5af0f7cb54c77182152f54eb653a5ac03655b (by decide +kernel))))
    (s 195 (k 7 11 0x355c01d131b2489c30c169b1c20d92e1148b11c25463955e1d97c7274f4c154556f922d13eea1c1158cdb72a0e1737e89592c195808342c53aa81870e86e91da45ae4a3eabd5cd70c474a8192235025956dd26de9355da5684b44c8a59a4eb79b37c29931ab1bb3 (by decide +kernel))
    (s 177 (s 90 (k 5 8 0x1089736f55695a12e132296693acd6cde3563 (by decide +kernel))
    (s 126 (k 8 14 0x74d65d6ab857a7d58357bd21b2de97e3578f436326abbadd48b7da1952ec6b922ea44e90add2eac57689d215ba5d58ded13a5d443bacd53d3af64a16968b4e8f57588db18ad22c6368afb5690b9215ba425926f56a71ae0b0dda54a0b853aed7090625b3503a26360a2b2832ad806c06bd3af948934b29af575ba9160354ac629ba220ce96494e756b4c726dde9d7b2ad21697697a1b2aaeb84cde9cb1d248b18dd2b8c161fa9d0a7582c921c175941896d73697a5d6eb55915ad8cdb61fb (by decide +kernel))
    (k 8 12 0x5131b2489c30d15070951ae46888460a51fd5a023abd5c211426b7cc96c34fbcd03140962a2142d7a5ba4d5e25695ae19ae0b183e0ebb4dbe5eb8e411bf8765b75aac769d1162a02858c73c2cbef97a644eb558a80a163d2db29d3ad56093a7163b4d9b6d144147d17408eaf33594e62940dcd749b07525b29010a16b86ea9500d38687804b066f64e14962a02b28342fd5cb476b67e143552253f808f3251f4daa4d369eed1700d34b12c036035e82780de1826c6cac7aafd40783aed3655b (by decide +kernel))))
    (k 7 13 0x7515c29ac36e8e48550b044b9563a0d0a2867b4a6a9696342a4588cd40e69c043418ecfa558186e932a08384d0518aa0c0a423d2d9a81d4077222522ad6831a28a03618af011d2ee9357da44ba55bfeb866b82c7aac101d769b75751490c0620c3b3 (by decide +kernel))))))
    (s 183 (s 132 (s 78 (k 5 8 0x2934b63a54055aa4cf4aedf400d010cd3400fe1466aa0d954ea37a96691262423 (by decide +kernel))
    (s 42 (k 5 7 0x526c2825fbd808cd6c2a14b314455baa04c830680643 (by decide +kernel))
    (k 8 17 0x2936082806868dd2242355b6a7535a264b5553d6b19aa9b2c24e46c36b3193e84b00db244a54af0a205fb4428999285108ad10ad1fad161fb1c9112893a23cd82898d12c3ec8d49c48944988ed60f04ed6f4a356629152ae10043b53228ee3b7484604629152ae121d2546a9119e6e96ce2a55824301aa4645192a8118cd19a476014a4c92347e60b55dae97d7692ae88f361fb14c2a051886c982add50264064312d8221f23824762454b2cdbaa650807e592a118e160ff4ea21010ecba20cd8a95f60121daa8c95408c936ecc172f05a1b274ec0320c7180c727521076b4c9b48f852d466db (by decide +kernel))))
    (s 96 (s 150 (k 5 7 0x3503aa4088e6305866a07a16423a539ae3c0a3 (by decide +kernel))
    (s 54 (s 36 (k 6 9 0x173452be5aa8a7fa87fa51b6ce911ee57cbbad8a77a97251b554e6911ee57cb726aa29fea28c47bc9f322c22a5dd6e9320154bc0dbb3 (by decide +kernel))
    (s 24 (k 7 12 0x1a91502d412a0c36dd110061993f0a19ac2b2ddeec3166d141982a812d9243d5a08a8581775b8da19d2dd7cba20531c21b40643727e91dfea4a765f85694e28c3fb1513c26591efd23bf25423dc53b5ca9729c5187f627d1fd88e6ca311eeeb74bb55a44ea22ab7cd8e143c6a4769b (by decide +kernel))
    (k 8 12 0x1a91502d012a8d338dd64401acd1143451573b001825468aa7a0d12b501401775bd48a8160b43b589b8580ed2945241b254781b2589a4db1afc6d26c51877629d2bf89e28c8a2db23d8d745b60df2a214d8861fda2602976a6909083769b854f2cfa2c0d2dd7cba20531c20086e4c954e8092840305a19addf4b360aa04b35066c921ead002eeb64aa7401901d0c0dc6dd2f2a205318243726ab488154556f9b1aaa148ed3637b (by decide +kernel))))
    (s 90 (k 8 13 0x14950a8021a804a908f168ad28c3bb15a4d87f6f34a30a5498d6d72a7d81cdae483775b5ccd6e449b0d29a59b1adc9a2077cf8c12a423426eaf7d8b52398c32833cdda887c8f6a59b07cb35f165d112890c71b43be1346b67912e344db1512fd588f4a7e29b3c736419b23fb52775b7484d1ad86b526b7276a59f304a03cbc48ee3c5974581b0cd8246f7a4a2958557a4a5815a6423a9775bb499241ed1268822352f03649b (by decide +kernel))
    (s 78 (s 12 (k 7 10 0xdebd16c7e9f035fed5211774037af0cd8e146b05f045dd07ec52491ac148bba1489756037af35b1ea8d62b48bba00d8ad1bec0ad22c5275d5d2eeeb629ba851ac148b2c9975619b38ad1ac148b7c9ad5709b3eae97781b (by decide +kernel))
    (k 8 14 0x3b21405c186441560be35488a18641d1aa44649b21143badda44e40a957876b63726ab613660aa2ab049822d94c963b4d82917acf8501707aa8420ab05f1aa4450f5685a88d144b055aeeb63b58f3a449b3eb751155e26822446a5da89d6bc0daad84d982a8aac12608b653258ed376ac789c7243b52ad57876b637261fbec8505706540be324d0fd359f0a02e0ca817c60b430fd9e44f6a24435054abc3b5b1b0dd3ee9946b0522ed6c61fb05503921952af0ec52edc98641d1d01c88d920e8c4a80e4461fbd512a02297775b7cbd784d9ba88aad548b653258ed3631b (by decide +kernel)))
    (s 60 (k 5 8 0x1b235f74f57a4f94222dd375b646bed9ead528545a58648b74dd61fb3dba4457449b (by decide +kernel))
    (k 8 14 0x15b48fe8926fcd7837cbc1aa5cc77562b49b16614cb923d8add2f2c7fa5794be25f84db9ad7241f451dc2f8bf136c5694ec8f75649d23a146c63629c1a59836a931ac92a5c8b15b75fa5b2598f7637d20c53949e0d31da8d4a28df5619b451223f94d92d7251b29a89527a5e5a2db0f4d91afab24d9a81f54c60b0d17284719da7a5192d122a168374c9ec367ab51a44b552635a3e23688c8bc6eb0cdaacdf4257101f970a16eaa5e4bc1aa5da9a463bab5a61fbc1b379294fc8306f49b7d5e0df2f93205be6388f62dd15a35b1dc2b47f67b4b311ed7241b44d8beec8c9b61fbe5a7c678b129cb63149d18d170b69065b4c60c63769b (by decide +kernel)))))))
    (s 150 (k 5 7 0x6a07d5a4802198d14556f7003619ad2d0f572bb211830b0373b0c0a3 (by decide +kernel))
    (s 186 (k 6 9 0xa7401e92090f068318ae8c0232584c001b9f028e46a901caf59a55f5824344ca068345720a15200344996c3 (by decide +kernel))
    (s 174 (k 5 9 0x2d5ce07d502c13a0c72a635c00d87a93501d908cc6b83581a0f92b46b83c296a3 (by decide +kernel))
    (s 180 (k 7 11 0x195127582a8aace6e04123348510b18e556f0d12758276f3ab18ab9d828156211d5684d9365b8f62732345a75b2429d2885155956e9357c83a55b1d26afccd8dd275a131540f599b19e6e9357c83a55b1d26afccd8dd275a1304a07accd8cf361fb14c89c9d74aa0455655ba4d5e752332356312dbb3 (by decide +kernel))
    (s 144 (k 8 14 0x2daccd3e1663114bcb62a2d510638481c950643d4d2d0c0a94064a8314f051d2ecd696dd2e151e5b1514a88319edf20390c3f76a57c3c3b4b011c2a8e152b043b52be1e1b2a8d736460463fd0390e977c9854424865fbe485099a6d24a73aafabed8644a8b04c68c037691491297c21919e6cab6ab6cb1132d56895163557cd96ed5e99132d56eb63a5daadabd3653ab2db2d56448951630fda13848ea0a85446292a50898119b6d12ab084f32249109a252facf36ea2052432a2ad8a45243b4957888c4b6693dac443b551e2230fdbb3 (by decide +kernel))
    (s 90 (k 8 14 0xe6c5a4aa46334eb751155b66924352c735475233363b4c0a2060f40844352cf37992cf9280f2f52034b7498e88db629a4d57493ac148ea5a1315a4fd53ee93d59285316e56a23a4fd53ffa9c988544679b07cf552cd9a74bb531d11b6c5349aae9275a2a5a130fd8edb120ead2a5ba88aacab639b033646334eb25a215c1fb10821a96ea22ab12dd26afb1493ae1919af8056221a9649b (by decide +kernel))
    (s 78 (k 7 15 0x16b65fb57a6456b63751155b24e94acbf6af4df245dad8e95408aac576c93a52b2fdabd37c9176b637511558ded9274a565f454f7a6456b63a55022ab12d8a42875095e414ba55022ab2adb2adff474c92bc322086a5d2a81155e96d9274a565f7ca93d3a4a9e7445dad8e95408aac036c93a52b2fbe549e9d254f3a22ed6c74aa045561fb (by decide +kernel))
    (s 42 (k 7 10 0xfb529690a63b4afa4c1e810886a5d2a81155a4da0c94b485384af20a5d2a81155d2ed94e949eb911a54fb1da4aa462aa0455679b7da94e55a0a72a443fa11264745a55a974a21455601b (by decide +kernel))
    (k 8 15 0x296e5f4b439b0d2275b4bf62b49b1461fd89f586877c7f647b15a1346be1b48362fdd216d94ec36f5166ff68fe26dc6d16fa6d4e0e6c8f6d91bff6e9651b1bdea416876ab40395a10106c95184eed6cbef95552de9915ad8e10123a55022ab12dd250f14fe25722591eca3367ab09a3432f2c937a905a1b2548070951cad0808305cbc1686c95201a8559161062bb05a3da9801a84580831bdf282e560b430573a9e03512b42020c4b68a29ffcc9eb912c8f651986f56aa34f2c937a5bd48a8160b4364d52900e12a395a101061fb (by decide +kernel))))))))))))
    (s 174 (s 150 (k 6 9 0x6a9290c0fd5700304e8a9a64b3c010cc7395bc88171b0e1548c59f4ba2866a03119ac1ecaf59aed6a3 (by decide +kernel))
    (s 96 (k 6 11 0x16dd3b803d640ee92640c8e0e8c0b3583ecf022398d52679a80d87a9b53531d9609a1925c00c47a93582deb69470b67bb705a0724996358ad160b48e6503250efb9a1a1683 (by decide +kernel))
    (k 8 12 0x15455e7905c643750acd4e90157db4d8876488feb14bad56748bc361a2a7b9c0e8a193cc1643d005b6d73e0d063d5b530e3c02354b288a18abf63e3801b0f52caf59ac17b4a3440e9460e5f5699eebe345d18168b4006da0dd045d9c810a5da82786db4eba591ed683badea8a4829ee303a2aa60f19c20190f4017ca0b8f06831fa8a9968b56f3e3801b0c12c08f04c0d161a16b54807188ed60fb57acd76b51f66c3b119181f85499bc05961a45b1bed6291a2ecd4b55ba7648dad0799b (by decide +kernel))))
    (s 192 (k 8 15 0x1634cfaa230204a9f8e0a85bdc80443152381e935c8c364a8efb6f58a4c807739a81d86098d1d2d9e0b6ca0e600bc70992e3c1fda64e00c87a93542f165d2d0cd40623e4d06528571a8e0b351157852b3e6b57b9386936d300abcc9dcdaa0a7d75973fd1b3b0dd644ec2cfbfeb1e874ae16fb5aa596dd388618580c72c7c8b5afd9ad42f45cd6181753b1573e8058675f65d91975c18a90e327cadc65825478d4b49b6bf23e8fca1f6543c68a7cadc65817cb2723fd12a87055b0727ca220f403257ad356a1ea5928372180e97cfadc65e1683 (by decide +kernel))
    (s 126 (k 7 14 0xa80ee444a45d0b4630587ca6a40c60b0d42b30412630205870951a2d3229e0483bad8e695015799b1c243508cd153284035019418ff54b9661ae9061fc53bfc936e548f6899c09828e5c2419e6c130c142036da65131b04261fb150260a0328304c305019419e6f940280ca0cdb7e94a4531b042643b1502611951f2e120c6362a04c145a816120c936c1b (by decide +kernel))
    (s 150 (k 5 7 0x1aa070204e820633503b0c568e011716588d96834132bd7b4a3 (by decide +kernel))
    (s 186 (k 8 14 0x46c68039ae0d06302d571804719da51c6595eb3a61be76fb490a2a4c0d4b7502d07a9a005ab620f10e7600344192a7cdc6303418e7828cdb7aa0704e8206304e820239cbd28ed20a50ab20a7ba5181996d66340b41fab930cab70c1e87b29050b583a3a54a12f55032b0e8769c06aa588d09c6df23167152af5365a7981180d3228c556f854b21bb3 (by decide +kernel))
    (s 132 (k 7 10 0x1095e6b630db34072182e711ce5469b4527561b75aad1fac7680d126aa8752ce8ab155145956c56ce2a55aa4020218260faa6cc46034c8a37674b6784aba50080870aa3b573a8749b311a13 (by decide +kernel))
    (s 180 (s 96 (k 7 12 0x3e613674aa2ab1522e93637cbe4d982a8aac56916ca64b18c6df309b30551558a916ca64b190ef06b2d20d82441ddb0d1fdba8cfc4f0fe28c47ba5a3bd28d8ef4a717e20dfe49b7e9803fb1fefa7c41e0c16d8a748a3647b0fdb29d3a88aadf3634ca148c637a902a0290198d708306028c8766dba4d5e247522c526af36091d584270bd583cdbb3 (by decide +kernel))
    (k 7 13 0x56af73b0e4e0e978eb5f24d9f58a85783ad9692c555b29d70c8cd6b11821631cf09cd8c55cec2ab150af075a1365b139919d05294428aacab749abe41d2ad8e17accd8cf3749abf3363a49d684e935789483a55b1d26af12ccd8dd275a1385eb33633cd90ee9357d814c8e14eb2adf2641d666c625b76799b (by decide +kernel)))
    (s 78 (k 7 11 0x2d2156a60ab84868af186695157a9091d76daae1bad8f337690ab5305582a1010d161e1ed56b2d57608986e9f74ca35915a9958c6360986081126c11b2a8c8760358f13a81c90ed4ab55e1cad8c3f6c1b (by decide +kernel))
    (s 90 (k 7 13 0x88850193a09af5a03cdc2579010a0db7095e6911a886d6cb21956cd36042886d6cb21866cd36141288d524312d9a480851091c5446a0036e9fa90a479bb489ca882a6b75d2d22859800dba7ea4291e6c5760aa0815156c944ea3d6c62a5582a1010c4b799b74c6dd2ca6946ed22991890f3629202141b6dd21346b61ad49ac336c1b (by decide +kernel))
    (k 7 13 0x3534b4302b53040064ae10629e0a3e515200335559103418a7828f0f7a902a18d80192b841c2a8f520540d407e35c20d954643b5517c473c8de59b15ad4f2c974b310b4587ed1695c00e15466aa2020c2763907cb92850ba049b60d8a4950e55c3c3b4b011c3b4a3754043b52be1e1c243252211ce7828f33655b (by decide +kernel)))))))))))))
    (s 114 (k 6 10 0x6ab2b0dd4b2640371aaa1f83419cd4068a242a8599683cc85190650ff4e20643251bf54c7099623 (by decide +kernel))
    (s 168 (s 90 (k 4 8 0x1e6d4c99d5aa07e9379998fcf540dcd63563 (by decide +kernel))
    (s 15 (k 7 13 0x1f68a7c32b5a247d8d29ae368979992d32e9a1f56fb432b58a48b4a6b8da4d84b924532eaccf6c945eae4848937c963dae0f122942dc6393ad68636f97aecb65ba562aac8a33a04ac66db14dd11757648b4ba88762b6efb0452ba5caf576b672295eaccf684fb6e9f75556088db6e9ebc7285a5b2dd645606368a859992c48936fdb (by decide +kernel))
    (k 7 12 0x44e91299756b9bab0442a87f5667b14916912d0eac8766b07d86a5a9d9d2e6c20cd60fb0d4b53b3a0ce9f610667b85b04748332f590ec4b6f941997ac06d82242c6368a85254912c9363963f92c3b5c1f2549c7aa2475b2a92d679e4d8c1f2587c95271b2ad66ac21507a0eb2adb2d8aa14a96893acdb7a5b (by decide +kernel))))
    (s 177 (s 90 (k 5 7 0x3a4dbda5684baa349d68be4c9a96f34d6cd63563 (by decide +kernel))
    (s 126 (k 8 13 0x10b41f0420b853ad736107ab61aa7429082e14eb5cd84199ee86d4e0484170a758a50643b44e906539d5ead064a17254912ccf62922d20ca73ab21dad345ca14bd609d682d4db926c644858c6dd3d78e74b84dd62a64459653bd8c937591540f4e1235aab86cbf55a58a864cb7abac324722eb3419f6a9763d2dcaf5f2ba594d7abac8806a958d56d575fa5748916036b2a5d8ccf6c99bf4492e50b11a24a1890a6e88b491eac876b4cd2e9121afd57c9b2da5aadaabaed6c6446db1caad1c9b3eac132d2e55eaeb448b84cde594e76318de26142d96860912c9361fb (by decide +kernel))
    (s 42 (k 6 10 0x1274fb50b850b0b5a0429cb460d9d52c7e1d0d9548470dd4234e1a1e012c06bd04feda6ce1826c66b558a852280fc1d769b (by decide +kernel))
    (s 54 (k 6 10 0x7cbd7648df75c7b2dbe48b6551558340fb912871637cbd7648dfc7b2dbad570d1cfba871631db54744587ed9365fe39d32a8aadf2e2c769b (by decide +kernel))
    (k 8 14 0x19be4a142cb3a306cfc286caa42345c025cabd3d254dbd96d2ed556f0c486bba75aacb2f46a65d8d93a041168acaf4df20a6cecb69639baed556f0c486b75aacb342c6a9104590ed9287b2d8a1da88c523492d6689649b957a5575f2ba5b2dd60b5c0d659a16315a6388b18d87ee368a46be51b1dd8931f83146254b91641be4aa992c64db05dbd39a40a810b23df257225b27eb87c9223adf2e3058c6f7c95c9ee12d93f4e387c9223acd4eb058c877c91229ba5c335c163e491583ac63769b (by decide +kernel))))))
    (k 7 13 0x6a07501dc12269589a0b5a0c7ebf93dc0361da702908d16d822e8833056065bab9c453ed1d0697198ed46f84d8ee3a6cd062aa0460f4b6ea8e14d7a3332582610bec81c4b3db57dd114e54b858e872ba79acd0d6035488b1187ee9357da44b39ab7fd70cd7058d94aac1d769bf575f1c2488038446e9466b31bb3 (by decide +kernel))))))))))
    (s 51 (s 120 (s 150 (k 6 10 0xbcc1e8182db796250cc68c171e2a781f07304304c8491be0e497ae878d47c920c782646e046cb47d39a81dcb05308a07106a070bdd86c48cba1a2467856e933c86c3 (by decide +kernel))
    (s 168 (k 7 11 0x10a6de5487825438e5784362d4be553c8f592523f802d07237491d153d8b65d1ad6748a42f3219343c4aa856ef9254ccccb4545667a1cb84e34732c2b61c2e2c70199f3941d2edf637552dc72a671fc05c7fa95e72c88c0b1533cd46f33e06832551bcd93ccf4281f9d09ce8783 (by decide +kernel))
    (s 204 (k 8 13 0xdb47f01f07e50250d96f264cc7e9625031a345a04d14700e304535906e04a5f8cd4970664d4669c58aab04813118a9a82d7189967ce072a2405a2e55c40c09b2990483df9419a7d852e43f6d541ba9f6b232ad062acb43d39a81dcb35a2730a993966f23ae4350385ecb3586d52cc35b64831171d91abccc6dcc48cb1481f17efad19615b0e46d3e33e9529d298e468120f964ec4e311533e00d6ec41a9643 (by decide +kernel))
    (s 195 (k 7 13 0xc6810087bd1cc5e48b92d5a6260731a325b07f9e8e01c64b8b80198219a81cc8793c8164ae353ec12d0c1f8d464b876cc02088df4461bba62c132304b8c4659b3bd60306a57c8df3d4981d9395e365bcd04f0e8665b0e161449864cfe1eb35639542bf6e8669206ac3a50498dfb665a2980619e4356a1033076360b038e0683 (by decide +kernel))
    (k 8 14 0x1143b11d4288c1c64438e7367aa3ae0c334904380d5a454b62ce852579071a2a772a0ac1d26af3a04f0d875db44c9153d8b3ce85aceae69551c438d16b929fc9e1dcdaa32783653248d5e641f224d8781b64b2d9fc0854c39cad38e92c77075ce79264f860ed368b4931f2b10e80fa305c6a9839a80cc10e56b2e464fdb91a67f9fa0f9cab8c0eca6433c818c1e39925646fdf5a0ad864b5170a59844ad31ccb2cd0c188fd5c1e740a5c783c6a385010a24db3e77acd58fa7b9be3a18250f31b6b88703c5cb96d8252ee6c0b9a8ae3618f332d0763b (by decide +kernel))))))
    (s 84 (s 127 (k 7 11 0x32670099f1bb70c81ed48fe37acd7090f348273f050063b61e8ed360a8c7e697ec73bf1d0c121dfc90f1ca9ff499f29190e074bc772df933a164b4d3c7e2c53c186aa85c94166b58805931d17ca072334c1ecaa9b1b0f0b25a674a41d16fd78f02ad947bc86188ccb (by decide +kernel))
    (k 8 13 0x14d1ee699fc0c719a392de3d1e9f065968604cc601c62378fe3d205982daf79801e8ed5ea0fa931f296ffd70bb4bdfa30190d5367f4f1e8e6798c2885a75cb8e41dba2210def85b47e3e9cc7435b947e39032c06c344d64f6962db6c021a968bc76273d2b2fd747d19031f2811cf253573d29f5b0a1e0d17098f21792ffce508ca07ba1bade380d866588cf34a470ad566f53d8ff1b28f79cad7a3c08a85c960b4525b03dadc6a3 (by decide +kernel)))
    (s 138 (k 8 12 0x190241e832990c669b107d1c52034542a7ccb4782cc6e3fcd9fc06ad3f6626078c98f46e96593ccf318a6cfd3eaad7aafdb0db6773cd265b8c077342b61d29a80ee6d0643f0e0b74663cc89f073561f1c32e70622c0dcb779063f6b1996db6c78d068a0ddce8ba34cc234e8ef3609e903b3f1d64c8db7c799dbde80615a8db6d0f3b8d30879954d2a1543e8b7e6a0d99e5b204eaaf3272ad54cf61ad70a07a9e63950fa183c4b1ccb22e33e7b3f13e2860e539763500ad9004193b15d541e5685b8ff28788da1a8b2bcb843d553865a0e0623 (by decide +kernel))
    (s 66 (s 156 (k 7 11 0x15403923b1685ac73e0b69803e8ceb05f0871cbb0410c5747f58ac240f4346e44922acbf6d15aee6a1cc08adda2b3332c526415b0c16a2c0008365a399779fbdcbbc0e9c9a29a44755de682d6635505cb9cbb3b1b8c15174b2586860ed39b244845c6c14092a835029a1ed783 (by decide +kernel))
    (s 183 (k 7 13 0x119a392c1fc7a398c039e543699e597180c29861b70895cb52d8caa8667f841ca5ceca640adb6f8d4749938962dafdbab0c498e0bf5010c0f0b25303fd01f9643f5859409b176143a5accdea18980cc68d1576a0b2e06a5930352e346663039603601119623 (by decide +kernel))
    (s 201 (k 7 12 0x1968e04338073d9f40f0063464981f48c70076dab5a0c6436485e60aba37f1fdaa7cf93b5677180d864a4ae48cd96c09db0543c1f27818c13a9a0b79130ccb11a28dc069918bf561b9748b831288b6330e3c0a335c489e8fa3150db0321e3b7b9768e21c9e10ae0ccb454bd8823c683 (by decide +kernel))
    (s 192 (k 8 14 0x72c9d1357b0c06c85ae57eb05851084c5503783a5c00bf5da50374aa30f651268d13c0462484c15d3a3caec36c91502d14131a31084f55c30a5fac1582d60595badb27ee941481ba9d82b0cbc16cb44944605e227a18cda0c6451c162ae7d1eb67f532cc30ceb85b3a8750137a65d9f910deb1506ee774d1c068eb3146246e140c87881e3340393f1a2dc7409f596d318365a3c810e4d538599683 (by decide +kernel))
    (k 7 11 0x52b80663f40723a87acd689c8e690a10418665a20b8cd5478904da0361d8c14cf05a9c748b57ad416e30dab7c10821a2e8cc60a05c140b15d1e046c921047432551e0c16b9d14068eb29798acc101f27fa8190d158baa6841623c61b64ff993e012d534311b071199683 (by decide +kernel))))))
    (s 48 (s 156 (s 114 (k 8 13 0x1ed7a764696b61a37f64698972a35e14240c35cd79992d164a0fa505c61b486b592cde8525858af1f468a2a0c4b3ce27ab55666093ddcaa0c4787bc4c1e0b9c82d64be5410b0b87324312cf6f1f472b0312ccd14887bb1187ec332507cacdf85a2b5a2804bd0ab0e0acda908ed76beb80ad02e44bac0359a82cde24831a75db459283dd482d64be5410b0b9543897a0f6b30f72011e4ec332507ad12cde8585caa1c4bd1436a76d2011e1ed164a0f7520b58ef50e25d2b12011b2e8eeb7a5b (by decide +kernel))
    (s 96 (k 7 12 0x2ada3b2e8f12235a12d5b51a11ad0907ee123562d377dd7a2254b81d4d72569525ac48f6be5e9d6444d7256ab58907edd2c73afa1c89d0fdac1da6e8b77ddebdf2f4eb2226b925a4512df3c2d225d248ba4d8ed375db (by decide +kernel))
    (s 186 (k 6 8 0x5523c932c2e1e9d0d124751c16b65b045a36c893932b80d9916495ae188d46d0b8c343276632806bfac4b (by decide +kernel))
    (s 195 (k 7 11 0x1164a0f7ce8e970b65125a48b11be46bd0c025823921ad6eb27b2d2b9de9d0d96c2149616ea8921ad709653aec1168d122455e188c76e0baa5b4a0c69d012cab619ccc9707c337c9617a2d3c16b446b896fdb (by decide +kernel))
    (s 126 (k 6 10 0x4684941e19a543cd79992f0bd0cab5e644b8c8657375626bc2d15ad97479912c3f68d09283c33d9b135e17a1956ba4897a5b (by decide +kernel))
    (s 42 (k 7 13 0xd5117dfebc15e9b2d8c3e868b511cd749b07525be4885786b5a8d0af82ea11a7404b45d022fbfd79a9d3d3b5e1630fa1a044d6293a92d12742bc35aed215c69430097a5b7cda66f5ae1d8b489769b (by decide +kernel))
    (k 8 13 0x2244e51afbe8af4d737435493a22e6ba4d83a92d122bc35af334300960a51afbec35e9d6444d749b07525a24e877a6386b5e66802e0c4b0fd82df7faf353a7a76a74f922e6ba4d83a92d12746a6386b5a2e012f4b68a2014a35f6de959d1fb47708e6b92ccd0c025da56b61b7df7cbd3aca244735be64b048961920b587ec15160e457dbebdf2f4e9201fbd16a88fae6b7cc9799a1804b456bd2dd270eb5f50e83aed3745b (by decide +kernel))))))))
    (s 174 (s 150 (k 6 8 0x296b3e679a9d304a609e446a1d5c6a58342c6934f8e7d09992a4a164331ba852724cc169f783 (by decide +kernel))
    (s 180 (k 7 12 0xa25e8aafa4fd096695bfeb86893ae5700cd2220e4799b1a2f7d2996f931a2a8c18e74f1a5591a0d56c68bdf4a65be4c7cb41460db3a78d126468355b184ec16a2f5d2996f931f2d051835c8d2ac8d06ab630fd82d45eb327c98f96828c18e74f1a559a91a0d56c607b6cdd0b75a8749acd7e893231ac636c1b (by decide +kernel))
    (s 0 (k 8 14 0x129961fa26ff21581c704ab1521a16ea63101c964aa3b23401896b9ccdd7c7449560c8b1e654743ecda46b125a44b748d2972b024633688a88b11a2c941eab7af559adf325e8d956bd59bc192c94021629a1c8c160a1140f418970b6706b5ce80940358e52996d36e414b11dd6d7251f05457a7aa22fb7d5d65b22353cea6b9cd51d496f922b48df75c35ac143e4ad49507358a6864a44e04723958127ba47e86982a8a189799b2533c28735990f07219ac1d47990c8d603355bd560bd063b4e5e40b345aac0c46e5b (by decide +kernel))
    (s 210 (k 8 14 0x1968e8c97079ed459ac1325e8d956b25a001161e640ec09235a0e47094a58c04b400f418976b6d698c72836ce0c7294cb26c20a588d151a0964737f943c71521a168c8755af4496b9bae3d86551d0c95476511a603a025b27eb8e0912c132334fd1052c4763b5c8d147cd340172366b008afb7d5b2d65b22352cea6be49d496f92255bae1ad71b7124a858160a34c180aa7d824a0c8723e4fd49ee8b6d13a5c10c6982a8a189799b8cc033c2ad6a1e0e433583a8cd586650603c4c1f4ab5e831da72f21450c0c46e5b (by decide +kernel))
    (k 8 15 0x336c1030247eb00cb0b9bfc994a8548685baade8c17a24bc7b3c335405582a3a192d0ccd001a812e97eb8ea56912d92e2048d12a22c466bc28f07d291d42d64a008e8b0c32071a41c8c36c90aa16ca24a1e8c1508a07a0c4b2ca9e4a4731d299619c192a0c4775b0cae468a368aab4423eaeb36a239ae73873a92d1275691beeb86b592da4b36999202c680c0553ec125064391cac093dd5a4d48634dd68625e66d868646fba91aaad6abd58659640d735aa8666b92c94449eea8096c1b35604a67a0fd547ea640e140c86aa85a36cad79566739423dd92a0c46e5b (by decide +kernel))))))
    (s 183 (s 114 (s 150 (k 4 5 0x14aa197472a43556cad3ea3dc23 (by decide +kernel))
    (s 195 (k 7 10 0x14ba0d5464aa1c20e54863342971f6493386a76230482df09012e191a2e0478a2ed7a3badc2d8235c1b5827592d04186d7ad12541c261c685b9305612a8305d1b264ec3e88745b (by decide +kernel))
    (s 210 (k 7 10 0x1d9224aa931bfea322069faaac0e4619bbc9325d112648950b1ad6691f110831a6e4cd58280c92996831cc1c868ba325a25afd47b9008f337190482d70e6486259291e472a40b2e311e3c34775b (by decide +kernel))
    (k 8 12 0x2110ca23463bdacd2761f4433520b7c2404b2523c8e94820453dd88f1f51af4775b253200090c9501ee11a3335608141290d5285a345450bea3dc6a8311e66e111aa2179ea8812dafd6472a0325322192a1c4216e4d7234eca1f2435a2990660735dab67eb90d9bae1b0d4292959ac6b054101034f336b96ccd7899a421ac33378674bba1a6e4c36a109f21d60b86868965c623651ad1dd6e9655062017472a398190e8b601b (by decide +kernel)))))
    (s 42 (s 195 (k 6 11 0x8d2dad2610e97136885586d49928512bd10eab5cbf374dd12469a24a231afeb249102d127740cdf25956ca550aa32c88e8b (by decide +kernel))
    (s 150 (k 5 7 0x1738ae8c9401821a29a80d864af4a3251be8acb54821623 (by decide +kernel))
    (s 180 (k 5 7 0xc42bd1626c126756912e724c4a5e429b2895155799b (by decide +kernel))
    (s 0 (k 8 12 0x2b5f96a742555a2204bebec91090ab05a2e86bf11aac73f5a24485582d169b5d48556e92afb2e99afeb752c88e8ba2d8ad7e02b278745dac82ac769b3eb752155e06ff69464db5559b34d16d6d91a6499025f5b93b1da2dc54facd9a689e9930154200a76b7d483d3abd56a53262220c6a0d4053c0dd0df1b5559bb1a4cb2de65e9da429b93ccd8e48fe395af2e92244742fb3c7514306818d19a9ab96ca25a3f064404775b (by decide +kernel))
    (k 8 12 0x56d53f111025f5f6488485582d17895e414126c7699388f10a0969b5968b64c8922add48556c356a4436535fd745b15afc0564f0e8bc4c6a96558ed367d6ea42abc0dd8ef9359f4a3e549e9931d505248614d56932d5298644922b224430a60a285d5781bb5a4c49b65b6ca9ef4ed214dc9e66f122447f844f5a91e5d24488e85c3c751439cb17826063466b57fd164ab60404775b (by decide +kernel))))))
    (s 150 (k 6 8 0xb9c131a304c10d15bc1719130c3204ca2480dc6a1f435daa56588d32454540f2e206f4a3 (by decide +kernel))
    (s 162 (s 195 (k 6 8 0xae9d12c395f06de020eb337f912a17d9846989643e5816a45ad1e4d38336623a5c0a3 (by decide +kernel))
    (s 96 (k 7 10 0x7b586bd35c8d2d6ab23ec896ab2582a80c90e6b5cb28d64a24d19ad72ca3582d126eaaa439ac0f7aac215070aa33489046ab3790c3f6e9ec9106b7521358c6f13d7a295e2ccca87361064b3424c4b769b (by decide +kernel))
    (k 8 11 0x4269d1a8b4cde43c4484823a541a1412487889090461fb84d3a350d990242411924484300d94d44bf7fa9ae88e8148093c44bb4dd2e283501b509922590e5487811ba912d68c1227c81c91d82882d56a1d450e5487811f2e044fd6b5a300ddd6e961507a09224844319a00828c06c05a516a044588fd58f0a831501a3d59bd0bb22590d920936623f5f03921a8f4b7eac707464a83d59bc944b42218e745051824dbc05a51ca4588c03763b (by decide +kernel))))
    (s 6 (k 7 10 0x31307b2a8a521ad70f80da4391c24a4350258340c68ed4c603295808311e2436c92d60a1f238540012d96c28a18340c68fd389b2a25a67495203588c036eb479283d954105ac143e848e18486a04b06818d19ad3fd152764878adb2dae56020c4787b (by decide +kernel))
    (k 8 12 0xc48911fd9323cb8482170f1ec28a1da58bc13031a344d123028969f5364ab3db3424c95062365c4c1689238ae0e1ad70f80cf910e470a8860e4312c154d0cc68d18144b5d948a88abc44a684992a0c461fbc4c1ef9e16346ab37b2bd39211827546d028d993ead2f47434c4b25b8faa648a768813c4f0c72640085c8d95cf0019921ad11025ad601bc4c664bc96bc48285c8dd40097095f61450c3347006346095243d16a96d6eae2020c4787b (by decide +kernel)))))))
    (s 126 (k 7 9 0x18c98e932186a126fd20ed227e8b4c8d6aeb7895f60828467ab49fa12e93f5235a063263a4c861a849bf483b1de257d820a119806f5693f425d27ea46b5ca0b0d424dfa41d8eed6415f608284667b48b4ae98361fb (by decide +kernel))
    (s 42 (k 8 15 0x56bf28b33598abc6abc66fba051afebe4bf111025f5ba4aba24662b5f9458a91568b7b6d863670853fadb22555d8ed103c06a98ed254404709518242430dd34154cb6c8d40d0775b15afcecda8d755e67337dbd1f5e64ab655145f24a948ab56a41336512848ea4df999faefb7fb47f1462fdd2957d68f3345dd6c7357fac243526fcbeee8fadd255d1233a5e3a06a9fcae5f65414416692085b2c87ae94eb74d05532e54840d0763b00d80d0a2531fa5ae869d415563b4d8f9aad19da6d186c311d82937e51328951556ca49f2850b21ca8de23fae8bb69a7dd97c14153bb5acd95787b (by decide +kernel))
    (s 162 (s 96 (k 7 11 0x3db25693a9ac496894d8b5230490e5afc23604a6c41d254613b55bad261bd5926d123575891adaacd75619b3da0b35aac9624b40ac2e7e491dd892461fb14e8bf5868cec77076c93d42db1cf01ad8774830a66c8d0b6c33206b61fb20e8a6050ed9ed466b16d8e780d6c5763bd0ef90614cd91a16dae640d6c0f769b (by decide +kernel))
    (k 8 14 0x574fca432da055f8467951a255f483752261a6da2a4d56f346855b2644d7d6e9abe89e68d0abc66beb09da6d74d5745992af19afac0f6e9abe8b3255e335f5896c16916303b551ad126c6bafca22ab504993aaf19afac0369b696aba209a342ad93226beb0fd92610670c0c148bb551a3f7c85af0f799b7cc8fa03ea81642978ad7c9cda6c02c154bb4c85af0f7435f9456b20abaa24c85afac3f775b (by decide +kernel)))
    (k 7 13 0x18aa5439c73f58e5848e0b4593f5a370c2a778912b0dd29d6391cd7ef45abd32591a0f1351cfd6a5220b64fd69dc30a9dda6c374a75cac01cc81268300d9a8e7eb521cb1e4707f25cff59b4d9d86c123b8d0c2a774a759a44b99501cc881a0c3f78a2a20ba5a9d80dfab0dd29d66912f010787b (by decide +kernel))))))))
    (s 57 (s 156 (k 7 12 0x159b3e0e47d007b274faa0580ec6b26090b0016631ca9ff540d7400e33e3254582ccbdca2b06cc907a2a1506f418d062a80cf0a6db2b37e1669351a7e5fa993950c06c3f57107acf9680a7003259be8525d9f8d474bf46aa59ad63997894231c29aa174a65a0e17275818e58fd087d0f0623 (by decide +kernel))
    (s 192 (s 90 (s 36 (k 5 8 0x42997f5b18a9570a1b50f030da033043a4c2a5a8dd2248a129623 (by decide +kernel))
    (k 8 13 0x216816d6003316913c1262abb49052c462984ab04c10d54c8a315e489233b49052c4613b1499212ac54870a01476913c1262ab454b1187ec522a55c307301b4064379a691ad474af35f9f59508e14cbd8a4a8e94478d8605eaabfaf5ca30a4f068d67e64355120d0ab09dfad9e14028e9446a36e86bec35037d76b610185261dd1acfcc86e91a1561fb00d8a5b349aad474b0047e3598942446e0d8c160f52cc1298f08321be6415625b7583d155e150a65c47d60c861d250ba90955eb962e540a5fd613549c2247e643149ad919d15655b (by decide +kernel)))
    (s 42 (k 8 13 0x9428154556ca4a23fae32046aa37cc8021a0310655e207a043c15be47968b4c800970b9ae49d65446804b21b278e752a43cc89e03352291b0c7fb072381e8b100763408c789055f3c06c374ead0c724781da54a95c9e11968384c085e1435192929910d546903ebc782adb1ca5956cac311806fd5d44556cb998023fadd6368310655c254e0b35e4031512e650106437c903dbe54007218787ba4b11d2d3e4d9f5da4171d576966f69b49b302e948616d92a01bf5ad6097ab062abc3dda59b80d02e97eb0b34fd2d74aa2abb1d8ed3636448eaab46769b (by decide +kernel))
    (s 78 (s 180 (k 5 9 0x1f2cded36381d02916058a781a9d785d664fa0ea25ba9108eab01bc3e96b (by decide +kernel))
    (s 195 (k 7 11 0x4c02c324b841a2a8f926bf59564fc83011a2808c8118c16192418e106897aa0a3153216cc9aa5a6341952c4613b450119023182c324830171a0d12f54147a961c712096cd2cc4588c3f62368aaf05facd50156ea159ae250ac7715a0872b5b406418625bc49240e4006bf77085d8d868d62b66f9222ee816affa36e0a250b02cb30975619b (by decide +kernel))
    (k 8 13 0x5b609291482280d86c9d10d0cc7a9d4fd6544195862385400d531eaa840c286699521b2b0c4637b75fdbe7a14d00c32b5a0c6eb692a41b0a1d2f1e544b1252581162309dc2a09225a10806c9d06354e9d4206143d4fde552a43656188c4b7894514066942ec7899a22e36a90a30d775b34468e6d490b40a37d5866dd4b686d6180c33a731eaa8a9a54c10743b5ee530e3ca896692024d1604588c3f70a8ec89fa10806195ad06334a1d53a350c28669fa9521b2b0c47a5b (by decide +kernel))))
    (s 126 (s 36 (k 6 11 0x8be58a1d0b6592ed3204be5408783e5f6687d93a496ea804bb1dcac9f0a16cb43754025dd6fb287c9092336c8d7c8ae9174becc90e539f5601b (by decide +kernel))
    (s 72 (k 8 13 0xe61066c921e26402f9543074a0ec778d5f88168b214b5abade3608aeb4a93d5f2b084a8f950763b870f88168b214b5abad84ef1b04575a4237ab04e3558162a5ad5d6f1b04575a42b74939d5d8ec6f689bad2eac6c115d692e549d5e66c53a419d28186b6b91cddd6f954304163bec91690654bf57cac212a374a0ec778d822ba24e962b7abccd9074533a5030d6d7239bbad84ed13a42b7abc6c115d692e549d5e66c53a419d28186b639aeb6e91af915d692e549d5d8ec6f601bc46be457419d2c953bf561fb (by decide +kernel))
    (k 7 12 0x57540b05864b61a09e94639bab12106eac296a77ab8561b3a454417594590a5a0ec77aa07a8c586399083bad8a8130518a0d198a814a806192d86827a51e3073274d0d061fb154c91f401743609e946cb218799a283990910601b (by decide +kernel))))
    (s 162 (s 36 (k 7 11 0x53b47421cf96518a6c964a0a45a8eaf128cab742594d92c1343c157578b45351f168a642ca6f965364b049575751b456f8607083364f5491176aa3ccde96d56e89b624e9e97ed25c51bab0520b78a833860688822ed54799b5cd1d728594df2ca6c97fb7aba8db646be4d9d274ff6946eaf4aeb601b (by decide +kernel))
    (k 8 13 0x29bd916da26e89b6ab3435b554e756537b22db5522ba26daacd0d6fd27ba6babc3d82a9ec7ad72c0b502219548e13ad92c38511835a60ac2b24cdd49507159a4bf6eb45da40fc274ad7a3a1b4afced539d16255dad5743695f9d2a73a2c4abb5aaf0f653483e9b49b659973d5806fd483f74e516255dad561fba8d8ae9c720790f12388d42255f48344b0f06ae473756d9c579b9110a36aa59bcccd3f300da4d862b61a5fba244ad68c3f74b0c56692fd9328ad2b5a3c3de66f101bf581f548a052d556b851183854fa55afd487802e14460f0f70a8753d6910af1a00b8542c187eeeb625b (by decide +kernel)))
    (s 174 (s 180 (k 4 6 0x7c80d9181f84ea22ab5a (by decide +kernel))
    (s 0 (s 36 (k 7 12 0x7646be4dbb2a4dd274c7285434bb503cb31b0f225f57d9c5a29a863914cb923da17e45364b15a39baba8d82ea40737db7aefbaf4ebd964b12b0d828130a9dd254b36815091c174a758a4946b41d8efb38b45350d7229f5c91ed0b55d228df67cbc64bb503cb30975799b (by decide +kernel))
    (k 8 12 0x726441f61b95854ec12a483cc9d629e0a197eb46d93a690d11ee96960ba5a9da03ab2dc65e901d25320edd775b756009614b2382f55c106153b01a64fab0dd29d72a491276a350341d8ef92a48b2347ef827acd4830a9dda6c374a75f646ac4841e66c942b121e2c32a7cd564a14c95221e2c3c632a59568a8aaec7789d01f8d56b40aa20f3a40a5dd6f15a3a349052ed6a7103192abccdad3 (by decide +kernel)))
    (k 8 12 0x188d7fa8128a96458a5042a58d6236eb14a902d091c1fca2ab5a954ec1207a16cb4b237af14502f01a64fd4a5a0d94c875ad3471c18b0e0b35d041854ee95c60fab0dd29d6e932a0ab220683e4c883c06d86f95854ee94eb44aa530341d46ed592e3c5b2383c53d481aa7761a94eb25a0642441dd6d1e4a922c8e0b35d043161d4ef93f561ba53ad86cd5a44b2591a0f33625b (by decide +kernel))))
    (k 8 13 0x428e60f4221e803c324785b61b2b11c65e9463368a1225f03a61a2e20f40923465dab9049a0d93e7c285d2d0d97eb47697246642978d56aab5d96e96dc7e1add985a4a67b6b69d32513e869647b20e936bac0364a4703c56a7fa9b0daab909416238cbd28d53a91bec8cb4da036192d024996399024d061fbd5600b8cd2c106eac10426323dc2690a605fbd0b9aaa2ecb6294039c1dd66bf507bd203a4a787b (by decide +kernel))))))))
    (s 183 (k 7 12 0x948e07b274e03b1b6923816631504e8a1a2d965973e568bf790049b35a5543dc88b85818162305fbea6809f542806b59640ee39522d871983b9cd60e4334d1f464abb4ab21e35dac02b518a867c61901c29f166fd70a55b0a198d363832cd514cbac90e0683 (by decide +kernel))
    (s 127 (k 8 13 0x8512e0a1b50b73ba7ca4e859912c8703248deab038c8d34232dd69a7e8498d2860a878d2144982b9d083359938d04b21c0f1c6e3614c232e55d3e334a1fa3a1806c3234851274a60cbc7322588e50020c217038525302442e861fb95120a4964799b254ef45691a6b442396d1541130ab3abe00bc0b4d72356109b06ed368ba7253043f0691ae5990360d7e613b0cc660e6087692a21e30fda288310a602768a603f684c9497eb60aac0ab74c1fc1821896d1f02a342af0e324dbb3 (by decide +kernel))
    (k 7 12 0x4554c1c87a00fb3ee9c53a7626038ca20598cd7e994d9844232c405a9665ca63e575bf7d0f062395cbecb1267d0cc6bf76da3535bf62cb8c06c3657efb26154b62d842e0c18cc0dc6a3 (by decide +kernel))))))
    (s 90 (k 6 9 0x2d454b9ca160c1f03792d02270b0019a0e72a481f066b1ab1bad9fe08161bd649844101ad112663 (by decide +kernel))
    (s 180 (s 114 (k 6 9 0xa53a87ebb5ae305c1897fd6132c0189511a1355b14fadb56684460d97e9299b6d92c4cb45f367d67455b (by decide +kernel))
    (k 8 13 0x1caa2cff0a8626eb4782c14532d87aab463b4b033d9263c023a4e1d6a92758e70eb5f54a80eb12dd270eb5f54a80eb18da269355da5684bb4ad70d94a8eb84b92108da1d8d09a24f2b5f4259afd70c12e2c68ab4248ba33acab6c9b2ff1d12759ad56093a716336dd8ee93875a3a1ce1d6beb54eb12dd270eb5f47431b3514e0d6994eb44897004d8d12758c6ebb689a4d5674ebd7f0c336312426ab6cb111ad566a37f03258cdb6c1ba505abdc6cb4712d0758a41448c9e0df20344be1f5da782d775b (by decide +kernel)))
    (s 15 (s 78 (k 6 9 0x1150faa0362e8b05baa04afd7322440cb619ad1d16b05af418ed694c68300645b7f9723dd964c88f623 (by decide +kernel))
    (s 54 (k 8 14 0x7cf01c8e6cb7a58e785d6c9b2ff1c6b4512aac54cf720687638520208b0c9a9ac1629e141ba1b2ad6cba344901a08c537425dd6df68a7c36a12d60bd5b270a8089adf2ab6392c537425d46c124916daa966c3253f7202ed78582192419ae6c5d096c1bcced7085c296ca670a3221e932300304a011deeeffb747b9c8480617f56b77aa2179b0854ffa4a775b150a32214a8007088edf6e5b (by decide +kernel))
    (s 72 (k 7 13 0x11594eb476bc046cab5a2896c96561b2d87186706293ac17afacd01135b2ad6ab258244bb1da2b2e8ed7808d956b0489775b64cd493e787568a25b06ebb6c964b0c33833da759e56992c39ca160e13aec776a19c1ea9d6b575ba2dead084090b92a48968ab942e484aa36fdb (by decide +kernel))
    (k 8 13 0x1894aebec5af0b035c2882045dd2246ae8b3012baba2db28d52a09ac46f040c348866820e6bbdd88de08186914541cd76fb11a8186a12135dd6dcb6e989bb5d2e8cafd264610b149d64a37a0d56c3d6f9c495edd3b5d5ae72b15afcd242fb3d4f5dd6d1375a5392024ead8371b712a4c92fcc33a5ce48093aba8dee4b3f1b4e9f666f7e619d2c73b44049d594d7e3a7ab0ce96535f8e9eac33a5e7eca6bf1d3d58674bb7d94d7e3a7ab0ce977bb60dc6d24bf3d4bd1d30ce968893abbadd16df22941e5765eb4dba485be502e5f885bd546dfb631b (by decide +kernel)))))
    (s 210 (s 114 (k 7 12 0xf53200ca638702908fd685280d178e638702908ef76195a12d10d0ca68d2908eeb7ea640194c6095211e4ec12745971b0a8dcaa215b298c334006095211c35bf557a525e68b0ed294c4aeb7ab997188b4b821cac041e4ef33b5c2170a5d46cdb769d7c27c35bbb5c2ed2812982c3d515719e7408e94864a6483c9d9e568ea152ea3655b (by decide +kernel))
    (s 168 (k 7 13 0x5ebe927535c93e700976ab58a549846d361071a26c0960d956b449d62973b01c997c18e58b8cd4e5ad1275896e26edee973e56096571a16f4b9b51aec20c52758c6ebb6c93a84460ed44e5349b16631b8e368d049781b406418684e368110ebed51275cd6ab673a92d956b9cd9ee84b36da8d32f8760cb8973ec6e31cb170b56b8cad0900dd19d655b (by decide +kernel))
    (k 8 13 0x5e5459fdd503134582c134187aab46345ebc13a58d1108f95459fdd503137582e56830d93a0c6495528d8254acb6478f708ef77caa2cfeea8189c2d1e0b0da0761b27418c9251b1fb65b23c7b84781be55167f8589c1228a0361eaad18e13181484793b9504a0a0c8582858586d5ae15ef72d1ba489443b44901d8c06d53adeaec5d70e87d9a54034f03ad0c4b454f01bc345c0259108ec77694ae4704d06d0f7514d06dd6c707a7434782d7099bc6acfc347c984db9052d7235c311c648f4360846094189775b (by decide +kernel))))
    (s 24 (k 8 15 0x84af2e72b7a149169216e9800a85e24cbeac7224657a755d7828921696cb75d2780d6aa879163340270d50bb1d8ec77a872bcb9cade936e9217d9c0290265543aba8dbe4af2e72b14a97d242fb2f5f25b22452ceac3a897d5c4d5ce57d952efcd242d55eb15a51b4bab06ddd6d369d033a5b0dd222757b926f94624966fb337bf3d4a1fa5b2d957e4041e55051d5d8ec6bbb97e136ce819d2d166f1ad21275775ba2da29d0a50795d97ac130b9b08342fb24419d2c3224eaea36fdb (by decide +kernel))
    (s 72 (k 8 13 0x295c0a706b4a4293ad93352424393ae1d5b06cf2c00696620e344d812c1b2ad689b075d8ee940f7029c1a28843b852c7275b2ad6fb50fa0093ad1daf0118244b655ac1b66a87d07c812d60d19ae05ab2da51728aa4c8f77425bbadb24f360c9831cb0e13aed45225834512d075ad5d6cf2b4c9618292a0f0709d763ba2dae6c5d110648756fb5690f14cd7254912ec76fdb (by decide +kernel))
    (s 18 (k 8 15 0x36a88a93c06b11b6329a34a5ca36644f11a591ec72241a557a755605b6f97a4a6b965121aec596c83b75f258ee073556306a519a9cb58a488eba8d8e56bcf850b14d0e12391aec68d736bc0486bb165b6c916246b3db99d2c4b23dc274f494cf6dd775b858284531de4e5a329a35a447bb4ad596d2949fabacd2c4c23349a0de0eb2226fa0df5ea9d6ea416bb1dcaa1d828a531a355d223dda6cb69461a99eac5b774c1ba2d867b34345d2ba9ae9325a2804b3db4742eccd7254912ea36fdb066f4500960c962a85caa1e86cba304a936468342db1584cb23da5046e5b (by decide +kernel))
    (k 6 9 0x6d575f61e6916a90049418d77489249d06bba65b9481450eae8b623782061a5528fcd6e5b (by decide +kernel)))))))))))))))
    (s 183 (s 27 (s 120 (s 150 (k 5 7 0x570ee013228c940823acb1f21c10cb3a08050e48196c3 (by decide +kernel))
    (s 204 (s 138 (k 5 7 0x3360e1554097004cd746dea520ab95f3e898994c6c3 (by decide +kernel))
    (k 8 15 0xd9a1a27d96f4fba651ae96ab757163355581c8c1481164a147deb6993d7b2c04d96c483a618e5eb8d114821e38d8846b52cabf563a8951190aacab62ddb0fa24b36ea0cfd4a7e639c80b4512d56a888948a46435cf245b586db259b35500cc94a7e639c80b31b5425aad5114ac8c866db19b540916d61b6c966dd419fa94fcc739017c9a3897395aaa52218c6fb6e9f75608b94848f1aacf373955b0a5f034967c0ad4872354dd76fb36a37dd596d95173a9674f4e9428aac6452ac705c1d5684d5689fc273639520c582ab74f2786643ac1959ac171c091b73 (by decide +kernel)))
    (k 8 15 0x116a857c39516ea80fb9eeca9502655834750e781856a598e0cfd04a15b0f170c395064335b6ac5ad7291e46748990530db254c02b07794ee59a2ef2e7819294ffc9ca132cab750ac173c287265b0e972f15116592a0e12240190cab7c985a2e17103750adf274a22afd63689196c31e70a84c88e12e464632c89117ac06690aa1bab9d82283819b6cd41d1a2bd40f1c2579ab318665ba8566b2aa4cc844436e609abe8912242ad942bb563dc10cb214646a20ca86c342787b (by decide +kernel))))
    (s 84 (k 7 13 0xa517866700e74533d940614c31543c97734761c3b1796100ab32fc20dc681d8eca63d192ea586aac0c6191283a0c725bfa5c2f400c87ea8a6b826b29f9cef19e5c3021a8cd2593261c21dccfa004c842ed211aa0e0623 (by decide +kernel))
    (s 66 (k 7 11 0x4a85397606bb4e8074a41d70b92e14291318aa8f2e496b256083130b8613580e47eb0c1c868b80192a8c4b1499dce08530e96019fe106a9f3a8e87ea8f803c161c72ed1d8679db3c1940c7a35480d2271a7b3561ca813551ff99f032546e60c88623 (by decide +kernel))
    (s 57 (k 7 10 0x881fabf92238c0619d180f3b6780022198d53cb030da62cf2188c940f95cac1686492498e5ae0165c60361a29f77ee2a7de6b9571e224844771be7d032e068325c008e4440c86a90143468d9f42078d160056a3 (by decide +kernel))
    (s 138 (s 12 (k 6 11 0xd287d033de4336732416037396d03ea4c7a3f525700361a6d36e8ae39581a0c06aa72766ac34481354a07d0a5507031182892a68653f31de4a3 (by decide +kernel))
    (s 21 (s 150 (k 5 8 0x194ce01ce2ba33561ce63347016481b4211a2c1f5b7cb06d6f4a3 (by decide +kernel))
    (s 180 (k 8 12 0x330b13cb6602a0a2e13618bd4d1402a31c38156c3d53ee17037d81676990935e9c385a74bcedb771da0c89fad29896c134f8d46fb02cd976adb739a0d0fd694cab78a4de1db7d95eb65b1bed35fad299e6df225691260b45fa82c0ca8168b12d8e6884879b2dbe7b3188c02d166dbc448d9326b4d198674050221cb0532d94cea294064a2312db299d40025119b6db3c74e12e9510d33cdbcd4e6246b256123048b129c35a6e5b (by decide +kernel))
    (s 165 (k 7 13 0xca67c0c10288cb031a3bcb08023a5508345e584011b96c7251f61b4387cb9279a9c1aeac12810bc5a5184f3da51a86f364b1573e040858aa841e5956c7247f1c8828d8e7ab0530e7c0810b752292dd4c79649b95300a0edbf69e094c150296191a58c53c143d679b6c951f7023ae560ae7b0e954056eac1040c4b799b1573b0414a63470aa32511a33 (by decide +kernel))
    (s 210 (k 8 16 0x570301ca0d41af811da4a82b462ae7608232c0c68fd7c28c66fd41c08c04763b8dbd7c9587d16480b35510069ea833a5fa12cf6c9587c09d7cf1a60c0da0c0d2e884b36dbed92b0fe240b0cc90d306727e84b2ad8a5d22db2cd61f54c9016e9a21a7aa0ce96abe84b3cdea508cf61e8f3acbd58b6cb3587d53240596df3fd6059744a434c194b2bf589625bccd9a6c06d519288c534a55a2f928c944655b14a810ab74454455896fb2440a24c168b3cdfad16255ad34666ac142011eba3054087e80a0532cab609320a0c99c00871e83cda2e8b0f815a44b25738d3061b6c121971e8320a5a6e5b (by decide +kernel))
    (k 5 10 0xbb50f33c6406e715d1b0358083d531ff928fd26481f4225bca968190623 (by decide +kernel))))))
    (k 6 13 0x4542b39920f0396d0221e6373c640e63464a17983501b0d15cf010699649101335618668f6482062304e8f014a3 (by decide +kernel))))
    (s 180 (k 7 11 0xb5a744a32bd63560d702d1d2d364e0fa3a64e0a49d6b4d9383eb54eb12dd16d1354747b7868b631242689751155d26c66db11a35f5e9a1c33cad1e5010face84b6ca40c83340074a404684f92c4b475f46db35abd8969968be6cface8ab6e5b (by decide +kernel))
    (s 165 (k 6 8 0x6d5bd112c12810b352ae0a2874a634791d5480c4de9fc138fb84cb3762387d786646a03a58390f23a0e26f4ff2b9bb04e3ec46e5b (by decide +kernel))
    (s 114 (k 6 8 0x189124215a6b912262324d0c46f040c34c366b0cdd2a8401923c2d8862ba3d502e6b03202312dbed5a15a51b11bd5aa8d04bccc9649b (by decide +kernel))
    (s 186 (k 7 11 0x3db60d5686b852045dd14d4da4db7c8904baba2df2b80512c19aa96393ad956b45653ad1daf0118244b655ac1b639c3ea9d6b545b5a6c943d134379a239245ba12d36937d869d30ce96aa24eae8b649b8cc285e0f6e350f41ed52f9913f4b23de26832d0244bb2de25e824b494dd3d7dd625b (by decide +kernel))
    (k 8 13 0x189dc1c891a52e4ba591ed55e955605b6f97a4a6395ab8d8999385bb2d865eaeb5ca1fe4899ae48b265028756b4df6ad21e8911a268724c34f718e12c9376a243a55e1d24e88bc4d8fb22586d925ccd6393ae1d5ad3749b7aaebec0ad35c35ea5088bba0cdb06f92c75a05c1a29d75b4d72253bd143f503eac32234b5c98e28cfcc4b6aa4dae9869d30dba59074aaebab24db0d2cc497e619d2d9448ebab51a4df2ccc93aead69d6d6512756c99ad2c92fcc4b6c34b3125f9b2d2541a8a1d5866d83745b (by decide +kernel)))))))))))
    (s 15 (s 120 (s 150 (k 5 7 0x35d10a6b03519e70fc0e0475963e43821faa28072ef361f122521996c3 (by decide +kernel))
    (s 204 (s 66 (k 7 13 0x6cfad5012cb0599bed90c5ca98e5501821ae4181e5b298d89544945b2d548219b6e26f6536fa4a362db25db0d1dd84d14fa976c936ca6966ca30fecb21541160647b4c9afee953431adae466d558121ac96891d0934da64e4106c576ca4a64e478d4a12bd624c83b0723c2b4a37253435986c46b64c9c86cf0e1327a12679b (by decide +kernel))
    (s 90 (k 6 11 0x52d1429570b030a845600052c8669858185511290db31b4081855c00ab54060860db1489551d22a5a132dd9658f49a2dd255c2c0c28550129852c8631b (by decide +kernel))
    (s 78 (k 6 10 0x2e6e86992a2ab35b1829022cd365b4fba65121ad92a2ab75716305204596ed737434eb55d8a491631b (by decide +kernel))
    (k 8 13 0x651c892887365bd2eeaf2547921f01ae96ab84fba871634573ba511ae0723e489c811617db0f924b368b740cc94a7e639c80b4512d13544b2321d0dec913f3b55e70b7545e2558290aacc364bc9e48b6ec36d92cdeaa8400cd1300a7e4a63b7202fb225f25695642964336df66d6cb6f9527a66b024760d2408b0521558c6fb6e9f75608910291e3559e6ebb74a892ac28c6b134ff23103f511ebe3a2e9556061454ca3424a2cc370b47cab0d54ab750af736a9cfd20c1ae0631bc61345c36ca736c8933cd8f3 (by decide +kernel)))))
    (s 195 (s 60 (k 7 13 0xc40fc54b3a5af5c194d12ba221208de064125163cfb6e9f756b632265aac9646c9b2da7dd582265aaf94848f4b76a64904bc3120f3b591c048e9a24e6e4cdb6ca94392281b9426424dd2f59244945b73 (by decide +kernel))
    (s 36 (k 7 11 0x3cad483a752261b642b070b4798d73c0d5688ab2c9930fb344158f3cdb6d81bad02e3502a208b356082066db11a5188f51d3345d5a2a07d3925a8d2ac037a2a73f2db9b65d255b08581851a7c4821bb3 (by decide +kernel))
    (k 8 16 0x52a6d853dd90f181853a4ab34dd78a2c941bba52bb292c4cd0d6e91aa2db9b64d60789572ac3a4c80ac79fa909bebfeb34c8fde68f9eab05acd2c28e01c62a8b942322e14028e95d5c74a83819b6e97102cf2a5ad6a9d6d90ac1aabe5e9b29d596ea9d6c64b23221516d61fc4966dd5003374a1017c912e54c2021e96df2f5ed6cb68d56eae2c74922e736cb601355a3233ab4d9b6e168f31ae781aad115614590a32618f3249928f602a55c2c0c2a1304a846452c86ecd9669e893a459be2b5bb4647e66a9ced6686849c15539b9301bd7e95d0d164cac74922e7366ab4cb83a49d769b42631b (by decide +kernel))))
    (k 6 10 0x10b8aa84ce221f1d1719318b8119568aa1cf030a2c8506d03b9c8af29c81996c3c5c0a9930c93010643 (by decide +kernel)))))
    (s 66 (k 8 13 0xc9765e60b8f4333ea4f9673241e0373b2d9f793e00ccfa3859581da518bb5c4160401c65dbda6ef3065ad53a33190e54cf2b00861489f0533467b8c06c3954cf8d14bc06a933e8e6a634084019e8cc78d072ff033c5690e06832525066e707460cad3cf8d20643a4900aff29503c6a39da59166eb728e84bf45d3b9782073b2c91346659e490d1746638541d2d1f063fd0ef379646ffca73819119623 (by decide +kernel))
    (s 57 (k 8 13 0x6a92911c607b1b892215416e7474780c7a9839823816c99a716bf2c8ffc0f818ad9e4344aac1fc64344298bbe94fe0f81ecd72dc79588c160e079657691e06a34cbcae5687eab78ff48e15031573cc9c6036198d7ef9b654f9cd60c853200e315739ad614bf2210ff343c8cb81a0c16c1c9406e706868d3279ae9dbbd01d76a091b4b8f36550321a36787045658f463881f8ff2c20056a3 (by decide +kernel))
    (s 138 (s 12 (s 24 (k 6 9 0x2933d2406e734f06188db3caf0d074a0731a33da0902f010b359581a0f54c7391965623cc8d57ef5f0bce14e7aa15e006a3 (by decide +kernel))
    (k 8 15 0x2244874a23da0a74c6bbaf5b3c2956897023855ee0146ecf06e224a4ce82346babec936ecc9c4949aaa9fc04a8bab3a61ecd7432b0f66d96a4c6239cbd28d59e0dc1b4425d59d1368d7c73293bada26cfc146a8011d289763b5a7996a5de9b5a84db44b571a5de9c55e2dd24481b527d9926ca730db979106beac16b9c1d18512911962a21cb3a649b44b8d26d897a2c1ba942526358e55343f26ca1e4b3a7536890ef485758325a06feacc368a67a480dcfa3d4d6000d87a94571a2e51168b03119a83256068394947cc72f7da4e7a80d466db (by decide +kernel)))
    (s 21 (k 8 15 0x9732d911946d56884fd5a2448a93a775435495ffa8eb87254f77258ae1c15c7a2a6d14041a17aa6760a09507e5c6d325833d260f01b9f5267d1fa9280d86035fbd2b8cb69806701060e9c2917c6a38529ffa4c766b15aa9872f52479962324db299c039c57460b0e5503e6a85e508de6e566d00f5a8d668a9f302307e8be9840419e6d94cf4901b9cd3c187535396795e1a0e94c68c942bc7a80d4739ebf5703842dd5c40418a94fdca94cbcac4631bd4d0338073e8f52501b0f52e0891606233506404192f9c29466db (by decide +kernel))
    (s 48 (k 7 11 0x5516f264b063a480dc62ba3150a00c33506307e887267c0d07a971afcf522afccc72d76bd6059cadc61902ec0d72b22ce6f9ca7f0a655bb728188c9629ce8ba345f18363419b5856a3 (by decide +kernel))
    (k 8 14 0x1573e80586cb61062b64238551d26c429570a0146205254214306c530a55885199ba4950ae8c428566ecc11498dcfa255860b583e9c808335d015e147e9d3e88977a728c7642312db299dcec195062ba38500a35daaca9c03408d698a82ca63718ae8c940ec3d4c299206f55c216234da2ac1ffaa260e3064ac0d066ba02b73e3519e6c1a498dcfa3d49406c3d4a2b8f5245a2c0c46d97383256068335d04be30a519b6e930781d94c6e7042987536cf2bc341a298d19edbca164a831532cac472973a2e8f5303c76bdc20ad4631b (by decide +kernel)))))
    (s 48 (s 114 (k 6 8 0x173b02533d068a6347ea0b8d47ea655936fd41925dc0c864b44b5d2a720942cf7619a100c90623 (by decide +kernel))
    (s 54 (k 7 12 0x114be00ffc0f4585e4c65fbd533b025339908f2b45ae761c7339af8e97478ad73023a18e7ef24c09191c16e8c540b8a46f82c438cd6030c0699453ef35d2d200cd723561c6b91a46470341bcd83d1606d68b0106f4a3 (by decide +kernel))
    (s 150 (k 6 9 0x1499e920373e87499733de69f7a5cf0580c865903e80a076f40d944361daf75409c0208792810050b240da2e43798449979588d5503e4b9592ed6f4a3 (by decide +kernel))
    (s 162 (k 7 12 0xd505864a8301ab4796045c011dab1e4aa7c8d859f4d9f58aad643f563e051d2caf841a256b46c99bf40aa162443c6bf41c126ced245aa682d623a5c0a3b1dbaca8530d00e496474ab590ed2b5a334d10560eeb74a8341660e238551e36089568b25126434674a0b6020c126de02aad7aa4588c97950004ac936590d938146c1b (by decide +kernel))
    (s 174 (k 8 12 0x350429878896120c131a3860f4a6431ea80c870bd28e7281909b30106aa60cb2b11a2c1e8a85ae1500cd32308cf900c872384180435025fe58364818f4739252085acd8081b55308932f2b254188eeb7791cd96f4fb489f75b27e99225a90d6e912aae19be55c76a2c41039198d70a2c70b503f6b95f2a167445e66c5389eadb3a58648b74dd789c66b42d4a16283118d6c1b (by decide +kernel))
    (k 7 11 0xf965b0eb05bd286caa29486b5c3e0669918124064391c31340f00864b414625fe58364c7a395b0d97ca8e7ab5540dc178ed779a18721a1c2172b010623656582d95e9d1d1a5e1ad70c3e3a9a6460490190e460a1c940e433520a312ff2c194c7a39cde601042ea6c040daa9832caef2c2020c4625b (by decide +kernel)))))))
    (s 36 (k 8 14 0xfb5690fecd0c069108c53258274f3dc6384b05beff5ec34533d314b9e8368885af3325acd31c25a1364891d3d71cd96e94828aadd5c58d9324459b6efbbd7bd283492cd12c1482d745bb489cf243049932a55b1bb3c4a132e8d134345a347411a2dd0967b68e7b446cab5c93aad09684de6bf06bef35f84db553a61b59285e962346849d5d16df6ae4a37d4cab5be64bf1afc5a12cdb7eb672aa4a8c5468464b75496165b3dc4376775b0540c0174769603bfaa21cad33c010bdd8612a80dc6e5b (by decide +kernel))
    (s 24 (k 8 13 0xec94d1ac889287f4a17a5aaf571b5f819d2d57aba2d82c5e0928161a298e574fea1a2211a137cbd7b2cea22ab4573d8d56688b36d94d0e0de9b6ebb01922c93e40a85e96d91a054ad564beaf06946249d0b37d99bdf982a1696d974a572435d5d16c162eeb05fa803261a2e85a31ba6574b1a2211a137cbd755e3d96d144aab754571d8c5274459b6ec76f95c95ed73958ad0eefcd242c52f5ba52fa292846beac32cab5be7868c112d96c50d4698ec7ed96d57a8f767b48f623427834a314d2cd925f9b0d13e96b91a1275745b4782dfa1950b14f0a1e64808cf6e958ba12cdb775b (by decide +kernel))
    (k 7 12 0x1f2f5c73c2cb6f922cd44ea2ab31aa08855c763a4d5f6932296748af5e9683609082d5539a3b1b0d9a5ae1a64fba8b6c8ad625dd6c3371da4f00bdecd23c2dbb0d8319469c3a140802d330c0f120321fe4948f625d8ec550febc3323501fa4e9991acc8466a800f0c0c86e5b (by decide +kernel)))))))))
    (s 119 (k 7 12 0x454543c130870b81a29804369cec2e060cdce1b72764f52b062ed40e0f385c25030e06bb62697e6182d80e30190d10654d01d0d198dfcd1d28ab60c9921d658f4602d39ce381f8c96d258bcc99119d64830c2b (by decide +kernel))
    (s 127 (k 7 13 0x9994817d3ea90d29106688929690a3deb42cc66366f43c425fe3c9a5ff33d91974a0b747848403052483015c6c1b15c5a232acb698b5e81047f59259699ea9bcc91fdc6c3a19ad061ce058adcf87d13cb7e3935f8e5860cc2d4688cb7a1c72ef023da8d39c3fba19962ac297e5ba869afc1807b0c2c7fa079842c8703 (by decide +kernel))
    (s 131 (k 7 9 0x991ffa64bf6bb4416f4c6888d221199795d6dbda67deec548f030dba0f99642b56c690deb46185ac534ff30e7b2d2bd9ff0da5bbe5b85996e301ea9cfe52e731e2d13e0e76a8dcac54bf61bd338823d99743 (by decide +kernel))
    (s 115 (k 7 11 0xb2b34821e95ecd35ce5032cb64b24bb43f0e9581301b8b48b3cd8eccfe5218ac1eaa6742e322cc9b4fb72dc659d1e56bb70fd0597180c2fb7929f96e227e93239cc4f21fd94d04ad3ace032cc11ee866b6939fe5fa3d4a169c0ac6e8023190ecb (by decide +kernel))
    (k 8 15 0x1fe8a686193203e818ea694fe00720fa38672f25d24aee543e3cad60d6395bbcaa9697ee3d8a1c174f8b3c7a3d250b02663f4ea4cb460ad9f539a2956c1ac72b87ad606f1b3241e8a193218c0980dc6e367341ebb5898772db43b4e5e8ac5cf9ca6cf420004cc7a30cecd56590647f785f9ed7cee471a4453cc9ea47092dd848505f5c0ef20b626e540eb295b25c11382c064a0b407e903d3ef54c908098379b2e2bd5a7fb2697fa0098b354864bf71976f4942feb02cc643 (by decide +kernel))))))))
    (s 27 (s 195 (s 120 (k 7 12 0xbcd1cc16d820398d182e3e58cbde07c9dc00cc10f134b8c08a9819a90c466ba095ebc76be0c815a8c147ce61eba02a658e4c19ee032658381a0dd347d39290c540ee592857f903e57edb8ca9f92a1996c3 (by decide +kernel))
    (s 84 (k 7 10 0x574f197efe803b8c573227e2e26b920190d1308bde89968a6301b0c151a47f1bde658b4cf63d0dcbb4733e95984381a0c1d382398190c291619ae4bc6a3c48eeac346558684ed4c52997b5acd80410b950cc0d0623 (by decide +kernel))
    (s 66 (s 138 (k 6 10 0x864e2ae76080d7c28e86ea824b8540968aa901aa4c7a325748954e40dcaed66b010623 (by decide +kernel))
    (s 156 (k 6 10 0xd41618aa85ae6f1501e5d5a3049d2d4966a80af07c58cd546598607c3a1a8dc175404b79b53f153275a7388f120960e8b7b48a65010623 (by decide +kernel))
    (k 8 15 0x14a0b835afac7e9d7068a01430ce76a9200931a06ed28ad795da5035a74f84204909e5586c574ec9fa2182e3155bd8753bccd0b3e044cb44c7059ae860758367d4924064350f58ad1f4e439409e3157efb835b0332d060a84045d103873452b754103460f4028c68511c06c345d08ad663a504d4e40d82509ed52c04188e97639110b13cb7cb8624371bb2e142a8bf56670aa2111b170c1c002db18bd615b2737147eb31964335e3d1d956b06cb4620c793b (by decide +kernel))))
    (s 57 (s 138 (k 5 8 0x4c0ae0dc224c7388023d5f014a36cc0a9b017992fd683f53205c6c3 (by decide +kernel))
    (s 156 (k 8 15 0x10a1e1b6496ba543a8a1a2a04b10d9ca0ad194dec8d136e15143ab20efed2fffa4d765789b65983308d69cd2ead69c6d61a74f7253f3dc359f84db64946d2f524a835019a1f5631b055169d192a0fd706c913ceb830c4b635d79a4db553a6c374b85450eac93745b3503a26324b841828be351e9f65486234c80a0c342619e3be6cb696cb75c30f0c6ba57155be48bc4892132a0a1d8cdb6237820615a358ad89a51b4da4db9ad1415cb44cb442b427cb95429406a116bf289571866068336d98dca3581854a7ef70432523b90530c4b6c90c88a051bea11a3412e48936e5b (by decide +kernel))
    (s 192 (k 8 14 0x226a57a8752480c8705ea82e36153beda6c1cfd761ba53ae94d6068316eaa915d136c9235b3c98a2eaca6d10d7db375a24df22e94545f6695105d822696b96a12a73eacf376ab469212384eb34e0df3c186b4f530c0c28f2b4aa45f58ef4492321b660ea0898625b6498ffb2fcc194a820688822d95494649ba2df2e55288a1f25696ba9182490c070951a2e142e46a440d066db75d5507cf4fa273dde53a8570ac7fd38754190d3203334361a13 (by decide +kernel))
    (s 162 (k 5 7 0x15d39046008d400d512b034182e78526466c0c86c3 (by decide +kernel))
    (s 114 (k 7 14 0x3d4f86b55c255e24364d530e724a8305054ee32831f64a27b25a063b31b95002a121a2018625b3dbe5250a16cb4324d866d3059d12a0de8f37c9fa2a0a84860b0d09b9359a09f3ca3543c0c2a121a2808606c3ccd8a9aa8d111be5e986acf5209f335818502430501018775b (by decide +kernel))
    (k 7 12 0x1ea7c05aacd6982ae121c2dabce9864bc7b530558814f0519240e8086e4f926a74558532486c9aa3a61da414c15614ea80860b0dc9a1334d11f7ca860614ea02d2832182806cc0d860a07d2d0cd45586039ca8cd542ac881a0cdb66b57acdcafaf55015615695a21a2018684eeb66a0730046b81476348f0047193a7a61ab3 (by decide +kernel)))))))
    (k 7 12 0x71b07fa58981c339798f4e09871fa983501b0e96168b753903e842345127bf2946b35f90afdb9581a8158bc94e992d0dc6835481cc69e3207718a9a80d868ae70c9940d066936ee34fe89026c218188cd7422f8c294619b (by decide +kernel))))))
    (s 120 (s 204 (s 192 (k 8 14 0x3b6e9f74456066c8e9322ab45a74b4291a52e9355ad355e03b6aa46190a0ee0319ad4b54dda9d5a8df85b5553ceacb6456b63bcdaaf391daf03248aacdb6b9baaab0456b235cd55d58224646b4ed784854dbf6ed6ea1bab5e1d58d3d3054fd3c6aeacb76b63a4916c953fb2c7e1992ab426c9854b3a55c2dde4f8a7d96e9245de54fb1d290c4fca8501391d477824d91992ab2ad8a7839735c094e970557db78eb5f6de3990eb39b6302091b73 (by decide +kernel))
    (s 174 (k 6 10 0x10a5573785d76a756a35dd596e153d95496b3a7a7794ef6afdb870291566b54f5e72304991822d5696477952ec60b1d41288e96410eab (by decide +kernel))
    (s 165 (k 7 14 0x74dde5963b81ac96462b6309a45f26458ba7491679bec9a8d7e364761122d6988d9a356035f005012354d82a0144c65fba5a18ab0cad1a2227ea8921a56b9aaa51ac769163b4048e066db860e7deb365fa4bd3027aa14c365b2fb25e9914821ba556c29663580124655825161d5655b6c851aa02ad92e0860b9e14c342639aaedb55c315b18af83ac124a8391b73 (by decide +kernel))
    (s 168 (k 8 14 0x726c3ed92cdba833c44805929f7615425aad511432321dab13af960b45ea98d1388d64374dde6a35d8229031becc8b04479b11b35c111ad536acd737555608ad647d9aab0456b233cdae6eaaac115ac8c636fdb5cd15932992c36d9bbfd862cd8ae9dc280670a0ae581629aa12f1a9ff2d9ed986421956fb36a35d97df2a4f4ed6c689174bb7f004a9755a1304a57da3a5a659155b73 (by decide +kernel))
    (k 7 14 0x3416be97242f586db259b75066635855097eba00b55aa25919110f1bfc47c4edfe6188db53aa2f1522acf9f6da57a604df361ba55042ab2adb2549ebdad8c8ad646ea42ab7edda8d5d597e153ce9e983e0cac689160b1d410aad09b29d597df2f4df245d2a82155beddab18a702091b73 (by decide +kernel))))))
    (k 8 13 0x214dbbacaf81521a0d4b8646eb6ac5e85aceb934bf83e80a4500e5d6568cb61aa516d3e81e1f8d8dad68b6a96e315854add60663428b215dea06c28783d5700982192810808d9381c28e1340d4cb3581a0c1646a0cd406679025acd0018568ba361d8ecf28c8ce9168960ef2e3bbe967ec302258158d21b0cd45487a935a19aad7206006c3a1abc0208c97cea3b1de24750f9d1ba811c65912c186d62a2312a4361d46c131a715219aa8f1c0e04659d01441874bbc48ec9d1ea8510a1a2440cb61b288f183a2dab3 (by decide +kernel)))
    (s 84 (s 150 (k 6 7 0x1515c1de5c6098219a99f524384991801b0c94f3a009bad82da61aa4862384d0f5a5a2fed10e06a3 (by decide +kernel))
    (s 45 (k 6 9 0x2933b9f40267219ed4509a108cf24af78a76b8271a8df32a84de9160b94910776ea00af68e56c384d0a532e543690e0683 (by decide +kernel))
    (s 165 (s 204 (k 7 12 0x31ea14e578bd78a0d94eba1b97e3c1eb450bc506ca75956d96c32d566a814b653ad09ce6d72b657ad0b1419d5a9d666c68b0e1a13659cd8ce85381048db9d46ed227bca9e2c412721daa2a5232ad56cbef48647c3e4e2a5d8ebb74b0a8365d1f8dafc23b50cfd6b44364a8e8b74ba25506a094010ef2411b6fb8fac46e5b (by decide +kernel))
    (k 8 13 0x43b8244d28c68138e40c6cac3bc906023c7ab68554ac6568a174af59278e2560964683d54075dab1e5474491a58cd241870d098e4eb336304a173a41c39591b7305510c9c86f92ae1f16316ea1c733484c92f5a285f0cab751b3561a25506a2f223f5320043d525719a6020cd6410f9274c3a8deaa87500e33c88e97e8864aa98065a0e7374ba14109541bf6c1544aa0d1707a192c99190e8b6e5b (by decide +kernel)))
    (s 210 (s 114 (k 7 11 0x335b99814cba3d510e3a5d0a0121caa0dfb60b717f099e0b83adda2ccd17472b6a8206e3c48e15d76c120cc5f82e1eb768b330a0da0a1621c7ea0b43d1dd6d1cdc87826b768b330a6511a325460216237ab259adc751b (by decide +kernel))
    (k 8 16 0xd56119d12106578aa2e0e5507c384c58e33e5a0550b218e7442d0d46d953e978688977dd43f69048c474a0413eab04055a84492646244364a90dec9d2c1323e19e49894b19657825eac34563f1ec095d6c9b2d866868bfdea86769008cf77693ab094eeb6cac7854192811808d402a110d161f5a3a2dda54fb491624756a39daec68a20a3f34b54a25f0e7366b594195f0a1f63a59541f0e1004347c28dfb763b34da8931675aa2563a59bcb32592d012c12b5f0d1acfd2d8d1706a52b42020e4751b (by decide +kernel)))
    (s 114 (k 7 12 0x2542a960e432551d6682100c32b543418e9601011d2e8a5118243504a6483a5a511d2e8c121c25464a6483ccdd2e850090e5506fdbd4ed029842d95eb04eb253241ce6ec778b6bff04c9f2f40a8042e95050e540bc060404775b51a59f249d361afcc153bcd7574a9c3dc15e981e9745b (by decide +kernel))
    (s 204 (s 162 (k 5 9 0xf5639a6c19fe1068bc7d1d666ff24221826dbe09afdd2ad62364b0c0a3 (by decide +kernel))
    (k 8 17 0x62a457d851594221aadaa84c8f866ba185ac9d0657de64e231ca928d12a7d5095aa09190d9237d967a227bb4a47c311a34b1d76c33897a506a1d2f1d6b65b042460917308ac3d1ba9012d93c71204a091a2a588eeb76b23ab2a0fb4b9f01042f1e0f58a6420cd3c0eb355291d59507dab9f02178f07aed50629e075b272f5cb9f02178f07aed2a483653ac1b6eb432baa0fb542f14dbc37aed6420d94eb12ddd6f3257a8c4888799b1f674b86fdbccf278689aafad15142c429684f5369caa9dca9882dead2833a6e781b (by decide +kernel)))
    (s 177 (k 8 13 0xb53a12ec8d70e121637cc81255e1b2c8b18e4e8a68d70c06ed70b1ce6db9d28124e2785c6c8cab4492646244350b36e99237d96df2f4cd889ee7e22e9723e1dad1ca731a3ad028dd8ebb6337d44b9561d2f1ec095d7ab46fc4062565b0cc3438215d1dfef567280467bbb49d584a775b6563c2a0e14068c9408c0467b477a626b4221b25494745b61a34454e76b3595f0b63a53392407c384010f33c14946fdb (by decide +kernel))
    (k 7 11 0x1122475d9c2ebd06be1aad9212b1866cf0a80ab15e18260876bc1468b011e06e9514c906a09224844345808e8b7aac233a2420cafa503f8a571a0c7c384c58e33a3c8550b21ea8942d0d46aa14251bd4b12a5e1ce501efd1b2dc8c4775b (by decide +kernel)))))))))
    (s 66 (s 165 (k 8 15 0x495be48131a31284fbe5051ab0e868b011aaa5745af5993a82c3b19a9d2d18d15460dd2f50b43804a65a0ea3689a2abd9225f0653ae1919e4818b1aad13f858d49ac16f555c25048e1692633af03629daa5aad89956b9ca0918aa03aea36393ae4a365be1c32344c58dc9926bfe9b668f9d2441081a2208b04a8c548eb5d16f3368ba7860e430572d10ac950f888ccb72db0d5a4db35ca8979992cb295d5966840a7f8ad96f0896cb40d9d0a4842a8deba571ab208795a2b821e094cb41a33 (by decide +kernel))
    (s 201 (s 132 (k 7 13 0x79a3493fa9d507971b5a9179f18a6b01b2287ab598148f8cb2a9a1e8e8b649f293ba8974232c0c68c73204775bd482d4ef92256244168bd6758a0df3a75a90ea25bcd11dd6e1b2a266311844d89043a8d8ae9d0281c88c92208745b2ddbcda9fbcd82deb141d24eb6c89790d932759b3e8869d46e16e305bd203abade644881f64e568bd674828b679b (by decide +kernel))
    (s 96 (k 7 14 0x1638a54621f360c7ab5bfbbc8d7ed062a2a2dbacf9d311ae36a537aa49938b1f645be29bafdca065269b57281b26dce4c9e346939906d7234818b3751b74d5e748896036ab878912b1ce6e1acfba4e9c3c79035bd62dbab1c6d4a775b11a8185b0a6ebd7241b55d254d1d0364dbc5a35a459bfca670651ba2d806c54cb042d40de50a994162a75e252a89078bd679b (by decide +kernel))
    (k 8 14 0x2664f0e17a0f2239bc17ab31a7492dd50796690a80c286634e9278e4468eae1c3f41e44735baa0f2cd6e9fe5640ac5d6d31d0c0374ba16a44deebe5c27dce925838c0c4b8640af0e872a61008cb77cab5832b15ac081b04e5586f17153b9544c7058a4d4c6759ab2486f5a235e020cf36499223c399282c72b5e5826346f352981018949962335ba7f94365ba8862d94c743cda3982e1f2c131a3d560a295074315c18a0c47a5b4542df8b64624caa2871960634689eeea2bc818465bbb4e0ca04a06e8be2b53b448f5d2520b14983ad150f5a3e15265a0cf3775b (by decide +kernel))))
    (s 156 (k 8 14 0x3ac1e6f3dbe5a3d5c25a92e46e0ba12dd454fbe54041cab861d0e54c6082da16e99c690374a0480831182eb035a92f572d1dcd2ab0c9e1d0d17009639eda6ce188c53c28e8ad68897196063470e0b2f9ee4a08eeb7c963b814e0d95e94712d075b2ad751bd5b2accc29c23a395adfca90666148e8c15c75db3c9d2d546c730d0cd4468e8eeb6e5bd2d820b6062aa16b64f97a3556a4b91b75804b7531b01066a6932d874325c1aa63a532c9506230fd830b97e068a8f25aeb2b525d2c2a0d92e3a18ae8f5482050259ed953084d0312a0c465bb (by decide +kernel))
    (s 192 (s 210 (k 7 11 0x1f387e205be58a460c06f09155b2c85af93f5ab95f244ac4882c56c54ef123a8b0f59ab0a5d19d6f990e5f568165b6bf7d64b8341dd6ed3ab958282a06f2aa762a15059248ef59d1ad71a087841a33 (by decide +kernel))
    (s 0 (k 7 11 0x12648131a3123c98a19ab1c808f13ac3ed6b1dc557c963e13ae4016d966316a98f0709a0fa065aea365b7cf552cfe933305516941d970a228bb482c8cc8c5c240f090ae128206636b319643455a6511b0dd198f336fb5e9478482812f9701d7d68cd4ce6545d82c1a011aa61280f7765a470940ffe54835ad775b (by decide +kernel))
    (k 8 15 0x3ac875c2e6f75c6e80625e6d848416d9d1c962a81479771db3e9599b11aa031d0ef3538127370191839dca9840dd16e0895062386d371fb2c168b0443337510c5cac30321b259687ab4460e8cc65bbb482e0ed39582503609facab0d8ad4ecd7ea44162a75a648ea1ebd521e15265a0e54c5805c1e3539036c9fa35a9dd86cac56c4162a758a5324350f598d70a2020f3378e1e799183a1b04f555c260eb655aea372a6017070b5037436a76562b620b153af12954483c5eb60dbcda9fcaf520682deb141d24eb46679b (by decide +kernel))))
    (s 60 (k 6 12 0x2932b498c17072a60170799b95300b8360dd2d9f54c6293531d4ed037695aa9dab61bcac1264898e0b85b3983ad52944b458d1060b5d3458d1eb (by decide +kernel))
    (s 45 (k 5 8 0xb3e9177582d2a181a2a2030a3261b26868319ed15426818950623 (by decide +kernel))
    (k 8 14 0x1292f56272519d27ecf564784b864e255ff1582c105b03c2e14c84735b24ea5587824b1540a3cb353ef9415cb03957261d0c941241f23c258e494c847d5da6ff1ee7cc816dd17d28c34b30d74b49b3f72ccf5cd74b59f8c9f33a496ea83cb24bcd9a666c459f848d34b05f2e1b2e110e0c74300da3a0964737baf96eb07e892c83b27c17425d281084011ae59bc36582b170b831d0c144baf7541e58289489aed6be4f99d24bf5802ac3a1d46e185a9c261abd66c54e98a8e5063586d23a87af1b1da44f3ab094eeb609adf964c88333442b24890871a2e8dcb7a5b (by decide +kernel))))))))
    (s 57 (s 192 (s 96 (k 7 13 0x79b53f42c5ebe4a94882c06a514907493ae368b7c268d6f4a96c4d1ad8fe7e136f13b0139d5d16d1375a5d4fdbc46bed9eaf12a94f8c6b8583ce88bc6eb16e8ff5f84db89a639a835b950af1d5d16c3360a0a14227740882af002f8d94450d09f2e502d0d150807098251e6dc6ef68b7fb419b6dd3d7e93e48b74dd64923eebab4a8b679b (by decide +kernel))
    (s 204 (s 60 (k 6 9 0x89b0294a7b3568c7023ddad52d596ed2c2eb5cd55d0282474b079d1171930c2c75db65d3c73c3abba24832048e9245be6aac745b (by decide +kernel))
    (s 15 (k 7 14 0x7a8a90d841f69b0deab8a9dd29d68c041fac01af8fe8583dcac14ef572b64894d3f3a2df24688ac2e4a3e3989711ee96ebe4e6d52d6acb7086d4221a8d17fbbad8a8102c3a1b04f4a3c53ba0dfb7cb940b4344c00d44ad0c6068336d82dfe3df8280f9e542803221ba8560c8da065b0d099ae04ae3b6467589064755ba41323e0b582a8c506a5ad3 (by decide +kernel))
    (s 0 (k 8 16 0x9b48e2a472a618d57058cdfaa9dda6c374a75aad89083c1bd45922146f5237966c7334fce8b67b4e9a56985b41b5e326e377fb15a2d2baf938a974ab5d96df6a9193e929dd6c54094766c4841f668986fdbc4e96913e2f14bfc8520f7a3aaae36877c6b10614c4952e39bc6af654252d684b775b20eb2d2bc4db2cd5b74baba2de3608aeb4846f56fdb5a6c36822602165374bcbc64b4500a3ab16e8d679a4dbc49463a60ba5ea8851d5d16d121b6eb45d2cd5828eadfb649b051506a35240c6888e5405061a13 (by decide +kernel))
    (k 7 12 0x2948e6a0aa5c16336c37cb53ba53afb362420df2695ad152e32f47555ad34519e91e42d73e5e2752594d520dfa451b4500a3ab24d98d4db034441168ad6c951a6db54e74589574b55ad325c49168ad6a093745be5caa5a186406a116020cdb7c905faf5255855a569c10c161a13 (by decide +kernel)))))
    (s 186 (s 60 (k 6 10 0x1ae8e780907345e96e9eae327445b2fd5d61986868c17a366ad18e047be491584a7aa6710c2d50765b04ad7d30bac4b70a9eb48a234016eb430745b (by decide +kernel))
    (s 15 (k 7 11 0x3aade0896098d1c2c2874a23f5d4b00a2670c57eb945fb64fa89745d290ca750af4625b84d6ab45c1ea9288e80168a8750214b15a39894f7206da8b5ad30503f2816874a03a1b04a395a18c0d066db (by decide +kernel))
    (k 8 13 0xa812223a2ed86825182e87a55b61b823a61aa99f00488304e27405c64eaab65349042d4b79ab5a2d6d1cc47b4a5ad2ad765b5cdd625b20eb2d2bc4db2ccb9eae8b6b920f8a615ba439b74a061adbf6d69bcd26ff6549e24a31d384f9e85434b34a81064eade6937dd2518e9e92a893aba2deac9faa25b2747970a176a34a1bf6c936190cad60896098d1c2c2876920c04684f1abe540b525ad593f544b87cb850ba5414324da22a2144166bf561bd57153ba53ae5684041896f9728168649ea01a874ea4cba101066db87efc039115586680852c734340802ed3c16b427a5b (by decide +kernel))))
    (s 168 (s 78 (k 6 10 0x2ad05eacd2402a6b7cc97cb804b655ad56f502cd76a7525f25140bc025fed40d4b41b5ac3f74ae117070b03ac154b7da8196b00dbe4af64b821850cd200187a5b (by decide +kernel))
    (s 54 (k 6 10 0x11becf7f2d86ea71ac174a75cad0c60683beef26c4882ec31ad4ee94eb46020f4b7cb940b4345ea4201a895a18c0d061fb (by decide +kernel))
    (s 126 (k 7 9 0x1d922d211bd58a813050e941d2edd37791697507ec5408161a824dd09107436a71d630592448498ac9883a5d8a8102c3a1af504a349a830fd896ca6c9f410973e584d4e7565364fccd0d0973e588deac03649b (by decide +kernel))
    (s 162 (k 7 11 0x136b2d2bc4db2ccb9c539f56135fba7288aad6abd2da6d4e516255dad561fb5c907d36936cb312539d5a2fdd39458956caa555e96e86a73d483f3a2c4abb5aac3f625b5cd1d9285f914d92ff6a73ab14ed1d928594dd2f2ca6c9609a055d5e96c937ea7cc56886f961e255dad5679b (by decide +kernel))
    (k 7 12 0x7a907cb0caa327555fac2c821be58655193aaac0364a15e9f12086f96195465e8eaab0fd9ac1f61b96a764a83a54075b271aae0fb0dcb53be5c0a483a49d601b64e355c1f61b96a774a75a301061fb12da229f43ca6e979789d4974b54547ceac67a29a8e6942ca6e979789d497fb539d5806c9366342b95496886f92adf2c38cbd1d55679b (by decide +kernel))))))
    (k 6 9 0x1f9752269509f7ca2063108a018663414f77954933803221ba8572b41861fbbfe9efe1507cf572b15002a6590dd42b9501418601b (by decide +kernel))))))
    (s 156 (s 165 (k 7 11 0x3a877752269509f7ca2063108a0186f92bc83a857c93a61aad554e7560d09adf325f66aac096f95acdb6035e9d78656acbef4d2d569b2aaeb22b5b1bf6ea37ea60c83203a5119a90d48517ee16115d2f1c99d11674625bd4d0504a67a0d166908066db7da195ac14a36237ab11a3508d312e48936e5b (by decide +kernel))
    (s 15 (s 168 (k 6 9 0x3341e94b47a5c2ff2239ac1687560b873a92e94eb00976a53685c6d1469df760aa7506d6b (by decide +kernel))
    (s 186 (k 6 8 0x850a9683ef4a1b2a80da84435ae15025c65818d1d2e3f71311e4a40e868268b7b480f7623 (by decide +kernel))
    (s 162 (k 7 11 0x3ada74683022b0d66e5051ed9a4221cad061d2d26f966846f4e69756b4e369461aebf09b6c928da59a7c3a687d58c6e953690c2936c0d7395896ec771349be59ba85ba35892344db34f8a1d5866fd374cb4364956f9f182e0d09828508bdd2e686f92acf6f8dd38318db06fb340ab059f6b3050ab0213f5b3d598290957804b6e5b (by decide +kernel))
    (k 8 14 0x59a2a6400f9e542d7feef59e21854ad061b8daccf46dfaf6512d2eea153d56f0c6b3c990e88bc48958d8363b756865582d685300255fad0d09dc76cf5660a42c971957804b6e5b65d3d96eba57035d24e88bc48958c972b0ba94c06d55816dc66cb74b759aa0bfd896ed68519255f8870633d5250d69f2d87ea7529d68c164a836542d3ca6bd5d76a4588db18c6d13a4237ab5a6fdba5ac32881ac0d10adcb74b4f7654aa110f1267b0c15015a13d482c1d064aa30c80e97282a050cdb763b (by decide +kernel)))))
    (s 0 (s 126 (k 7 10 0xccd1df6a1d0b9aa4c968a012c93a24a142c1225daa0a18c6e143f3343921224da2748929cead69a274846f562b6efb04449a085a5ba7ab18da29883ec354e3a1ce120c4b6399245eac93751b (by decide +kernel))
    (s 162 (k 7 12 0x5a74e8c04192e0ed69560a0c3649a6830cea1c1ad361a599f8c374bd4a8a1d58c6d56e954e9e9024abc50eac9370a8d05346b488f6c9b2dda6eb4a72a92d1d02e0d69da74ef9fa41e659686c385118318dbcd26faa9d3d2551275649bbadb2d0de95ec9be59973d594dec8d136f5281450eac3369b49be7459a638a375629d2c636c1b (by decide +kernel))
    (s 174 (s 96 (k 6 8 0x1bd7d8249174b0a831aee99335242439b075c3ab5a7d915a35910e668a3696f9e18589b1575631b (by decide +kernel))
    (k 8 13 0x29ba435c91ab02db849d25314f0d0a2ff73940c982ecb7837aaebc4f5ed91a696cb75c287f01ae927445aaa72c631b55d228fa2a12d6191143ab92ccd0c025926fb21464957e307ed5250d698a7828d05374a11ac8f67b7499235d8b2ddc76b7185a4a67b6eb8ca1f4b4365d1b288ed3804b655ac63635dd228fa2f56aab5c928da034ba12c9368a23af9204896cab5ad3badb244a6a48125543ab45425be3693612c56cd6f992c970e5543ab12d866809f242b66b04957eda1f5631b0cadf99c1404b92049550eac93751b (by decide +kernel)))
    (k 5 8 0x14f051a0a68d22e9647b7da25195aecb70d6fee3185a4a7837aaeb (by decide +kernel)))))
    (s 114 (k 7 12 0x128551c28aa55e01db892af032d0ec76c915a51bea9212badb244a4baaa362a00c910aeffa53f3dd94c082215d8ecd2c083285751b45456b1265d188bada13d4a050494201c34bc3a1a2a2b5da44b3511e67868eeb6f9c04a8324b8ea366db (by decide +kernel))
    (s 168 (k 7 12 0xa49d4de0bd5c95ae012d6892b48b804b92049550eac56cde19eae481225be56b12d866809f242b66bece02a65a1f5631b0cade24f992c125543ab24dd76d568ad9ac16875724f9c025daf05ad09aad554e75708025a1cd6f992e94eb0096fb78292d66db (by decide +kernel))
    (s 186 (k 7 12 0x1975a1b2e8d944609fa12d956b451051f05ead556b92b489649b05ebe4849956b5a6198686f9e1a36511daf05ae152fa12cdb629a5e1a8d0195a30ab638647b31b94c1d42bbae72a4b565b8cbd203a4a625b0cd2d0d94eb4622d3804b0441070b5a13 (by decide +kernel))
    (k 8 14 0x234b05d8635a9dd2ed6293ae5681ac0d0789ebf4996ebb51aed4e88bc48958c6364905a1d5c90244b79ab5ad30528f82d0eafb234b5be64b45c025926e13eec082e72bd5be2060a80ad869d72cc497e6c374b85450eac636795a34d0619d43835a6e95be4bb225f64abab24dd16d86f54d4916582d68a012f13d7e674b84dd67b6488bb5b18c6d16142e484893689d224a73ab5a6fdb7500178d4a767dcf76ae57992af043b3e99e0d0d860a80ad09ea495064aa30cbe54a6b01d2d2957941502866db (by decide +kernel))))))))
    (s 165 (s 114 (k 5 6 0xd4ce892b8d462a67ddf6068344470c1c8e88560b96c3 (by decide +kernel))
    (s 204 (k 8 15 0x349f775cae5345030a75b4a0c86f9408bd6c3b5b2fbe549e9ba44aab358123b583f68e88b4583d818b18c6fd5d6abd57080ab64b821c274c35a6ab74fba6c892abe50082478a941e74458ab0b19e6ed46f7ca9596df2a4f4d15155daa091fe429a08b058e62c649b0503e96866ac00649710106cb075198d0a75aadb2cc305582e721f24e98751b65a540558814f051c2437266db55b5b2dbe549e99aad28aacd6c68b022fd5f2559a90f9274c3a8df6d7a32d56450b0b1b93426899c091802335c0a38c9d3d30d59d2c8c4e91689fbedb75fa550f4a433e74a475ad93814745b (by decide +kernel))
    (k 7 12 0xb4ea4ab0a7540432cd061da612ac2883ab0e8b7f9752269509f7ca20630586fdbb4ea4ab0a7540430586e4c66c27cdd6ab84ce55b2656038c86f940f4c331b070a75aadb2cc3055baa021a2a1ce9866dbe4851aa02acd48659a0c34265b4cf04040b0e32a3458064837edd46d133812300466aa375a02a0361ab3 (by decide +kernel))))
    (s 60 (k 5 8 0x26a090cc619802a43118281f9540030c968bf04caf5a8d5295d91221744b91a683 (by decide +kernel))
    (s 150 (k 5 6 0xa263d502e72a921c011d640f2480c1686c3d4d2ed704f4a3 (by decide +kernel))
    (s 15 (k 5 9 0x4b82067d502cd2090e008ed7442b1781c28d66ca90e020d10a05cb068196c3 (by decide +kernel))
    (s 0 (s 78 (k 5 7 0x32b4106a0d27df28818ed3a7854c88623f572326533e86c3 (by decide +kernel))
    (s 72 (k 5 9 0x9b59698d60f9ee0db032bd936de68d166f1334a4fd24bf31d834d72529355d2fab (by decide +kernel))
    (s 18 (k 7 15 0x7534bf70539d114e750bd9f37540e32b95050190c1542081ba857a95089801d0618e56bcfccdd50d18085c6d524962b66bc4a73aba8d8a81089ca8db3391ad86aa678660683badc355f40a83e7aae32b85cf03750ac146f32623412f08920321966492911ae898799b (by decide +kernel))
    (k 8 12 0x491af8ad22c568d62b6eb4c91fc8c0668bead8689eb9baa1835b5068594dd2f2c569d24b61b0a8007cdb2c59d2875649b148d7c88a68d6d9bad1f23019a2fab0c8d51697a9b2749940418acde840344bd02c0d47a90a60a424c0e8763b4da4df24a93ec916adba1ace9a28e625519134b4cf646b92eaeeb62b467e29a8eb942e36e9fe594d92d36cd7b97a24c97d5d46c5253548359248ba533dd71b473f84a089a586528150359264beaf33631b (by decide +kernel)))))
    (k 7 11 0x1aa40ce044a40460970a344171b0dd21932e052d0d07a9b20502d52679ac0d060a0bd5d2e1f35a100e120b0351a6d63e50542c20743b1df29f20eea15bad578b80da610655c2b1f0c8c17190cf6f9494d12686c3a8db0d13fa8f6e91d3cb050b92c4dd50fb21464e82af0129948ed6450d699a7e9810442b426e5b (by decide +kernel)))))))))
    (s 165 (k 6 10 0x119452b31b94042063f500c3bcb011c6614acc222344030d96cbef97a64479aac7284cb43b19b6c56d6635407cc94e9b2d83aa180d62cab649d12b25c225c65050e142dfb751b (by decide +kernel))
    (s 210 (k 8 13 0x2b52ab525c2858263470c202c6a286a170e874a806bdd4343c025a254a9786242304d07d0f655029a0dbd286ca416b149d1256b87a3e4a2a5acde188c1480250625dd6c334346cd520e74b23dd2b8c175b26cb7494a6899bd6a49144b2c9940a1d5e0d29a59bc4a931cbf324a16970e1c0854e9e143eac4b6195bc168757242449baed9e568eb002b8e557840030d09da8a7e83fca43abb5449d735be64b655ac5374259b6e554bca95ee95c566d9224f9d19f3153a74bc7b075431c9b71c99362cab751b (by decide +kernel))
    (s 126 (k 6 10 0x2274a57ab453107d86a9c74b9b08312da2b250b921224df668efb5690b5ccd74992d14025a2748329cead69c287ba6879912c93763b (by decide +kernel))
    (s 162 (k 7 11 0xeba17247b64d96ee929caa549c1ea9d6b4b4d36937d54e98674b551275649bada6bb53028939d58644696c9127e74ab50a830709d6b4d549b5d2a9d30ce97a940a2875649bb1dd6d28f96624bf30ce96ca2475d5a8d26f966649d756b4e3698fd9449d582a1696497e625b61aaa59b24bf3d492a0d450eac336c1b (by decide +kernel))
    (s 186 (k 7 10 0x3db608b55686bbae57029c182a1c15c6a58e4eb655ad69eabed5a42ca688fb34392ccd0ba12c93619a0f9d1b288c1225b2ad60db0da850d0c574653456f56ca25a591ef13418496acb709d3d2530cbd5d625b (by decide +kernel))
    (k 8 13 0x154e82b4a37574ba5aabd2aac0b6f5274f494c32f575de60acb66a805746a2ff679600b8314d07e69c719a9cb58a488eb5a61b512233db419690becd0df325e6705012c936aa59fc4a930ce9779c05543ab15a598d7e2b4399d072fcc9285a5c387021556da1f5625b0cade09a025be64b04810aa875649ba8dba68b4fbab5e035c6768e88b7db2425638daa4d21c9d70ead698ad1bc3245dd425fa172b500b43eac336c1b (by decide +kernel))))))))))))
    (s 120 (k 7 12 0x2d605031ea45c0e634719f3d1c960f01b8c94c3a5fbe997bc0f91c65c60321c4d33e926798d52601e143d1c260e603699643b9ab5002b6182797048c12418b2ca266a0196c304b8c47ea8b41bc1dc7f906f6095eb25c1f8d468a5f65e730880d32476007127e92398e55223f8deb06c8cb59ab35fb604d561d0e36824a3f152b434a76b21fb15619c398e0683 (by decide +kernel))
    (s 138 (s 66 (k 6 9 0x574e8a8a6331b020f01b8c54940614c30612e304f8d472b53b54cf8094cba2dcaed6232506ee7a5d18ac1ccbbfe94fcf7013c683 (by decide +kernel))
    (s 12 (k 7 11 0x39799f4f0b4730636041e0371824c18e5a54e50264190099170095c623cc81e1369b3cc7430500e58289119964a15b0d36c2d9f4b4371daf688a7e040660a2467c0d064a3fd0e41c19b9c1a1a36db43c62340056a3 (by decide +kernel))
    (k 8 13 0x2a098d1a299c960f01b8cd4cf5b4cf0192856c345bff94fc087b915cec395310341eaa282d81b8c2917c6a32cd4e95cac954a94c665b5a6dbc91701c216eae2020c462a098d1c2d1e32032531b8eb699e071503e8ee6c00ad862a65e2976ba9c81f4499ec7d195a6dbc91701c216239cc2a06e172b8500f5a8e969a9eec08c0120b5c665034181ec5457064b0781dc69b513a7f3ddb274f95c01182ade4501520771b0d66acd60e3a9a53f0672b034183a705b077192f8c294673b (by decide +kernel))))
    (s 66 (s 156 (k 7 11 0x2aa2d2c232e31550b5cd669510897aa21d2668d46bb1bb3048a8071c1eb525ca8531c53c1c72be1066aa3a1caa1d47648625fe5851fd203859863d19668bfb587a1b458c6648a65010623 (by decide +kernel))
    (s 192 (k 7 14 0x56710562c0b9593ad62a65f5a2812865f02109d24ce81bc1d2fd5a50366af4c2d0204909cab1f2bb0d8ae9d93f44305c6c9339291196c3a9de2e2ce091ccb45abdce63c1058ab9f44aaa4c6c33ac534b97ca4e927b1a6cfac0643b9aa37ad52898c16c500f57c50d52658a99e420683 (by decide +kernel))
    (k 7 14 0xa550cba385bb42395219ac041a357b1f102eb309b062ab71929530439d68aa1060ce6a530185aea36cae7facaa5caa9dc10a706d62a758a54107ad5295796143c60683727eb19a9d618176b71d2a03ae12644a83fadd500160b4740a3067370250c2d775b46af63811d4265f5a2b5a281284183a2dbae1cc91742d18d11af637520f58240b0906fdb (by decide +kernel))))
    (s 57 (s 156 (s 114 (k 7 10 0x11bc103066486b51a578a3e4da6b15a81f4da81a6b15a3582801a6ecfd4c1942c1c00e944684c172f05a1d2b80182a304ca84ab881a0cdb6ea43402e305cf0a20c3a5212ae2068312d8261161928051acd11e668191ac0d0661b (by decide +kernel))
    (k 8 15 0x3249925add6868caa0d409609b0fa0da11b29d02897a329a2d86b764689b72b028756eaf9d1bae0effa53f3dc42020cd234a0c330d82b1eb4c0ea14460d6982a87ce8f954ffa3a41baacd8083c1e66830c6360aa1f3a346020fd706c913ceb830c4b745b3503fa5290699519a4a7650243318214652b4361a6dca9521b2b0dd2447bb11a137c8e6cb7a7b2dd70990141c31acf2c0171d563b4e88bc489215af0a1d8cdb60a79b5fac86a3320aa3076be3326f92ae929b66b1ab1bb3 (by decide +kernel)))
    (s 192 (s 90 (k 5 8 0x3d4161d9c54ab154cbf79a558180c86ab80d2c463254188ed4c8a3 (by decide +kernel))
    (k 8 14 0xa523e257d8500c244b21c17aae192c3a9df6d360e7ebb0df2b03ad1607b46a440d07d93a2a8b6c268ffdf84db15b2a22cc35b3c98a2eac934435f74d15d64984f0c48c942a2f4b4daa207570a40411679b3ca9eb469e521c8e13acd383c7830d698ae9f94876936eb44500464a44c344db826068364a928cc374b46b65e8a8386d29c88d6c2ba1b5455f595f2fd228752d39d291ed5474594d22baa27e625ba2df2d2e574a2287aac3d25f9c6032583de947e94aa5a19ed1a9103419b6cd40e6a40c74b4f71041a65476bd3df9e746572a4311b25c282261a13 (by decide +kernel)))
    (s 162 (k 5 8 0x6a90b49b722802304a8ed7a53f753dd9004c1f0341a6536c140c8e0b9614c3 (by decide +kernel))
    (s 114 (k 7 14 0x3533a201864a2304b8519acab881a0c54161c2d35b0ded08d170a3ccd0323581a0dc984d2cdd5fb549aacd136cf68e56bcb259ae4a142ed686b4f950288da4b8060a82866db348510458684c54af860615090cb214c312dd46c5416186768460970a35662b6920233551ea851061ca9ac0d0775b (by decide +kernel))
    (k 8 12 0xe5254192a8fd25f8074b95eaa061430503e96866ac0060b5c6303418a7828dc9be4f944eb55be4ab0a355a21f24e9869931b9440c7a9202304830dc9a13051318835c0a30502d194d140d07c98391dc829860a07d2d0e94073951a6488ab22068336dfe48895a9206334fd1eff28808d14406c342775b05131811e5c587f6847a9823a7a619ae051ab3 (by decide +kernel))))))
    (s 156 (k 8 13 0xcacb05bd28e89d1bcdb582de8e96b74f0a1a4588f3237f5580ca0bac4b6583de9473db25a31504d86f69950623b540d53fb582ce96bd4a13d1d12a0c4b12df2b17258749b1833da0b35fd7aa75e6d00891221ad745b3db578641945a58e6ebb5059ae18d6f922c7294e5251993c6bb19b6d86f5766c61f426b92b4c65eb86b5da41264c4b7edd2f1dc0a9299683a57003950cc0c87e93dfb3256020c46e5b (by decide +kernel))
    (s 126 (k 5 7 0x2e704c68c5487eac379b61a09e94699220e6440f97ea8683 (by decide +kernel))
    (s 114 (k 7 10 0x1ea41442c701b2a918c326bb592a0c47aaa032239521ab305504a67a0f45292a0c8745b84cf0a84460d94468c1540071c307320a250190eeb7aa432f3a450b45eb95a06b0341b93 (by decide +kernel))
    (k 8 14 0x15d3fab0ef20dcd83933e0683b49b73cb022d538503119e54f87eb5a21b27028ed7691a9db481bc586560970410b7564f0ec3d62b4f6c1c8f76b65a0e14c1d68da4eb47ca75f4836491c29868a4a835183a2dea82e3048769c0e0466b81468b0e96811810b5fa910341896eeb60b9c57464a0721fa9061aa503e89cad1c0e10b11bcd7a51ab3e5a5cad96874ae00709da51c23fa0eab9923d8be4af142005fb84a107365b0208113d56195dd6d3353903f2b53ac36566a272085b25eb2553d068a60ebc0dce4e916020de9142f1051af2b7266db (by decide +kernel))))))))))))))
    (s 114 (s 121 (s 91 (s 131 (k 7 11 0x1092e024bbb4a0f53a94665c04976937ea97e6b90763d5da5c39d91333f78120c3f76fb5da5c49a19fac09062fdb48120c042f4a3b4e579fbd4c8daa8bc9b8b3e90787b1bdd649294d57ea327434d1997152f5a4de48b3fa1afc1064fb1be911e68b3b7e92fc888ccb919fbc09067fb (by decide +kernel))
    (k 8 13 0x18a333244d19cd521c8d6c19c73964bd70503469c06fd190ef3327c2d268b2b30370f4613305b4fffce1fa31666b44f1c8d7f58d381a43d4230eaa61fdb7266873fad2ba9b5929dd64d775344839e9c7384a31c87ea5fa125715a0ed64ff48c64ea52a9fea58b06f7188f86da67378bc6e5732f58971910458f0e46c108d16fd30cdc54d8db10dbe7d20c7a91bc6d83723467e4982c4127867364e75f58c67eb2ad8d31ac76955542503c6c8a1c7e8ab75434f0b02ed27449fa3a1ad2bc67a6be70b8202d4b2da937ea0b467cb056b4bf823e7a9666534b7f036d755fe0bb1b59f3a6160cd268b0c6b33ebf2d0603 (by decide +kernel)))
    (s 97 (k 7 10 0xa9a542db041c12dce8b4696919fe6aff6bd03e0b91fe60f9a93fe418f1b0dac49db37f90731aed3271a6031c81c3bf4d750e6c4d5243666daed9857bd499eed7b4b8c68332b1cd5fc061ce0b41aa8d1540b35a1407fd767d46623 (by decide +kernel))
    (s 103 (k 8 11 0x3d20ddf3f56724a972b7ca0919a5789173cfc903765a140a1cc933b439833b21af13890ffd2eedfaf1f9282cd7e94f119a46ff2d2b60dcedf4e235a97ebf5248cd668fefbe49073b4d4d60bf29cda264a977634bcb7aeac7c2f153e951988e2b31a344453e94a7792333cece7ec765bb305e56e07077be563461cee322089f2a970d1de9d681a6bc3edd011c635ced46eeb6ffb4d76ec7a3dd4c914ecf9e435d97ca82d7ed359986d26c95c6446e1644c3698639dca2b8e75663e4e6cb7a7995361cc198d3 (by decide +kernel))
    (k 6 10 0x11b4a6b0f2b42654f60dde58ff562d2a5916aa0c19d6b0596d45ac19fb709e3c262b91c650ba3351aed76f6994a5233a2c46cb4ff5654709c9af7a1089d97e99004a3d835e6ca9770495b0c2b (by decide +kernel)))))
    (s 125 (s 107 (k 8 12 0x4d8a7be46b1dd98247bb5e21837f942fc5297aef36445a16aaede160d8336560ca9425bfe6d9e3cf8ec35cc5eec64a94a4c7ec92263ce4bdcf1e4f75a47f2245685b57437c913258b61ba5296e27371b07d9275036d3eb7b16a3488a344f60ba79fe21dccdba13edde35df96e31ace6bf722bc911c6b788d22726c3b599af35aba6a9715a0e169a878beaf72b5c8c4266acc5438b3e1fe5a6f52110ed46857726a4ff5d7e5f64f321456e35560fd5fdb234bcc66dbfd0f4f986d346a736231e703 (by decide +kernel))
    (s 95 (s 131 (k 7 10 0xccbad1e3568df328b4322cf87594ae0356859c8deb0ce1e19ba5bdc87445c24eb0f7cb931a6f3552f58165cdf38f03a1a684c3df6c2529c9f328cc0b19a193a1a684726eb648c7e6df1c50b19e8d354dc262869031e683 (by decide +kernel))
    (k 8 12 0xfcdcd0a226c5c969ee62eb35830b3b7ebdf85c0d268a5837534f7e8557b0e5a8f2afe5444d16f64ab63df323df323dc3993325bc71a0b325b87d25b57b03ddad66c96bc6e2b81a0c3373583313cce662b34b0642c39fa9542d3a0a84ab33d85be612ada9cb2276b0940c1b848a528769a44eafe34f0bccb12a7dcb81813fcde73255aa64b8e5c0ac89d4dabf953f684d5fc0f7d94db75c3624392dc27acab6797bee76caf1b81816eb69ff336bf79b4f76c952c2649d1683ceaf79459c2026d359509e91e72585637d161771be8b169c8d52acf84de38d0ab68381865698769ac44b15b4de2d076183623 (by decide +kernel)))
    (s 101 (k 7 11 0x2da45e2facb1782b2d5666c5eecfd3e92e0d59745fa729cb11d4d657aecf61c2de3b142d51b85b1f098acf3f34ebad22b11dd3ef97e6c51ae62fe6f0cb207b03fdba96409964ffe0583eed56b970686f62ccb3c7626db47a722b22703 (by decide +kernel))
    (s 115 (k 8 14 0x153626a13e6a0c0987f4d49f68761f4d43dad5fd0ed59ac1e3bf7e21d86d96ca0f66e1d49ab02644f324b8f72a7d6b36ddfc534fbf9a8371e5779619902f44c089e56e70ea4c289d98268f91a5dd86458e5a6a1c8348e36c2259ffe96cb5276b674079b60da16d34668f3b1b1792d3ffc52d34674ae54ae56386f6791661925d9735ce28d3a7f8dfc32b93fd9592ee94ffe841b50362cc6ba1ad7e667364b64ee461d654aaff235864b51baa64e0df236e9699d00f78db5dacae4dc69d3829759be5b79722962e41e7c32ce101762d76d2b531db445cc69956e56a77ba5eec3b21972674fb2343cdd1afc66a8dc98d723569b8d0703 (by decide +kernel))
    (k 7 12 0x2d57bdbfc724fb84a92d55ed9488e6f1c88b76acd0692dc241ab3e6f2d72f848344bc6c59873bdab35138598eef6d657bce61676ff27d0ad0cd438f3abd90ee1163245bdbfcd6af643b41aac16617e5b73b3e9cdc2cc95679b9cbcedf7098ee39119ef27a438aba7bb3c98ed0f57b02f668e7168703f7b34f7e244fb84d5ec5992db2f933168703f7ca67b91b6ff02cbd94d2661edc69d31bee07bd5ed066dd27c44e2b (by decide +kernel))))))
    (s 133 (s 103 (s 77 (k 6 9 0x1534a7f95f369f06ddbdaaaf7035386dc24a29c2b9586da5ceaf1b95a25d8dc2e068314966e6873a9be7a563fb2cdadc54b60d94ef1235e4656ab6d24ffabc6118dcedf40e0b (by decide +kernel))
    (s 97 (k 6 9 0x423951ba86f50f73ecf61cc881b4af33fe521d58b4632c86439b2d43fcf7215dd5fc3257c82bf866d217b0e67cc32e457f0c873cae0b (by decide +kernel))
    (k 8 12 0xc487205df52b439f79dba9b3d3ede6a0e0bcc97fc9506ccce6d2d23c968d32fdf646873bb3a24b99a583fd9fbe0655d40c34d06c3ec99fdfbe45697da1cd0e1b5fb703318a53279ace04e96ce34d55193358e95636498cab4cd9e94459c698a56855c37952779aca0cab051a789b1fdaed78fd640bf258763e5adc7edf26cf2429c2ef2a5f1279b84abf2c5223c4d8e726a1c09e58a58f85e4d11e7ecab62af1a06fd3f6ec6fa4a9861b708969b10b02763acfa42986db4967cd885957f913d0b0a0869a0ebb6934441ea54afd8b9c8dcb (by decide +kernel))))
    (s 115 (k 7 13 0xa9225da6294d7f63599a0e07336c98f4b59887cae97c8ffe75fd2a9c394e61f92549794c1ba9ac2cfecb1ccf95917a98cf9331070342f3fac71bfa5e1fd63c64f72cdfaf92e41a30c9f61ce3253a0699c7f61d96e6e1ffdad6229dc1757be9bd360bcdacccf76c36369e64e07ec9f5bff37b99b5de4eabdb0c89d2b30d685365acfa7711ad4c6869c0d0e29bbf8a69f74b4f9cb96d12c34e96af683cadcb (by decide +kernel))
    (s 107 (k 7 13 0x2a6b2de4bf77786ba9a0cd969fe72eefb01f205ef2c5b96eac1b2cb0e6ba9b2b42693ed530d7e92ee34e5bb3a9a0dfd27ff6be328372e4bc5227a32fcb9f60b2fdb27d81711a4b69bb52bcfbb31cb1e74d2fc1fdd2d08c3a0f9a6016ff1357b82d074b47d9679ecf0c6f148f36da44c3cad0b (by decide +kernel))
    (k 7 11 0x7e7321c3e7793ee1dd0f62669e9adcc3257d8c8692d42feb82e56e1d89a915a5fb0705d9719abf9a5c8f8ccfcc164cfb2342a7d70381b4789e392fdc2f439cac39cad2fd53489d9ec73e98bc3973f23dfa7921ce9778b9935c04c5395e16c4cd2bb6c6d5edb9d8b5aa4ace0b2de9afd26ab0fb9aec9df0d0eeacc2ff2dc5652fe09921ffbdb0592d60c5bbc9ddedc2c19c387f2dffe4a724d561aef0b8ae06a3 (by decide +kernel)))))
    (s 137 (s 107 (k 7 10 0xfe9f2113d03e54d7a1a0262bbdc92d6260daa7c92494388e8b85e3f9b74938c4231accf72b2b19419f345beea1fe6b162375b475bcf2230bd813451005ccf729a39cd13d0027d348ba0dbed88d163c6d06c372ee688d6a62de362b1f8af1b27de4d75afdb626be864b446f16c2cb8c954a68b4e20d0b (by decide +kernel))
    (s 115 (s 85 (k 7 12 0x1964f29aece1a0e5de68bf6f8db916db4c9a6a1c08e5cad19a6cd8fb045fd6891ff81769a8344f0dd2c068901ed53e798a9ae8689b2cc3a5355364b5531ee4c91730d9b325a259fed836c9a3d971d18db4ebb9317897639177a9ab5c8daba5c5e317ff127d8133cfe6df789220267fb29b6580d2e20e8b41b61f1a01724972490789223fdd9273 (by decide +kernel))
    (s 97 (k 7 9 0x386851ee54ffdf6fd65b42af6eb4199b2d54f8d0f6b9667b226d954c57b6fbcbc6ef28b4cf76954f8ada2cf76830e68a7bffbf26acd2bd94dead8373978c840ac697bd524e660f8d6890245a8ce33d7bc691a2d41d167fb (by decide +kernel))
    (k 8 12 0x2aa5f334f7e4975aa98ff715bb3c4d7251540bc496d026045fff49fee2b24acd3fd970684ba378ff1d3b2e8b3cc803d06c9d2f54c94d9245f8e8c94d8fc884982e4725d0f86bad3dd81e2349ffd4cb4f24fb42604d069cd638def669efc58234f7eeb4f7e5ce6ad764fb41f4d39ac797ef149f605ed2c180b24acd59a5dd861ffb7dacdbdfb1c6f6834ae336af1b03fe6cdfd58b5604e97a692e602cd96f2959eee6f658a2fca9b09bf364e04cb9a0c89daf45849923ddde7e69118715d0dcb (by decide +kernel))))
    (k 7 10 0x106a29eee1d9fe993f8f47167336cfb9fb2c9f43026d340f5a589b4d627de1cf86b541769a5f82d7ec0b681f3a5fd5ec5697ea105d96834cd9e5b489cadb3f168713566d7fe9720f86ead33f9eeb8dbd61cea6917b3de6dfcd2eee6d0d89996a3 (by decide +kernel))))
    (s 131 (s 101 (k 7 11 0xeac9acd8df5b68827d813ba79b45f3a91bcd64c0e1a84a6334968b301b85f403b1bada213fa503e84138d7e925a2cc1c2cb2f1809b57f48ccf2796ad16b323c52992d0167c37ad93212b1508234cb4d93d97e940f9e50988e8b11be527b1a379031ce11c0da6d97949deb69b45d40fdcd6acea4ba1973 (by decide +kernel))
    (k 8 12 0x189fab4f0da3f0da5c1cec6037a8c759f3f673b34d6db1d3ed9692e1e1bdd5e1664bc368737ea786872f7634d07ca8368673f226660fc954d5d8b9a0d14f2f5eaadfe83bdd8a466a332e52ee175b43167197e117f4fe49f6834215a3433f8a439d3fc894bb69a3baffafce56e1ec6fe837cf82b7de2f48867bbdddbf792fc1bda4d5664d39fd2ef922cc9f703019e4525c02f0fa37ff4c0b5fd8e27da0f1b1f92fc160889a650f654dad4c9ff43824180c66c285d77528c40182d04503db6df9828547aade8c6ccdcb (by decide +kernel)))
    (s 127 (s 97 (s 115 (k 8 12 0x1cba91ee04378d1479942cca73aaf323dc76e129f569b00b027caa73655745aae6de19b15794d9f281754d8f30cf65536a5a8de1a7b839ccdcaeaf34d03c09c8d8366b6f774de5a04d8faaadfd3ec40b661b3faf5681ff9f29cc591bca9f2489273c5c835e977990e41bee8d76c58df4ff01ea9f59aa41ef45a4d9cc35f0f1a3f568777254da8de50e6e49ce2b2ae8f74612d63c080995776939f5ca6ead29ceab1a703 (by decide +kernel))
    (s 171 (k 8 14 0x63e7b28772ae4b5b92382c96c1ccf50f11cc8f2c724a3dfe8f6b73918e606c8f3f705da92d31d8ad52f3da2aec8e0e29a1bf599ecf31435ed36982ee6fd48d5361ce87c341680e554fbf7e861cf979469966845703c2eb761b6806da197b538a8af97842ad3439d0eb7659affe0d23f8fea198ccc1c0166bf6b36e3ea9fa187302c7689f03646d347983ba08a1dedb65989a1c6e75fb82ed77f91ae69e1a0873fad5364b78f391a703a3e66819fdb21ced3150312d539539e1039c92d7edc3e20e654dd60926a500fe3c540d94abf9bf03c072a8f3279fcc953cac39c8e9764b6e6b91f69b31e58d26c1efdb926cf86821ccc1f3fad0b (by decide +kernel))
    (k 8 13 0x8b599d5e3729ccc56168c4531b77bfcc553ec7993395a0b43ff4bf89a1dc6bb16176bdcbfd0edf633d3fd81799a5fe64a9fe72a2a97fe523ccd0feba9a54a7cad1ee4ce568f2c6fb6cff48592b50f726f62dfb0702fea8663e5b0a7cbf0f0dfea6e5f007bead9ad5a25fe4a9816634c68f354df590d78c85979eeb19fed154e3dcc68f70e76ac18aac68b03336db34d01a1f3faccf705a28f726e23656bf6d831d08d60c3cec7f943e83f4b8c6c17f5b13 (by decide +kernel))))
    (k 7 13 0xfcc0ada67f814fbf9b020b49ad37eb83d26814cdfae06693e22c0cc6b3600def4a29eef2ad2a50327d88e46bf7ca8d35bf29c44ee6dafc9fe699cd6b6bb757b82e26aa7d2bd5fe9fe9360b45abf81703251ef9e663c0bde529548cd48968b29f64b05a285096b7f6ffb5e93ec0981623c2dcb (by decide +kernel)))
    (s 119 (k 8 12 0x79b5ed5fdbbf4d8ac6688e478e6da115d8466737e68b711634b83cd8bbcfe6068d319afd80915c0e0a4785d8f4594584ec7828170552d19dbf60f959b6aff077ad16dcf606bdcf96bd2ae0b9181767d82b1a076526313078416bcc090933fb178290fdb2daf5f28668124763db1c955abce9f63cd8b06c6bd17128e4d168f325a00148778df06297279583e02336663344f028bef52b85d3cd9317ba572503a9705c65ea4efdb41a3427a2f82c0166c590d1382813cda2154a867af782e46db6009e540416a5a3302c2b (by decide +kernel))
    (k 7 12 0x1e576b650b817453dda2c120681da6c4ada2da332b62ed345dcac97ea0b919968b68bf04c921fd17ccf2e7d7936c7e04c66d17e08954f78da3375a2dec7acca2d99f3b68be842e68c62c2b69a899caa6dcb41a15cab97a9b2c68cf52044b435daeb6870b50bb501339a05b979357bed0b2b319f639681734519b4fb0275b44bc0268cc2b62f0b (by decide +kernel)))))))))
    (s 120 (s 78 (s 63 (s 115 (k 7 13 0x14bc340889a1341c61966d197902d668a5046dc1b0d0f71a65339405d6fcd72299fcf701307e314ca40919924877a4e915e0c2bb5e4b1d19aa4c64347920441acdb5c040ae48102829cd60ccb (by decide +kernel))
    (k 8 14 0x115c8774a02c3e8a1aed2258d0e62851136260b43bc2489c17e9c52a82dc6f946317fc9120b2180c52edde8968934bff2c5e52e50580e530465a0e56d47bf8e26b801ca74e0721ad5e1c50da6bd22c5665dafa54fd1856c4ed5c500a3522f40cb82f15ea879d2b519ad5a1ad29d8722fb2d3ead910dc80eeba1cf4391a8cc0bb700136bc13c32015b0e46d9d0e6792d02a5ff2d7ed0fe394e6d5080cff1799773dafc5b687e3c1c25b245c19fa6962ba1d2d97a354c5e89d3b05665b50301665bd8202c8663 (by decide +kernel)))
    (s 39 (s 126 (k 7 11 0x1cb47bca2d53e0bb56276ab790fb307b8c066a0783e5407e686c4d077933e8317ac85f05a528f540e3344887bcb2d0c0665a2f1c2b618a40a5479a1cb7be4cb4333d86735bbc919e8be3bcd240b9650605a178345e3d8da3f8f46734088663 (by decide +kernel))
    (s 90 (k 6 12 0x2f8a3d1413a705c6824b125c7509ce236ad174e2ae5b0c3227f10a63a055f2f9cc0a88c870936eb40c054f2a3528c2b (by decide +kernel))
    (k 8 13 0x8c66865b7d60b8c9de8c21e29083dc603058b83420b41de48bb17824a51c27df2a54099031ca8171da1c63c1c0048cc2b354610c468a50ab96140e53a91332c15c02f465d0d86997bc49e78498d12244538f580dd5ef120560d641f2d87a911e24c6d9ebe48899962ac713b97c00a02adcb4db14e97eea4d3281b044a12c3d2e86b4dd6cfe45ff30922607a1059aa84aef30b2d72a2ca8a7794c97cd3ed02b00886636c957e5c8f76042ce569b542a663d1815aed704311ba5e80fab43053dd84402b0500b7f030e5bcd4001b26bf157261b70765ba98c21aed1e232260ab462dfb67b874332d865bb (by decide +kernel))))
    (s 51 (s 115 (k 7 12 0x2d51f57232c2c9262c016c5d67d40b467ea885233316bdd4d6ecd71100b80d31946b888e4ed6d4fcd73a98e01d0ccb61c8df06bb2946b1e8667a0d92b5e559692fd536cab5d28f7aab045da6ed505afc2a5756d0c09853a9b410f0a54fad0730c85194d78304825030d0f14a2a3345c1b96e3 (by decide +kernel))
    (s 107 (k 7 11 0x17699e296da059ce8ac4c50f726f60cb41a8d721131713c3414333d87098419c2ced2274317e8778a42f46ea67ba8178e925ff4ab5edcef2422ff9978933e8604e5648334bf5c99edcc99b6d43c0b41e0d1681e2f4c9901d59c65128581643 (by decide +kernel))
    (k 8 14 0x8de6f244fd375eafd8e919e36268b5fb5a9d68c21b801de496ddfe0f00e3f5ada04c8baedc552c1204d89e8e868ca8a5c9de5c19f43225d7644bf4f6529f0cd6b9ece8a332ac062b6e9176b20d78278615b0f5307d9e2976ef4244aff2c108d26340bc69580d4680a58cb011de5665824c75dfc12c4eb6d952d13dd6e82fce5b5868e3229921230ccba1a0cb6e9cb6e9e872962fa982ecf14d0eb6a1c1909a1834afc7593556f536c68b25c531385a9a44e8417792250f4d0dad16b7e6a04d79b0ccbc52a61ed368b6becaed82cf28ba3626a5856a3 (by decide +kernel))))
    (s 27 (s 195 (k 7 11 0x10a4731b07e1f450ef3e96268b4ea0b852a3bc862983dc603075247b83e13e74ac1a044d06a98c8734559a0432e13a7620ac89c2a56a3d4de512aee8078ae35400719e7c88f65197436183434f80fbeae567340f2a8361f2f9ca8866304a071f9c9d8250f3202779c3812863c2b3521c2d3002f2072bdc3812b1498c01cd8623 (by decide +kernel))
    (s 183 (s 132 (k 6 13 0x5489c15b2840a433231e052699306bb2ca9e896ac4855fadd6881c96a9ccb0a227094be55e908c623c74a6dd4849ea54cd50e35ad3e03435743 (by decide +kernel))
    (k 8 13 0x3d20a1d431335f551d082da6f9d0ea2121a578ba725a047dc088331ad356809e0d122dc0886632c9652b4f60954fad0130a20238481c540396142b4d7110cb84402b8d3b890f261ab35e1d0d87e9854257eaa7627aa414417ab79c19031de428808cb379226ad714332d92a02b61d8ef568e6a030490319aaf0f8d7d5150528d163f0381182b8d01d9de817068a65cab1041031b0d59ba7822646715c1a9305c02a04cd76881e954e6585113f5bac143243f8a20032add48b8732b53a7f50abf3b2fc62953d380a81b45bc329a092cf9136ae86c1b (by decide +kernel)))
    (k 7 13 0x3968fcbe9d3b1301f2e0f3e5e4be568416a942325da0362683ac917b3fea4cf0a82d460904810a5180580a76873e6a9d3d4dc1813874656f94645ff98a566044331fe4b3e12f04873d3d8250f32026d37958b460562a05d1bb82188cb3e932c28c0675267b93952262b75ba5c8ab019adbbfdfe039abd7a286c3 (by decide +kernel))))
    (s 183 (s 90 (k 8 13 0xf481d10ad36a5e1c45227e3fc98c55fbd4d4271a80491623fce539e278441031a204ba01825344615baa5f641cf1bcd54c5356cb41824e863db2c89d33e3050acb28463ecf82200dd3e96ae866db060f05870a40c66a23460f05870a40c68914c81a89408ec760c1e8ac3e531d29b770a0468cd320c160b0d5446898d8365bb34bf79224950b37c5ea55deb34bf79229a0c2cdf12a951ebb1d9a5fbc90a830e859be2552a3d787b84cde24dcb570a64d83631b (by decide +kernel))
    (s 54 (k 6 10 0x8943cd374672ca97ba2bd80cb214270c98c39cab1e5446632b05400089fa8111f52b79108c920c41a84aef259852b6add4cb7511fa444ae517e2230dc743 (by decide +kernel))
    (s 45 (k 6 10 0x45fca8e0f4a84afa044038562da3996c3d502f08670729d194ef2a558649067648b2198c12536966b31c6cfd48605ac1245a87023 (by decide +kernel))
    (s 72 (k 7 9 0x1735b5f98ff4d7e6389b7f91af966dd2e4197ef43527134c769756d97a127a4cb15a6b8a9cb74a16434498b47fa53b6ae8661b59a57f038a88cac5445960ae7850732c852563fdc5123f75268187253fd2e863db (by decide +kernel))
    (s 48 (k 7 11 0x7ed29b60694b6b28dcb5af2cfbd566d541ba8227054f43a39f28d8ab459f7aacdcae2d0c49b5fa930580420a9e1ee13a1f1cf946beead167deab36490622b8f6b39a0420a9d8ecd76f84b9eb36519f2e0a9ab3 (by decide +kernel))
    (k 8 13 0x9308338551ad02917e96021c69b64bd28942cb37c5e91a4e76b538547af0f69b64bd28459be2f48d27311a547aec76793a0571ba5a986acef240fbfed5ae554759104596d95618871d2903ef0b03668ad60a458221c6334028f0f7aa40fb9b0156b0522c110e339a014763b3ce03ac561d2b8d5990ec8685f4ab0bef8e546949ba6eb1535db0dd3cc750d14031c426d31925fbe9256ca2039e1ed14172b151165925fbe92570880e763b3ce03a70aac35663db (by decide +kernel)))))))
    (s 126 (k 7 12 0x12a59f2a20f8a992533a587a89a1c8401134543a5709038522996c38412c5cf9e542c3206321d94d7a4532d8e1c4a45c01d011375d5c17fd4194ef2a1618243318c6ff30913450284afd4c9870dae3e6530206330da2e531c39091331b95a7c0a7992950640c7ea09f1f2a021a566db (by decide +kernel))
    (s 90 (k 7 11 0x45f480d10ad36a5e1c8489f8cd54f35b19650779c188f52c0818e1a3857e7c70e060ffe50bba1182c9070c673b89bca8142561c450a619aa9f611507f9c188c52224838631eda650ea3ce190a721196508c779baf04401e2892866db0510ad55321c7af1244fc653468470a40c631b (by decide +kernel))
    (s 54 (k 6 8 0xaf64af60765a27501cc150002267913b0cacb22731d92200c2a130893f1a560b4110b5829169951e295064c717fc8f30dc743 (by decide +kernel))
    (k 8 13 0x4db244944a1659be2f48d273b5a9c2a3d6ea40e81707a1d5c6b34820c468d08d6ad8673b4500c765b67321a11aa728c62a20398a8306917ad2b1edc2743e39ffdb8ab459b7aacd946c573c49b5acde2003454cc374a40fb9e5056d619b3059521ad60a458221c70b8612bb5805190ec144c60970233cb851acd20839552f80aaea830d735b5f9fa4d7e5f8c7136dd3a932dc936d0d499249235bf56ac88b371340e892198ed2eac8768a246be8912e4542add440560a01010c56ee4d765574f3686c330d9641857f038acab908f2b51be2cb2c850732c852578b17a6d526a350362b4a7697431edad3 (by decide +kernel))))))))))
    (s 90 (s 63 (s 96 (s 54 (k 7 12 0x850747cbe98252c860a07c5ec444958305c3a00bea308113718ae1c2bc525ab4629522cc240c71b2408544296430fdc282a7e8d36fa88226430563c8b070a00438c2770a0a9fa38cbf0884305f183458021c643b15c38578c53268c954f21b658999875ac76b0552dc631b (by decide +kernel))
    (k 8 13 0xae1e522771a280d1855e40900853c131f8d922a05928830a590c268d7c83a518e9b0d3afc4fc6a136dd235d5b0d25a37b537e2065262b5abbf38aea92d4241a3a6c35a9358c6cd494068c2bc02c005a632196ee369063c946cebaacd0ab5326dba46bab8da491a6a6fc40ca4c87619b85054f02d1ee5786453c556b02219cd416a44dc6ea20c60fd7c72e8f9692a590ed48bb8e1428460e14153f47cb1b4c8a590fd7c08c1fa418e30fd8285fe0153f47cbca214b21da9170638e140fb014230613b33dfaf8054fd1aa98219642bc60dd3615446e321d94d28f94d2cdbf38863601b (by decide +kernel)))
    (s 132 (k 6 9 0x98a1a705c18221c6ab39f300a81abd5705b4c2160e07e30489f42815ad7f0d11b0c2bdc8d19392b574042a61aa40643 (by decide +kernel))
    (k 8 13 0x3f22731877545fce1d0b11b8d1452a7a031e8f158e0a8c12230aee681ce8554010f3d3fa418e34cbf62a41a643295a592d977360296ea8044e6e131e0fc7ca2753c94020c1648c643c54067a14b6ad580f4e2bf911e0f140ea032237182c252a30488c2bf57cba810f3d182a9f61c7c9d0fd8a9078afd9f3a5fac052e736f90214e6cc60fc60aa78283c481083190f0f70a410ea7dae9d81d62a414305afd7c527470d298c8605ba8853ed6c20daed56b718aba984085e3f58da048588f0751b (by decide +kernel))))
    (s 39 (s 132 (k 7 11 0x94150f0a2571e970a63f26a14e966b11a8a521a5659452ff1b4d5015de506ab051c0cd5440a1c568a75fd60f8a2db3a296748a15e04be2dd4c1160aa05b97e305920158b59bd50a0268853227eae2878b23bcc1fc603 (by decide +kernel))
    (s 168 (k 7 11 0x32391aa57235db16190c8d31688de0c83d071f17ea272c913b28606a9a1c57cb87f3f2a9e4355b023350fc57bcea30498d2b04d83045c2883551be58481ae1543d76313a73a45866346048c586e10603 (by decide +kernel))
    (s 204 (k 8 12 0xac02523a1056a60f41c7a5f2b8f3f2a9e43049254bb023e5719b6df60fcea344c695aa7952bf3ba857f950e052826b1182a8c3fe50703fce83a61c16c6f58941d0e2b4cdcd0a5194d0ae235540dcafdf42cc6134c35f430553d0264c6396ae0cff235c0f8bd9a1413e1c325789ec6608ba516ef58b8f57ac69a6d969dc7290c89a966afdf6163a523ce49439614bd198d18bdc9090603 (by decide +kernel))
    (s 195 (k 8 13 0x4a4a47420a454271e97cb87f39869b0269c08d86e9026461ffb7de75182a9e608695fac3e3250a51826c200aed3600730cb9409ac47ab8a9474c1bad8de9050e2ba5caf551fe4a685311d174d5a9b5f435540d7350b3182de5460c32830531fab57067f91ae07c58ed13e1c16c6608b0cc1d83a54f6af4e594271eab84103c7aa44757aec057cb898abf214f40608603 (by decide +kernel))
    (k 7 12 0xf54255ca83d071e9e6be7c4d8f3a8c12c4c1c08c548695a2925cf257188c802c25461582a841e38ac15e6a118e1652d5d0f17f3a10030147b6a5fae1d01809a0cdfb62503e2c921413e1c16c6608b25f553a0f581a31e6ea80848c548e75e2cdc2b40a90d860ac1c603 (by decide +kernel))))))
    (s 51 (k 8 17 0xad0a9a243503253140289682289325a1f9ca42c46e3d2d14805024080902c168cdafd6fb06a3c3e9510b02441f8e1f3c2a101f8320634ad66b5e2a14979534cb90d6ea1c0a5511a8d39c63ae3feba2bf720801703e2e147927ccd35bbc024b0d340b4bc520497d9687f18561f756e0db365fa7d384e381fa42b518650fe90bd4764238add4c0a596a1ee58311916885222720d8ab1dc20b5b061061ee11ef3961b8b1db2d52b06009fab52891a9394c91aa568575e26cb4ee543b9aa7c4b56e080502b9644ff24bff539d91008042a0790dc58f488614629123f7c820fc603 (by decide +kernel))
    (s 183 (s 15 (s 96 (k 5 9 0xc92d071e9e090af580434ae1844715e3a481b16af8b0522ef2a5e87a913baf003 (by decide +kernel))
    (s 195 (k 6 12 0x56802b8f4fe529fa1fce158a37993cf83848695a8dba4cc0f182d83d0f8b84412a8e2b053045e2a5ee809ebe365b433522603 (by decide +kernel))
    (k 8 14 0x5a67a02b40e6a083d071e96e943c35ff9ad1066b50c0f1f3a8d2b8569c228528c26a1e0715e2f9cd702d09b03bad320c6be050f8b0530459aa0900452febe3852fbad96984143352044c068a2aeb0771e96090a87078e121a560b41438d2240e2b51a136ebc5a1f16ea608b1591e13365432c8511301a33f4c1e83ac1e838f4f2c8508f70fe3e521a56a36e93303c64b43e2e13511faa8e2b7530208b65b7965a39bd252f42eb2bc408a5fc5d15ed17044c0763b (by decide +kernel))))
    (s 96 (k 8 17 0x3542a53e3557a4060860ae582b9f4f79b749592c578bc58a9162b48942ea32e3c60331ab4a12f54d08ac569d07bfe49b6145498dac07c4f36688b0cd9641d183008615e98271e36e66ba7a6d4ae73a515fe49be1479afcdaf48064940c45f1006c876b9e28a2244292b554201924fba3034c805ad4029168a01c643b36d9292d073e96590a1521a570d08af88148bd5701443d304e3c60318d8ada16b636ae8a74c1f035bd3ac1c19e2e9dcb9487e0c63db35d3f89162b0522fd52b4522464c78c065bb (by decide +kernel))
    (s 195 (k 8 15 0x45b8de8f9deb05b1a2e0e16820c1287206305302b4029c697ea6943f8c55010d2b0bef9c16c1cd7639bae87160a87506b8741438ac14c1168b24eb46e05586e916584180c877eb8a03f5518247fe5f92f800d0501cfc6a35a83502c87feaa2df2b2bc23b541a7c1f9f1f290cc63db21b0294a3090d02b8f4b2c85027c6412b5542550640f8b557a4510838ac52608b1583fa5ab0a60400631b857522f94238607a94cf120cc7890650f1c48dea4c56eba0aa44c066db05f5a08b00d76c5a2f668317c59e4e9842a0e170695a3a10385ca97baa0c3018a4c11655b (by decide +kernel))
    (k 8 12 0x1d441815a0156a820e0b686e3d2cb214ea6941f2d52c1f8c579506434add4a816c1cd76134a97586d83d0f8b45048f770a34cf9e87a606838ac14c1170a44163d1cd120852e96c6f96063460766830d060315100952e6bab244c147ba9e0ee3d2cb21559508396e0fc7ea208695924290e96e1149429463cd176b8add7ce4a6bb09b75e2d0f8b2215b27250af1b2d308286891301a33 (by decide +kernel)))))
    (k 7 13 0xad00571e9e0903f9507e70498c97d36541c6792ff81f0b91907653588e135c47839e751a56494bfce874cc051aa66f70a2008e2becc1c4fab80c70e2d0e28d2f7581f8de6f9e52d5c0a1f17e9c389cc117ea33fc563c4dca19da2db3d82c8c5204d49e250aeb150a7143452f80cb4c7e34cd00a31aad58822603 (by decide +kernel))))))
    (s 84 (s 63 (s 126 (k 8 14 0x22094067600a2630e62cc56d92a4598aa05165b8ac0a4856132fc58dd54f90402b7c81f4e090dc62a36561ab36ce9eb953cd4d9cd69c75918256949aba5008386c1bc5520952b2dc562b25ddf754b360c202cf1201590d6ab1b2817881f8c2f0f06cab5f292506c1f85cb5e420352f0370a0a9e0f0f460a9f2146cac3712992b5b18120e148787b75c5d1bab09192d01a761c37041268b2c0120f1b799b (by decide +kernel))
    (s 138 (s 132 (k 7 10 0x2d4668d6d991b64a98ad6af33e3953e56574ba3e46542526f9d22692e5684a4c6b04d3a36aedf63953cf6cae9747c8ca84a4df3a4a86606a4c6b065215a36aef776beba547c8ca84be70553cab1ae95494bd1093578db (by decide +kernel))
    (k 8 18 0x62a7608194976cdbfd82873c69786f5e2de64614f06736c0871fada9565b4f99aa061e8dd4439cd3a36561eac1cc9076bd13da9f7d1b8556a51f25a906cac3c6dcaf843c2b8eef63346f11b47d852db2a4d58adbae1d86f571546cac3bbd29920ab14bbb5b5e1d86c2f62923ed595eba2db327e074cb366ba1420066435b323b5e1816cad425e66dd6147688f07eac30550e33496d3e6c346acc521431e30f8a8d842416c1970b4078d06ea3b44601c62ad79503b799d26a0cf9f6681530f46c1b (by decide +kernel)))
    (s 150 (k 7 11 0xe553e30781c401313a02c87ca2be351536f214ed5880b87311e0e4695466c365b4f98204f471903d4d956ad468af046e3c5e0885073460ee41535bd1291c068b864b57c346c3 (by decide +kernel))
    (s 162 (k 7 10 0x22799005e2814b31ba760b5fa91ceb85cfc5298930c1b664e07f28843a97aab5f291ceb1cee40bb590c5a51142def6c847c3c1b06f103c86c8e5108352e956b44eb851488e368300a470a238783a8dc242af8486852e969486b5e2c8c182a9e549005a33 (by decide +kernel))
    (s 30 (k 8 12 0x193809b92a1c10498d862cc28d54e81858d1f005aa80600b095d3da93b255e1c58a42b118a6a8e9d502978ab5f26c113ac8f07c953d564605d46c66b9ceb144f8b6352d5793c3f591f2549abc1e2ad6caa48b5c9848c0bccd964015725f3e02a1aed66a8a47395a526ad199ae2059e429274a551292fc39a36bc1aaf0f56af16c6a5ad22098eec8eb353a3540a5daad7c922b03b66a4783b55560e52302ea375db (by decide +kernel))
    (k 7 12 0x1ae20594d0a49d2955b359439e8daf06cae11690ceb85cf0573af3354a673428400d4b9cad66bc93af13a4a5572456ef7c9a5d8304b6bc1b2b29e66b91817395ac268de4dfecce46b6a5267485c3e871ca22c20f4b52d83639739d6ab840a5b2f64694b5af1f38e46886059a8dfb42952d72379170d94280b35c8f0751b (by decide +kernel)))))))
    (s 51 (s 126 (s 96 (k 5 8 0x1b3a7a7172c7c51edba01cd70a8f12309a0a08ae4856c6d5d28041c3 (by decide +kernel))
    (s 204 (k 8 13 0x1db4d506383aa5a267aa400b9552a591900ac32bcb1ae6c0375a9e590054e103e9e45231db87525a6acb6b085a05d0596e1c393302e1e06c13c7a1a2442efa59f122165b8ac55afe125ea9002e55d74297208056336c75db041240c6058a7bf00a7a2dc12351e3c186935102c336341e36c153c09a705c62a4365a7b8029e0991a8c1327e0c3c4c28f726605610787b (by decide +kernel))
    (k 7 11 0xea819365f92e32a01e3b0cb696da0dc120c9990d01a72005ba98f0bdd0ac68d679646a360158a8aa0f55472a2b65b92e96aa9500f3655ae52870260c9982600b84cff0bdd1285d8f9566e9e014f90a36015e1edf207d382e315219e7894fdcc8d478a2bc361ab3 (by decide +kernel))))
    (s 36 (s 150 (k 6 9 0x3729901d5b5f53687a4c40deaeb458371ce9f64b251bab8bd2a8b25e3c57867b4e7e74018d7d96bc6b6fc56813b5b53352054c8b (by decide +kernel))
    (s 96 (k 7 11 0x64384dc26c96caaaa5816cb275211857a6435728c9cb1e2f026ecaa405e2c811850cd916304ad137655552c0b0a29a3423c6c78db1edf67a8e9834e98d170b400f11c3d2e8b78b65a4f862f267ab0dae0fc605d80a14a00e0ad80a66a03118f3 (by decide +kernel))
    (s 168 (k 7 12 0x8594384cf15abc96f91be894fb591816d9f1a35c352118562d5ca963651c910178b25853654812c7e188e73632adc2c5792a61dac8d96cff718990b33c1a275d16d97689be2a405852a88f16af246d58e724ded6401614aa23f56ae54b1d76e16234b0ed646cb67fb8d0b332660cea8b63db (by decide +kernel))
    (s 177 (k 8 13 0x21a1a40384ce55af92f54948605c21c0a0011e28561945a4c5e76375a1a6c26717cab5f25ea816236c6036d7ad5d0d2ac092ae4c311ce40480ac79ea9003e55af92ef2c0808c329cb1a6406905655b5553ce82695068e9b2d28ce545c281c4b49a8817796023e1d16f178137d52005e28572a342319bb563a1a4039244df548017f90a0011e28569364ebcb1d76f54801f39904cf142b8588478d8e8b63db (by decide +kernel))
    (k 7 12 0x754019267179ed33daf92c1f005daf5af2a02165b265b0c478856436c6aaa79d02e9fc3124dac3539d582947f4ba2c269a50f14f57a5a244e35950e9d16e26871a807cab5f2588d6ab1ae5ce035257b11e285655b01b419480f0a29b6a3588f1dab1b270137457202c2bd4478d8e8b63db (by decide +kernel))))))
    (s 45 (k 8 13 0x8cd1e54bff400b98ef201c7ca2a0c0c09e8e1207c1f5200c643ac99f400117b3fd65ce67f882ed408633ce1fa255c703518e69ff7789ba205c1e5796070b4382f9794798ad1ee4ddab49a05c3b06341a25e83263878fa7a1b9125a9d4d406ace101c7b5fba98015bb05c64ccf364a7316332f142b61924a695ec9b01f06917f91fc8933d4764292254f0e872a1403d2d5347b94578aca67e972ae435f1623 (by decide +kernel))
    (s 72 (s 150 (k 6 11 0x220a6bb86491afcf57158adebe0ed78d716494ac15419e45a3275da3cd192456870f71b35a31d2a7cd430e95c603 (by decide +kernel))
    (s 138 (k 6 10 0x8716cb497f91cc564cc1f005d885a1c350188d72002b5cc23926715cab5f25ea81760324bf45a9d9a87300235c85763b556a2a233 (by decide +kernel))
    (s 42 (k 7 11 0x24871a807e2c970b63b5a5e188c29124871a805e2c970b633481255864046b90015d8ef1fcb500b9264f1d48478a15d8ccdee49295807c91679e24a21a458e69fec40a00ec76494bd88720322a2dee492958e406f922f724a95a24580b7dda952435666f72494ad122c140793ba5da33 (by decide +kernel))
    (k 7 11 0xc71120ca1ecb715cae03125b2ddf5445200bc4d668029623c50ac46952c70a22588732660d96c499c97aa400bb52480e182a7c8c46236c6b90aec760a87e562ed40a47cb54b4c349accf4a8f0689d60a87e562cf361060c1205233a49a20cf6572c298763b24953068d6134b3356492a0d125ab15d924a98346b09a599ab1bd924a81346b24b564fb46745b (by decide +kernel)))))
    (s 27 (k 8 18 0x440f8b8c1096e745a6f424190df1aa030413e3218fb4ca9c16188edd402377560658fedd6818a501873a543e8137c7301d29148b6a74a078ad59a24cf538004a0f1824319ae753c29920c133d8623b21ab9e253c8ee774a67dad28c8cd15063fb5ca560d03a522916acda9c28951d033c54800c398658e07659591892120e2b266891187265a1a2a31783293341997259ae9fc44467a9d17c7098ec60e9e76e894a0d1707e315804302f5486e4028d805793d816ae7c9fc02ac10aff2e48be093836a04abc9dbad0818242b5e6a921b2a2d4ec3934bb4c00d867b411ddd6fc8217802623 (by decide +kernel))
    (k 8 16 0x442681689b184d92ed66b808d10015ca9ac84a6631b1e2c1c20c46c35fbdac1b73edbaac3c6a0c99c205e2158ed52e023b03cf1861b2dc572b25a205d8659a11ca52800578e0d6a01689b184d92ed66b808c10acab709356065d298e72e3078b21078d8db9f6d75608357c08eee749621ce2899815801a378514ba97011e2158f3b1dcab108216ab475a39ce0f154e0471ca8de9c05ab61ab3 (by decide +kernel)))))))
    (s 39 (s 126 (k 8 13 0x1aa40ce8ae5c7d014c395e3f14520c94f24465a67c6a33560807bd51378580b30ac54016032da94e2c040ce2ac3a533f1c76bd71714834499e99f1a8e1847bad1332da82b2c3167aa400ba50ac0787b856501a3702a4395e399c29526006c3f532f0a3567ca8a05b90264b74640c72bc7338530f73152a4b4c7c341fa994adc6d33e351c2552c732e978e40c65b47841c765a946a5a4d160120c0799b (by decide +kernel))
    (s 36 (s 168 (k 7 13 0x1d4c0a46b6d92212e01cc86f06ad1a2db014d95eb7ca571620c535bad4b0184d7e5df8a34a4c26a93ab21a3474d599ed6a3f154e994d3dff14240635a5928d611a54e01cd16d80a62931a339a81298a96037aaed9ed6a3f154e9ab31edc2c5c902e54c3e55291acdd3cb3e0c0212c1ea903ae8b72a8a67d56c7c40bd5625ae72b4e355fc852470d0e1e0f1e075b73 (by decide +kernel))
    (s 150 (k 6 11 0x157515218d6dd4c12dc3817656188c54861cdd44180a6caf592b5e2bc3d1a22a7dc7be8f54eb8ca90b1c70916e9b2c88197aa8a6598d8603 (by decide +kernel))
    (s 195 (k 7 13 0x8472c5d64f2a5c8db225c186d9a5e18960fd48e75f2e0138ad3a5149d89460b5e0a55c071f25a89409a0cb2154345bf0f02cd9b0cb61827de72c3d18f394e215a25a8478a4dba502c51185353c592d9499fa953558e162ecd02a61aaa9f2359a47fe2050af07ca473ae8b63db44a5752e15ce87544248a874688d718ff200cb1ae1b73 (by decide +kernel))
    (k 8 16 0x9453241435be4d1f89508b120e66b80b2830a6ab2902e1bd7b961a79168ca6a9f27e4b0e46ed2938d5488eb01f2c6d0262b1e0c60f1519289d438c5ba598cf94c00ad861915c272fc46d361968304fbb0d18f3556c895d6d912eaf06b0da2f10a70f4b95a1a7b5068e9d16d8692e14d1091107314982ca0c29ae746caf5dac9c15c674036caa956b35abc513c0dd44057ca20878bc3f20246c3c6dd67102d4b556b15f143408470a15e0d13ae8b63db45aa5c2b9d0ea88481a0876c9ae31d281ccbe1b73 (by decide +kernel)))))
    (s 45 (s 150 (k 6 9 0x3000bea907105ea9002fd4d48649016bb35b820a9f2f39502623f5329581adbd50aac99771b07c6a395801de5267b94d6caf5b2e8d66bd198b5ec884a98c06c3 (by decide +kernel))
    (s 132 (k 6 10 0x5255cd235dacd5148e950356b9e263c962b854af14075922e8b6492a0d2e78a46396adb9e254051ac1d0d58f3 (by decide +kernel))
    (s 168 (k 7 12 0xea418f3a649d68cd215832571c6445ac0d06ca678772c994d62a03d0f4c34583d29268540df380c68b90506dc2a065b0c26f9694aca901ac3988e183f298f942ac41743736c12f311b2d1cab9267c8f1e18361e36c7b70b258b31a07c8f1c3ef355ad30f5481d669601583a2dcaa26555b1c0873b7b8d976faa3cc8f078b79e1ad62358e75b73 (by decide +kernel))
    (s 204 (k 8 12 0x146468b16c9d18a88c192a9d111b8e326045ac0d06f94a552d638966f121896d6c3fc81e0f4500c3854aeb2a42dc2a061345bc958440b3194d9a0a00c6c07311c30749a881615620b04a031836bfc5799011a2956059be59ddb01ce46c3c6d8f6c76c9f73274a78b8edabcc1ed6eb27c0cac3aac76f1d6b15e39d6dcd14c0264f7962c460993a8c15c6693e68c73076a41dff65439bd2a406cba3618f3 (by decide +kernel))
    (k 8 14 0x4588e817c60d13e68c94809dc7193dfa8dcac85ab881a0f14b3359299073657ae737f8f73e52980d9746c3f5a12a8006c7450105c2a570d28b30a818a408c6b9bc8533501e360883988c9794c6ea83d48705bed2bed7f9b69f2f3202355da9cad55357c012cc044246c3c6d8f6f9588eb44288c1f282a9781060d0d652cd996150e8c160e64144361d16cd5163b84a7b98a9192e915e35da244947093145ce40e45c18f4ae332db9f2de7062771a3149646a3c501adc1281a0c36de42f586d94b36d9b26e6678568618f3 (by decide +kernel))))))
    (s 72 (s 132 (k 7 13 0x14cde4a35ca913562b4a9924a8691ac26e935745b251bda8a8aad4892a6aad454ccdaab5152f774bb251bda91254edf78ab35a9a24a9d8ec9254348d6b96ac9254348d6b96af3f6492a1a46b5cb576fb556a6a26d81a5d8ee8b6492a1a600d6896af1b63db5cf110d6a4ae548b44893500cab6aad42b4a98f3 (by decide +kernel))
    (s 150 (k 6 9 0xaf2e011f264f0ac5a8cf2744355ba6a839071ba8141587dd401f30268e546fe01df4626800dea576f62c5e1cd6c3 (by decide +kernel))
    (s 204 (k 7 12 0x528762e529b34a5c8c5741d76bd3df9f008148b03c19a484a4440dc6891bda8f3379d247c186caf5c7355b2917c9526ace6810891d8f5b511a249b6aad5888c0829a9e2c978a4cc86d8f1b63db5ce2f16435a92b1c82c8c06f922ff22a05d288f8655b (by decide +kernel))
    (s 195 (k 7 13 0x10b122a7c8f1c40baa5a6192b039fba91ef178b0ac1a275dab509c28946f26dd28122d4230a6a78b25e2933f52a6ab1f258f8816a54ab58a91ff882b0689d745b1edd281e945b873a56ae1c02f164b85b1fe402e784d6233c85655b4523dd9d242f164bc553c46d167425d5f90f3 (by decide +kernel))
    (k 8 16 0x3d5d4976aa744dfa23a0907359a1ddc8a9f94a81cd6ebf98a418537adc9168f92c785152e478910e301d2e3250c564cc94c2357b0c598a816b9c4399a80c47617215d2ca499d28b31502f16c78a5459326190118a5a82bc6d8f6f97958bac8148f102bcd0aad874ab58a86447e02b0689d745b06948016d5c7279002cc08399264e4900a5f01182f8b1e2c96790acab67b4868b039e0d6a0170bd79510a2b956be4bb0d925f87294062321ad4158f3 (by decide +kernel))))))
    (s 132 (k 6 11 0x556cd83df8d12b8f4bc52a4d257395528df178913817022541c562a45a2448946b15a53677b42999b5603 (by decide +kernel))
    (s 168 (k 6 10 0x2f3595a440b62c52a7a0eb2881723d53add5287bf85cbe212c1e2951085bbc50881b8d125a1a32489c01872c2a1501dde80196c3 (by decide +kernel))
    (s 150 (k 6 9 0x1519a4b70e04c47ea65279562d475963ce886ca4b70357a3c58041c60a14c7f9514a98e5486c3 (by decide +kernel))
    (s 204 (k 8 13 0x5a91f94eb458b64e8f96c29e8359a4bc5c2e58960ce6c55810e36563fc9968b9521a24cf31b0d5595e98e6ab55959af848e73a5c1ab1522c26952c6c9aa94855a88f3b6896a26daa828535644d4e4bd4a9aac78db1edde42bc9d73274a63973f6d5e60f6bc7032b0eab655ac578e75b73f5054f55aa7dfecabd571ca833e7591a3501813c5894e390241d56734082b11190c468d725ab7cc8cb20a65f0d8655b1dad7dff4abb5d3b8407cc55461dc12a0d79827c21eab2514996caf58133ccad17e4aa63618f3 (by decide +kernel))
    (s 177 (k 8 15 0xf525c8a14d923ccb0e643546c51969913c0e6b051ca8c72830a6caf5a8de222d1c32744c30dc22c0eb01d2d3ee7b8572b0581ba857ca2086335b3c2468a67d5674c3064a289b9298602cf5480163360ec0084047090acd2d563aed8f6e1c3e2b975ef54c31cf0b0e324d169fc52b83872315239d6dcf950e0ab404c5a3840523d53ad66f102b96258364e11d19e402b430e8b75b4d74b11ea1c58ddc08470d14142a07c5924a8d495a2992a98c8b464e74e17240c30c0655bc5bbea9f8415d87e1aac1541660e835e6ea4a833e78a9e170681c01305f2a067e8618f3 (by decide +kernel))
    (s 138 (k 5 9 0x5d553c2bd5704be1467ccd502f36c982ae1aac16554680099ad95a2d8a54c6c3 (by decide +kernel))
    (k 8 15 0xf2b7a207e148f54289486ca65b0e72b42de736371f6dbc85365aaf060903ae11c8e40b5a62c153f0a47aa75c2e7c294c4b062ba0289486cab5847465b0e8b74b809bcad000c71674a400bc50acd57b9009b2795e1b0c47ea54d56315324af2ad4ce84a35bd6363753ee6abcea9b2558aa021fe66b43d0061e36c55ab84dacdcaa533a128d6f433768d323b1da6c769d69fc4c4452b81018e1e06db9daad31e3354fc291e3eb55ad6130e948fe990af8b074a7348675d16c7b7134c71ae960a57f2535df0d17d607c5c24c1112b1da2730459ac2c1c9d2c83672aa3a53ac0655b (by decide +kernel))))))))))))
    (s 27 (s 195 (k 8 14 0x45252da3c3a22603257ef96d3e66345f398c182e3e5e531dcdac81f23bcc82a3adc00c8689895b1fca90cc00d87ab81131da8f304964b703025ca6023ba5851e63fb0517872596792c3c14a3ce2b2665b5158609318b315b1ea9003984cd0f1816834549adde07a735d3cd5b90701c295f8d121cdc8009a45ab3064b5cf11158ccb5ce2f178c060030ad460984ab80790acd6b2e20614bccd487cac78a479834004d16a7fca5ff501cdd66b44c00d8623 (by decide +kernel))
    (s 183 (s 132 (k 6 10 0x36566b06a3f4f52f9347890e6c6d66c9ad141e392bc51a2090262391a24b345953349100ea3b2441182c0f18d7092ebca0a9dca4cfa39abc9ed9a0bf9560b4c8f360b48980dab (by decide +kernel))
    (s 96 (k 8 15 0x16b61f355029419f386ab3575c1af325f39510c5327a05581867920c7c3d964e05ce5c76b76f4a5560d94eb01ab5c32565f16588502c111a975db054382a9ec5d654a4689d68a385d52d1d30cb6c54e6d3f5f90729f182f0f0745bb563dd4848ce99706ea45e00871a21c9ad0f42a0361ab3e593a387d530f5481d78ab5aa58b0fda5a71e2a96ad1787836e609c546ca7df46ea45e0087192a29f38502683fcfad4edeb400618f3 (by decide +kernel))
    (s 177 (k 6 12 0x424b60e4b70386ac2ac37eaa7aac12e09506bcdf207d3b8355196d3dd01067ce57c21dc013d5b3c572b154a41be5c00c86cb4392accd14cf7192e8d935951856c3 (by decide +kernel))
    (s 204 (k 8 14 0x1169ae0daf163e0aad13075ba8b702fc8011d852ed56b64e026f1b4184059a3e00b048578b6a05231190d6ab1825689be2d5101670a400b04856334862c311faa65abb1e36c7b78b6ac58290919d3a88c18cd83b5100238e543bbacd7a1ea54c00d86acc7234aae7d2d55ab8b47c4de54f4b5695fe446904d021057be1ba88a531916b34e8b3488d4c38f916724154ae046032ade3cacb55b0d16aad2d8f6b71eab82075b2ad6b3408150961e0db98244f8a8cd36a7cf464aa710e3c53ee040533f440d06cbe7cad16c58a63618f3 (by decide +kernel))
    (k 6 9 0x3d4ca54298b539e4e8868a61408c1a26751a37bd023c31c0f464ad44008e365212a1cd96a89af43d4aad7217933c818c06c3 (by decide +kernel))))))
    (s 132 (k 7 12 0x124a8691add481f09344bce470806ac868d1252b55e2c16cf028ae1488379e75ab01e2916acf962ff5f0412b5c8e4d9b535950698b55125cb56036cb5e45d16cd74f556a28db5c5d28939257f91bc4af6880a6ac06d96bc8b2adce4691254c76cdf45a78addae2e47aa01793424d5b73 (by decide +kernel))
    (s 204 (s 126 (k 7 14 0x8d6cd97f4fbab0a58254dd7c48ed569ab0694c7c941f0c76a50eb1e155ad4377fb0c40094bb1d8a8132b0ed709476a83c6da2d5c5bf6da516715c90215dad8f12a7002ebb629ba53ca80e9e452304a92d3577902400b0f8781b (by decide +kernel))
    (k 8 15 0x1881f4b276a11a25a89b74b4a40470a400b1cb5056d4f164b64d5133c5acc896a78a54f92d5b5d8e5428855ec7715939a47aaceb1485eb0f9aa0a5d9edb0d459b39a2086a5ae68fb0a7c86abcf0f06cab5b66c29e5444f0cc6926ab918175db440f63f954fca43919d0a88518331a4008e3b8eca873e55135e87a84992d7206006c3567899f57b1e1b12702d16e3636b71ecd750a64ba30e3d60f1782d62bc73adb9c38028d528029fcaa7dfecab7571ca833e6ca344b859a80c09e2c4a74155a2dc212c5c1d00c8639dbc92024649d18d500dab1532a0e3481801f0d8655b (by decide +kernel)))
    (s 96 (k 8 14 0xb5b0ff2a0507ce7384e7c0bce1aaf94aff04345c055099a91b0d163e1f3971d66a8eb3c91f43845a22c20d4b9ca92d7790bed86f14b360c12c1ea8562c5e38c90c0baeda207b1eea4246740be2070c1ba811c6cb2a1cf44d3d0a80d86aced5940b63c140f23c8d13ae32078853d06881f5539362d784c32db03c1e529068bc3c1d16f92c73cc29091816a962da71eab82075a64896b9cc2c8d32d5a2f0f06dcfb345a79e62972039ac93749cd73379148e52d4b0d5828386fdb (by decide +kernel))
    (k 8 12 0x18b129f964f5962ce8868a9ea356b3ad18ade446a3060d9f6094621c6caea678732502e04a26bd0f52ab5c816d206301b0d3260bfe4ac0c6562a22cb84b9222206a932d06a358f25e2d288946cbc7b94225c27430e860b273a70b984c969ea90f54c6c301d8ec16c0121c6689612d1cd2005b16eb87a205c8f54eb754a1eff8a172c4b068a45d152bbcc0c94808dc68fac2a0cb0e7ca826b95239801e849bc77ad8751b (by decide +kernel)))))))
    (s 45 (s 96 (k 7 13 0xaa07c1e131a2802551c1669c14186134e823b563e40a91ceb751183f4c00488dc7cb07304911a0e1c064898d875db548023da99e068f94429e8384c1930c14a7e7b980560e8b6abf99bd7345a9246396ae5786dcc183d1026043b668008c9546093230c3566b953c56d148d382a235274f18d63954a936af132a2e18f3 (by decide +kernel))
    (s 132 (k 6 9 0x59b47e9ea7b66f3b59b26b85060ea319a04202391a2688a9c2881ac183d812813aca0dab (by decide +kernel))
    (s 150 (k 5 7 0x440fd52004d1710592e1ee1463b58f702304bfe898f0425101996c3 (by decide +kernel))
    (s 204 (k 7 13 0x1a107eab82004c0b170a339a050741e353b19ac005046aad4534ea46f95ae1b0d93809be2440592e298c598510d6ab192400504699e543c0e131f2932c41669c12186b97e297baa023c6d8f6d72c7f142a56aad424037c916736140b11c32ade3b993a5319ae7c1b5e381958755b2ad6ca75b73d5702be79581a8ef35382800477983a0db2c4ca63618f3 (by decide +kernel))
    (k 8 15 0x11623ad179c182b8d1b57103419642bf265b0e1264820ef931ba9082d2681580a618ed23f8257b11f2a1e0f098c1d3a82105a247f2bc2375ca3480e830f1b63dba5a5d3d8be21503c470e152b1510459cd0a10035cb1fc40bc39ca560a459cd0a1003726881f8b2588db18215d8da9c140023d2d9e78a152bc51201f2d288f878a3454e045e06cab6eaf921e8050260ed60e839521a0298745b655a63e1c20291a275de7064a21c70983261b73d570088c954f6a31abc91a8f560e83d50a32618f3 (by decide +kernel))))))
    (s 72 (s 42 (k 7 12 0xbc870268700bc592e16c70b402666b11e2857e94502dabf29a459873c592e16c6088c56e905763b05e3aaf17f933c8b24a578b86003566b9e224951a92b1cb548019cd8502c470d12a6a22f336b99cf16b99a4af14078a45a33 (by decide +kernel))
    (s 30 (k 7 13 0x6a75365408f74a5fb250057b95c4061cf14124cc590a0585628558e5500ffcaf08f0f70a41b15f9a4a4d32c0c1aed54a975a268799b24952d4486b44b568ce96e5f8c1e811ec5528bf64a00af72a003990757375d2a506d319aec9549a268799baed9a7c7add699306bba06959be35cdd699306bba163b21a34896ad19d16c26f9ed9ba523f33a02c7107bb95539a80c39ab3 (by decide +kernel))
    (k 8 13 0x16b89d22c133961db6c120a967cf1c0c146b49345960920046e30c9ac9765f350ef144cc95abea87316688176172158223b1d9e7970a47cac3a55ae548ffc4158344eb3cc83af5c1f66830ec76492a1a46b24b568ce8b629d43c56b524b85411ee171747d5867cb14ea1e2b5a925baa01047bf5f1a3abf2b1daa8e5ab2a2331e78b37967df8496a6b34d711fe6949c4d2525da91a9d5ab3 (by decide +kernel))))
    (s 150 (k 6 12 0x315289be1462e2c5e1910290d0c255c781b98290d00b83718ac321d829025d182e0c15c6235a89400d6c31edaaf0e3d193b86003a5c095aa91655b (by decide +kernel))
    (s 177 (k 7 13 0x29a2126ae04348b21bc1a879e0d25cc34af0eec923441b89b6447b6e7f98a26e4b15aa1cc59a205d88499056ab3788ce6814315c958c50ac40f3c5b07ca85617e44ba32488d7251a86dcc877ea2a80998a8b36502f16c72a342349a2c440bb12af415aa88f1b6891ffc853858a747407688db98f6c94158b4b052bff0d57871739209582917f916e14200655b (by decide +kernel))
    (k 7 13 0x10de0d44a1c16f09305915c94281763142b651190ee1618792e8c97cba0ca2384811ef16ca856164ba325f2d7343651190edb98249b8b21215a3e00b55119a5aac7ea47f14e16cba3f2a0ca236e63db252a1e74b84415ff86abc38bf5f0958a8822e116e14200655b (by decide +kernel))))))))))
    (s 63 (s 54 (k 7 12 0x8586ae24112760420d4b1523f2586758a8108fe90a6196746b592e9dcbd3044302f1e5a0a0b39ba23005c562a218bd5a39288f862a45a560ed781d0dfd9d2b2d824f2436b0552e468edeb40aa5b560b870552ec6e3 (by decide +kernel))
    (s 126 (s 48 (k 4 8 0x9241ff4830926352c92d4db274dd3637a (by decide +kernel))
    (s 36 (k 5 7 0x8926fe27ab523674b20e8aa9761eaeb6ca11d3 (by decide +kernel))
    (s 24 (k 5 7 0x55c0263462a43f530c385008395f0a3 (by decide +kernel))
    (s 45 (s 33 (k 6 11 0x2d5d4c60c0bf30a44d2bd303a498ed5d5060c0aa37aa410516f277e9809409082fd5874931d76d334931fa986182420be5aa5a84094ba8de66f945586a2efa845982d078db (by decide +kernel))
    (s 15 (k 7 13 0x15d14c4df09b60736496a0d6c9241ba50e7ab5782269501131857453137c5239b24b506b64920dd46d974ea055064a43a2de4ec183d2a07ab0e120a7990c75db8da0c12152182d12200551bccdf2826186a2d705dfe9f210ad7ed182d078db (by decide +kernel))
    (k 8 15 0x19e937d11cd96480d6c9241b84b1c88952b03a498c53a1dd14c4db44736592035b24906ea370bc34ea05506428b793bf4c125430384b0e120a7990c75db2c81e59848182aa790c16891002a8de66e32042ac351636d705ded0abf4120f1b76aea8306054a1c05abc28226952b0344c78e1ea96a152c0aa36cba7504316d920e8b793bf48305a54303f561a263aedf29668419890a90c16891002a8de66f945586a00bb4ff23ca43db65a0f1b613b (by decide +kernel))))
    (k 6 9 0x2c0141a6547498ca0c818d1407ab0c141a65460932e80818c3f62ac1c62f0d1c6509069951daad0110c6f74b4a0385824241a654709053e3264cc643b (by decide +kernel))))))
    (s 138 (k 8 13 0x9b7889be236e9e6d1643d26ff9ed5d3835a93ecc942990d70922f228beaf13448583454a364186b3a7f905f198c3ca814af8c1a8c1e017b0e1204906782d0037d92178d070962e0accc154b71c2098cfbc2af32a61a318dfafe7c4298f07899e050b835183c02f61de6419e19f1a0dd47688cd6a900dc70983ee092db43f0bcca9868c9364a1cf0630fcb8146c2f320cf54a178d072aa7116a03719a4576f621f38cc05e6c34661b3dba5893a77419124265d1679b (by decide +kernel))
    (s 150 (k 8 12 0x1eaa2f28b4c01643b563d68eb464a6723e80a61c2a86c8779a11ce548c783a5012aa30488dc7eaa2f20443e5625a3ad18a91f40530c158f2489d4b9ca918f074a01422db3c23718c6d946fa21afa25e68d64dbc4e26e86beaf73740937c1dac6b526e985038d674c936ea2a0445a600b219e7156b3ad19281fe7e511a83183046688e738146e3f4928d761e9131fae0d8661b3c9d11df3a384b0c154f71c2a88da7902c46630679b (by decide +kernel))
    (s 162 (k 6 9 0x3d58fc93ac574f2935a24c420d4b348531d36b968d6bd5bce913c60b01f263218172b518244a27e202e155688476a8362db2244af944e45d2a0548508f8783 (by decide +kernel))
    (s 60 (k 5 7 0x5e529873c9d0a5ea4605d2e0aac06ad64993d86ce97746b39f6ad4b (by decide +kernel))
    (s 48 (k 6 9 0x31739d3ad862cc0c12c18263b6897b0834446a5a24068d6b5a298f023bd20c0bca76a9f385456e56a80c10c0b (by decide +kernel))
    (s 36 (k 6 9 0xd792758ed3a651bf6baa4a60e9588ea132302e926c5ae14c61e14b7e0a16837cb14821c640ee3151beeac3568d4b (by decide +kernel))
    (s 24 (k 6 10 0x62e714d51d7c9623a4646059e48fa095c8b7e85ca241135a0c114a0c438d4b9530a4b5aaa66ab35ac50aa5c8dd6c76a6189abe51391783 (by decide +kernel))
    (k 8 15 0x3173f24ebd570291220d4b7510628685ecb30304b07d92205a6c1ad6b11ec294ee29c856010c0b353a05ce290bd4bf2cda3f5104352d16989c91c6f52d6b94b942608605f264350a8822c56c9ec78333d9af24eb05cf2b4b368e3300c0821a97ea275061d42f74bf2cc0c12c1f64169b06b225adb260474294ee29c85486058aef1739d6ab88cc86a21a971b4182912f07d92201a35ad7293cc9c8ac60dca324302c6f649556aefc1adc6d20c7928d9d361a63955a98ee85a085bd136c268df6ad584d3dc57b40d4a5fff242d49ca8df2495450b65f5643b (by decide +kernel)))))))))))
    (s 51 (s 126 (k 7 12 0x1ca01d2178061c29928d14016d8065f841caf84c90cc7caa01b82c732cf6dd3d60d8c96814af81260d8d072be0818c7b7d904498a6f369dde6f1e4ced64090ab454f5ad153cc9f65eb24df2893720ce0ee44942c568b1592c16bd184acdb693516a9f6b529230449956b449ba327c4f461b (by decide +kernel))
    (s 54 (k 6 11 0x8d33c6f4573e96ab07860f9457b55d2f8659654ee0c81f17ca4a838acb30281822c368ad32e286f9489284978f842c07ea4750898d2b (by decide +kernel))
    (s 36 (k 8 14 0xa56bc18be4899ea92c1efcf19298218160a375207c20c4982d5015c26460e84a443588d55ab94640d6305e9927463e536fb554837ca53ac8158e150f89d3110c956b460ae352d3357f646a478910d582a8b18a91783aedae406bf36cdd1e5288f6098ed6b062af1c480f10bb5141893818e547aa40170645d16c46f2d94578bc5a2959ac0e1fed53f64c76ab0301ce5a88188b5668b7931faa27064b8588cf3e704cb0a51965d4cb0a61826419e0354033c68344a85eeea0126a0cf99530d1c28a5466b548063b402f785a018623718f3 (by decide +kernel))
    (s 45 (s 66 (k 4 7 0xc48ad1608d6e5094ee890663565034a (by decide +kernel))
    (s 30 (k 7 12 0x1d6841f2a142b4a807418694e9450e05c0d268158318668973c0886b11a2800f83a2f843a882d26d8440b31827d64609574186494e21f4489803588f1b64a05044aa3b1ed3e038265b0c11bc47390040c6acd160f4a86072a14a901b0e546846334c7fa5abb580318f3 (by decide +kernel))
    (k 8 14 0xf6b50d2cd40c57be3b292468736aa4db01aadd457c4ab74958248be5839295ef8fc4498ae166f1a01a56af290c8ba2d92817440b44c6bb5880fc224e0dc08d1294a3954c8566192a1c00d86acc56a77252bdc3e2158ad28946f019ae822c79d67151be486f95ad182b8cb215677ac5102654659861d67102c920c74c0d4b9c8654b71a0d154186c8d08f07cb17ca78b73a5b175b4dbad2880034a066f062a81f03e1eaf290c8ba2d92817440b30bb406b1607e1607023249b701bb4b5914ab8d87b9224a51ab35c8d3d2cf55a27a2c110cce111014b61aaad4d8b5cb54a8d6631e631b (by decide +kernel))))
    (s 66 (k 5 9 0x2cc5fa50a47f12c46d93cd4afab550644db2e6b4cc96ebe5e2f0d3b8f143 (by decide +kernel))
    (s 30 (k 8 13 0x20ea930eea33d35c2391a6554060a45957290c80fc7894e50f541f1855d6398be489ba2ab48b4719f1817099093a55015a2673f61808bc4582dc9c08c326a03ecc8c4963aed8ad02f80ab16862b7c1aea02dbd9a6394847b79a0726c14e235e191253fc89d32a33ddeaf80abad599a81715c1955015a6bbc5016decd31ca4d223dbaa03ef8b0ea8a929826f3232af07bbd5f015758f3 (by decide +kernel))
    (k 8 13 0xaaa6bbe3c36515924af627af1cdfe4e837936c06ab7495f678be5c3917d9e3f966f8ac16872c0f87ea95bac0ec947e6b0183a72045d16c46a29aff86a98aca6dd7162a95829822d1649d68c54830dc00d59b29affb3c5aadd45694a9ebe84914d42c07aa458f324c0b562eb2881723e5aa618e4896b45e521b03af16ab0458306cf0801268b01c846e3548145fd98bc26e97c4c5a295bac0f4dd30df1cd603066f0672c0f86cba72045d16d5317f652beccde4dfb5dac06634d8e387c41348b566c35a837b0dbad73c58add24e67b76f322724b1e631b (by decide +kernel))))))))
    (s 183 (s 27 (k 7 14 0x1d983a771506745a933c26c0c6b2533c6f4542dd24b54b82b2fd267ba4440e838f4bf4c043e26cba0c9803cd92a99ae00168ae38ad160029e77c40caf6a913d05581e97c32ca14ab71a84aea07c5bafa46ac08c1240c645ba98c3c307304305a15a570b8c54cb332cd86528b7b0a858d7a5eab8b2d161f1d295e3799663549106f81594ac8603 (by decide +kernel))
    (s 3 (s 54 (k 6 10 0x99151501d7fe6b4583c09141833d540a78385a648e05c0d73148a57aac006b58283a35dbca63219164a0b4325602006e36cca8d60b60694a3 (by decide +kernel))
    (s 66 (k 6 9 0x177d22e0d082d1586aa23a4b502d1acc7094ee79304019a26bf63f8001ae541965c0fd52b (by decide +kernel))
    (s 138 (k 7 13 0x11903b9f412a0d33014679a261aa41214c008e1d3b9192ad178cc64a4bf53cd6f9689e262d56cbecc2990d663055145866f722b64bba8585318d60a628b30d8adead23a5d567c70a2cf37194a85440cd6b15130d52140023874ee465e0c63db (by decide +kernel))
    (s 150 (k 5 8 0x11068417aa41c01302ac9e40bc0e04679a220898d864b4494a3 (by decide +kernel))
    (s 162 (k 7 11 0x628d02a9ec5eaad6eb87a205c8d1481d6a35f255dd5061b2418a08b06abc3b3c59278456493a0d00d281d39022c3364a634e2a43ac816011a8dbaa0c3f4cde0cecc0d06d951986f93230f84c9c0bc794482106a59d4256b05aa08b0679b (by decide +kernel))
    (k 8 14 0x3a8141d2815105929a4074186934580560c6235ab991d0948a686b11fa52af2a1102e066a07a0a20b3ca9eb47580c708edc1825c62315a6ba4f81f255dd024c50d86a9e3a2d96dfc22bc5127e54b9106b01a57678b04d844c645866d54aa4107d521b419030e29344ceab0335d8ac0f1ae4e943dcdd63dbf4a55e542205c0d154416c944ebc06385d706e0460901b232abaa0c330d9a9d0ed91e1f4b559e4ea40166a458374ad68a013283c5318852cf375db (by decide +kernel)))))))
    (s 54 (k 6 9 0x3a877054044e965446632b84ea4af1106b89a8580cb32485430cecd6a11139ea40e891635ea40fc4440ce060b870a0409010d2b (by decide +kernel))
    (s 36 (k 8 13 0x62eb8a0cc8a0bb5c0bcc16bd3f30530e5d2c05511b8c2694640d634ca2638d982c25f98263b5ae1038333db740f01ae063951e2993869c54460c811745b464f87e2c4059a7c48c4eed316a5f291d81d68b5496b05ab4a05441178345638244e023538008dc75dbe58bf178b452b3581c3648305581081a8557180d548b56689339e7d40bc0230466827ccc7a364914061a64d82a940ce5606838535a0310e34581a76cf8c2b7200cb518f3 (by decide +kernel))
    (s 66 (k 5 8 0x3d20c1695aaa0f28321032c851930f66d91011a24cb8a47835eae039ab5b5663 (by decide +kernel))
    (s 138 (k 7 12 0x55b8fd9e0b4583e0d446a582cce147688d8b874e65e0c7d925fa9fe5b962cf68df65f6468c60aa28b0cdee456c97740b67b14298c6b053145986e15eb826a2352c1667b91cf9466a3178b0a3598c6367b456c949e91d2eab3e3851679b (by decide +kernel))
    (s 150 (k 5 8 0x228ae383c94c01302ac81607023e5caa089801b0db294a3 (by decide +kernel))
    (s 162 (k 7 12 0x628d02a9ec5eaad75902918a91cebd5201464c35cf131e0b78644958355e1d9e2c1781281715924e834034a074e408b0cd829281717aae9fc4c5fa6870e1573432200d281d39022c6360b202fa558aa51aec97c6aa749a227413375986d19187e205e3ca20488352cea12b59e416f0c892b0679b (by decide +kernel))
    (k 7 12 0x183d2b9545a8120e068a0028c986992cd444bac8808cf2c16913833a31aa78fd9e2c14c4578a241a01a50ad805c191619b8ca572a8e541c0d92754b7066385a69a7d9f053544cd87b9baa2a4ad0d62330d8307a572a8b50241c0d140051930db24b956cb2023b560b489c1aa9d66318d8ed93e1f4b55be64016b58b2307790274a0c429679b (by decide +kernel))))))))))
    (s 27 (k 8 15 0x16cf81a241103a1d9724ee0ca2d481733c46b520635928de8a85d175fb3a689b9d97a5b16497ed0093036b4571928171592f660ec5928178b0771f17a943a3032487743d908f958084143e192d0d5206322c570eeae3152185257ab8a9966659b2de8df5942f4bb2d5c2104347c327466301c668e04c114c9160f2278d077b60eb9f1ae788cb0a5192a149506cf01adaa49775b602d38a9dde48be1ec19053f4d94d7ca09022fdd0501cc470e9f0192e62bc640c64b5698beaa08cb8d4bd57165a2997831f2c9f12345582df190c0787b (by decide +kernel))
    (s 126 (k 5 8 0x1ca4a42d60f7180c10a61a207f083fcc04a518254f3212b041b24088663 (by decide +kernel))
    (s 36 (k 8 15 0x3b2456df5cdd35297891253c6e9eb8cdab8c6b09a5190358f92c7c5880b854b2cb0625ac1d38204433aef20480d69d50d460e8b7e371aa3a1adeb16425309a81a8358f13af79aed664f4b85ad4bd4d2d0d12059aa9f6a433003b573c041e2c8b0a3c6d8a820cdf38207caa3a53ac045dab51916ba2de29435c1b5826abe5b075d25a96bb4de295d54eb841b9128aacd26452d554f6ab5326b5e06cdb78a9cf209d6434dae4b79d68c52f4645931b0ef2042b435183bcd0b50182546e3566334f867d382e31561b248a0025c623bc8376cd938c14490341aa8509bea43a4e44ba2518f3 (by decide +kernel))
    (k 6 10 0x233500936a05b16eb8782475005c8cb2aa2762d6b053207219d72b07bf2c22b96c3750ee2a8089c0a00a614257834cc075f1e911d0d111b078852c06e3 (by decide +kernel)))))))))))
    (s 96 (s 138 (s 63 (s 119 (k 6 8 0x1738a8300ee344f43d1f2880602d0fc76bd3dde02bf50db07c8d95080f5fe4358eda2c4719a212ccb (by decide +kernel))
    (k 8 14 0x1984c68c49b6d073aa81f4667b18a807392b8da7f81e0bd1b02acd7f30016c1605a339a070a618e6448d91a701a0f872929c147b46fe0a36bf7075a0c9928bb2336665b0d4d6fcd701f693199e83150cb548d5287993b1ea7b60e8732c56e4e33fe2d36e04c06a1c08c38085873c1fae516d6184d3a023598b6daa98afd8251837ad087a8c15bc169b4d461d394a1c872334f621b71a74e2d551863818340121350fb182632cd92a1016458a967c0918b5e8c52cdf01cdc1e5f8458ae143c55040e80a5074dc1a1e2b828659be9b94aa4d8e903466198025e8dc623 (by decide +kernel)))
    (s 171 (s 119 (k 7 11 0x373c20e0b6df204ab381b8c111a87a18ae6e05a9c31d9eec46f4e09c570fe4dcdc703d1ce70f0913e12ecc459679d76033050e21dc6d960e87e381ad956365b9dedf2e46c991a95abfdee439b29d15300e4b8768005046cbc3580a72b0e3d7b9b3e06259960be3520c01d902813032c2b (by decide +kernel))
    (k 8 13 0x1aaec421284b31992dcfa0c763c68ee2d4081687780c4c0fa3e5a67fe1b8e5700cb954591a301a0f133c2a54fb80d87c3158c80dcff98119a16b0302f472ae00ec32aed20115769801e8f541283afdc35b4cf619b31db873ce174b5ca0fa7c605687098caf4703c4eaa99779a3487d8c29b02ce1629a3f8dafc2a67b01e8c8b1dac3091400ae57a35acb22a59afd865ca9f795c2d0a70b16586757040dc90669908780dc623 (by decide +kernel)))
    (s 51 (s 119 (k 7 11 0xbda05072571b6d1da2304bb01225c0c190873f2235650fc70e6d6260c0030121c34ce65e08cc69502579ab3a5b800b8198d62f7b6064a23a1e8f1bdb4788d5640c4b3da0f9637d10ed0e0054d88d9453c754d9a40e35c966582348a53fb2e3387e2c332c2b (by decide +kernel))
    (s 115 (k 8 16 0x2c8250bd499e63b651bd4adb2a9b386bf6b9e20254c5602976a92bd0817aa0365b654004a78805b6ebf1b1598dec5ba5984a86a002c5ba5984adb7aa82bf709b3f504b9166bf605b2db28ac052ec535fa5202db74a6cd59926d738a0d3d823bbe29531ae652000f713400eecc715b6c13a1057ecf2821919b32ddaa6f132351ae3c9934213f48102409d9457ea2ba301ad78f9c93b8866c614f0608237e006c6632762ac3d191609a0e374f65d6d8ab7fa4d5ef77bbbec175b62af76236bf76db550b3241c0c130743e50250a0596193aebb6a72d3a52274354d2d3e42c06e3 (by decide +kernel))
    (k 6 9 0x1292bb3850b3583ecf4385096db6839f419ec78d1dc4260e07e8fd710a3201b0cd58f0016b081946592e9c0683e1a299c039e33a33503b0cab (by decide +kernel))))
    (s 183 (s 27 (k 7 11 0x15300f3210903a712b1ead1c16c1e03bc81d868a0107c3d5700b0cab252525d8107faa9f717981a0e16e869a15811c69881d0c32942bc7f969e061565d659245a3700311ded83b9d520b40741151698566aa23dc81703d1a29f7ca5dae0c40fc7ca0c97a90e4012f5687763c0119972be017076c495b185856a3 (by decide +kernel))
    (s 3 (s 90 (k 5 9 0xa49a99ec7eafde004d40c45f2d605b6a768bf5807188e92559a46f83e9d5303c614a3 (by decide +kernel))
    (k 8 13 0x64cba2c3a312b1eadad941d068ac3e18ab9f4302aed58a88976a7cb45019463d499e146b225962354a1cc0320fa70a1554fd15978e960196a30c9974574e8c4ac60b60f02d3cac1d07881e830f862ae7d00b0cabd9ac4f2aca062ec916c8572bd1de687ad97ab95853cda6c54fc29940c8915c7f5eab80188c560e0c45f18514fc974fe0c762a220fa70af2c368869a0792c48cb51896e93aae733d8f5581564b0b001f0c94880f6081c6a56889172b531565c0f466a0311a2ded0281e9cf3b07a1e31c889232d542b51ad3 (by decide +kernel)))
    (s 18 (k 8 13 0x7239b1951ade1d2df28531d92996a3d9a62536588db6890e6c60b5f903870a00ab64c02211d6ddafc85179cac8c26a973a7001a8c8762341780b7e8b6996a674055055e378694e93f5c2c6f479ba4d82a0786a929f9edcaf2e14c778932d4739ebc54cb2b2541b508c6362b00cbeab812b19a92e8d81574b03862a63a9729c62ab5ea48b5516f8a0cc1940c468b00d4198aa045c1f8c287324088ccb518f6c322439b19a832070cd58156aab7ea5c77922e11bd1698cca0623548d14fe141863bf205129232d4661b (by decide +kernel))
    (s 90 (k 5 9 0x149d57067b19e4c74079ad422f96b0a9df41901b8c47499055820b607a70af0a3 (by decide +kernel))
    (s 72 (s 30 (k 6 9 0x1932e6a67b19ae86055d281f872a1dd5b8156d0125d8fc856a345c5b65ecd3195a6696b132ba10d9753bf532d5f0659bb301cf54280623 (by decide +kernel))
    (k 8 14 0xfc80138975ff93a3524b11ad543d50027f085ea92a8fcb2512fc8011f5eeba044978b4325f2c111e10b21dea80138975ff93a496236860f9608223f0858c6c72540f0c190a38513a30e00119e6c53b4709b25a2e9c0216699551f962b5a9d5a294d92c1f2f54a680d0b09a9c40dd590ec56ceaa5583c3254a51c24bacb40a87300232ddb2edfb92ccb541b3db248464d387b5a98c6d124dfc5eadd2d4a4dd274ee8f3619b1cd8a52ac1e1d2e8250e7aae0062305a8be3059232c294673b (by decide +kernel)))
    (s 45 (k 7 12 0xf3a8425aa25636cf0cd74302adb279a225daad118d56cb1192a55128cf3a84248ba04ac719610387aac0ab255a70aa59ba2d492ed1406518fd34b6286bb2c46a97bc16cfa2d2a028cc3639d512b182dd3ce7d99c3d56055b652a5606a36c92ed498f542acb11b73 (by decide +kernel))
    (k 8 12 0x322439b1d29b7710c0f860b9f4302ac16f804cb950ad46998da4b94b2da5989731699caa2ecb1341494f88f56dd3d9663118ad159366c953a3ead86f5096d9ebce925bcd2cf983db65d0cf345642701f9f1a16aa57fa81d47e5866c736006b881c3d560558e7ca82ac96a3558da9925da97e9e2ba62e568b5522596ab56a8754918c4661b3cea1095801ae2181f0cd74302ae5237dab1511d332fce55918c470a0c0a29fc2830c764ba70af2c3689490832d463db (by decide +kernel))))))))
    (k 8 14 0xa0d3a2b8c4a968e150f2d6180f871903b9f41a9901d8655f2c64c6e117061932e83f1fa439430e6216a0e94cf31d8a98e5af4fb6bac6b0dc629b1b5fb4f7940943dc9860422f36a1c09031192b9c1a1089d5903d18298cbf16398b2d543982c0ccb0505a05d17c9707e3a509b45f11856a3c4d0253cc85e314897ab47c60f0182834500c3e1eab871a600ec32aff20394d69f70e8afde9ef94f36109aa7c2be54140030d930a290ad5370a45813a54a30874cd0c55069ecb8188c52e7452da5b5598881e8c193c944b1065d177020f1ea5568b75982d15eb0ad4637b (by decide +kernel))))))
    (s 126 (s 84 (k 8 13 0x124af54e9cce43c5a947698a92e18ae9dc32b0c121e2c8e0a35670a608f8cd1568993b528c3267bd24d41f0cf36492bef267f043c416ad470941c31ede3345783c384920321b25afe10992020a91a8f0f62b67bc8112406808689a293bad0135957ab4700c3133c820f878b094123e525c1f0d4757bc63274826b2be14070c94064f4b680f4e6321c32704ad3568a65c3519fed732761ba7a9f3595f0b080f862a2a83f59bc06432481d288a4e2dd7a6a49586ae149b47c1f0d4667b (by decide +kernel))
    (s 57 (s 51 (s 165 (k 5 7 0x1aa078c98c0bd59406c3152065e107aa4a43f06414a3 (by decide +kernel))
    (s 192 (k 7 13 0x150205863942a0838cd851f281d17418d85e749be99d2f8b820f121404a318d82601618e50a820f12a330dfa6eb00255f80cd0d09a2c1e67440bac812d605186642650806c356669f0496a51c2a82a15d8e4abc0a5461fb15510f8dd4c43e315d8e4a943af8c3f684c73e0ab154649b7660f298c161c2c1f848541078bded48209463db (by decide +kernel))
    (k 8 15 0x2a8817ea01868a83f59251828ba0c6c1150907ca1524a318d924564b850b34f0a1b244b30d8aa2806182546e941e3c0c8059262f1592c4815619541802c5762aa0320186e9419264a801637b15f5618a546e941eaa8c4860587ef940faa63608a8483e5b01524a318d864564b656aa1a644b24d806c145d06305870a87d041e2bd28c7b70a558aa3851250542bb1cf82a24a8c3f6eab7f162bd70a64dd255ee5e8c8e92ac5762a4750b7f13d42993749561fb00d8a91c4bc15281ed8e7c282a24dbb3 (by decide +kernel))))
    (s 171 (k 8 12 0xd40faa05825930443d06365619a80e083e481605a51827410338102c395b5f19041bcde102fb025abb0d05ca8351d2ec13a0ce8e802d958719c25ca17410609255ac094608122e831b2b0c1e083d503e32d4b5a8c7b60ea98c08161a2a9f840483648128e9762be04854abe551c29572a8d698aa885478d098e4abc72a8c7255e21546b4d1122a508be34261fb444bc429564be1463db444bc15525a94649b76781b (by decide +kernel))
    (k 8 14 0x230799f540b058619a083fc854928dd64ff24c8960a16a96aa1926d1d067d502c161866820c521524a318d926e3a6492fc90892d5435a7aa40ce040b0c3341064a94a33cd96d33a2c16040b0f1125ca1741069980a30fd96d33a2c16040b0f1124ca1741078a8209463db158202058619a083e54db04b5e0518ac10102c3e55ac0a3566899c08161c2a1f41069b6c4128c7b781b (by decide +kernel))))
    (s 48 (s 174 (k 8 13 0x1193db25a3b4c8dd56b6489789d0cbf543b4c8c4b1fa322d74bbb5fad3da6462569322d65bbc4b2a8a1dafd68e93f52312c7e8c8b59e6e95071c36d1182ac48d7020f1c2c93190c12b4a3abda4de2ecbd6b5893276a6288ab49a9378b7a5ac4993b531445581ed26f1765eb5ac499335b4460ab15df668a6a486368a858a259a64b24d86d42ecd0d92258668a6b75312587ee1c4d8e1066c932d14c7d97ac7b667b (by decide +kernel))
    (k 7 11 0x10eaa02ac48843e3fca54051b2745031d292e8c550657c3c3d541e305010e32b7816051d5ee974202bc4a1e1f81521b6529467fb04c15e0b74e8387e21304305b012a8a494667b (by decide +kernel)))
    (k 7 12 0xb1f53646365220103751521a560c25461dfd4030d96e53248f6598e1241f44ad36a27742dc917006689e165c0d969823a5757b04af4501c304870f8efbb619ef14b5705ca8351bad84c90cc667b (by decide +kernel)))))
    (s 84 (s 63 (k 7 13 0x42b511d54ab24c9d478d86a11e225e337e95a8d60b61ab00d9edca14bd6291213a16291c88daba5dc3272bec0ab0404324c9d4629126a11e337e962358ff6409dab00de36d72d45346b058a6bc1aaa74e88491003962e6b2ddae4f2026b051adaa97745b24b0d1ad558b89dab24b0d1ac15aba5d9246815ab2dda1334d2e24c64314b66468b643562324c9e546b51ab3 (by decide +kernel))
    (s 27 (s 150 (k 6 10 0x3486716ac460b678021e234a334de6ca80011b664ea354e2035043b7d9a4b6c9d46a98bf88008c1504333d9240e4754d00023c4694757b (by decide +kernel))
    (s 30 (k 7 13 0x864e57d804878a8e73d7a01ca16d423c4afb0090c532751c284d423b7de257d804864993a8e1426a11d5ef12bec62a3c52b9ee21ae788008ccf7895f090c328172d588f1da51e257824314c9d478a1da8476fb4554ab9ca8c3281a84757bc4afb0090e72a3dc801199ef1b6ab39918e5ab6e60a37a25b446d5a13 (by decide +kernel))
    (k 8 14 0x2b6689235b502e96ab340ba5dbef152ed435340ba5d5ef152e0cd6491ada9151634b248d3522a2c6976fb15b34491adab144f634babde36c19bc69a9d452d423d2db3a79e404d60a35b55bed720cd667ba2d924d2a052231ac15ab426aa57aa402021a8c6c3508c4954af0486a31b0d42312b7da2aa55e2a3c5118955ef12bc842d4239ca093a8f12be121e2a30ca06a11dbef12bc14043c540239ca8eaf78db34a64008c121a834824350088edf669504921822333dd16c19bf7225d149c6872d5b7324c2881ac15ab4265bb (by decide +kernel))))
    (s 51 (k 6 10 0x5a573236ab4c86abddda643567ed5573236aabdaab546debca30de399adaa97684dd6520046090d59c237c82bec5281f16420c868b4ca8973c52311c25049d465bb (by decide +kernel))
    (s 171 (s 18 (k 8 13 0x14aa9578a8c52d42312c51a9a05d2f146a68174b21daacd690c6c0367b472f5e502a16a35ab3da397af29142c15ab2dd9edca7a0542eb69ae6ac6367b5e90852d5986e976137cf1c873c57e674c5ab4b1ede257d8c40e80863935c12311ce5468aa9570c9f6946b9118f6c56b50d033582a8b1a5aab54d1a80d2c8762b469aa6bd2741ad2c6362b5a86a6b487b601bc6daac3236ab4b6646d431b2485179447588965bb559cc8da87b6dcc146f6a556a00dda8ded43db24828d6a35ab2dda13 (by decide +kernel))
    (k 7 12 0x248d352aa2d592469aa976dcd564352ab52ab552ed09a213446a15990ec26cd0d22d5aac86a6e7eb27539558d5422184d1a11dd6c146f6a4263db864e57d85480219264ea31cd86a11e257d80714190c93275184d1a11e36f1138ad9f8a0321a8566aa8e97148f113b56dcc92691035a221ab4265bb (by decide +kernel)))
    (k 8 12 0x312bec10c546296a11e257d8218a8c268d08f1b6089c16cf004350accd2088c121a8a2dda773a5231a444356dcd54afb0a9004324c9d4629126a11aa95f090c9327518a449a8478db3ca50022a2d9257814a23ac512db9aacd02e96ab34091d458d2f1b6496a1a24d169745b559ac5d2d55aa6832d5a5e36d55b3a5d16c63601b552bec2e4864993a8d7223552bc862a35c9d0478db55054ae2da46d4dcc7b625b (by decide +kernel))))))
    (s 156 (s 63 (s 48 (k 7 11 0x8a49d1885a12451137aac96b56912e976495592d68483f68ba092235ab48968a49d19244624b45bbc6d9ed92d3ad62d109046248ab4296ad1ba46fa2118916edd4abc69e800d80a046254bba2d9ed92d3ad0a5a8476912f556a80a5a8476912e9766db (by decide +kernel))
    (k 8 13 0x18983f13a324c908f156bb489789a189d1aad23c941182a812d6b1b789a107838a45e8d15ac112f61a846e912e8b68a296ad1ad5ad86a11ce44b36daad34e288e6b5528d25ad5a44b248906a36b57834b32af56b4c166f61b25ad09096d869d79a44f5619ba2db2745014b508e72259b6f12b5eae5a3a0240936ea1c08d09d2ee36924489b6abd5b27174741d361a8462431b61a75d56689b6abd5866d9219d1d06ca9586a11ce44b36db27450e4d29b312f61a8462484c3f749b06a558a90d44660f4b80d9a845ae311bb3 (by decide +kernel)))
    (s 171 (s 66 (k 7 13 0xaf5f5444d78ab59246a4b0512c15ebcd00d5ac923525828961fb55bab4044d6b4491a92f144b1edbaf92df25a283a6c3508c144bc4e1eb58ba3a02901ad588f144b1ed8def92d47561d225f25a8eb1363748974bb7cce4c955be5ab55b18f6cdb6c99beb2b525d0c5d180d12ec936ed5d811ba8965bb753511b24cf0086a9f1bb3 (by decide +kernel))
    (s 57 (s 90 (k 7 13 0x5240a952e711a814902a10a0db6292054214213b51cfa274813eea39bb8d80d1395105159b01a27dad03429935a76b680285305c1bae8f1ba4abb5b40280b83f054b4c142b82d0c1706540ba3c684c76d075c1eac578ca8db61fb0575c182d0eea9241478dd2558f6d112f0546a6c11d254619b (by decide +kernel))
    (k 8 13 0x76417060b4301aa455a6d71e3ec82e0e826d71e32a5a70aa2d4ab74d864b562312ec82e0c16863911e32a1ede0d9be4849d444df24b425d443b059bd6a4957ab120fd82e1cabf3e3a03db5a684e14a944357897b0d4237512d12a2511a847c1528120c9ac01ac461fbf4dd60a0aa85e32a18dc2952874b508dd44b09d806d12a3511a844a941ac050230fda225e0a842821da2544a235013b248865ca9ed451b35b59bda05fac3264c6374bb55055064aae92f4df245b55ad327d58c7b66db (by decide +kernel)))
    (s 48 (k 7 12 0xadde0b83a0abe32a852a50eab42312852a507b5e9358ab588c483f70a54a092b4231209dba8774a34b0f54c6534c868463db4268b8a239bc164b5a7512f57144737c2a892d69d44b2dd8addeeb83c5a18e7c6543db12dc295285553daac08dd44b47c1528b56ab0237512c3f68f82a506aa046ea25d2ed56af7a112221abb4d8c7b66db (by decide +kernel))
    (k 7 13 0x1456eb05c1d001aa455aaf8f166f14914978a64da7a6b58a25896c16e9d7060b4319afc71e301b8952cab1bd8e6ef05c1d019afc71e3b5a55ad3448cd6ae6f01bb4f4e4ad56b1247c282a1265a64741a1196ee1541562d811890dee14a946acd08c4969a1315238928dc14046a1d25592568677a1a0678dd9aaa9ef434a832556db649cf630563daba4b51166db (by decide +kernel)))))
    (s 51 (s 30 (k 8 14 0x156ead01135a264bb55aed22582bd774e288e6b34885125daad6e96a12f1b78af5e6ad56b9212426ab56a6a4b144b6e68b8b63478ab5e2ee4f7694118902e1ee816868936e8952cab357e78f1b70b6a55a812748b7cf708d09b0d9be4a80a5a846e912db98ded15be862d8d18936468460b82ea800d522afc636c53a792a0aa2374896dcd32c0c0a990d08d0996ec72a3705011a844c8a3950b981a11f8dd255bb3c52389026808d4028de85e374a91566db (by decide +kernel))
    (s 66 (k 7 11 0x2b337c95074d86a11828960af5d69934044d6ab2582edff425896f134043a44b36d82bd7c55add44154d6ab2582896f9b00ad5ce44b36dd2ec93258ba3a0e9b0d4239cfd0965bb1da0ed6c44429fc52cdbd71153b3 (by decide +kernel))
    (s 48 (k 6 8 0x624166b12059be49684aeb6ab66a4968499324ea226b12a2d9ed7ae0b3582c96b49912f1b61fb (by decide +kernel))
    (s 57 (k 8 14 0x252ea9580228da518924db44f561fb559ad2559ad20fd8c6f122535d4499212ea0fdc6d24936faa976b4e16d4ab5024c970a046c915b35f5490902cdf24240b37ad0964ef120b3589666f122b66beab7d82cdeb524240b37c92d0964edd2226f9212ccd82cdeb524256fb0fdba444deb52424e91137c92d0964ef13fb66b12ccd84ee976b4d09c2891528948011a254a2520046b4c7254a006b850234270f9ca842844a944a4008d699a7c287511a1309dfa6eb002d0e151e37495689528dcc50011ad31db430150a88f1a130fdbb3 (by decide +kernel))
    (k 8 13 0x452f004589129a55ead6982279be4ad56b12c4e9e5200476912ed5a96bbad9a71447379264b5a3ca50978db12da3e0a944a4008d32259b6e3693655ead932469113589213044f37ad1264b1255a691135c962ad62575bc57aeb40b359264b1242625b8524a9e55a849ae75100460a259b6e97789059ac4bab12691135892138574a9156a0d225d4ac3508c144b36d87ec530a6086c344b956a2b6bf0dba8811945b4fbc0e311bb3 (by decide +kernel))))))
    (s 183 (s 27 (k 8 12 0x24c664b7a092d1a444df256ad4b5ba8978db059bde924b58a25c4d26f96655ead69b0d2cc497e689eac33745b6489492e66bea553da24dab48a30c6d86ba46a689b689eac3371b4a32acd136d13d5e28d0335e90c6d920b35c909752d385b52ad4092648300a11a13f4dd6074a915619f1d036d87ece761b56fd11992e83a6c125ab11828968ade296ad1d074d824c06ac46ea2596edb9a28f8c66890d98952cab14a8d669b712ea56115ab11ba8963db (by decide +kernel))
    (s 3 (s 90 (k 8 14 0x14902a2594807188d47edb8fa2a2b37b4ea81b322d344a8d6008d41b6c728a235054335c78c7b6ebe93023042a010fc373a4d820540b9c46a112a10a0db76a241cffedb8d9a4828acd80d13ed6818c8b4dd514466be32a6e70a54a1331400470a542141b6c5240a94124008d69bac6d119af8ca9b98aefb20b83a0542fd2238f1f67050f0546db44a94124008d69f67002d0ca8d7c6dcc3f6ea97c315912343c00c33673b (by decide +kernel))
    (s 54 (k 8 13 0x852a50294cb56234c8970b6a55a874d86a11a644b0fdc2da956a0d5408d3225d2ee14a943644961a846ea25a3e0a943646846ea2596ee14a941aa811ba8974bb30dc2e5e8147a4078b43e5ca40a03203a043bf4dd1502a178e80c6c148bdd602a0cf8e807ed12a257023514bb39de2745010e912f92756015ab4c8974bb7cd8056add44b2ddb730502ea5c142b810d77756a55828de85e3a03db (by decide +kernel))
    (s 72 (k 7 10 0x2124df2ccabd5d6d26f966ea0fdb2d31c59baa976eb59f320c6e8be3992859afab130b35f510ec7359f320c6c924df2cdd44926f966ea21ddadda320c6e9770b37c9092af561fb39ddab569e82d0a5a846240b87baa0335c78cab1b63db (by decide +kernel))
    (s 18 (k 8 15 0x4ba71137c93d049687373f1cd7ec7305bd1683f6ab652008a6b925a12a5dc2889be496848166f925a120fde24166b12a5dd16d5682cd60b25ad2644b3daf5f5444d70aa24b5a7512cb778db55a0b35c92d09624166b12a2d8aef174f4044def444c96b424eb87d55a12bac16860a6dd48abc55eee3c78db1edb25566b5592f144b6482954d6ab25828962bbd4f53d350c6d9229d2a9ad564bb4896c99214ebd4d739fa12c6361fb057ae0b3580d5ad564b7512cb760af5e696a4b144b1edb73 (by decide +kernel))
    (k 6 10 0x58bd2b158b5501925a88bc48a5ab46b54048a6a8d1ac460b87d55a12bae8029b7d552cab15f1e36c7b6c99bd9325e2e8e80a5a846ea25b73 (by decide +kernel))))))
    (s 72 (k 7 11 0x292054a136c0500b8c475b49be59baa8b749b0542a4350495ad4b8d408d098877687359b320c6d93d5240a5535891b6d920b35c9092af567b6491335891b6c166f24f5724b42484d12a508a558046ecce776aede6843224d8b904d92473771b15a85cd3a5851037caeac5c423acddab509f6b248ed2cd8e63263db (by decide +kernel))
    (s 18 (k 7 11 0xab6691325ad091ed7ae0b35c644496b49912f1b6ab569566b24c973912cdb60b37bd2496b144ba2d8a717c10e92a3dca5201208c06956dcd112a4a8d46e0a023158023c6e90488d9a91563db (by decide +kernel))
    (k 8 14 0x140a2f4ac562d5406496a22e14a94091aa85a11a1364cdf258ba3a0e9b0496ac460a25b73c523f82a516b61a84739fa12e15d2a455a8f489752b0d4237512c5770ae9522ad47244bd824b56237512ce77c93ab00ad5ba44b6e77952fa930946bbbab52ad36b8f1d01ed9b6c5240a947a468468a5f144400336ebe0c6a5cea04684c548e54a0d6028119b6fb20b8305a1a25c78dd255f65f897f102c5644003376b429401706542a23c684fd3758280a90f1951b6ce762a6bfba29a27a1ba4ab2531e31ed83a714b8dc82bd6010d1367f8db9bb3 (by decide +kernel))))))
    (k 7 11 0x5ae9f16a504624b4691137c92d3a8978db89a4df2ccabd582cdf8af4e4b15496bc512c4b6c34b3125f9a27ab0cdd16c36adec992f45061a25ec125ab118289759456ba029d1ba6c1260356237512cb76dcd147c6334486c64c929655a859a6dc4baaa976115ab11ba8963db (by decide +kernel))))))
    (s 66 (s 183 (s 27 (k 6 10 0x293605457c64374c82ac5225b94a012351aa6816689fb98e366b4a9a0e355a251a660623 (by decide +kernel))
    (s 54 (k 7 11 0x89000de4892071ae568bf50db242086958291d2f15f262200ce493247621add34587ed120dc11ae568b920da474accf61b4411d2f45af4449833922dacce1a4403a510d886b551251757b (by decide +kernel))
    (s 45 (k 7 11 0xa45487aa65d332351c22374c82ac5389574991ebb5a8cf26046a980431ed831494e9e2f148b0cd8ad9dd320ab6cdc654d13d330a36898b11a24cb82952351822a22cb804303dd26c62558e76f3226646a354bd052d42431bad13162307d365c02187ee9362193956ab6170636cb16239c824c99ad91a8e520c03fa7c597008757b (by decide +kernel))
    (s 90 (k 7 14 0x940137c1dad8b88881d392c538dc82bc2640ef354e82064315d92e9dc8295263c699801b6cb2190ec56800d38a8071b9057806010c6360e9c94038dc82818043057bb8f18f6c94069dd60e01c60ae5857a40f00860b6cff187ec1d382e3720a0416061443f067b753511aa42804021aa7c757b (by decide +kernel))
    (s 15 (k 5 7 0x3148fe3151ba533232add44b44546b464a04c72878acd5451623 (by decide +kernel))
    (s 171 (k 8 13 0x1834a70d7d7241b1dc499252e23d28d8fed53008f635d20cc37166b1fd8ee25f488c8f661b7ce283adba451b2b7ac5ad58c6d1f189578a8c4894d7e6384643b61a35f5c906cd4cf1dde266a26b57f2c47a51b1fdca6c918191ed1f18a8ca9d2230512cc368f8c54655a940d4230550258c6c548fe312af151893a4a9008c87769b348243a4c851883482439ca8d322330dba46b2f01bb4643adea268fe23cd58c6cd26a0721e26451aa6884643b5678a47f189578a8c48269d068c8463db (by decide +kernel))
    (k 8 14 0x10b8a8f12ae11208c144b1523f8c54789572a87118289769b757520ccde6d97568a5649238812654ace17151e255893a65506231eda3e31519536448230512f153f8c4ab8448230512ccf70a3b6894789563b68848230512c5770f504dd228d95bd2288126ac6362a47f18a8f12ae12489311828962a47f03b68946e92ad322411828962bb47c62a32a7488c144b30da3e3151956a503508dd44b18dda6d53d7ba906668822312655eb8921a56acf148f5923f8f151e255893a502508c7b607b (by decide +kernel))))))))
    (s 171 (s 192 (s 90 (k 5 9 0x66d9635a478a75018534c801dae3d2f17eb8b01b5998bb49908b (by decide +kernel))
    (s 54 (k 4 8 0x1db789888aafb5ab5a2529ba647d053 (by decide +kernel))
    (k 8 14 0x3cdca7a3a40a34c73570a558a8c13542374c812ccf74360b2f3a40f48e1f8169ab18d9a7151d66a8460a2590ee17151953a688476912e1712af151e2d42411ba6409667b55c5acd84d28dfd224c98c6e1712af151c65000d6ac46e9902590ec3f70b609e8728364b57493ae14ab151c223c44b33daae2d451bc5acd99216afac6370a558a8e86c1357250623b489643bb4da3e0ab151ba6c486a11ba640963db47c1562a312b4a1eaf01b85c2d5ac470a558a8c4b9307b57250623b4da3e312af151895661aaf156b118f6c6f62a47864e55a801b87c355c2d5ac465bb (by decide +kernel))))
    (k 7 13 0x2936257c46742d18c8603619195603754c9c65048c73b5a8e726ab447b31d7b50897d13f354d00135a660623c54f608156291cc264698b1182d791fc6255c32751ba8964936e5971ce547004625bc4af9c990d6c8d46ab412633550c588d526500865bb05b241dd9a038d60a0a434ad5449459b6dd4d447e014be16cb8606437674bb (by decide +kernel)))
    (s 51 (s 192 (k 7 13 0x42e2a32a12c4af954188e1712af151893a6a7f04d52a8311c2e255e2a31234a011da6d1f189578a8c4a16c13520118f6cd24143a50b88d598decd21b648878a8d55d6d16232dda3140316e3596d32ea030a68a5fa5ba78b6222766084626c99d2dd3f5c5b1629166db (by decide +kernel))
    (s 165 (k 6 11 0x9cc853d82a20ab00470a9993a8f12ac48d32a8311896f12be929991a8d56986211e26c8865bb074ee415e0552fb221bb305a08d7252b4586d9223a566db (by decide +kernel))
    (s 162 (k 7 11 0x312be15461b4872900c42385c4abc54624698a00c423b4dc2e9e93e146eb588464921ab385c5472a55891a4470b8a8f12ac48d2241187ee174f0aa3104921ab312da67158b2501911e48802507ed320089599b6f12be1546ab4c3108d54865bb074ee415e3d52f21bb3 (by decide +kernel))
    (k 8 16 0x62a72a20391208e1712ac193a8c4806d4fc135ff825e68d3ed88231bd8a91fc3664ea3c4ab84a848230512c4b6d91a4a9236dc291f12af151895ad64bd37580e179e2a03662385c5460364156242ddba11896c16d11246b9236d8f6dd4a8466d219a7151eae157e21acd121508c6f6f36cbaf4599a295828932a12da297c5002236dab3c4afc5463358fb1af4c460a37bd402196edd7d5c08fc3cd622821bb31cd88584c6435532485196ddbf93620b6a126aa0c4709b79055da6e936057c10f12af17be09063b5a8e52e1558bc48d00c4775b (by decide +kernel)))))
    (s 192 (k 6 9 0x21712af151890ed85a84cd54416ab4dba0c06ad3562347c6255e2a31285a85d92a20b01a833ce9356231ed9a54365eb986211a256f2196ecd2eb609a846a2322a75a65ab21ab3 (by decide +kernel))
    (k 8 12 0x1523f8c4abc54624291242e037690368355c9ab119a7151ba50ba066a1196da7d5f886acd1c4abc5471349668f764b75d6d23d88c7b749b189578a8db2f5d558b302385af9a7d90cb76c991a28094281956c9ab11a297a2c568b5e24e2d140644acf566ff25592c4b16867b5032a5ab118f6e12bf1518ab108c16d94910cb7775b14e255901cc85182c95084f158b118ae9d9300464be1467b7ca166b21ab3c4af8551aad30c423859bc410cb7745b (by decide +kernel))))))
    (s 57 (s 183 (s 27 (s 30 (k 5 7 0x736214874b59a0832ac5224d94a91a8c950e4b43008b658a4494623 (by decide +kernel))
    (k 8 14 0xb920f966c4cd136d73d5aab5093489251b18dce62f3db74959ed859ac064922c33729452b623da032224dee416c05095f2c560026cd117cb17a295ee7498b47c1160063729452bc5acfed3518b2200b4c3f635d6ae29d16dd5ae4836aa59becd02a26d8e76f8bd14ae72c5a280e92458c6df344241224dda6d728a84ac3bafce2e1a115c2a822c16a100f9728d6020e56028e1443550d14061fb36da3e750aa242ac9225cd6c6c96ac46b9fa6a12e16153c4855a824897b0c96ac478a2587ee154151ad9d92d588ed2d425da6d099a4800d8147b21182d9c886f3202452351ab3 (by decide +kernel)))
    (s 54 (k 7 9 0x1532e2b6304876b4490a9720ab4500b7c07023b5a39dad1264db29523518a997b00a021ba54a41566a8b94b5c0118a4d6b37b5c932633769048d4757ba48ad8c1681d010dd320d51506a59560adf01c08cd79361798e76bc4d12548d1264d4607b (by decide +kernel))
    (s 36 (k 7 12 0x8501b2148abc54624aa23c4a15012046f11dd6e528a56441985220d60356749b040a89446036419146ecc940a2f3491d2b627501a3e08ba2d8ed05c1ba889182d0c06c8522add5f8e3c7898542e809325c08eeb639a4f8ca89447899146ecc14825fc40b15aab5722f558465c60356757b (by decide +kernel))
    (s 72 (s 15 (k 7 14 0xba5c5ea474ac162b22f4d0f003f552f75d92a0bd82e0c5441aec33e379b34d543f54bc0297baf535d834344af1f8e3c6ece936057c10f12ae9321470b66838004775b1edce5a9c5cb15a295c2b5117aae032c301ab3e58bdd48e95e2d67f6955a9b16458368e4401d16e936054876a55aa991462b5fb98e36eb4e05224a311a13 (by decide +kernel))
    (s 171 (k 7 10 0x526c102a3511e2a309bc5cb15a295e29164965aa5fcbea01ab3c514fe291ede6f96aad4a5e6b5cf5684f7359fda24d2deada9a64019318dd26c0a90ed6415603768c9f9b12351e2da9d35a22680c463db (by decide +kernel))
    (s 3 (k 8 13 0x2920554951ca528008c5240ab13228c954381190ef12899ac9be59ba914be72c59100767295cb169445834074bbd9a35f6afd42dd2cdba4837d92a26dda6eb6937cb3751ed26c97ce58b2200eceb6937f669366a6534b36137aba5dae483e35d6a659bb3409b6137abb4d90ef144959fda3262df244cd6b96a7574bb9cd6632127a9a9da6c63745bdcc52295e29169952fe7cd7500f73148a5689166ac00643b1dbc559fc513a8dac934b7ab6a6099318dab3 (by decide +kernel))
    (k 7 12 0xa481552546798a0023452f9cb164400924df2cdd401b5cb1e94440297635d6afd43bd2cd90645ba2a26dda6e8b6895287511a349519542d0c0542300de2826b8fee4aab37b4818c969b44aa92a301ae1408e97684cd240d46f15b233228d16c942178a00235678a24acfed19316f96cd26d35f552eed6991a969bdcd67f69a8099356631b (by decide +kernel)))))
    (k 8 12 0x8512352ae92a35cc50011c2891a9574951a6628008c0f749b04092559282e31182379268a466451d26c102a3cb036f004789914757b21d9e74f055095ae78b058ae148b45f0030fd8a481508508952801ae1408c576392a509b4dbb850235498f187ed09c2893a641569b4c71b781a97188f1320d28c9569425f3943c569942b2019a66f6ae4581ed526723897874c82af5259f306b6588d561282466451d5ec3368e255d25469b4dba8800b8c4609250bf9564a1488559ef0293baf535d82d0c14c78c3f6889626451d29b754b8e02811ba641568fe4c6eb65f8eaf63db (by decide +kernel))))))
    (s 192 (s 171 (s 90 (k 7 11 0x229aa0c02814902a549b0474951a13552cfa64c60f9619d2e88142b82d0c170654a9f1a130fdd26c4290ca806c03ce12938c4749364323518f6c548fe04b12acd4d823c6146b51866d15097baa071fa687801828976a62c2691649b (by decide +kernel))
    (k 8 12 0x1552f550185754b9c025697c5294ae262dd7c11633410a69900e34b74f160b418bc53a22eeb7d90ae0b83a009148c66bf1c78ed4ab19b79fb4853e2627c91775b24dc2da956a04ab2a4396a5ac47d905c182d0f5448478ed4ab1ed80d124a789ab320e4b3fc5f5da6d09a36b0c8cab25074b3023a4c32351e295c282a275155da6d1b58646558ab9e008f151d2ec95ceaac5929160aa12b84a54286d52635a100c7b66db (by decide +kernel)))
    (k 8 12 0x1b2c4df0a317160d6ae45f6d26f85026b17c44431b042ba8d62c33a5f123e08b0428c5c4135a88b56729001462d2e27cb511775b1edba4aff0a048d5453fd895f8460905a1da9560be31edbcd1bc48d50a64e36f17d769b15606a2350acd09c2da956a048f2004729004d873a5da429b1713e48bbadca78914ad540644acc9362aa1d4460a63c6895525466aa0462bb1db401706542ac4f187ed12ac4c8a34da6dd44006c9c6231eda297c2e345f003622224dbb3 (by decide +kernel)))
    (s 171 (s 90 (k 7 12 0x293608151a88c06c83228e93608151288cd57907bd2051806d15000c4c8a336da2554a6dc46034c8a342749b02a432a54b9e94d9c011e264518f6c522a432a4da6dcd60623c4c8a324d8a91cd4ab54b9cf2c0d988c11be1919914619b (by decide +kernel))
    (k 8 11 0x85b52af151894e5ce231490b59055e224a3e4a908d699a4462a344462a30cdf652f01c58a458f6e53c48884ae148b4c8d2100d69ca517511a561348b749d0146b01926d59a6de25c966d5239f14c51b44a941aa8118f6ff6ee6b37b48fd6ea39f28d99ee36fed29dae48f6e926de2d29dfb549bcd2cdba4146b26d87ed5267a4b0d28386aa0463db05011caa92a3751190ed69a1314828086e9854b060f41232ac173c0118e76f324e5048d466db (by decide +kernel)))
    (s 90 (k 8 14 0x1ae9fc5148a5644994201ae78a29d52b224cd92100f728a57144499b24201deef73148a5645e9a1e00775b5cf1453aa564499d5b2d080799b00d9a4808a4a8cd3e143a88f27669f0214666cd3e143a88ed3684d12aa4a8e520046b9e28a452b220550035cf12295c51126508077bbdca295c5117a687801dd6d73c48a571444994201e66c036895287511a254a1d44793b44a943a88f3368952835362811da6d098aee93608151288c06c83228c9368f2a02ae92a34da638dbb85100463db (by decide +kernel))
    (s 36 (k 6 7 0x85b52af151891a88cf28a56e901e248ba2dca52888146f01ca514ac88146f01e4ee528a5644aa03badab3 (by decide +kernel))
    (s 72 (k 8 11 0x1299cb518b452b22012909ac5a5110015de2d29c7b4976892cd84d9a26d87eff6ee58ab37b4646a0c6f73148a568916994201ca514ad122d32840394a295a245a6508062bbdcc52295a245864061fbb5bb4d4320c6ef7729452bc5a88b0c80eeb6accd24141aa811a25549519aa811e4ef12ea226b12ccde2826b8fd6640c0bb5992d368952801ae1408d12aa4a8cd5408f2778934889ac4b3378a09ae3f5990302ed664b4d8aecd24141aa811a2554951bab811e4edd2226f9212ccddc76b320605dacc969b0fda13 (by decide +kernel))
    (k 6 8 0x2528a56444901ca514ae148b2480c33729452b22008a5f0a45800cddeecd24141aa8119a483a88f276491a1202b5799b9cfd146b4da13 (by decide +kernel))))))))
    (s 48 (s 183 (s 63 (k 8 12 0x8f8c4ab508d90df442309bf425a28f8f12af151824dba8702309bf425d2ed1f18956d9518ed5552c49442361ad4fa12c3f66a80af6490db2a36c9246b11c2e255e2a31daa424a211ba8961fb7cfd33745b885302f13adadd44556b569bc6dd26c1552e24c64301aaab5eae0827188e72f4a356639b16b20ab54c1cd94ab588eb6f9cc9460aa7fd52ad643a2de291fc152812c4ecdd21ae884749b02a432a5551ba865c623a5d9a592e046aaa324c92110d599a592e046aaa3b4ad10ed366db (by decide +kernel))
    (s 54 (k 6 9 0x149b18a4be321e255aaadf035341c6239c9915646a3a4d81521e25592e2d4e262d60b8c47899a1bd4607ba4d81521e255c2d262dee047496cc8d4757b (by decide +kernel))
    (s 18 (s 162 (k 7 11 0x12962452b448b755e582200e7317a295e28d3169b6c00e1481174bb876f8bd14ad8936d801aab511769b94a295b12afa66b01e29170c5e0a1921a56aad4c5924944980f148ba5d82c5e94491a01aab53178a4596ed18bfd4825649251260362556a22ed3607b052502e2ff52095aab5316491a01aab51161fb (by decide +kernel))
    (s 150 (k 6 9 0x153c7c52295e2917891a019a455e680c860936eb4e047397a5181ecf68e6b6f8e54333052095a22049ba4ab0fd9a4a6a060390c06ad3811c6769e94757b (by decide +kernel))
    (s 186 (k 8 15 0x1244e0b23affe22573bc5a96bf505d1907a60a4144168f8c4ab518bd16846ea25d5ec93242240957fc92224095cef92a4f4d110a20bc5a96b85c547895624798a01c42333da3e312af1518904d3a0d08eaf63db47c62a455e2a325518b8c460a25c2e2a455e2a31275f4b8c4757b85c5476b20ab127524c8127188ccf74bb05af23f8c4abc5478a14556a52c9224cd68b11ba8961fb (by decide +kernel))
    (k 8 12 0x625d4817ed5746392662a422b751145d26c324ce4374c82af15186688684607b1490c4abf5b0a309a64342375c3ba8891d8de20abac1686c9fdbd573bc2f1e25581ed1121cc85194d1a11e244a478f1522aeaf63db6499fc11de6cd0d28db283944988ca911cc851c2232a33dbe449d4a848bf63b7460349982953e48715ba88a2eaf769ba4d8c5f043c548abc449466ba0990c57c9a2c461fb (by decide +kernel)))))
    (s 36 (k 8 15 0x3b5d7060b23b52ad36f8f16878f9f1992d0a83ab85a11a644bbadba78f8a452b748d00c8959a3e048ab52e711aaa8d099a436a110d9300474990a3a2df642b82e0d544f23b59055867c78b430cc95005c08d3225dd6d137dfebde8b52424c36fbe8af4d6a48487b66a440b4a377df057a6b524254bb7523fca98edf80c22b4da13852ac546eb00469912cd38a8c94469912e9770a558a8db22411895a6e8b749b054090d92e2008f151ab333d82851d7060b23c5a1baaf77e38f1da9568f8c5476a5594d1a119e5284bbade250a81aad28118921334824301ab4e046aaa356757b (by decide +kernel))
    (k 8 11 0x52502e2f4a056bc698b74cd00d150459a4121ba528478a8d598a91ca942aadee1408d098a91ed4abc5461346846291521e255a809a3423bad9a4121b25c08e72a356639b02a432a50a920604749b040a8d56846a0876ea1dcd2c3d5a06355118f6d09d5ee9361926721e255e2a3b1a15c4ab6588d926723e2e952cab25ac9b354b8d6846a31b669a53043049b7555adc08e72a35660b17faa56491a01aab53168a822e8b607b (by decide +kernel))))))
    (s 63 (k 7 10 0x11d521e37ca02af151eb744b8a5a97985092a588d86b53e84b1cd8c4abf4c03608db224a3c54f5a21d16e9360ab126721929b012e311bcdca7a51ab3a4d82054aaa3754ca138c466db (by decide +kernel))
    (k 8 13 0x238a9156a006a84cd938c470ad951da956246a2324da3e31522af1518900d51c9da7188c4b66915219a88e72a314951001ae04719da51896cd62989d44e412b748d00c88936acc5240a941aa811d26c0a90ca941aa81187ed12a50ea2321dea4cec04250707b70aa0a8495394e7502324da13a4d81521e255c201ce23c4c9b4a336dc28a5478a915624eb0392a4e311c20517a2958a44316e901e291745b54f1ea98ad14ac9234d4459ad82200d598664a81ac0118942b65478956246a231edca514ad8806248ba2dba78f0cc568a56aa03225678942a024035cea04684c93667b (by decide +kernel))))
    (s 51 (k 8 14 0xed05dae2f3c8512b9c80c150a684b4bec82d127c5be48b94a50074f178a45ab346d4ab555180d5571a811a13149aa02ac54878a8e52038847290094e9e2dd48b5668da9574951d6d9a70a04684cb778942a024aae75023058bd14ac7680c3225a5b648b74f1775b14950260878991466aa2008d59926d54175a7d92ed1505fb05c19a9045f1a0dd4199298dd99ae9fc5148a56194a85520d6034541166db (by decide +kernel))
    (s 171 (k 6 9 0x149b0cb712ecb2cce434535200330c37284419577b57909b344896d664254a91a8e94c74d1b74cd938f1aac1b4a354b9d2a0623 (by decide +kernel))
    (s 15 (k 8 12 0x176f8bd14ac07162916cb4cec15223c54add21cd099ae9ee9e2c162b225497e01a295dd6c5582a4468a561c14950243559064519ac011ab385c548abc54624eb0152e311dd6c937ab40cf5b4460a95864399edada81b65a74c168ffca7e4a63b2fcfcc14c251aef554080e6accf3a792b805dae2bec8938b448bada5f8068a5775b12db2d056195e2d551fdc0cf30c56441cfd482566db (by decide +kernel))
    (k 7 13 0x54b169fc46b15917e54bd0f0032513a80530434ad1352ad40ff4548f794230554e518c10e7290045034a2ddaa58b4f9cc57cac5c5a245d6d1ff97e0e00d14ac4b749b16b20ab5490e54c8a31fec2d9a23de508d69dd6c768295b5b17122a08bdc9a48b29a1c0182904ac4b60bb7c5e8a56038b148b5a6acc3247a0e5f973c7915280f2b1c8255a80e6ea0a821a566db (by decide +kernel))))))))))))
    (s 126 (s 84 (s 63 (k 7 13 0x65339296409d1ff244aeec881da44896f0d899a7841603651ee5b496b17e180cc7a3cdb07d3e1ef1972cce69024100dc683515ce63bcb971e38019280c5918b0bb856c38cb9e031e399663697e85e341929ee4a4225c64b7e0b4c68c064384c5e07d3b274e0721c3e30613232015acd4ae8a3cc0196a3 (by decide +kernel))
    (s 51 (s 119 (k 7 11 0x4368f096a81ca48862d519d2d93c5ef580f4ea98a03c25001eacc3e064304ea5a9a98250373840f158cd2163f18cd904b58bc0c3c66c861946e1451e78ac5f0bc5865fbfc96ec4e1709a19eeeb3035594301996b95e2ed02019262f7be473b74e072192c9da9ef06424cbc2c2b (by decide +kernel))
    (k 8 14 0xbcf2b2de2652a72c0998ef28b19bbda297ec7bf10640bc6686e598ef20371a0dacf0e9698ec3dc809d1cc0afdfa1f84e17c0a80b9a44ad2197a9197302c72bb6f685617e92a7d65cd8980f47cbc72ef8a0340b9733522f940404e198e13aadde16d513301ba702cb980d8ac22ae13a724a1197c301cad1e1323070b2ee15b0f72c1ce6a03c4d2d5ec96d2e904cf8e8b0252dc0195665e3872a0cead3e52eec7e34192f1fcb0743897ea6342a9765bb0976982daf5e8c0643 (by decide +kernel)))
    (s 171 (k 8 13 0x372e44b5cb8655e0336b5c88b813348501f0a04e0639e05c2db4f85903b4b17e05444c068b59479de5abefb48f18bf0c0663d186736d3e21a04c798640bb96677c8172ee540371a297785ac4a3f0ccea92ee15e32a6cdc38dc2cbbb8d3055eaa2fe50b32f860361b2c65cb7db04e334d777864350baee9538c06936a896bed72f06c38efb6412e16559962be982b19578d062a398181e4a8319ec1e2a0c0a2dd82d848370af0b25d180c87aaa7b2e57abe07200870584d958bfb335039192de1bd74a8b54b657be94cb5ae9740f31581836ac96d07ca83fd3dd01848ccfe552218af8d06a3 (by decide +kernel))
    (s 39 (s 119 (k 7 12 0x5ed83e9c16c501e010d170a8ba84de895ab14a0ccba5b5818560b40f435303d3ca418078043f4d00145f42e4ac1074a45e035665d2cac0c2bd6dd668ba84de812c1ab49a048333c97465bdd184072192b00aee37a92da73f25cae8b7594be035682d7090417e3 (by decide +kernel))
    (k 7 12 0x1792cf0caa320433f8c96d1f5269a1c174f896b90133380719a7841ec4bcb1383ad2ac898658bfa60b8181d16c669f0f3648f38e0331e8d06b2683968e199e13ca5ccc69dc56596866580f545b83859770ad860943cd3c283669e105f2cad904cf8e4a559972bc795a5c2cab01c64891931f8d068b4ce4a8305b034faa04c540b41f94a0a061882c0643 (by decide +kernel)))
    (k 8 12 0xb2674525f4c06260345a00c7a345ae467bc80dc66a670a41a83782d3353180d86593501cad26fc7252accbf083152541cad2db00c68f080643bda93558dcc280a0e8b44b0acf7aa0731fac17790a61a8cb6917800745a00c62b838525b67d031c6406e315b53079d90f59900c87ea625506ad330036196508ce0926e05c72a32f53e351be460868321bc11c2b0decde0f5fab5759470a8b6099e14d5de6570bac90debc5dfa8328416297ab1f830c6564a401f1a0d4787b (by decide +kernel))))))
    (s 39 (k 8 13 0xf535e5ac4b0c87fa588c1ebb5c26af465b6b3a761b835418960375a87e1ef6b5e81c76903e8f72e40de4cf79485b9c16c65b807b2d0b476385d277c138cab3192db0f9d3e4098a60b03de4b863156a81a072a33c16e3bc98c1864cf190662991a55d0d07e351a818cfea94996ae112c36a5e55d40d6598c0643c58380d3c252f03ca46ba1e064304daa64e760dab82fc99ea3a0fc76b94bb6c02a5c176ad5bd056a3 (by decide +kernel))
    (s 63 (s 138 (s 204 (k 8 13 0x3499e1f1faf8518263c283cda0d8551a0d8551e06d06c2a8ec76e4c561f1c2af700a39cd8aa879be315516be31550f37c781b1551e31b667b1551e0b762aa21f1896dd4a8b8835461ed06a8c0da0d508354606d06a8c3d96ed06a841aa303667b34970d25c5187b41aa303625b7262be1402621f1c2a8f0f609887c6a2bb6098f10aa3c6d9e6c131e3542bc28c63607b15f10aa334a841aa3036835458edc98a8aa1fc6334028e7363db (by decide +kernel))
    (k 7 8 0x720741a5463bca0f1c2a8d0681cd263bca0f1faf85181ec57c42a8d0695287262be0151ce6c561f182a35a63db04c5e5078e15462be1420d2a0546e4c561f182a39cd8ac3e30546b4c7b763b (by decide +kernel)))
    (k 7 13 0x41a072cd8352acc62ae300ad7e4241f8e922400870a8856a33da8e56856ab4d5babd70f5e8e5684d4eaf5b93754bc16187106c0cc2d387af05a632b8542d92d5babd6ea97870161a0d81985a775b04843e305474ae400c751b04c78a48021c2a34666a5dc0e292a319ae04c9841f8c720087ebe0028e7363db (by decide +kernel)))
    (s 51 (s 138 (s 204 (k 6 10 0x486970a8c77941e3850a518263c42a8ce768340e834c779a4a0fc78ba70af0a318d826931de5078fd453e351ce6dd3672a2e62c851b93 (by decide +kernel))
    (k 8 13 0x75f0601f062f760f83181b75f062af6ea545c752a2e606d06a8abdb9375f0601f062f760f83181b04c027c757b5a62be140af85013b8550605770a6145eec57c28c0d8263c288530a05762aa3c07eeaf6692e28349714606d06a841aa0576835407eeaf6e4dd7c18850062f760f83181b04c78abd8af850098f17bb04c78c0d84ec55443e315510f8f0362aa3c55ec3f6b4ce77089e07352ee546315d3e005b07d6ec083f183a7c58241e305b0922615a8f0f7cb5e84f039a95170c609d1ab7020fc7ab8b0483c6290ad4763b (by decide +kernel)))
    (s 66 (k 8 15 0xa5abd06a0c2f548016b509418315cbc54eb152e356497ad1e4f8d0631b15eaca3a4cb572a35681e9f2134a8d590d41bd61ec560f3a09a546ad03d58edf2435ab7a566e4d16000d3b905266c80e43c541e34662b979d353d42a0c572f3a04b56f50a83ccdc64e886b5681e9c992d00a41a0314a0f1ee58007231d46ebb6f9ca8541b270356f5a941ad5bd2b3d4a0d6acd2837a7cb53d2b3726899cb961e90546c554266c80e4387c68ce9762a034e158a073043c502ea232047220fc739b (by decide +kernel))
    (s 57 (s 156 (k 5 8 0xf51cd2e8705cc060943f8e94bb95436331ea9290c291203c6a3 (by decide +kernel))
    (s 165 (k 8 13 0x1f06115920335318aec1f0602768340ea0c42b2406630360a8300a8302bb8575019812dc2c25680660ab757b726090f0834818e92a3e4e05a52840be4e0525a840b06d8254ad56b840b09d825694a102c936b4eeb62ac31546098618aa31550994201836c540b15878aa309dad31560a0936acc54090681d868f841d25a94751bd52ee07f069b040c74951a33 (by decide +kernel))
    (s 174 (k 8 15 0x21a546bc590d7a35e2c3f6435e8d78b09dee449c98126e80625b2c8930dcdde032ad9a4b84140f6c96b7215d2d6298e1add7484b5e93184ef72b4f4ea54ca83f7ebe0b263ec80c4b70a5931a2547092a00cab6834a8121c2d4a31edd8ee154164c699b24201baa02502f6696626c030fdbaa00109002c277096a53a0440bc1a4b806ea81102f6680c5768a5ee106b16458349700c3f763b75414902d528403754005b34061fb75416ab403a481613bccdad341a07f173d0e0118e130481a9468340fe37200c7496a51dd6d0681fc6e4018e1281a94799b24d8260090681d86e902b08385a94751b (by decide +kernel))
    (k 5 9 0x8a15089fd3588c34e5cc060a2a0fc70d29732a2063074faa078043442b07c6a3 (by decide +kernel)))))
    (k 8 14 0x2215f9fad3b82ee03045387900ad460902ea116afec4d5a8505a0fc6594da1c01b031ddf497e5fb00301f08325006306ce5c0cc031baf1e542a419e789eb72763497eea5fbc00c07c20c3300c649b3db99b2cac550b64b5679e27aeefa5ffa7d80180a0f7200c649bbadd8d2fc0cc1ca0d8d07b960e400c751bd52ee0721e2151d2b90031a33249a7154674e16101973e5510a830660bd7b90c8a52b0198e7363db (by decide +kernel)))))
    (s 171 (s 138 (k 7 11 0x1d7c1841aa1c98aa845f1ad334a821a642e2d318da0d33c3e3054649b8530a3d7c185043b1550037c61fb41aa106a821da0d501fb7262be140af85043b1551e03f6b4ce77089e073585ce5cca8c66b805507e3f5f0a3c3d8e40e6a5c2a3182456820fc7eb0f8d4763b (by decide +kernel))
    (s 66 (k 5 6 0x7aa0d019a4c7eaa34c81e02a40e6321a2eab801a841e3 (by decide +kernel))
    (s 57 (s 174 (s 186 (k 7 12 0x1f033d5218ed569468340fe067aa431ae5462bb07c09f467290c6095a5187ec1f027d19ca431c2d4a312da0d03f8c513f8ce5ca93319254655b04121f8d495170818e53a4a324d9ad5f82150a5a2b5c2400b5a6292a2e024384a06a51b93 (by decide +kernel))
    (k 7 14 0x42279700fe1131d25a94608578a7fb66cbab05cb1550c587ec725c03f841a40c78a814643b1c9700fe1131c25a9028c4b60f8a5006347c28cab608243f1b9440663b551ce6c725c03f8349031aa6330351926e1514902e269360183e29feb9eac172d06b161fbf5f06214828d5294840321de215cd52b4b09ba5c591310f6d14bdc1120d62c32e40324dad3 (by decide +kernel)))
    (k 8 16 0x3d5534ba72e603208a87f1ea7540ec0b99a956090cc64a17e8ec90ed7078d469905870b831c2b2406608760a85498c150a93190ee15d406a931896e1612b4035c910c655b7260f884818d52a307c4240c7caa321d8260161a0e551896e1694c7caa36480cab6090f0898d52a324d928ffd4b9661ae9061cc53b8da47ba4936dd6af854b456b840b21dbad5ea48ad708163dbe4a922b5c205926d69dd6c130c1472a26360a1c9826182804c30454643b5a60a26360a0936acd103a263610a41074951a33a5deab82ee07208a87f183a9b19a956090cc7ea090e153f078d4739b (by decide +kernel)))
    (k 8 13 0x355c0901c80283c7ea0b7c7097e7a01a8d86a8d5268b4018ecc7aa240721091019e38416ade947b900633cd9a97703904429476b821227b9067e304a30263b054998c936eb4116b0319afe456c7a34c90c07aa07508a83f1c2900acab6ea97871843030cd918dd52f750e6c2181866c8c6e4dd52f610a1ce0066c8c6b4dd52f60ea1ce181ee4018c936ea97c287305870c0c56e9350c6e90a2674b5cb538b22625a74a0a570a1ce181ee4018c93775b754bdd43982c304a081ee59680cc68cf55c6a896072521a214a339a8302d70678f72a97ee1c0198e7363db (by decide +kernel)))))
    (s 138 (k 5 7 0x41a07d570fb4b99518d160f020aa0fc64a034e158a83c6a3 (by decide +kernel))
    (k 8 15 0x8a150f8e12030788c68a150f8e12030788c60dbf574d0fd2033084c1306a83c6090c151ad31c81cd2630482e3158241f8c55e680c87cb60294679b45442b1c97007f951a24cc74953c86d8e12e7e324d830a838551a5e1cf56194d06025ce069922e24da03318f6e3274d4f5c9c0058483a5abf09102d6a1c18aed1428043e344c65bb86c3d725ab9733520631eda2850014f8f7200c649b15ca153ad06b5643403d68f8418c6df2134a8d59a506834a8f5b93f50041448d4bc8887f1c3080719031e4ec169d10e436c6f40973dcaa406639cdb73 (by decide +kernel))))))))
    (s 63 (s 138 (k 6 13 0x2140e4a64cb96214c156034320f4d42e81b30c82443fc43fbdcb06a6e56998dae07a301a2ba7c103f18260024d985609453dcc5d041c96af7a37188e17d317856a3 (by decide +kernel))
    (s 84 (k 6 11 0x62ea81fc20cbbfa982ac56c64b4352cb4c771485f821e97e0af55c7aad7fe50bc188e1394a355607b4a7e3bb280643 (by decide +kernel))
    (k 8 14 0x2aa1ce8b4ad50007b35c18f46ea15badbf5c60a634683c7b91a253264ac30043f5a52ee03302b539c20f1fac22c31a384c38c32618b0623f551ea60e0097fea00bf60a0c13190c7b64b51d32e258261819215065cc56c70957caa5cbe3f485719719280d0ac06a1783119cd0bd46f9dbec6c1296bdc14c9dbf6af5aa5f810a98643251380300a0287a715a49b10f11e0c5540cd009411b8ca697ec0270ad1508af6ad505c18574981f8df304a7af7321a60e14618799f003218f6e974e5dc0e292a318ae9d078f9692a5f8e50adc0ef60a9285e0c476a17a8ed57b990942986a90190c9f739b (by decide +kernel))))
    (s 51 (s 84 (k 7 12 0x18a4dc480f0a832ef0f9cc1562b6365baa1de0e83b2f526d152007f9716ac5e203d2e142869c23386fb5d2ca68d36ae2c463364e6b05e562f5ca5c7841a8f727b97be130f54acaf020c6a5e9028c0643 (by decide +kernel))
    (s 138 (k 6 13 0x1281e01009170d4cf63152af55822d960f53a7c063be9ac443f16ae089b9a701b32cd4edc619a4b965ccf3a7f10d15315c0c472900e705041f473b4abc60341f0a5856a3 (by decide +kernel))
    (s 66 (k 8 15 0x2522783d0c4d900f4e8a2a0ce29c60ae5ba9288c2bc5b3d5254cc78fd601ad0af20190e52e744f94541f136403d1820a08190c15cb44422a30ad1d502acfb8b2fc76fbdc99e29ce8bb92281aa407a3257530032182b9759d04735b2fc60b60280af036f360f415203d382b96ea270af16cf2a18f1faaac0c13095c280b2c874bb94b9c160e8b6780f460f24ea06430572d110a02b7595a834bd120cd320cb2fc739b (by decide +kernel))
    (s 57 (k 8 14 0x8503c046408c688d2801d862a4745f1a0c123f80a5182fdcc71b72c973f551865c9c6a9428188d142a944b54b980f56821fc68d831a2ea6c368bd66b05f2a0d4789251be16859669f027b5494eee36ab6524d4cc5d76438e48588f0368a1439a5d397301c3e334d831bad0063953426b4542722e60b8f330311a3e029474bbf501aa07a0f1a25560c759a9c642ef0b498e354c0c13844912556a46cc46492e153970193a4890052d4739b (by decide +kernel))
    (s 156 (k 8 13 0x25a4897690e4919215065cc56c7cbe7439562a2a0321a3e02946aa6bf63d1429c909aa62b75b4701aad5ed434c47e9d3977038a4c62ba741e341b01c13741b00c99258f6182d7466cc470b6a15a8c7fb6704498315880a2193efd5c8eb8d2a44e01412ec7255f4508e983e06b7a41c294d1a11a8c1a207c521e30a0572cbf7ca81403324e252f40dc04c910042cc63db (by decide +kernel))
    (k 7 13 0x1ebaa80bb80c5263d534a0fc669739a4b9c072faa5de0465c64cc94c99e673a3605b7066cc470a14a304bffea44d00220c6432c8502d280f11a01e9f64bb074e404282c8243a7da29075b8423f561ddecbf68ac427c1ba833074e0b40038c823e34192ce5298658601c8c63db (by decide +kernel)))))))
    (s 171 (s 138 (k 6 10 0x14065e925ccd4cf63152ac33a7d549a14c37e63b756a775fae3a4cd39b354d964b9d242987a5a6280ae57a3818ae203b2b1ba78241b8c466a635788783e8fc2e644ed01856a3 (by decide +kernel))
    (s 84 (k 6 9 0x12a9e07c507c20cb9b8df3982ac56c70a65af2da630190f52c5c7966059457599a0a23f5a56490a2b069b2d220ae57a70188fd54f204a01c707aabd7cb71d52ea906a3 (by decide +kernel))
    (s 156 (s 66 (k 5 11 0x4225cdbba404d0504f0a8eab24db7c48bc6af554097690aeeabcec7abe76490ceb (by decide +kernel))
    (s 57 (k 5 7 0x7aea97701fe50fe3c491caac18f9371fd5c085f2548c62364d542a96a3 (by decide +kernel))
    (s 30 (k 6 10 0x1aa80bb81c2885e409078e183f80a519a83a1c69d01f62cd1d05fb25a083e485306232caa5868be00663 (by decide +kernel))
    (s 39 (k 6 8 0x1aa5dc0e292a318ae9d078f140ea903b03190d06c032f59aa267aa5de059ee9407d5ae8cd988fd405ae5586cd60b40f4a3 (by decide +kernel))
    (s 54 (k 5 8 0x1eb49405dc060a0f1d8d03c051c244b5b1da4d62640462b43263b048982cd663 (by decide +kernel))
    (k 8 15 0x121ca83c70951a8dd27e11751a35a6d2fd88c1e231fac2d0d9691006295202e84233084ca698fde6f574b4c715ed2dd4c26589c08cd76b92cf873c1a1c0a7e625b449ee0e2cd40c63b249d0a3e4d8b33cd5266bb754be8756f366814385cc68fcc336b9adafce124db79a346b4834d659b853142026d01a93754be8756b4c738a64854197315b1c2982ac5714c00c870a035361b8201aa7a0de9460952a9c145cbf006037eb11926e9227d2406a0cb9d8f531e0ab0486b90ef25602946034296019a0a556eb60aa828a588cab639b18a872e6c34b8558a81c870bd28ed3809214aac152c4679b (by decide +kernel)))))))
    (s 66 (k 7 12 0xea220fa7157182b960aa02b256ab3cc78d32073119da3a0daa441c0c87aa0b8d840dd4ef92336c74912c1647058a89787ac15cfe2af129083a5625a36f83646d59a4548675e06d15541903d3aa5280eea8206433513b9688894a8c2bac91ca862b342cbf1dbecd5d4441f466a2772dd42b15f186d6601d2fb29ca07ce9040c874bb (by decide +kernel))
    (k 8 12 0x899c1618a90f083d5a085deb56820cd60b51d65c68c5ca80c4c842a15968b5c80303188fd4734ba72e60387c6091caac18f5686a6c36f50ba1068b882d461350aeb14c6e5d52c462ab1cd8aa36617c90a1aa882d4b11e06fd50680cd360c62ba741e3a5d06dcb3a0b9c0d4b8c47aa15e146ea072ffa0a50a2266b52fb203b03190dd52f87cea039faba80d860b703a9041c0cd6c8d7403fc59a2a0f04e501b7505fb1192a53e697e2380d83918c7b7ea392e00e1f1e248f095760c7aa63a966b36ea971c2028173802354d8654bd66abc82d028ce774bb (by decide +kernel))))))
    (s 39 (s 138 (k 7 13 0x2140e4a64cb94a67b18a957e36b36df72e97a9ab4767f2db22db133a4b9e5cc56db1373269fc40ed367fd4a17d4b11abb4c164cdc7ab42979ab42a7364c0a69f558b25b3e80ed02783055340d3b0cd988cd4150e43dcae0fa3f16b6bf02056a3 (by decide +kernel))
    (s 156 (k 7 11 0x260d69b1065dc73e0c99a99fc58fd7c182ae183e280d520751a5bb3190c73a741b87850e6c7ad6fd4bd18243b3d8cd12b1544cd12ef00c9826b38049a94e502a6852a0e6b01559b311d2bad01824088bb02571d5ee004bd4c9a96a3 (by decide +kernel))
    (s 84 (k 7 12 0x14a73f426a2503a0cbb8a9570b63dce9c12e1cf04e10574bd5998c80dabd1d9efd60fb4ded61ed680d285b5393bce9f0316aeded4c336769ea83f3395a16ab564cc47b95ef844a14c3f4b00a9da45193ad2b30032182a922e3aa0bca557af560f4106a3 (by decide +kernel))
    (s 66 (k 8 14 0x2d73ba9e6866055a9859f2403d182b96ea1596db3ca863c7a913a05107301b52f0190cd44e33547aae054879590d127563b74a92a069a06e0f1512a1be37ad13ac11232151004fd1e5c988dab94baf164a34c020f0360b5ce2b5b62a078b6780f460b4aa383aa52806434dae04ee5828290518564b67902a0263f1dbee9415440cc00d3925c09dcb750ae1b3ca863c6a94481d2b9da81b29040c874bb (by decide +kernel))
    (k 8 14 0x8c99c0897540641874b00c20e951613598e36eb3486538d147430cb9d65c40c468b0b030a51a215e212ee400669b040c6a94269daf40639668a90e6b048f94e359ac08173f5cbd040c47ebeb9561bb50bc83882fd5eb2541a8f0370a65c97158664154197315b1faf8305592a65af01aa40e5b8c643a54bc69aa84f5407aa63bc5604166813558640d9a35fb9acf381cfbcb0d1902e6b34b3959071a297c669f2071ea48e34e06238506508cc65037ab95a08183070ad474bb (by decide +kernel))))))
    (s 3 (s 138 (k 6 15 0x20d039ad9ca8c7ca83c7eafdec6bd18967f2654e85b6dbafd4a6cd536b3508b9a4d3269fc4ed0ae076bd45818ae56e31182d73ea60fa3f014a3 (by decide +kernel))
    (s 66 (k 6 9 0x450639c55530006a9a1e8d52ea9581dd59baa40093410321ea646db6c126cdc09dcba520d36008e92214615bab10a84016a2832b36e2cb31e3 (by decide +kernel))
    (s 84 (k 6 10 0x316b2832efcb7ce60ab85b1d2c2980190f1523db059ae56aaf5eaa0d470d2d39fc0ec87feea9565408f6095ed66810811339bb91a1cecc65623 (by decide +kernel))
    (s 57 (k 6 9 0xa8122a2e5c694006c315150043f083f57ee638dbea9efd8102e68f80a81ea5c623a583a66c80647f014a3 (by decide +kernel))
    (k 8 14 0x236789d172987a906cb3180d2e09d432d039821a566a4273a58b469b568190816e57031cf82a501cfd40781ca928c1e23194d1a4da44c462a23d415c7a5f11ac56a3438fc4ac8a16800d69c6d7a35fb1e8b4481586959e52b8b357e150698648b0c9ee0e7a74b0cbf301956d10a004a0029465b7c7b900635cb11d0325ccc164f700226233cdea977039815f1c200874994a96a35530ea44c466dbf5c5d3a02ee03209981e3358380f014a344f122f80198f66d3fca683fc970b325a16483c1b93188c7b739b (by decide +kernel))))))
    (s 66 (k 6 11 0x1177267066e79489d441d534355c5b2c07a3860f8a61400c866a2772c1540565b49486544c98d16b3ee0c597e3 (by decide +kernel))
    (s 57 (k 6 11 0x2a048a280d868be1078a7ba1442986fccc71b74dac7208a7bb2e6a9ca71c294fc2a06232573ea81c87e1113856a3 (by decide +kernel))
    (s 138 (k 7 11 0xae782e0c95c909c60aa0ab46ea15e28a956154b4c740fc608a4a8c7ca83c75b566e538d54c40cd4b988c974e4ae3f014a30cdd9f60e00d343d382da39a6281903718a8042f52e713b960aa02b152bc28d5440fc63db (by decide +kernel))
    (k 8 15 0x1ad1deba2b58ac0d1d2e16ea008417291a1d7352266b006b11a8d28fa8d26da266f3a166d3281f5268bd5925e6a11731a3f30cdc2c4d0ad3680cc56d2e385023426ab5d482d68c168e17f93103468ba2a716d301cc008d698e7121cd3973b02a558a8021e64c98952d47aa40bbd64038ca69851ae6062324d8a494c880b9c359f2ac121d2652a5a8c551601d3352264a3588cdb639256a2e6834aba50043a48d1494653706e9312d3ada6dcb8e08988cf368aa03bbaa560b0dd505644819ba4977031488fc0838634c9074c79954d0ca8e9ead1fc1546706b4d06b815b031ac463db (by decide +kernel))))))))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H3 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H3 :=
  Colour216.excluded
