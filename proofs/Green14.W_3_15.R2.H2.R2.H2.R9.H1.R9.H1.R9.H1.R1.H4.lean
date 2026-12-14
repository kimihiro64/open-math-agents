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

def initR : Nat := 0x200000000100000000000000000000000000
def initB : Nat := 0x8208228248208208200000000000000000

private theorem k (g height code : Nat) {st : State}
    (h : reject4 0x5a27362925199c99b02da57e972c28b6969020af542372ad3c7832b3a94e31a793aa39a140702b4284378a38913da434483e2f989daca33592a0952e88869b8b9aa6503b5c56588c644c41447d83803a6e94747c475e8f9e4d894a7a62468e6a8565496d4f53595f7776795261556b827f5b7367 0x3da03e9088a4844eb3aaa395b4383c9896482f9a8a9b422e9da6648c358b864c3b565c838e5e583a6a7c417d50944692446e474d858f80524f7a4a9e6577597f62614955537976896b6d745b7382675f 4 g 216 216 height code st = true) : Impossible st :=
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
    (h69 : c 69 = false)
    (h141 : c 141 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 104 ∨ i.val = 141 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl
    · exact h104
    · exact h141
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 117 ∨ i.val = 105 ∨ i.val = 93 ∨ i.val = 111 ∨ i.val = 123 ∨ i.val = 99 ∨ i.val = 129 ∨ i.val = 87 ∨ i.val = 81 ∨ i.val = 75 ∨ i.val = 135 ∨ i.val = 69 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact h69

-- 136283 leaves in 1294 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 63 (s 108 (s 121 (s 91 (s 109 (k 6 10 0x1733ff3db046449b1dbf55817ecde5b378566cd16bfe4b57a9f763527c90a56e4b746d3ee7f5566fb9261da7dcfec1c0e4f77b54b853349912a1fb34df11ccb30da114b (by decide +kernel))
    (s 85 (k 7 11 0xc4c11d73db2b4ff9fe8cd02d49a907322d33f7d66c29339fcaaa7e97f49d9ad5986d0b64bd2976bd491713a5c9fc2b3a64301aa4879918d6ab0a5c56a9605b9331a6dd4bd4e0a1c8ad9acf68574fb3db3fb3049d32953a6a5c0dd1feadafdd9a7da93e5a6dd17eb9fd81703 (by decide +kernel))
    (s 73 (k 6 8 0x11b9467d5e493a20d36c6c02f3334cdf32b5f2065b56a4df215ccf7da473a615f6d36f8fd6095364d3fce6cfecc6b901755d67e8c703 (by decide +kernel))
    (s 89 (k 6 10 0x1f6b0d3a54cfdfa554cf7bed3ae97643248efcd6c9e43cb76e59a4821fb36aab303461d378dd24e9fb0ef5ef3aa5dc0d7db4bf3ac934ff9cc2ba0641bacdace626795a3256bb7b564bc620f5a161ce6b (by decide +kernel))
    (s 97 (k 6 12 0x159a4b9dd6d8c16c0b5a43290f54c65b85a05ce89362b48f9473baac576c1dca75a4985354d5a168af4a9b7cbc646eb98ac67f0b7e9fb1cd6a72de355604c9768a2b8f3287da4e8a9d565bb (by decide +kernel))
    (k 8 13 0x698da9d81f6b990a689a9f98d0a605d3ed76a308fd1acccad7699e747ec4b48a97643b7ea3192b5f4572f2b0a66356891d6a308fece56e5d2692fdb3daf79ad42e9764302d49b24d849d9bfc0aec66a2de6d6841b24a179c899ed466b94221f9598d31f672f0a654d1409493ae66d6fed244dc9daa2f67eb3a9fd90c57b27f30cf1919f24e88e84fda14d0fcadc751dbbed8d58634c62b55bd3ec728424cd7fb7e9c73fbecfdef9a9d98dd5a1ceeff4f949a8d5ace4a35c8f1b9fd81703 (by decide +kernel)))))))
    (s 97 (s 83 (k 7 12 0x16bc7e54abdfed142a0f1e11e9f70b4e897ebb534e1febc9d8ad31c239f353f93df449bd5a2b70607ba8d92fde6cc0b7ca972a02f6d957e6e59bec56b2732a5ce776fb15a1527b953a524e6f06a5cad2fea8a89351bbc6c76d2fde356ffb6dbfe97f39847e54f32a4f0614f16c1c56a2946e669f354c43b7e8ad52db9e24a3e1466663 (by decide +kernel))
    (k 8 12 0xd93cfc6201b47e57c94cc9ee66e3e52e14f060af1f95a879d3e5af1a8989ce7ef81b27b61b53549b2d9fdd4d9cdf595362e73f7c9ea9a65a290f75ae7c55165654dab11b65e3ea9b281657e7390fef6d2a74515f6daad0b6acf2470543d88f1b0adc71343690bbd86d20a9b31b39fcaf16d5313f2923fbf9a6dc97efc8ac56f24671551673b4589a844bb62cadabc7e9e67f661daa0a6b923b7149a90ad4cfd7035da2472fa2c9fd5310cd6d5fcdb1178e8bc198f9255e5519c52664fe05d66b22093af592742b422182a1ef1b2ca1f45b8eb287853650f78df26a952c40af0614ceb (by decide +kernel)))
    (s 89 (k 8 12 0x7da43d37ca5d9e73f7ce599ab67fae7c8a3e07f5ab3fcb3201d7f9b94c5ecd348fecd25bf34966cb6c01fd9d334907c9f2318b23d9a4ebb11ad458196ffb28c19fda96ed8bbbd9a5887f7f59531dac79d0160f61e264b44ddfea691ebf78a7423fd2ed49ecd59b4fb35b51da7dd7eea6d2ee07aa818eba29ed2bd96fc16031777b2a727b11dbf4aba2da7d9de8a744540f9d76b634f4293ddad5e4cc860b6d62216d993fb179da2348681b3ad6b6ca818ef61a4742c172b9ac3235d7e64743ff69cd22216473ade36e3 (by decide +kernel))
    (s 103 (k 7 11 0x448691ea7dcfe73bf79cf26890be4e968bb713f1a2eb691743dab5ade8dd691df6927e6b43fd483adf23a0e6546705a87bc6d72b9bbd9cef272f4be5a0b4e77c993ceb4c6e5e2e7946e069d40d3a93dce69adf6a33cad8b (by decide +kernel))
    (k 8 13 0x7edd20da0b76886ea49f1240df6defc15f6b96f68e774b76a736c1b7dad7911efd2e92bb64f356b5b42fd6ed11e0028ad128182ed6fb599ad6c151503073cad2d8be5a0b27b0539d98d52d2ce9fed43f4a66857b9dfedd237daed6e18f32f4ea1431da4237c685da58375588d263d44d34d51dc239d987498c439cb5b89b6324ea16c1b45f2ecf8c159867d2e2688d40d965831ced6b6fcceb4549b979cdda78fb1126b5685ad6eb20acc31a4d7a425ade96db6b31347bad6f4b9cbed21a16b36aa8a6809b06d8b71f64d902f6873c49f2ab93f8504ffda27a2b07d156b627c9eceb3dafb54868474c89342d7387aa43f4b649a6b1afc23fc4d2260f10a55685ad6ec6c3 (by decide +kernel))))))
    (s 97 (s 115 (s 124 (k 7 11 0x1f2dc02eb97bd1990b4c0c26d52b711a0c39ca4df2c49cdaad9cc67f54bb7aac098ed28fb17d04cf2b050a0134e5902e4c62e92eb4abca6235685a0dedbb5b075884deabb4b8d0a1333a763a5021ed0221683 (by decide +kernel))
    (s 125 (k 7 10 0x61ba714c86ad72db499b17eb6afd393724eb1fa0098255d72fd2fb588a99736af2b09bd4c463ca6826fb0506e4dc093fbd1aa6c93bcb68774b452c358377bb14b069cd9adfa39de8e12a5d86a0675a5585384fd6d5a16398bd4f598bd88c1be5aa37eb0bf5ac7b96ce80ae7d5604e12f9b9ae5b9cdd4770a4f74b5c908b9b5783 (by decide +kernel))
    (s 127 (k 8 13 0x18d1262f44bd658ab721371f2dccb8e956889566e31673624f92c79eda8c49ac6a3a1dbad55b39be4d9dc6b56c4e5b715b4a72e6c02a0e876c474d4bcda47b36865c193bddced2ab3d670663f8696e0feb60f592e9625cb72d8fdbcc5ce737036572e5ac5ea9930cc854dae67fb63acb0d735583e5af4c59e5cb2e589c6f97aaac936c36af61ac596796f56d58ceff359f7668a5aa9b366bcc32e5e99fc8491d46eb3833267da1d8389a85b5791d23fce662f0bada236c627d75ad404367cb6af9fd8aec5343909533f341a93 (by decide +kernel))
    (s 130 (k 8 13 0x2b6d0fdcbe69dac967ff578a553e03b0a4e1b7ed8dc6cadcc3d855aa9b55a9350b53b063cb9013bdd91eeb2810fe4aa6eb2740260c94525465bb1da57274f0ec34b963a5aa9bc8d8adabfe9021ea9ab203064a65ac77bb2264b17812d34aa9b850259e158b9fdbf3a5d3f2aa3a04dcbada230679905a15ec71b6c722b5e0b50e3cb1b96cf6d9f6b60ed9dc743bb7eb07c06b9743f4555ac1beb2a755aad55a03c1ec9172bf74a8752d499cef17ef6bd0faca1f598ad0ea9b5c802a1514e9216d6e59f9b0debce71962dd8adda61d8e9689fe7ff2360949b165350b6f55b27953396c56d6dacd91714b51936e00d14ebb9619daa62919e0deb (by decide +kernel))
    (k 4 8 0x84d8dbc08c5d86b1761aa9b91d2bf72e696cc (by decide +kernel))))))
    (s 125 (k 8 12 0x7da146285bf45950ace4f5cd22ea0a829a17c956f279f214f070956ff7c4d2bffd49ee124972aacd6e1396c29e56db62faa43db257ab6e0fad59b075d24c60c85d6d61a85fd68972fc852e4f75b7a986a842eb24bf5d6ed96d5f5b50beb9fd9251546158533ae560e8c519973f17af18db48feb456bc7fa1599fe3274faeaf7f915a7583b05afd9ed256caa6d49fe54f273ac8f60af18f6b967b4ea47f595325ca6bdfb192e6bc6e069dea423dabf6d4614c4757d97f99fc36d5fc36cbfd79fd72b5ff51a17a8eca4f713746f851fa4c865fadd3e5ea99738372d8530196697efdcb867c8cbe16d5e6b62b42daf2ca1f94c588d26e879d6e3 (by decide +kernel))
    (s 127 (s 120 (k 8 14 0x25688d6115d2a333cfdee100ced72c475d78ad6bd0b54c79c9afcd1bd8c8f76a82171c6687ec7b543c8367b5c1d233b196ee97fcac479148ada1c47b42dabb48df01073b6768576047b6cede945bbb1d7eeb6b81562d155209f619064658cdf6fb5c21ed7a29d73b676af34502126ec60bdb6068c418a58e87b5e8a0441c0d52e8ae33ac069020fa32c79bb9db006a95c31649db2b3b0f0f68ac9b3ae4136c3f4a2c968a4320dc4d42153ac89c369b1a33d7dd57c962e5521d76b626e978467631ca129ecf5bf3cd8a7d82d0ee76d9f1fa14d49b5783 (by decide +kernel))
    (s 140 (k 6 10 0x44f9f66a1fa7a2916439febd77edf2d73f048db3d2ff00aeeebe7937f95edb267f9cfa2bed11a930508e9d7ecd692da1fb5ee5c2d5ab556a1326685d5723 (by decide +kernel))
    (k 8 12 0x17348ff398df3d2a17b58a5fb6a7abe92dfae4f1a6c7237db2f966d26abc0a4c535ff37ca59adb3c0c94160d5b5830beef373b6a806e0ec776a8a77b8cd69cfec65bb95a498dff4af7d578129a8ff343fa53a383a52c56066b6cf5941a9391a24c9b34df1b69fd8648aa3a34eb6cfedebadbbb547a5d6a8f1b63dbada738db7ab456853abc99a16c18cb21f258f24e6687ec55fb4ca1e47bcc8d55667d0a65f836af669cdaae7feb4c91bcb7fea639dbb555604eb285a0fd2646b641919f52a5f644c164ff9b4b9d2e46699bcfd8e32cae3255d8dcb (by decide +kernel))))
    (k 8 12 0x19b5c8fb4864afdb72fc280d93c7b768e8a990d47c92545c38560029c669ff27b89a0aa10b6bf92c59d15378dbed4bd66b105f6a6fa290b51cac8d72217235cd2fff24cd0f32d154e8b14c342fa7fd5723127eb4b8146780c15fbf4a4751a2ee6c6479184d45dae7fa8781086f1b81b8e94dfecaf1aab4392626c9fecb01a66197fb264f6035ac140f59aca97b18a4f8436f4a019975b5142f45a1da0fb696e71aa4a5dc0da4ce6a7d9bbaae2680ec6f1b0a6c3 (by decide +kernel)))))
    (s 89 (s 107 (k 7 9 0x3b2a778c273db59829ac96a9df69970bc6ceb21f672fa4acdaa3ad160f9ac8723ec9ed78fcd29727eca9ef7af4479be46238182c2fdb0584b734b4523e56a37da8791c172b32e069dec36e31de794237d90d14e88e0b4ef51c26dfda2aec3483f55e5735c8d6b (by decide +kernel))
    (s 109 (k 8 12 0x64bc63db8752e5f21e66c26580d9223cda0a8ba4f1b93dccd93f88cd6c4d33d3274e4f6035ad26ad684edf7b64b01b0dada3ce0229d1cee1dbe4a4f6435da73f85922074ff6a16a32da87c024c0ea37c4339b093a6eb50efc2621735c8d148ec34e7e77d85ad9cd3a31701d97c583608e87a2ddbd0f239d30cad6a54000f9ead43f6fecad687ada037dbb7d8c8665d299fd44791f65294b9d7549d70186609290f418664ff6378d853 (by decide +kernel))
    (k 7 10 0xd3279bde36e486875dafb736e1c83f6dcb76ac4035cba170a40e9bc6e143287bc6c16ede0b64f643519ed7ef91fb287c2cd1d351c4d839d7a4c1d0b9be46fb47887bed23f56f1be2c474b6cb280ecb9b4cff21e353edd6f502d62d09e8d50ccff32144ff5448fac16c941edf2919538188e8b (by decide +kernel))))
    (s 73 (s 109 (k 8 14 0x49522e54b89f7ef60e9b38198d46810d6b5625f2566e039b55ad7c4b1ac3295a36cb2fabeb38503766d9abf2fc1099af3269b8ce11cedf6ad75ad57e4dcbe6b6b766659270064cfe3d89f564a0b17a4dc2e6b3a60399a87ee5d873597abdad28b36eb00d237bdc82b56002982f17b9a9b836f34c85fd785b2f2b501ef1bebccf63bd367d1d311bed02338d0e4ce73966b2508461ecc49ec4b13ee2493d790db2b5b93dfed28ffedc2c56c928dc9964302f9273be2ceb (by decide +kernel))
    (s 101 (k 8 13 0x349577da03a3e7357bef655047f93db2d512da2c6fa4993fa9731c67bdcfd7836af132760d6475f67b2a5fe883e7c89f7a9906444d1983657c9032f2f465568302ff6e000279cb304f6454d9492c5679532bdfaacd6cc9ec4667bdc9ce6225a202f33872591c9efd772739884654feb12fd6cbd4084b9059c487e5648341689d9e56759cd5aff542dd48eef1526246fbc4ea8bec80c462348e43d6619f959edea467d92481301a0f8b (by decide +kernel))
    (k 8 13 0x3d691739cc920fa318bbbedefe731ce42d15af3cf96b5b7cfcdc3c46c5685e39501cf42f2fab7dafb6ab2af73529d407b5ea4fb3540b64eb71f6a437605fd70351a07966c60396ab599d16c1b05ab95267b7f6e3ffcf31fa900baafa818640b8f5ad062b6dfac1f39fb0764f65c78c7b6cbc1829e5e36b5b649367813c38672f3ce96616b12c96cb72694231fd585aedea6272d92cd1d331d160345156bed78a76f60d91cf365a8d0268dead15af5ad896837a94bb5eb95af896c50c0c0bc1aad55b8334c9d0b00eb59b82d81be40b5adc0d02cda63131c593b33e9d30766ccd267916bc60a6695db00836d431b2f1785fe64a569548ea37d5d1623 (by decide +kernel))))
    (s 137 (s 77 (k 6 11 0x93409c9a1f9f3cb757ee0439dea40955b255bce613fa90480b99c066354be1c6b25a22a324af49eed2c99cf833cbcbf53a582937eacc623 (by decide +kernel))
    (s 85 (k 8 16 0x10b792a439dcff5487b4c77237e94873b41fe67f7de6b5f3b7fd7274188f933fd2a6028b99b54a42b558c9a7d9ed4a4fef96a529649367d18e97da0d926403648ad93fab2462361d2da5a1960fb17ecfd307d04560428dd64c764daa72df5d0ee154dda69219db1d96e7245669b02e1acb06ff6f9717f5749adb6544b59e847673b1726655685b268adf5640b9c9f354c436727cd533e6af0e63ecc76c1d400086d831dd4ec1616cb025268aa0090ac1b619d331da6afb3b0740927ba9a23a560e8124f6036cb060206ddaa1dda5536e34d3211d2cbe5ae5bca8b6618c4b (by decide +kernel))
    (k 7 13 0x44d2acbc084935b5474c52979d08698cc6d56859edaab3cd6c8d26b0daacebbb08b6e4949f778c65cd6db4139db24e864fdb99a84c09a0cf69bfcc1ed29dd2589d7a164d4a29dbf3dc96fcdf18ef114f57693a663772a00847b42eabb1b1dd69bff2f41a7461bad37fb2a1705ae49ace69d26f37f8831d8738b85a05a0c6b (by decide +kernel))))
    (s 65 (s 109 (s 161 (k 7 12 0x2177263e5bc5c2d280e2f9698cf6a10970ac932b1c5d28974fb41a679d294e90b1e637b9fe91ccf78deb4cf01ccdb1d285712d17a9980355963b85afc141e663d5a5c2621ec1d43d94cbab3ad52b58e9d56330eda4b98f007c592ecf69894a0dd67fbc59d649ea253a603a4f54a50bb1c9ef07a6006986af0e4be7455adf51d6c9d25ac7455a5b74b5ac85ae5e3fd5d8c0b (by decide +kernel))
    (s 185 (k 7 14 0x124d6864db66780e169f12fec77b4794ff9fc8723c2416b603697f63f14e50f301ee48f6bd789391bad1e58fda879d6a3e2d161697e246667340e65896c1dccf1e858ad61a47e2fab7566663ada6752e337e9526312f0e2b4cffb78b3afd6fedea7ad56bc6b526685d8c0b (by decide +kernel))
    (k 8 13 0x4296d03fed0043850fea12f2385b2f8b8593fa97a53a25ff2d1e7c598ce6acd039964a74c97d583e75a1625fedea3bea6a1fa7927abb1816c903cce8da64f637d19a14c06fd7898f2f63342be264f662df625e1c14cf30a5c144927b231d91a45aa5c8e6598b7df29ed23997654fbe2d068a97fdb6fb07b27ffac726312ff6f5124e7ee92127bafdfed12ff6f50170b0643fa8096b1dad4a7db902d59f1675b240f94816678f9cdda43349ee525cd52b5899a1703517c674faac72962eec75b26612ed674c97abbdab413e1397bcdc22115b0d54c04f8b32c0763b (by decide +kernel))))
    (k 8 14 0x228aa3d3d830060e812cff50cb102d52216c1d6aeac870aa90025b33ada47f9c4f29a679b394a9b52605ee5880e0a0793fa9312a9ddbf48f6455ccfaa980f526d9ca12c569ed0a647b201d8ed92a0802c9ed83a47eaff2e44742db2c582d39f895bff124793db33a482e539765b923dc245f451a68cca5084c0ba1d98f06e340f5dac1b7dad594e4ead151583789862dc74582cd6ad420133a21e1663b7848feb27f91f5675f1ec93a24b165eb5897997dbf7e0ccfb8733e94d76e698af795b56c941bc7d965749e2eacebb9a8c20f1f9482a9371a67849c8df3335c9e50ad3a219968302c6b (by decide +kernel)))
    (s 57 (s 169 (k 7 10 0x11fdae3dc99c4f45b076cf13dd77215e8b11ee59881140998f06b36ce07e5efb5af11bae0e178fcc96fc0b418d6881d18531c5a0c56da583a0430a4df68d625e0d144a778b07cce8039a9ecb894fc3863e2c97cfd4c1df1a7347764cd6b6259d6c3 (by decide +kernel))
    (k 8 14 0x25ae73bdfbaa442d6c9a203b65920313f735795854a2c46ea01d576d8c177b903a93a5a7423cbb4effac0516c463c1ae40fe4b108f16a559c0f05b2784bc1c8dfa5271e49905bfc005a0c6b249803bed003342b9800a4cf6ed49fc4f1af062b42bead37d6ffafc47ec80f8b94c8fb3c7d97295218d0688738f7db870ef29b498c776259d6c315b55afb9d6b6485764d16074553d26290ad59982816d90074d8374a01074a47c58bc6800998f93b90e7c903e8b753ae03d4fde74c588f0739f5118712f92c4d42b70f6391a432906058d743b (by decide +kernel)))
    (k 8 13 0xedb67b9ef2ddcc9ecc675ee513ae940b7e62a895047898008b508677023a2d8be4b500d93db95ac05867af3a18ec6eb3b50f3b50f60b7605e277d1635d28ded5ca04f26a53967add6c0d1d6eac0cbfda81fc5f2cac2e9497ef59d30747be10d085cb0661c57d5c24cf35e078931f16bc4685a2091d52c36ad83a67616333ed840359d3c1bed13c2cdec7b27983a3cfab31dab2e0e4fe27bed939dec941f174a49d7bfaf60c75ced2dfa0c0b1aea7663b (by decide +kernel)))))))))
    (s 96 (s 109 (s 79 (s 115 (k 8 13 0xe49a449999cfcb2eb5e32d6ee8d323eacb273f0eff474dd681e23628e7f544371c4d34dfb48f5b4b2b5b226c471827d56b72189d5fa88d9043b23a6f4fc6b2b1039a9ea4b1c73f15aaeb2e37af53febd1fedea3a1edb2c52c46670393d965d6ad6b5fd52e5d62be33da475aff826db6d5db75d931389afb601d391a5389acdec87bfa96d51c4dac951176217366651b55bb445d56d5ec4e5323c2d5691ec93e6590eeeb747d7292eeb4ab4a7755913b1ead688adb3079190d0b (by decide +kernel))
    (s 120 (k 6 12 0x336e9dd696ef5429d696eeaf74bb001fb94212fef15aa407e2fd8e7f004b93d92d97fd5f0721a14a5a0ef69a6d5a5bfaafaf668513322f8ed54748697888add2643e54dd5a5bbaafaeb6a1133626e3 (by decide +kernel))
    (k 8 11 0x1ed65b242cf6a0df3816c912bbe578f3a67cf07a343683286fb40ba90acbd1a07a8fd54b8f64f1e04a3e4d4fce7e8b55896135cf43a5d86d0651d416769d5d327fe2fab42b2cf9ad6c97ef15b27b106941ee4269d384a17c5fe648f6d961350b518248bc51ed7ed89719114ff5293cfb5490743126598cc57aa290ace9eafad5685f1e995bdce04835c16601d314a17c5a8df68861b2790f19b8485d5f17237da9941dcf6975579c44ff50e8495b8e8643 (by decide +kernel))))
    (s 85 (s 72 (k 7 11 0x1a360f53f41a35a0472b7ab74a93ad9173349b74439c8e4f68cac0e2c285b40b46c0cb9c2ba981ac2a4f62bb89a2795eac853554188d7a23d918c9f645d6209eaa071213c14d9243446ca37cd54fe0097c5ca4282048af759acd0d3365a0f868df1b78f651ad76dfe819b3bfea1039aadaacc673b (by decide +kernel))
    (k 8 13 0x2b371d32ef9c2d162f67966d4982cb6463dac14aef68924fe27b2c9fd074375115931c258bcd71340e63472b87d0aa4a8ac8bb74f910630b62fd9115931e8dd7ce212a2badb3362b6add9b3314c244713456966f08c7935f6a530b4aa069b5cede59f9593fa530b4aa0ecc0b39a7354a419f0b64c25cb75bac09c24e6f2dc2dcb6ad111230faa09a95c57d5b2f2403136a65b2124acd2a4034060344b21bf403406244bba1f27d680ee6a97ecc0cdb9a7eb0272b40e69fad89b5617336ca821db215fef01b25569936618d76aed52741284baad0b (by decide +kernel)))
    (s 91 (k 7 11 0x7ab2c1dd98e5685247a1bc671d65181c9c33b27f2632a91cee86cb659d39bdd689766465c6100d4bd6aab78d8a52fc23a02bc6aae47192398e3af0b48557659a40e639325b852030e6cb55d0d0b5cf5fc10a4e6956f57b8da348512b78d9cd8cb8c162f42e86a9b9fed64aba5c6905eaeb26742e470b02af34a56e1e3745de1593a49ec5fa34abe0765a2acd39f872a9c699015503a1813 (by decide +kernel))
    (k 8 13 0x2b6b25530131ca5171d5c25ed4fef99a5dd96d5edb25dc79933f578fd900da19f36488d3da73b9cc5cef7a45e732d66342cf6e4d93f9130f626b5f75bd4a9b05abd53f5942f8733556d96c928fbb764f56aa74d6b73370f6622d1a64c0ce9cd6135e3e0a04b2cd68f3d64f6a3055388d23812cb3a6d9f578dd777698965e16036868580db300d259ba047f0a12d0a01feb849d3f6cd5960b23e2c47a364da55362b35ead51053eaf6daade365b4e75968581cf699e6fb499d53635a38bad64ce6cc685f0dabadbc5d983c53b714b250373474c07eb378a401f2f6d0c06c5e992af9ce40dbc6d89b8c2b (by decide +kernel)))))
    (s 101 (s 119 (k 7 10 0x8b57149b6c080ad316593398fc97356081d12fb65f64a75df6f5675965ab31dd4ed76a9d172601a9128b93507b51eaceb2cb5663ba1dbad62eda3c6229f9d733bb5b56ad2d9bb256ae6c8f0e746582d2bffd61d9320eb62eab (by decide +kernel))
    (s 115 (s 79 (k 7 11 0x35320c7e0be7e8d5265d6d838102987e7358f49760a05d6ecb2999ccf186f7a934dbd3d5f3d8894d1359b5a69b0f82d190e16dad78da3c3e0a0727beacd26929de24f89927ae6d4ed92f5c9327b8198ef41d3 (by decide +kernel))
    (s 73 (k 8 13 0x7ac8c9bb79d046e16b5b0ca57aa62ffb4c8d37db5cb250e76db64eb5b9387d5457d5c2d9fc4952659f24d5623518e5b99a49019114616ecc469665da45cdb98eddbaadaad2874f07fb7f6e1f0966673b64813330faa72cecc569669da63b25c3c9f674e6b1496624d562923e2d62e65e17b93272daa6d5681f0b5498739a749adf695e8af56ead0adead14d3593ed569ad0ffad6e2889c0c56c9eab4931309f64485a3bb0f05b8793eef6b96227d58ad15a41b27dc321e364421698630e9befab2afcb (by decide +kernel))
    (s 71 (k 6 9 0x1ed0ee7b4ab3da1dcaaa7663f41b85a7e315964c7e04ce77f3452a3f9aab74f8a25da33c3fcdedaa4f1699631dd8f86ab7e6c6dd1c63b5af7274c3cd48eab (by decide +kernel))
    (k 8 14 0x2b6817a5b2705acc9e91f560a95170e13ebe5816bb40a6bc9b84cc8499673f6ce1eeceb24ffe19cde0657fb65dbce6f65d873be185f952ed899258b9cd5262976396f930a89226ecf0bf9b134b361b4cf72eab0264915bf976efb697663b2e627d12ea9d186993db669717331d8aed768705698e22072078fd11fa514600e77a942f0939fa8de1d511ef53a567b329764fb3a783c9bb7e11cff26b967afe6970c7ee34f800e7674f26e11cff4b2c9cff0f3261ac43a604fe692ec4c7743f54d3b4a8f6d961921bd36496540174b5ef21d6ee12f4bb5898640f3a694f8763 (by decide +kernel)))))
    (k 8 13 0x6cb664f64b757cf21ed8637d832a64b4170e54d4627a2c93a782e0cb26a65d8c9495abd5bb369710c66e0dc6b8d567459d7f7ae756e078f810eb2398d97dc9ec339b43b9a519bc6f36b9683693c7afd9b60210ec7239c9df13417048e138047f5827447fa293d86781ed89b85e0e669d76351816a905cb759b5d1ea9ce3214bedc2cefeac871b54861d52f87d19edc3d8f569918deafb274ceb81c8f8b (by decide +kernel))))
    (s 97 (s 115 (s 83 (k 7 14 0x36483e0349f78b4df12e152dd956e36a7f5b5eba6686a4d125c0a6e342be2a4ef7647bc6c8b7e81854cb75b409b0d2e1d32497189e2dc5a81b55a65b24ed5e5b956e0c09b0d2e1d324b13d3db0d54c0a45c815505cef7644fe6ecd3a1175ca64e993ec86a2b6a9f8d950ed26997eb69bed4995673b6ca327681f6404ee6fcd81b136cd9330e9ce6c0faa930daa695a4cc8bcadeda6fb15d3c085bb2ad528cdeb (by decide +kernel))
    (k 8 12 0x52c4f3c56851d980d22ea1eb39b0b548f59cd7aa2cd9ce54a2f55aa404feb74d4d7a6e0a67fe4391aed2af9b549d8d9fd45973aad56b2c567b6f7a45caf2e685f26a8bb813419cdf2d4ce684b2a9b75b398b767362b366ab4af43cb2a9bb1bb457bcb23dd175b453098144a9bc5a8592efebe5a0b2355b2056d179f5b723647b05f3e411324d8296e2bd9cd33d56d16c4eabd1aad15c59626ab672a723daad53ce6db29927d951ced0b05acaa4d56d173905a8ce72a36c8c6ef7759464e6fcb653da5cc8e2b54631dbddaad46eab54739b9daf5e0dab (by decide +kernel)))
    (s 125 (k 7 12 0xcb55bd5f5948ea14b93d85133223321b325b2cbedd257b567c9a2ea9727b8ca25cbe493e28cb98533ae76bc7c96d6da1cddea3a7cca9c8c06e9d56bf66a64be47cd462355a948b54b16ae7c0552d2bc49172397372dd65185dc8882ad78dd65eb02ee58294d78da34c9265ff558a4884119f59d6e920f91d0b91a0ed44e596ee593e6874aef6971cb76ad5cf97b519bc6f56996e3 (by decide +kernel))
    (s 121 (k 7 13 0x3ed99a14f5691fc93b846fb45a64dcc1d2d05aa305aa778de6d7264eabea972a1b3c272c29d8d37f82d849bedcba8ee111727d73483970991a8c1a976359a0a55de36c788d1685f036abd5a548a05a779276b3c9b6cdf68a149782d59a658e753eec75590d16c6479829f378db8eb2b36cfd342b01a0ae3aac577ab4df00d715592ee32e7abc28b7683 (by decide +kernel))
    (k 7 15 0xd905af1b0da55dcbed5a65fb30d1eff95ca17a5a928d1255e9f230b2846fb32c8e0b6a88f5923a8c3241e370371e6d15a5fc0fd6b688c936351bc7d962a9321429fa4648dd3315d7ec52a7149b691aa4c9e374bb3cfe6d6976e384c158cdf643e9a47a5cd7eada1b27a97e8cc9255b29910ec6e5ae57214cd2d94cc8ceb81af44750d5fd61b4c9cbf208b926423345a64a4a3b1e0c0b (by decide +kernel)))))
    (s 89 (k 8 14 0x3250465cb5d64952fa56e7b58be8a985393a766194cde5af18b3655d8685362eeb39a7b4c3a658501672e4c0b91b0d3aee5b41d0d86b124814dfea586d2095ead46ee450b5f0cd510d6b94ad0108d40d070a013c6d269d197134985bf0e44d20db11e58845d869bec8f30cfced6a5f34a9b183b138afd503743bacb6877464d7afed4ac49ead8cc9ec9843a5fda24c3d6b519eda5d278e711ccbd2fd408149bd6d4be2b78dc2d248665d6d4bfb2475aec50d06e3 (by decide +kernel))
    (s 85 (s 103 (s 73 (k 7 9 0x6934b96d72e3607d6a3349570a49c16fdf57ddbe87e14d474582c093b9651b33a8748d9ae472d853058069519a4d25bb72396d49f17f9e3e8a534474d7365c545d5b25935394859b05b232703a1b45c9a9d0366663 (by decide +kernel))
    (k 8 11 0xd915c5dd95cb0ad51aa6dc685745499d3c6e52242b73689763b45aea7ce9f79b44f93dca5b207fd6891daba1dc263b2638b9cfd733467226dd46d5ccecc774b6d5471966017142b97f93c7a8d96fd09669b1e7b9e2a2fbe66a83ca109669b3e77364e0b5cbd0e12db9c29ed03d0ee534383998dda3ae59ab689333a2cc673b0da7cec8160b4b6cd64354b9f3e2f2699009cb60b6f6a9775b17bd1d7d7c5a8c66b526fbfed3e1e6e93e7e96237764b326b93d896ca75ecf20735f68ae27c434c76734e7674cb36ab4ebc9cf690fb275ecb32629f28daab44b3a7c90e1d6cccc703 (by decide +kernel)))
    (s 95 (s 119 (k 6 9 0x55a9415e326ff1e3a52829d96e9b1e97331aad66fea9467dd6fb599134cbb2eab1cfe4b9f2dbadd28973b2e074b07fcbf666663446a0662e89027e305a95fcd54cb599743 (by decide +kernel))
    (s 125 (k 7 13 0x25a1401b4701bb5a53c6d576f3235b4725a6dc92cc62e744a7d473bb1dd8f726a93334727b84fdf0331a2d802f9c9e326937600bebac81734a72d9edd532d199d4206b168cd9aed15bf5aa14f6b4a6a3 (by decide +kernel))
    (k 8 12 0x2b46f2ed55a43e5b6588d9cd5bf4cd0ed569052727bd1fa88d7a21d972d33c93399e814899939fefd2ad0a6ccc7988d7a23d946d11a14ccb93dd56fb6b2f1f667c342ba90068f3e2d174f14e915aa5970e990c56a9f2473456b132e7659cef56ca73f54e5b668cec3dcb68ecf6a9ef4c99cdf2daafaea76ab7c59ea4e060b416983a7b7a67ef0a197c974a50538c99e8b33fbf56aa60a75bb4c873b1d80dec9d3dbc12cceb255d4bef75b4bf54c14ccba7d9254fb386508a42a7c36ce941b66a737d954dbc60a6c58e52b932fb39b279cd52fe331dcdadffde4b4f6b973fb52e0743 (by decide +kernel))))
    (s 115 (s 137 (s 79 (k 6 9 0x2b245f480b93c962ef4d26b174a639abeffefc32f56bf18bb3339d88df2b3ceda2f291f56fb49f1ce0ee23756a53a073fb19d3 (by decide +kernel))
    (s 68 (k 6 10 0x286af752626464fb2e5e2734afe497656ed79925d8a4cb364976766c1937272da0d23fb2dfeccfeaaac72eaa599fd953dd9d0c1688164f6434e77234488bddec4d227d9d3 (by decide +kernel))
    (s 90 (k 6 8 0x234e7f29a293c5ccebea6852870c7673549867cbeb6270b48bf91b7c48ba893f52a5ea4b9fd7a3 (by decide +kernel))
    (k 8 14 0x564d9a7625ff69701355a74f5626d6409da4d3665da62832e5a87d624ca5c526ecd962b4756ea5df56c9e7552cb84fb3a647b25b8c974b4b99ed52e46811ed5e0111776760c77aac455ba76244dd1d92ee73b52376adf755c4dd1ca7d0c522349f68dcb7f5c2dfaa5fa227c90e74a419cbf5fb3db414ba9dd5f668924189f556534f963249241f566cf8ec0e6caec0e5802d49aadfcb96eafbe78daa5d0e36f1e3993d90da9fd8abda9312ce779b6ef72c734e82b486a91f9cced898ad3db259158dd4e7f9b449d9e6d42fc7f931dab8db3a3265f623688eb8970b757eb1202cb98e6d233917a979a3a1abe5fd6eb5d8c5c09693a625a9739b (by decide +kernel)))))
    (s 116 (k 7 11 0xec92fe8ab315ce67f4a4d9eb6f8e7777b05a2b1dddf689d6d8e5ad099ed39fba90b2f52e193aac79a17393a25aa5aaca666aa62192eeef6ca5c0af47ead39ca9886b563be1b439c6d563cccb71b098299dd0d99f9b371bea5caace7777f7554d8cb865eb2439ced763be1aea54aafd54a8763cd998ad9ca8d120e76bf5da9d2c7c9b063ba1df254873fa1a63b99dce4db8ad6ae73f5e8c0b (by decide +kernel))
    (s 130 (k 8 11 0x1592af44a5eb4b259cfdd3645cdd34b8e717199d4d0e51ed42b4a955c9ece9d664ffc920c9927d8c6d56a9f6e8d768f2b327bbdd9135dab5ba527fca68839aab327f67b54b39da17336dfa3c5a9063be488d15fd8c394473b2dae35a96b15b4527f1e48eabe4da54fb1da664f7a3eae16d53c7d5312feb237f23fd2eac92e54dd8eeb23ce735920dd648987154eb9ca939363b1e29673bf59139a1a14b93d99699523c7ce7567d72a5d53733fadacbe03bfd1ed22f6339d8e4c3b6331dd0ee726de86d0ee3d46b9517f58ad5acd5e8c0b (by decide +kernel))
    (k 8 12 0x92ea849932d6b7db45ddf478ab27b666ebf56252fb4cf52753bd141544f52a2f9aa98b8dcccf22d19fcd2e49e31aa4cce8a86f248f517a702f721b4cb02467c36aa807397dd64cf5aa21e0116d0246729526e6bb516bb687f45f5e4d3ae04b180df542777d42576c9339baad76ee4cb3f63ce5a0587339da65544b1cd1649d9accec7faa0591ffd59884ebb7535f963f33f7363fa2d6b540b9cdaed39fd0ff450a5d93ed3363f6ee67b31d673a302cd6ca687517d644e9267a3354db93 (by decide +kernel)))))
    (k 6 8 0x1c953ed214e4a914b32dd6c660605a24f6c9fc08878b938db4f836cfec52058a7ef45fbc393fb52e07237da41c8e5b (by decide +kernel)))))
    (s 77 (s 107 (k 7 12 0x8c8138d99c3b66baad3d460905d2ccbe1b34a9aac4b49a15c0bb2f1f11d17334f9f7da811b9995656b6970b6fd30d9ce8554dbc69cbc6bda8790c569bfd0f01e4ec936095afb65e36094cd3e3e69443459fc472a745db4df2cd0a137df9a1e03a8ddcd5177f4565b7475ad6d12a1e37336e7f6a6fbf9b4ffaaf27b778a990c1287a29bfc42954ed167f6031e6999fea90a9d511eb2a30481266937d0b01cd743 (by decide +kernel))
    (k 7 13 0x9048969366966b0d0aefcec75b506be449f9824df7630269912757e6497534d9beecfea21faad0fcadaf1897614d0ba1badabc7f0f0916fd58ebd93ad15e3ebb48311d193591ee76bc7e76cd7f595381a54464ed78d82d31a57b34a708f735c9ee86aa47a4f02d0133f59af1f39d8535afb2ac99bc99bdbbf24f9c8c48a9a4da9c73f9da5951e8c29d1623 (by decide +kernel)))
    (s 73 (s 103 (k 7 12 0x1f699ef7f0a298d49f6514c7f5f645699c16982db342bb25df5a16035da04f1f31ac9dad76e2ece7ebb487a58807ab32b3e4d4e97df2477b7bb29a3b8eb2a703319ada7f91fafb9b57f02fb3f7a1f53ab4abcbedacc70391aed02e4c0fcf05bf7852aff5b76f2e35301a73fe4c0cc685a8e8b (by decide +kernel))
    (k 8 12 0x592ce2d027341bd39a3bbfaff6b5605f676f3a064e875f5d8d3aaae07b9acfdce5cdcfc977b92be00eee4f7c35afaa5af668ad83954d7d97283a64c64934fced9a76674a2feb3481776e74aae861923def6a71ed0a665d8fc06d8fd3353b93d80d414b6eb5db51df0e999dee5089335e7ece7713514b33961dda8d325dac4ee76e9a1dc9efb6ab2f77de7b5cb54ee0663a2df267a1dd69d783a2ccdd6986fbc2865cd6eb4a341d4b99c968af541531ca918feb09beb589b5a9dcb05342e8603 (by decide +kernel)))
    (s 121 (s 65 (k 8 14 0x59a418d302a5f892261e65db8b5e97ea8347be111337deadcd6b72b49f79f12a98d325649d32c49daddad685c258bcd2cd31d4f8490b01b737e690cdf63bd84dd663b0276b48f096a28d183bfbfe8953e93c1ce2691720fa8d42c57675d8c14526c465140c15cb7eb60cf72cb214c16c6c0d6ac6d8cc643d93fcadadc97ad1531c95e63fb5a47461515721ec9eceb2ca3029dbed96ccd0bf927519c6d24eda4e767587322f46830ef0a52ec86d2e3bc1843a7d96484044bc7cb2434ae7f6e341fac5f610ecb49bbc6f9a4c3af6339acb58867831c6a9b0261b7cfcb56ba5701b7ceb46375a49a7de0f5438c2992efd4c39641ba6cf037e6d0d0a6e35ac06b9d2b37da1603 (by decide +kernel))
    (k 6 10 0x8f65d6956b374b2ccd216c37ceb4c4f2dc6496da4dcd3013ec9b7c9b1cfc9baf1b2be6681342ff6bad264d7db489e360b6accc9730d7a30dc2796a16046e6632ca326fb4f8d3ac48799bedc763 (by decide +kernel)))
    (k 5 7 0x11b41429c4d3182ba428f1b55a65e6d4218630ef8d66a2485bec1576b940ebf65ccc683 (by decide +kernel))))))))))
    (s 90 (s 120 (s 109 (s 83 (k 8 13 0x32818583798527be549bc560bb4f7b0d4115d65f93590f4cf6de2c36665a3793a52e1680daad07797bfb355a8d2694fc2a9385245caac99d5f66f99cfb602974342f94c1972b50c86f53ec06d0366e34942b1bcc1ad9a32c52ab589825cb52c0b4537d80c7f5543f0aa127b30e95325fb6136737ca4c5274394c8c6d7033a6890a6145fd5aa8a4f6bf6da9b6da7d75d9fd91e0b57bd1ad4e6b61a140bdd355ecd99d997134b7eab452c4cdd9bee97296e35fbb8d83bf721d8a6ef71afcd018ecc6e3 (by decide +kernel))
    (k 8 12 0x1869775a43cf6a1e5dc9287aabf640dc5313f552f554c74e69550f40cc4c063b49bb0d7da35c5ea9be5626c366b118561962e742efca75cbbaad7a53d24b835b1331ba8de23c18ac1e80ad1c47cb558754c75ca8b9d653273b5ad07c35b3414b5a61bd973d0c46ea8b9c4a676eb5585220b24e3526d40cb99d759fae4fa4bbc9ecef39bf445cbbe0c4b34913ef4526efc0a669ba508a44d1499c9ec0789281efdbebe5a1438cfa25c9ed8685311aadbafbf93758300e936c85eca269731acc7a3 (by decide +kernel)))
    (s 101 (k 8 17 0x1f69d7ea349172a1da294103225d74981790aecea302fd6c84681f0a74eeb72dc5c2c2dde75d0659dbe16eb11d17eb8e9621aff5d3d8b21aa1f698ed56ad55783064fe57813a423eb04b935488018255aad51e8c4b21aab5076086a0c6c6a9c0c59cee1070763d7d509e24086ad6f5d90839dd0edb3871ee53b7264b94181999cee676636c8c7f0b3388beb14e0527676212a02e7031daa5f6bcbd240bbc0ed697751a24d3c5d91a40f66597149ea4d993c3383205ccd9b24b8a5dcb1cd2efb5946d7219b220c59b6c17af6608c89c4d849062c067928f882af4663 (by decide +kernel))
    (s 89 (k 7 9 0x8afdd7695ecab8528ae6b30140b0cb977dab780dcb04cde3c72d88c14b6dde14dd2e445a4311c011a3dd0f83acd53cca336a5cc7990e954605da8f74bd14e8464dc144f35829a7371becd2442a68a0352e86e3 (by decide +kernel))
    (s 85 (k 8 14 0x1ab07d5fad8a16ccfe8686afd53299a8d9158fc70d64a97e20641b34e87a25b072e7094aed46790b15ad7ccfe82e74679fa818cec178f89a85906d47aa252962173cf85ba77670336f1375225c4e9e3d08b903d1fd70b667e8bd782cce367a3a0d5b6556d6d42cdb68e80e4b90362c89a644a4f18fc3295c7f5de80e761993d436daa53398b8ff528fcb1e4d763178ed6bfe67d526c9dacb9c0c3999cd6b57d22dd09f45a797db8d33e86bc8739a1c73f0e623 (by decide +kernel))
    (k 7 10 0x1250fd92a73a2340ee55634545b180ed692e741a2e900eaba1bac26efa2d134a935da14e870b290a5cfcb357f39d9640ba2c47393db4341e8c33a715b03e1ba7b0dd1ade25d1233ff0a7aede67d186606968b276f0a685d0f1467ff09bace9fba65290ba1b8d8b (by decide +kernel))))))
    (s 114 (s 84 (k 6 10 0x115cec79e4d6e9d06028bd5a57ca650b62ea807aa83a19a56808484f3b526c0c15a219ad6bf2b31e0c156914e943021382e30ac178fa2044b4cad09f45297a2198c6b (by decide +kernel))
    (s 156 (k 8 15 0x8585aae8e0b4dba69aec42a180f46f9cbd0a8f3971b179348b9a476d0c39e52069a278108f06aaaa042305c615de4d264ecfa9886b4503d551f400da3a4d71b1673588b3fd445c7285f8919e519cd28423c182da3b8451185709876fd4c4358aecf2935019dd447830a953cb8c06ea98c0745a4da9afc33a4d2a689923e3702980d008a1ca45ba0100e101c38631ace77ea0529021185e696ee67044bc1c267049e4c6037145a2b8680148952c41c068a83d543c4743dcb10d661b (by decide +kernel))
    (s 147 (k 7 13 0x210388d3b16ad08067c18289dc057aaedf57ab621acf2888c19a6ab40d64344e002b15deab122830615eb834c6359ced3285f978b721008568cf5588131834440d6aa7dc684e15828c9f4206090ca944260400ce7674d57320711a362d58027a4b774235248c78305c0560a97c9167dcb72a5b10d661b (by decide +kernel))
    (s 57 (k 8 14 0x5668e0e8d1729fbe8a3a4d71b163fdbbdf880ce23062a202bdc990d70afca3c288d1a34749ae362d26a033e0c544056095ac1a4a65bb0631ad99d668e0ce407a3ccd1d2698dc316ea2749a80c783042bdc990d661b050494c6342b4a6381a243227cb870e6a0ab94cf08ee9ffa904a86033a70a234e8b862c149a80c783151015ee4c9886b04c106a5704931913839522e0410d443ca63103bd9ffa904a86033a75db (by decide +kernel))
    (k 7 11 0xab57ce4c08868807a3cca151c0ec5c2dd0273db898ecd343dca332b4663c19a68e0427f502718568c1cc91eac6b5511395532c07a745d00762fa6d25c8c76e9a1fae8ccfabb34a90311e0f368013e221c615864eb9975310d75db (by decide +kernel))))))
    (s 126 (s 109 (s 138 (k 6 11 0x2d4e71a5d986d3bdc7f9da6ae243a6834d22476607eabaed406a634691e674ecbb5349d345a3c1638d465b5abedf596e74bf72a53a6ae2cccb84e8c485d1cad2fcb6b70865b5e99d6e1b (by decide +kernel))
    (s 133 (k 6 7 0x116f1ecc02950107ead6ae85f8b70dea81e26d8eafb2ae76a675a8f540f7b4ebac9ed0aec72939fa0ccb (by decide +kernel))
    (k 8 14 0x12aad7eaa018016bb6db7052ecc376a038f7080e7779b22664a4a4b4bb2dae10576cc36b34060754037d2ee1aed9cee52e0ef26623adb59a5df1e49b1ead94d568369af932c070bded9e2ce681597e3b5d5e3e0386e808d59d270e75137400d5506936100fde7f61b5098578c06893e68675d8685e2513546e3d5addcf685e2cccbb1dadad0df6aa683b86c4645ba9012024048e573ba5afde38300f92024aedea9d20afd80066454475db39ddae3633dad35a6b933a07ef2774b4b5d88f773b01a22bf74a03266aa24035c78f2a56dd58d53733b (by decide +kernel))))
    (s 119 (k 6 9 0xfb4cf724ab8528b71a434e76fb607c9f26ad1e0c4fab4701e6533871e6eb5d6b570bb7e8c475954e02ef57b16eb6a9abc1eaad7a7a302c6b (by decide +kernel))
    (k 8 13 0x4674ee1f9ca6728c80b95bc906e55ab03d4635929d701adca2ed7ef6e42bed6a6691e6045930eaa62653ec36ab781e7f601cee8bd1e25b7ef2da17e8f8bccaa635a73ba2f06e1b11dedcbccfb3ff2ae144cd975b4ab856039505b3ff0a0a00eeb69ba7349965623322b54fd1b87eb205d6d70fb70cb41b9743d49d734ad077461d7353b589e2a95ad46a944d2a8c5999617aa6d4bb852de2dd478b7d5f9a4d3ab537d81056e1b62ef26ff63defa561a35c133fb62cb273f2c9331ccfecb2233adf9b6d3aba61b3b4eb0055cd277c9ec5faec9fda56fb5535d7db6dd35352ed486916997264052035acf69ed3ad88230ae86e3 (by decide +kernel))))
    (s 84 (k 8 15 0x1d3abb589f15c06d23c8fa770028b70d82d5f60e814e7e83638a5d6d2ed8ee332f06c2d822d8e357dd8bc898ee351829a5f23df31dd8ce8f698fce721f32d58d70a3473f80c5ae794ebb67298b39df2468f6b5663b85ac0eb9d40f06ab4c7e51881b79a55bc5858de49e48ee6aa2d6907eb62b08e9b58325b073490c47a331eae64bbbd2de018ba5f49cfceb26e8951b0db28d535783f48b353cb4699937325a9ac328ab47b58d625d174cf45a6505e652a7fe21d96dbd513857960b656ef61b4c56ec36a972db05a54fef6b4419ba92c56dc61a61ef7e2b3cbc76c962b042424c1096b5ea8a856231a743 (by decide +kernel))
    (s 138 (s 119 (k 7 9 0xaccce5bf55400d8f44efa544d65d99d64ced546c351baad59a7cb89a9461ea5a84783f5d3d8f54c2dcadab71b8aa0e767352816d0eeabc1e6d2afc460324b34dcf488f7f9427991afa455e8c6b (by decide +kernel))
    (k 8 13 0xf525a35e060b96a9abf96d50b0e9633ad5ae48363ead638573c852d6e332e55ce93498c3b270d84d32e77d863dab1dc6a385b9931fb56806f9c801a62d334583858f82f235fab50f6a0da9a6d853e8b0663ba9dc308d65b67205ce4c767b4e8e778399dd2f2d1ef2440c698d7665473b7e1d708d7a962f1b4c7ec0e99d60f92758762e0729807b40669a8c2334c91a4cba3d070911b34234d37e5ea6efb23a65916729dac6b0c9adc222e81d9cff46f62e13b4d588d51e5e0f4663 (by decide +kernel)))
    (s 147 (s 66 (k 6 12 0x5501aeb429359521c129ffd7aa1f559d7b9abec6c394a0c51180d1b16a99e92a3f49904b1af56b1ecfc532c86b9c5697ec3a18e71a0b5a8c2b (by decide +kernel))
    (s 57 (k 6 9 0x139d38ab16ea2784c783151015a29de14a764dd6636cfd5b53f8065a0d86f91075c5867c5002712fd54635e2fad3a9ffb8e06d9e699fd85058831143 (by decide +kernel))
    (s 12 (k 7 10 0x18b0d81bd1add43fc198ee954ec941b1dd46baaeb277b1c6a1c1b140c150082358973fd36fc365a10831f2dadd6c3d19271a270d8e4556b51856e9a561cff5c62b3fd7af32b52565a120c28542fd9ac1dba168c4743 (by decide +kernel))
    (k 8 13 0x3c9289e37e2d6ec3d0ecc774a80c70d2308cedd697e8431de0d8a062ac943d2a8d86ea35d560b87e144e37896991ce99602bca1336dc365a17288cc7a315bbfc9c3e6439155ad4615da9adb1b1fd69d4ffdc6c9d3e06083f54a738578a1788d61a311d0d175c1d0e31fc237b146d33b012c1c0f113d40df55c287d94227b11435c801ac5b3d084f7cbc5f289e62808f473973dc3190e715ad476ae7d5a23a18562bb (by decide +kernel)))))
    (s 156 (s 66 (k 7 9 0x2156b4e2ac5dab16aa0e86a2bf27f603114355104950e30ad17401d9337aaa1683ec8562348facc5789300cceb2494fe82a4a7f40399ed42eaaaf1215d8d878b01204a8e958b418c6b (by decide +kernel))
    (s 57 (k 7 13 0x157944be531aa891ca88f23463151270fd0b51398c8374a21038227033c8d1561b5ce2a21c37884da2cd34331e5688de8ea88e8b44772927fa14d46897430192da2edc7eeb1dae1bc56ab7f3fab3799456bf064d479949a225235e8fb215baf298f0729a5f82449f8d0e40319d68d0f532d06c3 (by decide +kernel))
    (s 21 (k 7 11 0x6ad42c5a272f17140b150145b86dd3c7b1dc19729638d4ab8d460b0c74fc78d625929e4a76b971a8186c925f9b1923cdc68178331dc2348aec8aa53a783ccd862e07cab5291bdf25038dc19ed1ac0b253da35c0f3387748d6c5e8cc62a8ae0460b6c6ad2a05ee3315bbc4ed1a6eb548f33220c60cdd3675a32c69c374c0168967931d9743 (by decide +kernel))
    (k 8 15 0x3489c12e1f01c2b5e9e733971b16d9ca31fe8a531fd2cbe52face84a0667d59cb90932448c70311e0c86b909db2e30ae1a3c1364690e7aa03ca31c282ddbf2b12d40d76b83438689b1445c4a309a37a0ba3af0a1765b64f68d625eab92224b54bb94ea98ebf639b3db92992d69996c325a14403c01a0740e31353ba210196a63c9af1353f2aeb9ce915f64e9ce23d2fb2fc326d3737505b671aee332dd6c740c39a747e9ccc960713fb62cc743 (by decide +kernel)))))
    (s 165 (s 66 (k 7 11 0x861018abad5201ec6fce8eaa8b47a201dad1e23d18ab17aa075543db68ad5290e7735a0f92538e7fa193559d7e9a3aad8e03ee8cb755576361aa886cd95061d2d5f4eb9aa3de4cb7185779cbdb2e36f3e551b3189297635819e4bec88d286b (by decide +kernel))
    (s 57 (k 7 13 0xd57213b67d4cb7192d52e3d059fd943997f9e3cef51b0c57c69dec34c88da04598d70b428c168ac3afb4934ebc1ba5d2b4e156675cea7327ed62cd198c9580d0973fd618292e7b1acd5ce8d7361f980fb3a1e9091b2d068e9c4743 (by decide +kernel))
    (k 7 13 0xc5753da67121af133b6702061b240f1ae87663b1504dae0f522b1a8d87191aeab753ae7563f85aacccf876274f919c6b81ce46f10e1933c7d9e64c3252c8d60180a71a1d82bf0140ba8db8652ed72bc56be5a21198f47eae42794b0ccb95c28e52e427a2c2b15b0b901f6d4007aae13aec8d2c6c301a600e67d302341a3a1b67128067418301a0711d9327185743 (by decide +kernel))))
    (k 8 13 0x5973d80109640755d1c32eb4303e8d54ceb35eff4cfea3bf371b16ea2771ad9ca62c96d081b668117753a55a8d8f129a00e663c1faa9cc9ce15b268b92b41de964c762ccc6a1183cc84b1ad26881ad38510d33e0c552698ceb01a67d041b0e1005973fa4058df9d1ed4894789d1407a39fed1dfb82d31a3a4cff68efcdc6c5be40028700283271856f35cf75a024e94874b73ba5afddadff42963aae54e9548f92b19befc6d9d92136cefcceb31c287d89aa5bfdd2d1df9aa9560361b2492c379a2cd5f2cc6a3d23c323209635933 (by decide +kernel))))))))))
    (s 114 (s 72 (s 101 (k 7 13 0x9553891b255dfb79b52b34a1736ef4216956833f591c25dccb31864bbbd32cbfc2f2e20f9387c0349b32eee44af598e8b25b5a9b83d53665cf55fb2501c97479623257ac4bf5da84882daa9fd59adc3759d05df6b01c255864974750a44b89ce82b91c0f8b (by decide +kernel))
    (s 97 (s 115 (k 7 10 0x22b978127bc81e0173b9aa7d0c26cbfdd303a0cce934992e928523c4b314b34973a2d56a37a4a13937cdee7a81a2c9524c77845581649dc25cbe5eac733b45d5c2eb6bd6a5c95275223adbc354849a1723b4a288df2efb126ed385a6479965f8832e643 (by decide +kernel))
    (k 8 11 0x20695095abcda55c2b8c89778d2a49dc24ccfe1e65bb7e10c1682d37dd511d6b71b4d93fb57cdb7dd2ee14cf9a2aa6fbd4b03a2de9a8a49b3e6e3d48133695754b0af52a99f982a5483ee0b4ff3a52d0b41d1649d85b185a0855c99f4062305a2741f5b5306144037db24d8305a2a0cf9ccd41c92ae031e7c956fc92a70a4cfab18af4b742a168352e8759afcab68b7cd168f53142c3490dc956d17335ca322978db957ed150517f5828895a3d07a36a629afd4a6fb59b2b5fb1674ae592d9593db5164ab20e8b52c0b (by decide +kernel)))
    (s 89 (k 8 11 0x12bed43b86c95010c96a64a9ccd03dcba6532fdb1610c020e877912e8a2c2a60b5035715b00f990c16d6fc89fb6d920e4791e0adb9fc9ec8f6f905418ad93d96ec56b9743e0c0b99a2c03ef6c8c66f64a99f36bd532e4c3e02d813590f8b94a28cfebf77b65335e0ef691df68f03327af23cc676a369a3c97d9535ac46ca09d10e151691ca989e07b36abb28b4b35f670f65bb45aac86058a51691ca9d52d6e3 (by decide +kernel))
    (k 7 12 0x1ad2ca166b508c60a6dcd68a5f9cde3bd9afa42c06b5a3049cfc29a11110303b17a9f3a4d10c780d7efa3149e446a9bf9b3352bfd614d3a168b57d8c068b57a0e86734d34d6899b25293cbd40e460b789c8b5f560355682dd6d4638cbf739fc055a4ffbbf4745ea9e4df13e2cc49bbbcd2fcc4b99bc36c7254301eadcd00d4231aef1e8461f09a84d72fccc7ea87d0d0783 (by decide +kernel)))))
    (s 78 (s 95 (k 8 12 0x8538fe55c99e14d7251fd3e0dce9e68298b39584e8c33c5c997de0c2975d164a0358f42c3dd64ba358b118966a3b605df833526ed40cc978b6da37f10965955a14f8e4dda836e1f461e81a286b32d56bade2d72a370b0a217a761a5df0f62ea69a7699975e0e8b31f2d26765bb8f33285dc8cb39daedbbc9385bb333ee1c461f49c3a06d768b3d1accbac06ce7df2a9b01a60e7795b16bb4792a55c28dce954b7c851973fd0ca93bffd6d2ae92e414cc7c325a44135b9f5d833e95293634265b6afacceafaa0cf76059f2d78c4cada49b09adcc2c29a1743 (by decide +kernel))
    (s 101 (k 6 10 0x16bf7c4f7fd24d12a6e669958f8eab5e3e7368bf2e93d598f536bd5f6d3bfaf2ada6f9fd503e2da6b11e4b2e1bf2d1d38df4ebeac4b (by decide +kernel))
    (s 97 (k 8 10 0xdaa567a27cb7732d9a2dd4bbcbc64cd1675be48f665cf24bc6eab7da14d3bed0a133a2dab02c36be5e3017896eeb588ee699f00488b73265d16e3d4bb289f223429437cf9755e640bc036f8c09fe817f2a2eabd1ce556a979969a55e64a82773fbd493036c0a1a932caae5614d8b24813ad262ed27db9311afde07a90250466c340f322aec74925fbf11426a1e4fb727f35fba4db1f9233d4f51568a20b995b5663 (by decide +kernel))
    (k 7 10 0xa4f94a5c32ad23ce76ec026aa6939db6d62df9851e4d2a10f03de3e9356f12615b8f54db89ec47975839b794fd6c583f1f270ef96eeab35aeda398d8bcace6d1e53d9e3ca9e0d16e88bd566b1268b47e4e5f000b72cf34939fc566b692941e685a9c569285b9378d85623 (by decide +kernel)))))
    (s 101 (k 7 14 0x4a65fef404b27bfcf1de3efd8a99e7cf35b85c33cb966ae46a81d9aed63c46811d9f965cc53d42b54b86f5aed39ac569e194639bc188d99738563ed3a0df862314bd6f1ba496612032e66598f36a9251715680ce699702ee63a2c66a55af56544a73faa01eaaad326ab52842b381f1629aac381fc8b3a7eac4b (by decide +kernel))
    (s 97 (s 115 (k 7 13 0x9c8155e99c59d083f2849374cd6588d9937d188d95a45c99f930d28d957a99ffbc60265cf54d6e9e8b016b4cbe5404b188ddce024cbdcd93370b526e92e05362df992768e6b70b030d24d90de331e2355a442bd0f8156c823c097138c34bbdeec89ce6cca728b03362c26d5e4dc46813d1a1649d3608d7e31e236c64cc9bbb4ecb8f8e6bec49f1e50deb (by decide +kernel))
    (k 7 13 0xa49406bc6d8bc4bc683b8cc6852cfc98bc2f621182d84931f9a102d11c552bf72ac06b7709b7db24fc10f1eb01d64021e83a1d2c5e54f416ed981a0c691efbc53a36a61953996f1babea0b0d5c56c04a6e74a6ff52c8605f255ba664f6ab4fb85314953ed2485362c074963ef6c1ceb719ad34da72ca7742d080a00fb991254939c0d22680255ecb9a0e8b (by decide +kernel)))
    (s 89 (k 7 12 0x5c3a045219b64bc24d2bcc7a9603a19a64f06dadfc9e2bdfd1e603b37dafb4cf7f4810b15a47f93fa26c6e052e4341d4d2dd5ff5ca0c1fd6058281e5b4f8d473b34bb3a4ded6ac14999a74685f172933ea093d19e2f0703586f166fb75ae1b92d4f485b11535ac4629c4c5f0313a2816b4e3 (by decide +kernel))
    (k 8 13 0xab5069b0b285e573b4ab169b196290bcadc68741b2784681e6ce52b588d18e51cbd6b70ab50f26e67468b01b168c1fcfc95da45dc81863cad8f1c99ce7f6176a13cefdc16b0d7ee4b70b3188c4695e83446179592d3389c96a919d26e119ef2b42d8be1a8b25d560324ce64f90b485e841d0fd78a76ca4872f8598cd03fc61b5d682d81fd79589f369875f84305812705bc4475afabcda934f204e07e33cf9f2b31c2d46749a25bad81459e5e852c595d0c0783 (by decide +kernel)))))))
    (s 120 (s 84 (s 97 (s 115 (k 7 11 0x66d93d4baadbdfbd6d6e3694a9992addbe840cd6996d5f7cd3b569d93de1749425e6a4c86492133fb392484962b6477926fe5e30cb88397302f52845ddc6914021a29b7e962b62196cce928be79fec8f55551351949b1623bc8100ea20173bdd82b64010119a647691601d432c0cb9bcdcdaa4d5845a736524f822dc9833 (by decide +kernel))
    (k 8 13 0x68e0b429094662741458674e69a2a8ed1d59f5e86a76b71f34ed73b5598d76a65817cbb780d0382ddbef685311d16c36ce390182dfbc474345a2b5583589c32d414ede65d8c0b519a40f8c81fa30479ce44e7ce470c2c9ed86c53134690c0d8a5884c6a6d9420a6eb69432ece05c0d81aa433cf963248ed521330185361e8da3c4d224050c00b5db4415e85288f03b58e5cc0b459c89cb975c97d6d4ee6a5f0a0ce8e0b607f3602ad4676901d167ce141bdcd4ae8fb34abb28379fdc0c79d2497f15d35423337f9bd63a84e757a2717f4fa126fbc3db6518818a976059e42b81d1945996e3 (by decide +kernel)))
    (s 89 (k 8 13 0xd2a106dd6078deeb64f0ad4ab9a4141d32da2cc0b6527c8c01ca6de6b6f51d167b5cf51b7a50b16b11e3f7e2acc16e68f3622a6d993d9a4eba120cd287a801d0d550f614ff50382d3fccf525be820cf6a1ec727b11ae9914fb36f0ae369f20c536393dc2d64e8948339d85381a15ea6f5f198ac2bb566b5724c34d9d22fb1816c36534d37a0df23a68705840dd9a6f88981619a1b2830e9c65b205b16caf5c93b59a6eb7ad0b049bdd233113a8d168e8b4741c0e32a45bf34c45d54288384c720d37d93361c56e3 (by decide +kernel))
    (s 95 (k 7 11 0xf38b4ff700b160b1e53b99dc237de44f849d0c7838667ec339dda5e8ceab5886716e5933a0c6ba498d2e687da589f833e0d15a45021774a01b4ff5aee76490af4ff55b27b7143b61d562b76b0e39c390c1704285c64801361c0cb22afdf6264be37225f490476b62fd700a84d31b16397e75db7cc96f91ccce52319ced769061a1743 (by decide +kernel))
    (s 91 (k 7 11 0x34a548c4474782f1f8d1709aa56fc983ed663c1e269fc4e766927f8295de889d24ab3a643600640f34dea6001e73b72c52834e71d2eb349d7f2ca8c635d297082327aaf81aa473b5ac56b2d7aed71d0ec29e8d7e5299f064d9aaad59a3b5c8d0eea495cff549c70361d64836269bd1ac734816cc39d9664ef79d365c0695261a1743 (by decide +kernel))
    (k 7 9 0x1481f673a949a74e74fd69700bb1663d536ec7b806b21413d87831675980addb2d4a4d16af83d0e7277b138e3207b12e68b4f9b57690d43174385a73976813168f0623f1a4d24a1356eb40a72c58282bf6f55abc188dc06452f790cce35824705b3933acd9c0698a1fd560c9511af46d5b0fab (by decide +kernel))))))
    (s 89 (s 107 (k 7 12 0x186a5e5b49b8336db198adfb6ca3de4a07735fb857917340488592c47c596d1493314997351963a07e28ebb2c772287e65bbec98d451e620b6853cdd9bec53f932227f93a4a78b4284ceab02d95fbe948b155900092bfa07e28e8b763cfeb8503f9b0f9a3693234a1e64cdb6c54d7b35fbdde0b4ab1d0b7e75a129743 (by decide +kernel))
    (k 7 11 0x1c954c505363f13281ecacaa00b1ad5707de4b27b619d7a36d6169d3f6cb776a47b03c6f5499751250b3a6cdea3a297b93a49ed9b5551f82e185361d8d52b7c9fd969cff8271969cffeb3db24b527b0a60923fe8ab9aa72a77d053a180ddbd2806d0eefa2c067972c4d15de4599f476957a1b900f26a32ef9cfcd02e46e4f669df6a81b7a43d558b0c9d351aa81eac3da14e169f49ed8623 (by decide +kernel)))
    (s 95 (s 85 (k 8 14 0xeb4a3fa5db55b991861689cfc2699f8681b3536ffad36649c2cb3fc9458b467c97af9347f10930c9af475cf6ab3526d18c6b3da73f99fa2bde3dd8aab3ce8d477b7482baed8063a191345fbd7696d93cb598eb23de4f40e2d55559bad18eafa8465f5a3c5d2ecf6ed4e52b35322cf825998d6eb546c95a93fc0d39cee2c8f759566d4e52b5daa3ac8f7e2c32cca18539daf577e9066cb7eda5315bb45df2682529d549fcd6b940ce9a651abc79e298abe4f78b40c40d0bd513e8887b2ff61aade231996ab41b99f8604d1abcf34346aa840d19ffa2a4f8667b (by decide +kernel))
    (k 8 15 0x64d1ce778d25dc3eda675cb37a4b37b26c810199734a24d0fc2b80de1c9e5ad86035125de2d7756ff0341212efeba1d56c3457d4c68d2ed56894eaaccec829a53f9af5aa94e26206d8b61a234e9aafde6d9b3c9226d922e14e33f791eef778aa27367b55497673b4a699b2a284a525723d9374bb992ade4997a7b226f930c27375dd32600cc09e8ed3e3497617c701a94037849e5ad8f55acd13c26f1d4968c6c588d260102bb1ed3b7d916d625ac4b45260374532cc7a3eac163f0f551394fc9881b3c88365dea1ab4735b0d338d224bf549be62e86a3497f57d664f70187ebcb025f609248132605354d0f9499b340998f8763 (by decide +kernel)))
    (s 97 (k 8 12 0x1f681e4b47c8119240972c4b966654c12e0371acc60ee7c9c7898e724dcc9ce8a0798c9f6e4f94cff6026f820c934c766b6a917476348f58c9f6639fe93fd149b9d6e381ea796a8eb1da85f66b97a4656303e7327ebf97062324b8e7fafdde8b8079a6cbe1b07970c99998d19d5f687ea415a14dc186bfaf15dcc5293f2cb43b31a2e36ad0b55a47f6a69ef925fead2dd8d75350bb86a32c0f548ad33e976a9a1f96ed86e940d32c925baaf66eeab0a60354bc0a8f80d262971a326c944833a1d98ec6c3 (by decide +kernel))
    (k 8 15 0x3db778ad5281434551bed39b036cf9016ab54fc465f8cf6a9f6751b595e61df51b85a8d53a1f83d2d2690ff12df984667700c779b4b955e25bf99f98ff1aadab59afc49a43b71a15eab266ea5dcebead86db5098ff3d64e98fd5b8dd50f63e9db337b162b5afc44b75a0545e9f86d1317d5eaa2b178f06235db4933dc560e9b118d75a502cb98875316a35b8b1074cb389836d8862f4bc4418a1fa333b0416d10972931e8c14746c59a4a3092235d83c8f8b4486c1f237acb6e9c4675f5669ebf8f2503ec619165d097aa69e2cd387d075e76e1d8b2e663f2c6b (by decide +kernel))))))
    (s 119 (k 6 10 0x2f6e1c9459b1ce68b7639eda3fce034dbf57a3bcb17b9807b7af1668f062375a2cc3c0d761d0069ced8639249cfd892b99d430182653338b8c375ba0460c9ff544e54db9ead509702c6b (by decide +kernel))
    (s 121 (k 7 12 0x358e7b70f16e698ac2f719a60a4f3ff65658ada9db88d939d30ac5273f3a4e5860766f5e64920469b24811cee3249cadd9b968325a59262572a5798f2ae145ac96a065ac7cffc28a9a96294be12735969d38ad6b0bde9c73fd9fea5733987993eea4e1f4cc0fd3d36fb7034e720e08cb72c077935a2e16030c14969528bbaf16ae793e6e5e2d10b0524ddab8cdda56150f9965b980dc623 (by decide +kernel))
    (s 109 (k 8 13 0x3f2eb429ad3ed325a69feb5e6768e7f4f829ad3a50bcb815f8b175b4f829f157ec54e7f4fa9762ce33c7a25c89415a10f9df76e80691e97b310834fd508e4326e5aade3f1e2c3e57cb17b10e8d4e02be00a2b529cb41e64b927f71192e717990da4c4ac369730a667d261262bd57b52d60370de67c1f30e7b499c3c10c6690126ab4cf9fe91f338b84ce682bb4dacd3e32e68696b01a8cd3c7a1c2a53293e7839570fd6436cd68781f021bed10e0f6cab8f8b12723 (by decide +kernel))
    (s 107 (k 6 8 0x525950789f501b299517c301ae1f03ade0c832a2d8becde669cb8a6d6a1e6b81c8fb317a8e103cedf5018b332c2b (by decide +kernel))
    (k 8 15 0xab529489568060b2781606edce875b87f54eaf2159ed3a1be57463cc19ede4e8c1a8cf6e9f0f23e1ac7f0dc1f059bf4dc0ad868d7280f028d6b11aadbcb56ab48e75b87f1397a8e56548fe5ab0768b3bc8f791f2edf290bdab8d10c48a3119a6544ba97ca090c48a3e1817198daac52dc90eab64e87e192de3e5467e829c57d89364b76f4a161b32cf9e74c5c92ae1b429f105785ea92e3602d05a37ab381a0cd4b2e1b352664a6f9b9ea74dbdf681b01067ce468b595587ccd5c34a42993b24dca9d7366c365433e36a64b46bc2d46bb5a8d3406f17d64ec9372a75c586cfb69b1d9d48372c4608672b4a69a1911da4e8c5c35180e8b (by decide +kernel)))))))))))
    (s 51 (s 90 (s 126 (s 109 (s 79 (k 7 11 0xd27b42be4e5fe0e7789cea53a7a334bad666e1816c9cfd99c264ff00e9c4d5a70dfd6d35d7d78b3a7a36a6bb496cf02dc3373adb0795e3d6f93d9d705c367cef2dc35b991fd8d34db33fa1e0949573e386ccb (by decide +kernel))
    (k 8 12 0x73eb17aa6c52c4eb69d734956737cb32a9baad07a90589856ab7c20152be66fdf15b24df1f0e988f06691bc52635eb6e6d98a7543bd749558acd9996895a7ee49626435f855aabf7aa7adc7590a93fb8815925bb507fada9b671b2c6b15a5d278c3f0b8804cd531f324e9b2b68b36b32ce9d8e52d902ee7ac96e619a8fc100da06cccb34d80d126c9901674ecf8fd22ce4abcdc0ca106f80cc39dbed8392d6afc5b86fa6ded8396ef136737dca8730674c47a3 (by decide +kernel)))
    (s 101 (k 7 10 0xfb5cbe75d32870145bad3aee5fc3d2d72d180f572f9d732b1f160b5901a6446559e64e58adaacbc96ad32489b56c97a16f63518179943a640f75bb7bad02f10a6eb64f6236ae16bdf1b40b0a44d21e80d2bdccecae476c59e72f3ce5ed5dcd41ac595a0d768111fb9660139311e8c4b (by decide +kernel))
    (s 107 (k 8 14 0x14be911677e7474caaf8d06bf7b1f25669a7dcb6f1846ab74f2bd526481b626d985a2762386e829e6459d2ce9d2aaa9e04fcf1e2da6a9e7c11c579b4bbf0da05bbd285bf5b5783f5c7070b4af256aca378adf898ef1aadd68e6bb6f19322dfce953fba1bf36cadf0aa916186e1499bc654ca9163ad93cf190634ef3e7852b04a973fba1bd6c592cbfef69d7053aee5b118214e2e12c79d1884ae5b54e6d16665de546b592d9cebd2cd75993fbc6627eb9b52f623d296c5d0c2b (by decide +kernel))
    (s 103 (k 7 11 0x2d7b6b54fe4cbed819d67b72f55eada833db0447c9ec4b7cbabab9546fab842827b91d3bcb10c3e5939ddd7f9275737cb1edb86e8bd1bedd3bb28f39a0e59cd8491f54599d372df27551214e8b3daa7e8e2dc36159edb3e89cf45a7c5a0da05b96d329902d16fde15a775a052794be2c96f11cfdd6d76c7baa9ba2dc3783 (by decide +kernel))
    (k 7 14 0x666cf70fbeda537deaa9604e5a272ff09544c34e757654d45a34da4c39c19aed86509458adda1af4206c589687f48ff4c3133335db28d336cb41a5461898a99e33d75dd54d97b96a9a49129257bcae9315d560956ecb4df4fff32a4ca99e72faac12a5ec719f160f2438e71533adf9daa9ea93a2a615d0d269d1a6820d8f49a7415d1603 (by decide +kernel))))))
    (s 120 (s 109 (s 79 (k 6 10 0x8b4d3e514a58a4cbb38834811d774c1d4ffacc193137dbb5d464ea73f02db37c90e29f6364f29f038be955363fd1aec9c2c4097a3 (by decide +kernel))
    (k 8 13 0x36d62e997bc021fea8ad9baad0643d59a53b14f5fca6474f66c8efacc76db4eb8a89db3b47367158732c8915302c56e9210721de3178abd65463bada8ae22ba1bf3dcb86ceb650196f5e315c2d484cb3a755d8e1445805b6d8ce9c2a8d71b130ac86fd59c426441d321efd1b702b3888af11063a4ff8e2224f6bb4c9a53062b62783d4fd60339ed37f9b3727437fc5ea9a0ea5b249bb378025dcf4e837a0d426cd98d5065a2992d2a508e4c5696ed4b02ec79348b1a7ce943f0cd5fe4f21389aa581eeacddc6dcd52c0b267534df59ee681ea5d0c47a3 (by decide +kernel)))
    (s 101 (k 8 15 0xeb4330b27b3a70ee44745ae417474a596af061983800c90d061940fd961d06a0d069cfecfa34b2bf93a743c0dcba583c3ab63219e6a80775a26a7e2dd0bde6476b3704fec05e5ab518164a0ba334870aac6a9aa01f1759039521d8ff5d22c9cfe4f08dab89a0dd071c9aa772232ad468c4bf5a292ca0deb6244d75a23c19666703f78948ecf3343df2a39db569903da9326fb10b354fdcaa611fad7a37f8853cc7753b2ccfeeb6b11bfc17af59ac5b56a4cb3eae4d4096d96a100d4ef172e553fbb9aa04bfaf4663 (by decide +kernel))
    (s 89 (k 6 11 0x1a4abd1fd7d76876f56e4d15b3ea5d4a4fefb56bdcc9ff8b21aedf593d80c460a27808b66815b37f993c4752e86e3 (by decide +kernel))
    (s 85 (k 8 12 0x4ff428194bff25cda02f18bca955ab21b67e86cce15b6303ccb3dbc4473c8a747ff5ca5498162b472fde7f74352dc6bb652e39cb53462952e4703daf6cdbed23d12d63f4affbd4805a962331a0cbfcab5bb1507e8131f9e74614daba1dcff440139f1050609e877434356a4ed5af64a1106d76b9076ea7ab2191335b5bf6a4128d76b1ee1c691f27b0e6db74886a6cb2ad4bb9aa1b38fdf43b29d82a4e7055133bc687673b6cddfc0b47c58a98fd48292a622640b47f5f0d5239a1cc86fd3133ae0663 (by decide +kernel))
    (k 8 13 0xe5a827965ce02957688ceb01a8780d1df9b27f76748d2d9b02d068ba403aae87534df08d0e23d5b56a5f152c32e5c39b92ae8b75a60f69ed11d168340f3a50d07a34dae4d3a6d0e6034ab55a9545c2db3ec7fb55ff55a34e06434e7eeba321e9654b0e42dfa3a12d1c0cc6c375607aa44d32741cd1722ae876a43f5283c2a926ef48729d54b58968a079d46d8083a2e7fbeb5323bb42d92cc02d2d1a9fcfe4182d39cfdec8eba180d14922ce16ebf5b0a877ad3377c6d9fc2cdf990db0f9110ba1b8d8b (by decide +kernel))))))
    (s 114 (s 84 (k 7 12 0x18ccfe480f57d1d769cfd08e8595212a3e820f469350695efddea8f95c268f97a5216d95bd0f71b178965a8d923b42f5e2dcf297dad7ad61b40b119cd2cdf6c93eb93668392c58598f060ab40b27fd581d0c4ee02b054bf8fa2844096b913bd08d4ca33ec9cfcabd198c6b (by decide +kernel))
    (s 57 (s 147 (k 5 8 0x45a390d41a3154572a3a0d8b15c4c72903c4783074eebc553b46877006b042b (by decide +kernel))
    (s 174 (k 7 14 0xacd1e1d1a4d42a3b8f541b16082c9fd463c1857a981ae956f04c36d20d8244e06aa598e98f1a0a01d24585586d03f268b28795e3414739ba4b9e031f44d37c58d54188a1825931e0c2bd754c635926c556f63e8926a01143c5cf2931c640847830a248d68ce968e0704a0c0e3bdaa423d562f5118331a2b4359d3 (by decide +kernel))
    (k 8 14 0x454382d03d87e74759b991dfbf33aa38a50f39ae5d1d06935c6c5a6da39a447a3c5269be3638c36faa5623c4c783042bf513c9254d7e0b8e910d3602ad198c6b05a871270c7c2d17aa27d541d0c92e70da9788c10231e0c10add626a908318d74bb85b10d5747a5f541e8e7293526966ca8ea868ae54741a4d71b16496e01ee7301b40f11e0c10ae5344495afd4cf318d739b (by decide +kernel))))
    (s 48 (s 156 (k 6 12 0x216cf39aacd6a1f46aad368fcce6526a1659b2a3aa180d1689c6c5e37b5b98b66dc6d9d03c46135c941c6cedd1c002cc78345a389e52e30ad17a8c86b (by decide +kernel))
    (k 8 15 0x21a2abf1f5a241e8d1688c3e50a87e90619e998186d02e8e039cb8d8bc44f0b6a9b3ff4e3553490e76bf7400598f069983d1c4380ae73c485ef265a3031ae96ab1299a3e820f47889004db54e362f55bb81e27bdae334ae74e05d031e0d544ee02b05a2c4f162435d2ee9556abf543e8f32fddc90a8eeb19a2e820e928544e362c36b9ef2ddc0f11a0dea056a6abb4424b31e0cd294278cb8c2b0497f77f75a7dbab17006baede2834e8a8762e32e7c4460a0540c783461a2e3225eaf1635ca68a805727b (by decide +kernel)))
    (s 30 (s 147 (s 156 (k 5 8 0x13936e87d3e668e01c316497388cdb0328c783042b2cc000a06b (by decide +kernel))
    (s 108 (k 7 11 0xd505060c2a11acf234b931fd560e11ad1855bef9557070d57cba30ae555c1f2e8c10aef764a53fa10d57cba30ab7df2aae0e1aaf97461593b9fdea828306143557b04170e63868745b (by decide +kernel))
    (s 36 (s 174 (k 5 6 0x6aa2a1d8b157498c460e73c4243582e02b (by decide +kernel))
    (s 162 (k 5 8 0x1ab0ae18b151183753035aa8562ac78a88c18215a23581ec942813035b13 (by decide +kernel))
    (s 186 (k 5 6 0x10e9e15c3162ae931ea88f0759acd4ef54cf43b8035aa89c2b (by decide +kernel))
    (k 8 13 0x12d242baa44a3b5f968c942aa8b2432b4793b5c9561e92c5c355f288d1deef942a1c1fad560e8e5411acb383f5aac1d1e96e5468b383f5aac11ad1e1ef957383a4857540e8f2774bbe52ce0c2a1aaf94468eaf7cb829215c355a3b7f968f9557061599aacb394434793b25a4b1799aac1d1929cd7a62e1caaaf976ff2d1e1ed72558739af4c5d503a3c9dd2ef55891c18215fe6a70d77bbe52ce0c2b3355f288d1d5ec4b72a08d608ded342bc9dcaa235caa235e96e5411af0f72a88d793ba5d92850235deee5411aeaf6c4c143e9e170c5830b7418f06f34c84435c28576fb (by decide +kernel)))))
    (k 6 10 0x42c7e85cb9c460c2915a1acf29b4468c1710931e0e16d5681ae142bb7deab12223060856e94a5a1035896fa6eafdf55aabcf575366cd16b730bbcb1f05cd313 (by decide +kernel)))))
    (s 156 (k 7 13 0xa50da599a41d15573936e87d1a23340a471b7dc90a8643d29d47da9565eddcc22bd3f14ba180f17eef48544e362f16cfb4d40c65b71cfebc4696ee0588d26f520622edb439e518f060d25c6159adf5a7dc07562c6b (by decide +kernel))
    (k 8 14 0x255af34d02ac962b21b62ab3c853d7ca63475962d19934fe0c542b3cc01ac0f759d09b56f73b16098c1851e600d643b35b391262dd5a6f550e9f6ea212698e07088ac80c0b25abc29c76fb18fc347abc1d18ab162a23d446518f06aa277015a235b3385f94787470be36a96f71b17899ee711934d37518f060d25c615c0d80c435b93868aaf87470beb57b8d8bac99ee78c88e16f274740c7835513d25c615ba8d649b (by decide +kernel))))
    (k 7 10 0xacd1c682a7225590388a1d3ec1010386afd1aa638e8cf8302e7299b52a68a83a1ce50e3425aaa01ac06362cf20357263b14b10b3e0a33faf068b802b719ed4241a71565b4741b17ead7b9df2638c8108f068c345f11e7409635fad01385727b (by decide +kernel))))))
    (s 108 (s 84 (k 7 12 0x4a8419cac0f1bf171e662ace2941bad76e4dceb6199f88dee2d586a33cae44f8e57aa831ae95869d6c34efd1b0c4bc628ef4513a0d1e65c3161b4369700b5c90f06636c91efb45f45da8d27f3202238d3450543997394a6e38d1428440cf9e65cb34ae48ba514bc082218ed2225799adca5d29b9ed743 (by decide +kernel))
    (s 138 (k 7 13 0xd205679657693339f9dec7b59c88d068d1728066d808362f9287b1c8b2b4ed48a9b5680b2b62c6b12f14e6aded5f2bccb9c0936da9f361c97e901ca05d29d6861ed6134efb541b1f1121aecb32d14ef63a8d46e2cc2665473f3bc141a34db000e2b48e050741b17aba92adab0663 (by decide +kernel))
    (s 156 (s 57 (k 6 12 0x6da3ccfeaddd284b3ce073be72f41ea88d8377844257432ce50063cd39401cf46476d605f2e5ec10bb2c76831472963812d452ab08adae1713bd8765f2c2c342ccb (by decide +kernel))
    (k 8 12 0x199581d4da3c22586d438031b16aa61cf82c5b3f6b42cf224196ef4309aa37186555bbb960ceae140c0b62b6b868f0b0d0b39b8a85d96659a5571438970e031b16c9518a1c450db2dc31a17496ef472551b8c2699d13b7b774aa1f570e2a06d36e2c57b5dae040ec62b2f17171a16658aed5493b0a05a1c4b25006363dd6f6ed2550d52a371c6616e7479c8118d16165a1719eac5229daed4e6b120ecb1585868599661b4515f1b260b45403364a17767510d8085b9629f4c92176465933 (by decide +kernel)))
    (s 147 (s 66 (k 8 13 0x10d11250fa3dcead521767454539d9d6c37574a1f94658d649b2dc89dc50c2b453a85d2d1348b7e868362e720e8eb28ba3b39250a974675b0dd4150fca32c6bd542249d615b643887c26cb4b44d22dfa1a0d8bc6dc3a7acd9f54eb61c6d5a15b958d7aa847415aa50316ccd561d1a201c316ab548bd5a3b3f8d5252e8ceb618299e2435ce716cb05c50c2ba8dce4f24358fd0831143dca159c93a0eb61924486b64b1e805745b (by decide +kernel))
    (s 57 (k 6 12 0x62fa6a3fb7c92100f1accf4523813518f1411ac4b453bd8f4a878d614a3c54dae381a6dd369becf275a640b9da7372b80c78b6c288334e9c4743 (by decide +kernel))
    (s 48 (k 8 15 0x39616c015a1b16894e14b550f0749aaf958f0542fa8cb46aaa02b874e671225a6422a18aa8db3040b61b15a0434ccbbdddad531d7235ae4e82b44b343c1ee6134742f47391285c50e131b1757bacb1c69727415a2b9a1e0cd699eaa3485baf57a35570242a00c6c5d8ef94d22b4362d7347c19ad7aaaf1fa03d1a6545a32d1aa8573fbb5d0ec03dc62d31a6cde82a172d8b7490ead72e79064c1685fa5123492ccb4e6d9f20dbe4a352a2f3645b444a893325431a6aa97a35bb5552ca99e529fa4819739a015d16cd6d9f54eb63a033dc6aa01a956ad0b47ab551285c080c6c59f3 (by decide +kernel))
    (s 21 (k 6 9 0x18aa34c68d303c6b33f14684b2525d192f9680c7aa77b1d146b0a51d2cac51d6735e98b959511e8f15c056e74e2323dd2e83a0a78ae0415743 (by decide +kernel))
    (s 162 (k 6 8 0x1d7570fe480c7e951a34219968ba4a39540f9e5eb765ab1db6bb08376a1cc8f7990a6095743 (by decide +kernel))
    (s 180 (k 7 11 0x6cb7193e332f890dba5b0dab4d9264e3245b960cd540675488d4a1164dd35a458d323fee4aba1b8d7ae644522d4643250562fa84687185245b614a3a842e0b25b2388fb20523d16ca0b1a68925a94b6fddf48bb0de2910d392ccb (by decide +kernel))
    (s 168 (k 6 11 0x628542dd067c3853570a67890d649d53185107bb4e6b9190d3c540fbd41623410e6297ab3ea9d6c323de6dca6014e87e479a53a61e646b54856a3 (by decide +kernel))
    (s 198 (k 8 13 0x22c7e029f9e7050c95d46b6063ba51a2571e280d0556d90686158347e512c9442031e2810d78232f478b88d667c3a731f28978a3414a311aa2d5878b07bd75636d3262db0a0a882ae877bb253ce029fc8ec9607cac2ab044f84c7a36c8570e9cd2a3298b156047b9c853151055d0e7f62ac311accfe512cf38352834663ccb01bc2947f9c50a23d850aa8757bc5c46b33f944b5ce1d8a1d198cf2c3146b0a518cd2a524c98214c08f614c52ae8763b (by decide +kernel))
    (k 8 13 0x2529fa387603463b24e2a8c4aab84cfa36c856296ac39246be8f544e47b0a1550f164712c0d5382ab4746d90af068d36a869b496078b55a3a3248572ba7151047b0a0a95743c9d9294fc96878a82ab0469068db3402bb7dcfef14cfe512e1d398f146829464bb9d188d50c08f614152ae877bbc533f944b3ce831e28d0528d7387f4e8c10a23d850aa8763bb531d54c75c8d6a93a0aeb31454d583551a43fab46f991d7ff2a4509b1757b (by decide +kernel))))))))))
    (s 66 (k 8 12 0x4eb1124575a57a6b41d574724d1f1a388f470e8053234f8a68e25d5a6da3d52176375a644920059d6c3c50f6bdd5d446834649b18d62a63f4a780af11bdc1d54760a8ee7d2dd7180eb5198728683b50384d827198d8b85bbb25981b43681789a389333d2cc9832ae3c5c20e8f6a95f171ca85c56a3c5d06321f289e6046b378ca2ccc8bd2a1c167933a8066bb4090fa48922e1c42dcbe57075cb958ad03c6fcc8728683acd9e54eb619976fb (by decide +kernel))
    (s 57 (k 6 9 0x1a44f6a818767a2508078de658adab0d474aa55902d0e7940f7b8c9688e870dcd5a43e8ee6a375a43b1708d70b238ef618976ac75513a0d1c2a97e38d8b070663 (by decide +kernel))
    (k 8 14 0x75808ed6c7ba98dbe021659d0ecd542c330ae5b1605baa8a4d6fc16b1f3fb10154371e268e604bab45ca60aba7419960a00571d1c269031eab16deddc4bfca8c330c968b6c310ccb726593ad0ec03c32891a39e64da02d8bc5ccc06e694410b444bab7550899523cc95bb11f963dbba5109fdd0dc7cb97dab0c86d1c69820ccbc6d9e436b16d6aa87c0f95016741d30ccb47abac98d4262f00538cf9ce50bee6550b6281fa48914496464d46aa8d321816d9c3aa5ef4262c29c7cb97a1529d30eb3a10665a73 (by decide +kernel))))))))
    (s 84 (k 8 12 0x66d92a4e9f6b1392b09505dad189e8b70dbe62acf99b083149d6c714b1f2f256bc59b8ccbe5beec5f6a45b0c95c6a345a642a67df6e2f04c082a5ca7399634c1400a06a734dcdaf566aafe640ce863939f9df99b0aa03aaed486d1e2365a73907a38562c36e5e8a35d6b5c8b75afaa27a2fd4a9ed63589679453a5ca66010f06234563deb5cd474d8d7e0e93846c62f2bdc8ce9adce170903f1367f5865ab1bcd6f4d39d92d81d1e6912a188f1fbf92d58cff926cf0b06ea37a0d3a1cefadd68df80d9a0f4663 (by decide +kernel))
    (s 66 (k 8 13 0x1d4568814b8c13ad26d25c3325084b41d28ad1242c0755d0e7227bad0c868a50b3a149812a188f460983e9d6956d656b2bfced724039d897eae1bd4c7436c8951eceaa8734fbf1ebf00384aa4a365de136de2fcc13a4f5c668bf5b8bf354bd74371b169900eaf7d5687a1f422f5150a4e9aabf3852869f41b15c274eabc491fc144915f8d1d8c87b40e68332f11ab4078ce7789a5c55a33ad86eaf78005d7cf41e8f153a2a5731c6344e921f3425b564951636cea897495ce8cc6c58d78a67a80489c9695007d96271d0c2b (by decide +kernel))
    (s 57 (s 147 (k 7 10 0x5587479955d2def00995bccf4106c582aa80c7830a3c8f74a9ab2cb5e234667c5460b5ec48e8c4b1ac86a00a0707a3123dd1245654591dc493a150731fd96428d3639cafaf41d6c3 (by decide +kernel))
    (s 138 (k 6 9 0x1f38beae332f16c9c362ac146795c80d3c442a0c6b84ef61897134ef755a1afd4486f1083476a0bb73a619d1fa957832562e596acae100e0af6d3d68b769060d1b1663 (by decide +kernel))
    (s 156 (k 7 11 0x8540e588a80a2dc362a0b5cfa0566b6a689f3ed373a1e3a7dab0d33358e96031a51c2c7e8b5618ed05bb58d625e286d856b12c36d4fd32b5b8ccbc3e8f7e8b35f137298e75ced50b7aae56c5e65866585c61edf2e397a0cd223a2de8f1fbce98b9e40fd1b272b6488f0663 (by decide +kernel))
    (k 8 13 0x1640e8a83abe8f6be41de8f13e8dd4c51c7fa478a9f94701c282d5be89eb71b1729d2fa7386d7211e27420c783150ae156bae45999d412487a216f82c4b1af32802b33e0460f42653224633ad87ea02b2b7a1c4b01afdde9c6c7a2e42701458ad9c7fa07ec8fe41d568a0d1d0db264e711c962fa253958831e0da689dc056d9748b368c679a9f89635caa64460c36caa9675f2e8d874bb (by decide +kernel)))))
    (s 138 (k 8 14 0x1ca81cad5031d522cca71996c970dd29d31f36e1dc6a3b56382d78d7891bf47cac58970b46fc5c4cfe060e26c1d8bc7ef34fea668e9bab86fbd0be48de3b706c5e8cc7ca81ca14e8b2748363de572b7e5635fd58fc0c24b6e38ccbc5b270de292b8d470d26c674c7d1ab0093e5790ec5c30b178e5e21abccb0d18d625964ef85a35e64af85ad5e0c934523fcc953d40d8b249a7dc33ab8642f970317a3318f6c160e04e5ca818eb940e332c95862d96e1bb563ae70ee351e2a0d43e8f54af56742d7010ec5c30b16d5ea24a2d18d625964ef1a5ce0c9756a891d965ea06c5b4d422540c5e8cc607b (by decide +kernel))
    (s 30 (s 147 (k 7 12 0xf1b422f2c98efc6d03adb28798fdaf1ac52548d0ee4714fcb2d463bb56aa1e0c5468a7eb91bdc18ee92e745074362c9367a4d9d89c6d96380e92e72c99ec341c65686baaed503f0b3555b562bd61582e1f12e48dfc936e83551a1198c5689ce91bac6987a3 (by decide +kernel))
    (k 8 12 0xc61a272f16cf21ba770028b70dca402063fae1daf4da8371997ea17faa960dcf0a2b633a618d28c9626e554e31dc8ecc9df87ccb17033cb5f873c8d66b4e809062346638c9e56babc4b54950ff50ba4a158fb3610757f6614cbb39d3f305a0711d9718564973a03183048ad619a4c7a3a1be755c84e1b40bd53cb8c0516e1b4513865ce2ad4e6b3cb88c8a88ee77997a73b53d2c16a97326d373a1c2d8abf73a3a4cff5c906018b3c8d625a6476833d4c9e9609320d6a3b56ab58a6ac1c4d6cbd794c5faa1fd4437290e34c5e8cc70a97131e16034259e5e926e8cc7491af4a2ccf3818496dc7199739b (by decide +kernel)))
    (k 8 12 0x2d95a2c0f8a9c6b7ca65b8e1b1182cb58f3ce8d070b5311e74635897291285b67c0744bb249b3804a75b9d1816c3d5e5c1cba325de64d9c4dca25451af4605bae9e07cb832f62cc7e99cd5789a5d6761fa64751d8b24a1791c39e2d111e0c19a6e28bc996fdf0056e304dfe63f4db40eb6c964c7ed58d70d1d8be49d024698653fa53afaccb5663ba183a500806aab85d68e23c5402258d729b39d7288d87a3c5325145aa27a185727b (by decide +kernel)))))))))))
    (s 84 (s 108 (s 91 (s 121 (k 7 12 0x1c965a41853b803981ea5eabc6afe16316ebf693f8572aca44e66b963238c9961cdd6f04c816437278fde74c3e3889106df2a5c5f09073aacc68530d20d9ed2502c898a4e7073d1c0f57969ce73e8bb23b03eabcadd69df81f689556c3 (by decide +kernel))
    (k 8 14 0x4af1a66c2d5e29c1b8d6b75b179d0d3a375a7414877aadc78749b540721ed6ff45821a6d8bc0ee5bcca97abec6c5666ab1272334bc6f8749d04a87b905203ca91d8ad26e4321b179078d8d60590d91f90ff46317a2873caaac6f12c56b97c0f9fec5e07fac40297aac87c7a5a077ca140c0f85fac4055643c198e66c899a958f770455267f01eaa2f31d664fe4b549039190cd4d3270c89674dfb6197ed33528805325aa429b1c0d26bad56b5996c3 (by decide +kernel)))
    (s 95 (s 88 (k 6 9 0x4bc00f94b0d4db8772da6dc3c5e4302d4789e4866339beac58969b70e6f9ce24b7bed5bfd6af566c34eb14ed6c3e52079b4b9f0723b02ccb (by decide +kernel))
    (k 8 11 0x3ad6bce972fc0ac9247a3d6ad6469d48ec87e7b41fcc8ed4f159cec56ab02f06397202ec7ee5888eeb68b75b5405e0cc7a3666982182c0c17c6d675c17ab55a7792c0ed5a8e7629025560582e00cae46b282610e2b35aecf5ac47649673628866b4c981332d876a4de969de4ddb844cf274b526edccd374941afdf3bc99e2618b3da4903cc317b5c4d26f25e17e96249a934877899d8b3278d898997218af1b7efe29adc202ccb26604c56a2fcfd441b726ffe70bfaff3ea43c5086df88cbc5cb675925cb3f703ec72349351b4437ff917d9256b36755c57c3 (by decide +kernel)))
    (s 97 (s 79 (k 7 10 0x1eb453344e299ad1d1f40299e4146b37fe071baa4791d4e358a5896391d8a54fa7a2c0b11a37c5e29659ac999246fa237df64df11f948ef1b726cb17b0e726ff39aca4ce6b1de81e0af1b9c94e9bfe8e7715a8f8b (by decide +kernel))
    (k 8 12 0x159459accb1334fdf5533faca9c0f97cb5c5674c1b0dc54794c5f64b7eaacac5e8b7e788dfb35cf03b9b45fdf17829be7e1d3c1ccd1bfeae6c851aa3e2f46a9e4517a3118ad29dc788d7be8b9494fc16ab37da8d25d2980fcfebece17df179d05fa07d5783c6876a9b7fbcdf106c168656c598c7693737f91ed38b23b4b13f0f1bc5a4437f93793cd6ca653340887490cd023d46c3b789374da07fd61991f9100f94b0df99b31de93e95a4722735c5763 (by decide +kernel)))
    (k 8 16 0xd53a60596a72f81f874dafdf4591c4303e96524391c079962435e5659abcdbd466bed710501bc593b367519970ba8eb2e170543d1e2d7e0c46cafdae6953578771ae448938303e524778f88c6b99a2714bc7c6f6af16bf0649a8f9b22fb1e26ff78f8298f0627397bd46e5f2c2e2b3ad87d5a0d2cb1709acb5685a287b1f8d5e59aa4a3578371a2ea96ecef5ce0d87e39cf14e7ebe49addbe53424f6d5ca64fefb78a07a342cd69cedbc95af55d1c9efb345820674e66f1e0b028bd593fd0fab13829a5e36c7b49d7a1d8d15e3f3559c1b8c2b (by decide +kernel)))))
    (s 126 (s 91 (k 8 13 0x99b4bc365c1b285e09948c1ad6e734a932b8f0f79da7255baaa5b86c6bd578fb9691c302d33ca5c7acb214e4e1f4acd6467b5f977db1fb9008748ac19a64e75d321470de8c4745da4e9602f65c19645406ca05d5709ca4c81e73fea72ed6c1ceb8a7ab91da8129386f4743e5b5aa2664addc13e723cda4dde374a65c2bc6cda34ed40999eb58a8a9539ffccdc12fb0a71903d5e754361c0d8173601d3aa75a04e5f2a0466aba1bad3bc56ed41df9aad154ae4556c34db55891e994a72795a31ac4b (by decide +kernel))
    (s 80 (k 6 8 0x6b40fe5e2db207e343b1f1d3380586aa355558a7adc377912c072a2dfd6c24b9b1eb36aac7c311a73ae68b70a918a42853c316313e4e355b578f06e3 (by decide +kernel))
    (s 58 (s 95 (k 7 11 0x920489bf5f25f8eb4103dcb6eb5c6559d036c8ff178b10fca5b8a8feb8af069340f4da4b03023a643d7da53b34d82436477cb80876c34e83794ecd9b0d639cec1fbdabb0df1b158d78faf1665f0cebc53da53f39c35b65b3f5b57148d69362f32f8763354cbf77af59ffa10abc8e70dd0d3345da459c1c6aa2c12d8b (by decide +kernel))
    (k 7 14 0x36933e906c5371c3e379ed0ae72cdce7f334cbe2c3a7e30578dc7b646f99ad4e8be1e8f1c4aa29d9f262fe1f29d3c189f322769be78d78b556c8e3661445a6435c5ca689abb668f5a1ac47c33af14cfe383c712679e06a146fb358ac878a9c92a746603587c73513f8de36bb4cb4f158bc195805674c59d8c93c79cf1c58c59e4abce2cc19edf563c59856e3 (by decide +kernel)))
    (s 146 (k 8 13 0x4ada81ee386b90a3a39fdad834db0ed58e24fb42b830948162423d19aad034385e0c329a1489a17f13d371891f369ab7901c9a6e56c171eaf2c4e1459e32663962dcf813e0c46856ab6c064878f87f5aa89da6b0c1e1e8da9e654e634ab81e874a74b98bf2fb0eb58980d86aa0712e97f26b15b13719974b5c301f55d6c9e025ac1fa85623b4b1fea64c1b8d4b3572fbed0a386c9401ed3adc3fc59281ccf5c89d720361a6dcd31d6e1be0c399ae429ac9378acad47aa272e3d0ad3acadc36059e72f12c6b (by decide +kernel))
    (s 179 (s 47 (k 6 10 0xa5a742933ec607f1da69dfc792b51d5802c6b25c5b2f196baaf1bdaadd6b8b3ac978fac816d580d3502ec6c3acb1c0f8a74358962963f05cf9f92c4f06e3 (by decide +kernel))
    (k 8 13 0x27fa04b342b73a2d6e624ddb8c3e18e5fc06b14f8c4afc62bcadf2c4f062ab78560375ac775cbc6b0ac472e3c1b56ab46f94810df290233c6986acdd667675da6af3562cf3e76260c368170bcd408c59cd3a19e596e783718e70ed5d65f82dd06bf3878a074481efdf86b35ce15813b19e68f2916efb4e700d87135e86b61bc7f0ceb0ede646f3594b0cebe53503d8763b51a12c14cb39eec75aeac5e5e55cabd51d40912587e3b4e51cd166c4c066b2a04d96524439de36260dc649b (by decide +kernel)))
    (s 190 (s 47 (k 7 12 0x10b4b4e8936302f8faae1f3bf8f31ab7ae5085cd480b1aca6e1dc3ed364567de370db321992ae1b49a4ce4c57c3a2da6daf8db1c5fc35acd7400dc1816230456d9c0ba50a6cae1896c30d8a3ada8cbe2d872a05cd62b26eb55522d0117957d78371dab1e52141ac4b (by decide +kernel))
    (k 8 12 0x92d01c292e5c8df5901ae706059a6c105a0325fc28d01674c73a79ce0c4f1913e06a1ad55862d0cbe32c78adab61a24639d60b7889681783019cec9673c5a314e1c53c7d5603e50a5013bade2cebe1e2f0c56af668e4d370a59f1fd7833da15b8f1400d729a6cb30a579a6ccb857532c72071a02ce9f6dd49cec4ef901b86c93442407cc890d6c5da4f6b50e6abc1b8d26e201c5572b7cfe474f8649b (by decide +kernel)))
    (k 7 11 0x5ad2b0dd075817c7d570f9dfc7eab4d3ac0b1aed745abc7f86037eb066b4b7efc18169b70ec37864afc4c8130ad6b8c85f2aa5f25b3135c3675ab369b20efe2e55c3fabc30a74588f575492fcec608112f16d5e24bc59d659ccf8abc09ccd32c7389b9d6036180d00fb4ef61ea89c2835897c92534d8e70f4b55c3255bc2b026e3 (by decide +kernel))))))))
    (s 120 (s 72 (s 153 (k 7 10 0x155c88c5b83e3052513c8c94eac457d5e6da53005a6db388f938b163475f0c541543011856590c9a6e96d841a75e3166935d2eb4b988fc32d223d6858360099cda5a44ec4656b066a2c62f0b01daf25f9e1e225469858e56d521f59badeb34907c15d6064fb35a341444f4683 (by decide +kernel))
    (s 138 (k 8 13 0x3ca30a23c1fa89dc056890f4af6802e0e890c3209ae3e0451d250ff003e19264b0f34dd70972fdd0b31ad3207a2467603706e40126c672f3b5d1830b4cb841b0cf3b9154180c1fa89dc0563b709d335e89cb83e73944816d971b53852bf8894c0d198f864934db79a545d65972fdd0b31af12094650a15c2146777db25a4926e93a0676bce942feaa5019b30cc8c2c1657aec20d879fb11a35d1919011a47bafcc8df3e52013771b87462b852e131c9cd2c38a8885d7e990883342de99a4cea4870a939a90cd368bb2bbe8b7434fcb1312392d1e388d60832480c09824468d326e9b622d10668c8c59a73 (by decide +kernel))
    (s 33 (s 144 (k 7 14 0x7510d4d3c2eae0d4b65acf9a6929af14cbbcdd0d7aa21ebc1ac8cc60b7588962231c81ed4f46534d3495ce6a4d7ab400f422ac0c95c6a58246ba4a1f746b23f0630532ebb6ea22c49e0a4992d2b7a842b848ef285e33e69368fa18a15030c6906857eb89f0c48fc70c998e614d409c5f6c67769c1a0d9829ac8e0b749a69acf385ba7570b7ac4ad48d066db (by decide +kernel))
    (s 180 (k 8 13 0x3a88d11b065b9d35de4d3353a9b45800296ca399221830c6091ac1648cb29bc79cb8d09aaaaa59802c768d087a64b81a245b996e5b26e91fea230b7a0493623dd915e52582bd724c9695f815c4c110e1e2b852f14c723267ca629f71e520c4a71faa1385a9a771b4342960a631a02e15214d8d293262468be3819cd32ebb6ca25de6a91893dd224cb92d14592019d7764f8484d41bd324b1c8b2183c7f28163354fa1894166db (by decide +kernel))
    (s 150 (k 6 11 0x1c0135cf19dacc8d5c0cec32e0d9df6c544a32c35e639bbe44d62a25059a4869ec46568808c46ddf2a85bd683 (by decide +kernel))
    (s 54 (k 7 11 0x3915bef8cef54d992e160b35864c818990610d06e3448078941789209b5ea3235ed6835e82c066e3448078941781b45dbc7375a248689166f34684525b3315248ce5e64ba0d9cd6ab1616ea0505c25e916e8848d075db (by decide +kernel))
    (s 66 (k 7 12 0x8cbcdc48b92c48334122c86836b33d019f281e2505ca4123c0b93f182c726b23126e9d9a6fa46958a7ca410d0681019dd6c9ba47e13d7809b042491a5606fd287dd224867362bca4b1c8823c59b33 (by decide +kernel))
    (k 8 13 0x3e62906a966a4a2361a3156065df76170b654198c5309bac6b11a8017466b239ae55cb575723644fb2a4654fb55e075a2e0198e7649ebf51af975456fb633bd4ec6d91d7db3678c160a0c166be5d3c2b17eb83c2f33709048b7af1aa62469581bf5c3deaf245a578d491e691a725b3372d820a2722f172fdd1a90c5285e5a305e2b1c96294acd6ef427ac1284552341a85e3c53bd13216b07d348f49ea226c3470ac5e175db (by decide +kernel)))))))
    (s 183 (s 144 (k 8 17 0x4221a9a741b599564b9af15c2978a658e5fba1087a318d3e68e2a15a9e5364a6bc532e93e219198c1235956f949741b33ce8c2c16441734ca22c3d64da041889a3419b6cd45975590a07466ced74316166a07d082d94d64b9ae932b63f9a44d1a0c998a926ef53e25fa2c5c0d4270fd30365719e7838bed8aaf324dea8a8566cd560b04c9e69a6ba549a45f468af5a0cf98379b0f45457a6f59102484960a95f6454f9a91891de50b0bc75db (by decide +kernel))
    (s 180 (k 7 12 0xd5c1291e160b02e520c4263b7122dd234e068916e65a251325d67402159b311bc701858264f9ac2681ca98264868345bc71a03c4916d0e0b2677dd8bfc9c932624719f08c8c19e298ff801ecb458911655b09a444ba0d9cd6ae0c2c12640c208315351a02c4916d0e0b36dee69fe135c6e9338d0ed21a302ef3a2c03f89681884fd3207690c96c9703f49911219975db (by decide +kernel))
    (s 171 (k 7 12 0xb57bfc26db1e845720a8543e4f7ac1a7dc7700dd7dd264aed8177db24dde6ea42f236c8ebed9b3149af8bafe69138e15239acd469c42f1c0b1282cd468d4ebf4a1247317c927f9138fa3464eb423078596694400c558683 (by decide +kernel))
    (s 150 (k 6 13 0xab005dba2d5769fad17e6098542deb24ed70717db15125e649bac83a3150acd99addf226b75a105e280ac95683 (by decide +kernel))
    (s 186 (k 7 13 0x35fbc1d1b579552cc92688357acc7ea359acd4e746d5e100a5e29976afdc41e47fe358733d66304c9e35836d16cdeaa14a5e299609e783d6631a2ade2b4e5ff0e4e9bac835784294bc532fb280c60c9e35933 (by decide +kernel))
    (k 8 13 0x527efd0d5d120c52c558197d940631ae4b57550a52c68338798d168248b32cab7e9c481e9445a248653517a60cf940f12a105933f481eb441abcaa966435e941346372df29b725e03585c29520c9235058e7426ed566cd34d773d9bd55542b52f14cb1cbd18c68ab619070683667935d1e1734135124341e225420b36de241919d5c2c860af5f94d360482c99e06c337441122cc92624ba4a2d3252b1884c9978cab609200b75258b099a2d1a32f531ba54b72db33 (by decide +kernel)))))))
    (s 144 (s 174 (k 5 9 0x13379b0f457a3d6440b2582a578c0702c0abda638723bcfe5490b04e17e3 (by decide +kernel))
    (s 54 (k 8 16 0xa8ce5ee0e0366ab05cd32bd20e32f5e0d323c0d8ac2b819cbcf53a6cdd269a6b5582c970ba5657af420f4fa45e57853ec15a860ca476883384bd608d787ba49102a5779f18aa91891e06e12f5e25703508f95870b1f281fa3c9dd2ec15aba90d196a98c1241aba9197a837318d61ee92440a95de50bc7230360920d5d48682690906332c9dcfec575780ce5e64ba0d9eab142e0f0b1cc9f35e305c2443d5834e8d0757b448a9843fc0336582f12199273 (by decide +kernel))
    (k 8 14 0xbbeba6e74d6346459f4468c9d24298bd5066b314309b214b0403960a6909b43150ad4b41b2535d27c1ac8cc74be0cba4881acab61369f71fd509c659419b8f528c8c0b651ae04a12503059232c99a28709b09d96c76a2346ca84f5de50bc62a2765b183a3457aef285e3c9d9a74f279102c92568af5c20f0e477942f1e1ee33b7e2f4cb0c9b39c8953ed162e33b7a129f70e52e374c0eaf719227abcf8c33024781b19a44ea224b0c904ad15eb34a1c281e1c8ef285e3bad9f3 (by decide +kernel))))
    (s 180 (k 7 10 0x394c4e69f7c76512e399125ba4887280c990c1543e407058163b68b8929320cdc6995a221cd1712d49684e1d3d81571aa5989182bd0164b4acf3c742d075e381a656906f8d2bd6de46bbb38a92ccb (by decide +kernel))
    (s 171 (s 174 (k 6 8 0xc7154b44d8dd207d2648862304a104d167e381bb42a62060a0d381723c4c826ed6b5a0dc481334bd3e5d007ed4092d2b (by decide +kernel))
    (s 150 (k 5 8 0x1ca548151c997b57db1560bccd6ef9135f2b81282f5536ddfea85bd7ea404683 (by decide +kernel))
    (k 8 14 0xaea877d79ea9b33ce8070785b2909acd345b7831948683151ae3f120589417e9c64f22c669110c66833e503c4a0b26779da038edda2ad47a606888218a89116e5b09a6346f32daefbaf5da961a0b71a1419e1ad3357a7e4ffd08e41445956df3aa07c0d3c44e57853ed5781d68b8066ab7439f927afd46b85423f704bd6198a9085f2f0e2d7239018570ae5865c8cbe7364fd591e0f12135b2c562306dfaf149fe993893c60b656592d2b45e2c5e02321a0d020332664352f7cc8e56c72be331bc587a13d6aa1419e188cab775b (by decide +kernel))))
    (s 186 (k 8 16 0xd56aea465e97a54e31fa8d60cd686ae64a4692a006374ad0d613b47943bebce3685403666b420b0506cb35866f93a1aba9191298fd46b27d824835752321a349031926f54cbb13935725652015a962b4961997ea9992c6bf482bd3fcab331836d13244350f4af548b93643debbca178cb241802d66e9f4676b81a7503919f3c5d38a778019daf38da1500d9f2ca787420b04c54d7496511a0c9ba792278593385b43ff5a1d53aabc562c103a4bd709aace86cb6b7e87f108e1ae47203051185655b (by decide +kernel))
    (s 150 (k 7 12 0x2324da332039e2a5f8b23b1dac6447a3652c9110f759aa16f5826d6476a2cc93a6c8242fc6995a22457ac32958250a468b3f194da7db5e981c8f036394a906bb7993801ae06771b4d9df6c544982f335bbe44d6ab05ead89c88d0787b (by decide +kernel))
    (s 192 (k 8 15 0x46569ab8d190e442d18d4ae7b378646bf532fd4c72aa5956e9245e2425133c4c6646d6995a426ab05ba9166db44c84a5a52a4f84a464619be4e86ae3465ea635227d8241ab8d5e4cbf531cad052c1b60a8b66b3485ea583b78d74931da4cb2add27d48bf1212899c25ebd20cf18652bc499e462a24459b6e7f6899094b4a5d34d8bde1446178d082c1418e76b31a69ac277f9e9a6c5e6099aed305b2a0c337f935a3397992e16ab05828329a69a6b27dfe7a6af3851ae45858a60b8541b2cd60db45b3792852978a65d24c6191acab60a834199abd20b2661919c6c5efabe962f0b41b3584d41ba815082cdb727b (by decide +kernel))
    (k 7 11 0x3b483571a9552c558196336490863050522dab8d5e4cb9552dd3b48431b96dd48f93d94499029a8bd3066ab05933a55a6af191afd4cb312aa5956fb3a1ab8246b9552c269031eae1e40cb1da41ab8d4ad052c2698fd24248cb2663b48357048d72aa5faede630cc91032cab73fb (by decide +kernel))))))))))))
    (s 144 (s 36 (k 7 12 0xe41284ec02639024d5562be7dcbf047871cb1655d2c825f1b56234cb32957b96542f0b2cbf7d4957d68b85967ef2cbf345c2f57659fbcb2fcd170bb7d8f6c73e4850ba46b2af131c7401945aa40588f0baeda2edeeb032ca11967cf23a49e3c8ed1066346dbd18e70f0cbb246198526dd6c7b789fbda60cb4146c9baa79a98e5746f4d33a0ca4b42deb (by decide +kernel))
    (s 54 (k 7 11 0x15474fc361a64e7b4a100c56b3800633b5e629956202759626ac1ca83c3d19b3c524f0cd74659c1cede384d7a01b17858cd1cdd78c8c8416ca69986f949735fad8d187829b6c7a24b1509a85c8c66c93d683 (by decide +kernel))
    (s 45 (s 78 (k 6 12 0xa8035710ae1798cee52379a8108dc26568c7cb0bc35e72bc2fb68a937408c29835366cf72235870c2680f0b550a026401705a6d1abbe4567e4a6b (by decide +kernel))
    (s 150 (k 6 13 0x42f1dc0a8a8ced7980d35e2f54c6e114879d29ebd6f3ef5e47a9bac81c2a53c3bed8aaf33660360b1cc811af45987349669a6bf593c552b9083 (by decide +kernel))
    (s 66 (k 5 7 0x22f562996e9a1031c8d7229005b2f92d0722ce870e1ba1632a16e3 (by decide +kernel))
    (s 42 (k 7 12 0x529a615050e9215a960d87a1ad554f10b4638cf844d8ccb29a69a4a6b4c990d1b7b562c2d554f321a82c52548329a69a4a6bb7dde43ba5e8c8d7223149558fc0a5142deb03d82e125e8c8c52d423ddb03eac6b962f1c262a554f3085bd733b (by decide +kernel))
    (s 174 (k 8 13 0x24863c316a7a394f1dc4d608d71932f54462b598cd20d0e9215a96f93502c5a9e8cd5c4d71932e9440d7aa2168c6e34c7f001a1d242b52c0f60b746a058b53d18ab538f358235c64cb064f24b463dcead002cc9c4052c8768b74ea464291acdbd258f2cc560c1e1a3c2c160b45e117d29578f0d1a0ca6c9329a6e6bb7d9aaa816d4d38ac2a002d4b15e1358d027c1031da4819733b (by decide +kernel))
    (k 7 12 0x1a4cb23a44e57853ec547263066b984e8cebdcd1d43d7491acd2644ba32311324a953ec547263066296a84e8ceba51035e2757251b0cbd3927af577e9a533c523583a336689ae8f0b059105964d7468329a69a5325cd76fbc601924d226491c98c199266a9f7c97e1d70a15c1eba48d643b (by decide +kernel)))))))
    (s 78 (k 6 13 0x1ca45f0a0aa5e8a0702c56f2035e633be531a046801fd8d751a59ad4a3725850d42b1d188cd428099b3d53231c72480f0b01b4355a8a4643405c160f1c2aef9159f1ce96692e6b (by decide +kernel))
    (s 66 (s 33 (k 5 9 0x2550f6283c3e00b8ca1c2bc1972ae34521d5ead803c123ba5f602d447c3 (by decide +kernel))
    (s 153 (k 5 8 0x9302102e171a290eaeb36aac163891d9801c3 (by decide +kernel))
    (k 8 17 0x31b1932ff21471c08cf89181b469f71f7284e32e3652005ba606394a32cf3878cd927ae10e66b17b95de42458c129348b03f4787b84bd11255e7c7230366bea84c56a5197e92202dd342060990e3c9dd2ec1235c83573c85296136418c12406b04907cc9665a7301b4fb8e6ab7a1305f1200bc6832c970304c871ba4cbbadc0de3a123265ba6840ed742b7a09405da4438eaf66b590a85b3a2bd7c3b5c447a3367ca07d082cd616f1ceb35d1b1616cb9364b9ac93c353200bacb8d076fb3cf50214164e69f684e1d2f84a32d193d1a1c0c5234f24da208b064605b2a1eca04dc607b (by decide +kernel))))
    (s 42 (k 7 12 0xe5c2848652b22b1ee7845e4a55b508e1fa1552cc48d73e365dac4f82c828df24c3d334b84a496f5ae5e8d7ef1a36749f1220b2cd662b457ad060c5f0af5e16534d3494d76fb748b23385a64c48cd62fb19af545e4a55f25ab119e7c6cbb589facfde61e982c828dc93d607be5c24c9891964d62bb1ee62f2a6a11ae58bc6cb89f059051b51aa1e9c93d733b (by decide +kernel))
    (s 150 (k 6 12 0xa83c3151519daf307c3d62d8c3265c3460fa8534487a9b8507877db355e66cd960b6504c9669a6b24c5fe4540c811af5a1683 (by decide +kernel))
    (s 174 (k 8 14 0x2480678010281ed4f464ac4144da5501a6d4b05ba1af54db8660617494198e33e0cb0cb2d66d94d361992e6b248d628908d19b7356a69d48c89588c78582d082f72e1142cc906399159f9284d3735dbedf26a05a903da9e8cf24a15f5caa034da966ae26b45ba908be3318246b8c9cdf199607b05bac4140f6a7a3e49a6c746a59ab89ad950ff06305ba1ac14cb21d86508058b53d39ab89ac560128002d4b048d609f1eb2331da4819733b (by decide +kernel))
    (k 7 13 0x7cbaede8402c5a9e8c9588289b4269b52ca6ca911a6d3325cd609f120c60b743582c9196993532c6b94468cdb9ae9ed588c78582c882c14cbd035ae5a0ca6cac9cd36ab25cd76fb49b91f22e49059ae9f7aa04066934ebd51035b2e2d1cc85bd643b (by decide +kernel))))))))))
    (s 153 (s 36 (k 8 11 0x15f3ca80658511bb30270ac44341c2f0ff582c58a07b1e2c106fccaba5108394e926f5e830c8108f0be5dce1e0432d964d3f35ee4cf83faf46cb8a1f462a03c60916012c7559cd13c0df1967af32dc817a339a75c2813d9a6344ac8c1f1a16d5826411745b518860a0aa10b31b75e86db28b48687c8b8decdaa939add72a5bf53c1d19a98d0b7a60923951e50889c963dd90441347b28e12acf3ca1cf54c3f335fac89946deb (by decide +kernel))
    (k 8 13 0xae1c5bae70ee76ce1f408fc76b618ee06b36a3760ca4311f567973a6d6a01f63d511e2c0ebe18a856592592f0f448bdaf11802d810cf2e7e299604d269d79ea3eb919d9e5c417842ce46951c0ff68e0cd7275ae473e5187ba8d6ee5f10d151953d68580cb244d3e005d3950ed2115f569370f1085eaf0e96af71a0dd38a4344970599a6470cafd68bc346c5aa27e3ae5c791b2264bd7850a88e1e36711a10723bacd1d8a165341132f80b71c2d11e0c542b55ac81fc4e311c3a7dc2d1f73c047e991b4e30666b1791e44279c4ddd7098a7a66a824b7acd45bba98dad1218d66db (by decide +kernel)))
    (s 180 (s 54 (k 8 15 0x34a3c38cb8d1327a24332e9655889688fada9cd1a9970b5887690a1a960b8c3f00dda2b1f0b830a45a65c302dd3ed26c561d86b166a2741a31dbc73cb538fab236790490fbda9cd12b10a856a5d3ec89fa641ae8e681241a998aee828d37490a51664599723b868e6a234c9938eb3c7d3c250f0201d8b7db2f86ba5009833183384c518d84c519725bd6ab6ef24977060b315a2b5e9a24590c6b (by decide +kernel))
    (s 45 (k 8 14 0x2ac78ac2816c3c570158174880c8ee95eb55610a059d7c345c44fd5daa09c88f87a32ae9a6bbcb359f22eec34d23f58502e4b15bbee7735fe7f38b0156a56b434d0b45fbca3ef434d75aac044bb2280b21a8d55a51bd02cda9c2bb00f620715e1524f00d0216aac10fc591aa9a58643eacf2e352cd5f6ad6391cc962358002e605ee49606a3d47f50e43c060cc56c9fc0966f1c72038190cc78dac518d3bdebaae1b15248fd58d63b4e697702635fd4297df42f71d1a48fc8b1663b6eb09ab7a978327eb00a912e52ac4d86f9b4b1301c968933bb21e11590ccb (by decide +kernel))
    (k 6 10 0x1970ef97e65798d65eac142c97ebc64e0c7e7a3d5b1e2ab2cd57d251abf48283390cb7484f4d164b7acb2d427457ad068b3c6b991bb3 (by decide +kernel))))
    (s 36 (k 8 14 0x2be78535009913856ecc0982c4cbe252e711e1feb040315840fccabb4da66ac70a57f8eaba5dca0cf34a7398b8fb59e4d370c9c8708eac142f0b0cc303357541816fccf2cbd5a4d1ae1fd7a3ac8e70f43bb50ef63af91d967afd1853568b7522ebfe9da43eea4113a8e90c3287ded42f7590d0dc26150290842e45c6ce6c27ab9386556a13e3dd66a6795d1a16f4c5bb7791210185ecd53e5747099685c96ca236eb3c917d591e1699323c98cd42b4685946deb (by decide +kernel))
    (s 54 (k 7 13 0x84f8560ae1d02962a01007334b812a1632cc561d86b166a2741a35cc9ee71483a3e1f5646c898ae1c94400414311a270ae185415bb2bcb5609447c3a7d8387ebc153b00ae97409f87eb3911a0e4768bd42785c398c965fed991ded38c1982c8bda84c4d759e596ea2b86f4cd6a1e178725bd7098adbf554e27e3b15d66a2cc12737830c13190c6b (by decide +kernel))
    (k 7 12 0xb913b8c38b715d511f8c56d5864a3592c8fe81add188fabc4aff493ad8fc107aa25a8ed569972b57ad8ba180f1700cea52bcc774296abdce8d073985a1b009b47718570a74c5d54ef26fe3c681def59e554ebb7dc3135e807493acaf60378902d769c3b678f3ac46d98c8d716e3d428c3b1c2696203ceb94d108f47c3 (by decide +kernel))))))))
    (s 72 (k 7 12 0xd42b941712fb0e68cae011b865be0944760837cae039ee61267e1d285644e06ab0d86ae05f1cd40fec85f431192770b8f5993e84198c87b9c3a4daa419572b4a21c70d46e9a3ba68e43e202b522e0a77e166a14477242deb748a40b95a234987ce29c373921a5619c3d269e70b167e3a4d1ec603 (by decide +kernel))
    (s 36 (s 162 (k 7 12 0x17e870461c1c3cd2cd23e01644d2bcc785e8e56de70b0409d2edee4071080ab7e76b4843870a0e6394ac39568a2c4a850af1b16ecf570e6795719652a46520cb379426260395b63aacf2228e59fbc72ecf06aa15ce4486b6af94411e69ca13b35c89b65699556e6348580deb (by decide +kernel))
    (s 153 (k 7 13 0x829ac0f0e143903b16ecc13481df9e265d59971fd787557ee0762cabec822ccc12964c785e287e035092fc68cb667070735f5e8ed2552a94c93d4e3eb9565f183766d5bab558cdab785f136028e1b8c172855540b2ad067955f3956a350f62603aaf942b81e4ef3ce56aaa798556e6348580deb (by decide +kernel))
    (s 171 (k 7 13 0x1288eebd0988b269b15c3b176747f59a83c3464a07c05503b1655bf334e1f93872ae330903b13857ee15e362dd9f2e80ae591f853b34dba02beb6ae8695e0e3e45b656eba3b18e8c72bb045fa6019e4226e802e4b874f0e57616b85e06ddf815e33570d9495d578d53a4ef0c95f95b174703a2f50d669a381c2b25b254703f0deb (by decide +kernel))
    (k 7 12 0x2387fd6a953f3470e54d4c4ecd94afe1cd162ab5503aa8568f0deb3cbf00ba4d2ad970fd19cdfa6add40556aa07acf50d60b80ae1786f581ee52e78533cc624437451679d5c19cde18165cd1c3fe8b2fcd06996aac92e1a13d5be4af55216f59ab1e14b9c1bb321d9a81eedc543681685b2f562343994e1b55a24c9776e01684d17cc96e18c865b13 (by decide +kernel)))))
    (s 153 (k 7 14 0x5cbb1f86bf5e1f41e7801dc0a8019daf3a5e22571f2f0d0937eb066315101435898e186d2502e9251f34cfc42c07a9b2597c1c2a3521a39592947cd33f0077db155e66cc5204fbf0e6b800ec5e8048e005963e5e5627a01aaf0cebc2c16d1c0fc068d446b9c3b8e0be50ac7162166039ae5692ea7fa3ab459b3e15971e6d31a7a3e87085c181683 (by decide +kernel))
    (s 162 (s 78 (k 5 9 0x154084f39ecede059161b68e6932c86d161b40b92fb261b92365024af94294b (by decide +kernel))
    (k 8 14 0x1ab87e51abd769164268edcf1468745c5b5f8f52479ccdc057af39af374a23077233499f4419cbe456fc41672b4605c8dc215b448321c960bab459282e9f86059178873463632511a562ac78d430a828615a97ab87bd3676f0c9a6c08135d82cfc6f9f4b738067d112f0d005a24392c12399e884894e6f0c0b22c66c94d3a4f982ce6923182d06e723e5e3f568b123502d2b4570c78d03402b52c0f62a638167111ce76ff1d822c14ce241b4840a1d1421d8d70146ce83805c960af5e4a69d27cf96c918d55b9c8e5225446a05a57aac434aa15a9643b (by decide +kernel)))
    (s 180 (s 78 (k 6 13 0x17903b835710ae1798cecd42bf152568c6e0f3820f6bc30ad1a9b351a70bce5617877db3676939a074a68b788db946f0bb5ae98532665f54170ae26b (by decide +kernel))
    (k 8 14 0x255c3e8ddecdbce44a9f6992af4703891862d540e20c40f54cf410e2156a80605a6dc38538f1adf95fd1d1e363c447cae16be1925c3126efe4bb953660b68e07128498d8b5503888498e07ab800b34e1c29c78e0e2bfa3a3c6c7aa0788d1442d7c303da2b8624ddfc977aa14e1fbbe9966ce126762d540e2206eb410e22b20302d738771d27415ff123d6929a9d27478f11004f8643b94d11e44b4dbc0cf2525c2e0663253562dc7aac583d245dd9238605973 (by decide +kernel)))
    (s 78 (k 6 10 0xaf015bc80cd6b7e077033b5e769ac946cd5f9e8e570bce5617877db367b9b57e6842e558b350ad06cdd9859adea6282c54dbbb18a6b (by decide +kernel))
    (s 138 (k 5 7 0xd5621531830aa4d81035a344792bcb4234017c3 (by decide +kernel))
    (s 33 (k 6 8 0x5668e0e8ed40ec5e2c4677183550ae14bec081ace6b1e735f804c96c456793ab0f5ce747c3 (by decide +kernel))
    (k 8 17 0xd5c5a81fc7a02a33b5e619f3c86cede245ad492aefb599964b6bbedaf0d9d282bdf0a85b1614598ac183a3c2e15c4d6ea9b40b82ed2551599b155b4deae1a341b8de5aac9607a1320711439c83430af1d161687688f8775bc466f8ef3b5b9ebc8dc6cbe2a2d7ca14a5c0d027af0495ba82ad7236170b414365b4785e18edc181725ce495c6f912fa6a0d542f8598c8bccd8a8a8a8ced79d27d7c6d352b90d35c70bed8aaf33666b5564f7c0b2e341a245647359256f82cf9aaa668ee18bd1aa67f57188c1ce41a185749b12a231af11163422885af8607b (by decide +kernel)))))))))))))
    (s 78 (s 108 (s 120 (k 8 15 0x1a49fff9b4990cb03f8919b0b9b0172c342c933b65f7cb54047270307c714a161dcec9d1b8342e1f8cf2499ce28333597fbf6cc9c566a65e030e560779572319b8ad7946eb3096ac9841b42fabd513a2d9f030d734791237e9a79c2dc9d2b0f87a5daaad8db28ae4df6b0c4669d1b43718564a75c16af6f7c9240f1bcc9ed206e12756a07e0dfbf6ad5d96c960b4178edc2f532f0604cf6e8d32d84b5fc193876b85c7eae12c5e9603 (by decide +kernel))
    (s 147 (k 8 13 0xcdb9407e646be545c3b0ec79b78ec0ebc4e5e378966a6cb39a8932ce535ee5ae744d78046b9e3856668eb5c18b24c84ccafd314becd899e4cbec7f72a6fba1e0dc6793ab5b3fcfa583cdb0b6ffe14cadafe198d3687763f04da73b3220a7f23f1af81d74b7b698f8ed5b26cfd4c731afdb8755e674bb28ad3f637de170d8b06d2fdacfb532d874415e345e34ef91f81e67d10d68ce5c19604f0603 (by decide +kernel))
    (s 156 (s 57 (k 8 15 0xa98e52ae5365eb4305cf1201795a3aa15804703e50a51dae033b0cd58137c5a26af146bc5460344012985a60b4032d168933ba80d699e5e9946c54568b3000cb66b446a63cc80f94dbe15960e2b358bcd6ab3000499a871cbc02a472bc406e5c2e1f2a178735e1eed2b5e7399319e4480651b15a20065b3591fb24c799c0038ad94d2dcc4982632f00e5c2e1f8654d69cf94d78bc53aec096a9d45f8332e588c5335449911837192ae57244d7395b0e198cd58137956144d5e2a30580d6031eda2a1745800e1ed23036cc8718ab2406659f3 (by decide +kernel))
    (s 66 (k 6 10 0x24f1fab48d46b11254d071d5624cd66b3511d785517aa341469e1b96899a6bd8b8e63959c8b764f32f868e131603 (by decide +kernel))
    (s 30 (k 7 10 0x85957664a618f99118d2170b0a6362e158e1429cc80c6beae52235801f639cb97607588d72f4bc503ca11fcd72ec0a681656d798ed6a809298bf6f3219e35ce4a9c4c931b5603e1c2d5f4ab34a755357c3e4adfe093475115e0d52f7b17296db879a00b5856e3 (by decide +kernel))
    (s 39 (k 8 13 0xb8159a2a72b5e86b159266b91daa6839d578f15cd09375c446e58af1c475ff913857458ae1d73c3318261938999d000b6a78a53e6cbbedda540d1b325b562e1d16038595767ca20c216a344a2a546849f570ac5aa7c61d574f62c29c74a2a632b1503c93c5ae4c603c4d11881c2ae4c6c3e1e96cf284a7dd7c2997cbc364700c0ba531890bc460206a9f1871db34c589f4832de15b8d541657198cae5361c1881a2c3b4ca4c3563403e1a730c9962f4d9d3e62c51062064991c78503300c7c355c3b12a856ca65c3719f3 (by decide +kernel))
    (k 8 11 0x63677503953c7805307800e2e5780a706e3b50079c1eaf0cc70ba4078202063b448940ceaf95920332e94131035cae4c795b0e5024a4c35603e1928cfd7bcaa8dfbf066ce6894c3f711a6faab82dc69ce1655d9a2210bc51a0a01d5c29862e94181ae5730388c795a2c3248de0494986ac07c335620af1b43ef8bf1aaf06e3d2d83d4c485f6a14cb460608519449c59a4c7c36c9948719f3 (by decide +kernel))))))
    (s 66 (k 8 13 0x14bd7927866b23a6b3c8569ee71a65c687c31276bc7d4c9c6b71b9d38508e8b9505cbc0e1b9799602d828d7b171cc6eb72fcc8d328f9a8508d7214c5859a850137531a580f97826d9af11bc499ab8d1a23a2d574e3414b93ca37b1f0dcb0576b5fc331e2778deb93ae1f2b0aae12c5e285603b7dee695c19f23869b66bc78e790a65e1b8c49daf1f53c4237145f28552f0dcbcc98fc28c1af62e398dd6d4cfcbebfe51b10b962c2cd42809ba98d2c0793b (by decide +kernel))
    (k 8 13 0xe535e2f172ec0ebc46ac62589d1b2384807ad60ee6c072c0fb51f3659516234da24a2f54da05caa962306e30516cbcfa5834572ec05395b5fc331b24f36b55c302d9224c30c99e2401bc5b9649cdfbf2b2b85e2c02847a4a32481e35e64e91c2f4992c70a11b5603e5b3e29d6249b5cf84ee4ab42a2f1c188cd44945e97ee142306e30473839cb5fc331824bf34eb860592b0dfbe0e1c29828f14c1ad16d5e29240b1ac076fb (by decide +kernel))))))
    (s 114 (s 95 (k 8 11 0x3ad33b5e6921a43b064ff00a76759268f39a075dcd7ec4dc6877a4f8e718dabe1ae4ce8a671af15ee6a6cf86e66c496dcf32eb1485997c350f31d0eabc4c71d147866a3fb92f175a63f5a3bb8785de70a933515925cf36d95d29247ff33b24ee129685d0d8bb5bbe8f4cd5fd5854a18573933de6ea76ddf94478abe1a9589cfc8873755bf6c926d94207fc77946ef39da3859d704a1613b3c4c556c593768eabf34e89b665824c688d6eb66b55e1a6ddc609cef26a17f5c5783 (by decide +kernel))
    (k 8 11 0x336811a788eb45102e05e1d89c7d9e3fb3a00ff1f640f73e5787119cd3a1adb12796becf164bc59b4cb0e93483f8535ad6e30ace6f1e77bad3a2c9cfd6b119a44e75c7856083610360e8cd6bb0ebf2dd57287a6dfad198e7696ea270cea7378b1669b741b793d00c675f5635a2dd0dcc5c197a9ea6bcc60b81502f7380c60b8d5fc996dc02f7380c644dc98389d62a609f60b8253191381ce6c6e5af7cb77fcb9e65d8c0b5511ce5a864e32531a33bcb8dd3b961b446e05388ed12db933c926daf31e57c3 (by decide +kernel)))
    (s 126 (k 8 13 0x27681e6aeb67f7d1e54981635e2c37c81f88d6c1ab55022c92d81c9f8f54e0ba50058d6c0ebb5eaf21bc4b54e00a95d2dac0b120472e4a156119f0ee6de6a3e8ced74157d588cf3b9ac9379a32e1d8c93e0598301b7b6694a8615b8d922cace96c92bce6acd221cece9f2d5783c4a31ea46d46d2c9459aa6cb3afb279e0544cb1f2cd691d775b67a30abc1e16b9e3ee6ab1532e6f980567354f0c9978302603 (by decide +kernel))
    (s 144 (s 80 (k 6 9 0x3d6ef90085696234d56fbafd6ef9039d2d1992e89591c5166eb36a935c1a41400736f44ba2445166e4b (by decide +kernel))
    (k 8 13 0x56d6a8070b89d7a5f902e3d4078305c057cad44aaa8581006c34c9c6eb39021201925c633b5e62378f0bc7b184d3272eafc854fb991a6d203e063fc990d783150acd5428d7a7566b9342b9192e9cb3ea09519dd66a55ffcf8d162c4859ea6d73638f8f1090d76bdb50b0200c95c6bcf53f348983cbe6a32c7c3b4d65890b01ce5682bbed9b3049367fc9d6c3ebe958f8ba047a5bad548975ac1aa4dbee4b942d8b01a2d45ba3dca57626ad2f132e659e50fc063e1e160378f65066948f1c9207f1631ce0fab97cb02e0b (by decide +kernel)))
    (s 72 (s 153 (k 7 11 0x2d5c72d66c112557187054ab22c944ee384bed171039551bab8255e0ceff225d7ae74bc2e97afe01565b0d522c3cd5e44c769110b04c10ed2bd910ebbee8cfcd8eb05813b5b519dfae1cd9c1206cd4efb1eb8325e0c5e1603 (by decide +kernel))
    (s 198 (k 7 14 0x16bc7c9e32058dfcb80c6cb2b64e64eebc08d95c7ca27b8e5701cc8bb5eaf2b511831bcab948de77891ae031cab8e07a9f014a3156a3a1514df6c6760f5eb9d2f0b95b2d868c2508cab3758e7d6b59b29326b587d26495fcdf2170350fba320264b85a53ac8975943d0378c13679bfdf385b1603 (by decide +kernel))
    (s 180 (k 7 12 0x72b8061335c322f2fb94810de7789189571c0ed7cb4af3831bcabbca8d72e0ebf314b57df19daa616a522babc2f92a7e83165b0d1b23502c484b57d0e014b592f00a548dfc0ce24d688f6b3702cdd2d969be42d526404f97861694eb225caa1e81bc75922f7964e966fb552bd526db1dd85b1603 (by decide +kernel))
    (s 171 (k 8 14 0x22c2d32714b48ae5217699f4b126eb29121bcebe56ac92e359aaa7580f13bdc3eda1c95c480319daf3e9afc9502e3fb755a23ff24c0d156e57c645b9523f956622270a4a35af3d4e270e030abed9b3046fd531c355b3924b7e791af06037cda4b9fa41988d4a49f3b6d432eaf17835e85291037f03aed54680f07a5e160966049c6be3c48d6170605f2f085c198e0ba5ebd8fb9d211f0058e1582a42471a242bf9be25c2d298900ecba546f038e144b8780c6baeab931913bad2e6b (by decide +kernel))
    (k 7 13 0x19275d7e931f73a7c023b5100e9779c3d8b46a9d7d5f90d7099aa503e72237060548b54cdf2fb4662a62076b6187c3c5b3e288c9205d0a438c2b6da37f054f1ceb75a53b8ed5d2bedfa42eabbce97ade3e16c5dab65037895a02615da59255f127695e0cfed26cd3365e125346af5ad162f0603 (by decide +kernel))))))
    (s 153 (s 54 (k 6 9 0x11e50a6af36f5fc18e35636ce2c343fab808cd473833562c29c64bf7a2b564b5592b1603 (by decide +kernel))
    (k 8 14 0x3a9281ee3302a6039824ae3e01c25e044e5f62a79ea1acab4495c70325138d0215a8d73536471831c64c1d3d83aebf4b84572ab5d2ee4eb12d86b975a75851a817e4d1d0baaf3691e94985adb6f8f066b818b01aa495c64baa77f57a4c3c5ebf4f79c188d536374b5447d58d62a07981597d8ac0d16bd87c3c5139e5c615a2d875a35c0eb45a3ee78755fa8563939fa07e5255a27eaabc1b2de187e062c0625b5c9a44f446b0aebf81d78f5fc18e3563abe98dc91797dcaa1ea3b1e8130c46792cf9c59830a71c8d30e103e5587fbd17ab161c33ae55ab51bd7f1eab39b8762c065bb (by decide +kernel)))
    (s 54 (k 7 13 0x34c9eebf831c6acf88dfc1ab356bcc6d96087f566de188cf30364f1c8b3c19e4458e1acd1015b8d72db4df556c4792a40c1346aabc180d526a65b1c6acf885701a6ad73c7c0636cb043f84af5623c9a2cc3f64cb86a35882b71f270f49b1b11e78e14d592d24df681aab01a73 (by decide +kernel))
    (k 8 13 0x9585c3853b355f3e1f144207c2b718e7174b156015aa85f800685cab9d54dff8006c59a408ef71596201852e4c7e9b6b7f2b0039e2a59d635e6d366123700ea04c311f562a09d22e08b15b12fb4676b03b5618ef58faa5502607580f864a2bc3dc81e379298dc4be0e62aea61c113952cff549c5841b818a881a550ad462b6bd78d655aa429d92ae314891df5931c078958fab59b673ae1b0f17078dc3b140c958a863bd63e9275f0f164fb23570c5430adb6fa957d2804eab01a73 (by decide +kernel)))))))))
    (s 108 (s 72 (s 120 (s 91 (k 7 11 0x189aa3797d8a5cfc00f7dae27fad44ae76856052e862a0c523190f4682f8eb215834b01d647379b4a1246b49a140b8371f26a718d86c861b144305f18650ba18940c529993fc03226f1404f4ab23594b66e00ad0b11a19d2c085dd3285f96c3 (by decide +kernel))
    (k 8 14 0xa6cef902e6972058af0645d2a2e414ebc52064cc76f91260b37c56b95ad0be1fad8a43f8fe35cf1d0f5ca37e39d78a74a36cf6bcc783d2d56c5695a8ceff2408b92554876ac75e7159b319a39a4f0582f1c6852c3151a6ac1f2b1785f576b8b42c6d941b27fe25a21b01182a291e86aaa503718574a05ed380cbc70e05dcbb57cbe5abc7d486fdbc19560bc7f1be42a738df6c6772911c73bf46e0f0b35c7061565e9603 (by decide +kernel)))
    (s 156 (k 7 11 0x95ce206a1c38a8568c8e18a880a0e72fb25116b27f21acab7524d0cd58b02031c0e94ea47f17d650e746386cf32c1b0e9503e25e4fb487f1fc12ba50f9ac2b518af28a70605966cbb4c5e54c333ed267b1cc78e540bb96ab4f225a22565e9603 (by decide +kernel))
    (s 138 (k 8 15 0x25949de02172fe265f4091817c385e234c9cc80b1ae7fb2ad91a093f4bf6f7294d5985133450c0e4ee580b34c9dcb4af051f172b814eb588c16142e7fa35cc9258932f3f9e991e5f52f1c2866e0e072325420bd950b86a38508cb71aa40f0b0343b1f0a35896ea6993d910d9359418171c951d659b180c1654180a54014c0b06c35ce1f4f6cb5f87e1f66b2d7813060335c12f816d6702935221da50b00e7c98b81fa89f57b0d0663 (by decide +kernel))
    (s 147 (s 57 (s 150 (k 6 12 0x48d8cd1c8b81aa487a3ae5c6201423190c13103509943890859b80eb6182d9206ecc57a403 (by decide +kernel))
    (s 126 (k 8 13 0x12b4495984df603010cd6d94570b87e0e5c387ca91335ae515cd69b4d78b7a0a251182b970b8a43b2c0370a35acfc5406cde9c99280462b44c02bfcbac17b9d2219942e91572be3abddaaf736eab05cae162366b65a08329a65c85976fb64917d55815364a5332c50ac3233486336476599b649b1e9cb1235d28230abdd9244a128286336476557ba2dfe5f305ee74886650ba455f8b1da33 (by decide +kernel))
    (s 114 (s 60 (k 6 9 0x7e76a44aa021b2ed4acaa0c8799b05667f991b52a8086cbb5090f336ccbddfe646d4243c0d8648489502745b (by decide +kernel))
    (k 8 15 0x1ad25c2e08528535ca8041caa0239aa8ca81407091cd54655880c6f6595000d6cd2021896db30001ad9a404327de66ff325b41921b333553c243800a03355ef0534803360a6aa30031b6cc000d90210cb2a2000952184ef337f992da0c90dd3b5090c4b68a40636ccef76692a0c80fb2a384288745b2ca8800255010f0366b60a570b45008314a14d66b60a570b45008314a14d799b954087f65010d999aa9e55010e00280db30004acaa0c8799b954087aaa021b33bdd9654400189959a40f4c8781b34a81480e55010e8b61fb (by decide +kernel)))
    (s 66 (s 0 (k 5 7 0xb288881caa8d82e6c71c28862921a403 (by decide +kernel))
    (s 195 (s 132 (k 4 6 0x24833c693932d6043 (by decide +kernel))
    (s 162 (k 4 7 0x9883f65466a43c4076ac3 (by decide +kernel))
    (k 8 16 0x9883a84587880e56c50021a2220ecaa361880cd6d1682182996458ae540397098a429ae136ef4e50a162028276291222cd70ae5ce4d9a0861fb658bc490a43f4b9629429ac8766abde081507648b35866ef772aa7350a21b0c501a2220f2aa3350a21a2c3001fb060f2aa3350a21a2c3c5018def12e4338d8bde081507653419b060f2aa3350a21d65860a0321dd8ec5354658df6280d166bac9be32d0c56021314853584ed10ee0c0eb2c3001fbc4b91b1182e1507648b35866eb26f8cb325045629429ac9f76fbc6d8edb24a65b2066ca24ff244c9a0f4c8781b (by decide +kernel))))
    (k 6 10 0x4287812af84df665b5588ea2b149a50b9add24348070d5e6f8cb5ac562911a5990b9aed4061fb (by decide +kernel))))
    (k 6 12 0x4d2481d82e5010cd749a86843634c53a5e0a929b260f059a91d1f015030561813c593f966a03c8294745f (by decide +kernel))))))
    (s 48 (s 150 (k 5 10 0x2a6d4677e951e4cba9bc55e66cd94841629e4a1735e2e2d0cc20cb235e160b54bf6ecb (by decide +kernel))
    (s 180 (k 6 10 0x858f853aec790a50b65acfc9594d64ddd2b5ed467e293664990839a22d97499389bb0ca3c8c99291e45941655b6535b8480860a6525a8d1a4159745b (by decide +kernel))
    (s 195 (s 162 (k 5 8 0x29d5af8a022b14c32342b29ad16a559396248584f57a479c0c10643 (by decide +kernel))
    (s 126 (k 4 7 0x6c8908fb46344923d2b2 (by decide +kernel))
    (s 198 (k 7 12 0x113bb489c2529a2d82d432f96236c3ea9c24a68b60b50cbe5deec46d87e1294d16c16a197cbb7dfe51244b0daa70929eed82ca6c9fcbd48528ec7719b28bd9335b9090f3a086cb17b266b72121ab16821deed9317b909354865364aca6bb7dc66ca2f29b256535b9090f243b1d9332ca8006a432cc05000d5010e7f6692a500215010ef76e5b (by decide +kernel))
    (k 7 12 0xdb6322434dd661da64b2d16cb4b5785ab0c86ccf0ba8b6db6647c9161920b4c76991f22429a43b6dba9160ab4e7f63b516db6c5264f148b74905a77bb1db6d916c5e64c1569e245d8ec76f90e7d034644869b6ca5566c76d9781b2adba76a142c806484285cfedd3b4850a80877bbf4c948da3521ba646d42a021deef336cbb443036e5b (by decide +kernel)))))
    (s 15 (s 162 (k 5 7 0x29d5ae8808ae13648087091c498edb272c18be570b9542e6b (by decide +kernel))
    (s 126 (k 4 8 0x1b2f346824c8fb46344923d2b2 (by decide +kernel))
    (k 8 14 0xcc114d22c1569a27769134a3e60b508f976fb44eed22694504b05a3e5d5ef769174a2ac16a11f2ef77bb48ba51443e5aac1763b05fcd8622694510f97cac90ad570705e06ca6a068c890d363b4c965b25124345b2d23521dbed16cb4a1d221d5ec5267f806693943a443bdda2d96910b1db33266890532586226a9c24a669004505a865f2e162f29b256535b9090f28764f0c864cf1b619210a16e9da210a1757b74ed4243850bbdd965440010a8086595000d5010edf65980a0042a021cfecb301400854043bdde36dd2e991ed42a021fa64a46d1aa021dbedd3236a15010ef7799b65dac490f036e5b (by decide +kernel))))
    (k 7 12 0x6ed22e944582d4790e75034654566ecb036535030ed325964cc73b5990302ed22c9799b1490d4a16ccdcb6db62a4214243dda45d538494db6d9416a1d3e5956f1371f05acda06c4a2c8e4b05b2c99e36d523995371b05acddaaa70681bb27ede251334b46a5c6c144ba06db29559b9cc9cc88496f9859ac859745b (by decide +kernel))))))
    (s 66 (k 6 12 0x626fbb2d5acd5523a89ac01d7c75cc29d63582806087a481f421b261d8eab6cc30d5624cd5010e88c68e16145b607c257b6a85c3fab62d7357b94d434421800c2b (by decide +kernel))
    (s 12 (s 126 (k 6 11 0x2597fad1d2e70e757b4cb091c83b78b0b83366bcc15c802ae0e0b25e1a58a15d9669648928e430159c0c341fcd43808be6b (by decide +kernel))
    (s 162 (k 6 11 0x5ce317ca80cd3629d3917e97412eccb7f79176149b65469f45d4c5665baac76a1ef5be4188a35f1a65982c8ba04d0360a1c280ba8f27672b6d2ecfcb4be691f721ccf380071595253 (by decide +kernel))
    (s 114 (k 7 11 0xee929b3829a404ba98d579c122cd682f7609b7829a8541dbecd57bc122cd60a83abd8a80350edea6b3830a5e7a9d6a6cd9da644168b3582a0f1b62a00321dbd4f5057e7536bc3676982e68150781b (by decide +kernel))
    (s 54 (k 8 16 0xedece910cca569ff238690b81af40cf1950ed5490cc853a5e355a7f82c8ec690b2a2ddee668cff0856995c047b0a0b62195127c21364088086545bb0c877786b4bdd166bb20541bcdb0d058e43be6c5ee8b35d92031ad4b0d05deede6f891a6cc528535d902a0d12f5d08d4b0d05dbec72338d8bdd166bb2408b6c341763bc3de36d93b467950650bf1e929aa319a04c862b5348943123ce831c1649f0596480e0b5529aa302202196ed143265f80c913d08679c0143505e1ef03639749964a6cb2404319adb43b09247648fa5e8454321c169cd5307c335d465f662fd221aa7c7c95cd563b503685951f3 (by decide +kernel))
    (k 6 12 0x4365fe881721ca46809035039d201bab82531dfee56b9fa5e166fd64d40da162db1db8b67997e109924392ff60a2150430a7cac4db6ab06559f7 (by decide +kernel))))))
    (s 39 (k 7 11 0x10e9c534743b160aaaa98f4b3ca0fc6c8fd1aae000f0708e407673a85c1b0ed7af41bb5e5a01ae966a96f8aca162a80e8463ec8b79b406e486c29409d97eda001df645f634ed5f2cb74bc18e6c694e1421523e0c02d7c364b1e15c085aeb334038ba22543882571d0c2b (by decide +kernel))
    (s 150 (k 7 13 0x4ad2a655a664f0642b45c760bcd142ad487e57b460f14ef00e1798cee17c1e7055756234134d8566cd52fdf7aea991aa9821c166a29d202e03b2c948b9a808acd7c90b9ae570085be768ce23c0a18298ed58683 (by decide +kernel))
    (s 126 (s 45 (k 7 15 0x2125465e3b2808f21c1028d6b3d54d9bd392ab00aee3bab6bb11e36c1c1f9125326b76a545b152501e2a0d528491dc56435b727a55366aa15c223bddaa4957b9b31512a105e1429972165e36701c79af1415850d076fb84952d70656966ec30327897282f26c315d0e604375a1e3fced19763b548ce25d4c6cdf2420bc285b2d548e01820c46c51ad0a1cdcd781b (by decide +kernel))
    (k 7 12 0x1f205f48677a9d52e1d799b31515a1c16a9c3e170b65cd627049c16c8e125c76b358621d0d06f919dea74db70ebccd9be70416a9c3e16cb8923d0d06234731ad0ab8dcd66ae7f91978582ca955810ecb00dda748670380d982b90055c1c16a9c3e172bc0059789c388d91c754760432480d070e1f0e02270f00115cd61fb (by decide +kernel)))
    (s 114 (s 15 (k 4 6 0xd4e9b795c2d960b1c809af36900083 (by decide +kernel))
    (k 8 16 0x1a91e01aa8ca801aa023c035519500bdd9a486910866aa32a1480edf66a808f00d54654db4073fb05c3e29031aa042d99b29b214676bde570b829a8541b28380d9cae1705350a83b7dc28cfe5701b395c2e0a684691c020ef7799b9520c47950e6a0015516ee3a39facc237ca09e9b65037192004f0372a808e6aa32a0069505402d2808799b0c9aa042e121b330cc285c2430cc285aab52021e4ecd5011e01aa8ca80636e7f60a6aa30055d348f2a1ccd54600aaf760b2a1ccd54600ab2776b48f2a1ccd54600ab33745bfcc845af4dacd6d28321e06cb76399adbf728087b941e5238410ac09a33 (by decide +kernel)))
    (s 162 (k 8 14 0x1aa87b6d11de622fc2b002fe50bc14654e150196aaa02b2563802a84430108634ee3a292159b0592d5365cad02694f548311e54398e7480635d1ae13409f930d53e455c2857928cb76f92af035d9294d530592828355a20ac09a814f968cc1426b92a8d086c69967c3274b4a6c982d92c90672a53f22a1b23b2181365518cd31e5a737c832105a1f282d0c43634e94295255834a669010590d2001801365f2d178e002bc9461fb (by decide +kernel))
    (s 42 (s 15 (k 8 15 0x5a8deaa77b65abe1be42b354155c2950718ba52bc23586178351a0416e8cec39694044c8ea37c883e440e40ca846c12500803b49dec335b3a2856a3c6d829939416c3644d292a87a8d5383cb14ede19323d08604c170246195ca8705e06c6691ccadbf89925a6337a690f36af35541cd1164986c3e04504331aa019ea6cb3260a0c4572fca1f543f872382d39a2416c3e44d288ae505a2a8db3e5b33 (by decide +kernel))
    (k 8 16 0xb51bf82e42b86ab4cd82bcc5c2706cb6d43992aa856a592ad620d64f634db009687540d8e1aa8573fb11a1c23c05480caad5874a14a3b7d88da3a00211e0152a407693bd874a14a3bddae79581d6cb58b65b858365b1d8ef1b60a0b61f226949543d460e0f2c53b7caa111e647a10c09b2d7fd16ad0c9bcd9a4490eb36cb64f4e0bc0deed22e947cc168aa36cf96ccdd2f423995b7cc6c92d324f8b55e0a4d9eed0220c86459668e640cb0fa814a16901364f9664d54188ae5f96e5022f0e4705a73 (by decide +kernel)))
    (k 9 18 0x2cbe7cb4a0b32f14bc7d20a64a0c87092a6582ccbc1ae90532a0c8751b6583ccbc1ae90532a0c878db1db6790d26668b0ba41480870996890678c140bf9285a6eb088a184d31c16b9c40743ff49531db6921bd3057a7024ed645a2b260bf109974bc7d200142dd0a20c873fb2ca14265f864cd0b74288321d8d44807a60a34e0bb7dc0d1a2171da41e98cdda2a60340a876335176be045d8ecb2850a65f865b282e554f4008ca2d8288321deef1b659420c997e0a6cffca9b79ad9a4045da5e990d1affb248e34d14490eb36c97a705e06d93a41942e5683508d16c144190d9996ec3287c2e9052021c265a2419e30502fe4caa35a62a242369f50c2698e0bd4c1fb932fb285a2e978db2046ab4b5200a68a2db2523d90c94abc6d9643285fa50b83368cbf19b6a3f59b6f91a6c9a404588d023d3218a8908d23d433105e06d93a41942edfa1ca3b52021b330fdba6d2f4c8e656df74ad3248306690c69c34724e26e15011fc4bee123bd31cf0c8b65738902a1c450c948fe440618e0b4e66df (by decide +kernel))))))))))))
    (s 66 (s 201 (s 195 (s 132 (k 5 8 0x24d1117c9125c90b444bb9696f9839530b2d178e148a833cf568d969643 (by decide +kernel))
    (k 8 13 0x19b2520d5010c66c94323c48733b1da63648cb6532f0565a518d4ab2066cb8e26e95037f92cc8cd372424d140691e7ab0a59a00c20c869cd12c93264706124f2e382de6990d3e24d06811e884e33f9126c90670a620b24812af0c8733b64a52a4499a60b648339512eb42ac5aa9863f420c873fbfcd9e94ca641270b05aa419aa7a829128321d8ef036495bc080f6b1799664cd745b2418631da0c72fd3081e63beca1616f91af4312769423ce94285dc6e1593c329dca9e5d6c57c39ac8775b1db271218d9232fb327722a6165a522c0199e45343b65d23274b3424f16140c20c8745b (by decide +kernel)))
    (k 8 14 0x256d48f57ff1254cd5048eed4c71582a1cd5858c0f844bc4a1ed5d5629b3f9010cb6a9eaa53ae182a0cdf639b3f1cd28395a15cd60c5e65c08eba59e748aa7204c860395baac475b9e123fb1c566b6940b844b456aeabdcd2f0c15066fb1496486eac79d6974a1404c06f9e3853508eca24c269a85547da8436545a6a24c8621bb8d84d45e3cad0ac8759b9593991092e10a05e1d9735806c73a54bd5dae2c2c7c37c856aa6067564288991f1240c30d060a0475d2c065bb (by decide +kernel)))
    (s 192 (s 45 (k 6 10 0x54c832b242f390134fdf24d9664df2600416a9b2067f9fcc8d0342746e9741e989354924090788effb360af665b87d443 (by decide +kernel))
    (s 195 (k 6 10 0x6913eac2c5aa4eb05b23ac7159ada502c49aaaba502196f73c11208337db2b5312fda551e190de9fa85e808f59b05438570b2e6b050319724813d2ecf1c288603 (by decide +kernel))
    (k 8 14 0x4aaa44b9ad73a021d57081732dee5727563860a8337da4d45d1b11d62b909373c087638ac26ca9ab5321e25fb2aa1c2886f4d1555062a1591eb372bc2cb9afd3878832e59149126b21e94a81301e8d0670d6047b5086136085255a419f95ea1a6ca6fa2b8e8590eb3689938977eca92a4221bd305b39d21206e330911908679e1058130543e91a42b59b01870ecb00dda6c99305a52a6c819b29a7c49aa4f3d5d640056a9150a013aca168321a73 (by decide +kernel))))
    (s 45 (k 6 10 0x5a50a56d78643a9a0c1a81907f136a4330c3a5eca0d14eb4beaec85644e9428399556786285603 (by decide +kernel))
    (k 8 14 0x12a0a55cd5048ee131c560ae56732d9ad9da9c02a0eab54f552f0f15066fb05438acbe22eca609f64780a38735fa70f1065c726525f6486793ad2e96721581301d8dc5722a7cbc2477098e2f5cc1e6cc541d5629b3f902a1c09996d53d54a75c3406fbc4c21d8fb48572a759258f6301c245aca1c2f9784566a85cd69ce54cb43c247f45098e2b91a8b059b10557b9e080df60a87f9a8b6c88991d470e6ba59a8bcd42887a54a490ac0980c0360da9adb2b182b041c569b5cace65b1da6c41559aa037ddada42bc5b192448c20c06c90543913870bd4a00115fa91f8e85cd787b (by decide +kernel)))))
    (s 57 (s 192 (s 114 (k 7 11 0x2cc000a0d429010c33090e42338580a31264b4a0c8787b250cc0d4150095352a64b4c990d976a54ab990868cc6699240cddaf124b4c99508787bbad9654400c80e13358a0c861934c8cd5010d198cd324885dacd6cd2aa0c8787bb7dda50a46250297450219321a73 (by decide +kernel))
    (k 8 17 0x256c53266b19a0472d94498644933f15b04f4d15c8a99a409c1932184d126d0cdda526192a644535e905ca44395fefb689015c7208f6a90a6a92ac930b65a13466134490a61cb6b19bb42452613449b454e320cda22c1b2b5efabd372e0b06d2e5966cb3264985b2d0987eff2476ae9565f912639838a90c014d5191ec136f85348c177fb95400ba5853c4956c9325084f0f7091e123d86c330782d5239f34c94e560ec073a4190e430261364fe582ed28e8b789439288e0e4a37956a09587b913b0e0aaa1c64349b37c5fa56403c4a1c53e788e0e4a3795619519a88704314e0618648695900c3f6fdb (by decide +kernel)))
    (s 126 (k 7 14 0x253c7112b824f41c64706064b23a8b8ea3e52ac9587f9da6c90ecb4806590606a181a886cd07190fb317e95900c0366a4bc1c66b70ac84639618b0a04341b24068cc06e2f17089619802354b66810c53a45523719f3 (by decide +kernel))
    (k 8 15 0x4adad2270c8fb9f01503070ec33514f8d46a901a2e91560f2c0ca911228f12c3956cfa93ed870c1a3986083218e5cb48061fb1ae9b2cf7a0a31a6411da5cb4672a350720c15203506905c10c1518023dc6dadffaf163b446e57fb954014cd20142131ce915787b24f8c55e6a991ebe087058a85f8a0336619f5e1d9629429ac92c700aa6086833e66ba982d968083664bd415858a50a6b11a8791d06e5b (by decide +kernel))))
    (s 150 (k 6 9 0x1974a57a8042e0cd9b29082cc6c2dc6c73eaaa08f22b366b25cd78a01564928868331bb5c2cb (by decide +kernel))
    (s 126 (k 6 11 0xdb76912b41a0979192e2473f3590f48b3a565aa452249bf48736198487234ae36292521d66c9503659d2b2c036db76a7285e5449c8e97010c174b2ce959787b (by decide +kernel))
    (s 114 (k 6 10 0xbb5a824951a0e6f5209fd48e6ee3629848759bd4a14964a8481b1da4a6cc970b14a1567c734d60a830fd8ed25106cd170b14a1567f5239b9ad2691d0787b (by decide +kernel))
    (s 42 (k 8 15 0x1414c961889a5197cb51cb41938382d1289b0f9134a3e60b508f96ccd52f982fd6b283238922a19ac89aa529a86c9891e5dd6c1517b264fb2808644d17c15417094a78b27f2fb2a3c6d82d87c8ba50320c7282d47922d11be439f04d71b45a245081b11a743525f66288566c46a52cbbade27473e0ad5ff224d036d9acde2760acbc0dbe6441e9405728a7ccd644dd3e5a8c6d806f769174a3e60b508f960a64b0c45d28594282d97cb0551e06d52f99105828922a566b226a94a6a115123cbbad8282fe7137618898e4aa0b84a53c593f97d951e36f0f7f90574993b0d91754a5350cbe5ca8d23430705a73 (by decide +kernel))
    (k 8 11 0xeca2c568805a789db272ed6c71f4438321e3271cfea50a4b40c24de6c502d09a639acd25401cb64a0e3e8f541832182ee64624c3f6f35162b05a626b34950072e564e24fc692ee3e8870643c3dcad95ad535cad2a188ae9505568891cb73a443c182e900e56cad6a9ae72622b54d578993b92a4878305d201806c53a07aa7c90c1a2996f5315d6418659a8f2830735e1ec1b775f (by decide +kernel))))))))))))
    (s 77 (k 8 13 0xb5afd3b796d8eab71a77ced3be7358e47723673e4ff34ee44f753ba4a93d1b238b8f47580eb287f9757cd99b2119a0e1018d7b96bc96f1c0745d282c09fd3b48e75ccd23fccd052ddd7edd6f52372a6a58a5c90015e35cec86a30b773b6ab81b23b02d074319b17a32d5e8e4d36b975ae76c0d36d521d6fd3c070a871ac4bc44a0fcb5490754a9e6912e861cfd5d6c0d19ced21efd68bd4d5f0d53098afafc66b65b57c005e1a0c0663a5aca17a7aa5cb8cd03c86ab5457f4481ced6b41857cdf501a6daa02f0b35937596d5685d802dab86e3 (by decide +kernel))
    (s 73 (k 7 16 0xf9a38921f97cfca55cc8d6839540659a6c19c89f286bf599b9435a0dd50e65ea729999cedd6e50df3342b42d544951d13de3614346b60a8f6714a16eb4798f2c47caf934c4362b95cae8683ead66d559d144db0876b207f1514fed68b36d7a166b748eb91a1df3601e6b78bb1c578ae68b3bf17ab5c98cad29d2f8eb26107c3 (by decide +kernel))
    (s 89 (k 7 12 0x2e94e595e3685a67efa3ccd850fe143b19aa4daa32e88068bc0469b6a8df4a6b2fc5bccb019a526bf7e86f1b7181394d1724d6c6db4474385a5bffbea8178a83ad5adf9b8e6b94f92cdb1b56b35566b93fbed03f131e8a81970ad7a06c539db338510b7f646fd9a0047c5ccda1d170ceb (by decide +kernel))
    (s 79 (k 7 10 0x2ac399019ced8e9b487e49020392667653b2c81e83b39598ec6b09a4778d880ece05d3681f41068d78d4a6dc0f32c0735c2d5522cc3a81d9fcd41239bf1e237df2487ad5e2c8fca7e5bac715a169b4071ea36a3b656302c16b2d5c88d29d1739a1e97c3 (by decide +kernel))
    (s 83 (k 8 13 0x14c2a9370f972df7a91fb8a4e70a497ef943be64456fce73723be5aa4148eecdf6036e680d32c7762b428c97e62b50ee5e14cb1dd8fee122e3bd43bf3faeaba48ef6b214dc64902e874a454e6dcb16ec0b14a1e498bfab99a03728443b7e78a1755578b52d026bd2938578d39be1b0c15e348e59b2398eb364738df990dcc8eec0f01a07a6d12dc6c2abeca0adf8efdf8d5578a5fb93e14a01dd9bef8743e5bc7e3d66f1cd4e76cae539b4af202c6b (by decide +kernel))
    (k 7 13 0x93c78bc0b8a454056fe6701fc9002923b8cc6b34afee742f86aaaa041dfab2bc519969a6f1a03445c38c1eb22e9a4c71becd225be5e31002f8695e5a03f870a67b0c0992549000f75a69206fb124539c1dcaf0174365a078d735d56831de81e21f2b59bfeaab255bc9a43f30d15fcd2215630ec57f347745fa34ab60d0653198ef2b75a039af8e6b37be4e7511beaa03c17ab05cad0b1adab (by decide +kernel))))))))
    (s 89 (k 7 10 0xc4a540d97da976609294a4f77b516c2a9785c13ed6581cd6198389c96c9f6a0e758d7c582cb7b548872fbe4bf04fc5a2cbfeafc0d943e6b5adc7ca8769a77f07bda6f8c07458e568802a9687bca142a79d78c06691220bdaa527bc4d5fd15a9b33a5023f6fb34ff525ac4743 (by decide +kernel))
    (s 97 (k 7 13 0x1f2e9abcd73d5630b8265b503f8ec20e728703f468af7da81fcbc70a3bfb52dd81f0b43b1d288d156b53e37a1039500782a7a1d8feba549a8303f46d4e941a5c12fb5adce2a0126cbff4e83a2d16c5f624fc120a19f385a3c6b85f38110fab0724eeaa0c87e5aad5c89723c8d0b5cc9f0663 (by decide +kernel))
    (k 8 12 0x3a98f0b350fb38e5f6a158d060f83bc0efce87537920a6cc46aad4662588d4609eb582912944233a1a0f46ab64fa156c8e5ac73a212e42ab521ad663a52be4702964849ec73a27ff239e366dba1b2d99cab56b43b8e330f8dd408c40ed66af31483c6c35f265d8e860362d26cdfa38fb56a9399fab65b137fad832e9446234dbe9f142b1d0dc681f279c9b7d198d07d90531f668f6324a5603c1c2d0a00db182edcebe3c134970d9df82d78f1198019e70fd027dcdd398f568b41a30bc46307aa6dc13228f30f59a64ea509d1f1675f57aa87f539fe811b2f1f63f2c6b (by decide +kernel))))))))
    (s 96 (s 147 (s 90 (k 8 15 0xcb4d98383bd85a3bfd4d2e0399de83a3d2d1d16ebd2c4349dfe33180cd223d1824ea8f15a5415a7dcc37aae5b23c041825cbea16f59ba7829bfd0623518472a2af454b23b3ae86e362cd69be72ca5c8f029686d83896239da47ce4876b0331e0c93a7b9c2b25a5d2f93a714e8f542dab31d2d05318908c6b45438522d9d8bce8833db67a65e3623c192c1e83c637c270ce11d007a35da7444ebe0ec3bab1b22540f6c0c294b61a54135036d98ad9b8a6a90b5529fa900b6cdf251b7ddbf4af78ab36cefd207f9315f24e9a96c4c543929aac296b41ae7a394e150e6ab0311f24d6a9335bf5034cc033873d19d6c3 (by decide +kernel))
    (s 72 (s 109 (k 7 10 0x75f3a1e399bfd40216830a59a274c91dfb789bcd68dffe814c7648580f4637d34aad3666303b25ea420cc69b78387047835553c458f6862efb3d58096a954fc0653b451ead326701e00e643558eb53fa0a5c2e8d4982c5f3455d7698d922403656260e070b136cb0aceb (by decide +kernel))
    (s 95 (k 7 10 0x226a335b64725dcc685ea9d31747a2e9ccf4ad48788c6b050272fd1e496ce872d42963b2edfa6b707a47b0e7600b41b63948f62312df20b2590d45bb5a32e62b4e887f3f94b051198f064a802b (by decide +kernel))
    (k 8 14 0xa503f8f88d64a2355719298c5494473985c08a1823425a3322e968ad91e3c4a926b59a55f031ea5daae6c49dd2a7b96c0b15aa7d9e87c39543f0f563c28cb4cd9eaa7faa4392bf872c1d6c5d0dc64bc7fab96c16b1ee759b6a54d4ba188d166b8f80c64354b1f3b4468b4b4eb59b37b964c8151dcbb1f0d73606b2aed4cee0954f4cdacd78246e0c20cf2aba76212717980533ded3025e0c470314e813f0b584b562116bc6b42e76d52298ff8f35d8f1e3856a3 (by decide +kernel))))
    (s 126 (k 8 13 0x372990e6479e6c29705ac7a9643e49b7c3a9e750343fad8bc0fc38268b01d2eab510e96956b9ecd8d46b34afb3d0c96e80ae77d17c3a9b37e9e07b5e6b4bf05c181f6300359ab11e4df66ac48df5588df6f1b55d3fcdebd36f96818b8ac04a5e37a81396c8691e2901d8f7c9cb40c4bc188c86b6752adf6b477dad8e8e0ab79653255e88874362db2416f0acb2b5afdaad5697745c371fa9bfd0e02af04722199c28802f07d903e8dd7ce216b8225699992f2406059d6c3 (by decide +kernel))
    (s 108 (s 95 (k 6 11 0x3b26740205220536589e0b6545be76a2f7ab1da00f6618f06c99a3a149d6335f8d76f51de55e20c626c3 (by decide +kernel))
    (k 8 17 0x215cd803f874a359288dd4ca838dd70e635db47308d1e948cc8b3cd6472c59de54cf3ab635264a5463d4ba5aa43d1f9277b528d46f6302f86347905a8791d179318f54d5675d1dc78b97c549f0722f4631f4311c3a3566fe183593af0663219e7d62f63c468ad782ee5cb675be66a8f63e182359576aa962cf2232cc5564ef05ab4d5a173b6aa6ac7c35cd81ac2946c94392c8d2a6c7d1dc21d4b12474e0b44a2f62f008e077b43bea54b30c9c388fb32737d57aad960d06cbc7b2d012eac72c46669912e28bdd62f2a264d6ead95bf8baad0b15a67f2c0059d6c3 (by decide +kernel)))
    (s 54 (s 162 (k 7 14 0x2328c2e0d989086545b9910359b27deafdf61550641b81f2b5e8173a731d2b8cf2234756420dc2cd63f008c677235486a1d398dc1288c39a221c106c86b9a3ea8d66b050fd398d46ebf78e5554b41ea447870a0746c3e507460b862fb2e5632af1c4b97f4e4353d93aa4392c1365e3254ae96e1e968d6c04603 (by decide +kernel))
    (s 171 (k 7 11 0x2b3e4c7c398c41568c637b640f31c36ad66a9e2435633c851a9bfec6e37cd1cc3823a2e206c1065961aac188866ff55d3b1457aa6384edfe5831186715480ed7858e6ab709403 (by decide +kernel))
    (s 180 (k 7 12 0x3d57698c94cf61c22e10622074aaa83559388f550f41c9118331ea556c6e3219e74f3c88e97b285b5f87a2d5635a2f935fd9b1f0cd42b51caa64c0e6420c460c1d1b0f5589f3c7b19560be724a67c2932491d59e1639aadd52b7003 (by decide +kernel))
    (s 78 (k 7 12 0x1a6946f0a10a36009f4d96039570214f018326e80787b2cc04546c11b201965151b004d900f4b78a0901b658024077fb04be449058b6e15c2132a00dd76f169965afaba4622b14e94d62404b965950c0120379a8c56a99ac48e42bb2cb00055b00db33054e54c01364035488539540600901ce6d960f2ced61922f0370baac322666f1b2ca860c9ba019f3 (by decide +kernel))
    (s 48 (k 6 11 0x6b50e220e0e1e2f21af582e18b04c68c875b7c829536351d262b430d148bee9a5aa08715ea91e48c63942b2f56eb01ae58ac5288ecd801e8cab (by decide +kernel))
    (s 183 (s 150 (k 5 7 0xb35170a5b65aba512c526317062325200b44603 (by decide +kernel))
    (k 8 14 0x10d20c475079b055e222e8c00c8690623a8d562b055824063dbb5a1c23c0506a55824c00c3f78923a8352ac14064340b8908f0141a9560a030fd829a956a000f6f0373930a7804ba18609b201967b2614703558609b201806e4695f0295882947aac36480c7b739b0ce1760b29b6db1ca5492d3748d3558bf6b86a88319160e1e0bd60b25a57879b27aa98219163db7ce1e0ab7887ac164b4a09be3558bf86a883191601b667d97233e3305dd42d262b0749b1866868c860b00d5464a0323d8ab66c68a9dab44077fbc513e4284270ba76235b19575db (by decide +kernel)))
    (k 7 13 0x72a0aca1cc69971ead9201191fb353fe1ca2346c40b546b35d8c2946aa871103046fa5e1957088c3e8619287752f3a670e95f2d8c12a3ea8f30c3478b4b70623018a9bfe170a5a2a72a6ae95052f03531a8cd4ab6005892cd3cc56605247618311d270e97a283c76006fd51e61868f97008c0643b (by decide +kernel))))))))
    (s 36 (s 162 (k 7 11 0x22230e0b160f8d49d639116009a06e130ea508eb91c2c5342a75f8ec5560a0d851f1d110d9e18d614d59e51b80354acf3e385b1956f9204a45b54b9487a739a1b5aab1e1575ced23b05055c37af95946fe005b640f45ced11438561b2965089b6a37c76506eccc7a3 (by decide +kernel))
    (s 150 (k 6 9 0x64986ced68f9eab456389183add52b75f2cd6d466d3ecd2c14b4188a19aa0c5f38130ce96e3 (by decide +kernel))
    (s 174 (k 7 13 0x1d9a2938939129d18df2617855c2aa2393aab8e36a91af3a3190dc699d3287114322ed44a076b871a33a289603b5e06a200216cb769a9a5a8ed3871ca2f9206c1200ab3ae1746c3 (by decide +kernel))
    (s 42 (s 168 (k 5 8 0x79b49d206e9433e3aac86aa50947ca4300d58e6c1565940f81309eb (by decide +kernel))
    (s 132 (k 4 7 0x1b6f66ab54a9c8006ae94ab7a (by decide +kernel))
    (k 8 12 0xdb4735582a800d5c25ebb52ace6daa06c7355828050d5c25eb00ddaa07e96ab44d546d5c25eba5dea669afac8137a2a467f9afd739d2d5edb689bcd8cd325c6cc6c1193f245d86c95858fe8705705a6db6d6ab0500d5c25ebc52adb68e6ab8520d5da6970b7ae94e8abd5db6d1cd5753508d5d2e1ef5d29d15607b1cd5e0a01ab7aa53a2ac877a5ba4a2d4afc2e6468b48b6da39aac154357697af9581565ced503e39aacd469ab1c956db408f590ef036f1b6583dd36b235a7499064d94804d327240af4c8b65925aecb0584d7be41930590d923830c9c93d08b21db2c1f499064d1e0b4c15288bb7da73 (by decide +kernel))))
    (k 7 11 0x1cfa8732a23dd4c00d96070e0f24221b28cdb2d86a9aca16a319b07b6569ba6419365921a76a608bc1a69f7632a13ea0542d06d919751bd576e7940dbd227cb49c8ab30da739cf1c6995408db264e3070e08d625a2b5e378ad45c2ceb470a758331c2e9c17cf5943fc903655a0eb61973 (by decide +kernel))))))
    (k 7 13 0x273390e74b696f1d79ce48b2ae32e584ee253c7939ab96c0bb51a71458ad52439e6bfea788eb36771d0c1e5d198c870b8316368e4731f962c188e0608d42d45acd8d29f0c2946d94531b151faa6745118d739044b72fce9c418f07390ac072b0b83f0eeacd488f0699561a44675acd139d364736580f46c3 (by decide +kernel))))))))
    (s 159 (s 107 (k 7 13 0xa9311943def667f096fed2870e65999df8f66c333b0e257a35337bff1bf33ae86399beb204d0f7fd5281554731c354a8e39a3a56834632dde148ea5d0c57675b0e26ccda3da847334b7ee340f85d294c8663b1f0d5222a3a8217ad2fec81c5255903be3317ed0a5b981d324341f8d8849dadb51b0561a034188e86c5d2cde03649a9a90296fe4701ee5b54a8cd78f32c2b (by decide +kernel))
    (s 115 (s 73 (k 7 11 0x51abb62bf07b546fd1d623055af13e2e7428703373b3ad864b4eb925cb74a95e29536d635c381f24eaa6e72b41b56bab427290582b9ef168582e0f78b3a7b5c35b46b32f3f7ea87a17dae5a266777b35b4b68beb71be94a11dc8a4ec787b9b0937dfd0d605c2553e80db93749ff43f11a6dc9f02bd3526cb553793529d8f9672e5b3a7d7c3 (by decide +kernel))
    (k 8 12 0x386f843d14af2b16bb26fa4fc31cd0df883d9a49b127c7b48b93e21a310759057a6a9b3db43f2cc7b54694dc688070f40d895a42c9775b5c6ad66fb1aec61b58880451c3364c403f14a43bad556c33aeb6ce56bd7ab4270b67fcb94cec56d0f6b05555bd09a2d0fece2b6cb5adaee6b17fbce842adb1b33bbdaad03d9e46a928d6201f8b99d82ce672dea43ab55ab5e73333a9d8f3f1b8b5d81cd4945fb4f6d9d4639f4a52c643a1d816a36ce29faf8783 (by decide +kernel)))
    (s 103 (k 7 10 0x1a94aa3c944b4db44c7ce4068e86bb6029db307a202c530ae5b474356739d3faf4da2dab756e1d2a8931657b35253bd46254b58fd143faca9f2e3a793e28451d173358f6a5ae15af61853259386dc3b96e66f2e0d46192099c1a9f954b8f878f1cb6b5da5e8e86991d8762c4bb19cd7a84b968ad3274d884fa5a1ddd5cb316b59a4d21cdf93350f6ad875b532e5f62e8683 (by decide +kernel))
    (s 119 (k 7 11 0x3959367c396d91d19b2f0f40958657ba537d80f72bb56f0ee4586d01b8dc6476e4e954bc0c727b6737595299ca4f72cc4ad87eb595a816315a94f5b16ca9519027197acaf2ed0eeb5e8d42f014bb7ebe64e941ce672d5574962e8683 (by decide +kernel))
    (k 8 12 0x2594069d7c965e2e5507aab368b8bd5fad36a0daba5aa1abccd72206582b9edcec605f0c069a5c92735c0a334c9f8bb1801ac96e9feff9ad93ac9747d654c16ccfd8bbe52b0a6074ce9f86a901fc6695a21ac7a56790ae6902e16019297a372ea6d5f707a78382877ebf926c81e1d4b91a0e86d99037f0ae3eb2a9f4cf8d88094a5c8734765a67002d2bfcd723e3cebc1ed9f420e55ed60fe7622ed53d2a4b46bb547c592d8cccef405301cab2b2d970321a6b6a740e143875d0d4f2553d3365f17ea14d06c3 (by decide +kernel))))))
    (s 39 (s 107 (k 8 12 0x1137aff281a57f0dbd4a996b3bd113fd4ebb1d5747f521ad5a1f5227539881b431ca0d68eb61a6d4aacf5366e722399ac4e1283852936ad787e2b136adb20a65d668662c7c386a84bb64c886491243cd60d176a2913f9ebc19dea493629b0a99b69bef2ea3703647f034415323c6439e7100341d0d8bf5f5e24ae92058a697860ab79de05a5a8c178f89af405bc6c6ba44475bc140b32c2b (by decide +kernel))
    (s 115 (s 85 (k 8 13 0x4686d62604f5a0440daed7adb34b60674e9249f3e8f0fd57aa1e25144b4a277ea3a6a5aa8778bc56d07acd3673a62b4dbe9e0e05a0e95cb503495752c96e825fb8d0efa1cb605fd74a1cc9fc24d9d52edb0c47ac6fa3936dd2d03e87ecb54a06d9b8ae725de958895e294b0502a1fc06cd9d325ad98b90936c49889e721b014987a0cf68d7cf69138acd9b674526db1affad6cc44c877a301d2871eaf7aace737bf9c853dac15cb60b448bb54ba2bdff282d0ee8829d8f6009674c466b766b660e637d6cc038bf66b17d9a1de2b40db2877ebdb3b35c5e63a16c2533a63972ce5ccf6ceb33aaceb (by decide +kernel))
    (k 8 12 0x85749a7c755d1d1515ab05a57f0390d6ad07eb63f94952476434f68178d89033ad868abb7d50badaa425f98e81aededa95d690ba1dd8e16d871b63809fae1feac4ec216d58d6d905a1d89eb6a9752ece43d6cfdcd56e7b54b626e341497f5fb51aa5d8dabe1e38991ed3be0745f9cf691e96b575da55c0a2e2b35a1cc590d5c5e699399313eacd468472ad669a381c478d72475553c0621c6a938715a16f9c48de63b85f1ad58f9794466a20b770926f910937db6970ba06db54dfada1f82812936bd72b590d5eea421a75d0d07a3 (by decide +kernel)))
    (s 119 (k 8 12 0xcb43829e4a2fdf43b4591d8534566153a4b674d35ed1229674ec64ae5d5554a9fd6d9c3d14e647614d92e59ea96a0dbace9bc6b1b162305bf4c4035ab1ae26b2692478af1d7118533da57f2a7134432681532bfb160b70f8a8595feab45a39ed7abbdb6a2b10e9d9783b180f26e16e59897dcd1fe87701a1396e2bb9ad9a9549a53d66b493356372ec991d4380700e98e63323c2d0738bc92bdd09e1ebf542e74e86aa9517aed7acd69d37e3530e96f64e9d2d3a11f4b4e8e4d6bb1f92803af0381b2383b9cd15b8791c1ce2f7278b4f987818203a1b1683 (by decide +kernel))
    (s 103 (k 8 14 0x356d740a546f1b8699fbc6b4ec5a9a5b4b62b34bd77b959a0fbd16ed29c0ed91ac29e0c0b350ae74e5fa501ac582d52b3e0d46b580dfaa9a6c0af5b7ebd1ea4aff5b593e7e0feb050a6c5ca4eb01bf4a9fd4b17c955bb7853c1ca4af1d6a3adac580e9e37459e5052d8bcabb1f3b5140639d26cc4d03fa2fd514fb243368cd8bc7dfd7ab0b6353cb6d9d4fa25677bb3c8a4af655ceba1dcf46a4712d6cd915381e1c06a29be23a280f8b1c88d34f9715fd7a365bc79d6c3 (by decide +kernel))
    (s 109 (k 7 11 0x168502996ab70afc55580dc3a640b8acf78d35b26879c06d1e2b42f464b42807eab105215ead9e03e2dabdc91f1315b6745274fd5fb617b6cebf68bd68af60a99d017b29aa57bb055ad4669ea238a4af4d723e3ceb555c9d3674efb2f8bf50a683 (by decide +kernel))
    (k 8 16 0x1aae5fbbf1fbec7b238535bbd014f064b7415e4ce8e2cef01bc5c90a41c387b12a6a0d8ac1507a36ac0be1929def937fdaa90ebe0d4bb3d5f55987fbe86e1fef6da74261de795eeb354990ebbcf275e8e8690ec1d8d4b8cd961d48756725faca9e8dadb25925c92b0a6037cd2b139355cf0185314d6d0ee47f91be0d8637ebc1e8e0f4b4eb4e0391a1405a7d9291d4bc0d5261e060039c295ed8b02d074305721bff8e0340f6af9207a100c6b (by decide +kernel)))))))
    (s 171 (s 107 (s 77 (k 7 11 0x92a016d4428c135534d9d3d6b625ad60d176905b23aa801d609bffe813ac676b35b3b0a49bc675af399a7791cab82047523b0151b89aa7ad1bffe93241b31d735fed2aee4c5a991055eb369581f78c431bef9cef5200d0743 (by decide +kernel))
    (k 8 17 0x735bf851252c6fac34d991740c23c1e99cdf14e05a6fab76b5da4724dc89b0d7a5481346689be23ed5b9acd1195763b489e4348f1be13ec60226a5fe2b74ce05ae422ea1d519d8c72c42ddc0de1b4ff1fd9b312b5887b33f1fdfed3662587324e8efc6fa234a8df643b44b37328dadc22c2d9646989ec16d6eee695286a637d248656b6404f68cc53d46cd6b3aeaba3ae5d2bb7c695fb4469975a1e34aa8ee1070477bb8c89fa954ca35aceb757a5da27f8d532e409c6786a951fc675a0d87d9f5110e164354b6694c5e23519902f1b3bc9349624d7d48266f96d5a66a8a8b35f98ef6df0288cc63bd2382a8ed48e65ad763e1ca6d2c5de80b74e928f132c2b (by decide +kernel)))
    (s 115 (s 79 (k 7 11 0x2d35a37b66997e7e1be77e6e98bcd3e3d1886ce927c669d1a0e86690efd9666435b3b358280c0b8bc920226f84a6bb6c62356bf15d5a06c86b2b669acd23984f1be91731dc4dd9b75a53b1a8d62f14033a637dea6ceb1766755e0c76a2d4270d5a76384bf543fa8a98648ea4d36d8e56e2b5af0e68f1fa04b5f16c93a0640b903fd0eec4c86e8e06c3 (by decide +kernel))
    (s 65 (k 6 8 0xad61ebe286873492598aaa481e0ec627a28ff6b695ec069b3c190db3f8a1b2d62e3580c86ad21e8bd6f4d62635d2f0dab (by decide +kernel))
    (k 8 14 0x12d26c788e58e140180d11e8db263f6c801bf80534561b56ea39d3a1fd403e5c4ced615fbe1b56a4e944f39e39646b6acc7e6b6726df47604e03d46f6ac29d4d1ce8d001e26a1356c3c5af1bf06ad86a1bcc77abc781da986acdd416ff71ec691c6b6aeb6a10c6f575374f62060352785c2d0a0915e01a08976fd2e2577c9b7e2b2bdaad62ef96cd91ec070a83c38e59241934447b526290a60711b8731f850466fb462b6c7aa412c0698e1211e1e161688c6b07876354f4d37c85812161a8d85a24d070dab3a65943c470b3d243bda5e8e9635da2b606c5c07830cba7c40d4b8500e234743 (by decide +kernel))))
    (s 119 (s 101 (k 5 6 0xad03fd61c06b2817d6c5ce42b82c12ffadab (by decide +kernel))
    (s 109 (k 6 10 0x8c95fd0f01bc40721aa54714f97f5e0eb38721bb37029777bacaac900c877ab40ef199b88fefbda542bf885ae2ceb7cf5e39fdb4bb78ce4ccef687752a3a920683 (by decide +kernel))
    (k 8 12 0x1c978c0368b63fd48f7275f63d666f36c71d3c54e8cf2f060dd2159c721c33cef59b670e21755d10246fa85d1ecec5825c68208572e763b3a78b170db758a40fa1fad36db678158eceb64a930db254343bfdedb6c7e3a1e0c066343bdcd8c80ccbb9a3901b33bdb670ef035db0a5de15699d385aac599179248f0263340f663d61cc7285e4abbaa98f9c0e86ab1b60e446cd56df75ba368dfe148f763b9aa5a93c1dbf68f87d5a8cfd596d8dc01cebbf437262b632228603b1ea92bbb4381b1683 (by decide +kernel))))
    (s 103 (k 8 13 0x273b79e52b3a4cd9c77a1c03e9d36d1317f58a4df11edf52e6cdd0c978fa221b479168bb7fde14a3dc9ca68b4e68ba65f8be1f274fc962f02002c8723d48f3690ffced333e9b23fe48a4eb2a7e37ef3bec16edc694ec1f0cd753cbf5e8d8806ea7ebc1817aad48792e17b7ae596e0ce9eab115fe5d17a93ce0dae66e0623ad6bbded1fa762fbc14df00b1d0d47095745c1f7816d90a60701bf7e9da86b85d3e003fef40a5ea9d28dc1f27afc3c8d7227beb4f65f16c3 (by decide +kernel))
    (s 127 (k 7 11 0x9b7071e144bf7ba48f65c5b0f523bfa24db45f5852d42987193a12d89b87ede95a30a635b572a74194ae3932f65b1f8b148dfcaf56fd56a512b66d59cce3cbe6974563b5fb7a30a78a17aacde09a3a17a3d50cc550f07aac0ebfac060b0aa7ead7a0f28bbe109c0e8683 (by decide +kernel))
    (k 8 14 0x4243fb3c728a95f0d4a72c92ccf3a8e864a77d6d52efdc5691fc155363bb37d98d7231aa5ceacf7bdadfe9febbac06493ce023e06c16bfe79807795310e8fffef5260e46b3456c5e0432e4c0f062b7afd1b9683a3b26841d76dac0f9277d0d06c352c569df3b507a358988794ad132494e5d2a8c074374516b98ceabc6c32a301b0c29b6486aa90cec9406cb4f8dfeb354b0035aedd542e326fa3247bd3d97591c85ec73f592d52fabdd9aad7195a5ee3924dfad2ec7381bb2f7249b0348cebb505e182fd1de155340765faf1e46d5b0f8b (by decide +kernel)))))))
    (s 183 (s 27 (s 95 (k 8 14 0xd53ac0079e4ef91aa5f051c680b3cd244e045b6057ecd35ff02c3ddab240b5e78312ec649a1aa5dca8e05c6576d578912ad3fc86a9702f0f629bab25e7833db873a6189683acdab17473cd1d4b0271b2d63929288d80974b4959b896c2d549633cb8e8654f971c549e0c2b55aa36951475912d87c5f2472943acd277ba9d55743d5aa1af194c1ea778b307995296d57d75962edb7c60c5675e0c1667e43a26e0eab86a53c68d8663 (by decide +kernel))
    (s 109 (k 7 10 0x1fb7e8df09c296695e14f9eccb4966feb13e0dd7efac89f5915e953a1b8cb23b877aa7c4d81fd639ea71fad56633acd42b8f126add6afacb56eb5991ae7c735c2487072af02729b4877aa12f06994dabb6ab12cc1d683 (by decide +kernel))
    (s 74 (k 6 10 0x796cd1ec788fd669cef991c058a6d5fb7459894b9d6681734630760b7888f456b600b30bcf86b344ec40a205d8da86b (by decide +kernel))
    (s 116 (k 7 11 0x2edfae4817593accf4a671ad542ba2d02cef6aa58a31f0ed68f314bf9fad8b0629a531f244b0783be49d61e07a9b1135969d7d456ea598e8e9e0c837c9c38298b1a33a51dc244bf58731182dabcef59a0415aab17a9b1346386e3 (by decide +kernel))
    (s 53 (k 6 12 0x12d833b8d8cd548ef0e4a633c89f4341c2e31dea3f5d24e9876212c4689ed13ccf63707b44fc3b108e060a2d5e095db4fbc1a0c4f75106322d3235898dc0ef7e84643 (by decide +kernel))
    (s 60 (k 8 13 0x1550f3902e18d32d0dc89623fdaab35d138c971b19d18cf227dae1cc6a91ac369df75a4e30bd9e5cf47447223c1e2359298e1e0ee73c7710b8a192a1c4b25b074635e78d9c6f24f2816630cf5f4a0588e103d978b30e340fa0630778985e7c32498e392d5268d5a3bca9d0dc64315a540496cf9dee311432482da2a3b8c4b24da8821d118c8b2db4384ffaa53accf8d9c6bb5d39cdf065f13e048b378362118355473bc29c703 (by decide +kernel))
    (s 32 (k 8 14 0x25227e4e1c68c6e0e6c5687ede3a50ce4eb3a614cf227d531b81a42609845c6fcd550f6a80c634e02f7d9a273e27463256243896bcf956bfcb3582804fc1bae1f418f0774a800fa03419e00423e481e6f841d18c92638e14936aa86e371a07f1c6b1e3995ad0dc7c903ce8c6bcf1c399c695429c617b59a0798e38383c4c0d62b6aad5c743c1d90cf689ff43dda07599f1b38d76a14e3b54746c50b7e8e9cb2ed31ca6e3ae5b88c625e0c4703 (by decide +kernel))
    (k 7 12 0x256276f6a14c44ce12c4256211e38731633a608260eb3ca0e2be59c88cc68d550f6b8731d28d6e02f69b4568e34b5be59af54c608ad02e56967e68ebbb04bc1e0ee9502acd5138f13a3192b121c4b5e66a80f6f1c6ac7cae02bb4a07d11074c18af066b6735fac11af46433da27fd529d667a51ad1d3b1724ce8897831182d3bc29c703 (by decide +kernel)))))))))
    (s 15 (s 90 (k 7 13 0x4b4a9921e28ce868787172ffd73b4d21cd03e743af0e631c8e7c4f16fcefa3926e82ba8ec5f74d9d2d5506c5b8f54148be367467025227873c188d73629698e9688c6b458a8f35a8752e88bff540f3c9532bd9d743046b0a01a2a1c2818bce983440e23478897de8366d1fce21c7ea27b27cf03319d6c3 (by decide +kernel))
    (s 72 (s 95 (k 6 11 0x1aa343bdfad3cd7c9ac896b922e95ffeb46c342d96bf28eebf7b81c98d030ceb0456d6c62ae59074362d54401327d681683309b6a77168b746df2bfb0e950293a53075e0f142b (by decide +kernel))
    (s 109 (k 5 7 0x4bca14d58ac0339d70b78f2512ecab3433083 (by decide +kernel))
    (s 74 (k 3 4 0x295fbfc71a (by decide +kernel))
    (s 53 (k 4 7 0xa9a27d29d6671a1ded4dc3d9c4b44eb11b8 (by decide +kernel))
    (s 60 (k 8 17 0x8e335e949cc9941225b93f6e569978ba3e709f005f6b1e12384dd6e5b9cc2e28645e3c79488cc1ab8c8709f1e469a1365a8d960f6532665740f8f728f0fd20599222d888e34e6ca234736cb59b02424d36e4c7699053a44332f0d9b54d8d00911caf8d53a2c024472be3c6dd282447e1c9cad32f0d9b3e7cb4a235541aab8dfb6089382531973250a25c3ec64a15c2820dcb74bb7530347971af3753088d6e02f7cae2d44703 (by decide +kernel))
    (k 7 10 0x2288d6e31e398478ee3250a1d08f56cee04fa4a2588c54eb8192d94512e16a320dc24a7585e8d488c73a9445060e1c4bb1c3c730e0544643b513ed62ba54a6a3d1a4a25d9e94cee0eb81913 (by decide +kernel)))))))
    (s 108 (s 95 (k 4 4 0x7671428eb84bde8c5783 (by decide +kernel))
    (s 109 (k 5 7 0xb4ef2bff17d767a99787d91dfd5216838768169d663 (by decide +kernel))
    (s 53 (k 4 5 0xe511c9149d78731aa9dec414e3 (by decide +kernel))
    (k 8 18 0x4a8d38459bed6ab1ce1e2b14bb0544aaba5c2a5d92af30274a35a3ac9378456ab9aed704572a878a40c2b5581335bf5a3218a6a8ef4746a3d581913ec9cd02639d1d64ef861355b5689ac93aa8702dc01321a36725f2e1335a8f560641bfcf832fcf832fcf832c6dfe7c19696c7b6f990644cc76f8323e7f91a017dac6478b7372dca4c75191a8d59c0b05bc70a7190dd6b2e7a1ce4c645e229e1dae9ee351aa8d0831d7aaa1c40d016654a0798e1ecd3be6b8ee3a5d9e6821f93d587318d380bde224344a63956271af3151103466793c88c52fd8534afdba5df0c68ab (by decide +kernel)))))
    (s 126 (k 7 11 0x10a478abda81e25f5daea9d601185325039ab57c5be69771c6b88115a7403a1c28976304944b55219170448f207d0d19ba8a6860375e0c341c67c1df628f0ecd126ee7c9a3ad860b45c3ecb97cc82b068f5a2c80a1b16e3 (by decide +kernel))
    (s 54 (s 153 (k 6 9 0x15c44ac789022ec106234aa03011c8d0bca70beb0f94ab0e3574a8b343fb3c9551ecefcd16c68e5263062b5851d0603 (by decide +kernel))
    (k 8 15 0x1543b1eb32a0e0e2b050266b7eb4644c165ecc1fa5a8d73a9d190d73a18641ba56ad51dc24c0461cf5589f262c6559e50ebb62f62c1f9fb26741a3e515b43b1a2d270695bab01180eb24b15f274702b20c5604e4e8d17017b155e70089aa78084747aa44c2f28e1d0b9d041b842f6c3a56a7020399e797858cab4540bb62f62c1f9d141a3e5a16304a15270695d2d13c55862301deec55950ec3ac92c574ad5b152d1fcb4641b35b3d50315d2c5013e4e8c89bab55871aa3b849808c39f2d2c570f12c465a284655c276fc5cbf27ed4568fd2a8961358685aa9821bab1e55a2eb01b93 (by decide +kernel)))
    (s 153 (k 8 16 0x8cd1150708f46074aa344ef6a6196dc140400e13099192bd7293081c78f14008d1b1a73149deb587c2646f42a63c7496a11a2256372719c3dea52e1078c436448c58d998a8705579c05c9d30d12ec063900d5688a83847c0a551f65c8c30db6a1637580e73709249d73912bfde5e264b4e15278a95c2eaa0e868e9ee3727aa20122e481b185d2a56f41b6caea2bc6ccc99a24131034486880cd4428c9405a98d865cdd50e089153351ae2f136b4701d138d570f631701d663aeda6429c5b912c3277d031daa0719f3 (by decide +kernel))
    (k 8 15 0x10984ead70b91ae5eb8565a835531ba5c7e30da79d2c68c08c5448c58c11a93f28851d094a061c2b01a12d54c649054662b2c543719337c8959dd5070a27953acce7d494a54959a88f2f8b24a805a77b150dc78acac7c075d07063aeda2a2c0dd4c756d9acfb0e1a30d0ccb05ba8ce96e33e76a9587c2756b85c8d7201ebc57063c64b8f0c6ac688d08c7277bac2e9ec616ca6475ce6dd7cb8549b289256a971c664088747432674b8b404f41aa89153c51a13c151f17ea0b686e3d5c9bb5d0704a0b7467598ebb76be56a67daf1549baa570ba711438786938cf9b93 (by decide +kernel))))))))
    (s 90 (k 7 15 0x510dba44c40ce33ae06850ef01d97542d12029fe27850eb41d57474682011a3d53ab3d1ee6ba80e8e8354c2b5c2d115e9c89ecefa1b8d8bb9a99a18bf501d18f55cbe63548378a3311e0c93a7b9c2bc706952d11ae558e58c6358e686101c469c281c1f650907c95da27a0f56b640754e31de89f45f073319d6c3 (by decide +kernel))
    (s 126 (k 7 11 0x19689c944f60032afcb45a272c5ca9d614ea69bff4e29c3e2e8c066ad5f176b880c94940bb553d16bb70ec3119282c47414c94a9897f5f2f2ea91cb2e5f0c0bb50388a19281c4bb1fa89fb6b97f0aa84b05acb12334c890737501d0cd58683a9b73ad5aaab84a986da024eb3c75382daaa190e5585ad0c0603559579df6abde6888c5d16e3 (by decide +kernel))
    (s 108 (s 95 (k 5 10 0x11402296a1e2f03ec84fa221b178fe3bcc783b52399c5282cb1c896c3 (by decide +kernel))
    (s 109 (k 5 6 0x2513ca4c356ab548ce75f659bb2f0c7faeaa4758ff4ced5a1683 (by decide +kernel))
    (s 74 (k 5 6 0x156c311e44608d68d2a53ec9d4560a77ad7c3 (by decide +kernel))
    (s 53 (k 5 10 0x1eadc72e4587c4954ba1a1e944f3ac398c6a7214c4e3 (by decide +kernel))
    (s 60 (k 8 14 0x3cb9c40d4e4efe1852a48be65bc1f36532251a12cc2245a2430606caa32e6aac4e710354bc30a39be435f54916ed265bf07cc93ca2598448b44862a2206caa32e60987011d23f8fe41c2602f608d70c1d9aaf32513c0dcb62bb7cf8d2f254f9783e619f3da70b7679396c937d9f2258ad948373337d9f2d4c5781ba48e766b2e72b74ff28a3e661be4e1ec52813870f024d708862d9457cb15d2d5314e4d124d1645b2e15a74b8a219d655b (by decide +kernel))
    (k 7 12 0xa8d72a09cf1ceb75abe96f88af07c9b035a3a5c0888d1f240fe398106ae33ac860e1ec0a78ee0eb5192928d58e0644c9357da933d1aad404f54a1a85684193321d28881a36754b13f265c29ad4641b (by decide +kernel)))))))
    (s 144 (s 54 (k 7 10 0xe57543b0c7327538a5a91d190d720ca0c320dd2b11378a844faad141c911e8c89d2d270f519884f41c2d5873adb676ae3a235acd8a1195709a5b27ed4560c34330190630d0b55c53190f924a258544d61dd603 (by decide +kernel))
    (s 36 (k 8 16 0x7565319df5784d90fc85d98131cd80e62e16d59ad9fc082acb205deb54ae58b41cd0268cf5708836ea870e7aa0365abc1c26ae13a354bd62dbb5abd16aed3a4f582734c7a3bfdd2408444586097201bf3656ad0ca04d09dab13e4c60ee18d0845019575db454090650a860b74659250a467cfb357a2b56b350f9af2d19cd39a41b85db87339ba089813a5c3debb4dd21156e5b (by decide +kernel))
    (k 8 12 0x10dadaa5785dae148d1e395f63b4b1fc6793a8be95ab11d2e1e048a7ac1612765c5e9c928c5755074305031eb93a618d096b954fa158d5607598c99b644ace6344f41baa8e2d5580915304a832f5c3c450dc7695cb1d0bc163117e8feafd9d663aed8347b005a14a19244bacede7540c60b75a4e33e6aa272afa9c389fc5827414dd6c70b87b8f540e6fb96c6d44ac0eb31b13 (by decide +kernel))))
    (s 153 (s 54 (k 6 9 0x881e2567c4490739c3c50a4836542321a6ba02f071466a55b06ac151693834ae1c1e325b1e288f92c34603 (by decide +kernel))
    (s 45 (k 8 14 0x4668838548c0c1b0d4a344ef6a61c25032136dbac070e125ecb646b97ae5261038f18a49bf84f423444ac69ce18ce16296a11966c6b92af190d0054f5b33456877baf978aa4f152b350a11e43d0db26a65b8e721c2a4606b910a3ecb91861c250321237580e7360a20122e964bc284d84ac13a4f5b26ea2bc6ccc99ba91e09881b29821a20325e02146eb6a63619737543822454d95409717895501d138c7fa87156aec10d19b4000bec7f1d663aeda6429c4aa993acc78bd7896093bd03662b074b719f3 (by decide +kernel))
    (s 150 (k 5 8 0x130474606889116b92522f95046a347030d06a062cdd68d4da18921603 (by decide +kernel))
    (s 174 (k 7 12 0x4672608990683dadb491321d64ab2530a32561fa48bbb116e819b900d139ba083689138390d2210eb255d67028ed4ce0a0c1b0df387daa17b9bac0601b855007f0716dfa532d93b58664213c5a4434dd5a33 (by decide +kernel))
    (k 8 11 0x376b520f84bd4832781db6c079921169c64c88b3cc2b06ae94ab7a6da77b122b5654f49ccf3096ac7255bd006d99a24181a2435c8851cadb5c1b0db2256a6301a2454c40ed4ce435c8851dae1d86ea61c80601b153107448b44860901b0d4a8d199734483034486a126e8c003b5b07b5a43ec9564aa32ccd2100f1b68906060a02182a8c26ed3900f33779deadc8930dad4d45e74481b6e9a9f5282e70be9818264117b921a8ccda3304c41e3245ee50886a04691eec55066e4034e6e5b (by decide +kernel))))))
    (s 54 (k 7 10 0x88dee17215817283618387eca9d668108763c541913d5651dba5a8f53a72184d21e18641b35b677541f2b1dab0e66ba1891b19571b4c2359b7a21f197272d25a4da9daa07bd33043849268765a2add29192c45d603 (by decide +kernel))
    (k 8 13 0x438497dada95ee46f94a90f5c298b4cd20dc78cf3842926dbd08f17025ca63b1823527e510a3a12940c33cb01a12eb339f3ab5a198c154e642fdf3883be8661c64ce97144f41b2d54e7dc6a57e4a4e2c153896e7830ca9e2d54e7dc6e339b5a1d740c7037d6876a92a6e3aeda28a244ed241b81aa6c876c8d466a5592b95a98d86334e9f26324832cb4633c5dd6036268a8b12140d9448c7576a2386ea621a19962b6d68f4fba1c54719f3 (by decide +kernel))))))))))
    (s 27 (s 195 (s 120 (s 90 (s 174 (k 5 9 0x2183e3a733b8219522a395acd0c0713446256b46c3 (by decide +kernel))
    (s 180 (k 7 16 0xc94cad616f40ad1165b7154b2531c960920958a4cbd910f1ce414050c2869822415ac2d46a110853e69a4bc9a95e4d51e314dd3d60db84bd78054ad06c9689166dbac9dec454d489924af1a36daf5926c0f6637af803b4c8400b45c6a932cc369974d8c16e92bb55ad1f18280602321da2dd01caa028755a61b13 (by decide +kernel))
    (k 7 13 0x25bf952d692916a91892d122c76fa5a925faa13753045e66d5208d62b01a9aa4cbf55618ff2a5a656a152bc511f86669904a5622d56b74d910f1e66c876aa072a4606a951b06cc04501b0666c4e183f4d33b821f2957ca61472b4007eac3c6da24af9501b2408c40c5486a226e86197344aa56800e9402081a2e928f5710608e15ad8739b (by decide +kernel))))
    (s 54 (s 153 (k 5 7 0x75b3a0862f32d8b8311b64815306ae123350b84870ed679c5d1dd603 (by decide +kernel))
    (s 180 (k 7 13 0x14ae1d5070774a2bd3222182a8d721dcaf6861d2956992204a568a94960315410774a2bd32221aa546cb439a1874a558252f22464b0181ee103daa944b6c95071808d93751942c0643b14c3a3c56ad158b452acc374ae20ea0a9822d93a6eb01b13 (by decide +kernel))
    (s 78 (k 6 10 0x2c82a3603b6efb201964151b00480f1b6092a80a18113332c82a361e98232bbc0739b2c82a361ab7780ebb6d9600942019f3 (by decide +kernel))
    (s 33 (k 7 13 0x1081ed44a25c3b7887c1f07611b26e826a1603840f6a2512c15808c128403ccddcf476b531cad1962b4c6a5a5b047b951080a45b33840f526a2512c52475054c046c9ba4201d76d1860654a94251c2c30480e7362aa7d2896aae0460942019f3 (by decide +kernel))
    (k 8 13 0x218382432aa56a51ea8861c654a4888070c1c8699dc10e94428c1d0c3eca100cf360abaedc3072a0480d53b4a307430e736996aa512e97c2500f73c369c08cf982d5ae346a42a1344488bc4a2d82de68d1a925c2a13753045e36c96ba687654655a426889117a5b45a3dd4854423cd1a496ea608b6674a820e0901aa5468ac3452ae7364b17bab16098d1e2b568a55d76d334a25b65808c13640305ab3e661b (by decide +kernel))))))
    (k 8 13 0x22478377da98c86eb03c5bd9acdd0eb39288d46cba2d7008d860a59bac328580d123c55040d12182a32ce8756ad860bd9baf150b01973044aceea833560d5fa902ad5619d60a8972bad08064cf15af2cb03ac1581df41c08db6926eb5542c067cd10e154a70e2751a308164380192079bad550b01b96cb30054428dd4ef6a61fe76b0896eb11abb6b36a10b01b13 (by decide +kernel))))
    (s 192 (s 108 (s 162 (k 6 11 0x65a3c382aea832511be688c0739cb91820dc0df2bdf8e55f0d43db7f868f2bf664b1af9d1a509321baf80cd0ed460a0313902318301a2638cba34049a3e345078896c3 (by decide +kernel))
    (s 156 (k 5 9 0xd4afa54007890881866e35660cbd351e266b05a98d878b77da24d9603 (by decide +kernel))
    (s 180 (k 7 10 0x44c3036551f64c30ff2dc0196d1a16d82de844ab4a6332643c4bd08e0c24e2486458cdc5b2d68c4166dba570220ea92ad95469b4c30ff2dc24832cb01b1319a64910adccb68ad7a78922f1264c86e5b (by decide +kernel))
    (k 8 14 0x8904c40d121b2a8d161dcf48e032c826206caa3351a551190ed62f866b30c3fcb7112180c99c207890a4c6011b648306ac1768066db060ea92ad9769464a6186880d898cd52e3356854d954e84fd5481691d82b3326cac04f0531916891f8a22381a2436480d436448c30cb9a247c22206caa305c1dec4148d04190ed48f6b359861be62f848603266498283ae414190d26b5f61460f02ae110d4c325239276bb2019b6d1b3b8110754956cbb4a34da6187f9da11b6580d89a2695c088186d120ad7a64305da5186612180dcb763b (by decide +kernel)))))
    (s 153 (k 7 10 0x7289e1c352ac545681f87318940e173ca6f53d7918274632180d2bfe1c4e0897d60a9010958e7227e0d5a8c944f2b83eb40d4aa242a633ad878aa712b1b59d035e274c31ce0cc60b42860efbdbb559b7039ba7ae8603 (by decide +kernel))
    (s 162 (k 7 13 0x14b6862449478d0f1b248510307f1ab3bee89e8f22c92c9a1fd4e03c0602596dfc8920a9db255998c3241465ce113e724a6311c1e76b7086391251ca486896c391e292db6dd0e8da079cfe23ccf95fba5a2b431278a09a3deda9d80c4b4af144f8a87cd00f146a53c36ad558b15a3a8de19d66a89e40743b19ab00ad4b (by decide +kernel))
    (s 180 (s 72 (k 8 13 0x2b587bd7834a8212341b6495c649243c609955a8afc192467cfd70f227a050678db20af4d092365b2acc95d76e9244096c90fc78b67a570877e18afc48cdb6590480e028654a21b96c9ba47e13d7864a56d9604247494a758a3248c15ebd661e78cf9ba91f84f4137c6536c92b753ee644248ebb739123223f09e906a5629c4d2391b59f7a78cdb643bc4a5190cd066d96081b14b3765b13 (by decide +kernel))
    (s 54 (k 8 14 0x132b4995ac2c96a92d3d6eab7917434896abbaf4b4e159f8c944ee09508068ad582802ab1a570f2d42626e18af1fb85bc723056b0f4cbd739f5219160b97dc95586e2944b4af57b36741431562dd70614434af03a361f8f96a1210ede2a88af0bb8fbc72303dd2614461e2b14a0d1e2b56eae18b6495661b7553d1223c4926e84b4adc68948f150eb5a22a0434c16d77c769f08979d66f17a7e321dd2b81107054654b961a2a652acbba01b13 (by decide +kernel))
    (s 78 (k 5 9 0x69508f9c4986a7824aa0304af15448c76b05ae72a9ba12c8b (by decide +kernel))
    (k 8 13 0x149f0a7915ab8a0b5aaa244b724aed6e3e954247097a55f1a9e2ab5ba916f36848c16912575db44925eb1532f1baa575965a75c8cf98e48817af0a5b656b04904acb691e048dcb649f3a5564ea46893510a5ad0252ba583c8dcb6391ca960a45da56bbfe9525709891d76d12f4995af1baa57593a91a26932be352d69e6d0918b76ff152575db060e094201da48654a1cb60dba4f8048b05ea57c6a5ba91fe16b84f9117c975c76b35fec928dcd30b6c285495c3c56a63c429c8c9981ed9265c829eb40a45baa56aa75234492682244b4ad1e2918a9d2d7e9afc3c52ebb661b (by decide +kernel)))))
    (k 7 12 0x22412f5e25478d92eaa39182817b24ac66de7e3264d4f16cb1236db25197364977224a0382d052ef3a345a11c375404b21d9651a0036581b2586a1898e52a41241895644ced69120f190195466430ca6d928cdb6ca24326da0cd2aca93e12b16467ccd254c901b2b0d92a336d90ecb2994a01ba9881fad9ec365acd64a3626897530034606c951c8dafc4b6a76c32e739b (by decide +kernel))))))
    (s 138 (s 153 (k 6 8 0xe513c8f1541c9c388e07caca2325139d18c8699126aa5d5f3b160c46a345ca1c1b0c92a049144ac6e1fc680c603 (by decide +kernel))
    (s 162 (k 6 10 0x59381e080a2dc02052072a36183873a2cd8e9529a8d1278a4b54983f1a0319e486c1d151bcd9a62ee403c19e700d60b49439a930c4b (by decide +kernel))
    (s 72 (k 8 13 0xe57522f942ac6d509f8301e31b5586344c7ff4242381ea5ca41821b2f025a6379a4046a36cc8e498c4987ea27a231a65004b6ce95d38f9783ae0cc6198db0370c33e7ea47e36460060a081be641821b24d32281bd542d4689a9cfc2a61a2695c202511c0c54c10f172fb9091801a0d45037aa85a8d1221f854c3c6d9259225ba5a964634551ad6ebb68904e1c4f3003c44f75c3d4fcc7036575da9081b9cad496eb65a8e1a9f882285684829953f18739b (by decide +kernel))
    (k 7 13 0x44c013d1300c6eac364a8f172324dab44780816ac312f1547abaa758331d8ec3691e0203013d464ddbce9c18cf9be4cbd48f010180968b4336598d15475db653047753c88e06ea608b35304a2351b6d0c90cb36580d9541834896c39c98d3280259a5868bc0c6e0f9a24181b6d24d96030ca32351a2f56d30e736d9b (by decide +kernel)))))
    (s 174 (s 144 (k 8 14 0x1533d32b587c962a447fbfc95d0c738bd31ced72992d46098e416b098eb1ad68aa732f198c86a90edba11aad8d684b044866e1ece800bb1aac31c8c54cfc4a96b614ba1827d5cb04996258cdda92518e48bf2804a4ba5c53ad4b2549a842ab1ad663c44ace089153057241d8d562918e478db05b4aa5d1c72f41ced6395a92d460c5e8294e96b0532f198c12978775225b18e6e846bb5c2d62582d75b1ba8120ed6bffcaaccc72303d8a99e199cc96a3c647895312b4a5d0e520ab314f852cc69b6b7f438a6d28d3a7d9504b21de2256785122a6eaa38b54811c7ab80eb54d20583bfdd2bf32a31b13 (by decide +kernel))
    (s 90 (k 7 11 0x1ea2798f513c39953ae1dc1289feb153025637562a0947532d070315a38a8872dea8d3a40fc198c8679a3d11ac2bb277d0d52699adfb160b6aba180d540feba7b8f57018d4609102d9f1c970ac9119d052978ed2d6c3 (by decide +kernel))
    (s 162 (k 7 12 0x36493e34713b4a3608f8d59ba9173970f9b3b8a5a8302c72a7e2d52d46e0960d4fc79c7e23c5e65b6bf739522b331c96ea220e894d7a6dc218224614608930e462b08178972e2e722412ca895d2f1d140ed58a75b285715b8dc680935502e232694d56d58615e3125562d4b (by decide +kernel))
    (s 72 (s 180 (k 8 16 0x42a860cdd323df870aa180160b42acf03b513d871830715a5a23218a5478d00191edd2074c8be0a2a40d42131523a2a360fcc92e7304729aa37480c96c0eff74a74c45582adc72078958dd506d980c04e0048a9ba8d0b74a9864a23e2d52aaa59938d945ff79f04699936582d663c6dc2aab4e3a7fc3eabceef016a34c8296b8b95e3ec3830a58a880284c6acf147343b234b09195321d965d4568660074a0194470349a54c36551b13 (by decide +kernel))
    (s 189 (k 8 15 0x5ab55a95ec1d08334be7c919871400b18247806b7dd11a8f1a00323dc2830374c851a136cb07e789db8c4b6b375faff7cbebc3622af14ab89c96951c70a238b1cd9dc2002c86d8e511ad0960b81a618a15a960d893d26dfe91d2a9789525acc78db048f0054428c73a33806eb075501a2c851a1365826542ed468945abac56f072218b6d15530ac9ae0894eb0b29abceff6b97e6eaa0ab21da257d2c0f113e81801b6d8a14ad04885a8c12fc2a61b13 (by decide +kernel))
    (k 7 11 0x4e79274c0a989f14ab8055b1a9639b3a002e16cea932418966a24206815c8b6ca987c5825abe93ad052e568196e31ce27562b402525dff78f561a5857ee474b8a75a960aa182d663 (by decide +kernel))))
    (k 8 14 0x397801e256721a04834ce6f51389b5aa7db8f171aa5b2ad5ad852ebf663874ed4150a2ffbfca4c1c24d385b8511a8b1f178b8b23ba1b432ca860b59537530cacb59b22049911384837034cd9ccea5d2a1a1b821a2559a880571a8c9429a99568420d8679a3a9e44c95521c96c9ba4ac069933826112270906e070e2a463704344643a5339566ad7853a99ec6a3250a6a1cad0841b0c1acd092c88f34752cb6dde9580ef766db (by decide +kernel))))))
    (s 156 (s 95 (k 7 13 0x63884da1a06ccbce40b6b851f1b73bce89f1589f842e7267affd3e0a5d6aaab63c5b36abe32513c475bb756ee1422c3207a855026e68b333cad7fc5d59725a2b778bdd5bb9d7c928f8f1b8ea65dd6eb65a57296a3a0a32e8d7ed1d38511e126db50ac929a2c0a3eab530c2bc76b4762d4b (by decide +kernel))
    (k 8 14 0x5e770f7cc5693d6948f8e941c4c7834123074e0b862dd5d4c6ea6047830aa503c52a5d2e011f0c89cad28d649eac3b109e837088ee1dbf58908c399ab97c4b978393c78ebccab068f0548c7399db23439e0c684b22e95001e2a4ac48312d1bdf92deefaea740dc38962381e27467c44a94c635a2b42403f8629e3d28ce82a59af4b71e25168ba53a31ea626c1645f65c2fd50b72de3062351fed13fe7c0909f06158d948126ad55ce99319d60f0d12d06c3 (by decide +kernel)))
    (s 150 (s 153 (k 4 8 0x228443e330347ab8532c1e1aa6e9b8e3 (by decide +kernel))
    (s 90 (k 5 8 0x8904bd724ea95b6df1824524097afc3ab925607b448325825eb4af043b (by decide +kernel))
    (k 8 12 0x16aebe5a90d29582da194d719a9deebe5c2a0a19260256994a5a7181ecd3b961a80480d89d264bc250e6468a9f8a258a4460a0321d9d344e0d4a3d7248a95c81532f1baf9f8a95c202870b8c0f68a9e888c140679b02590ecdb7ea44a97ae4bc2543474a91a25b325aa5ebf16aa486872305909581ec54c29eaa034446835b9242590ef720450c4dc9d2488144f25b64cbc62b6848e369d59256091e0bd7a93aa125927c76b42471b6c92b03da343f5593e41938c8935531e35560342590ec8695281c8930c120362745b (by decide +kernel))))
    (s 162 (k 6 9 0xc481e254a631bcb2a00f84c7c3355cb11d08c038a2cf2e380a91e020c06f0d4aaac16c8d52d8b01d0d190638cbea893b50015e344ef12d9408b942ce906c3 (by decide +kernel))
    (k 8 13 0x1d4c501cb0d9307a6d0060c99158d3c9b6ed4af6c086d9bfcc929c36dd097097a4a92a1ba4c709891b64cb191e2897aa63a5e49d7436cd8a99e33649460c8e1a1ead83a31fa4c82590efb2cb45b9180480d89b9331b47bbcf36e76f36fbf5fb79b5997992496a92ff48ec3703606816891f8b4da54edb6b9538945f558a77a09ac17371d5d00dca1b0a93acc6cce676aa77b6d62cf2233c82c0a1a0c29d44181ac154f3b4a9425331c8386eb578503a321ba1ab4da2b4c675b0db22461d5874924b1309be399f82d1e256a54301a73 (by decide +kernel)))))))))
    (s 120 (s 90 (s 156 (k 5 8 0x206a93a9068489c0ca9b6d95d2100d1749460daad6c3 (by decide +kernel))
    (k 8 15 0xc6c49f4ba14b870ac2d74ba1e92b8494c7e3dca108f15274a958f9582d65b489a895b27c60ac0464b4564fa1d951d284dd2a4b464d122f4b61982f4b524bf54262a608bccd8294b40952dfb661b5503ea8140d52a360aa07c606a951b0d2d8a8800c1fb6c4d1257a30395019051137430cb996554c40d17043e5704a6351ca96da180ed58bdae8ed446c3a8db26954f5ac2debf36443c62bd46445a252b39a69bd509a14970b679a3a03d3261c60a07a17d46551bfcea50981e8b8c150b45ead528465986cb6a1e637ab816b07500180178aa79871aa4cb03d825080e540981b054a8d89a73 (by decide +kernel)))
    (s 126 (k 8 13 0x15c7ee96f9323531ac47994d52c12658ae3f74b751af11e6f93235329aa582781977bb34951054a8c55860901e06cc6b1e65d5c155c7b9e0aae324f570049071986dd400870c4ef767932eae119f0e33c9975705571ccecd2c799757001b41c607b751002d2e362781b3e6992a21763f94cb75eae53c3b52ee2482321276b02d069f79a325271d8ecd2c7f5024cb94f0c56ed50853ac0bb49a66a52cd664a4e3a8d9a4769cdacc64d5509816e106f0c154f1aeac1265a73 (by decide +kernel))
    (s 153 (k 6 9 0x5aa41ce52ad17103e5c446993190c944e4a27fac10212b19ab56a35ca295c562b123aed5d5ab41b0f115c2e4f876b1c90f13201ac5dd68d15ab0d1a1a1603 (by decide +kernel))
    (s 54 (k 8 13 0x860e0911d241b2195029274b4251c6646810c305b245bac078945b05a2d92d956909a22445a2ac74d0eca8e99084d11222f4b62b5d30543b0c8f32a1a54006084d3245d46e1838240619d251b0452ae7370a9e24d4c9ba0182a1e233e661b2c82a3603b6efb2019a4a9110a3600901ce6cb2a951bab0e937780ea36d9f5126182508067cd89ba56bba469dad2a51058307694d92c86e92045e26496be25192c6996544178aa0198ed29a852590c54c0911607bf4900618d2a3d20b4c9508ba8d8a61d1a2b568ac58a508ab30dfa5b305b64198e64fd222d89a73 (by decide +kernel))
    (k 7 13 0xac1d1704420c434501953288d0c354a2486a321a39915bb3ca976ab5da88e15068f97858d96b2873525ab511c2a0d1f2f0b1d46d96c664073854b5ab5118283466b6303d9336da85935eaebb203e322065429125a61a86260903c0e5004420c432a45519a41203dc90ca815460db856581fe48654a06360903c05055f9219a412035055f921836c0f6e5b (by decide +kernel))))))
    (s 192 (s 180 (s 108 (k 6 11 0x535968180ee5445d2b8450739302381d1775428adcc9a23cf1689722d92a5e09e990c1503f59815e9a8ed647e2484876a6361b27154b220da42cab7603 (by decide +kernel))
    (s 126 (k 6 10 0x1322408040c5032513da8aaa58d756aa65ca54b864aa1836d8a0210c0017d9218b400744e3 (by decide +kernel))
    (s 72 (k 8 14 0x2b587bd784ac5504246990511f81da0c212365acfd925745b44bd02f8d28132ab515993c48cf9d24881243c6835d6cb4ae10efc315f8919b6dd43809019532c0d432e110dcb60937c8f0513b6482d785bd04d4448a087e3c5b3d1359b4ae3365b9463d7219ac04230cc6a8e478db44937f09ebc3252b34a86042474953d1223f045d0a649972341b6495d16d124df7a64a56aad921f8c132ab515f83248cf9a29a6bcc4dfc27a05f1b252b0eec315f8919b6e721c0054cb03500e1484a21b96c87789654acc9b6833c550d940d82428478b3765b13 (by decide +kernel))
    (s 162 (k 6 9 0x55aff8af108c17c2b30522c6684d326dc849110d4b9db73a0a0f3b5eb90c72a34cab1872305c41caa36b77b21db7580c7342442e012d8709f75210d2b (by decide +kernel))
    (s 54 (k 6 12 0x755bcc72d33dbb910244d9241b81a2b240844c8310c143fcab3630a51ca5c35eab2741b0cf360abbda272264c22421a960b74eb65a5603 (by decide +kernel))
    (s 78 (k 5 7 0x2360e8904a56a4032a651c89296b4c354926cb90a3 (by decide +kernel))
    (s 114 (k 7 11 0x293e14f6cad60ab79160920959a46690e46694ca500ed22421952804122c36a960aa16b04a572119dad2241ed690d3294032a0551836cd202d2432a5031bc6da2472a582ad60dd25720123e9442976923d6b2db77a560b02468cc46c1c36a1466eb01da48654a01b607b (by decide +kernel))
    (k 8 11 0x8245baf9ee282960ac142d78ae540492b349af530d448e13e14f84f85ac148b71b8a54c892b34905123fc828d353db2b58ada1d8a54d2b31a649182c822cc37a5b048f84bd04df1a9611d23e970bf0b5f2d22a3892578aa0848e93e14f6c905ac269022ed673e4547124adb2c273e894ae848f57749f0a7d2e1fe16b09a408b7cf2d22a1892578b39f44a57424607b267495553d6bc6492045baa56ab54752304108c45bd02a832f1be4492b8cd091e36d12f449f18aa57229249f1a5564ea468cc1227a1532f1be4492bac9d48c1b607b4482a960ab5baa56aa752330d9f3 (by decide +kernel)))))))))
    (s 153 (s 150 (k 5 8 0x58d339df234cea5e2e2a0c684bb1b23a2f94d1782c698c46d91229a245143055ef5f8c603 (by decide +kernel))
    (s 60 (k 7 11 0x269978264f8f1405d6190cf0c0886536c8cb6583c32e3c70b83175be4a6d94d665ce6f938713cab564a03040b0ec483d554f9366d111a3233af52eba5a25121b9763a2dba91eea6206cb634c6430db7403651261864848519735543b1e1535e58991362bd85a04483ac15c9f263b1933 (by decide +kernel))
    (s 45 (k 8 15 0x351a2bc1310344878901aac8b2618cda9d59946eb67c541dad2208c160d582ed5d00cdb6d906f0489824ac7224de6c3434a219332c8262060901ee6c9861360946c4cb28c0d1dcdd60355908d96c3b8ed665183072aa551c2d4c30c926eb019b6d183950cdacca3ec987261a2e2dea7abac064ccb28c0c54428d72c30da8a1749bac06c4e736eb67c5418288c160d5864060c1ca995468b0de6a9282510c0133060e54cbb4a345860189b66c13041f83836a63851118cec866a5582e0c28d728f8123ad030c06d1d8f47c624800745b2c826207634ce4344076a6761c6d51973 (by decide +kernel))
    (k 7 12 0x7575251a339137cd8d31906e066a3455834312511ce4eb3190c125fadc6d8ce6b56a305b591d82d91d35b95a98c1c1b0c1227e3b7a8c921b5fb62a67be5b9ce6e861b482f79cd7ecc603446f2bdd494c703e56511e220e8c64307eb1c3d8c16ad460b416893b591d82d9adc8c03836180d52c52a62b4fbc5e5c063d1bb4e286bcc061fb (by decide +kernel)))))
    (s 162 (s 150 (k 6 10 0x8aa98f1a3cac04b918af13244b4ad115a7dea5c484a61b5bbe2e36853a1b79f1a3115988d961a1c65410d4b (by decide +kernel))
    (s 210 (k 7 14 0x4664e496e6ea6039c23421c72dcf70663751239516a98c39be494c641b81ce4691e1956d9d6e1961c06b163427b902da9d8731a27952e86034c91e2a60a9d28975268c2d0cc990c1712159bbbed6fde982d91d8e76b51a66e7faaa573f2a75fa46a35fb52a9dd475294a9f6c9a16a63566c3 (by decide +kernel))
    (k 8 14 0x8f26c2a95289cb54c641b818aea98c40ad6fd4b47e44633b21d28df0b6288e45c32ac3321e8a9b212640cb1a89383135a8c06a92254c06d0a7d80d1e28d320aa9d82891c50d7980d1f4de611de746854567085296c34cd3ee4d8153041b818288820d90d11bf8157398db030e25c6d31c6442950c060aa794da9c3c5e6aa54d4797d0efa2c6c669f623d552d865bb066bc8542be491659bf579b1a09cf3e2280783a1a8ab36cfc885d192d9c853119d70ac0812aab1645b056522dde6d183b258640699e5298520ec6e00007f2f164a259280a1e2dd3f5646e463b1a33 (by decide +kernel))))
    (s 150 (k 7 10 0x5ca24282964b8a8312c53aa63c02345200a95d649b2c06990a62f16d94ce0da7dd0dc6994c80cd3a73acc78a05c9585d70ac10719a18960b036bf16ee72956579b1a3258982ad6233a60354b178b25b8b8701c5850474a820fcbd599096d923cd512a80dc6fdb (by decide +kernel))
    (s 156 (s 108 (k 8 13 0x164181b2ed28d161b24061356bb2d9416890678d9337b91966db2c83036551a2c3004cd1201181a82cb0e56891ca68c36d9600099da4cbf34e474cb99660000ca8dcb68ce78e55d2b840888e0771d7a56651ba986ee49b2c061366fc003131b0c7b649e395f089e04220629c381eea233049b2c0771daccf451ee780130f4b65984440ee3b59832f4d464b6a636186672dcec8061fb (by decide +kernel))
    (s 72 (k 8 14 0xa953e4c40c93d577d900d9614c596c30cd6614d96a32cbe4c40c1364038cc86194db251924485352b19a81819a3659338c81e330360c951ba9165964c0c13640309ac35151bb5a448395026c80613586c951e36cd254c951c2c36480c8766db44a2034606a095c9865cc3f609883826c8061352a430d9359947e953d68a6d9256d991ba916596480c26b0d4546cd209019504d61a8c6d9b6db68374a122365e24c9b68334ab2d5de25b68334a14cd5978db2665915310304d900cb367b0d96c946c4d12ea60068c0d92c3505ccb761341365a890c932d18382406a2d7030cb9a33 (by decide +kernel))
    (k 8 12 0x348025ac31cc851a2244596611103466946c013640321dc2220e6a55826c8064b586c951986cd2536c94719bad0c30480ea36995a856095c84c89116995ac54ae4222445986cd2c901b26430ca6d928ea360c1ca8151ae586c9ba01b132dd9a413649780d95863990a344488b34826c8066a55b2b0d4186cb3000326430ca6d928ea363db8db0704d900d9255b064a8d111b03352ad19a5192d61b240643b349502a35cb0c136403627a5b (by decide +kernel))))
    (s 126 (k 6 11 0xeaf9a27c906c8903e532722ac568ee443152511ce786a3ace2647456e5358e0d8609fcd96032c82d12513940c5643910c1e0e1478b861b26ea28061fb (by decide +kernel))
    (s 108 (k 8 14 0xe4c8cb05be4cb05a3c448b4645032326431daa5f130454e33236a710c8b29bb46464ed284f4b78924a5416c90663b5ebd2d5e0422c06e80064c864ce3247831148e24c14cb6b4232891882e468508f23a1048c906649dadd4c4165bb1daa5c7695305aa41422d09a5b8c91e0a24c19b4846512310587ecdb60c1d9547d96180060ecaa34da6186007b60c1d95468b0c336403d2db13 (by decide +kernel))
    (s 72 (k 8 13 0x6d241b4489c1cd4abfced5d3ad96034409642421bae2687205bafc2ab2d868c9cb690d56d96a32ce26ca06c91210d17201aad94861b2547196cc16d90662444a9eca944990c999260e5409b20186586a132479ab82a6aa607990cdb68965310344064192c305b2519730fd96454440c13640364890868d900d91b0ca6a8d9294d9066246cd9090864cc2684d1265b76b75a1f9520b151222d95099b6cb22a620609b201b2586a18996454c40d1b2019065b26182d928cb996ef554f5ab4d92560a2341a04f18e58e41448ef3bd4d41262d96a0b9a33 (by decide +kernel))
    (k 6 10 0x4491d120cc14881824cb6a936b24c84551c16ca84db24791c180a440c1262b76b75302aa382d950987ec6691d120cc26901262b76b7530a20b04ed484265bb (by decide +kernel))))))))))
    (s 138 (s 162 (k 6 11 0xe505c1289773dd246f8731c0c3689e608be59488e4f098c8791d22c389e21db9d873180e52246aeb8331a8c9681f136cf2063d1a9941c8e52a33db87e1a75896c3 (by decide +kernel))
    (s 168 (k 7 9 0x26409c8ca1603012d14cb4e6305c542d46897531032513c94c60364891ca410c161b2c4811291b0d164f9c98919a5c10cd26565a8ce9928d09ee520d64ea305a378f186fdb (by decide +kernel))
    (s 177 (k 8 13 0x11470e2383ba917ca20c10d153c49a806e1c46a32530c3c76f40fa2c10bdc90ef689e62eb019281e220ef9904a6321a2459a982511a8c14b36580db36a63c44b61b66fd44f23c5494c622068aea239c98e7375ba98b2c060b948253190d9784298e17008d47c933c88551a2d5a54e12d8674c9279c0356ac312f54d241860cc669b3d124351ad6f95b223710b871a12db32066813812d86fdb (by decide +kernel))
    (s 156 (k 8 11 0x3a91e8c0d101b28930d9769468980278e60fa731b2586a16b68946c806c931036551a28130db36ea4a346303913a9881b6d92b251ee57bd7e75a9db0ce9a3072244066a21468b0d13004f3498d92c350b5b4486ddab201a3036551a28130db36ea47b244f253180d181b2a07fd68a4b75b2d472371afdd4e619d3c9dba91e8c0ed5d6eb30030ccd09168a385618248f80279864b0d42d6dd4c01c89d4c40db6ca56a4b753165a8e46e35fba9cc33a77bb (by decide +kernel))
    (k 7 10 0xe513c8f2513d8d31c0df32313190df2250e1cc60325e1bb446a3ddb53a144979e23cafdb0dd48f04c40c1c4c6437c89180192f025ab5c46a385b531b0c1a3d8124c64912d52e39cb8e5c0259ae031b6640930ce9a240308027a88db00c6b5b3e77bb (by decide +kernel))))))
    (s 156 (s 95 (k 7 12 0x5ae86cf1e954b4cf45a641ba56a9dedce8749c3b97dc80b8ae9681f89936ca54978993731ca0daf0bc68f44e5fbda55d4a8e0cc32dc32d036aa4931b0948a40b51a178e262bf7235c53eec7b71a86852f352f86880a775b6741a9a146cdd46dd52b1cedf259a654cb52ecb (by decide +kernel))
    (k 8 14 0x2f3b87be62b49ebf0948e1d1b1a09183a79cb9c43176a674447830a6516d190a7397e7c32272a8d9c6b256213d06e0f23c8246a7624230e73973983bd4a72233ce012c26a327325ac544f4ac13236a8b4660a952b775ef39a7d8961cc8b0672e5fe1ba8d65592d840078ad2e1d062592e8339d6888e07c903ce8cf4a671fc35d2b56275f0cd476ade05a5b8c06a151e6393c7ca40959a2b960a78311a8c1e4f1e27c1851a8571ee1ab15c568c675c644fa1648b948d06c3 (by decide +kernel)))
    (s 162 (k 6 9 0x12b0a07981ad3681e6386034c38a2e9588f223e07946e1c42051068a29f083460b58b01d0e16b268488ad103dc78ed44b659bd08e906c3 (by decide +kernel))
    (s 168 (k 7 10 0xaa88d708518679426c9427568d044d360ac142173913d66f8709d0076753ab1703049f752a3837c5bdb434af153343304371b2ad0c8d99105daa575cc56808605ca9dfca85ce40e157580d4251d06a35070ccb (by decide +kernel))
    (s 180 (s 108 (k 5 8 0x112ca2b433043b488410309b2b610886a3fc964283cd86891db803 (by decide +kernel))
    (s 78 (k 4 6 0x59b58182a345860901a205fa94393 (by decide +kernel))
    (s 33 (k 7 10 0xf933e1a1825b825829918d442d62f082468a9ed54a05c225ce4c08c16e8066db7cf28966356aa863961ad6e3320396b4890311a8906c8654db416b36cb65a8d369861a24154b4a019d3 (by decide +kernel))
    (k 8 14 0x17522dd7cf71414b15a0b5b25121c960b42971ae3be5d09192409c2568a4733a648e0c4aa18e528cb50034c79626159a5434391b9374e9d13256384ad6d930471184df1ba6c92b3488d2194d51b0919d3d4e9da8558becb120c2816b9553a98c058cdb6d912302a2232894abfd8500743c7cf24c35add2a9701a60eb9cca58625e5bab04ac100ea83a18247a92d2aa56e304b9ccff573b0a18252f6e0964931a801be48ab3c52b868723727aa2ac5aaa0c291016336db65c848c22147021050f1f3b0d6b607b (by decide +kernel)))))
    (s 150 (k 8 14 0xebd5c117a909e298819a8032c12dc7186d23dea4bc256edacd2344bd49784a74a8acd2303db2c343b53186d12c87769ea50c4dd2097ad9295827c66960a2462fd37ca7b51d0044008d922590ece98247c92a6e9eb4af0899204bd6ea95f821dad6ec76cb0bd68e8e1f1aa98b196d80e047435796992b0db2d66d1607572997c012e399dc2a7b51d2a80c4a3383486233a70a9ed50896888c120336d82091724f4ea95f85ad90ecb30143045ba01da7a943936277bb (by decide +kernel))
    (s 144 (s 177 (k 8 14 0x3689e2ac0050c14c8c7f993eb348c66c928c3689fab4331f99251a4d42052465bb053005de954c09756a00369984ad60a23f094d9acd23466cb95f9c982a586ed48983f5dac0f132f1e4d19acb25a8debb24194c604d132eac0374ab788c3debc25366b348d1981edb2240a6305a1e285236532db36ea64628328b6acf9a9a6dd884ea1c9968cc877d9a272300272e46000f6fb344e403f2632ddb13 (by decide +kernel))
    (k 7 12 0x17ddaffb2d86f76d665e703512a68f16056db064ecaa36512f15ae6391b5fa87836e7b77ab375ba7260a961b5530bcca6d6e8db4f8a961bfcd665e7a5b4686af28665f99251ad6f06e0daddfa579d86553122b368cc8776924f56a2d249ead40f6f72f404505bb6277bb (by decide +kernel)))
    (k 5 8 0x1548f8443821c0e5b5e18851fe478c3448e03 (by decide +kernel))))))))))))
    (s 72 (s 138 (k 6 10 0x1bc068d243172dca56946236c9938e163e94022602370083c1ae700d6258263a36896b4830eb9b1eba31af818dd2240286cbc4ad4a7c6a3856a460a92d096c3 (by decide +kernel))
    (s 192 (s 108 (k 7 13 0xc4b299619b2f1419a560dafc6419a24c863b6c99295891920cf06d7e5a65b23262421933f52399216deeae0c4174354909ba9161356bf832753105866b3e2422ee87a64399d8cd23831d4c3882d39bcd65b282fc324cb9cd9b6c66992450d562d6d63344843a552e544256fc89592aa5a5516c66992442a5cc8434e6e5b (by decide +kernel))
    (s 153 (k 7 11 0x467960b6c8331232a510c920c4ab29cda307510b530c3374038c89214a94416990678921a7336da26ce0a233c9b713bab5674824789124af1219a2cc78e8b689a5d095bd467aab3592891ce61686142ac3f19f3 (by decide +kernel))
    (k 8 11 0x189320625590e4a6d9256d991911b6e9249f1b252b4776ad38b0429c8cf9bab288d57c75bf01a0527f0acc8912418017acd4b65a564a14a5d16e12eab7916f4d923f8e72614ec206e5eb90e46ca59b2d564566d2b4e789320625590e59295e2c8dd48b36dd259295a20b54a87e3fc9a44b919f30686f8d9379f75addfe559c8dc6890492b71a640512624a5d16dd49be47fae16f40be329b8b65a56ea33487eaa3804b587234e643b (by decide +kernel))))
    (s 174 (s 33 (k 6 9 0x5573983bc729403b560add96ef716d93a6054c4729f55e6095312e52e29ffab27baa56b4bcd1bbd9a448b4acc0b4503e0626a15a2563c50ad4b (by decide +kernel))
    (k 8 13 0x5a27a552df3674005b67d587c5f26c2012d54c9c779d1a49ea4b46325b20aff2b212839a3a3c46a4e2a24959158cb6e90d3a5586311929ad8c294ba2de295713d2a978bc5be6ce800b94a045c3d8c4b553271fa64f525a31a7305a04a5478c99096e951a66956b05512598d11a2235d2d298d001723726e952102923f8c5467305ad5449c92b5ad8e6b75ac855f3c8add95ec96d6e90941ce103dd320c7a3351a03dc18470e25d8e103e944b71a95a0eb5af5714798ae9634e95aaffab0c623468712b158819e7058a18a56b862a15a978db (by decide +kernel)))
    (s 165 (s 108 (k 8 13 0xf37d6c81864d928c8e0b476f4409f14ab0c86abe384cb7cc83264833b4f162c321d2c1ca9d2a3ec9861809cd8a50a4acb4b1486ccc99d4d439a428d9c26fb41ba3eb3560d5e340c0958de6ba9882fc324cb9cdb274b6876c91110d999b6e1702fa145f2b30e4299f46a946468b81010c46db40884eb23b1caf052e8b7f992f503f6b34c8d171088c86cb24f9dac668908799b21a8b634746a40a23a2db96f14c5ad0c54c5172bc5da824360b59f3 (by decide +kernel))
    (s 33 (k 8 13 0x115692b05dd04d91e3ecbab9665d2c1ca99321476ac30480c999e703de8e8d112b1c263c62fdbcf8d168467ce323951c26cb9171d40d6465bcd64c882eebc765c8cb36d9a4a99321476ac30480c99d251d1a2256305b47f18bf6f3e34052a6b4233e78db35a0470622e5a8ece948d06996336b302641092e94e8d36ca60099334687e0a0c498be35a19a259b6ed63203f552d9446ca259f372699b54123c4892567940256326e99684c76693662385a3c2985ad0fc745b (by decide +kernel))
    (s 198 (k 8 15 0x11984d9619067851b674a466b4b3086b8cf3503764659a4ab5586c990a345ba01933b5a4483824c9c80655aac365f542d466dbf592a047067ab96e951a0d32f92631b1a28391dae1f2a1cd141a3052498a1d8c9990d9552d6b43290118ad0a127513dc2916f1a9dd8cdb6e4e321ddd267d1e34048c58d923cd21a25a6311d8d12781252e8b749b55bd4bc76a8e0d008e1b531e8c944f055a31d0b19f3cbeab03ba95ae1fe16b87b693631e8fd44f02f5c38d7031a343b1c2a4470063d7978bf531e0c46e5b (by decide +kernel))
    (k 7 12 0x598606136428c1d0c30480c1241f2241d17201956ab0c3321466dbf5f08873153080468e8dd4c50b19f326ebd5ae172a1cd141a3068235ffe221812c64a1de554b5a2511a283462b4284a148b6ea27bc6a776336dd2717c6ca2347468b870210a1633e6e4e321df17498f478c9dd52b22b180d93c56b7669a2566cb40492b119a8529745b (by decide +kernel)))))
    (s 156 (s 108 (k 6 11 0xb388881b2406cac36db59a49468906839522a8c0328318745b04c41dd2a3ec9861802661356bba9882fc324cb36dc2a80cb0d1819f3 (by decide +kernel))
    (s 33 (k 7 13 0xd51a30d94ab26a68a4db6cd94d70942ba2ad2d96e3e81ac8cbd5d4d8d92234a21a44a1848f15334331e3a2d9a4cf190650dd29565b254619b232d6b76944873b5a448195326428ed5861350f09a657580c99824c854411073b5a44819522a8e161c2554c3042c937580cdb6ea47826c80613503ecb65a8e32b4c34c88819f3 (by decide +kernel))
    (s 153 (k 7 11 0xd52db35d2b852ff375a5d2881adb364e4a99198db6d91976a249aa224c831d2b9629428c995d60326689460629c242c9b7580db6e12128d962ff024818745b45f2940ca1d9324cb64a8d6b6eb6740d44a230ca28584d4a32bac066db (by decide +kernel))
    (k 8 14 0xca57f654a0e7898d1b2a51158d946fd225a631192852978aa2b224e6a895320c74ae5a284d32bac064cd17021948991030920d9120654ebaa6361d2a8e9442578019b6d1209b201ba503f22c9460e861a64440dd48f46800d952986136c94771d7a4940f3f6ea47826c806c143a6069ccf9aa6e9eff522d56c9449709f1ba6c92b5ada2a5a744b664bb1a26ced96185ad6c9502309aa0128180865f8c9377fa409d6692b24ae94c0772222a3f48d30e478db (by decide +kernel)))))
    (s 153 (k 7 11 0x2cc08c80df260860a81facd64a35cb2d3af430c120780a11219a5416d21e66dcb64360e54890e3240060a8f1fa45a3234c298745b75456ace954800c16c8467cd5409ebee6b365352f7a34d9a9a7fa9449629a531d50137268992a5c2d5374f594d924afc333 (by decide +kernel))
    (k 8 12 0x425ebd48b0592c269978c16b349592568ab7a09523a56cd9101184df182a80e3091da5d40e69bb24ae8b6637ab82a9960ae3444208183e0d32374d925745b41b598080b25b93a4c9784a5ad9f311a545911a5794617b0467700396ba1863350a33759001ba6ce0b279108c26f8db21c61237481214d376495d16d13bc554b5501d28962900234687f6d994c9aa981278a25d16dd3598b6a034db281372689927a4af0b5b3e643b (by decide +kernel))))))))
    (s 108 (s 192 (s 180 (k 8 14 0x890606caa30da25cc30c3680fd25b60b7a110ad032643c1a0a25d08b4d960ec236ab087598c9bcd93c169b44f3045956c86c1cf308cec38432a05518035ea61dad839e48307087cbc0ab7c80c1546aa44a579af3a45b0a2a30cab67360ecbd5be40b6572e182b8cc919b25b83942d13a5e2a89192c5fe942c8661ba2db2830cbd2f4910b65c17e98222557a64336dc29132c0d442a5ed264c86e5b (by decide +kernel))
    (s 156 (k 5 8 0xe5e057d2b840220771d0cd66c76bd351f6705a98d878b77c76b24d9603 (by decide +kernel))
    (s 162 (k 8 16 0x2193e1fe0a8574b76629df098c1c562b17f975939ac5a2b567350bcb46a97adf279d2cab01b8a83704a638acc378d9c42500d22c1b15bb5552c56ed504488eb72912b11d116f1f7f9c1af4eb30d7407f40082fb657222dde6e7279a1dab0ca9b2996ca1dd16da5a53c50acab62920c47048880733c881ae055aa726a16a339a544b1580f73c1727485b0c337390a1ae9a472a51c3dcf00261dad8056083a1933 (by decide +kernel))
    (s 153 (k 7 14 0xc82df6c66db6c72644594d82c66d7fec342d4ed56b3664df2cba494c2ad26592d2a6b4c1310750c007a56843349050c0140655b44a22206890d412b0c14063db39ae455e31d2fc919a2220e890d412b0c0066cb9a26032a8d1b51190c533461861b6d48603266eb67408e011e24494ec1ab006db (by decide +kernel))
    (k 7 12 0x117a60d5a0d149bcd6a06469953bce8ad6ed490982b05bd5864e738a25ce4c645de74122eefb5fab32abd3add82b03bd6b24f1ea75091cacd12a5956d5529550fe9bcc75ad62b7142654addcaa97897a4100d0064d59bad11822c99a3e96a29379ad41a0f379ad4851a654c143305bd315adfa92134632259166db65bcf82458aa0b15bbbce9de4142d739e3d4e91d4159caa96e5b (by decide +kernel))))))
    (s 156 (k 6 12 0xc9b35d9aae28d42b0013d009298dc11073ece80439ea906e068f1c6876e9ee344538311a8e72271ac4f0cab34b2d0ead1e18130dd3b587ce4c83205a06df207c5789959603 (by decide +kernel))
    (s 138 (k 7 11 0x8513dd46b94d100c023c586790ae0e334e9f818c101c4ca6405b86550c33531928d3012e8b70ba88e0e89160ea98c86b92511a8c1c003fdb8005a98d8733b068f24c012cd2c345e06335d2719f3 (by decide +kernel))
    (s 150 (k 5 9 0xc52ae2786c096a5ea14f178bdce2a17c0c6790a8786e3 (by decide +kernel))
    (s 132 (k 7 12 0x71b27bcd5263bd621a2a68474ad2b0c9babe4c6458edacfb5286ab1f325ad3a1ab4ac326ea608b2ada21dd52a32a1480f5586e9b3a24474b5bb468305668f052cab74b27d2b8adda34182b347829631b41a8183285a674b64d08ac33745ba1b59afbabcedb435fb64b5375aaf89520c61e2f8c99b8d93c96ad7527e91e6535a8aab4c6854dd284dd4c1166db (by decide +kernel))
    (s 162 (k 6 10 0x1d24467d3ba8ad03e4b22554aec76342927a51108dd6ceaa833571d6eee3b53fc4f0e47505672bc14b (by decide +kernel))
    (s 144 (k 8 14 0x15402f8395bf445feace554b149deb582c811ae5e8d4abb19ab70cff9da51be4850ff3058a85c8e36ed7032c548e6794edea3050ca1723ec9df61050e36ed7032f4b62a805f0bf559872554bb55ad1acfddfed75e6b5b6d88d72f46a55d8cab63dbb55ae495678992934a714a75432668ab70e290a9de816b251180dc4c7a305d4c8c085942ec6e5b59bf42901e285706ac96ad0855d1a0c5681e6313435512ec66db (by decide +kernel))
    (k 8 15 0x216a6d811b8f5c398f1c48601070b817c1cadfc2c28bed59caa978a77ad64a7423c448c466876309ab5d521903e4664df3e505aa77277da707159510c07a45a7254ed56b42d158bf3b405b8f1c284658f6cc6a1f0157ab47860b8fd1a2d19302cd681960ae3266b37e8469060830522e1c508a55d8c86952860d5b24066db85e034e0d715ac198e95011cc00f5c188dcb78db (by decide +kernel)))))))))
    (s 90 (s 138 (k 5 9 0x8a21cca88fe50a01ba98818674e6721a2a3c7ce20efd0c3 (by decide +kernel))
    (s 174 (k 6 10 0x3564f55c167c4b168d4b15a3e0404a6361e3e5123cb8d2b75b3e28345c303ad6bd51be16891d60ed58623 (by decide +kernel))
    (s 120 (k 7 12 0x3d52a1d19a43baa54654aa03b1b27c60a01808c57092ff57ae15068db288732a016384c78e15808f337097a21aa0a8058f101a3f18a23666895066b36aaf3a38500f928216c70345d25182c39cda2550c0c9468cee08688d3851f284d72a18500c161a73 (by decide +kernel))
    (k 8 15 0xeb41d2a3323c850d0e40f43753bd86ccd32b587bd110325ba985dac3f1bab9257390a446b8cf803d0f558733b9c854646b1cb8106941d0ed7430c0f6ea607207abf450c13bf430c8769cf55d347b1aa88d54c62e187e375724ae8b7aa20122e4855ebf01b44f724acf9a3c9039852f4f0aa3081379b7a84826f36f4a5912ac97637522a53a51dab0d6b85a3c289609d271a576ae7a3b06499e63f1e24a2598a0c04739b (by decide +kernel)))))
    (s 54 (s 153 (k 7 10 0x112b3e2839cb06ae3287e25010e96eb01bad9d074d5054c046d92054c1ab876f1ca021966ebbceb5612160378d8ae22563c50629c5c188cb2a183563350f7cc970ed64a8562eb01ce6c57112b1baa0cd69e50760460aeaa360d594d7a21f8921ed22b158bac0781b (by decide +kernel))
    (s 144 (s 33 (k 8 13 0x2343f12785a41e912d1a1f89107812a2da2a780c511891f31553e102c538a85dd00e36851808cd323896c50c4ba5dc29befa6a0507aa04b18e51a1da224dd36db4db404ba2dc668ea09374258aa91586329b61a477bb1553c944b0183596c36233e75956ea4f241b2495c66450c12e34e6a9b44f2e353c96ce800b4686ab0c065931fb011a6d86c50c4baedbad074a8c36a9e95e0cb2572a28498e4739b (by decide +kernel))
    (s 3 (k 8 13 0x354558b0ad541f64c6a80ec7595ae8ab34549da5c6cb4304a5745ba4f811a154c0958cf982e0db9befad510d583a10627da9ffd2aa930a12b1d2ee955447e1d52be9baa41b0e48c3354ea95f950707ceb2adfca9549a0d924ae3322860971a7354da2d7a363718a0e7263008c52035821774039cdba4552ba38e64f5183238da63bb382c29384b86198cf2297aaac18975db (by decide +kernel))
    (s 198 (k 7 9 0x943b92852970ad64a67c507a3d4e862c0aa8311c6dfa4682930a5512ec6e94aa3ba5460c8d174e8156c6ab83319a64732d0c4baedbe68e9783233e0cb74a8e96d3834582842e4739b (by decide +kernel))
    (k 8 14 0xd4e9c558b0ad541b298a02563acab7f2c530a4c171b2d0e36dd25745bd48e5c743d52b3e719a3a244b50f3468446329b6186923bcebd4909fc3aa57aa41f0e48e8b68b5e2aa5d28960155c08cf9e2d52b7f2a5526836492b8cc8a1825c69cd536e9a54ae8e3993d460c8c56faed6e2818cd20b6872384baed9287745c296b509a067d192b52011b645698e3322864a25d8e977e9a3a5e0c8cb96e951a652bc1963370ee544624739b (by decide +kernel)))))
    (s 189 (s 84 (k 7 11 0x124897857c22087088818648032351c2d4c3552380d332b67400589351ad1e612011aa91c0643bd504d8c478754ac15828918a50aea44e6c36dd482490d39a24af8606005699c86a355a9875db75b6fc2a0526fcb0caa33e661b (by decide +kernel))
    (s 174 (k 7 13 0x4cd2a002c411e111033c9ad8cabd4851ae8b1a8d73a1864b54bcfa156c620952b01824420d0784c3885a232183c0abd48524de1a2c6a35c947d2aeb430d1a16744a92b3c78a234a01e36c554f154005c225c2d2c896c0464a84ea658be2a0500c877aa41f2241cf28e8c874be4a3ecb5686182dd2100e9473bd48595661b (by decide +kernel))
    (k 8 11 0x5064ac9eb4f1480d34ca54168891160a0c9593d69828d34ca541688911643bf4c9e8474c16ea608b30da6715aba512d57ce94031511a6715aba512e952bc00c32e0478db1553f15aba512c12034511986c554fa512c1284030cb81190ecf9a257857c222068be415d9316351ae7430d164873659242aeb01a25357855c222068be415d931635183a1868b256499320abac078db91a57c22207a9b014a385868b65740321ddad2241c12add3652b7580fb254d5a186a9b3857928cc3739b (by decide +kernel))))
    (k 8 13 0x88a793a31575118733cc523a320dc0ed3a017081a8677a96beb6e8c955345641b45c0ef4461cc87ebc7707975b188d475b78e29119564a81ab430d152d3fa68f27d8d132992d160a58aa9705ac3567e3c511d2dcdd539d6cbc1a241ef75a56033ca3a3d56bc094a3685046296a474641b21a2e8351033b074106d464a27d0c307eab3a2c6d41cf558b951e1d8cab4ce9d548b12a5d8c1364bb6ca4bf1bab011b26dbfab77d9093124ac0745b (by decide +kernel)))))
    (s 45 (s 153 (s 192 (k 8 13 0x8924bd689bbd2bc5918224e0c78d120d8c2e13612b04bd6137c68a091a73751391e29c2e13612b04bd78921e366688959f15408d54492b4415072385120ad164a63f1d16dd48f440609881a320876a6761b2905197344e13d2ac8d5555c7e315b60092b26e91fea230b7a1532f1c8851a60e12b4e6ea608f81d97230c329aa345ba01ce6d123c04020a214c30cb983a0bb8245e1253d4e7c6ccc9980de2b531ee4c84b04c54674b719f3 (by decide +kernel))
    (k 8 14 0x224028210112c921d2885184d72a380f170c3a581a7341a7791729a64912561ba4d8fae03281e65e3726d9a5fae3361bc5b2e9606490271e3a2da644b15abc53ac7203a5b41c08cf98209160c9784f4aa958262bc6ccca6912303a510a35ca275a061825142c062b849790d9192bd70b831e3b54706237531632ade2a8a5f135aa89315a2e172ed4c6db50ae8064cc5204ba9029d14a8009913150e6548ade4583030547092540de250bba01b96e736ea478a8881b2a2e03a3190df2642460066a2146eb6a6361973 (by decide +kernel)))
    (s 180 (s 48 (k 7 11 0x55f388915bf01a459a9852d9528148b464b14f030a5aa6ef3a0c8addb2c96448a9739b3cd1cc50d5ef5f84ba49840e00b8cc956e5ae2d97156b2a72931a9b1b852ebb6890552d6854492b04b9c1255c3ea653085aa99739b91b5f84f302b6c716cb64b454e9548a5d76c5265f7e292c2854d9f3 (by decide +kernel))
    (s 198 (k 7 12 0x8c0da5afd896c3408f4e9318280419e5c605d296d11d6eb55af8b8513e2ad654f15494bf5852962a41ab3fa9766ca84db2610bea09b21c8cb65adf9e5a94bc53bd6b253a11ba98b1956df207d9d07a953e560a1ca4716aaa0c9c6995e57e31d76cb3018024068990a32c83030480f5586caa306d825cf49e1b2f576932d19830701aac35031b3e739b (by decide +kernel))
    (s 3 (s 84 (k 6 9 0x1734d64e0b42823add80da3c8b0590dc4ac06f11f71e62dccc4970d80550bc0e303ad6b25c50ad4b (by decide +kernel))
    (s 156 (k 8 14 0xd993e2a85aef3f634568622b772aa5e28177aea92e06ade45d775430cbea56d96179f5ad93e1b2b5c805a23add92852960356f22d19fab656f9179b15a388addcaa968bd525a2b79171965115bb34c964577d7a18e0a5d16f2fa97b66f3eb59288addb264b749174a14a5d76fd7cf219295e2c092c06c91167cc54884500ab72f403fca128dcb60db21b23c56fc95a94bc53bd6b253a11e22462c655b (by decide +kernel))
    (k 8 13 0x1572fa95ba9174a224b55f3e295aac8c456ee554ba53a5af2fa97e289e4b2281bc454addd29d2d72aa5aaa0dcbc95ead881a2392c8a06952b774a8041d2d74b8a15a960db21be7915bf256a52f14ef5afa6b00023351ab1956d94456fd06b72b765e4ac88d5c2d64a14a5a33aedb2828011d6fc122c56d6ff2f112562a47a551b05ae554b6505a23adf8adf4b77bcd8272f695b6582d64a14a5ce7d44b3045a3355b9eb8cbc9582db1be3900b4475bb81a540a11679138a80d22d4303ad6b956a35b1a960db55cbea56444352f55f1c8115bb25b014a58aa50706690d4305acab781b (by decide +kernel))))
    (s 174 (k 6 9 0x1b2b4a00e80db97b4ac8b560688e4b81a54add8aba91372e405546c16be4b13558150ad4b (by decide +kernel))
    (s 150 (k 6 9 0xb5f2520e6863971bab84afd7ce092045c948c1a65f52584ad537495553d6bc60a45dad091bab84af03749f5f1c80db64959a64b7491739b (by decide +kernel))
    (k 8 13 0x2c68e6db5f6066f97bf132919934cd6e9282c72a7c84a925a7ea45c648957cf20456ed94188916a582a860b5e06e3247f9031c80698e760ed320172354dea75274b4dd2a4a4e1755074344b8cb6fa4a9ba91695826f325f79d5ac7320456ee554b6592fd48b9cdb2d6fcf3614b1daa720b5bcd0da34d960b4ac54c0911781b1c9152a9771d3bdc505ac164b0da95e37192a848d5364cc1915bf064b7522f56c2572aa5aa88915bfbced6e4acd325910cde0614b9cdaa88915bf15b79b2f2560348b95c06b6352f03779d93910282c8e4bd5b09592d852d53745b (by decide +kernel)))))))
    (s 144 (s 3 (s 174 (k 5 9 0x10df122b7e88958ec699f476369f3a95311d299c544b5ac94294b (by decide +kernel))
    (s 156 (k 7 12 0x32d6fd1d1ba98b18a447236e75de52d3245249520336994ac6468ce321b42845c92addfef3296a9ba1a796a52ed56b7531631488cab68c6686a036dd1968c8c99fab2de6fd6408add82d0a117634cf25caa96e5b (by decide +kernel))
    (k 8 13 0x3cd74a937142efb53ae92b448325bd78559182c92567cef3b2704c822ed295bad298e4b15a0a5faf9c8a4856c8f06a92c2567cd536435112b1a24cfa3b5a00476354b21aa488958d1d18a44619b44c824a576354b466887775b1e8a488c54c07746c7a2922306d927ce94536468ccf990d525a25b1e81488ed43bda6c6297a11e2670a68c3368929b8de6e46094acd54b3570b5a3372d90d45c2970ad72bc06ac6b97a11956d336a816bb5119ad8ed4cfa32674bb (by decide +kernel))))
    (s 198 (k 7 13 0x21a8b852ed612835acf2d475094188ed4ce83462ad990059a98c4ac68909adc52e492a4227f2dc52e492a4036d3245249520336994a24c8d19d0d3cb52976ab5ba98b18a44655b0da940c500932df262464ce736eb67c506aa2454f944f51c5b64ca838e964f5a2552cc75db (by decide +kernel))
    (k 8 13 0x2553d68168f0466b6321a8b852ed56ba4b508db22462c74bb65b5bf3cb52976ab5ba98b1a31788e7364351d1c66c6e94a11dcf54b55bcd276522d94d3e044ac8688d1258ad052d536cb5bf654ac8b5444964ac4d5614b9cdd16ed56ba91c32d0d96492b65225552c56d092dd295d0d22064b5552e369d5d25793ba2ddaad7d5b0a4dd52b54b8fd43823450e976f9062844996094ad191ce6c9986d5aea47141d2958e510e68b84023d088958e976097af5f191493aa5719a0a491aa6cf9e2cb9792b22064b05a0f162a05d6ed171c4b592852975db (by decide +kernel))))
    (k 6 10 0x21297c8153bc72032bdaab9c39d6fcb3c703dc7298c4ac78852c6850c7a3c6d58fc7ba4c75fbbda35c7b8a7dda895a91c030ca9c22553fe014c470a55f88c38c4c58d4b (by decide +kernel)))))
    (s 153 (k 7 9 0x1d6ce81160d5a28dc672f181d60b44604629c5bae328580c26b93a5468b231c89196f919a1992d463932ed5048cab6135c9d2a3354291d8da065933e5e0e046a0d1c023c62fbad5108580dcb739b (by decide +kernel))
    (s 198 (k 8 11 0x11f3c80ef49f0a5daa00e785ae14c8118f466b48ff6a63708047ebe04b0ff5f02535a305c2a0e5781b3b1c64191972d15ebc928d16e6948c7320cb09ae4336494719f06592d1391891956df2940c506a052304c832c99a674e8992b184d11927c6094ae72881723a2dce6c54cf25a5415b0a5d0d5265f6a49460c205c8cd3238934312d15174680d46ac769d183d53acc75db (by decide +kernel))
    (s 174 (k 6 8 0x2a67e323c5c0a88d47081e095352a1b8d8123a95050c4b5cc3c71ab19d5a5eb076340b4663 (by decide +kernel))
    (s 156 (k 6 8 0x4d8cb96e9519a8148f570f4348cb09ae4e951d2a57832e168ed1aed205c8cab71906465cb506a8817230db748c8ccb2674a2093e304a57399c9802e4745b (by decide +kernel))
    (k 8 13 0x44c92d74559baa578a614982749c709924a914344d9dd223c5f18ad8687238da757495d16d1324f5e15646ca959f3150eea56ab5a234237cc8b1ea48818e58c8d3988d76457903016e9cb35440b9192752430639466848d39933d544d8ef3af524237531e3754afd309802e4745b0491496ad84ade9d4c78ce6c8cf9aa6c12e427a66468b54947423323c19659b39d3563a331d254f1cbd2d76a1cf94c08eb2d4f455632ad8e640776533e8d95288ac779d5e2968a8559188e8b76ab7da88c39cb42c70a15ed6818f464cfd5ef21aa4b5e3b540234747ea6712a1633e74bb (by decide +kernel)))))))))))))))))
    (s 90 (s 114 (s 147 (k 7 12 0x44a97a3fa58977b4d6ad32237ca062315b4741e8d1b5bbdab4f45fae5f9936db8d148feb57285b96574741b177b5b86b5d960466936e273a31dde6b5b3ba355b36ab66c9d9b38275e21e623f2c1048b46eb340a94464341e0da69df6be58373e8d4da97f168920b58108c2b05a2048eb5c5c2e9da84e25ae74ea7ad1ad0536fa36a1198c6b (by decide +kernel))
    (s 159 (k 8 12 0xc6e6897094389f6e3f0934d98dc3169358f4515da67badab4603a2ed4aba4dd3a2456c96a4c598f3214c569532f1cfab545656c5ba88d3c80f28db78b97a341ea88e87ea94e5c8836d0d36e2dcdc7eba1d4799a40f126e6230546655df4a8dca9f9d29ad44897a34198f07290273fa86d02c4615d28b3d78906190cb316b11fab1ebb786997632510278d7cf2074615126c94d315113d198c6b (by decide +kernel))
    (s 27 (s 183 (k 7 11 0xf5026cee505343d5f474db474c98a20188d1be64751e72246007495bdc6c5ced75a1a4d1aed9d03d09f138ef6f1febc495f240b14b866e79e1b6eb12c4609d5df6afcdd50663c1e2271da6ff5bc09c615faf1e03616a5ac4b4c8918c6b (by decide +kernel))
    (s 207 (k 7 13 0x9b5e9cec7ea81e8b74888575aad0743f513db3aea7cf132dc729022dbe7a012c46936d6eb4063c1daadee79488c2b01b45c4606bf513d8f750da05b9e5319e212c36816233183256273ea80e8b74912901d15062286d35ce5b40f11857392489635ce6e15501a66ef71e23de554b11fadde830e69a198fd4c0d6f1b (by decide +kernel))
    (k 8 15 0x9b5cec78274e07a2c115beb55a0e87eb41d49205b8e103ce8c61b44f027e3add680478305c056ea99318d7ea27b1faa07a2c86d85a13db3adc02dcf2986e84b0da0588c1280c783857ca0f54474304b9c4056eab4606b9cdea8ab177b4c9b8e7948106d12c4609754198f068ae4871143f54c816e70ad326724ad635d76e15501f254aef7196d5552f408ed6ef41874cd0cc7ea99318d6f1b (by decide +kernel))))
    (s 183 (k 8 14 0x16a21144f0a21eaba393768f67308ae54741a4d7a71b174a628e88ade2e8b248139f47419a447a314e872e2786d3203db3afdceb71e33942e7598f938fde6c46e5425e363e1b0fdf43b71dadd7940c4783b503e003dce8ad41e7ded98461580d2c90e2e89144f10b5de628af318d6eb4a037e51e949698d1a2df2b4834447a355b3f8d7ee778918f32028e8370c59ed4dbc4448cc4fa4f138dc6a310f08167463b9a5427f16a439ba9d40c47830566ade04e30afd410a627d17af16bb5084b4877a705b188318d61fb (by decide +kernel))
    (s 174 (k 8 12 0x159a3c29a447a35c99dc2062c104fbb71c6097e2031e0c10ac329931ad0d7eba3540f45daa139201143c5ce23078b9c405609367af522d286b03da2813840c7ae4420d1d25ce21060c12e71015a2a7ad3de0a45a50d625b5503c380c7494a1ae9214e369a33806a8540c4679041507431549a63c18522b435986c1cc885660a0445ca448092b04a971923c8285ad199a4a9d243500b740345069c9ba5563bcf8c4066c1254a01366821d2c0d5468280625b78daa81d32e374a92d18c68a6fa81116425606233a78db (by decide +kernel))
    (s 120 (k 5 8 0x9a3e801dc0855d3b15addefc418331fad24418c6b (by decide +kernel))
    (s 84 (k 8 14 0x2b3471562f402830608568905eb4a1ad16957f48f3420646925bab83045f286df1912ab7756739d481725cae852c5295d16f3299cce46eb300e720445acdb1f5035139b868e250e1c29c64b56948c6698486233e60e9f9417074543b470e3553b3ce081be4450c10aeeb661b09bb44b6db70a4069ba98840b22f561c1852247a50d6ccf33234061925b6db81a8f513e88088b9cdc66dbe0a34c72940cdcb12bfd5465a9f822d399e74025060e933922d286b042bbad896f1750211980686d9b (by decide +kernel))
    (k 6 9 0x1eac78274ee28b4572e1b24e7a0f544743b533827c9038f1844b11e0ed629ce15ce789689ba6900f59118c6b (by decide +kernel)))))))))
    (s 108 (s 147 (s 78 (k 6 9 0xa883bec62ca91351dad854c8fc29476ac7e2d298a880a6ac1b2070bf2d140f8561ba88c6b (by decide +kernel))
    (k 8 14 0xd21443d12aa1c468e7227d91da7fadcadc68dad802ddcae868362d1f234a0f073344e1592e395b8d2381e0a07bc6d06ea231ac525587d4e8d36f1e15d52942e52059d6c386b28743ec3d7a9c3d82ae161c1c57294ae2b6b285b1d0659f2ceb51be488a73261ba1a0dd46b62e720b954770018b046b0a6acab78b678adab0ccb151a60a30580964ae7dad57561e03acc69b5cf636969f6054bf0a20cd3a711d0d99c3e4c7b3c1d49dec312f32c0cb053bf49476ba7b540e18bc0630dacc438ae1d058d5858b28dbd48ed768adb06198b43d96e5aa23a1a33 (by decide +kernel)))
    (s 171 (s 138 (k 7 11 0xd59c81dd56f71b16098c1857aae500163582034f5b7c6a44b4075b0f55d4002adee362d111830a0cd525790d7ab29ea42023ad861fbc533d41e469b38360259e5cf2963e03acc6ccf970f6ac313d93b465a83ce1f8b11d64ae331a33 (by decide +kernel))
    (s 84 (k 7 11 0x1543244dbbe4d3af5a69bdcda81644c867905068f0b75a06207a436f96d605c265c57899c568ba18d5e37b0a0e0cbcaf92d459fc2c513eabc53ad0bac92e51568af5e65ab84e836a8c1c5655bc58f081ee25277b0ccbc551d122e2c36bbdbb4dcc4b870f3a7063154022861fb (by decide +kernel))
    (s 120 (k 7 12 0x458f054240c56aa1b5a178ab7ede090fab84e98e65ea7031629d605b6d55dad57010dc6634cec782a1202e48bc16d685e2adfb7a22087d5e299688801ca1981900083c500758178b61a1de1dc61fb55856081b3be9509eb15c3d83a2af53f7a087c8eb8ada8568f0b802e9568c6c5956ed48bdaa53a388d4a28e55abf2c51035b13 (by decide +kernel))
    (s 165 (k 8 13 0x18b678aa8e1c0e732d72a434ab7c2dc629d663256153f25a1dc012c54efb0eae2020e86ea0272e363c92e7106306092a002c6b8db23987390ac36c521f3557a1e9363c5c1d7432ad864cec7a343ab0ca171ced1176a143080c981719a382a8dc62b87ca32d19a3ca25e6581964924816a3b5b1436278b67e387738d30518a9960b56f251a6153ba1d004b0c929d64ae331928a9d62a22c6ea0557e0d083a1b33 (by decide +kernel))
    (k 8 14 0x46680f7c513e8fb5a1f015554c7d5e25288f73e174955cb326411a1b581799a3a1c0565286b8713ad86659e41c18538e1c543cd587ac570f60ab071507878af16b3433af95ab15a38a816196ee0c31b1655bc5b3f14cbe560a33c90d43e0c6980964af7b9ea685106228709dbdc1d0668663666b97552e0d0f46c459f3ce16aa87aae111e5aa9e70e63ac9a7f01530ceb5549ac5865bbbde230614e34676a67008d071baea68ba0238544eb618235b13 (by decide +kernel))))))
    (s 27 (s 183 (k 8 14 0xc5b3c56d586658ab0518a50f871a8543b176ac312dd58f73c3b5bab1f01d663a4b9d82243bb013d4887d948e41ea88e878b67e237b860658ab05192b112a01aed58625ea8ab1780c60b948770c35447430fd838b0ecf3c8a5890e3583b5618964ac0cbc595d2d464af7aed71497202d06c3544743876f3c9d70b138c9686634670a8d2686e35511c2f24c1d6c3c51035b13 (by decide +kernel))
    (s 195 (s 120 (s 78 (k 6 10 0xd254a95180f5618a50b49c99a402a547eac38580a95196587a5b0cc52169393b1d8a988511b01a9cd8a982c88fd58775b14d92163a5a73 (by decide +kernel))
    (s 15 (k 7 16 0x42620e0b81a218aa8f5407eac304c0d3823c3032573a8e36e801fab0f4b6f93206410e492835a21f291e00061b5e66cf3802a11af55865cc3213768860a08af4816085b9345800bd59952d2e8f14eb02dd240962b71a73c76f0ca06ff243586d7159a6cbc74b21aa1821739bc5f50ac069534773f04c50ec92e3140ba9da2c2062a228775b (by decide +kernel))
    (k 8 17 0x34f2ae489821cc8310c554654009204c395a9d71fb6c2a355bb151a30c17982c3a5d9586cb98cdbbd739d234f250b5eb35c6ee3a47b51d40869af354d909e8d0eec360ba565b56dbccde3f4c567eeffe9acfdced138d6eedb6f34cbe234d7982d86dc9aa9870472a808a8c03a558b4c35c91720c1c23a2a32a00e9562d30f1b6790ac108d6c0b9e0da1cb4472a54a8c07ab0f336190cc5613469b443d2058216e4ec778ede1940de2edf15e365e2c5a5b65821739b04c60ed392d0ec95854ee002c02b1540228775bc53bc0f74907182f5664d96085a73 (by decide +kernel))))
    (s 156 (k 6 11 0x85859ea314cb9c8118f9413bd87cbe4a306259288158083a18201859f8a65e2a8e1c3b012c9588d207e8cc70b810c2861fbc4c5073aa88e14e986ea35b13 (by decide +kernel))
    (s 138 (k 8 13 0x6299f8aa32560259e7418f14cf1523b05192b012f5532c598ec764951aac463e5c0c04ba2d925412b012cc1f3ccd919ea0f38180976ae0c69cdb2e3607e6a7625dab8da31b65b38760259e4c763b6c9e703012cf263a2d925443a7e2b73b212f14ef31a736678a679a403012c572f60a33c9a549a331925472e012c94c6c28b6c9872fb232d41e5b38360258adc4eb70634e6d96ce1d80962a633e61fbc56ee69b2f484f3250790ce8cc6c93251a9c3b012cf263a2db249580961932d41e4c763b649928d4d9fa425dab831a7345cfd4c932cf9a33 (by decide +kernel))
    (s 165 (k 8 15 0x216167be6084b1551e2b670663b5b082864ac155c20ccb9c99282512cc4343c4c98745b6c82815118c4a95050c33090ccb7261943d1eae1592259960a59d2f29c67cf16cf156065e2a8dc6c0f5a9d8976ae0c74a6941d0eeb6c91560658ab051c3876025e29de4ae3da31d2ba507436660b0b3f14cb54b051f2a0c3b012cf2c3018d728704eb06c7434668a6da1b9c02a88ed5878a35b13 (by decide +kernel))
    (k 7 11 0x790acc8d62b4569d6c31db8a64e872bea35ba9dec305b8a64e8763b95ccd90d7088a1dab0e8b6790acc8d76ac3068775b95f51ae85ab0c921b44b318b437272b0881ae1a1dab0d39c2206f0a15aac61c343bade237854343b561d16c8766355305faab0c9912247d255cadc9e222862a9644aa615986db24ae8b74b8b1cebd0c49cd546980568858bbada33 (by decide +kernel))))))
    (s 78 (k 6 8 0x21555c66155bbd908ed5878a35a399d271ead1c470a89d6c324890d739bc5a3aa547e40b5634f1b (by decide +kernel))
    (s 60 (k 7 10 0x34aab8d548ee405f5664cb458f468756d9a0e31c9975521d65cb55dac0b25ca32e976c9d213f162706350644ac427a831ac798d9265d8ed068a813b30da84fa8c93992b013d41832a2d973 (by decide +kernel))
    (s 15 (s 120 (k 8 17 0x2cc26206b9d00b819d8cd20d9510c5547aa03f56196411a704386064ae751c6dd003f561e96d13039486a006ab0cb99661818a8821aa547aa03f561e66c3213768860a08af4816085b93c76f55dbd037f925dae2bc6cbd221aa182165984c40d52a301eac3c6dce6cd3d9b0c97e1d605ba6289486e30532cd6e14111fab6c8a58685a7311a87c385423592d52618a88a1c3870a846bf55261e2b811430cdb658022908dd6eed4a762940cf583122a4ab6da798adc601b54a9d29e4d4340348e01820c4b6690502dc197562a164ceeb65945468a0818234e087aa032c8275fae8d8751b (by decide +kernel))
    (k 7 10 0x2c2cf3cb77c58acb12f16ee936cb31dd7438e5e03272b6143150242518a76fc5b2d08cbc8e81d122d926207aac3518a679a403012f15464a635c31663b1d9a5809f6ae0c6a3338b659969cc92a0944b2531b0a2d973 (by decide +kernel)))
    (k 8 15 0xc6a1fd503f2e4400b703b5092465b6448c5032726aa8443faa03e48016aae39ca2d1a10ccbbada0d122110fea81f9725521816aae30523e09098b259969ccc6a1fd501548e0582b8dd364e9222199751bc440de1542d58745b05859e2aa3c57065f2c38360259e61c198ed6c6227b88083a1d2ec16167e2b773cd9625ce5bbd1770596633487329850c550809461942c5b2ccb9cd8ab033c15828cf38180978e9ed58b31973 (by decide +kernel)))))))
    (s 183 (s 15 (k 7 12 0x42b0b3e535902c6f87038ed5030ccbc52571a8e73a7620632cc7223741e0c19da010635a2ad55e8784eb61896bb51bb0ccb033d9814d4915d647605a1dc6a88e87089f5c6c7aeda3a1d5447a34513cef61a2a9df98a27a0f0663 (by decide +kernel))
    (k 8 12 0x156a81c3d83a2ac950165458debe4a01187d49d715aa850d3578c225e285c29c70b831b178b67dab1ccb25738d30519e707ad90d7593a618970e1f6f70796180eb31fe495eb73b079b34d487bad97239076b5869c47436664abb40a868700ea871aed5030d936a25ae6862309acdfa809587792ed679c02286632cc51d61d882af6fa5eb114371a334546b551e03c4c52686e395a02349be4c3c51035b13 (by decide +kernel)))
    (s 84 (k 6 10 0xd5f5a8f5e0444c86590ce8cd37593bc130834785aadab0f95f88307158281ea0568b7cd0c55819795a2b911e2a0d0b (by decide +kernel))
    (s 120 (s 186 (k 5 9 0x18b8ae02b91a3c2a68ee7e2a65cbb5d4edd4c22b811d0ec540f6062070b81143 (by decide +kernel))
    (k 8 17 0x35387edfe9066d10c14115e902c10b91a4457826069c10c57141c0c95ce34a39501fab0d1257a30305c0d10c5469472a0325ab4c3c6dbe4c819043b5e84443e523c000c36bccd92854235eab0cb986426ed10c14115a2c7816960b042dc9d8ecb3889cc0d10d141031551aa4070a8313ad870f9f87edf0c5783469d78110f4816085b93449941030d264044329a95c150e34e08558797b5e66d11034c0b9cced1516065b48fd5e2b92a48bc5326891a10c0b0532dd24b15aaa0620a21b8d39e3b7fe769037f921ac36b8acd3659e40b4b05821739b (by decide +kernel)))
    (k 7 10 0x193cae21619979960a325c46b23c181a80109dec312cb277e86ca0c1c24e9c3166304030b3f961c1b012fd74f81818f151d289f32c3181a0c171d0e18a558adae1613bd8765a119739b (by decide +kernel))))))))
    (s 120 (s 147 (s 78 (k 6 9 0xa9864d031035cd81bd46b91bf944655ead1e1408389bacc68c6b01a644ffbcdf61c2b54068827c94b5dab4fd9a9991d6c3 (by decide +kernel))
    (k 8 13 0x4b9d00a80856bc2c97ef6cb566935ac341807add4ef63bab50d60b00ce83858a735bb34c5403d19299cf28e0dc7e3852a5009e2c6f34d071d8fd4ebb8153043a50a0192957cba0e9862315f5a023300cad071c3871a3190c56812f8d06381f2a8c95ce2011acabc6ce87048918d18dfab458500e554f5a7bc45ada80c468d861fb04c2b7e17087795c0acdf20c52d2a15adeb753bd8eb91ac16019d071913d03100f460ae7f18ac29528e21aec6aa4006a9d30c46cce1340f2e385e96ba4daa00e695da8a98c1a283f18ac5e54d474231562c099a19640fe21aec655b (by decide +kernel)))
    (s 159 (k 8 13 0x69016a6370c7c288a2e3215d32c798ff2a7bf73bed58b71dae8119e4f263a4b1ee341d0c86b9781401636c1c8f036050d4b71a4db9a41077423847fa87c489b9349b4056ebc5064349b40ab553bfe8b274b1a8cc78349a2cc0e75cdd38118560fdf0a83b2a2e2e4a0e22c88d6bd511ab73fb3c0c16ab055d2a8c0b4cd0e5bf06343f5da2c3a54eec6235cbc2c46980655a3318d7593a9500935338341bd70a74c4ed44609d3a80f46c3 (by decide +kernel))
    (s 171 (k 8 12 0xd5b52aee90a68287295ceab920c0b1ad1438e5e56800caa5438e5d46a034c240190bac464a273cfa871cbd8f76a078341ca41c119f2d1fd7889c38e5c020c6b12dd697450d069334ee91af43b8efad034da0d8b3da872caa6d89ea5903e9cb9b170a22c6ab66736456a813ddc6cf6956d58d6ea870c9d047136c41f86c0e2cebc198db689ec3f7a3fa5ef91d44c582db5ab823fb34c7599ef240cb07f32405d055bc44352f069b60524401615b8ed654022ad2920deb1537c140132e7305bf04fd675b13953da87c1a668e2a144cceb1182434eb05fb00ed6d7cbfaf46c3 (by decide +kernel))
    (s 27 (s 195 (s 78 (k 5 7 0x993c98dce5911e2606b95d51acf34301a8d32e24b4c3 (by decide +kernel))
    (s 33 (k 6 9 0x2d79610e695ba87743807ae101a3152531f8c94cf081e99318d742c7ab63962b460e1581d65423 (by decide +kernel))
    (s 132 (k 8 14 0x47174f25eaa970e8b0b5c2a560ac0460be344aa0064c5d00ca6a8c161ce6fd70f7af0950ac24b953beef3656b3045a73c552d3c2c9e891763a5870b5ac15808e14a92bf175b29aa78055aa0361197a45692b46d90e1500b1e288fc5d6e93195ad1b64385402c78a23f14bb055bf0f7af0950ac24bc5bbfad1822d3981ee10ee97fabd7eaa5a38ce2608bb1c29060231512f1896d1300828d501b044c020a1101eab0d399e42a5267c1e3f9318d7aac3a5d973 (by decide +kernel))
    (s 15 (k 8 15 0x47123ec7aaa5f2b05af9449c2564a67f18280602344aa12cd8e07aa03a55af0a3058739b0532b585bd63671011dc25ac8b8561a7b0224b7570959299c95c7e34e7aa8952b1c256b75709592d033f8c8691c03011d76dd4c50fe06bd71e50d1a773b1513baa578ab5d4ef55d6c7038ca1ee4228775b454b4f891ea56346946b60b5bab84ac94cfe3a50ee544003011986c86a5feaf5a2b4a5a3c7952b5a52b19299fc7cb39d1f2e0d808c4b64348f002a4384c40c56ef161851eab0c8691e00802458a384c40f55869cd120054868a081fa9851b0aed973 (by decide +kernel))
    (s 138 (k 6 10 0x11257a36741031521a2a3e50a01b08540f792f8f17464a671ab1ae4a8474bb44a88f950190bca8f55040d8273 (by decide +kernel))
    (k 8 16 0x99d3f281e47aaa976384da8958d6b851521955ab0c461945aa575c2896e12b253392b8fc749d1eb24456347c62b8a8588e12f5eba315f1b6483e1c2a0163852a6023b55bf0f7ad0e9448bb1e29508ce6a10cbc799bf5c3deb43a510222ec68f8c33d7b8c542c46e4e977094bdebd746d90e152a80ec659602345ce65e39cdc65ebd746e9755ad4a540f22ec62be32531bd5a64c38f150b11dd6c23a47c3a792e9615808d6b0b0489384ad0681ca9eb1520d59f157668432f1a7303da2c21cd2f4cad3d699d1baa972a562a24608bb1a24ae3f1a2f2d8f14eb048d60c4625b (by decide +kernel)))))))
    (s 78 (k 5 8 0x8a649588c6e3d52a11d2b5081ae5689158fa1ea8d603950707aa03249d6c3 (by decide +kernel))
    (s 15 (s 168 (k 5 8 0x111bcaf15310355339e429c643446a95c6a33ca0da3e8c07aac3 (by decide +kernel))
    (s 138 (k 6 8 0xb2478a9881a2e0862a614679d003d5619648fc4c40e54068a2e321a26ef1628d8273 (by decide +kernel))
    (s 18 (k 7 11 0x10d4bed56b4cad68fc2342c7a9dc2403c11d256f85ef4af15a52d19299fc7cae3d4c742c7cb876023b1da674f0ad7494ad1f18ae235fa9118ec64aea1563153af150b11dd6e32995a7ad32b5a345c78f11bdc2a4c763c7a9c08d39a674f8a958f156b74dd2562be311a4348b2a00c04739b (by decide +kernel))
    (k 8 13 0x132f7e2fa98f46435151952a80ec64a67f1a2401060234cbdf0bea63d1a648329c385402c64a67f1ee409c08d3980d02854bd3aa8111fcb424bb1b6582d7ca24e12b2533f8c14a9808eeb62a6072440e40caa9446801d2ad785182c39cd8e4414d4aff359f52d123c5ae134fe3832a92f152d3c2b5c201c256d90e002ab19299fc65972e0083011d8ee153f4f891eaaa5d8f94c305ac552b47c6e932213143c7988eeb68a969ed56b154ad1f1aa89384498ec7b90270234e699d3ba54ac78ab5a57821a5401808e73661b (by decide +kernel)))))
    (s 138 (k 6 10 0x224af15310315218a9851ce42806c0b247a303202a6147390a01b0a8d9e5102d134fb8edbe2b7962d09aa4cbc542c1587569cf54558b0a05b263c1c30e8c6b614bb (by decide +kernel))
    (s 18 (k 6 8 0x2d61c24ad32b4f5faa0d43a97a345c78d565235b809bb5a463b1d2e003c3284eadc62a1623 (by decide +kernel))
    (k 8 15 0x18ca64bb3aad9f4296b93ad1616b85124cb8d2b2533f8cb20083011c387bd4203468b8f1f2488154106dd4399500b1e2637ab708423a5d826ce202311f4b8a23c55af0b4c887af5616c6216a4b7570958af8d39a674f891eab25d8ed6d74689a7d635ac552b47c6892bc01074b0c4775b81aa54be083e4481952658fa38d0500e956bc28c161ce6f554f5c9d2d6eae12b4414836ead41cca954076355c067f18a967abc542c4751b21a97c65eb8cad68c95cfe3c46f71ab4297e54a9c63b1d2f538c542c4607b (by decide +kernel)))))))
    (k 7 13 0xea8785150e695ae7150733f24b9c6ab770ab32da2a658d2572a2b8352d69eb753bd8e88d6035284f620182aa80d07a387019d338771f8dd4f341d4eb06634ce1c29c60a01c9412f17c95218c6bb1ee42a52d5e2e0548990f970156b9253ab9c43252ac6768bd4e1cb92d22c8073e50a0180d70818623 (by decide +kernel))))))
    (s 126 (s 147 (k 7 10 0x1a6e9ef207a9c6b94e1c29c3e23c4e073c450d73cb4a4348bdc9d0ab0db03c188f96880625c6d04299ad9ffd0e26ded6e08dc365932f0ee35d683d6c5c6d0a2d2a4ef5bd466415b8e1ace0fceb853a0e67b5869d62335a2715b00ebc480f4709d5ae0ee101993ac39c2e8f55d681d62322e06884380349d6acc66991f1a9c78a85677ad6c3 (by decide +kernel))
    (s 159 (k 7 10 0x374ee1f24815162a31ac93bf7e9e8f70f88c168df72f0a62192b934e8c77ac5b9683a192fde009494a996529756311f0dd0379a553fa762a1aed22d5bf4a99c9a6468e41640f068312f14c89d88e1b4ca8f0f134428320ac96dfaa998b84b57da4bd3277f8df988a1b8d6689cb397d5f2923d934af7a301f65f981060a0738e55b9255be82e6b5c59d6c3 (by decide +kernel))
    (s 171 (s 138 (k 6 8 0x4a14e1f13fafa85f81c37eaa371aa7442a0c6f21a47c04388c1897993da27c1c4d0ad042e8c16b0d70f99716c902c94681b589e810259d6c3 (by decide +kernel))
    (s 84 (k 6 10 0xe7298e67c2e5ec735bf7b015fac18508dc362b293bd86a315adcf7c8e85cb11430db1574f7ae46f19b4b9488b06896188c4b (by decide +kernel))
    (s 174 (k 7 11 0x43477c8d708e406c3c57225a75c7b86c469964f8d2b1ea11896635fbf1056289287ada6d011b8e72071a69a23c7170c23618e52b12dbd588c4b1ca138829d543d78b41c308dc68cda6b951c0ef91ada688f1f00710c34cf84ac502ea118964ac1efe20ab56388dc61fb551a116a078861d28812cc6a670fc5852a88dc655b (by decide +kernel))
    (k 7 10 0x3173d32f92a744036c8d6f99570d88f54e80f497223d92e54701a0f95138311896082e1b5149e232f0e0acd5bd466415daf9c94efb1acd85b089634deb1143718a92e811d6596fd68c07d9c0837502702a2788ceb61b646f95e3d0387c474af94188a1c2e370e2312c18da77f1eacd69867969a6425836049b551ade15d24450dc74bb (by decide +kernel)))))
    (s 183 (s 15 (k 7 12 0xf905b74e54403840fa2c54635ce6839f39d3b86c474b875db8711a2bd1fc44c1b934182dd3b100e32f7aadd1881ac4b2c9d0bbf1080ee9b12ba03251aa37af0e0a2d5bd466415e2d6c893d614c5b8c95cecb4df61f408cb357e8019ed9a41e225f7a01c88719d6c3 (by decide +kernel))
    (s 27 (k 7 13 0x4207d162a31bde6f95100d9ce0f9215b86c46f9114a5401d0cb374008691f0b5c9e1d070a900d4acf6953508c6b12c36973cf400b86d41961e72d95ad8b07d5466415d28e6c1138daf40e00bda441c0034deb05a7788e86e31541bf43587d02389b57e80192f8f3cebcd20c96ba957fad044df17b5b823719d6c3 (by decide +kernel))
    (k 7 14 0xf98548a94403c68b1518d7a9a0e7ca42947e9c29c3623b52a51e76ea4ab818711c2d53110d23c53a1c9e0d06b98cf97d789c0831ac4b85e3eb3a00e7457b75f3ea8ebeb149d20d8719bda2354a91ded4c4f1ba40f7970461d898096b95cadec4d32f5d851ca5e92ba0c3b00a32c7360f2072bfecd26d87366d54b0f8d4869bd62286e3 (by decide +kernel))))
    (s 138 (k 8 12 0x5c226028c3896593ad0c305c1e70e25eab0c171cbcb8312d8036c17089518712f558643b24d83f9719e7970625dada957a18661b05a6b8f970097c910c33a60b82512d802e0944b6043b05b2e3070e25964eb430d1982e286e1c4b602a4a25b021df288fcb8ed586c4cc362a4a25eab0c170336efb212f55868cc544ad586c4ce9d2ec13cb87d438f970e25d64a8969d7a1869cda689cf2e1ff551b8cf3cb8312cb30ac4cb6991d7a18751b (by decide +kernel))
    (s 165 (k 7 11 0x1ca2282661b1e387118960ab16987495bd2bc585511b8f9633e4e788e84329c388c4b3caa4cb061549114371e2e04eac5a61836f9652e788c92e315a1a652847812e0689d58b4c321df2baca5cb70c23f561d2428469f34d34cb71b13 (by decide +kernel))
    (s 33 (k 7 12 0x24b868cf871925c3527c38c93749f09474ca6faab179a66c378d0addb931512acd0d80247bd62b86cac468d3c6f91270c95866c1702559a1b024db4d12a0c1c9a7344bd62b86cac468d3c6d352b9c8d50608ce7235418126da6895060e4c9baf585e128e9d8ec170243986aba18e5698751b (by decide +kernel))
    (k 8 12 0x1e3448698aa72e3f1a242a34ce04b64970c894a7af0e324b867025b3e73905c50c286984ad10d42887143618dbd5620a1a6025b4e7391ad5a1b0d5620a1a6025bb1d82e048171436151b1cd1c6984244eb5e128e9cad102e28634c112f42a2dfc6d372b7570c95866d39ee5c3383c850d304e7aac41434c2c768dda6895060d344a8304e6d344a830b1db9312dcad14288a1ba8d60ad30ea361fb (by decide +kernel)))))))))
    (s 147 (k 8 13 0xccb87d0f4745a9a6dd69b54681d4730311e8fd566aa9d723b05d3f28db70b72f6bd54df6f5daa3a3a3c06998067a08362e7fb23a8fa913c463b48f7798c56826408c683c1925cec970f88c2b24811d7d5daf3254d78b333a24a8131a7018968903cc28c6bccd0b243852cd15faf944609d78a41e0d6689c126984875c07a32da6487aaa1206ce68d7220613351a6dcabcbc96a91b714946d469302bf182589aadd1ad267a361a27d0119d6c3 (by decide +kernel))
    (s 159 (s 84 (k 6 11 0x2a3bf789c051ee1f858f993a63b8ccbc5ccb8d476a34c5c97bed72b11830502d198da6a101eb5cb46b977326e64a590035c2c3dac4b1510cb72f01a292bd6210743 (by decide +kernel))
    (s 156 (k 7 11 0x1395037b4d11b64c9c708de59acd0b77a9f916a19303c189771dd3ca687315c774635b8d2204e56a3066305a14cc98c0e1b70eb962d269d6e375b8d807394e341ea88e862a22b3893af434603ec8a706838788c1d6c3 (by decide +kernel))
    (s 165 (k 6 9 0xd91bc412a9cc9c60ad69f545bed0d729d1293be87783319e6945283a1fb2606534a343a5b72a778312f540fd9c08344eb618a81fd6afd1810743 (by decide +kernel))
    (k 8 15 0x755bf4e88070c59e7421e3399f180c450fb2fdd0e0e8eb317911d6c3755cad647f4a2283458b1adb215a2216b4e8d1e0770c582d3c95fce9c7aa63038875cc89eb8db4d1234d9e5c683a1aa9810aa479041a244f55127188a505cff59d18f0760c0f062a202b1da278ad51fab5799c2c318d60ca4c69ea807d97e0e70683153080eb61dbec124b8cf379da1ac55c3e82d6a77a30663e5e523f94070347aa818b21a5501460c4b45aca0c2a1c183a36cf1e607267a0ceb61973 (by decide +kernel)))))
    (s 171 (s 84 (k 7 9 0x149ac307922772e8bf573c2393ad8665e670ee71a949dec351da8d724e3058b370c49f49736e70de56bd11506bdac4bb5cc8b76bc6ba48ae57618b65a273ac188dc204e98b0eb4663a1a87a4d754380b0f58d38537c1b628eb91dd2e9c4743 (by decide +kernel))
    (s 138 (k 7 9 0xdab52de6792a8dc62a818fd5b010f83f4e9596a81f6b1ac4b85c31eea8b4c76b4d5dad722cc6bd5021294c03af066359b870a45abc3274d180cf6a1e83155bdb3e36cb86db24c12d112419d6c3 (by decide +kernel))
    (k 8 13 0x540e8b239060b9ec3f3a3daa904856d16aa839c88f4689dea41275a0835585a2435deb4238d8b21ae4a149427138fd409927598ee7b089e1cc47836c9939c4056c983c4f50b913c282dcc635d644565c7d72b80df7d914e0d07795ae090e471a4c675b0e113e93f991db8d8f8da270145faf254e2464e37511b8d807798f060856e933890d70ba7c0146ff25d015f592a0dd6a7f23828eb61a2234f8214ce0b8ceb7573ba80c458d1442b2b2b5c920e874bb (by decide +kernel))))
    (s 183 (s 27 (k 7 13 0x40d302706c6ea87c8e43ba80eaba3a28d0c0e8d011e8dd686a9de678cd1c4b01ae4cf125be146bbdf4371b16d9d3f93846c6e6644348f7209e830dae41b5009623c44025f87598f065b5c3e2724b8c2b24d162a3f1b8006fd1d31618e1c3b13509635ca614468e268562a23064a83e486d325271baa0fc6c0319d6c3 (by decide +kernel))
    (s 15 (k 7 14 0x276b9713e97e8eb0e632ca138917af0eab5e98b0a71a28e8f2ac0d6eb4743aad7a63c29c68e5e8e8ec0d6bce5494e9c77933b5e35f2a3a30a11873a53bf0e677089de2381a6d3c99f47479e501573bd49089c4ba196d1ac28072ab3457eb1183e4e8dd5efc3a0c92e7158197e8319d6c3 (by decide +kernel))
    (k 7 12 0x2227b380858513d0f41d5747c9a754a6286eb4741ca4c54d0389f4311e8d56ce61d5068928683f5ab797785a3bf3a1b477adc6c5a25c6b93a06b40fa4896ab552fcceb71ba8bf6c6934eb319a44f3023c1b64c9ce15ce5968365ad096a2f2631ac542fd00973fdf8325aae49be8aeb335a0c126efc739875419d6c3 (by decide +kernel))))
    (s 27 (s 165 (k 6 10 0xe59cb87c464aa73271b24c9430c55050d0188a183601add8a4e8695388b4a52256260b58960808562f9383d55a41e65882273a33ae36aa9d67912ec663 (by decide +kernel))
    (s 156 (k 6 10 0x3944f25a6375301cc9468ab46809ff225c0c36b9c544386ed68f02a063cadd46f0a05b5bfa180fd6e3b75c2b86c96baad664e5647566d46085f8313238c1d60340e746346c3 (by decide +kernel))
    (s 138 (k 6 10 0x17079c02592d4fcc65b55953ad5057ed860b65c70b1f804b31a2c3aa9f8f158638daa41e2b18763b07d5c32871f2b13670625928f779a742ca9dab0c72ac5cab4264eb61a73 (by decide +kernel))
    (k 8 14 0x3956ea583749cb11a6b58ed4af149688e4b24e2a8c488b1563e10022861488d7aac303d8ab1e937450c2911acb6ab18643b54b8d6a5b6c76b96634c80cd33495ae4869ba94d5191625b458fa2753035eab0c1682ace86d90ac558f0a753035dae861b24450c0f679446bb5d0c3851143c50ac876aa0e8d8bd5286bb561e285625bbad8e472acf3245e28892d49a6a565348f0559e2c96a4d352b03d94d23c15678b8a2392f554b69a9590ee8b62ac7d00a446b74ad30ff3a7a2d32f6db74ad78272ca699019a6569ef4ce578b258d36cfa44b22c4b763b (by decide +kernel)))))
    (s 84 (s 156 (k 5 10 0x568f70fe2a3324da2286ab5c30b113b58966960b5240348ba9ffaa90f3a1d3956663 (by decide +kernel))
    (s 186 (k 7 12 0xd51512d5b063a1d92a246b6153b24b860ac1262068a2287aa4bea4435b0a9df2d0ec126206d342bf4a1e228607b9cb87f14cbc55180dda5a12e9687f538c68a228643b751aef7c654b8b0ca16d34c501185025c339625b (by decide +kernel))
    (k 8 12 0x1a69934d518916d5618cb6ab286d34cb1546244ae0c65b68607b24b4d518912d711b7066325b4321da2dbcead3acc19b0dba40f1a6894a92b6d896e068111eaa64624b69a95c0d0a2d70a042159824c29629b6fb4d31b5a20cdd2e5a67d549ebca24c9634f1f48964b4c645896c55819ee1b15461912e36f28f345a44accc65cec76aaebe31cd822d1cbfc08566aa2a659892da6a56e36029639b0ea604647a3978856649cc98e4b69a95824c29643ba4f8048b1c88566aa2a65d298e4b69a959a54b03db4d501912c1b04b746632e745b (by decide +kernel))))
    (s 138 (k 6 10 0xb64c9c7434385447a880004b8563fd6c7e3ca9c35b65322503c198d14ab413748fda061d6c3 (by decide +kernel))
    (s 156 (k 6 11 0x44f31ae420c68873e52ac170f928d18f2b4732e304e50d6a34c8912e8b023819e4cfa7a3d16c8450cb6c6746358500e10a0707ea20eb4746c3 (by decide +kernel))
    (k 8 15 0x38aacd4b06e9395272869ad63b52b8444978aa71222cf3ab430a446b953ad0c321d9e614450c29129435ca9d686181efd64adbee95af04e598d32033c55bd4a4869ba94d5191625be5a1ff2b0a9dc045b205a23a192540562ac7d11a46b8dac306878a1590ec558f44a50d76ac3451143c50ac0f70ae18f8511a344a50d76ac37cb00ac4b775b055582b322064b5269a95b64488f05598325a2a5b4d4ac87608325b64488b068f09d30d59a934d4ac0f745b3cd00af51ac96ad30dd50ee18f0a446b25ac312dd8ec103d1c558b0a753035ea8ad0a3ad8733b (by decide +kernel))))))))))))))
    (s 108 (s 78 (s 147 (k 8 12 0xe5cce678be3b56b90a222ae3babc695c1b0ceb2cf648f2a02f8e6a078d763b5c3be50b2f6bf86639cd8b591f9851ba5e0d891349e22af2b8614e36542ebf142bfc91286055a5dae25abccb1715aae5e59b1e658b72f5732c598ed2347b7cbc188fc68774d904eac2cb95519a96587c5a53d5a3c2a9681e628b8759953ad864cc57a07b24c6148926cba2dabccca7861913c4729d3e0618d603 (by decide +kernel))
    (s 171 (s 84 (k 6 10 0x7911a54e2d587d58ab0f1ea44e358a89c2b59ae7d511d811ac0ebe1b0dc3eb274d515e2628a52c77c81665e5603 (by decide +kernel))
    (s 183 (k 7 10 0x3555b19d128d0969b566f9f41cb6cade0425833da595a797428b11f6746b8d1260953349aad67cf06aa0545b8c96cfe725d2cf22771d5d2b570cc78a39226eb652a2147c494cd7c69530c99e298a26ac92078d603 (by decide +kernel))
    (s 165 (k 6 12 0x850cdf7cdbc17e59b8159623fbed71a2120192dda118539513a658e2007c59a82c5fa857c93a1203c92a16bc5a7ca1e0dc70b8186b170bc1abc5c07598dd454450d54c763 (by decide +kernel))
    (k 8 12 0xa5cfe709ac732f17e2c8d0bab3c89f4b0c89dc0568812a40903440113ee527780d6ac89b9361c30cfe769036085696b9b2c07cb8f1c69ab353ad334712b192ce6ff0135fc331d2b17a5098b68769783652bd9749c9ae72be1daa9d6f0adc6c34a6956a994d1056a30db2a33afb76be43ce570b82726aae4632b256188c36bae97a372b0da0dab0ca7639226a30cb71f267e5751d5e413f7f4b4a688afc2a52c39537fe8a2dabc7142e238b6b1ac0781b (by decide +kernel)))))
    (s 39 (k 8 13 0x18a2781e5401d3108d6689c8f655dd7955807b001ce576e0f53a39cd062f1c3ab311fd68bc76bd96d1e75f2e347e8ce846b9e38d066cb0e2583239864ab98bf474580c29867afd389c52c7e0c374603d56381f1615c945f0dabb9b47f1e54af08c2fa07619d7c5b0dd389e8bac701ce4069df3c5d7b25cb2bc4a16d5f0d268e78013c198d26d1f73a477fa850090b926465fc5b57c3356da04009374b7af5204d4810db6f4397e684f56817a1c1b3a58091de2a7e139cac4783072926aae57a5b1608303b4c0d51e1e696b0adc609a8d7164a25b278e63a4e9ee710597270e8763 (by decide +kernel))
    (s 27 (s 183 (k 7 12 0x1390afc76077be40fe3e235d8f132b94554bf80e580dbae95e84b4a5dc0a2d96ad056570c188fb3697bfd40909da85799e023c18277ea706c545b8ed387fbcdf2aaa7078f0ec639ea3acc6db44ec1b689f15e0898aa8e24a72a8f0e52c32678b4a058d78bc7b5603 (by decide +kernel))
    (s 195 (s 120 (k 5 9 0x11a61d7f80586976a277015dab522058b93c48b466c386c3503f65a403 (by decide +kernel))
    (s 192 (k 7 11 0x4a714ebe5b18912cae51552fe03966b7f365d1623552af87f502f430f23b14e9e24c132e6b66a4745b8d9387b3f9ed6c6976b63abc51b9559f86630da0461813795a260a3250af17e50d78d17135603 (by decide +kernel))
    (k 8 14 0x8c1227c69b688cb64980670ae5aa7c03214cb8572e676f95aeca64df3059e448cbf1f97c9882dd588cbf133b727d991f8a89305c516e479b1c0c78986e00d39a265c4895f92d7e83a8ad162c06e9e004b14812d74bf1d16c544b82e28b3572e97818c56b84a01dd6e5655c64a27ce6c98fd18047f58a9837dea9372551928d603e4b8d062b120a6e2578b6add410014c5229f1835bdc64a633af13c71a03c1a19ad031d8e9778e29d7604b3317ce44b06aa05979539623148e448db9e7c41783ccd1734e325d3fc70319244a889be2d13578a8c962fca1ac0739b (by decide +kernel))))
    (s 120 (k 6 9 0xaf9ed46a769508d87560e967b4e84ee02bb56ac4c62e4e940f22d19b0e1b0d40fcae976403 (by decide +kernel))
    (k 8 13 0xecc8fcd5ce24c17145caf072e94c7a372f474b8cb73019e700509c1058b751183042bfae5589ce60df7aa53a55299e74133251ac060fdee2142b8b6ac968814d2d2af1835adcf39c000298ada2319d729351a02c1a19ad031d8e97789dfcb6312750af872cb962314cd6668b54a9c7204fcb06e325d3ed6c757c0c649d5a2c9be2f1ed5ce409464b29c2f286b01ce6f1123bf1e3e235d8e73627214f88462912f35a3448abea04e47654c1e6748968524745b8c96cfe7b5d2ed6c7574bc3318a7c71d86294fc53e089a8c53a58f13f6cad29ca5ab94896de036c3731ac0781b (by decide +kernel)))))
    (k 7 11 0xf2279c8909c8f655f56a695ec19d053d5ac80cd4d48f6d5f176ac7b55601e037ce0f3c76b96ce847f5be4071c0f2512c954f1143b19e7475e27c480d96b255f0c5fb673ac198d5412bfbf18b857bd0823066b70f6116aceb8649259a91856e3 (by decide +kernel))))))
    (s 84 (s 147 (s 114 (s 150 (k 4 7 0x7a89fd5c624cb45c34335a3c4063 (by decide +kernel))
    (s 165 (k 8 12 0x595c625abc0c78d132b8c4b54c787bf50213b2b8c4b57818f277ea277025098ec77bb6b3617cc6db6d956986d019585d7ae431a66a079822f3378891835a2e46c9eaca1e0f43b9288cd54bb4d8f53a3c3de2246096d0d33a28bc9d9a81e2460d68b064f5650f33745be50aa5e1865b939cac06ab97a6448dc21a0f037ca8380a65406e58047ca8384a81dcb008f3f62aaa83e06a1447fb0e1008f0366a34e1f203008ec76fdb (by decide +kernel))
    (s 15 (s 162 (k 7 12 0x3c128d46a04fc86ab26cd0032907aa4190e47352acd546aae0c6578a001deec1e0946a35027e435ab94010787b8c829167952e72055bb050a472b3c0de6528d46a04fc86ad245fd003290799b (by decide +kernel))
    (k 8 13 0x91a44a01304381891ea200260876fb91b8916a2003098c8763bcae94db0d85b45b6db7c91e42d3852034d122f0ba636db769504790b4ca6901a689a81645dbee4695e89cad42aa1e11190c13103cc90da01d8ef3370a838425008f9783e7008c14080763b857035c052e582520311dbedfb66a578a57845958a4061951c02c92d5e1165629018654702f764b57997e6406441951c0b1d8a57845978a4061951c0b7dce6c36d67d78578a57845958a6739580e14491534a30db03fcb7712238535297ef85106f4c8781b (by decide +kernel)))
    (s 195 (s 156 (k 4 6 0x1a95e8aa31480e04ad258adcb2b (by decide +kernel))
    (s 162 (k 4 6 0x1291230050f0114321aa5a28b (by decide +kernel))
    (s 192 (k 5 6 0x593551865b80380197ae8a222b72cac36891102e27a643 (by decide +kernel))
    (s 204 (s 189 (k 7 12 0x1bb6b3617d16db6df24790b4f320080d3448b45b6df055a60a34d122cc37bb6b3617df32169d0db6dc2901a689168b6dbe0ab4c1469a245986c276536c3617d16db6c1642d3852034e72608b12d8670be8b6db76923c85a6891655b7ce5e02028456b8d08649b (by decide +kernel))
    (k 8 13 0x5352ad4439582b7006536dbe0ab4f320080d3c4c11607b2c86d95026433551fa6db2d32b46078a001896d16e17ca6db6d95b2435a799004069a2044593eca6db7ed24790b4d10222cab799c1e80f122e02879a3421926f0682ad3051a6ca408b51a35e48077a4188f35607bc2e84d90b4cb6a55e6add6db852034d10222f0bb6d99482d3051a688111607b2dd94dc2fdb66520b4d572f004069a20445896ca6e17edb04d23c85a688111655bcc8080a3122c66ad71a10c93763b (by decide +kernel)))
    (k 5 9 0x3320144004c10cb247e52846079901ce4c10edf70b891701403098c8763b (by decide +kernel))))))
    (k 8 15 0xd98001f39582f36a718c87bb6b3617d16db6df24790b4f320080d3448bccdd25c829f380008dfb65950020634595965440013902caef7739ba1b2aa5d86c802075de9aa28466ba3d54391cd4ab508e5709ca01deee86a958053aef4d5142335d1e7ec5fb5bf52b1a985204fb3aef4d5142335d1e66e8b66950f9caf3203e59488e13190f2ba5370b76d9946690d69e640101a688111799b351a70f919a4300237ed966028c68b2b0139bb1d8383f4563c294b753502eb760a95ca5eb91f296bc4c11781b (by decide +kernel))))))
    (s 42 (k 6 10 0x25ccb1eece9588d581d64ce12e284a58e75c568a87848d78762b0f5d2b8afc6ff840b1205858675a0dc261b1580eab8563e11ac29ab (by decide +kernel))
    (s 33 (s 66 (k 8 15 0x332ca25e2b59b5443658a9ae172e88d5018ed48edc8a24e5603556512f1582c0dfe43c4aa90e6b85cba2d56231e281800c3f64912911b4c6ca2544f9f063b1d8a492408b05321a7e40c4572cd6469cff267b64c11e1b46990c18e46b23c0d9cd8a14f960c14a13978bc791d16fd267831ca44e6f0f6ab231796ab21a6d55438821c57446b1535ba9900e172c72c0c74bbb529fd6e34c64544741a51a2bac8215f002673468e485e2f1e46f1b (by decide +kernel))
    (k 8 13 0x393276e0a35ccf8ad1633e3dac190bb2290a464a143541cb14cd39517979933ddb824784019715b658197fcb350055a205fc6b955308342cf9c2ecb4bb1cb352aed3e3b5220d011a9141a178be597335765a5d8e59ae51560a04f1b2c204fcb35004a47914314cb41c56fdb85550e6fb1541614b0543817b91a12c95d9a228462903c6f4003b4c285c53566db (by decide +kernel)))
    (s 24 (k 7 12 0x92eded247a499715fe7cb94bd0288dc8abb4f8ed32ad59a72ab2c341a160982a39b498accb6c91d0bb4f8dd4c5072d46f1e931445fd08391aac8f2e8b709e5d9c9ed2eddcb352afc08d1a0409b5228342f1647965ccd6132766735cb85e194558cd23b7009e3864e04f2e123c9a79a6420f1a4064cb41c56fdb (by decide +kernel))
    (s 126 (k 6 10 0x6728972982f33502f952316810e0b2505ab3a7cd8c7992890a3488a9ac104eb0185d0d8a23e29978b2305ca8683 (by decide +kernel))
    (s 138 (k 5 10 0x17004c314cb05828c170c2470b45e28970bc1150663 (by decide +kernel))
    (s 162 (k 5 9 0x31a220a7127c81f45091390cc68ae543c543c5f8d06195997b925608361a838723 (by decide +kernel))
    (s 150 (k 6 10 0x76ae741ed1ad9cd22dc5e43c543808bf3281d9997b901c0ab39a05fc7696a35b0329820d0b (by decide +kernel))
    (s 66 (k 7 14 0x22c819a444304ca2f445343238d3c688c11fc117e40980668ae5c34bc391a73446b9122516a1069997e3c89260198cd23b978a8719b71b0b8723c0dccd1ae67831c85363d56501a67b4e9288b063910c1e3c8ea37e933fc031c8d64739b (by decide +kernel))
    (k 8 13 0x5a64b6876c8c3285c34a45bd04374ed480ca1645dd043abdba76a40650b1c8552916f410e976e9da1db230ca1689acfc93d08763b84952d76cad790859978c4ad71a1edaa1225116d99bf085685106f4c86195521c882f0360b6df6512e84657292d69bcd3206625e8431a78a67f8aca1c8645aa91c564705a73457ca14882fd327ed197e35579237d245bd153b9c83371a35c882990ea36cab5d950b6582dd32368cbf139b (by decide +kernel)))))))))))
    (s 171 (s 42 (k 7 13 0xd5845eaac0d5f9a0cb30943a1ef5c3c9aa43d0e1c2e1061938e2bc1da42b551395ffe8c3862cd72ab204ec679c9b54358564df2aa61b564b42529b4cb9007d0e1d64aff8a90c688a4cb91c5b0ceb (by decide +kernel))
    (s 24 (k 8 14 0xb500c751bc3e3c14d647e4237ad4f80ad1c550f1bdbe47a45244dae410d0b9505ca418280dcbb4e519eeded78f2b7ab238d746b810cb8ac76f967b48e6a75e46e5e455da7c60af7967d7355ca82a0ce98a6a98e75a167cf566f7a439e66a4eeced2eddcb65e3f5156b90278e569cdaacf689cf6a0f0799e080c685b2f965ce5595d9b96e4570fa2c70f28ab0db29e390c09e365f2ed4937db9a5c9d0f385c2e569915487f9ca32d0715bf6c1e584eb8607ae4e9030ccb05e3f46ed79016a33514b8e161c8e150e07b64008e442b0c4b3545722561e52648683a1c3a78552eacec1a88cc745b (by decide +kernel))
    (s 15 (k 7 14 0x552c9033d813b8b561f564ae7b561f8f539435be7009c2bb4e1dce2b87d02349a228e62c67b62a8117ecd5133021d7c34469a873e4b2978c638644cf6b11ad56c378e758176fd5233cafe478c30c062bca6a3465c802cd2030e3425ba80c398fb3a7ccd560b03074375562d08256a52d8683 (by decide +kernel))
    (k 7 13 0x7ab9da87337872a98eaae38717cf7fb319d6ab6740cb37aae0dc6a58a8d7034a951c17eaaf33c6b418178b63079c6853870ee4472f02d516ab61a0c4b452af239c97345985cd1ee460a3709d77e60e94eb84debf868da8df68fd75f95c155071588cf69d3708bb0d2a34d9cd33c97878cab0b61ad78a99e55e57cafc418dcfce9e1da89581d788dec358755c5603 (by decide +kernel)))))
    (s 39 (s 114 (k 6 11 0x2b3f517d171d4f8a1d1ead3267e190c73ca27d1638655f28540d322a800be3b0d8a11e56085e292bc15cc3f71a95a8b6474ce03e2b41e0e72598a3a02f8603 (by decide +kernel))
    (s 42 (k 6 11 0x1b9f0d901a2bdf0975a1b88ad078704031629c3b2f1fb9319d76afc6a41b0c32b509cac6b851117e1ec7649b9cd9a8acebc5b692e78b78b42aaf87eb8a67c8e2e882b (by decide +kernel))
    (s 24 (k 8 14 0x1a9ae8f8f3593f908de997c79056d9dbde3e1931867c6bb38a904342f32271a0a05ca41fe406e5e64cf76f8b4cb116238d76102665c572b7cbdc8024c8e195769f1c222112c36864866342cf9be611043a3ea5463972061645285b910cc6f9f025c3178a4eb14f0ce6c56566580d3bccbca29d50bc5e01585c8e8b72a833265bb739ae5eab5e04f1ee729978655bae1dd443c6e1e06342df22761e59739584c9dd9cad72cd48e04f1c30750c3cb85c3ee4008f28570fa2c70cab3500aba73480c1f021ad4c341c56fdb (by decide +kernel))
    (k 8 14 0xeb088cc72b0aae72034c3f7038a8041e0c32b435d0ec92e7a2c511c58570929258603078f0ae4778a6216521588dd44f63112d1a0e060f5fe392d4c3020e8629f08409d68d71d851e2d17ab8ed50016658aa904d52717081723a57e2108a194d7057e1f4166c663e19670ee76ac5f5a0e315319d73925a4b547c7b0c72e4630184db9b4bf1e5fecb6d0e0a76b398ac1f2d175fa3622a72ac38f65a2cc5056623e480e2b1eb41c66a6352c57cf6bc381a49567c9adfab0d43b6bcc92e4195610ea366cb5c2c066b82820c0b3cd8c1d7f81480c0692d3eca8e086c061434189643b (by decide +kernel)))))
    (s 183 (s 15 (k 7 14 0x2e58f9ce9d8b009dc30eaed58fe31a01bc4277015da70ee730cb378ef4c76301a475075daaad8c4681046cd744e3314bb61c365d51cd893728d81033ca0591321e340c657a90ca16ab23abe00b3580cb61a0d72a18fc79aa5100d029978519ab96c0b94d170b1c4b25e0c0c603 (by decide +kernel))
    (s 114 (k 8 14 0x5ad0e41e114f0c83070876b78ea31cf02ac53c714e011e56092f002cc00c32044751946a418d4ab506b95e0ecd4af478e43ca5e62a341cc5654470305316bc7c00580f0f77dd8bfc815cb0602c0ca91a30f1c0b22cd28e17c410ed6f1d466a559a88cac172a28062bb2da6c04dbc10f0a76690025bac28166de0911e645b6728520391dcd0c6d1839a9566aa3dce26386431489ca7ff91a5c6e476560b946b1580c4b79930cb942a239c8a40be19b3ccc882c16852c181e7891f97845e0314e56839a0cda7321b073520c1c219aa8c73c0ab2cc5657998a019f3 (by decide +kernel))
    (s 24 (s 150 (k 5 9 0x164e64ede16825382afc7916672632b47030d0bfc9571dc32a170b94876a32e2b (by decide +kernel))
    (s 126 (k 6 9 0xc990cfb4e528c16025d2647390a4474322ee11a9572305c2257202794ea634cb8ae176fd52300d92415462a2286396ee2594dea91a73 (by decide +kernel))
    (k 8 12 0x1ae946e3c52f58a64fe423650ac66c50e74a710d0b051a190c6ed6e5ae7471ef5a911b2856291490d0bacd0f272f0f729eceb6e86f1656df3c583b94d66db2008f6734c908298a5099374cb15601b05061912a2f15571523fcb97a92bd15ab7a848110aabd4c5751b1c90060a4cb448e61291a2d7a39639063962c5e65e2c8e73787b1482917e40c45ca72d26f1c29048d39956ed3b799f8b2305c28e10025daed383192415462ac24708012e1782031e1ec154e8a25a298c3265caf0c541c8c03689448d1d9833c9cad5c7948d39973 (by decide +kernel))))
    (s 150 (k 5 8 0x1e6c15f6942aad97af84e8cb7061d0e216d5bd43cad5924860e15e8a43ae2b (by decide +kernel))
    (s 180 (k 5 8 0x1262ff29ca5100532c8b44198a50b29cbdca0150ac14186447076c38723 (by decide +kernel))
    (s 195 (k 7 12 0x299df22582c2e5d0c32a3749936916d66219966a152345dbc33e3553043062ab969b5cb6f323e4866592f0c1fcac0e52c391e06d1415b90f0a71ad4c57a7c5b283052431192509a357a5795072eeb6d932156123256025c2a0e0632e68b6942f1b90a4cb55e183f94b0e4739b (by decide +kernel))
    (k 8 14 0x22ede19f18668182183316e5396f9dbcc88b48665e2476bd391b2ed56e43c2a10ab18ad5f16ca0c1490c46134c90998d4a72eeb6ea0ae5430ca8dd2f9dacc8f96af5988665d29d71c2815c907237260a671205a184d518a728cb057237fe04572aacd62b91d46f5257ba803aaad15eb3c850d064c986d597394d10129e73c71a710b0ccb0495c72961c8d7287a1f280c5418975935dad97c38df343453acc65bb (by decide +kernel))))))))
    (k 7 13 0x2e58f8499ec09dc30eac55878c16ab03580d316971e8454b8f186c9e6bb1d294e53ce54e418133021d7c39c857e213faa908718564b497228f0c89ce449b992d2d51d70c0b4c99fe18603fcc12163ab2720dc0cd227a59bc0b21835902f2b0cb5e27755ad864b6c19ee59c80683 (by decide +kernel))))))
    (s 72 (s 171 (s 132 (s 138 (k 5 10 0xa9f232f25b42782a8cca1874b31aa7cacb (by decide +kernel))
    (s 165 (k 7 11 0x1154e9445d26ad146b5530648364f96e945f2b2c76e968a1fb592d8e3924c20c866db84430d7460b4a06546eb43cba2d8e62f32f25a9b2f12e5a5dad8e3aa984190c9983178287a390f69d74b2ccd79596fdb (by decide +kernel))
    (k 8 15 0x22572344941f2886c69a299081134a23059a7cb0ca8c528b3589192e5ae5010c731789192e5ae5010c0360ba48ceeb6e97cd97a48bb5d2e0254190dd23b6cbd2da25b0431edba476d963b74b45b0434e66db14aa90f68d4afb2d574b7edba50852e5a5d9529d10e162f32f25658972d2ed6c10c7b6299242b214b96976b60869cc99c308d0861a7f9848644e11a82d288aa354d9796e91db65e922ed64b61010dd365a48bb5ae554c20c861fb54c95952a021a7336d8641a3b910cb36582e96fdbfce94962d976b610886f943f4a4ac95282131dc32187ec5265e4ac852e5a5dad84221a7326727b (by decide +kernel))))
    (s 60 (s 138 (k 6 11 0x8db2780887eadc993b37284bf7ecf03f5156db409e364c269b844f4a35813f2d46a1f0eb94075ca81325f2f4b (by decide +kernel))
    (s 120 (k 6 10 0xd4c1e54292ad2219902e978d9629c8abc69795d6f7317e911cc95255ea50f17e978cf9c261264e0b7317e910ccb73a455aa7c6fdb (by decide +kernel))
    (s 165 (k 7 12 0x3cd95b27061937cf9417b9d221b67c665290c9011b96a50596c90aeeb6f92af1618a6d9253460b874809a89534fc579745b1491774bb4997fcb0591a455caa0f19f39573928508e55ab2501ee4afd23ad56c6ca2b6050c4906fdb (by decide +kernel))
    (k 8 13 0x3cd323e7ca0bdce910cca57c6490486eb05b2f1e21caff6c90a23daa429b24c909b2e915775bdda53529a305c3072004d42a62bcba2db2c1e134c9ee5010db3e3329489f4d965bd05329011cab9775bfcdae9e43320591a455c215e33e62b07cad85c2cc9ee748866a03aad74b2ad57c664fdbb7dfe60b73a4433254957290af1fe60b7317da74b219932a06d22ae9215e33e7e965acfd9253460b50ca870ad20272a69ff2e8b72954bd70e108c29c9d6830b2dfb727b (by decide +kernel)))))
    (s 24 (s 138 (k 6 9 0x1950b48af757062060f093c3c73190e135370e610fa580c16c3e8434f812578f2125a8d1016a8306c3 (by decide +kernel))
    (s 165 (k 8 14 0x7c9901c9305032a25006187b9b4f0c66892c9064329b2439f234d81146f35d4c417e193246592d8e3dad2220c8649249160c753105d2e0254190d399b6e1b0c35f825cd00cb0419134a22a8df204c8bbe5a2f432c39c3d0a6b0c8322bc6439624a5e38d762be8420c866dbbadb2a83206256e51e1aa984190d158f090ecb3e709c505b0d8d6d182c53e348a929a3073521b0026cbe5da5094745b0512e8b449a18737890ca1334dbe5a804cb27de288566ed501924feb431cde7c4b7a72b7098f008596fdb (by decide +kernel))
    (s 147 (s 150 (k 5 9 0x8ba4578a8805050cc10d42a9881b262b48060802541faf11d6c3 (by decide +kernel))
    (k 8 13 0x16446a5208076b638f69c190c26914140d94c8196921b0e978e03c82946594284cbf0ca620ba5c02dd0a20c868c1d52035049f0c32a45b180863db34aa4064961a2a8ca814087c383b043460f2aa35480c72c32aa5c18a2d828832187ef1b7e98c9160c649882d56cf80869ccdb621d1af04a92a4a68aa305026334d379621d1af0439d22a4a66a9981b0026cbe5ea429463db22ebb705a1487996e550f2cd8d746bc10130b54b262b0502694c03745b34a82561b24076aab63c0432ca8804ac35480c66e275e824c861fbc4e24737599544a43d3026290b2c036fdb (by decide +kernel)))
    (s 150 (k 5 10 0xdca112e9657b2b9c450153190c54c40e57c947d9310e0d860b6515a403 (by decide +kernel))
    (k 8 15 0x51b04071db034da00c30d46d1cd5ab2542419aa002643d4f851c247803951a2c35480cd48f0140023dca6ff6836b73812213352385365d22ac15400a1bc57fbc4a13059382e0c2995006eeb6195af1982fc3e4cb45b181010c560e6a80866aa32a458679527201dd6cd36b438433551b2e0619a95619b221a403c6ddad05226a90e6540ba403b5a0a44d521cca8152bc12801e36c7b6ca640c153105c287c38321a7336d9ae915ecaa380c15203b5b1e95ac190e12f982e14c999782ab5b089da7a60c863db4da65c49e91cd82d66dd4168721e9fa5c8099a4010b2c036fdb (by decide +kernel))))))
    (s 33 (s 138 (k 6 10 0x397815e2a6056c9dc8c70c86085fd90bf070d470c0eb30e0d8659b3c9588afc2ed61c1e9603 (by decide +kernel))
    (s 165 (k 6 11 0x455522346820c56b7ea4a2e190d52206a97865592d8e39a880ad4788921e069943f2428eb618649337c564a57d97e94a0569603 (by decide +kernel))
    (s 147 (k 6 11 0x10597863559f071a2e191655a3410e2b457e0b4777828b86435cd8e3f90528e0424a75b0d46a034d0c90e76bc2ec89536f1594d715928569603 (by decide +kernel))
    (s 192 (k 6 11 0x411a6572e19560a34107882db3d0cc2e68be190e97071c2946ea878182eaa483ec9bec075b0c73a94404b859a6da3c9d75e9b66b8add4afb2e1c38569603 (by decide +kernel))
    (k 8 14 0xb30c0c5440e78643350a51ba8ef5282883618e748068ae42911f143071521a80047bc7894ab7112136cb00014f53a455dd6cb2852982c26f8cc8720a0c86f36530599781cc2d1a0120c878db79be0c9d4c417835690e434e66db860f0f021c2c300d986070faf0c870b0c0636dd267e29445831182e1b6f9ac5643ccde28783a82a87810e16180bad933b55573d3ec554b458096598486235480cf9823457a88606092f0c870b0e5247b2250ad2c06fdb (by decide +kernel))))))
    (s 138 (k 6 10 0x7281fcbc179891655acdc02715b2771c3c0c64395a9a4a63bf1c351928d3884c703252becf1ca06cb385dac383d2c0689beaa010a8306c3 (by decide +kernel))
    (s 165 (k 6 11 0xaa44eaa834c8d72a2d70c864a354a35ca9c32ac96c71c10ad474a2aa7a0e06b9953ad3283618a4ca6f7c9570992f192e9603 (by decide +kernel))
    (s 147 (k 6 14 0x472fdb8e35cbc08b5e156a973ee4462b68e830bed8fd86811000ea522d8d34688a9ad70c876b638fe414a32513cd68b2502c94c6034ca1e8e6207aab37060f1051d6c3 (by decide +kernel))
    (s 183 (k 6 12 0x5937b70efdb4a654a01b4581117cabccab870e5922c35d6ad4a9ce46bad13ef864305ab44fb8e0856a3158182cd6030c324c5e49eac14ab2db25854a43f1cae9603 (by decide +kernel))
    (s 192 (k 7 12 0x47680da00445f2af32ac1054a8e830bed8fe12522d8e50066c69a34454d6b86435ce0b1c70a518ab2483e27a918d02d0703b510535294f41ae4c6c314be48fd5b2746a51888655864323cc878e54ea1c1e9603 (by decide +kernel))
    (k 8 14 0x16476c0c54463c3219a8528ff2b4249941b0c73a403e5c507071511ebc321ea547ca55a2bd050861be7480775b2ca17832460b54f8f491208088321bcd6489e638a0b32f0a9f10b468048321e36c92440c460bb4a121c869ccdb659510c0d550fc087ea248186e921a4037499f8903d288b0623058287c4c898ac8799b6cc3035543f021fa8900d41b0d5203c6d965443033521ca80d41b0c17480775b267ca57a340872aa34606ea0a920d8639d2019f36c9562878182e0870b0e5247b295d2c06fdb (by decide +kernel)))))))))))
    (s 147 (s 114 (k 6 9 0xf8ea5c88c00394aa9b310bb4088b25a0430083250502b1ae49f1121234442ad4217c30573ade202b (by decide +kernel))
    (s 132 (k 7 14 0x44a1c92d43421869c235059ab5e3480898e529caede87a8d5365e5ba748930565bcd43f6b95a12a87b562b6c8c8c20c866db95e0d7a2831af20ca8cb98a55487b4eba582d96aa47dad205b2edf60c5fb40d1c87a9b2f13a5d8ec52aa43dad205325962921b5a50d9763ba5dbf6c53e942f1314e5a59264b6c992298f73c34a86438717861565933 (by decide +kernel))
    (s 60 (s 126 (k 8 12 0x1a9042b35ae7c196748ebd4d8f53e2ca1323a083d4850ae0c5255a4759ad8f53e2ca13231cd0d0793bd4851ad73e0c5255a475ea6c639b222ec8e820f3f753617eb04af66a57f978b1b648f4991b8c53e5e2c816860bd48d077bb2525d2c53a559f40dd5e2857e4a9f16479a1cadc291a0ec766a35fb3e1501b354bd6e58a15c2b9177870969be4c99011dbed9295c6952d5ca81355908384d3f15e5de755469917c568ec0a9b252999628579fb29b6495c6952d5ca813f26541deed53b44066c8ecb33745b (by decide +kernel))
    (k 7 13 0x3f2f9f282e53d7c5fa4433254957297a0af1ea48b197d4b274b82d94c21faf8bed245b4b219932a06d22acc6f13d0578cf9fa611a82e574f8a1cd6494d40e6421c2a574b026cb6134dc579745b87a892ecdc8aad3e3b56a95027a5a0d25d2c1027e5973 (by decide +kernel)))
    (s 24 (s 126 (k 8 13 0xf346885f13a24ec68d1944969c0d5a5b6de9b25a982d86ff3045442b3663713891cde26cc69a6d956b90acd82d1e123b091bd37ca177a01305b2edf663713891cde26f13e942669b31a04d16d970aaa435581ea5030de9ea4cbf8465e08a9b243acdd8ed168e7f13e634d37636f3f6d95361b7a7491065c8566d16bd00984d22d8565e2744bb246884f06bd30cd935305b0d8a4cbad08566f27789d12fe9427f9affde7e36db6de9866c9a982d86cb242b379fbc4b246884c06db7d1265ef36f4ff3b564d4c16c36597a45197826cad32159bb1dd2edf317ea5ebc8dd74b8481354d96f98bc66c8dd74b84813b4d979fb3490510b0ef76a9da6c90c15ebc8ecb33745b (by decide +kernel))
    (s 138 (k 5 9 0x1ab5e6961270531a0e72878d78b276534dd97968c1c9586890c09a0d4592c08a3 (by decide +kernel))
    (s 54 (s 156 (k 4 6 0x64c1d42a40649f0c32a (by decide +kernel))
    (s 180 (k 5 7 0x79a85e052b527d91970c9eca0ba55c8ed41a1643 (by decide +kernel))
    (s 150 (k 5 9 0x54c1f0810cb2af18a5485a0db2c5438501392b48d1e9aa8d008a2b371b68ea2c3643 (by decide +kernel))
    (s 168 (k 6 10 0x1db075480c92c350554b2ad7a042c86f35564417e2132e978e14c94190e9765942559105f884cb45b1802992144190c3f68aab220bf109964a14c90a20c865bb (by decide +kernel))
    (k 8 16 0x8524b0d154654d9023a5064324b1d954654d902202196ee554ea9018e58654d902202187ede6c265f8860b25874643c3dc245c8f0255470b0cd4ab64e900c8691c46c0d442c35480ca87b6a90a40418384711b039551c2c3352ae150030fdca9170e11c46c0e55470b0d14ab51aa00787bb7d8ed83aa4064961a2a8ca8140878510e147264c34551954a8b7428832196ec76c1c022a8c93e186544a142dd0a20c861fb79b0997e2160b45d385438321e1eec76f35960b84cbf04b638e14036c9eba0c874bb (by decide +kernel))))))
    (k 7 11 0xa90392608c9034593c2996c32a11b474502c39a4720e978e14d588dc2026435cd8e380f20c856a35481e022f82543803a32d86a15255aaeed8264bd069a0d55ab50a351489bb00990cf9a2b5e8a35e2926c3635f82418a7c1543e0ab4b4a6a35d92b8581314811e80a034df9745b (by decide +kernel)))))
    (k 8 16 0x15116aa452b3d0a103e870e66995071c3c2d70663bdaa7c105254eb4b9542c46432561a8b61abe19a8d655ae6c71fc82946aaa7a1cf287c0637530c7856011c0e570e2795c3a9e83078f0a3ad86793a8bfc129d6964a4b632ac14b3e30b64f14573580c1868f0817c7356bd554b11b379d6e34ca1cc69978f9970a5ae96842321ae6c71fc82946a9108a74f9b1e0e1d2f1c6b2ae152123c88e060fa885241ee4df4d603ad86a3501a6356bd0490e76bc2ecad7026de2b29ae2b253a0ad2c0643b (by decide +kernel))))))
    (s 39 (s 60 (s 120 (k 8 13 0x1da645490d52559978fcee62fd2219903a455f8fcc1103225d22afc67edfb6f92af1e569f2d2df255e3cad3e5a5e7ecb3e34bcb0f65cf132f0429d221992a4abf059f1a5e459f1e56bf46106977bb2cf8d2f2c3d97399d9374531061c8e6ed6c05116e1281a286b783dd383871aa1da2776bd38182c02b54f8e1973bad8a46be45b5265b25d22ad53e322eea4cb64ba45582e978f3f6a92bccbc666e97e291afaa48b7a932daa4ab54f8f0f6291afaa48b6659b6e9156a9f1deec725465ad281873158d6d5245bbad9f3 (by decide +kernel))
    (s 138 (k 5 9 0x12b0cd7d587da5d9ee4abf083409e5929d013cb4b (by decide +kernel))
    (s 192 (k 7 11 0x7e608a952433295f18ed322a486a92ae57c6c932e977f9f0cb058cd222199273d4c1f2b48b49cc9951674886652be3b7dfa553058a473253510f8d202769d28af2e8b7f93489791c21535e36b95b4a0c86e5b (by decide +kernel))
    (k 8 13 0xed5499314e910d5255994af8c8bba97232d996e7d787a9d2cab842bc67cc53a445f32ca9c2cc81a5e1dae9655aa7c6fdb149974446d689812335956ac3e29064372dfe753058a74886a92adb3e33214f81aea982c5294d44ab2a0c09da4d34579745b24916d4996d978fa455caa0f19f3853a0afc52bf5aa4d646e375a1637584c8d06fdb14bd7d1a6405e28c99a8a50643f53388dae1f2d4a131248dcb74bb (by decide +kernel)))))
    (s 114 (s 192 (k 7 12 0x20033032a512a55c788b4c990c1505429da01c025a541e12d326430fdc2c02a50334a83c45a64c8787b29a8457a8801901caf035a08321c29540512bc0d6820c8787bb7d8641690e442a968a4722d28b30145a542508787b1481caa02895e0aa832187ee8b6190398d12211561981a82dbc745a244190e976334d264cb302468991d0a93b499321a73 (by decide +kernel))
    (k 7 13 0x34fe5460255010db200d5010db20373c086e9906a43ccd8a4cbc91a90d99e1ee67659500372432ca8012bd4432ddb6404af021e1eeeb76a098a087450f4c813e190e569786a31cd2f0cabdc8540c33d98ac074bb3553cac0cd64e8455ee613c355c083218a71dafb24301dbed14af508c0c06e4130832da63f41c321973 (by decide +kernel)))
    (s 132 (s 138 (k 4 6 0xd9320c8970e918c56ad0cb10459aecb (by decide +kernel))
    (s 165 (k 7 12 0x846b8d7e0832a35c8d202269464f968a871ae35f468416940ca8c33e5d16c523992d0b53658a5cb4b350a40432664993c920cb2f48d42914190d54c6d66db49a222f5521e96d0a7eacb1490dad2b2bad8a55487b5a429fab2edf6fdb (by decide +kernel))
    (k 8 15 0x6260cbc9695952a021c2c5e65e4b4aca143c8751b14c9213e74b4521cad9745b14c92116585962972d2cb32a8590d39ba50b1314e5a5d96e429010cb76db6490b16cb7ce96594221ba50b16cb7ce966a01010e67629924214b969739a0a34c64354d9745bc68f302464b97e972d221dd6f0f689858a286be34df305c2d8a4044d28c9f2c32a39ca06b8d599b6e111ed9284df24029aa4ab14b266b1206573a590dc83f60a8aa379b71facd7fb6ca137c900a6a9722af0f775b4524832cb1dba5a2ed6aad489920c866db6da3992d0b16cbc4c5396970b52914494190c998a55487b5a5c98ab2dfb76fb (by decide +kernel))))
    (s 24 (s 138 (k 5 8 0x311bc15c9408eb30cd7277192806182358a83874f54d960312f150f89f0838663 (by decide +kernel))
    (s 156 (k 6 10 0x5481c7265032afcf83261a804c41d520365c02461a845d22ac4b64976ea98a4a65985265b851a02351a5820f0ba2db2c9ef402591f3 (by decide +kernel))
    (s 165 (k 8 14 0xe4ca0a0e4901bcd32783261952ab52239a4720c46e101321caf97851a0d2a70244502ddaa57f0c50b1594edf245e2615cb8a1cdb8d256281d012e12449aeeb639c3c6b8d7cd305a2f85182c561e04c52f4daf2d520484045694e8b62ad932e3d860d16036868b63018f12649564259f3dcc5fa45922f891a7a18736eb2705d2e2ab37f993d0127a6f9f3cd3639c20260c57d596fdb (by decide +kernel))
    (k 8 14 0x54d901d546bca06f3426993f064c3a5a38e7507396ad9204c878923fa518bc28e52047a566c4b84270b4df6111ed53c029950670bab4dc12dacd7fb85a47b05e3853549561fb25b59854411e0280047b6ca13354014d94abc3ddd6c544500c98c8eca3921956880d56effb4620623408494268afcc9214d8639519f35491f5265c8b6648362bcf32d8a409a585aa409e335dcf09183a5956fdb (by decide +kernel)))))
    (s 33 (s 138 (k 5 10 0x397815e2b64ee76572119a98c86790a81cafaf0d47598706c32ce1fe94a0569603 (by decide +kernel))
    (s 156 (k 5 8 0x8d32f0caf842a066a14a384e98639c3c7315cae9603 (by decide +kernel))
    (s 120 (s 150 (k 7 10 0x39b6fd0e1202b5b27484ba5a7f8052ddbf9acd88d36c012f1b76b4f993a40345c296536c308d5295ca864b425e1eed5520325af34a988dc68f17b9504b31a65014b94b812a7ddeed520734a9639d2211fad0fe0096aae04a9f775b (by decide +kernel))
    (s 186 (k 6 13 0x3aa1ec380ca1e63e2a571c57fb34a860010982c30335518023dc3c34829f2957ab438f30386878a038739e20ac99ea8343bc581c3436cb001c34cf1056fdb (by decide +kernel))
    (s 153 (k 7 12 0x4227b53cd20235480d14a96bb260bf06588821e1ed14a96bb260bf0658350eb443c0dbcdf064e982c7280869cc7264c982f06c510c7264c982f06c510f0f7d9862baa009cfb31554030364ce56cd4515791d455499c182e900c16055e47515563835480ef76fdb (by decide +kernel))
    (k 8 14 0x46811e181954aa8e161aa406e9b6c8704c50ed1f189015ac7689709822a429540433205f1e36cb285e0cb06ad10d11282f0366db54a005e182158009be73265b282f06c510f336135090d0ef02505893d55864f0364ce532bf5d8c500830590e301bc52bf5d8c50083b49cd2180d91b8f036fdb79a64d4c17e07309367a07245b21fa996a9c54182b0e1821580266134c913081792c86aa604a0b36da73 (by decide +kernel)))))
    (s 165 (k 6 12 0xae340c9ceaa23353190c974840d52f0cab3cd8401503350a51a281864a499ae2f2cd97e94a0569603 (by decide +kernel))
    (s 192 (s 180 (k 6 8 0x62593220bfc83344bd111e64364a536d126a9b20678962404326719060edb2ff22454ccfe4720c8745bc4aa64594160c45150af86a0c866db (by decide +kernel))
    (s 186 (k 8 11 0x139046a73c32ac32a384440c16890c30c5686d3ee182d5608c868348e3bdacd15e95900c146b9260b51e52b409828174a74ae38873af4b24270e90531ce91ecd6c8ab12d82d7a091cb16810c164516fdb00d82d8624c16cbe5e290026940ca8c96dc69c90acdc2a842627d51a33b84a5073647b8429b2d915625b9c98348072c49f91214eb8d34432672b669ca0f29b0ab4f6b6483319b6df5a21890db787b (by decide +kernel))
    (s 162 (k 7 11 0xa9b22bdf34462068a1e5529c321865476a4a8305a636194d34cf97efc1596031591a55aa6c8078834598354143219e42a060a396a6d6a3bbeab7a7c2931c82d76c30fddad76edb49b60a39fd1b040420de168b158a4009996c150f2cdb6480174a601b05a47b6fa1e7262876c9acf99347c60b5286425b648ef412787b (by decide +kernel))
    (s 153 (k 7 11 0x26ad765b282fc1952a02186418b5db2020bf1e932c10080861fb0c8316bb2d9417e19265e0d122d10f0f72b66a18aea804ad862b468a6baa5480c3f68b37c315d50280f0f64cc16c8e068baa07061901f6618aeab1c1aa4061fbecc55503835480c036fdb (by decide +kernel))
    (k 8 11 0x2cb2407a9818e4c986a20691e642a223cc86195afe0c9b32782e0691e541e10cdb6c94a1232d90338428864ce73072a504ac36480c9500510dfb6596480f530325b6b986a112642a223cc868be0c9b3020b81af42a423cc866db64a532d9033651270a2a15f0219332c8303504ac36480ff23c2a10dfb61fb2cc3036480d82881a47990a888f321c24cbc260b32f0cb6455a24c83c2a10dfb601b (by decide +kernel))))))
    (k 7 11 0x4ac1e5546c254860ba403ecc315d50005b23a8aa8026da2aa017bb7edcced97145f0d3c51ae8e3ec8b7ca54d28c932f142ba2d9a95f2b036551b09540435480d399a95f2b036551b059a430501a8d8a32f891c020c93e3553024ff225d16d6691c172c1a2cc0280eeb787b (by decide +kernel)))))))
    (s 138 (k 6 11 0x128d2278657cac2df1c351ae5049d439c320423353190f95c1825a65ec3e790aafd88e06c9754185a06b5c1a580eb287f91d228306c3 (by decide +kernel))
    (s 156 (k 6 7 0xe5e057a2f1c29464972f1a4039495efa2531b2d10eab5a0d86ab17bd0102dac94c72b2941d9703 (by decide +kernel))
    (s 165 (k 6 10 0x1081e62aa15061c6a876ea87c3b10d40f164760f5fe0d2c1074305aa58a238b0ae55cf898e16c5205a0a7c3 (by decide +kernel))
    (s 183 (s 126 (k 5 8 0x72f02bcd5ca1a190cd546a90a13c0f926a648361aa483aed76403 (by decide +kernel))
    (s 150 (k 5 9 0x4a528af151140d4c64375300309bc4a3dce9790a502170f8d86193103 (by decide +kernel))
    (s 66 (k 7 11 0xd4af6551cac0fb2618629d201a8d8a404364a57e64e24d96c819c2d4a451ad04190f036599551cac0f133798618a748066a14abc10643a8d96655472b03ec98618a748072a63f8a4a1ae84190f1b72b2712ecb4596603978a635480e16a5228d6820c8775b (by decide +kernel))
    (k 8 13 0xa69115e2a20c1aa0a190c92246006aa35e503e49250661866b290ad5409e351e254f01161aa40639404394dfed9264a109be78e14ed6e1e6b4b30e6c8b18e23da8df22aeeb6a9f283ca83285f864997895af1bb4b31bea08321bcd93990e419c2a881059aa1e158a0c869cd15b2b4e3305f8649974b80542bc9a6fa820c8751b8495211a544170a65f8548552f8c9262820c878db19a65a29170a2a6b65126690054e5d2e0042b554190eeb66db (by decide +kernel)))))
    (s 192 (s 186 (k 8 13 0xd200a9420df2e5691c09f29a7c08591cda5339b69a115f9390d6c3ba11d04c45b54e120602106ed69664a0d6c9ba87a2c560414d93309a24dadc8882c3245cab9715fee560ea182a40684c150fc34829c2d85a5392845bb4a5073647b65d2b22ac4b663656cd394168b96d6c90663364e24c183ca6e23ca8ded624653531d07a64336dc2ea14238383c0ab0ca8cd5c2a4464394fd0283618a74ac806fdb (by decide +kernel))
    (k 8 12 0xb2c901ea60a06393261a844990a888f3218656bf83281a47aa981e6497054c862bea259805a1c166db24c1e94ca24d96c819aa400a857c0864cc72550fe44703504ac30ce95900c170c2810dfb619062d7348082fc324cb04062832198d1203196ca0b649938541c0864cca695e0c0d402438586198ad201bf6e67789fc8336cb26070592d32ef41c916436512ed901020b64e903354f505628321933c4fad94160c2db07c2458ad7a64336da730cf2af7222ae1c389e60060d1e43e76b1da4cb2cc40c124b8f143d0c97818c860a396a6d6a3453aecbf6d42204e1f2d8745b (by decide +kernel)))
    (k 8 12 0x3e56ba22505992a7c6090c7264c982f06c510c9996432a380090d8007edbe56bb260bf065888218e4c99305e0d8a21933c3d94d2bd11043649801a3c1460a64ea85b0f14c40ef7fca578ad1c86ea60060aa324baa16c3c53103c3d9f35481e02824b0c8913098a3676922de821965400458192586296201a04832193324e3e73222c18d98105caa0219b6d39eaca42bf53143ba1290a70f14c40f1416e8e1c38235d0ee5215f2a0819a50f43f500c1470c4b7abcb43b948578b03868639e1933d594e8e0ac1a1dc2c2060d0c15870dfb775b (by decide +kernel))))))))))))
    (s 27 (s 183 (s 114 (k 5 8 0x1c92f5729138568c1f843ce1fa8161cc110a4df6022f699a20d90d07f992476b2003 (by decide +kernel))
    (s 60 (k 7 12 0x35307aa4c98a74886a92acca57c72913e9b2cb7a6520230ab4b9775b1db69f3dc8cb6a9219932e915708578cf9da50fd4ec93b9155a7c70817d2d06e9013cb2e76aa9ea0a1182de201aa481ac8dc639f2b1e291613c1a1c24cb48d06fdb (by decide +kernel))
    (s 132 (k 6 11 0x153b940b9e19130e11d5227819a857851f2f02ae11248e30c341a81ac897d6cd715ae5069603 (by decide +kernel))
    (s 24 (k 8 17 0x8a0a04e15e9d668523dc2470a7435c09109953e78a1542136c8023dc247504ac30a6ca5587ef1681802c2347f12e29dbe48b7cc50e6c9321c84b849126ba5d9290623a21cc161a85480c96fa8954eeb35fee103a823dc2a8427091c29b295787b45d28a1c906c384744440cd468ab65a4d90e20c30d43262b48067ce55011c8ba2480739551ae49506c3352ad72494180cdb64365489c1c46c9cc10cd46f2ad5203870e61868b278e4d360451973b491c55c856870089821cd452f1e4fa455f661c1b0c174ac806fdb (by decide +kernel))
    (k 7 13 0x77214ca878a5cd8a5df0ea6a53c12681841906c38430496c1130439c0e5473c35182c7e01a9cce6976fdff1c32ae1abe13a8ad32879ac06a0c19861baf10f2473ab0c94e80b3003 (by decide +kernel))))))
    (s 195 (s 156 (k 6 9 0x6a57c260440c3287f1c2946b93a40c3870f1cc57a403e565e195f2a82068bc70a518280e9864a75878e62b874b0190ec86ca91383b2956e951f661c198618a7480631b (by decide +kernel))
    (s 192 (s 114 (k 7 12 0x334c92912f238406d72a8087e97a624c9e26463376b19b892a6aa3cdf264c8775b29b8f16df099086d4fd2412b44c83209341a84f111a4c0210de9d8ef76c1253c9121de010026a28b6337126464cd3234db0a93450219321a73 (by decide +kernel))
    (s 60 (k 7 13 0x1bb55305a51f3090c09a865f2c53ad91fe876c53136c835a52839b49a9402116df3e44be5158d6c144e1564e40f1395fed9220288f7d9d20a6c92af5408728342625bbad966d3e3840be96f902fa5e5a8d508813f2a2d82c8d2448013d4d969ce1ea7649dc8abc4a817d2d52f9027e5d8ece6c9dc8abc4cd7202fe5da7cb4bbad973 (by decide +kernel))
    (s 33 (s 162 (k 5 9 0xa34090906c8e69201cc9255ba9801daf9011868b76f20a3 (by decide +kernel))
    (s 138 (k 7 11 0xb9b065f86ab459ac102c180f512b9cb5edb16d6aeb444992a76bcc968d2b76635a865ec3775b54c82069f6ca06f14c01315563d334806042cb4e7891e88881fa89dc1821a87561aa6c80763b (by decide +kernel))
    (k 8 13 0x19a44191e6192a6336b3417234c9be56688f8aff7d348f7d9874b0542c299a4028426a37c8ab2c8650bf063768cbf51210ca6bcdb9ddb6b0cbc82dd41446935ab848fb40399da2ede0c5afe03265c36df5a1210c5680941763b19a47060ad0303344b82d3998d19b05be4c00dac1908cdb6d82b590d95e824eeb66db31a94ca24e160416c9d2067ea2425a64c870c5e658d504d7540a0399db27d60b4afcc8126cb640ccd754288321d2ecc6a532b2993127eb420b64e9033950065e1449ad62010643b1dfac1e94cb640cd9449fa836464c4843bad933 (by decide +kernel))))
    (s 162 (k 5 9 0x4274a9439c1d5282d233b0e10cd4ab4795a900d6e09280345027930c32a3 (by decide +kernel))
    (s 186 (k 7 11 0xc6ca56a0b4a65126cba5640cc76c2b4f4d9264c484391a57a222060b8304350037430c66c281bb20197354aa439c244e0ea0ab12c335042b05064305d2019b6e13a40873a52270747722371091719dc3219a9564bc70a518289356976552a14d86c91c90f480625b (by decide +kernel))
    (k 8 13 0x9b8ed6b5fc064cbc48ad7a7834484590dd5c18a1058ad2a6de24057a6d9426ea45bab8a105d8ec320c5afe03265b640416080c5064399d8cd23831d6838f531c169ccc6a57e6409364f1252d416c9d2066334c98d1116438cb299049ca8d5082d974ac8199aeaa0c874bb31a94ca64127eb420b65b2d20670bd415aa8321d8ee33f91262ac0199a404170bc314190e6764cd1308881a243055192b0c324348068a8b5e33f266a0d4206cd2c081a6f148013c51521bd3c5d4c0ecb4e68919ac95e6440354be4470305c426321864828c15ad0c3b1d973 (by decide +kernel)))))))
    (s 120 (s 60 (k 7 15 0xfcaa486a92acc953e31da5459d221992a7c763b2cf8d254813cb2cf8d2b4f9763b39b27722af1a569f2e6765ccb3e3cb53a58cd221e064a9ea60b0c8119335363d7139080abfdb2b829c47bece97905354956c95481342625bbad9cd8a2af169d2d53e59f3 (by decide +kernel))
    (s 33 (s 150 (k 5 7 0x2d69f2a406cae5a48423fcad2964a34c04b (by decide +kernel))
    (s 66 (k 7 13 0x1a5410858600d2a085ab0c04307512bc0876ac3018db24831560bc4e836db21e66eb26fa680173b1db299031560bc1b0c564334caf021ea546550b0c0636eb26fa680173a5ddac5f0cd665aa805ac5f0cd665aa80666eb33400b9ccee183cafaf0c87a9519542c30175b (by decide +kernel))
    (k 8 14 0x4307155ca01190f52a360a90182c01ca8c05fedb20109f4d23d9aa8600029f29578e25d6a7771bbbede6addd0da7d6dbe530c179fa4c6bd3b0d965181903551bab0d5203b1dba892e72d781b6dbf5d0bcf9449c56ec72f5cc961bbadc30720a2161aa4069cd7360cbf546b35e3830133b2e6b37150659b1aaf06ad520359a0ac10659b1aaf06ad5203c6de3895ab8dddf6f356ed16910d179baad586d936db2e78350e8d0ed1f1b28935a0c8968aab059938d5a2182f8f1b6a912f0a83f0b43344b2e763b750511a4d6ac05666b0002e733ba553e102c15808c0327484b4e66db (by decide +kernel))))
    (s 150 (k 4 8 0x568e474606546aa345030c73a403 (by decide +kernel))
    (s 186 (k 6 10 0x7ad568b9fbac288e876ebb7d4ed528206a9f1c3860f2bc087a9519532dd0c35480c99f2b005ba3e5a1dc2e954ec95040c1a182d5a00a1870e72c1c05625b (by decide +kernel))
    (s 180 (k 6 9 0x10c1d520350134c9862a0465d52347a644436cc059a43d561aa4064cc924922c18d98105d28520219b6e183a8252182d96900e161973 (by decide +kernel))
    (k 8 15 0xb37e8002d5fae841b6d34d6324e29445831560bc1b144326639838261c50219af851f2957aac31ce900d66fd0005abd541b6d34d6336d9e70f26cf41cedb6359a03464cf1b68c1c5486546aa3d561aa4065ccb285e314cb5582e5476a0c8649c5288b062ac170db7e28864cc93e20e4a4420c1c21951a8528c1618e748068aab05e2997e0942876a0c866db34952895e043d561802678dbe52bd1818a90cd547aac36dba4032e763b75b3a00560230560d5aa406393264c1783628864ce183903551b06dba4032e733b (by decide +kernel)))))))
    (s 138 (k 6 10 0x3281fc7840f1af15ad4a5048c54588db2650e1e1e1c8dc679846b859da01078312e163f043c331829800ea8306c3 (by decide +kernel))
    (s 165 (s 132 (k 7 11 0x108861ae8d082d281951aaf97bb46beab05a5142af96235288ba4d58d029841b27cb12ddd6c9327be41965e96d2e554c20c866db29aa72a43e4b6b72148086e5b14e2a172b66a2a4b7ce96596165c2de385228321933 (by decide +kernel))
    (s 186 (s 114 (k 4 7 0x6e7c0215f4d5ef843ce18ad23a0dd3b403 (by decide +kernel))
    (s 60 (k 5 10 0x29f16195305a5142204fc95245f32ca92ad5243c67cd524713ea6cb726485625b (by decide +kernel))
    (k 8 13 0x35563e5d24311caa960aa1800d1966c64b400688cc073060e8d021f2f02ae5547aac30748067cc54df7d0005ab055ad083c448c50b19b6e564e25e88b2e5b241863050fc0860099e3a7251aa1d9e4938381aa4054ee1114317ee3f6f3116ca8b5c39cb86015896e55cfb9d211c245c8370c8f4a82066a559a8528e13a618a6cb480643b84812d690d1240398e54655aac314e900c5580345d011a941cf94e31e24c92ac84b3e62a4a6fbfa356aec02b041866cb48066db21b4a44e0f2a4bc321b2957080f561446c3b4a128c4b631b (by decide +kernel))))
    (s 150 (k 7 12 0x460e8d021f29560e861caa8c0680c96a962ad62349be236080839b1192873844e7403460b6318ddacad37d80162b11b2407895a52c5601909643b7cc511774b95be5b2e91574a83c68ce54048d1e70c1506e5b (by decide +kernel))
    (s 162 (k 7 13 0xd5581c9cb1f1921837cb560a7588f11cc9eac31e8fb6da50206c768f101a6ec72aa5a30c3a441b21cae00e6492acd429476a818629d20190eed36b4874a444039924ab51a03f4813c987a9f0a318dc317f8b0c8d082d9294d548ee46009a841be5a33455b8711d1a2d8d152c152846e5b (by decide +kernel))
    (k 8 14 0x3364b1323c56b6b95050643b5a44839291038f920d90f94ab350a51eab0f14cf72f1a403fcc1153e4ab4886652be34662a6fbe9a90067818b1927c00de6ea5ca0b84cbf14bc7042b404318d8afd1bec44ac78a836c9a90dab0cd96900c8766dbb526f82f5ae58b0b0e426346ea0462858d66da6ab862b71aec9ad520321d933dcf825b1c3042bf506624868374ed00dcb78db (by decide +kernel))))))
    (k 6 12 0x6a57caa081b2a8d161cad37c430501a2fc0e41c8690caa55468b0c17480745b6512eb34860b97446b01430318280eeb6299242c5b2f1314e5a5c28522648321b33 (by decide +kernel)))))))
    (s 114 (k 8 14 0x4bd7f8450fb1c3042b44064a604801544b90d070aa206e42914190d1202028dc8522832196ecd2a3d5010cf9da4c6ed722121a33b1fb2c29041ca8011989c8170e9765980a001ae28321966000510c3c32196ec164233bad8cd3249166048f738a0c869ccb994d4491f69a9a53cd79b2332093d0e8e7d94d3684e15fbeaab424f6a5486f4c18054a0002d1e190860c00054a0d4abaa8f33210cb761991b921a33bad9a6d690caa16a4a00f1247518660e00a941a852021d2ec1612032a505bb0cc243908ce8b6337126464c66a171248d132394969326434e781b (by decide +kernel))
    (s 60 (s 120 (k 8 14 0x1da645490d5255992a7c72b612658c9c12a48664a92afc3f6ce6b91578f2250ad2cb9fe608a8b3a4433254f8e56c24cb193825490cc95255f87edee5d8e455e3c926880ad2cb9d8ecb2b5e103cc9aac1664090fc167c69791cd722af1e5f93bd069763b2e733b39bb98af4bc95255aa7c74bf39b15e445dd2d52fc2ad53e3b1d9f326e8a66da41b1c8e6e543be39813116d9281a286b7b976391578f22c916d2cb98e4a8cb5a6286b6a922d9f37c88f50ad948f769d2427a90a6a92ac4b775b (by decide +kernel))
    (k 8 14 0x2a4cbc1150a4ab4886d9f1993e4cbc58654c16c94a7091dcb018026a106f9745b7cc56e4ab87c76b8009a5b27cb3e60b7ef0404a9d614f895321c7a9b1caad20dfb7f9825490e57c664ca65e08a9f255a44395f19952eff3e1960b19a4443324e60f1390289771208f6141c99213dcc9f48abbadeed54c1639d4a6f9848604d432f9745bc0dee77327766e54a03a8abb4f8d06813cbd1b8795027e5a5973 (by decide +kernel)))
    (s 24 (s 138 (k 5 10 0x1520420fc21444e0e6b2742d22ac564e60870e9e034593c7269b0228d100ea8306c3 (by decide +kernel))
    (s 156 (k 7 13 0x215442a823da1194299536616ff684450a6ca5587ee15414dbfd85108ca55a7334aa40654e951f64b30a4cb6c3a2dbcd6582fc191a4012586a0ab1b6c983a86000aaeb6695480d4302ab1d9a5412b0c01516ed52e507e2b4d0a132fc52ed92678331fb53a469ccdb6caf5d964b02591f3 (by decide +kernel))
    (k 8 12 0x5a6d241f21d29107305322ad4680c6ba04f261caf97851d17c15280a6444ec3f2963eed218d31ce91650b82d93e5be6292b9a624d290c89813b4a8cf9a28656984d4a82fc12a032e978e08568086f3752e505f87cc5196a90a4043c6db29942987282d920ce9428b6c920c869ce153dab9500968b0c510c46a9019f336dda483e448392da4836f9a044c86cba4559aa8fd740861aa6c806fdb (by decide +kernel))))
    (s 33 (s 165 (k 6 14 0x18784a9970114094c641b350a250a41913219e42ac2081f2f02ae97071c294709d30c966a2f2cd97a403 (by decide +kernel))
    (s 138 (s 150 (k 6 8 0x42c051235870b01446d61e36c5615860d17236a718f15c6e0c4bbad8ab0068b30235009763b15068b8561c298c9488fc4025a73 (by decide +kernel))
    (s 180 (k 4 7 0x1641410365518a982192b0d5203 (by decide +kernel))
    (k 8 13 0xace3831cecd603136932dcd390cd12f6932dcd39606e737891521d3e1a2f7bbeaf2e72d391b77a87f4f9c6c0e0acec378b0123153b25ab508002eb7775b19aeb20c09365506086b90ab065b351061cb85a808bc385a14d763b04c41c66c9cc10cd54709d201c6dbbcbc61d16d944bda4cb734e4ca25ed265b9a72c0daa50a40974502196e69cb276d9600256d503839a0181b99dc224eb53bb8fc6da7d6db94890156eff243f224f4ec378d93030bce8b789214f868bdf123344971bc4db6ea760a021586b4e12f5ccb4d391a4088761b15127c89080175bbbad964131031510e460866aa32561c3a780ec7601b (by decide +kernel))))
    (s 156 (k 7 13 0xd980008f7a6b3213450a789722acb30152034551baa061d16d183caa8d16180266a983954aa8e1618a748066db6c806c91ed0814e5f22acd254a901a87540c3a2d806db202ffe14422e7c928559659303508b0c013334950a74806a026c861d16df23b646e9b232c186db4e7ca57c050ea20e986a9019f3 (by decide +kernel))
    (s 192 (s 180 (k 6 8 0xc94a648336da24f06ad090b6ab0c990c9bb260929920cc498925a64c8745b054489306211f3346004166db (by decide +kernel))
    (s 0 (k 6 11 0x549172394d51801ce91ed524b210b0a68465b22acb33981a82561b24062ac2810fb315540e0d520399d82dc44b060d16c901dd6dfb64360ea348310c9255a8f1afc61c262b480745b (by decide +kernel))
    (k 8 13 0x1da94c90662495e04326e590606a09586c9018ab0a0437edc2a7b54205c225a260846c9d2019b6c5335558152034c8109355df446a9019b6ed62fc52af44626baa5480c99cceeb25475c1d146d0a0100c0ba41fb5a5983b66951aa032a11a008635b30e9361ff95e14d82891162b1cd9b6c16af2a0345ea98c01339572e26cb00084e17d5010c2991e7c890ab12ddd6d521c839ac241b21924ab0c9051f6dd00403bbe82d37da4bcd8745b (by decide +kernel))))
    (k 4 7 0x1a95f0c0d95472bc0868b0d5203 (by decide +kernel))))))
    (s 138 (k 6 9 0x4a3489e195e8c6d120a11c0c16571c26321caf051b650207c970b61ad4834b01c265a137dbc7cc4355808706c3 (by decide +kernel))
    (s 156 (k 5 7 0x6a57c260440c3287f1c10ad46b93af510a48361b24cf7247c70e9603 (by decide +kernel))
    (s 192 (s 162 (k 6 9 0x569613a441b81aa55507b95541ae78633b21928d702add586a03180c1472d4dad46a9900cece07eda805027e4c3 (by decide +kernel))
    (s 186 (k 7 13 0x213a41c2241cd4ab502a20860b0c06820580c66996258ae16cf9ae14a9cb651262b07d476b36d624d1b0444023d3219b6cc6ca56a0b4a65b2066ca24e15f9085323c432662a0c2503106c89035c931280435c044c6710d9769470e9e03fc8925429a0d1221361b2d915625b (by decide +kernel))
    (s 180 (k 6 9 0x4d12213d204f2326f923d94882cc6a53289364f1252d416a90663371245a655864c864cd12474489306211548ab7252d4166db (by decide +kernel))
    (k 8 13 0xb5a4483da45244c7241b21f29566aa3f5acf8512b430d520309bb4b5fc18dda32cd429010c5448c434382cdb6c933d0bca56a0b4a65126a9b20666b4ba106432662919b6441f2240c1846762a44c866aa3e5e05592d5a61b2406fdb11b0764956a3407a96188d4a4122c00990c15463b52848cb640cf16869057000432678919a2a4590c1849dadd7b343d531c166db059241f2240f978156f9868643055182c354d900dfb751b09ab5fc064cb6c8082c100aa832198d1203196ca0b6499385e18a0c864cca695e0c0cd486a3b381873923e900dfb733b (by decide +kernel)))))
    (s 165 (k 6 12 0x1525e0831e3a64c6a911906e5573638644c874b2a45d544f0a20da0e064a353931c32ac96c71c10ad4709d2dea423430c933795427c7a403 (by decide +kernel))
    (k 8 17 0x117c192ac164a1569824190c938a51160c75a105c36df8a219331cc1d468108841886546aa3058639d2019a402860544a14035064336d966181a895e04307430c0133c6daa91d1819aa8fd44f10c31ce900cf996446a1e062a43510b0c068100dfb763f6583aa406a0269930c5408cbfa5e99110cb2a2181caf021eab0d520326649c7ce6445831b3ab0382dd2f422219b6d39dad15226474607a951aa7c909860394ab2522e47e57541c0f52a35480d14288461f295625b11a878388d21ea54654c1520326669048302e08990d41502c35480dfb775b (by decide +kernel))))))))))))
    (s 183 (k 8 15 0x15110854266b65c3c9315f574be5c3c3c7a91da45bc2f1a5f2d143c0680b068645a334497d54f3a0adc6a9ea11d4d5a41e073afdf31d142a83226b9416a04d198abf7fc20a515419135ca0a50268ce977c321ee44e356b4b4b4bb7edd2f8f86558a50fc1c7151015a8c95cf2a2381ca4af7d5644b90ac950c69f0924391aed12735baa960d0709d6031b0c94af6db8515d5c22798d2e123d952ddaf0f31b65c515cd603 (by decide +kernel))
    (s 156 (k 6 8 0x8d627c70caf46102df223818650fe38215a8e5257be81419298d8639c3f15cbc4578d969603 (by decide +kernel))
    (s 192 (s 186 (k 6 10 0x14b89938243eafc5a89f4bb5122d4578e1e2ca446cae30af1adfab296ad644ea21469901703b1a042087ea2186830cd90a453d58a7c6432543b569603 (by decide +kernel))
    (s 162 (k 6 13 0x2cd66840642c32a4390735b5a832195220345459ace9864cc5448c5082c53a5598d325364a51107314390d80136522448730cc0ca987960bb4a3 (by decide +kernel))
    (s 114 (k 6 8 0x42e245a8804a03a82814190c669925225e4743558b5b59aa021d2ec52d90268469918ad450219321a73 (by decide +kernel))
    (s 138 (k 7 11 0x44c222061913982182a8c324376af34b01c2411b98c001868b8ba7c82069bc4b5252fce66a0d4206db2c08013c45486f4f175303b2d39b2592bcc0f891203c8b844ee094c64350a9c50f838da2414238180d00ac10b5a18763b (by decide +kernel))
    (k 8 12 0x26e3b5ad7f01932e1dbc482b5e9e248b219a44f70601a1c162b5e6953dbc480af4cd2a109ba916aa24e20bb1d86418b5fc064cb6c8082c1c480f14190e677e9023d723831d4c3882d3998d4afc893f58105b27481996d7a12d3278d11164364a53299049ca5296a0b65d2b20672bc156b7eac4190e9766352994c824e52b5420b65b2d2066a901d4144b6b71120c8763b8cfe4498ab0066690105c2f0c5064399d933 (by decide +kernel))))))
    (s 120 (s 150 (k 5 9 0xde25c91fcaf58402384442c312cc6ed40a5e198c52048646e3 (by decide +kernel))
    (s 186 (k 7 12 0xb07155a2e7e4975daea760b8f512e877caea04838180d122d20f1c3c501a54d1e2a1c6aa770b871aa1df2ba8120e06c972114311aa009c38c89d8380ac4b70c1d44a8a786432a45030ed74f01933 (by decide +kernel))
    (s 138 (k 7 12 0x15364a95e607c48b50890dd50e6207eac3460e44a1121ea51be061b6d874b01ccedd364c95e6072250c981a2e086a35030d398227f0afc4ebf5c298dc1ad9ab180d01a1074bb (by decide +kernel))
    (s 66 (k 7 10 0x860f2bc087a9519542c3010c1ca944a8a786430586a901d8ec9389160c5582e186db70c564324e29445831560bc1b0c5643a5d8e4c99305e0d862b21ccef336d986062921a20a0d86a901a73 (by decide +kernel))
    (k 8 14 0x720791e3b6068cab8c7688c866a14a3f510c31ce900d7227f0afc50bf5ee780031928538d5554c4166c9ab1aa7cbc40c486c0020e976892bc76c0d520350134c9862a0465d52347a644434e65942f18a65aac164a158a0c8708afa88d08336709bee17eb25a1c524511b568a042163a5da2952d7348082fc192204208733b455582f14cbf04a158a0c863fd438afa88d08336709bee17eb17eab038a48a236ae14aac74bbc6dbcdf064d964c0e0b95c506434e66db (by decide +kernel))))))
    (k 7 12 0x3ad2b8400591fcae21c388cc40cd6e15920138cd93b8c97c20e063218217f885be386a33ca023ed61f0a06ec9112d2c060a0301298d86b913ae5d4072ad427b0a72bc58383812d3bc06632536e7937db51289c28eb71ae44a54eb01f59ad1fc07ab3113f0e23a9a6c03f46ea4182d6833552e7407928964bc0c70d0ec74bb (by decide +kernel))))))))))
    (s 147 (k 8 14 0x696392d5aa1aab0c5afd9bed969b7a38d016011400a7080f8b72b9bc15af551e5217c3866f35ca42c6b6ac568bb20443b244696b9faaa23a17c3f5e3d4957a1eb395a64400d8675da817ad7a71d65484b8168eee8e3bd524ca0f034d298b508ef7cb96cb7605f0f52078d763844bda9a81f42c66fad62b21ee44e829628df10ed56ce8cde3745098d5277ce5cbf9580f474ae7c542da9d473025d58277e9ee305b4c846e0b553342db4dafdb21d0c16d51881a0e36894255e7816359a68806c582ccd13f17293c9240992544d6b5b8ed30b35ccd5bceb61da80a2c2b (by decide +kernel))
    (s 171 (s 138 (k 6 11 0x236787b2d7e86256785e2604a1606149ca4c012b3aaf94422b0d2b846f608973c47e5ca828003f86880619d7d90bc56da82cd664f860ab7b16e3 (by decide +kernel))
    (s 120 (k 7 13 0x54aa4eb1409dad42194d68324b8e1638c9d380ae103dc7960aab041f00a42e974f21597a42fab54f51e4540fd143c46b49a74c34182e900d16c429d7c315601590ed15f887d4a13572920038e6ac33acd46ac608d5ad05804fb0e20c03160358ee02b2adaa51337e357be58b02683b4f863e53c3b18abf7dc80be90562963ec756cb15a5e5a33 (by decide +kernel))
    (s 165 (k 8 14 0x52c30ab3c2dd548acaaf1e075f2be446c3cb0582574a2bdb3a0e87eac7851ad1fc2bfe1b8c12480d5be1f558f03af94430f2c922495baa1e876b4762f50af1ecad745c37190ef9337a155e87451bf8357cbc2c78b8bc33ad95cf0ac3a20add5c4288c54c6c5956cd28d0eaccb9403cda08302c56e1f554b43556075f0ed68f0b176a2bf7e70c29c68cd938ae0cbe56023d78ee351c6d80c78d3012cf2e731eabaa4d719d7d93163a1b33 (by decide +kernel))
    (s 183 (s 132 (k 7 14 0xb555ec9d659b4af245c886291cc09eee36a954a1795e469b3521a23015bbd49d156aa60499e780538d36891b2240309a6545a2d8c53ac862b52bc9cb45fc90d2c18e4631edf6647e247501e2d021c288a2c56f9253977dd824521831c8c69cc53a9b2df2dcf724355b3f94a9d7a5aad29d19795a33 (by decide +kernel))
    (k 7 12 0x46680f743cc68f3abe54da018665c2c0e150017099c81556750f8b3d0f870a2763fe680e1b2856e3159bc86b042eaf43c2878df09e1b5693477a47a3f0c6ac66a8ac33ac558510564362f05cb9a30880d8b2ad9a615550605c29968b1e0d1ec7d5eaa930f25aa4aac16cf43c4ebe19e51003ba89f9c30a71a33 (by decide +kernel)))
    (s 132 (k 8 12 0x44a3f0a60cb68c574373255b89aff224d522b7c9b9d939789321cd3bd69aa50a68b3799eac2c865349395fa74b44a2f92d772db9fa60acbc4d151e144b14e9e633276aa9eab19ae9752176ba32b218f6c5305f9f1c2c8ea232d106773749b964e58aaab03ac8787bd4b77b2ca7532fa5e66d74b21a3345a344223679082c768d7452ccb421916a933ad02ab39cd1d526322cc9a73 (by decide +kernel))
    (s 42 (k 6 12 0x148ef409ba87760410babd0f0a1e37f65970f42f86d5a4dacb8d1b43e18d58d26b2d0e19a812130ceb6573c2b0e882b4cf28170a25c2c8fc29c60a51f73e3315801182a1c018d8b (by decide +kernel))
    (s 60 (k 6 11 0x6aa2c5c1e179536d550d0605c26aa8329d7c31fedae9fe451b22c41f5562e01469b0590ecdc6ea0b43eae57ab28cb (by decide +kernel))
    (s 33 (k 8 13 0x42a57668659fd5458b15a94d5e16ea794381755aaf5f02102fcbc533f140b85e19d76b57d1fb2b7b16156bc371aac668166f55162f0ba50a6271f64172fcb59b418622483aaeb3140b66bc531e280ceb0fdaac509705b095737df2d5643c5a055e474d6aa2421cb35b6427a2dd408e8d44663056e529d69649cac063db148975565a024e474d70b505ac570cd643068093966ad7d16ea74791198c9239518902e5339586301e1eeb225e9501bfc56ab21d668b94b2b8c4a6b19a47c24380e5bac2059a88cc61b486918d33f2b01a73 (by decide +kernel))
    (k 6 11 0xdb66fb4e863ae74312b3c2f1844baaf14cf124ae94158fd15483a1bae640b43be447e598d43f14cb02c652c3e19d7498511b1e09df638614e3 (by decide +kernel))))))))))
    (s 39 (k 8 14 0x76487ae79bf8754aa021229c3d070984946c8765737c2487217c3866fc50b1adab1ca5389668efe87c72dbc06bb18e5cefde8f0f1e228423bf25d29aa005bb02d5345f0cd78f619d67377227e085c2d0cad550fcae7d108fcb853500c1ab3af941a1d8f4629affc8eb9b47d5b0312c042078d629f3ceb4f01d4acb0ea04ac7531a54e868311c2b78a50f4371b176a55d6fa213acd02e47d1a9991cd701c799653ac1409b9c6ad4030f4698e4a1de23e2c2b (by decide +kernel))
    (s 183 (s 15 (k 8 13 0xea8710eae155821c6a2b1270d1c92873a61e2a1c4bccadf41c7ea178d30127359250f406bb204439d30ed6137dc508fb2043a0bc16aaad52ef86e3218a81f57385d91b0cb1be11d17aa45d1947438281e871ac140f0503dfb58dab874b52bca7695072004ee94a94311b962ba7f52aa0d8f5543e8d863e2cfa273e368b3f6c1abe198cb2c46b634584d69b5f99911851d603 (by decide +kernel))
    (s 27 (k 7 13 0x7531018f855541816aac414e3b51e68decc8eb3641fb552384276b60d37c335b3851ad28c1595996ab6704c207e298beaf52c2cf0573c2b0ccb44d67f1326dc2ccd6511e4a22c56435182818f1a8561896ea87114910e3a1c20159579e5c6a9a1aa4eb31b3385338863d3688a1b2c288c6bf573880ac14da000ba16b45d298f86e5b (by decide +kernel))
    (s 132 (k 7 11 0x12382e5e67ab48c7c935b1d2f1c4f75bb5ca8df1c7b182c594eed69663be17c7ab9582c539217e469bcca3a58d74486aa07e2a1e259931278a35d955b19d70cab555ccde756386141b453a5b16e3 (by decide +kernel))
    (s 114 (k 8 13 0x2978e15990e20f3203843b950395e64069ce978e15995c87341e640f2003c3d9a8510dca4180a5d90d11471a042b59b148e0ec070cd3b9219aa8caa72632bece500d39c347148d608578b6a8df4570e976aa34154bc34662bb5521a8700c582158235a29d2363e1956f1699611a41b28df6b912153aeab959ac36e500f169968688c1bedd5c557cb3586d01d2ef1699637d393155f2cd60a03c3db2c21404e5786568cc937390686340856b35f3559468ae1da483e8bd444ca91204d4870e7599a8acacd4539580f0f66945ea219aa8caab3351595f6728069ccf3440d0c544056291ad66d54570e97619b (by decide +kernel))
    (k 8 14 0xea02af359bf978216d5aaf1c6ac6234a8071d1619d60c2d170ac37015b64a838a901b168c0553a02e14cb7531d5e277d0e189f78e14e334b1f4aaa8302cf214e365acf907c56b84276aeccd370e94d6946cac28cb55b3b17562bb956ae5e16365b638e75835347f20d8b2ad9a58f855541816790a71be6478d9a20d6dbac94e34ddabb37ca87eff8427c39515caccb0db4ba5e575649b844f31033275a7858b02dc14d20f8ad7084dd95934df0cd6ce1594659e446d8fab12da33 (by decide +kernel))))))
    (s 27 (s 195 (s 114 (k 7 13 0x1eac7d13e7c55e87a18a880ac6b143f8e1c2c78503206b87c70cb9fab1f4439abd0f436573880ac6bb6bf00fa144b5c3856f63e8a8328d74b8a0f87390aec77eac7d143431a151015a8df18a0f869cfd58f85a2df22286ca3582158e7141f0eeb781bec9ad1608772a72c86c0ca318a7280739b (by decide +kernel))
    (s 132 (s 138 (k 4 5 0xc933d46289759707463 (by decide +kernel))
    (s 165 (k 5 12 0x3a897002b459832fa7ea748cb9178e7200cb84e29d68b8d534321e2980662b52bc9cb (by decide +kernel))
    (k 8 14 0x15448c413a99722f1c2c8ea232d10662ab9a18a748eb218ad4af272d5448c3a9178f5305a6d014465b2419fa48856869643d4a53969cd132fa7a27c60c9c8032d5487a9522539733b24f876eab9932fc457e48c1eaa2460c9aa90f4b6cd918067a94a72e8b78909a654584d318a4c86b8ad0d2c862b7c929cbbad924b690c180b48f0582adcc986d2005593191613556b359416c932dd4c193b5c6864399dba997d3ff3e34da0288cb6483344b96aaa4551e6641522c869ce1448ab459854b72c9cb7cfe6e37e92cde110eeb781b (by decide +kernel))))
    (s 60 (s 120 (k 6 10 0x2d3e10e154bc7d2c53a5e58a74bab46052a002dc767866429d2eae97669c502dc5a66b8664a9eae676296da8454d66c8372b60d36ec3254f5775b (by decide +kernel))
    (s 138 (k 4 5 0x39581242b1cf0e110618b (by decide +kernel))
    (s 201 (k 8 14 0x1a555c7f934fa100b05e1a343aba532e163e0f2ae329a41ffc9a6c0b6521c37cd1fabfc91210cbb1d8a828160bc3444baba50065ccecd2aae3059005aaf0fab32658ab29002d5786ebd582c832e6761b58124c14eff323bcccd64903c8b0da25d8edc9e28d01f2ae3a5eac53e0cbb54af1483c70dd681862e8b70b1f079571b2b978cc90c0b64b70870c17ab95eaca32d3998d9571f2817c083e2b0009d9a25c7034da2f9a1f560ab5cb32519775b (by decide +kernel))
    (s 165 (k 7 14 0x27303f36df20ffe4d3639426059e429c76b4d370d1a5a1f574a65b2907eb3e2a0bc334dbb1f321b9f9b2e081884d57aba532f1b70d1d80d01fd464e19224c521b73873930c5d16d52a7121531aa483950d538a0f848f3265b937c83118398d02dc3b334f28163fd22ce3e041bc7e8d16b84ab8cd36abd5d2e519775b (by decide +kernel))
    (k 7 13 0x1e7140b703920f8e4d37c3444bab950065aab01a03e97ab8532e55c6a3504578e1ce681862e8b70a8108c7b2f820059e429c61b50690f860bd5e64cb4e76b5d8c99084d8f1c82e56db20f8e4d36059e429c63920f8e4d37c355eae5728cbb1dc284e502e55c7c083f0dc770b872ae334d9a5c3b355ead94819775b (by decide +kernel))))))
    (s 33 (k 6 10 0x1dc89d8b0ac57023540becb109683061a9fa900b12b1b262a1cac728386d59e4df62d561366bc58acebd58477e35c36003 (by decide +kernel))
    (s 120 (k 5 7 0x3a7f50e7860b80acd36b486c1060ba403 (by decide +kernel))
    (s 138 (k 5 8 0xd9122159a2cd66b0449cb24a8b512c0709707463 (by decide +kernel))
    (s 156 (k 5 8 0x2d546a8d8ac49e266bb532d35459e74ff0631c9900cd245c385401cb (by decide +kernel))
    (s 165 (k 7 14 0x16b84b79e70f7a119e5a813ac5f61c351aa163c61429aa98f47f9d5c6c6208bcbe912560af5d4be284ca923ab778fe446ace1053075ad6b962b0a5e06ff3040c53dab831e24772a18edc4c98a90c96a17238dbc328cb7266aac520e4658f3a11c285731a3351aa163a2d84decc8c4b8a619ac876b37d162343854e58a827598c54e9280775b (by decide +kernel))
    (k 8 12 0x2b3091e2bc4c243a29ae110e5da98db224600689f3bcd72ff32331a65faa54174a75e5340cf068cdafda1d691224c06812b0c990d398a8a449daa037c43551242439ad53578acd7458223506e59e454eb3180d023003b1dea81e378e5001e63877dd5e594d516f354894ac6182c5e61ca8745b559025e13179aa09ac860891ad0dcb05c5160d1dc027598c54e9280775b (by decide +kernel))))))))))
    (s 114 (k 7 13 0x10c063e168b86862a202b1a9c98ccc285817c3856f63e8a1a18a880ac695688c4205f0fd58fa2c4450fd5ce202b651ac93599547982b700be1a739cd01a0a05a1402e19aa97352a6ca45fa4c9fe5b884f4b679a2a035eae710158a7861fb22eb28d6e55c83b64934c29b6502106d19dd6f0370b1e085608d70f8e197314cd1ad170f072c86c0ca318a7280739b (by decide +kernel))
    (s 60 (s 120 (k 5 8 0xeca0d0268785f1c2c7d9020578e367e1e96cb15a5e58a74bab (by decide +kernel))
    (k 8 16 0xabe4c9d3c8e64acf1a21286875bbc491c8b056e592576ba7e57948d944bfe6cb4a060aa0de190ca6d96519751b34aab002e55c75932c69f1c906f86aa63ab95b000cb99d8ae0d42728172ae3e041bb5f2b5c2e1cab8cd368c1dc3b345f343ead9320819775bc1a41f7632a1363d97c1002cf214e341bc305eaf3265a7345163e06aac211ac0b86afa3b10538d532306906e94d37c3a5a39e4c7d5c2d832e9768baa1d8f81d668ec414e3aca1e8ec35235816a990cb6d88374a7469be1d2e28570b5291595997a96255b1f5793b31ac7e281665d58d5f89d7c301bc76271973 (by decide +kernel)))
    (s 33 (s 165 (k 6 10 0x18894225e2b01a871502aae18ac87296be8b5c9d29094d6eb410f290a08dcba53a31b644ad4c603 (by decide +kernel))
    (s 210 (s 156 (k 5 7 0x2ca24d92249ac1a2c920354f8359198ee3b0a34c06d4edcb (by decide +kernel))
    (s 192 (k 7 12 0x286c1ef5d326b23b22c669129315806454cd28a0599193fcb7206c8d098ad029a45b8da7d234aacaa95391d44ca63566cb65ca05d0addd16d566f722af238546aaba2b531c65c1d00e67649b24af485019b289324ab7a094b3404d38c8751b355541b6db059159b719cdea8194d7c9a6c15c90b02e36d6632fd26442775b (by decide +kernel))
    (k 7 13 0x316af552a70c8ee8866951586354a24301acdaa2a48ea20501bf6ec7e63426c8c1b59886e3fcab206cae5090c0b9cb2486e465d46cd77284cf303c51232d17cac429d605aaf00a6271a73c4df62c56479ac68396d91201cad174a75a188c745b59a0ae555ba953068b248900f86d4e2a2b0c775b (by decide +kernel))))
    (s 15 (k 8 15 0x189c486e557c26fbb4996c13115c36bc30a9ae06e9f9403559bdc8abc8ea2151aaaed4c62a740399dc6d8db1b6e3761aff66b71a7361bbbdf2dcefd22a43a15bb05a028b14c6bce8b6b3712e555926809153068bc50201c24e8c775b4db4136d05650ebfdaac8ec5fa6d303ce872f34581c07bd0ebbd9e6882bd46bb9dcaab12b32b5d4ed1371f2142b769ce738a43abe6815cb15ae0e8c7aa74034796ab753135e640733bac91e69c81a2f101da98eeb7391521d5eeb359ab962b5c1d18d539403b1dce4286b842b0e8b65cc1ac893552af3583459a4a9cbd53a318a72b480739b (by decide +kernel))
    (k 7 12 0x18d5e25d668a8155643552af23a6bac951cb068b75118a7598c5528e80739752145559acd60f072d5283818d5394032e6a9911425c540aaf21aa892474d6eb57951cb068b2daa990acfd2945aa9d98e32e0e80781b0596af126ab358345b28a74bf063860e54e58a72b480739b (by decide +kernel)))))
    (s 138 (k 5 8 0x2168f5a63c542b8617c7c3aca5790d6b93a78fd51800c3 (by decide +kernel))
    (s 120 (k 5 9 0xa9b4dcdc532e6b41aaf0b1f640815c207b8f2e10a85b15c342e974fa521a0d42fab (by decide +kernel))
    (k 8 15 0x16d6a091e8134480a9591719ea15a3ce1c03281abcadce382c56829e44b4c910accc9d0d83a881b5b88b427a97079a1a9e53554798a77ea054ec8b0da42c92b2db47b1bc3b1b23b4db53b567889514343addd16c5225e685445168980e5dad660a683183a7925ce1596d4190f332374b154a2180ea360b45578247151271582aa953a29ae110e5da98c5528e80733b6512e6a826f37d534295590c112a0e58a88a2db22403d5c3f54eb31dd6e10a850f6ac130c592d456b107580d40aa7463d1e224621a1d8e9776aa362849e266b15114592406a915f19ac8cc6890ef00a8039739b (by decide +kernel))))))))
    (s 120 (k 6 9 0x11056b63e8b72e3163d07438561c3d429f2c6b859bd56a90b8514c55ea8ebb1c3068f60e02b (by decide +kernel))
    (s 156 (k 6 10 0xa92cfa50161c1468938ad93404935dae2b4c48b932d8acd7459a48b870a9cb6cb1fa1822b5fa21f163e198c36b09c98fb267b96901603 (by decide +kernel))
    (s 138 (k 6 10 0x1ab0b1b4484f03056b62c1ecadee30af15ab531dca40f41e263c7c3755a021ad100c3 (by decide +kernel))
    (s 165 (k 6 9 0x1537df5aa0325b8ad6eac788f940f01a34192d0e292287f93108c0698d1b562fd560a8530e0b5a2e0468e8ceb95c7870810d7092e0e3f28763 (by decide +kernel))
    (s 162 (k 7 13 0xd484d3bfc969ba98025270f0114309bc77182b2419c0d91de6e5204b5f1125266ae30543d0eb7771d3bfc9490f1c29c645ea5c5052f1a2fc89d550b91c4332fcd96ace1a391ec92b (by decide +kernel))
    (k 8 12 0x7e416e5fd2b05a646cde6f2f2d74ac42a15a960b508f4adde25e80a64d59f2f003c56f1cc74b4d8bc01b35d160ab18645b24c6992e6a8cbdad7f94afcc8ef36b9620a52cc68d71da41e9d6efd38b05fa48406064d598347e28964b4c74a800b22ec760fd00556203cd201809683c4c5012b1ba82b950e8bb6f1d818dabc490068b30011619d733b550db2049da74818ac53c74135c2d8a406fb21c2078df404a96a546d12a188dcb3570c911d170b1e0e8d86ad8e198c52dccad2c1a641210c0775b (by decide +kernel)))))))))))))))
    (s 114 (s 72 (s 39 (s 101 (k 6 12 0x10cffc29b3877eddcd4ac1dbc338713bf6d06c2dd695c2b5897aa07b13342f11b2b90020f8bd503b5057a2e12858313a3257570da399dd2c96a407ea9cf0ee680b3c2e8d0663 (by decide +kernel))
    (k 8 14 0x5aa387ebdc76951ab4ac5f8c46cb4c3f79bc12e198ba3c154f80dfad3a168b57dab1763a19e6ce2922ea37e3ae9e685263baf06032da7c139e5cb89fa315023c89ec111e44f8563b26df46e4e97400c4b759bc03aa2d0fe7f76331e0e16b7feb549a2d9f066369647836dba88d8ba1a0ef27582d61e2e13379dea4b5c2d5ed56a47e65a9016e3bdb0c5efcfa7da3ce154b02d36da8f31dd6a3dc39fad3eea4fcf8b158bc53f5a0d1e6fb4178b3e6a4b588c2b840f71e7116346ad811f58f01a3d11f3151523b90170b67a1c2d16a5b2b97556664aa5c0b71a25d4b5613635264325a2cc7c3 (by decide +kernel)))
    (s 147 (s 162 (k 7 11 0x4a92d31b23c54b29af44ad96eb688b466aa4364b819aa65c72a6b501f311826321f2ae4eac70cab9cf1c10ad477b4684f8f9d598245ce40884964b68f05319a85016a5a8d93f95a90386c85d25603 (by decide +kernel))
    (s 126 (k 6 11 0x42ea03554c817c394890d70e1f87a856e3c4e9e7691e54a079fae0e0146a144ce1c39a6f41f3c491dc802964be427ad0d623 (by decide +kernel))
    (s 207 (k 7 13 0x9535ea35f2f53673ac1fa817120fd6882b1529a9788d6fa2354c88c0b22d198a881ac6892b8655e3c7a53eea4e395e3e554b1192f5203190f942a074bc7c44e15a8c93aa43338252f12f978b41ba7fa302b54bc01405e35b911ccd6acd368735284cd1a7c1383d1d1603 (by decide +kernel))
    (k 8 13 0xd701af962bd5f2f1e0483056fa20af1e38d388cade9902c47caf9c0078561cc8bdcb9c40d22b5e758d8f8655a668e05c7b53eea4e3953e08d150e63218a881a0a81c250fe392778fe59aded11856a3e5e3c2699024331a3aa8788c6f12e1c0085605eaa92578d5d4c6ce579706bcf5754b9a978c2d33e26ba2c060d15012954bd6f1387304b6f1c6ab36bc2ad32274cb8cd5018c876b638e6a202b51ca89e07cbc784d322063d51bea6dd60c4b41a17a0dd3fd18e18169984c9ea4c4f952bb5f1c2668d3ec344982707a3a2c077bb (by decide +kernel)))))
    (s 159 (k 8 15 0x21ed873fab1f8ad09c2b9cd2817c386870b1f8ad09c2b05c52817c3fadd61f007b8e6b94fabad0d07c31b3a011e8da9aad3fe009e7680438963ccd4183b8c4b55c3eadc0fc28b0757ef56e540182d0501a0e86a5b4da3f5686150b4741b832e769063d0e092669c0f45ba54846aa0e86e92e5df6b63ab65d5a8cc568110dd36701a0f064a0a05ec74aa4aa41f0cc70bf64a01b45aadd3e8d1181d188712c97b2e1fd181c12b5636572237a501a0f8b25dca0726bb5d2cdc4b749964b4580c94d6c65598c6b (by decide +kernel))
    (s 27 (s 183 (k 7 12 0x7a8de2759b8713d8f2fc72b8eae5227056f02718560b6809d32e3e4a90178d9cc7c304597937dc24cb60e88ad14ccd1820d90c14a31afdc448fc025cf5c2e526c7e0891caf8e976aa0445a2434668335c007d9f46a509e6a69b001683552a78b8f963319527830ae2dd24a5ccebe8c603 (by decide +kernel))
    (s 207 (s 138 (k 6 9 0x8ad31f0b45badde077522214a2780d07836570ce74c81e3b61479f16230ae178fa28531a2a012c6b9c984c817c3 (by decide +kernel))
    (s 120 (s 78 (k 4 6 0x6a46f042be08b1e25e12803 (by decide +kernel))
    (s 48 (s 186 (k 5 9 0x25237ba54b31cbe931936d14d36cbe26bbc9968a2c4cc96e921b53 (by decide +kernel))
    (s 150 (k 6 9 0x155c18120511aa89025c6995ef0b5fb31faa51011e1ed544815c72931faa51011deed544812e3048d0c7192023b1dba82b8fd4c7ea9440474bb (by decide +kernel))
    (k 8 13 0x2f37407f4ed4940f94ab048b14653648868b883ba487a90a51955e6e8074bb460e8b74032ad4e051ba48733b7481d976a4a06541951c243460f79ba01950654640d25579ba018654642c7779ba039523030ca8c861eef374072a80195190bddcced1710745ba0186546546a80874bbccda0d9216024ce3c1aacda0d92160a48bf95d566f0f60ad5cd3fe9ba34ff5566e4911a16763b29b240943cd37ca2ce9760ad5cd3f2488f3d2d4eb3688d0b3bddb93 (by decide +kernel))))
    (s 153 (k 8 12 0x246d7ec2ec66fb759bb4e176fb566c5961b45a6462db639ea0a4786ebe007aaca448cc2680c820f3362a604a52b4233e66ae25244208384d9fc6801ca4466a6ae3250a11baf801eac648919802083ccddaa3400625ea233e763bc5ab8f0c94a1c398fd4c0d60a04d5c7864a435cb80c799b55709931f28960ab4233e787b1cf50215e3c3070b40e6d70bc48b466890d0719a1bc56311e0078db (by decide +kernel))
    (k 8 14 0x84d56bc3dea1f1c203462b406a5263b1c648710108d1d38ad09498ec7e232416846aa24cae3f5523182ad08f0f6897a4ac48b3aa472b27f1e06cf9c29508a982bd87246f4aa234018f47195afca1ee41405f158cd4c7f8543c66ab796d5202e578b11d8ee13a372140922c398ac0d121caf0f0a3e52ad1294a524034e6aa072dbc324a938c6a5284630c96d02f8928808eeb6b93ab149f033b151ad51ad4d9b3dcf96215c168e1c2879c2d2f0f546babc2c7335ea9ad10148cf1e24a01ea90d0625b (by decide +kernel)))))
    (k 8 12 0x6e5ce3911ea7a86b478b4f47ca74e35d6686e94ac180e734246a90174a63e18ed13f1f45eae30af12622a9459aa832556b75e2c3205a33c48f925201ca548868375350a02e578f55200445e3c509f31aadd88f1959aa2dbeb772aacfc60b440f167de5227121e7291aec6ea88affe0ef156663919e40e828e88d6ab443b6ce800be1ce4082b52eefb75c7d126d12c76c24581695f2890c4ac56e42c05a877a2415631522c39be47b9923320f99aa6446993271c263a5de3888f0e2c7222d19a65ce60868b4116e408b51ad781b (by decide +kernel))))
    (s 138 (s 153 (k 5 9 0x62241c0781564783034486ea4a2351cad4ff470870603 (by decide +kernel))
    (s 180 (k 6 10 0x1089e6a059289c399511e2b2a23818299719821824d486a304f1f440912c940b2db29b3e8115ff0a54ecc603 (by decide +kernel))
    (k 8 15 0x1089e6a0582e0399a95647f2895146d31c20580cb69821ce449462a4a63250a11c0e1250a5a118151728964971d2e04063a5dbae23c9552c469971baad0d64a825367d0a4200663b1de3c71a250a5a9502c469971928d0966a8012800663aedfa89c94684b85a2da6dd38cd6cf81018cf9ba91e33515e64488dfc3076030416aea4e384c64375518303f523d1e0437551cac0c14d40b3003aedc6d13c8f69a5b4c66a0580cd443830439c8928e942a0775b068bd5c64bea358970a633e77bb (by decide +kernel))))
    (s 192 (s 180 (k 7 11 0x7a82d9c8ba50511ad616995a7ad1a004b5e3c41944e5f122e942a0708f0872365ba2159a76bd386d2ba5c44647d2a2446b585b656f7aed22c9570df8f1a2063971da079172b03d490e468b59a92e1b4ac4b779f1d42a202b11ae5cab86994a01b13 (by decide +kernel))
    (s 162 (k 7 10 0x4b44f8912b3c74af4d37c6a5a2426b9344b903998d819091b2900a01257aaf4a7d248846abc02bc60dcd0e6636064246d36420d21a5625bbc8248310d120952d2806a37cae839e27a8ab1ca8cc364b48954094b9cb97812369a95b13 (by decide +kernel))
    (k 8 14 0x12d13f804904ac9699e466aa5a2b5a2515eb4abcb86f1eed9cd66e467cfd7d70b7a229570ff8c152bf4a1080a91dd6eefaf37d6b3773b8db59ae75e6b0da2579fac8b6d82b587fabd78ad117e9217495b4d0278f132a04c5923b1da2bde957970de329b233e709f57afd48b69a04f1a54ac8eeb625bc4f56e6b37a912ef4e1b459541e59a6db2b78b330d8e7aa948855c3042b8ca900c73d49901c8dc21e70f10aec7779f1d49901c8dc21e70d94082bbadb13 (by decide +kernel))))
    (s 174 (s 180 (k 7 12 0x1d319acd8a81091174bc715eac2914190c10be0749bcf8d4689c52b52464b019af2d66f105c0732a22f72085703a571c753cd5018c874a209bef5e147891e95246a614b01e36dd4081701ccd57bea6b3655cac0cb6f1d010c123debc28d1295252a84a580c4b66b599d4088b9581a855464b01b13 (by decide +kernel))
    (k 7 12 0x12d2292c52b6afeb2a0589e80f3757065aa81e144e15aad170d4b6513d10225a25409d6b1ac76831d359f2ae042434c80cc66bcbc2b37394dab4259172bc195c20c86085fc146085f0305be08b14ad192cf23414a580ef7719926af8d01e729121ae3265b282accc679038d2367e1c281e15a9745b (by decide +kernel)))
    (s 120 (s 153 (k 5 9 0xe7a810ac102e19adc3c2489199041f8d43ccb891558b12bcf8e550603 (by decide +kernel))
    (s 180 (k 6 12 0x109d1b90a049161cc5606890e5787851f2956e9522201a2a543f224479a2344db954069b41af41635345122cccb659ac4b7cae012458771581a82a45161e44aeb01b13 (by decide +kernel))
    (s 144 (k 8 16 0x11bbfde76bf77fdbed61bddbe95a773b1ce9f1b1a92d2f3f5916dbc68493579552d5479991ae0318235d8ee178265c6349b788c6991a303c11deed95e91d1da6c7e0d56f119f349a4af5faf166a85b90a856991a303c11dd6f0babdc54c5cede699eef6895a5e6fd645b6f9744aa034d96d26da246841a99914d9aec77ca625501a6e46c1023cc9b6891a106a6645366bbdda2de43b22e0676bce087934cb6c68419f31aef1ef46a85b90a857ca607823bad896c73b599164b850f34da3a06859986f94c0a5089b6896a665348a2d4ccaf2844db9ab1dde716a6294226d994d5eecb6b5052844db329abadb13 (by decide +kernel))
    (s 189 (k 8 14 0x44c67192c068b469494699304380897480c3324a380890e1432a381090dd48b12dba40e557951c02061bccdba40e3951c021ea45a28b2e80ea2015024330da652b956bf1088c4b60903912880c4d9990de52acd42946890e01cd063900e52f46a85b90a8570b878f1008c4b68b7407a5818e7c946ca65e48865461be52be554702f285740362775b44a28b2e806a1548700121dd44676bcd960b4479b2cd6804b6090392956a200ad0e04330d9f3 (by decide +kernel))
    (k 7 12 0x4207821cf94ab350a51a2431581a265444960a958254b01ca44e3de32d4c54cb1a749a559ad18f94294ba5db0dd007d06af2aa5e3c4271e62a65fa8d729a5c02331dd6d55c264c7ea25faa510119f3 (by decide +kernel))))))
    (s 144 (k 8 13 0x4b4392aa5c387f85ae141a3c3035830a11827403788070a83d1c2917c12072a25dfad20fa82a31dc387e185de4b7e65a128cc89d8c72a7d27c2d64a1cef6ddefcde7efb57ec16de6bfd61bf54ab6d88c103857078bf59063d1c2917e149776b87e185c2483ea0a8c76f9164a996e13e48cc89d8f576a374e8781fabc966803ac18a857eabc36e09024168810f39a85e185d8f96cf2911a341896c11678e5eac94eb1b1f0c10ac150639229204a56a40330dea7c7574d5ef843ce182158a458a350b06eb01b13 (by decide +kernel))
    (k 7 10 0x3913b875f3fa86bb5440ac7c30413a7185729024448b5a24341e3e7c48b92c54bc52b01e297c845599281c39e2ca63d1a26a65c0b470f404bb1ca7ef95e3cf9ca479ca46b053188f9780529745b (by decide +kernel)))))))))
    (s 183 (k 7 13 0x15a5a3e8f388f13a10e70ae944e606b451c2c79094479d2ef860e1c4bc5528b35526fa0c23c7a041b21a33587a57849a1417b84f85e6aa0445a22086790a5bec6835a1e3e511d2ed19a0d326587a2e05235024adeb86d7e8c7a3949816ea9f559ac2bc78e1c4fe498df343b19e6538313d13ac284603 (by decide +kernel))
    (s 138 (k 6 10 0x60fab4821d6b63c1d1ead20876cdd2001e0d86a909ed5c615c268f4c8162b48e63e1c2f1e035684bd50398c6b (by decide +kernel))
    (s 153 (k 6 9 0xdcf0042b0541d28822c2a57ad2955c378c07ca08565b787ab8f288c89199041b8d1202d70c5890283bcf8c06f1b (by decide +kernel))
    (s 48 (s 84 (k 7 11 0x9439073521eedf4886e092803452ad4029407352ad18488e066a8087eb59f51deecb2e901a2606a111043c48664b74a1374ed106a74bb45a84bc8934ac0d90d83fa5290403452ac130435145b44441e32032a45a43507cc94384483c64066a55a88cc910eeb79fb (by decide +kernel))
    (s 192 (k 7 11 0x112acf388918952f12e1f4af728be5c70080d3779d753ee54adde2aceb37a912ee1b44b656b166e4c96f9c412d91f2a56890ee4142d6a44b7ce2247e54b049a7f12e1b4ae8b63910a40b2321a416b4a3e7197aacff55cd1678906a60a895ac4982a8eeb79fb (by decide +kernel))
    (s 174 (k 6 9 0x9583ee781566a80864a14a3a5f0212b9214a580c73c0af95819aa021928528e9496f8d2842900ef774a41a0f090e18be0f14a53ba01be7c8ab048b14745b (by decide +kernel))
    (s 120 (s 189 (k 7 12 0x29a44072a804a2146890c1324072abca8e010ccdde50ae80e54a20024366639d84d365b6b37a992f94c0b3726aa240920e39498cb6a0119f394bf1e9c8d50bc42b2da69f31a0684775b (by decide +kernel))
    (k 8 14 0x74e46acc44072a46840d5700851a243a583ea429466a432a45165d00e9768c1ef374032a94a8c1acfde6c36433e669d48528dd2432a39a0c7201dd6ca6c269bd4c97ca2cca6c942a034da2342ce976e984d37f98af02ccf994d9284d3688d0b3badb9345165d01ca9d3032510a34486099203953a60779bada5190ccdc269f049a7c49d559b92e5166e4e960f79ba01953a487a99a51d2c1ef374030ca8caa121e66d06824d3e24eaacdc9222cdc9d2ed544812e34cad18e3240467cf96b3a2e77cb53b8581a3434479c3650aeeb79fb (by decide +kernel)))
    (k 8 13 0x4d9c96c106e0e6a4369be0430d782a516f894a42d29dd00e961447e0ab05b6e158d462a6fbead6912c70709a244a01a0d7aea121566a8087a9e5c18528f1b64b4721cd485502d68e8f530b830ae54188dd3878e750b059abae17226c4416763727c9b10709a244a01f644855a24335b8534a379a25d123492e520484dd3b441a9e66ed6c1e120c4304a5e03a5e511f82ad3223c28e8b643556c78e8f94c08d15af57805296e4c86aad8f43aad6a40a94233e79fb (by decide +kernel))))))
    (s 18 (s 84 (k 8 13 0x8913f846460a95b656bf4a962a89819552880186546890f3362a5439b020078348a061951d2446821d8ef95c0241889038cf8b02006caf4952443b4d66519ae02aeeb65974af088070140260870b00a6a8c83a916ccca6af0af44863951cac0e33e2c7288c075db34a2438cf8b1ca2301e284a335c055dd6ef77ca09062240caa33e2c4644603fcdd28d32e93190d398241a0e890c6bb0494019ae02ad33e14745b (by decide +kernel))
    (s 174 (k 7 12 0x9509238dbd2c2e8e4216735eb8572c542b4c98b9e8d623a1aac474689909563350a52ed497fa9404db11d16f1150e654479a8520218247bd7851cac0c732494a52a2301a7321a2b604567d78559aa0218a8851c0748a7c694a45b709008c077bb (by decide +kernel))
    (s 192 (k 8 13 0x4b7ce21191f2a57d34b6af35af56c05296390efa113212ac6888cb6985af578052974bb457bd29a6f8f122c919f369be790948ad70bc0294bc74e34604775bc496f8c4223523e5324ac566f3230b5eaf00a52c123fd5eb9cad78ca6c0e3e88848c15c32567cf43b87fabd74a21d4c96b22c526409a34fc68a990ae46894aeeb79fb4489c969178e76c0212385d38d700a52da6c82095d16f43b87fae363d503c4645b4dba7aed213459cab86fc78d1031cbce47681645ea487a981c8ca6d25c3695a73 (by decide +kernel))
    (s 165 (k 7 10 0xe43ba95ae1fe16beda67d18a8926568c742c71983f0ad42879f2a0c4719f01dd1d1a2642558f94c08f942b829745b1c877529573a05afb699f466aea83068a04c850b1a299b5df298b6d88dc9c67c0775284e96b15a0606ac7db4cfa31db848d81e680479fb (by decide +kernel))
    (k 8 15 0xd56ae08f352322531fa981ae4681c32a380e921ba916e974e46c0e1951c07490dd7d40b22f3f70a1951c021ea45b332daa4644a63f53035e36d168f148c894c7ea606b72763b0492876e519daf334c1608f3659ac123804182515e6cb05823ce146a6b8541deec121dde519daf39582c11e72a3535820741e7ec86c9debc23a3b4d8fd446e4cf9928d71ef46a85b90a8572a338e6b900c466b5e8d50b72150ad12e40711deee926a85b912a011e215e7ee52f46a85b90a85688d08dc9dd6f55ab823cd4854cb2531a235a73 (by decide +kernel))))))
    (k 8 16 0x39adfab14969f20749a83d182d00212f0c2ec7d34008f540fa124d5c54cb9489c79caa96abc3018fd4c0d763bdc8503a0898a87722c5606890cd7c28f94ab11a35c8818e4034e739a00746820e92e3a48d788d181e70c542be5c3f2a0c284775b8439274cbd68e8e5267a1632db43c60ab4233e64b4721cd4ad5061fe16bbda34630e27de3dc0570926c8311c2fd628335a4d89718f46995bc4ee2524168c742c6a1d680b2498c389763a5dfa82adc8b192f14ada9da8509c79bab832fd78f1af94070078056a5fa94d2ae0104c80cc75db (by decide +kernel)))))))))))
    (s 78 (s 126 (s 147 (k 8 16 0xd513b81a8cad6a6c94670765e799138f30cc882e15c4d66ae7bce01180dc109821180c6374912750b14186e16a6d81192669c6a9be5e0e213043c119ad288dc64ecd403815c023b1db33fcbd394946761d979e260b857135fe5e9ca4a33b0ecbce0ad39585c2b89ac6360b8251af9579e2459a9b36fcb05de546162b35986c1704a35fa4c9a9be519c1d9798660b250acac2f3335b33d2d8ab672846034400cd25594014186c739922d4928170b5b33156ce508ef20354d96edf367e38268f123502c064bc1c72addd486b532673214dcc6b0b7c8b300f311a33 (by decide +kernel))
    (s 39 (k 5 8 0x6a353912020ce5f5b667edcd4a860375255ad58ea14fd6c7c423c70ff7a91912cd6e3 (by decide +kernel))
    (s 159 (k 7 13 0x10a21c4288702bb351a10e00f7cbc0438e5e021c10ef95c1b7829a0cdc28870036c3815da6529680f65bb6666aaa0310e1198a8036fcb05de546162b359ab81a36e1982f3385c2cd6cccd5d6800cb688c966f523271a333501091e08d16992938d39dbee978eaa0301b60468b4c949c74bb5503aa9570a5811a65c6a9b (by decide +kernel))
    (s 183 (k 8 15 0x18d9f8f391202a00305b84ddfd46b25a541e6231dbf7a9194d38c1682d325f6cd4683b2f37c8920b159ac969935302d325f6cdbc1610acd631b248d18dcc953d4da2d325f6cdbf2c1799c2c566b30dc2f01af4ea6d16992fb66dc322c82f3385c2cd6cccc6fe6fb6634c8090edaf30684174a271e62b3592d0038edc2a51e62324cd38c63659ca13b8550201986cd41680c368d128f311f65c6e4f955407aa35871208c9334e36674bba5e3ca407c96e0d72e16034a9607988f92a46534e34674a07f1c1680ff37df82e5c2c16ab07988c92a534e34e637b (by decide +kernel))
    (k 7 10 0x7e7a6df6c368d2f3828571358ac1ca94652640631bdca8fc8b312186ef2279cb8d1294a403251ef04279cb8d1294a4030cdf2f0b5a8470c2370e4d399ac6548074bc4141192669c74bb (by decide +kernel))))))
    (s 54 (s 147 (s 162 (k 7 12 0xc91e1b54b9094692a51940901d2ecd254a32866ed00f0f779c3852652a46a6d12a4bcdf2243105aa981e7a99ac52632b530657984d4a1e72982f5335d2ec3376b60e540901e566546590480f2b32a32dd9a4a9465366337580e97661bbc95f0146572a2b57740334a8ca5cdd00cb7739b (by decide +kernel))
    (k 8 16 0x66ed74dd6c145e68c1769cac2f5335b64490794d5e7a99ac336d9ca010a81f8ad175bd52e619d4dc2b819c1d979a2e42482f122cc2f322c9acc372913b80480c33a9b0da9791292f3853105824901e17cb35ce6cb2a32b101967281203054639d12ef5d42c054781b2ca8cac4132580eeb60903e5282e661b2ca8cac40739b352bd46502406cccb77b92bd737403bce560a8f72578240779cac151dd6cd20901e5282e66a57c05195880e7364bc0af80a32806ca8160366787b9553c0bc9568a2cc1a34bac06f1b (by decide +kernel)))
    (s 39 (s 144 (k 8 14 0x2a99d00346c65b4460340f2911e2646031e65c793b44f3adf0a00e93a0479971dd6d194e3fc2803d511e65c763b35c0674669c629d0239c816244b5b6ea14c0787b449449adf250a60369a234669c69cd36d661a5a70e63b41b3ccdd4882d11e63fdd185e645935c288d31c6cfd389163ce547ffa30b04c882ef39535a73b7d9ae033a8dd56aee8068cd38e93a0474a994a01e65c629d0232ddd4d62f059f1481714d87746b0a64a77920deab5167c580428da73c0d8ae3870a119a85357ca2943d29b500eb2f4d563a5da2d240983f20a451675734f1b (by decide +kernel))
    (s 162 (k 7 12 0x460e54a01cad46dd00c96871491d1a36375118ab55810a36337580f277e369529f93f11e0d5d8ec1bbf81298f2939b330466b714bc4b71598648b909489ab8d46dd00c452ef12ca0cf32dcf3295a73c0dee4af46072aa33cb9c4656091a5543d29a2e86ac0739b (by decide +kernel))
    (k 8 13 0x8e323f0bf838d540846aaa06b55abba01824c41ca946522c5655d00c3368c1e55465479bbc06f1b0498839502547798bcf3157580e144656ccc4698e36e1366b1e14d421975416692a519599ba0197346cee046ae001d2b8108f0caba01a7334a8ca006951944a03b1d9648f80a01cac337403c3d9a5465024069ccb9b3375b39ab8c94282414235563c49e0480739ba583954aa8ef284eac57580de3733b (by decide +kernel))))
    (s 159 (k 6 9 0xa5304b8857c1c64b9966f05e3671e72b8588dd796ef29dccd126aa0612fc0a748345644d1e051846ad0d29aab5603 (by decide +kernel))
    (s 27 (s 183 (k 8 13 0x353b7d8dbf2e24c705b666b91a89bed9b79acce166a020b18d92d05ba9b44df6cdbf29882f32030bcc8b26b15be92a68409a9445e06e172941117330d820fd6d9b1b512e801966cff4d5880cc36d92ab3b5634078036662936e49ea82f32030bcc8b26b149b76582f970bcccd775b04c1f79c2e68b9e96e6762a09bee544ff582d59298b1f2badd6d403a5308cd38cb3944b83b250a8188d72eb7580f0f6e4d145c66922ea0ab2846093381234301a73 (by decide +kernel))
    (s 207 (s 120 (k 7 9 0xbc95ea1d2030481e0282e659812aa30480e73688ac0e55465479bbc069ce94cee2550846094201b9375b3964466ad5b2dc1a0072bf7966c60f06ad145879bac077bb041fadb2556307835609162100f0f60cafd6d92ab1965435609162100f1b733b (by decide +kernel))
    (s 138 (k 8 12 0x42c0ca50440903c0ca5187b348240794a0b768b4abc921088b3001203ca5187b0481cab29416eeeb661f2cc0ca50e9165d00cb3032946203c3d96606528c4065bb9cda272a028748b2e806898194a396e80763b75b3b5381088100eeb6898194a3101d2b50844080763ba56a1088100eeb65bb75b3de446d96ad10201e1ecd394a1d203060f94a1d203b1d964181a8ca0175b34e528c4060b53a40763ba510d4e901dd6cb77c96cd8dab101e1ecc3733b44d5c7888dd22cba019a77255a8ca0480c6368c1ca94656645974030cda73 (by decide +kernel))
    (s 192 (s 180 (k 6 9 0x130ddd12b41270aa019b2c1689ab8c368304689524a01ce6d12978264093f4a8ca6e61b57bcd03304c882c3366a60d5c6d35084779ba01b93 (by decide +kernel))
    (s 144 (k 7 9 0x441203705b4468b84c80e16b7f5f84739b048b16e29721952ba2da2e232038da3c11dd6d66cafd66a14d5ae4aac799adc094ad48074bb59a0fd6a34062ad5ae5f96344d5c6aa042344a900e73689ab8f1e211c65480745b35308b8d3203470f22821e08eeb787b (by decide +kernel))
    (k 7 12 0xb2a32946dd00ed6c1ca940395c640739b21b072a500e571901866c869528ca0480cc36692a072b054689524a019a4a940395a65280619b349528ca44a92500c6364340156502a330de1ef123cb6a972314ac10c9178b714b91b94ac6368952910a95986cb7659ca800a8d3294038daf453e46e52b2daa7c8854acc372b07ca0546994a01ce6cb777bb (by decide +kernel))))
    (s 165 (k 7 10 0xb5b07352ad40395f2a2e84a6d403448772a5194a37137580cc3689bfe57eb6a349528b1c64182401a26ff95fada8b363748b2e80631b9489d137da3f5b51a541558e320c1200c3369cc137d2bf59a85356b92ab1a8dc5ab01b93 (by decide +kernel))
    (k 8 14 0x352be56060e572aa3c4932580ed6c1ef2558a88cae5547ca8a94f16ac0745b041facb2a2c6d96ad1a0040399da28cd38df2eb833023451bee928d4037272b072aca95518e448034495c623546508d73740347337403848f046e2f768e65c6b901e3c423b1da2e116e806d344775b727c9b00b56ea03e4d805abbce53add603bdde644ed44ba00763b07eac02d58e4480775b99da2e03b9528ca51a03a2d96ecd4af95818395caa8d332494030657eb2ca8b1b65abb1b17b178121200e677a5b44d5c729a17902c4689524a9201a73 (by decide +kernel))))))
    (s 120 (k 6 9 0x2f257c0508a2c3c895d6032cc095518240739bbc95f014024598942c0733b1583954aa8cf2257780d39a2e2550847794201b93 (by decide +kernel))
    (s 138 (k 7 10 0x85ca8044a0b3001203ca5175b85ca80a199de57857c0ca51880e736083f5966028b1b65ab440807c96cd8dab101986cb301465066e806cce67659c64a06a32812670201a73 (by decide +kernel))
    (s 192 (k 7 12 0xca89cdf72a27fad46dd00d3221aba4b53f2c689ab8d540846894a01ce6dd694c66ae37c8b04719f4a9603b1d9abad9cc68b8c94946770046994a01dd6c543bc24ab502b95a65280745b75b399cd5c659ca2519d928540c478d001a73 (by decide +kernel))
    (k 8 12 0x352be56060e572aa3c5192c064a5784e0fd65951636cb568d00201ccee9483f07352ac5446572aa31fedde358943d29a2b5603a2dee4af151103ca955180d314008069cd1357192928cef18188d46de46bc4a1ed5dd00dc990d839a956a01cac12348a94da806434a94656645989bac0661b21b0784956a01cad737403667aa2795139bee544ff5ea8df740395e0d5d65a9f9637274bb (by decide +kernel)))))))
    (k 7 10 0x353a89bed9b7b4e5617346a020b19ba9fbec6df94c417a95135866dc6a2d2a6ca84c26a51162b7d254d091922f0370b94a088b9986c54df03f5ea429abc4f8b1f2b53add6034495c6234ab2b3383bd58188f95ab12257580f0f6e4dd694c68b8db241f2522655942345b37405d001a73 (by decide +kernel))))))
    (s 144 (s 27 (s 183 (k 7 13 0x25a007450258f942b8254d56c64971aa81f1e1b81a5e70bf7e852856e6d378e65ba881aefb66cf7229458b01924c70f0bc548c868d70657518e0bc68428979935b1da706631e72a3588fec3e899f912900e6b (by decide +kernel))
    (s 120 (k 6 8 0x73d5889c2b2481eb9227c304928910b018e7ab1138578ae489f0c122c51a8580f0f639ea151015ce5697244f8609166252ba16039fd8e7a8128403c5cf888c2b01a63864fb (by decide +kernel))
    (s 165 (k 7 13 0x4a8d23c3dcf00a71ca408478835bbc64b4a520180dc38509e544e6fb250a13fd66a14d58a983afb687794e8d1223c54b01c2e1c286b1e1c2d0ec787b1ce1c2bef350a6ad13af56b7085201e22587e1639fdaa81f80d24dc398e170e148f0dc7ebc54008464fb (by decide +kernel))
    (s 192 (s 195 (k 6 9 0x12b4a35d299f87891e958d052c064a8f0da6856e37502912902f5a00433bbede640616bb60b05b471e623 (by decide +kernel))
    (s 39 (k 7 13 0xda34275566e0ca247ce059168d00252d2a92041648f33d549c1ad7195203fa981ad1e19e42b838f26d8dadd7df366b356896ad57eeb30f3b4c1784231edc65480faa35a3c3954786e325b5bb531b755021e78423467195203a235a3c33c850e48f70dc68b5137df3666359905fa810f3c211a73 (by decide +kernel))
    (k 8 12 0x42e6709547988c946bf5a2a502f8739020ae122709b44881645a3414bc68a46ca95f2f05acb772a348f0d3203250ae0e35502b1a3ce170b82118f6e546a9786aaa780c942b838d123cc28211a73cc89e7343000f53d435ce4102f8729a29c81615ce4087222b77437f2bcd4b440f35b3545c8d952b45c2d65bb44691e1e66c11e94a40325ec857c1c777dadd3fda7d6db9498afd88c7b68a2529480688d68f4d02f86abc57902c472a3923dc3ccb16e34e79fb (by decide +kernel))))
    (s 195 (k 6 10 0x2577214e3cc8508d736040d78b8a531f0c53e049889be67c68910b4a6aad5a28d77403 (by decide +kernel))
    (s 159 (k 7 13 0x6a8d00196dc21192b8d1e3929b7829a718874a92500c7b7ca9901e3c3c47be108cd6c14d38d19f2f010ca63c5c6f3448e4535146777db35a0aa1db45c0ced79c2f0c2d960bc4c0f34ccd63db478f1901b2b8f11ef842346775b46801c6b1e1aa8108d19a71a73 (by decide +kernel))
    (s 39 (k 8 15 0x116a6649b6dc324ccd7035d3f952d79d7e15e2add96ee46d8653c8b1a0acc36c8d2919f2f0b1b5b847d971ca6bffc357998e15f37d8676f3448e54970bcfd3c57db367799105e1624a631e78989ac7b7495502427c4e42a159adc2b1a3cc468ceeb74bc70a44476cb5468e6c9b64bf5c288d1a235e2626b85e0340b78847d971d2e03196ee1536b970c6b53a6df0b11e62369a078568cec774368e07446bc46770cd68fc404234c99189a71a73 (by decide +kernel))
    (k 8 13 0x10a35c2522344ad61e418cd6c14d38e1780d08c4c831e65c763b851ae12911e26418f32e3bada27192d1a004a5e66478a5745be5440fe1ba984cd0c0807836535fb1188d37c6de0a69c68f1c6919a71de5c8c08f2694626e39628a29dca5ab4a00ec77ca8f0d19a7192981198d36e1421540ab77c403badca877bc956a11caf9652d5a500745b1ede645974071ac787888cd6c14d38d1e38d5e6e80709c47988c12e1a438ec77494272f16e42a15865c308eeb689c559aab70094b9cb72469545b4672a358f0d128c968a960355e2bc8162346fbe8af3829a71a73 (by decide +kernel)))))))))
    (s 39 (s 18 (s 120 (k 5 10 0x4da62ae9146768b146cd7998dea3282c1303ccd7ab0b9a (by decide +kernel))
    (s 165 (k 6 13 0x42f6de1a1abb1cae067635d50d7f90a5298a489e2d2268d4d9ae03ad0bccd983f7d8303cfd493432531c16b9042809e162a606a6b (by decide +kernel))
    (s 192 (k 7 14 0xc5a4431d15a04698ed1a9bb5ed663234dc06ce928433b5e70a24723105834702303cd1d1858246a6be5e1eb20c66b81c64a14f7e81196ed16ea2915c86778b5e9290b746a6c469465e66cf11225318f3b4dd4882f16e16091a9ac7b70b4894928d8ad1ae0b4c9ea6f1694dba25a4464c3b61b426d66c9699319daf3440baedcaeea4416ea6b438530058f3c9b93483013c2c123535a73 (by decide +kernel))
    (s 183 (k 7 12 0xfcd661a12740d42dd1a9bb55e66cf9494c7059299f73a3c2d5494c63cc546a6b25a34039174a33cde1b3f869ea6f16af3367cbb931994178c28964a631e64a67d1858a8d4d69cfd2076ab1aa350b746a6f55799b355028512c94c63cc12d426c6505eae17aa3fdc1cd63db (by decide +kernel))
    (s 180 (k 5 10 0x1174894928df8d12bad4de2d351a7033b443b6bcc9265de90580db06079824cf85e66ea6b (by decide +kernel))
    (k 8 15 0x89c64b4a91236c32965b4466b3902a00311899180c79971e4ef16e2dd4d9ad45c0ced798cd3241688f3c29abade2dd4caa1df3519daf324c178488f3e59aec766b8b4d9be508676bdd960b4479e16666bf481ec22e06778b5e9286cc9305d2981e78409ca9af2766a6115c867645d31c4428d8972d4daadce7a70bccd9de64417897a0f3b4e178989aeeb70a6a33bc5af4947ce0d4dd26b3385e66cc930588f746178e2631e6b99aec763db11a63918af412b96a6d7202c0ce25d06cd7998dea3282c92b931e178a6dba318f3ccdd4d787b (by decide +kernel)))))))
    (k 7 14 0x8d1eeba762a181e973284d7d831f0dd78917018c6bd562b50a3678e6599c1688f395c2c46d37e949a699769c398e69c70a206a978788570bc06b1e2119ae031c66ef51ac595b8e737ca275566e0c85cbe8b1c8802c8b468012978d148d952b1c8d61f82d781b01bc52a27fafd70e6395c0e3444ac74bbdcde6e9080608568f0de365bb (by decide +kernel)))
    (s 159 (s 18 (k 8 16 0x2946f47878b682576a01a387e0e3f5566ae170423fcd661a128dee0d9da4cf0ba3c2d54c41688f3851a9ade68d215c0a980edaf30499f4617290232ef482c76be645b632699338d31e62a3535a735cd835704a358a8d6a6f95c2f33678579ba9105d2f298c798a809ac7b7f91a264c9b8346cd54c4168e8c2e941234631e609ca9ad19dbec54c0d42b829ff28e6c4b537cb87e140d4c076c94cee0676bcf55b864630ba5303cff305925c4d739b07efe5e2e1588ead383319aa38371d25aac74bbb4a15d0ce44691676dd62c5e6eba9b3664982f738592d0a181e734f1b (by decide +kernel))
    (s 45 (k 7 12 0x1510354bc3c42bc711184dccd173930059168d052f1a291b2a5608d705af0366aaa03c447994480c4923018c9729c739b01bc56b6b833182e385c38d0570b1d2ec73d48a0311a03878856f1b (by decide +kernel))
    (s 48 (k 7 11 0x6a346911f65c6aa03351a25719a446b94a00c7b66ae0b688c36dd00d19f2f0705b70a08460929fb5250066b79ba01b88488d19d28dfc15406e154084787bc0dc292b8f111eaf0f546b351a2571aa8108d46b500f0f68f1c6af3740371888d19ce6e524ba3eb3c9d603192b8d170ac74bbc4a8d0c39f65bad4dd0932cdd559bc4bd146e164be5166f1b (by decide +kernel))
    (s 30 (k 5 7 0x4aa3c3a51add54698f934301f24af0f354c617042325fbd48c894c734e3 (by decide +kernel))
    (s 21 (k 8 14 0x217546ba5e1851a88ecb8d1a003b7d9ae2234669c63bd9c9933a0a00e7366a694467623ece071a214a003c0d9a88ecb8d1a003478eea62800f111924c4d38e7368f1d1a0031db843c11e6408e3c0da73069786b3406146a232ff269bd59ad8e930911e0c103c2bc0d9a9ae07196d11a8dcbc597403b7da3c70480f1119ae071ce6d19ca41fadd6c6cb80c68f1f038e97639ea11bc3151015a8d43c06f1b (by decide +kernel))
    (k 8 15 0x1d51ac73c30a446fe023b2e346800edf688dfc119a71e223151ac0929db52500739ba51bf812b8f111a3400781b8570eba9b85bed9b724c169b6eb0b4479925c4d688dfc1d4c5001e22391b0534e39cdd28dfc11a003c4472360a69c781b4e74bc7bc80c291e3a340066b81c65b71c2c4781b3535c0e32da23251140076fb478e8d0019ae071e38788e7368ce520fd6eb63a59023706631db34e3a5d8e7a810afd45489f0d1406f1b (by decide +kernel)))))))
    (s 18 (k 7 15 0x264d5b99903c78d789729cfa11e854d4d9ab81a6c9503b6bced2d467dce8f0be525a6382ed4ce3cf942a6ba50480c36994a46b79a34d4d9ab81a5e66cd73740433e8c2c9234e34a86382d544b1318f3951a9ad39bcd060d368d5c0d12d22e851931a076d79a3a30b07efb06079fad0a498e0be50a9ae9778b647fcbc5bd3906d1ac255021e623159c81615a33 (by decide +kernel))
    (k 8 14 0x8f1c68d223259a719e49b8d3ac55d6d49401a3c755c0030da630fc47988c96a205c871a339515a3dc858e91140066ccc699754168c8ebac2c1303cc92e26b4e7caab6701e3c42365c06335b0534e3a5d9acac1c464b34e3b1a05407803046b8664060e0d3681e15a33478e8c1c464a098e69c68a1e79caf1e2bac069cf979360061b46878230646031a3079b269c74bb15d9a8d08ece071a8d556ac537580d1e3e66e8064ae3848f0468cd540fc069d5bb8d08d97018ed7038e97661b (by decide +kernel))))))
    (s 153 (s 27 (s 183 (k 6 8 0x14a74671ac4c70ea6c8ec70660464bf7b57325225e063719281f67552a63903dc7c4aa95f578133ba751acc603 (by decide +kernel))
    (s 120 (k 5 9 0x6367704bd4634439ea7a8ab042f51a3032da25d0f4ae24aac5de7c603 (by decide +kernel))
    (s 138 (s 159 (k 7 14 0x22d4a23c1cadd4061981a88c91e0e5701d406a2f77390223c181a8ca440775b448303ca4406a2bb79900ea45c0502a6110e6544783958240609da81a8c3d8a980e1511e0c0c1cad42203bade27aa0e0901e528060e03294233a5e27060b775db30dc8dc1c07fc91701442af3d3b46422e028c3db33 (by decide +kernel))
    (s 207 (s 48 (k 6 11 0x7523f95aae8078d1657cb03502a608f04c40c1cad42e6e80763b153088732a23e546a068e56a1b37403bad8a9844399511e0c0c1cad42e6e80787b (by decide +kernel))
    (k 8 13 0x110ee47a3c2e8062a632bc606a1128e560901c051a5b44a88f44080739caf181a82dda251cad18182406a1128e568c0d40e448063db44a395c05088100cb7763b44a81310315cad41e7c0900cb28c0d1cad4366e807a5b44a9181a395a83cf8120196eeeb6895239583035079f02403c3dce4088f072b0606a110201ce48f072b0606a036dd00ef76ea04478395fe76a06a2f37403b1dce4088f04c40d40395a20403bada33 (by decide +kernel)))
    (k 8 14 0xeb2a058a8732a23c1cad9689fe91b1c0c151f285257626da2cf18900d12ab53103bcdd00f294164127462060901a8dcad4066d10ee478395e224034606a1128e5788900d181a8b1d96413103472b5079f02403bada2548c0d1e174033cb86cad42739cde0f40ef36c356e22c3303502a6179ba8111e0e5779ba01fe76a06a2c76ea04478395de6e8068c0d42739c8111e09881a8072b44080775b044b326335c0e3aeda33c1e81e46e57e93211701466707a03fc91701458ecd707f9180f2372bfc9168c0d42736664fb (by decide +kernel))))
    (s 174 (k 8 16 0x29a57c0ca0546aa6007b92bc1303ca50aa600631ba5339ab8e12235530034666bd457830315cac36d001ba5468b4d71c24461b4068cff21cdc9560c0ef2a3ca5530031edd2f13849a632dd986e1456fb0ceca6a80da645e7c9d17db3664dd6a1941729303cd19af7257caf540c572bc9af5d42c01a818dea7a8af04c40e5547942b634c654e201ca5c1829a07ca810b006777db151519d8765e6899417990185cd696c16d8078bc5c7993196ef72578a950c7100e3395824c40d42739cd9ad2429c66b479842305ae38986910c6034664fb (by decide +kernel))
    (k 8 14 0x76458bc7502c4ab44399172ae71195830305468a8a84723678d6ef111857100c06ade042a1ccd4ab04c40c5446560a8ff2244aee36bf0922b0db47a262c140f8b3c62403cfd94d2bc13103472b0546091a6a4a00cb28a95c0794a118196ed540e35c25223b1a6325e0e3467237d40812ad10e6458a88cac181928b04ea331ae46dc284635bbe201e1eca6fa51daf12ac38458a88cad18182a3454ae43446e0e2b626da44f18900ec766b2ae3552502c478a177236e14231addf100eeb66b2bc1c61b4182321b822f5562db6c5113c624034e64fb (by decide +kernel))))))
    (s 18 (s 39 (s 120 (k 5 6 0x114607ca5582178d28d46a07d46b5217ca2cd46dd603 (by decide +kernel))
    (s 156 (k 7 10 0x39413103352ae55462a232b6cdd0d0a5abcca5301a209560c0c5446577913a8c66a9f55ab1fe8d7bad11ac0787b154606540a8c1cad5540d5d6ab56032dd8a984607092ac36e56a146d1d41ab56358b45b2110aeb01a73 (by decide +kernel))
    (s 84 (k 8 13 0x23072a500e56b91a01965181e5765468a1e2c01d16e9287c501e028d6acac12a366659018e560951da988196406395e2a3460787b85c72bc54609d1881e4ed183956502a30163b04c41ca940395f2b500eeb60b6178bb049527186d31d76d46f9665ab6ca395a2910073fb34a280d73958254787bf1a44cca53f2bce535763b6665bbb531072a506a232be56a01a73 (by decide +kernel))
    (k 7 14 0x45c0a6e83b6e92cfbd752804ea6c46af33664dd6a194174bc46079a335a3072a0db74030db95a818da375c9d0341b75366abccd998dea3282e94c0f3851a9ac54126206540e57ca94ba0186d518c6edf76baa346cd11a82f0911e68cd76a29ba16417c9d0346cf123cf0b966b1edf2740d6a65e1b7472f162375c1785f91a110f3e59ad39b33 (by decide +kernel)))))
    (s 120 (k 6 8 0x44a88179ba01a254400cdd00f2777923d44045165d00f0f6599551c0451622dd6034e7f923c151c044075db (by decide +kernel))
    (s 84 (k 8 14 0x590606a01cad1a00334a395a8450f1600e8b6d98179cad162888036672b45439966952bd8e7408d9f2f01003277cbc0400c3db2d1380b074d59fbe5e3de9c82b1c211dd6c16f1584c9938c3698ebb64ba0ea29739592e83a8a5ce5793b25d07514b9caf0f64a6dd560b1e4d5ae176fb6668cc869500cac5460c0c869500c72b05460c0f27669472b5002f7659808e56a2f203cfda28b8c4229100775bd491f0142395e6407a923d440472b452200f0f7a923e028472b452200f276cce978932e3e531d76cb76434a81303500e568a1e2c5c91301a73 (by decide +kernel))
    (k 8 12 0xd7b261c65b4468d0019af64c38e12235501dd6ca6ab3d4c076d7b9260bf48f315013587757bf2e163ccccd66360b466537122cf39582a30606e96e00c6369cd129a55c050b9cad1a1079b079340391a578383f5e6560a8e023a73ac003c3d824af802b40b2b15b6006a13986d1a36fe9c1420bc2a5303ce6919b3304990121db1519daf774c1729303cc566b2cc004b700794a06360b78894c6993230e3b5c1634675db (by decide +kernel)))))
    (s 39 (k 6 12 0x4aa235f095e0e35502c6072aa3ca11a28a744dc69a97244d537995542d03253a570c5b6df1ea89603 (by decide +kernel))
    (s 120 (k 7 12 0xbc87394ab0c80c06810851c0c48f00a2017344a880aa14da01b330c8b039ca5582a38003406891e020282e68951011a9b7580d99deeff24782a380880ebb65980091628d101a73 (by decide +kernel))
    (s 84 (k 5 9 0x332673571e66008f328a1603c528386a558303502b95a29100631b (by decide +kernel))
    (k 8 16 0x333aa030acc800a15de675406146a002857775be5e01403406cccb20c0d1cac1203508b5288f472b44070146247a395a203c606a32773923d1cae028017bb75118b8cc5d6c548f5e4050635288f5e405187b9c91ebc80a2f766a21c18bad8aef123f281203c606a23247e50240701461ee3247c0ca00a2f771923c181a80da03cabad8c6d19c8dc48b80a217d48b80a2f77237f3b445c05187b6665ccb3032812a30da03060e6bd455a39582a3440661ba5e2c5c79931ca6c02e3a5c06309d8255f8ac1298ed5c631b4675db (by decide +kernel)))))))
    (s 162 (s 27 (s 147 (k 8 13 0x1194caf309a943ce5305f2cd7199089525e6aa3cf1a0620be59af0f6994a90aa1b43b7195219daf309a943cd960be59ac7b78ab70daa5c80da95fe5b8a7ce5598648b901b52bc3de2dc53c8a406d4acb7631b352bd54c40d572b9551ae46a337580cd4af4607cb7403c68656a07b6ab075195cad4940196ee73643511bed6f15d603049578e57991628cc360aab7752c13b445e2accc6b7206548e52e495a33 (by decide +kernel))
    (s 192 (s 39 (k 7 15 0x18953c89280e0931032aca44ab147a90aea8386d53d280655958d010a31ede2201566441b54b913972122574bbc4b283325aa547026e7494ad39c244f8917896e2b3c483116e6a5ee606548c36c8024ad1986d138648b0daacf120c6e297b98195230da04958c6c26b714f0c916098567a9eaca91ba8125739b (by decide +kernel))
    (k 7 13 0x18ca4463910ace720c22e7225c188b7352cd7aa06548dd4092b21b0751a032aca5510a321b078c80cab2812a34e71b4390751a032a14e561b5461923d55b8a5c8e54acb7631b048836a9722152b8c81cab2af374a31ed986e12270c9161b559aab714b91ca95a339fd86d0cb73c613516e6a58640f22d103e89599af540ca91ba8125787b (by decide +kernel)))
    (s 174 (k 8 14 0x6d13d1c0a944b078b4c9938c7fa37a260153f334e501331cad443b7d36fb7d34a37e75361b6fb66cd36c94161b479a335a8dba03826065594a0636534af5ca5006aad340bcaf1518374620739b5ca2a5303c24ab04c0c12a3553195b33851211f7d8e24c9938ed2fc31a3327d8240f1b6ea06558e56a0b2a34071b6ea0794a063689acc57aaa5701c055319582546ccc1ccab352c52b90448ccd2092ad54078e56a018380c72b22508ce9789c182dd824af0606b94a00d1cad40f6cc373fb (by decide +kernel))
    (s 156 (k 7 14 0x119e56e48cd54bc44609da22e55122c3992ced13d8c2a066a55caa8c170632b4c8febbdd46b062f62f0d5e66526dc7885a530192d0db23754ae554b0c9172a89161cc97cba828722cc385106c3903352ae55472913b8b498f2b0daa43faef751ae52d5e663285a5301e7ed334703f01a5502e211f6548c9c693468c64fb (by decide +kernel))
    (k 8 14 0x21a6a940da35dd00c1255e39582458a3c72f10adf122c36a96635b9239485392568ce32ac850e70a6346aa0462c6881296ea054046cccd41260672f391a1b6fb66ce5305e3c43ce546a6be54a5d01c12620655941b54631b0c91e0ab30daa598d6e48dd4092b4664b7b6e00e68e8f130a5aa98b1aa88d193c8b14ad588a969344763bb1a2a1dec5569b4c8d4f8bc2736664fb74991b82a33b04980edaf774b77bedc64483ce5305c2850d4d6a36e80f6b53ae8c40ca85395e2dc518c6c105598648bc54b31adc91ba812568ce321b6870a1545ea70f09e18170b871a0ae2cc379fb (by decide +kernel))))))
    (s 147 (k 7 11 0x3247e2dc52e406d4ae54a9181a855cac1234d48b9494c0739b04c00ee88df74032aca9510a330d90d2a5194b90190d839528472be56a01896cb2a11caf95a80607bc48f9c814961b4094b918a564fb54d8209da22d55bba96635b9032a472ae495a33 (by decide +kernel))
    (k 8 13 0x2a1cd08d8d152c402db1c49971e4d31d76c1c48b09adc52e45252bc0d8389178b714b918a5608648b4aa51123c54ba5d82441b54b31a0ddb923c52baeda3304069892c7327ed1178a578a9689464b4a1cc9edc52ebb6cce330b5bb2bf80de2706039e846c72bc14b75a005c4239cdf289d1dbc0f22d55132e8ad205c979991e295c2d16a98d4b54d86440648b556e29723952b0c91ff96e29723952b4660ce4088b0daa5c8854acc369990940903c0ca509ccd2540901e52830dc2e549ea49444ccd12a4952119d76f113e24596406395c9721281a199006352d5373fb (by decide +kernel))))
    (s 159 (k 5 7 0xd5d406d0c063b70b1b185046892aca5db24a4033192a6d03c2bc786e3 (by decide +kernel))
    (s 39 (k 6 8 0x1b4703d2f0c6806aa953e211c28df4bc31cf002efc1ac198e170ec40b57325203c2b454b86e3 (by decide +kernel))
    (s 195 (k 7 11 0x2691f8b714b5a903b4892b8ce656bf4e264c8b6661348f09adc52f32b59a6463b7122d2b18d94d2bd1110346e8062a632b500f1e0953c6c69b5c6caa4634674a0f16ea20a9a65c7697e18c6375db0481c54c6570143aba8108d36bd1c64ad372b31a3321a540901e265e4a06d372b5031b2e603647070a854440ef2a38cb9f2bfc8912baab17e0480739b (by decide +kernel))
    (k 8 13 0x8dad95227032a15cac11a51aab1e25e0062360f79ba01954672b19aa3b5a4483954aa8d1cadd529e0074bb09a0d6eda6b714bccad79991d27a92bc0d88d83f2b55d00cab29417318d84dadcaa04dc52f32b5e66463b5a691695e247e28b7352e97ab296b91cae12b9cd84d23f152cd56b1da0c919a8d384ae9766a352911a6d7a38f32632e68cd145ba1600cb69264b8182458a3bc956f1b (by decide +kernel))))))))))
    (s 126 (s 159 (k 6 10 0x1292b86f93618be0278478dc0da65c302c142807a2c36f852039e4ab88d050f96944e034480418966b441b706e3 (by decide +kernel))
    (s 147 (k 5 8 0x1885fc74cf1e35894ab8f16bc2f7c8b00317a1069cd6e7a00ba0f51af0623 (by decide +kernel))
    (k 8 16 0xacae3c3068734eb0b8711f0faf435355127065d2647213320046dccd54bdc91e884815ac6b5503a6d03f87291af950097ab87a084a06e7ea359a47988c36e1deb9504944e34673903a6d03f86350896634c6951a9fa8d783d803cc470b892a60e89c69cc1a206860a012e5780383719f386723952a180f568003f8634b923f80d2bdb0dd03563a500e1b540b4188e1c3f0f5020adc61fbb54007f1c369570a2b32fa5fa2afe35203a0a18d5a793158d2ed70c55f9429ad60b54a864b500500b119281c11ae148906258a44ef587f5020adc64fb (by decide +kernel))))
    (s 153 (s 159 (s 45 (k 6 10 0xa5e382d0a01d1507431a120da55d6f34816242395e181c65935219ae8c195965e80663 (by decide +kernel))
    (s 36 (s 120 (k 6 11 0x44de40641154700d2401518280f2760b0140280ef765923ef203208aa3808901890d154702f76890041154703277a5b44de406a1103c870139fe48f0c80d121a8c6075db (by decide +kernel))
    (k 8 13 0x24b44e3e512c16720331f2af0af451166e595a220860c0c95464dd07c3b32cb51137201dd6df397de6728580c130430607496a518641767e4e455d16e72e71210ea35e640103192b9c4094e46b852063c3d83ca2592b8f3200c77bb257386d11ce46b8531dbef13a9726a70aa5e219a1b7332751adf397802063badc6446b910daba9190ab73948d7992063aede96f52e444f9cad1104306064aa344917762a83365a87911cb01a73 (by decide +kernel)))
    (s 180 (k 6 11 0x351a15310ae01698c3b68807033b5e6091ac2c13ae501d81e7290282e146a6b8c8700224304e5683 (by decide +kernel))
    (s 120 (k 6 10 0x648f00a08400c91ea08400501deec3247c05040140793b79a09b6d8d032408b04db7c1469de4811787b04db7c684593b667598ad01980657fb6c9080008f6e94270a2cf9401575db (by decide +kernel))
    (s 60 (k 8 14 0x5c76c311fbb70b63431ab4f12d4b6dc205cd4efaac94ab7ae56ad1394434793bb8ed8623f76e16c68cab4f12d4b6de1ef0bbbb48b1a2d0c6b52db76fb79ba9bab6d864811689804069e17569a9bab6db4d204594d22804069e4ede6ea6eadb65360101a6d3481176fb79bca62db6d3481165348880d3c3db331c9b247ecb87e2c52f5b96215e38480466b647e4a35c58a5eb72c42bc709008f2766b7978b14bd6e50f00acb6a011e1ef52041af8253b4a0274807f6aad5e7ee8b7cbc0150e639c987188d6e0b1000f1c24023bad9a8d0942234c99371c7cb75d357804cc75db (by decide +kernel))
    (k 7 12 0x4ac44a559672a0280155ce4c6168f95eb6a29b85f5a124c5b6ca6901a6b916ee1b69121916cce526a05d12e4a701d050e112e172a94ab31d16f97802dc0239cb8d972fd50a10cc62352834d4800775b (by decide +kernel)))))))
    (s 39 (s 36 (k 6 9 0x2a2a08d116559a99f11190c5654470315e0aa23cac5754cb6011a8ed49bd51e6aac15739cbdabcca285bd603 (by decide +kernel))
    (k 8 14 0x3575c486ab95a0cd53681e15b8fd40a01adc2404305aa34c81f9588ce6b1f54d44be7cab055e6554c216f580f545440563bde1c2b16d9ba0220c1ae48f446701ab4258d72b6134de169dd9cad5be5eb450261765ce60ebaac9436a939c2bc4c70e2b4e7aaecb5aac13a4115f2a51eb842869ab2dd94dc2fb2ad345b6db051a7034a8a445a30704866aa35c80d94ab2e6095380852ac121b33448e0012a3652ad95c96bba98e3ac2d82d66b6d8d206951488bccdc2825470214ab4486ccf0f6892bd181f2f0518260868a034e62bca55a30304c10c73c1474901d76de3625b (by decide +kernel)))
    (s 18 (k 8 13 0x79a52add7efd1d2bd6d42a604aab45b61b0bef906485a68b516d66edb70b99acd86d6a10c69e20a6322f33739acfaf0af35c1faf32b3510a30606cb701d00e736eb85a7e4d87af95ab440e255582a85ce56d96a40038ad9992ae44566d7857a38083070864a1797995ce7028c944f0365bc9c19d00eeb7abc79ac8eca3e6a6cc52f5c2e58a857cbcb85a0c4487988d19a6de531827583446a55c617be5701ccd4c22e35e6889cea07492ab56ac14a25cae2b01a73 (by decide +kernel))
    (s 180 (k 5 8 0x1722a5445a27503c2e8821e2d32d559592a8fd247ae489aa8331cbb3bce539603 (by decide +kernel))
    (s 150 (k 5 7 0xd488181a220862a232b2551a295fd17e799f12b44669b2c99622603 (by decide +kernel))
    (k 8 13 0x66800a7c946826f968ccb64a35c0af50008f749474651b15128531d568904c40d128b5b834c872b6ab2b0daa3051ae44aa0cd172c36ed603ccda241310344410e56d56564aa3b526f54f92ac16ad15eb01d76fb255dd6aba20da34273ac188d2aace566384937dd92b4a31130cb9603bad9648f91b95a2432513c0dd4428f942878fce07972c180d12f34897995e2437513c0c36a8d968ad0a7e782b27580f3368944cb556560c0fb2a3452bfce683f339b85964a3196226039cdae57b95f59c1958260864aa32513c0e124df5c913a4bb38dae580eeb787b (by decide +kernel)))))))
    (s 162 (s 36 (s 159 (s 180 (k 7 12 0x52adb113b744c050401982f960e5396891e460db62276e8a0780a0803305f2c1ca72d123e548c0f6cb6b7e1cb05509d1be64356f40c876625b84a103705d982f960e5396891f2a4643b (by decide +kernel))
    (k 8 15 0x64404df27252c164b906920958a891160a27d4b92960b2582c8cd2412b15123045e7ec144f20164b5552cd2412b448bbdd8289c154b91395ee424b34904ac164f91c45d76c144f89022f1a22125a345414b848d08256e923e548c0f66902ecb43962ab2a07c58ca6adf2f5e812da2bde8ad5e8cca115661bbcc27236440726ec872caf130355106086b97a518b776f05d9f912b9655d240e19ba81a220864dd90e595d25460f113605d9f922b965581ecd205c56b7e57f0e58aacf382c157cad5ea5ab0b46f97ac4b75945763568af5e6747a9722acc3787b (by decide +kernel)))
    (s 39 (k 7 11 0xbde87ea5c8cb62dd26c69f4a1962ac9bb230b8cde7c77963c4721d9d250f7c996d970b26ef93915719f12043b3a4a1ef932db2e17a9722ac732043b32ddc25081bf916509cb84c8e546b83b34e74943df265b41a9432c55de643b33e607b84e9e1257f0e58aadf265f2a6ac727911bb3ccdd3d625b (by decide +kernel))
    (k 8 14 0x140b9510db15590dcab0d5be5ebd04a540b16edc86d8aac86d86afb2090dc9eb0747abb2c82c5bb721b62aba56afb241c9ebd007b456bdeb466508ab30dca70b4ecb43962ab45454a6f932d95356395cb108dd9be5eb05058b65a1cb15590d6ae13a3ec90727ace6f939157abb0502e436c5574a1c6af47648393d6737c9c8ab03dd65ab422bd7a9722acc3787b058f2a21b62abccb5709d1be5eb21a0b1654436c557996af33c1ebe5106347abbe4e9e96ab7c997d28d5be5eb65f021d990efb357b5427468af5be4ab30dd2edf257d0db155a295356f990f58e4588521d99f3 (by decide +kernel))))
    (s 159 (k 7 13 0x9b87b771a05bb7f8e948bcce81125ba5b92375706911a566b414b84f81ce22322f33a04496e934b739182178d2573931414b12df2e1ef40b76ff1d2e22322cb201f207e56424b19b24dc918aca88c692b951ae1414b03df286df18e7288be4d9d572b92dd323e5a9fdde4ae72621a1a9661b (by decide +kernel))
    (s 147 (k 7 13 0x18f9e5714262d4b05a20c9002c8b24d110840b92c97848c178f02a2124ae9395e05234f2720629789022c16102e4b450511c8f112a24ac4b63905a20c9002c8be5a0af4db92324d1105ca002e4b9572e2ccc011a57cbc310ad4b03de3e73ce852e721920059160a65fb0052586d929186da50292c825661b (by decide +kernel))
    (k 8 12 0xa4a0d020b3c63348f79f91bac2059173912024ae06814285392d558f6a35b1a96aa7dc6b322cf1c8d5b045bad3e0db4414e102e4b75024ad72c5a14b30d86d1af01b416f3723072fe0b5bbd6ed2b75300445926b7fa3111c96796ab1a14b12dbab801b23954a988c73608b472fd1634282392f96a2477a724dc91f2f1e081624959e710ad4b3505a23a51045bad3e0db4414f54401725a247819523757c816959e4294b03df289c73a044960916891f2a46ea3dcc9b83495cab16852c4b64fb (by decide +kernel)))))
    (s 159 (k 7 12 0xdbe092432fc6c6458299db923cc81e424ba573881a4af9785052d550e79118d705add40f8f0fd46be5b3ad1aa966325e18856e3555a45adc02c4607b24d6fcaff83d4bc56461ccf2a5c3c0696be4e1cea2f3cbd6d423e5a4f0ec6aa87e1088f4625b (by decide +kernel))
    (s 39 (k 8 14 0x3101b238a8231da0790f1608b3490a522c1c1d86daddc8e7227ce42986d1e1802e4b9490dd0200b124ac13cb8c6b82d6791503c2b52cd41688c168872200b22c14d35bbc70778917239c89f390a7996e0f0c017259a81e2495bad043f01a94b8c42d60b1f8856a581ee52e7a21511c00b854025f2e0d1c0c65cce6b53e5eb150be578715d0d2bf8716ac556aa87e0234625b (by decide +kernel))
    (k 7 12 0xd5c6c6208f34d8d14a45e5e4af113e36392c8686d918a95ffc7a31b1c0d0a150475bb04399440d546b5a2b1f8856a59a8d6223844b9ce071c8d8153f520f0c65cc5fb895eeb7f09d2d6796a52c52f4d423e5478763874625b (by decide +kernel)))))))))
    (s 84 (s 126 (s 147 (k 8 13 0x4e78ff575f5e2caf6c33bd578f88d7635c9ae03ac94df350532537d2ad591eef2746221ac47595ee76c8a06b6087385bc6c58e56311929ed8a4a61c8f66a7407fd66b63019cdc3daf24afbbcb294c0983f1a8da4dd787eaf14078b78841de095e030763871b5805092a16b0adc6d37d4464b590a387c6b65e18162953e4f070ae0e36536ecb568df6cb8394d5eb79d6c379b27ca36f86d529ffc9deb111972e8683 (by decide +kernel))
    (s 159 (s 107 (k 7 13 0x4e4cb81508557ce75e35bb652e785676006e2d0d7a0161499daadbce1c2a47e0af762e7735fa445def1f1634d0a719a192b4d0a7b543eb55be2c4d6d4f56f1de3e1901867c581674465aa81c11290f4f141a380f1684d6eb49a1e0ca9ba893b563f83ab869183a2db99a70e646e4cd2a50d4b (by decide +kernel))
    (k 8 13 0x34032926cea302f8ed34058e3fd5aac01635c679395a65cb03a645681ea4f5c9fd5ef4aca72d07431cf0e3cefc1ed05dbc09bd5f808f05365a67e5e5c01a95f16032496d91f1f036b3c595029a0d86790a6a45ae1f13c14ee3aacc9e926feb251acdf8b7da560160b42bfd387d96fd02d8d46b582d23f95e1dab50106c365babf5eaa0e8623dc957b027e48d78aaac7b77fa2af60474a2cc061905aa3322ab61ea8660723933a3b3da0437de0d33494ac945923a1a0c4b (by decide +kernel)))
    (s 39 (s 107 (k 7 12 0x4e78f853a17325b4788ec02d61b140340b50ca406d5b0c53400f6b6387558e44699752fbc5ba643eea515a64e988d46d51d0b9827ce09eac18bd06f5e0c9408ab4598670e740362e524aa7ad6d9ecc8e26bd0878db289302c2b (by decide +kernel))
    (k 8 13 0x7cd9c04cd3a1dec8ff47aa35aad53b86bc9979185619bbd96fd386cf69d28d6b119e753c4802b1481ce94e9991f0c06d6406d4d350635816990a1de790ae4a1455c2849dc237d91ec9588320d83393b24dc64e86cfeb1180de4b86c0745e6632a4e581f937bd3a53ec6237ca0e86aa55c0e20afecb40e14d86c5f57d656affa35bf58aceba9b14d5dae811f160c1c0e55fd46b088ae2c9486b5614d06c355d3ee58bdc8b306c00691ff4ec5f4d4359292b73164500c16c05cb0c6956a548c1a0c4b (by decide +kernel)))
    (s 171 (s 107 (k 7 12 0x5268e3900c5c4d22e9404598244f36feab5f6beb3af18257905d5827b4d28c0115bd683c192f9cef94ae4460331af7970420d86081c1fbcaf94888ace983b599fad55763869937fc0bcd3fc16a96b5c4d7a100bc7c9bb7269e9b289302c2b (by decide +kernel))
    (k 8 15 0x1a681da681e8b4ca1e33940b549cb01d0e566a0e8232acac94d8256fa1682f7e36f72d15eceba9ad5f16b944ca55992b54cec0614d87aa57be869b2e182b4da41c3e4a7791e470b8147c35c9d15e94b87db2ccc29b0d7215e54af7f4e1f35239edc1a8d6b5c9e4dff7dd6ac299edd53afe57dbfae8bc52aea5431180d2bc9b58936e8f07d6b348f2ad1bd855e1457bacfd6039561c91adab85a1fd571fd78f619d6ca17f07cb861ae820c0bb9a2dcb6f576be761acd2bdf4d4358204c36f84d0e13b730dbb455c8f12f17605980eb2191ad325cb9b0247838cc861a0c4b (by decide +kernel)))
    (s 15 (k 7 13 0x42c803f8f3970ca06b01ab405c4e1f9c9f0784df40d28f19188e1000b447439492d2a01ce8af64991c7ae429a0d86336e6891e87cdb84aa5c65abb70169f35270d86d3e50cd4028e32f5609409e332dc62b872db04271662bd58d12f1e54b00304e1c691baa80d94af0861a0c4b (by decide +kernel))
    (k 7 12 0x63c79ce281a9c36a06b01ab44a37f17a902dc3f7b68f0291eaedfe4034eb5188df28705a23a1c2b571e4b78fbded5e54c41d15eeb26ff24b57c785106c39db005bf530e4b50d759e3cf257ffa2a76007590043486916030788d6bb5868312cf214478d37385b892abbc95306112fef7552bbd280436675836c82e1b068603e4e1d89aaf6a10b875d16e3 (by decide +kernel)))))))
    (s 147 (s 72 (s 33 (s 180 (k 7 11 0x227124069f9031c8191a27124069f9031c89ba69a6a460db049023c124069f9031cb150fc2464cc6691edbee95a6e91a639204582481ac8e0b36d8291e737c215d0d306027cb72c591973 (by decide +kernel))
    (s 171 (k 7 14 0x6bc7850a64216e483740d1811d24d78b14c842c29c996865c8cb7ca33b8a11836c146b9179030d646e51924c892c48cb058cd2183333749f522fc251ac8f0360b75a992c58ccc9986609d36db8550c082d3851a72a84721045a2dd10167a48a4b66749f0943364659dbe41022f0366dbc7e9df4f8062d052f144bf520233e65904a8e01045c201daa061973 (by decide +kernel))
    (k 7 14 0x12bc4e40a008f7eb2484c280f8902cc94ab34a2431ca8ed586548a0306d828d722f206391ac8c93224f1232c160c19a43ccdd27d48bf0950f091e06d151243ba16333266198274db6db2c082d3c50034fd48b45dbc85d0b032342292d99d27c250cd91fa91781b36de3f4ef1cd8a7da2814bbc89603d612188cf98254f01121a280e161973 (by decide +kernel))))
    (s 132 (k 8 13 0x22b93d3e4460b748992c580b742c44c9609162264b09d96ed1485d0b09f64cd176fba2089167e92292e32b5e992fd48b29b242c00d96edf20cddb59b6b1a6291613b45dbee880b3d2452593ecdb7290a724274bd6097211866e880b013259b6c16e8584cc4b68be9bad122ccb9caa1393e4460a2cd4c960a2cd4c961fb048b3532593ec998e76b30b1132582480b3d2452584ed176fba202cf4914961fb45dbee880b3d2452593ecdb74af95ad2917c6097211a2dd101622469259b6c14588992c99896e1dbc1887fa6ebf48b32e757b (by decide +kernel))
    (s 6 (s 18 (s 54 (k 7 12 0xcae4b5dd36dbc50034fd48b65725aee9b6dc28d37522e14d6a0f57eb6ad5b1d2edd36df8cc85a6ca34c33c1688b9fde7edd36df19b85bc520b4e1469be4411757bc2edb68ce2c8d69b28d3151222f06c6642d3651a7ea45deec3385f8cdb6c176a42d3651a61990408babde06c16dbee95a6f364f05b29022f13040c4490c69a73 (by decide +kernel))
    (k 8 12 0x1285cdbb9053e642168af5a3a06847297a0a0cc842f5468c08e5403979fb44828d3f20648b4b969ce52f414199085b932dbc8019d99665b1588eaf7835f2b4e1469e22445ba6dbeb4748d3b8e81eb445cfee920ad117e12a1e123c0d9a4a940243610901dd6dd36df7cad3051a7ea459a54150243610901dd6e93ea45f84a9181bbdd8ed7cad3851a6f91045d250828522372badd27d48bf0946b23c0dd5ec148f051a7e40c7287848d39933 (by decide +kernel)))
    (s 171 (k 8 12 0x1d36df355a70a34df245ba6dbe535e985b95e0b4e1469be48b0fd87757b823cee3b05cd02a0c3363b61469e2f022c76828d3957222c3f64cd723b4460105a71579c2881e705ab35c2a0c3f6ca1dd5e70a2079c132cd78a830cdeed74db6f0b32eaa1779b65b8d926cf98d778f7a8540858539065c8cbf140b8311ba47234c3be3397b8207c170a2079b2cd68a830cdca612f58502467e236542dc893775b (by decide +kernel))
    (s 189 (k 8 12 0x1297a6542dca942b2da80461dd19cbdc546a0b078879a0659ac3372984bd61484ca237224dc8d85103cdf21535aac170a83e9a1d97bc2881e6ab05b2cd78a010619b35af414e5088c9bba10b24d9f3051aecb05cab911749f0940c8f0374942720a1175b91b0a2079aac17350a833e64cf0ba1990e4b4dd36dbc52034dd48bc1b1990b4d956869ba91781b854f126a005b5008cf9e17595c969ba6db70a34dd48bc1b1990b4d9469ba91781b4c8935002da80467cc2761dd5ef0a3ce0a69550699126a005b5008cf9c657287f8e191e06c3366db (by decide +kernel))
    (s 186 (k 6 11 0x12904bd708042c29ca14808c33241dfd519daf73582e1440f3659ad0066e53097ac28432a16e449b (by decide +kernel))
    (k 8 12 0xe4a0a9b636a8541f561a83f70bf481aac066dd36df8cc85a7ea34fd78117d357bc10f26812830cdcfef06c6642d3f51a6ea45e0d8cc85a6ca34dd48b09d8e52bb3230cde06f92d569b184d823522f0363b5f2b4fd64869ba916e9b6fad1d234f122e7f7097af18991a5606c3f64ce15aac42a0f157b82644d70a2079c142a0c3f7d357bba8f304cd7058a830cdeedb6d799179ba4c8b8d926d722403d44769c55e6099135c10f215061fb65e9abcc13358f20a150619bb1b79f74db6ff3b561ba4c8b8d926f0f6ead403d44719f045d5a1648c3f6394a3561230cdc67c6264649bc0d9f3 (by decide +kernel))))))
    (s 138 (k 7 13 0xd9804186477132d719a349179b45b6dbd4b57b1af4c4971b0cd86e9768b548c87835aa638504a8c840c58787b3490b8e811468a03f561e4ee7f70b87a1fe2d4ec1606d900c3868a15dd6c12a744870114078ad30ef765904a8e01011b8403858757b0523ce6f842ba1a60cf272c591a73 (by decide +kernel))
    (s 18 (s 186 (k 6 11 0x942e6dde9ca1502174a15ea770a523cd008e52f40a230cc842dca33e02bcfda241469f9031113a148e15cb4e7297a0cc842dc82bd5287690c4757b (by decide +kernel))
    (k 8 14 0x146b831960bf522c146b831960bf522dd235f11222d560ba5db2c1ee91a771d03d688b9fde7ec146bbe441178c1757ba4fa917e313234aa4fa917e12a45eee93ea45f819a2491a555ef0360a47828d3f2063943c2469cca6edf04190662c8dc969ba6db70ac069fa916198265725a6e9b6de28d37522e93e01241a98846b36c60e8e97785d74db6e332169fa8d30cf05a22e7f79fb0ceed82f1482d3851a7882b591757ba4f819b234a040f1222e93e12b1647ea45deee12f5e2402a5649dbe41022eaf781b05b6fba569e264869927c1022d323340f22e0b4e66db (by decide +kernel)))
    (k 8 12 0x3a46bb2c172ae445b2c1ee91a789173fba49178c4c8d2b037297a4210e41575b051ae0c6582e55c88ba491784a064781ba4a139080abaddeec146b831960b957222e928421c82aeb757b1db6da73c4b4e1469ba91785d74db6e332169fa8d3f5e045cfec33041364392d374db6f1480d37522ef765376fddb05b8d0ae0b4e1469cab911757ba4a2f8c15ebc8d29d48ba482f8d2b1646ea45deef0366dbc55ee099135aac17291e74941c6517c66a824781bb4e2af304c89ad560b0479c2a0f0f6ca87b922bd60a23bade2af704c89ad560b04c0f334b00083bddda7157982644d6ea0040f382856083abd9f3 (by decide +kernel)))))))
    (s 54 (s 180 (k 6 9 0x194183372b67682df253483091ad319af34cf92dd2f421db6d56bd2b30b71499fe24b1c8120a462b4ce4322cd3eac34501e2c831e34938334d201b6cacb81b34c6443b218d3 (by decide +kernel))
    (s 171 (k 5 8 0x4cb9c5566b17a0472ad5f288e163acb1d078a475c8b384a1603 (by decide +kernel))
    (s 132 (k 5 6 0xb3b7fa7690bf4a2458b334b02abac32b5c68891643 (by decide +kernel))
    (s 150 (k 7 12 0x52517c7a21b1ea76523cd008d17ce22c3d156e153c49a806aea74d9b67c5d0f3402306de2af76582c1003ce6a15070a9e24d400b6a011836d17ce22c0a5eb2adeaedb2400304c89352e446001b7597a6a2ad9731540a78aa0a7d890061ad42b79d4d9b365a3cd008c8766950c00313 (by decide +kernel))
    (s 138 (k 4 6 0x8980a1121a28b007aac3 (by decide +kernel))
    (s 192 (k 8 14 0x1097a05f1a50cd9184d654ad6881160ad61ef40be34a19b2309aca95ad1022c0f60ad61ef40be34a19b23151229a6322f57783472952169b28d3151229a6322f06d27c2562c8d69fac81a779da90408b12d8670bf6d872952169fac81a719062d1022c0f60dbc2edb68cc85a6ca408b0ce17edb46642d3652045896f0bb6da33216982917abb2ad84d13e1ef5e12866c8c26a52d1022c876135960b95e1b5b13 (by decide +kernel))
    (s 33 (k 5 6 0x6609d36db6cb00486b4e1480d39cad124818c8b (by decide +kernel))
    (s 42 (k 6 7 0x1dae94ab6dae5e8a96986641022c76c66db6596a7a5a61990408b03de175d2956db5cbd22956b4f14c117abb (by decide +kernel))
    (k 8 13 0xa6edfbb60b0c831cb1646b4c14ca4fb6de2801a7395a79b598c64594ddbe08320c72c591ad30593edb6e903b01a68ad11607b0cc106418e521699264fb6de28d315123045eaec3385f0c831cb1646b4c14ca4fb6d9a58001a719062d1022c3385f0c831ca42d324c9f6db050034c5448c117abb0c831cb1646b5c9327db6cd2c000d39cad0298c8b0ce17c320c72c591ad3053293edb70ac069fa8298c8b0fd8670be190639485a64993edb60a34fd5e698c8b27d8670bee9b6dda50b42d3051a6392045866c0f60db (by decide +kernel))))))))))
    (s 45 (s 180 (k 8 13 0x196b7e3990a5c2b5d25a8466b6307460923c92242034fc818335cb05c90a4631bf4f9031d2e59ad7a0a728c88c8b3591a656bd3e4e525a51ad0a7a728c88c8b359181ed32b5a0d6c6134808ea364cd13e97660c05f2dcb1647aaf99155a2bd6d48a0476631b2e60a47828337207154b3123fc83772b4dd224322d323c312303d824811e0c722da624751b09be4e58b232e655b460f2aa32a608a1e2c01b13 (by decide +kernel))
    (s 78 (k 4 6 0xbc83d58a88f18215e2f0d145803 (by decide +kernel))
    (s 138 (k 6 12 0x5fa57ab7f8a978ab59cd6a11bad8e1e1a3a5abf4025eb956ac636793a2a7652d56d48af5956e193dd1a8130c990b34661943ee8b3b7833c859b33 (by decide +kernel))
    (s 150 (k 7 11 0x3571579c1023ce52f4e41535a01c88b1a066c91467ac6374945f19174d82375b1956e93e0892af275234678abde0811e66a1535a0a4a2f8ec42458d8232ada27c256e5ebd6691a3303d8e7458c52023d545f1d81488de863749f16314808cab72ae4f409202346751b (by decide +kernel))
    (s 66 (k 8 14 0x4d5afeb2434e08a68f08b09ab5dd234e0a548bd5d84d5aee95a1a704336b30f08b03da6615af45809a2348623f4f9031c9f2459ac8f576f9850ba50aef22303ddd6c123d554b5ac4c8d28123d4826ad69407bc0da6615af458c511a4311d46fd528148b9089063948badbe64030668f2b311799b44831ca43e64032548bccdeaec123c18e522a3655b0519b2344a51ac8eeb689525a4a3591a264e43336895a4a3591dd6c0f6890552d6928d646099043336895a4a9175b12dcab908a8da334cad2511225ca4b4cad2511227c9ca4bd5dfaa511225ca4b03d82fa459be64ba8db33 (by decide +kernel))
    (k 8 14 0x94857a76a4216e48b74f58a5e9ab408cd78f72d542c285284f5d25a817462318dd261d184df1d8a4b56811b3335e3c52f58e42b85cb6572f1ab4297588d19824782a961356b4a854f3123c1e8e6b7749f1214b7cad76394c08eeb7a97274ed60c19b232daf406b3645e66e32b911f8b18b649eb666436b70e64296b56394c08f52e40c74ed633646f922f336395c88ec62d927ad99eaef07a1dc735bb1cc852d6ac00d1608df20cf5dac66c8c668f01acd91799b048f0552d12b586482570a9e624781b8cf85c88ec62d927ad9981ed968e64073a4f852e15aec264c0d08ea3655b (by decide +kernel)))))))
    (s 42 (k 5 8 0x1158fc53aca8f274ecd170ff162ab45c27af95ab (by decide +kernel))
    (s 33 (k 6 11 0x1ab697674b55cab568b84f58205e94abd14b55cab568af5896ed255a07362ab04a07ae55ab2e673696abe56ad9509eb3e76984d03a42c73e42cd124472bac26f910e4133 (by decide +kernel))
    (k 8 13 0x7274f4b5596408ece55ab457ad17eb4f4b559e408ecc128af4c564b28cf5cab565cc724d9d84782833f272359193319a8ad4f23ab4d16e16dd36db459179bb0c8b6f2f4f23ab4f0b3a6db779b542e45e6c3361b2e633515a9e47569a25a8347a5e6d970b60b27db6c3361b03d865080b8b2f3f61b0b5b6a8d9f384812a9f387b055f2853568ba37a2c811dbd2d57a255ab457af57759e50a6af422bd7a990e45581ed14a808edda915eb8cd8f155d46f93a7a5aaf55ab457ae12047665ceb28ad582ecd15eb3e60db (by decide +kernel)))))))
    (s 159 (s 72 (s 132 (s 153 (k 7 11 0x650f16224386eb7491ee9122cc99a2fa6ebf48b345b8fc90b116ebd22cc5768b8b75fa45990ed16ebd22cc4b793b45baf48b345c5bafd22cc8768b75e916625b45baf48b327de1efd287fa6ebf48b3abd973 (by decide +kernel))
    (s 171 (k 8 14 0x14922d4f8d2912424b84bd116a7c6940921258aefd52912424bc55bd2812424b15dde614849601b2ddc25e88b53e34a049092c9f7097a22d4f8d2812424b21dd248bc25024849625b05ba165776b30d08a4b45dbee880b3148884961fbf54a449092fd52b148884961fb29a2cc52125806cb768923dd0b0a68d08a4b27da2ede42e8598a424b21d82480b2bba342292c4b66db05ba167a48a4b0ff82dd0b3d245258aec16e859e92292c9f68b0921dd0b1123492c8760b742cf4c9625b266135b3b5a1e696175fa48859973 (by decide +kernel))
    (k 7 12 0xb742cf4c968923dd0b1132587ee32448c97192244c961fb29b242c00d96ed1247ba167a64b27d82dd22459a24692590ec3242e859e992c4b60b75e92292d122cc3fe8ae921dd224598aed1485d0b09f68ae921dd2245990ed1247ba16096c9984dda43fd375fa459973 (by decide +kernel))))
    (s 6 (s 174 (s 153 (k 6 11 0x2ca24380a2161a280cb26a6721c0510b0ef20a160321d9a413043510b0e124401896d132494f523c066e1453e234af0cef18390508a0323da2d5623708cb649b (by decide +kernel))
    (k 8 14 0x1a51219528617942019ad2254d2cdda94ec7fa478af7794226ddad36e3fd22659a936308a77aad484d366457bbca1136c3f6595581a243516ac30c900190ec73a418db94e2cc4d916ebc15ec9ba27d044c3370914fb2d19d9a4828bc80c8f75423708cb649bd5d82b0808a03349050008f60984862db4cc9213c51665425b14ed4d1fc2dba9a538970d6c8322936c53a3fd25c2dbc54229fd291ec6b63916e41b4526d87ec5ba391ad9062cc4426c19bbcdd1a647aa4324de2608189439ba92f144182190ed944bc1031281325e288304312da73 (by decide +kernel)))
    (s 186 (k 7 11 0x3482434551955ab0c14066904868aa32a61794201d5ee12f4092125a522f8c160153091a73ace2d02a60d178a6311a873ac1be406e4cd597064ba0d98d6e3e97c056e439864685bd0656fa9b800bc7692b0c90c4625b (by decide +kernel))
    (s 66 (s 33 (k 7 10 0x3d3ea45aac160c44c821a26f305831138364b21ccefd2e922f182c198b4bc321d5ef13040c8c832321e260818ca43bdde260819199043abde06eb265a6b550e20ea2b160280d39d64cb2aa1cea2b74cd6019459b93 (by decide +kernel))
    (s 18 (k 6 9 0x4dc2fbe569c664a56476db858e8a031a6eaa34af0174a816b22f0bae9b6d84d5a6cb24408bc4831948634f337898206464d64643c0dfe426e16df2b4e33242b23b6dba48b350280e069b93 (by decide +kernel))
    (k 8 14 0x1560ea111043458602d32447832f3220bc5302087699223d9419de644170921e7efd48f062ac1788821deed120c19bc20bc5e0208757bccdd248bc252323a4fa917e12ad6c8d39d24892bc2323bdde06d1324e94afc1a5c7091b9344832f305a2706c96436ca220868b0c0273c4c1031948781b95b3514ca2cc039399db660222086cb5860a037491e0cbcc882d110437491e0cc68417aa20879fbf523c18ab05e2981043bddfa488198c178bc0410eaf799ba49178c4c8d2a93ea45f81db234a4e74922f0958b02477bbc0dd248a49d295f815e1237261fb (by decide +kernel))))
    (s 33 (k 7 10 0x14161aaf28403050586a0501deec14161aaf28403abd838a83b0d48a03c483066c178bb5c28821deef13c98a11b5c1329022eaf781b151093407aa2076c8d06d561c9bcd5593c168be3749963b6eb04726321a73 (by decide +kernel))
    (s 18 (k 8 12 0x3385f74db6e332169fac81a788911619c2f86642d374db6fd640d3755a22ef76cae4b5c164adb78a0069864811733b0ce17c7295256dbc520b4eefac5406986648811757b0ce17c332169db60cc10d30c90904586642d7057a5b6c26c10d365da2045ccec33216bb2ed616c66db6c330434c32408bbdde17597696982db6c768d365da2045d5ef03785d05b6d8ed5a78a406982b7f022d3984ddac2fc664adb6195a6448be2e869b93 (by decide +kernel))
    (s 153 (k 7 14 0x12d860552e1686c4e40b558408a03c0deed5285a1b13939304b2d86d4a1686c4e49ce93a3c7a9011d81db34830be8df6d1b6dde74d6c14d20c2d82db6c1242fb793bbeedb6d51dc490aea764589214e161deefb2830be0b6db1502bedd5edc9d2529728247e3036e94a7af0b941234e619b (by decide +kernel))
    (k 8 14 0x1c9118a83b0d48a033cd072beead0894bbdd826c3315072c540a5d5ee928be30ca563b646ea459e5ca802a977bbc0d9a91e8a0cc66c941609821a7315100354b3505241b558727aad5dd440f334a9634134818ed240cb06c206a0501deec5443558c541de5080757ba4a2f8c32958660a46ea45d27c0652b05918a9177bbc0d8e48f450663364a0b04c10d398a8804074911a106d561c987ed97c681da23b00806ab099a083bdd8a884501b5585541d5ee33e0954f31238cf805aa477bbc0d8e74430423b0e4dd294f5e05335234e619b (by decide +kernel))))))))
    (s 33 (s 138 (k 6 11 0x1640025464200ab0e1412a3218c0ed6b28361d5ec16e3a0451c0608a03b4a9e030bc80ef760b71d0228d8228b00793b850ca8c840e9ac3b48b08babd9a54308480ebb733b (by decide +kernel))
    (s 66 (k 7 11 0x1191232c160c8cc821e25960b060247a54821d5ef13040c070a42510e677e9f522f182c1888821fa5d245b640f82d9419e2f021d5ed138c160cc5304399de66c53e40c722da62463b44924ca9583317810eaf775b6512f8a67c96d903f8a0b74a568d00678ae9318821a7374e13d3a52bf108523c391b93 (by decide +kernel))
    (s 54 (k 8 15 0x2281d42ac0e1dbd86199045836dfa1cb4434740ed20d4cd31942c0218fb6c900153bc4c95c6e161d76e93e0152b0591b29022f0365900a1560688821c2c3a4f80ca560b23055a22f0377bb65a276ab00a83bca100f12334199276b41a0482d16bd08781b84008306a694189edb202a76092171b615db99de249325a28335534a802e0b04c10d39c252f7a87476012e4231da87e123d5f1b93 (by decide +kernel))
    (k 7 14 0xece86aeea207998d80e14b048d6ca4731be4cb6c9080c11406e9426cb7088f61348a40b3856014c94ababdba46b8248b0639765487862469cc7214003284c53ab8591ee5780532ae5166e4f94af55018e5471961b2d081e2ba4c6436512f05eb2019a532c978a20c10d398257826a6321d27c28e042c3bca100e6775db (by decide +kernel)))))
    (s 138 (k 7 12 0x7cb571e29190d1a98cb20012a3218b0c160787b2cc0206b71f0228c14069943b861e4ec946a87e1902a9da4d0ad11e70c160775b8504a8c8401561deed120012a3212370878818709c0420757b (by decide +kernel))
    (s 18 (s 174 (k 5 8 0xb902129b304a2c086d4c1a2fca123e8ed309367d9c2a2c66b53f23490d1a73 (by decide +kernel))
    (s 186 (k 5 7 0x35de3c5215b9065c9191a16f45b708148bfa10623 (by decide +kernel))
    (k 8 12 0x18360f5a3a469e2208b45b61a0f7cad3748d3f522ef778360f055a6e91a60b2445d5ee93e128148b2da624749f0940a45cac8ef76394ac59182408babde06dd235e9214208b06394215c2469cc1235c8818e46a152372619c2fba6db6ca94b4fd4698a81e24458670bee9b6dc6642d374ad0d3755a22ef7619c2fba6db66ab4fd6486982d67d58340c909153b22eaf63341bb2c1719dac332081163341bb2c160c84adac15688bbdd8cd06f19dae86ab14a0b0c9022eaf781bcaee7683d9569c664adb64b648698a56b81169cca6bd369960b74db6c32b4cd602b7921a78c9f6a488b7266db (by decide +kernel))))
    (s 174 (k 5 7 0x5900c1432c0c130432c864071961a8c530431ce2c8e0757b (by decide +kernel))
    (k 8 15 0x7254f1a308a4db2c99c723ccd36ca426b04b9106a7092065e3f5abc23ccd2a58d62648c7092065deee15828f4c0d11043150222eaf74905f18652b0cc148c54488ba482f8c1646942a45deef0360a63419c654a4a0bbbead7022d39d274587c88d16e90fc247abe3726ca25d1325a56305aa833c5302086e923f182d9419826086e923db207c16ca0cd11043cfdfa91f8c160c24c00221deefd2e922f182d9419aab0e043abde66e9245e076892469509f522fc02c148d2939d248bc2562c091deef03749229274a57e0551e1c8dc9933 (by decide +kernel))))))))
    (s 54 (s 144 (s 78 (k 5 7 0xca87f676f5a705e0323b7680bf4f1775ba4cb (by decide +kernel))
    (s 33 (k 5 8 0x1094bde8550f2325f1c3a3dcf0022cdb7f6b7023e5e163 (by decide +kernel))
    (s 42 (k 6 10 0xa4c85cf8d32606847cbc2c7094bdea412f8d11a11f2f0b181ecb24b15bd526421dab12dc25ea412f8cf22ad588cd6c733b (by decide +kernel))
    (s 15 (k 6 10 0x465ea92879192f8e1d1d4d2bc61c2011f2c2f0ec7094bdea19192f8e1d19a8172ed6e047cbf34070ec607b84a5ef50c8fc2e4466b63d48b34625b (by decide +kernel))
    (k 8 15 0x25fbdcf2a57f11a280d9443d68418cd5a6af54096325738041088e94d3810627b5cd2e8c8b64bc029c221864fb65f0f50e8c76a011da6c619b25b057bd354ad9ac1a324d8a88000b560bd22c8d0769b1c21911d2a013dae6974645b350a6b96193ed170d4007688ed36304a0c3364b60af7a6a95b35834649b99d820fd68a03edbf791e1fc8307435762165719e4474a804f6b995ba322d9a8055418535ca06193ec72f5088ec1aa0d1866c96c15ef4935ab14e94632da324d81ec1608a6ed785f8c82c976db05a4a56d6b4dd245b294ddabac52210b1a625b (by decide +kernel))))))
    (k 7 12 0x1ea19acf82459570c0c10be9786a3354067104345161001b2d30b971b2a0d871b71dad6833cabcf722722cab4ce1dcf0395a5e1a8e978e20860ab4876186484250b5c8b301d5ecd7ef73ca95fc4608d3560f0b1e2e303a1b82410d0619202cbce12160399d98d1593893154aaec341c9911725aaa91c01ecae7e2d952b82e154033c5106a6321a73 (by decide +kernel)))
    (s 36 (s 144 (k 7 13 0xb4cd55ed5a1e812aed66aaf39a04c163d970760aba56ade846f948d19e5268136a11ba37a04015643b1cbb72a05ab5ce168de84b60db39a0cf27241aec3542e464ce3387a2bd6135c846f9b1f8c478a4624655b (by decide +kernel))
    (s 153 (s 42 (k 5 8 0x629df0b35558354ec62cd241801384a13d60e1c0582ae10230d42dab (by decide +kernel))
    (k 8 14 0x65339674136d14a8d368366b7cb53749968a672ce826da2951a6d06cd6d4749977bb44b3a09b68a5469b41b35b51d265e4ee1601051b910c3fc91757b45a3491b5f96998d6a5b6d96c368b4696356998d6a5b6d164586f2768b46973d5e57e5a6635a96db459161bc3dbcdbec1902e2c42bcdee6888adb761aaf631b34904551b0050182c04551a280f558787b34904551b00501deed13008284501b0abd90ed12ec06793960d4291a25121a880c2f20321d933b4da66aaba56ac16030d1c25eb1cf5002ae1357e2c0d1cad2235709427aed2ecf728a2c0195631b448f0146ab0d14060802ac8775db (by decide +kernel)))
    (s 171 (s 42 (k 5 9 0x2d7533555daa1137763166920c009d2e1ef5e2b576942e4e0cab (by decide +kernel))
    (s 6 (k 7 13 0xbc8107355b522bd60ac346cae5e45588da4e1c00a6c122e578676737088f659d065ba5f155d46cd24115476ac345018200ab21d8e4f204766d509d1bd3e6415625bb59aabce6813a5f0d5c25ebc5d1b2f91565cef2041cd574be1ab84bd60ac2181e8f7379019575db (by decide +kernel))
    (k 8 13 0xe6af956af4425ebdc802aed239aad15eb456af1747b900559731c93623dd80cf2723534fbb10a464ce17161b2c0d4225164b7a3508639eabc80cabd4e1fa711ad5c25ebb4bb31cf55e4065581ec72ec7a456af1747092ac4b709abf1746235ab84bd769767b90055973aedc2410274be2ab6a0561a384bd60802aed319c3ec78aad15eb6ac5d1f2802acb9d4d02426c78aaf17472b488ec6ad1709eb0401575db448e5d9833ca102e84e582b0812326643b (by decide +kernel))))
    (k 6 9 0x2b3a1a9ead2ecd32b44494f992d06f52148eb2ec6a7aa4e8c4b75db052206027cb722da624655b (by decide +kernel)))))
    (s 45 (s 144 (s 78 (k 5 7 0x3f7c2853e2e5b1b28370231e2b51adaacefc0e3 (by decide +kernel))
    (k 8 13 0x1cd6fd954b55e0b59ad8e92233541a344a96e782d6952119b28b75232d0c16425779ba71faad770a465a18ac9c81264b4ac0f7e9063a5cb41a35e488b35712312da64896928d646995a4a359187ed32b4946b2327da24154b555ad28d64607bf5224a9025b05ba359182dd1ac8ef760b746b2305ba35918aec12424096f2760b742c9157b99da33266ca57f1cc80e749f1214bb540b596d1552cc0d08cd46ac70c252b8cbd65b548c48d171e3351ab18a8be02521e181a1181ee1297a2bd7e1f363a4dac5623464625b84a5ef44350f2345c78c322c70237cd8e67655b (by decide +kernel)))
    (s 180 (s 78 (k 5 8 0xad67f14880f82c13204996580092ef3212b34833 (by decide +kernel))
    (s 42 (k 5 8 0x5a82e1257ea94f5be6c609721184df2f18a9a5c2963c3123 (by decide +kernel))
    (k 8 14 0x7322b7e3990a5aaf05acd6c6b91183c1068c154f055afd20420459278014977920959a8ed71c8ff2414f5af481041022c56848effaa4c68725de64104ac0f7e90646649cbf4992491219166b2ae391896d944bc93281fc505a245bc84ad16403384052f0c8751b266ca9b48b0552f1482d6ca412bc783892d94154b5ac4cbc8e22f14888496ca412b03dc24db8345b5133e5c3a312dd76fd2e9321160c7214e82a9182a9eb40a45c815ae24b059095b64086c19ad4d32228bf287868c4b7795a2931a1ee4c92b65ba71cceebb631b (by decide +kernel))))
    (s 153 (s 78 (k 5 10 0xade2a05980e154aa8e05ab0dd2b928f881668403 (by decide +kernel))
    (s 42 (k 5 8 0x62a1e338596d5231235c807ac5716fd7e3151e290d1811f2ea78763 (by decide +kernel))
    (k 8 15 0x5e6e8d6460f021de6e8d646888218aeef3746b23c531888c8625b1502b6fd6642750299779ba9042af779ba8c90cd64781bbcdd1ac8cd48751b04c807810f3364fb45165d0a7c886ccd168d2c6ad374a11a96db459161b45a34b1ab4dd2846a5b6d96c3793b16eddfd48162ed2e5b2d86f336f37d379bbec635a96dbb0d57b41b6df4275190cddace6a13a8c866ed793bbcdd1091b599b41b6df426d197555ed1982fa6ebf48b305165d64ed17685974433368a890fd375fa459d5ed999732c826a6321ae50ec311b04034551e2c0c1fbf8ac1a8120f131fa705010e34675db (by decide +kernel))))
    (s 78 (k 5 8 0x7a81070aad586390a518ac0dd38942c5803 (by decide +kernel))
    (s 138 (k 6 11 0x2c805043d5878b081da6a9e915abc5d1f2802ac637434afe4a80e839a91aad7cb6361ad4232adea40b900cdd66b230c990b34676a878b2e9121b33 (by decide +kernel))
    (s 174 (k 7 12 0x553c72b5fe481170ac0888496f970c12bc48148e86a5e458e24392db2c16bf5a0a5b28775552cd502d68d8e16fb5108cab6991cad633768825659ebdc7091a334ca256b0ca5763647496ccc0f7598ad183d1cd66d7bcd411a80c2eff6999242629a5c2f44295ec8f6091e2cc9468015625b (by decide +kernel))
    (s 66 (s 132 (k 4 5 0xe94224f81662972bac53e443 (by decide +kernel))
    (s 42 (k 6 8 0x6a5c86690066e922cd647a92205066e46b23a8dea4881419b9486583c80283322ccdea489c819234b7abb (by decide +kernel))
    (k 8 13 0x6a84f54a32d564738d540b5581c656948164bf4c911799ba1ab4aaa5910ad824acd4c80a4bbadfaaaa96442b23bca5781b35427aa51969b5c62a9405aac0e3307831d243c64f22f337abb051a2f7356105b2e173480156bba60b1a14d1a11799bf5addf952fd2408bc0da65692a4888d64775b12d96402861021a5e190ea3779ba35919a90ef3746b23201fbbcdd1ac8c813eef3746b232179ba35919a90f4b6ca6a43ccdde6e8d64642f37520d487a5b04c83521e66c3f779ba359190bcdd1ac8cd487a5b04c83521e66c9f7abbb48b2e8d4866b2303dde6e8121c812da33 (by decide +kernel))))
    (k 8 13 0x50d5552e36d0e0b59ad8ef21411c3c3461932fa182104d13a9492134cd8d047b850a6b98a167ca00ab18de2de3c52f58e42b721cdd61201e08d19b2e0fc3bb2d6ed554b3584a0d6be5b1a6468c08f07a57fc1ef8901cd554b84f85af96c6aaa7981a1181ec732307e1dc7322b76aaa5daa05ac52f4d423e5e16312db2db5f3c80e6aaa5d256bb00b9d85269b118cd06e0ed6ea081705d8d7a0f169c6d0592c8bccdb2d8cc80e6aaa5daa05af96c6888f4b7094bde857c6296a11826c6ccf57655b (by decide +kernel)))))))))
    (s 144 (k 8 15 0x328179a764297a323111592d82acb68d09ec786ac52d942deb45ebfc0215a280f13aa95e0460dc4ac8c8f7ebb7a1315150ac0700a68e816608d002aeeb689048d344803374a1f74e5dad3534da148dd235fd3244583012e58aa3c39187ed1209f034d14803345ba72c57848c876f9bbc81ac8d1993374dd0a8019dfa4564b350a7cb831fe8d704e0d17125af325d4d9b33533f4617cb83483684ea3282c1fbc28134c63cd96b3f2535b13 (by decide +kernel))
    (k 8 13 0x2a3ad40ce16f960f4486656dba4a223b120c984df27290b4d1dbc32e0c9e29821916ca0a0ce96d447e0d42a476db04c2e5878b03040634ed37911de469a24322c99c8df51502cc070a88b95518ac0ed5868a1e03627bb5a985fdda64d168aa57150acc9db6f176f90890d6982d4fc40d3048d72064b48842f71b6b22cb98217ca4cbd0e1e2c041d240729b04971dfef94af3d724ed76931c375c2151591ec576f92427f90e10600059ee401575db (by decide +kernel)))))))
    (s 39 (s 72 (s 132 (s 153 (k 7 10 0xca1e2c200dd61943c58890c1baf0f60a1e2c200dd763b45161006ebabda248f742c448f748916787b048f742cb1d82dd0b2af64cd16e9122cd16ebd22cf0f68b75e916763b45ba448b3abd973 (by decide +kernel))
    (s 189 (k 7 12 0x8bb7dd10163cd1a1149609200992c580a2c14f949775b267097a0490f1a5112325d76d176f21742c79a342292c16e9122ce4ac768a42e8588a42e85963b05ba165d6c99ba5ef874609b1be44609f1d76c87619ba202cc1a342292c3242e8592563b05ba1602dd0b2c764cdf2b7a522f8c12e423bad8a572810b35f17583e059d76c4b60a1f8b75fa48859973 (by decide +kernel))
    (k 7 11 0x1097a22d4f8d2813e525a2edf74405829fa11259b6c1240588dd4964ce93a2c3e447a9f1a290ba160a7e9122392cdb6294221742c26643ba57cad6946be304b908e9245e128d6e8f292ebb609202c448892cdb609167a48a4b26625b050f2534d75a2459973 (by decide +kernel))))
    (s 33 (s 153 (k 7 10 0x454f354005890e407aa078e56b2023840f126aa5f003f51da05d1064862336dda805212f52144233e72b459356b15d52280c99928a7fb22c8480c6772b8ba332dc2d7e611a623dd5173 (by decide +kernel))
    (s 144 (k 7 11 0x84f2f16f4290ad950b8572c76e120c47988e1597c016e912e14294b0cc5487211d76d722aa5ae5001708974be0068903d1dac782336dfad81095e25606f0e464ced4569f600d6c14d296e90a6012cd6c1208c8f3119f3 (by decide +kernel))
    (s 180 (k 7 11 0x491e0a34fc8180a148e540397eb60420d924afc04d0a3091933c48d7249164172014819aab64001625059b6f1295e993fadd725b640f82d54c03304c10ebb6cbeb4898419d22e09bb8db29a5810bafd285bd304bb069e46b2392e134dc3c009dad11a34c88192059973 (by decide +kernel))
    (s 189 (k 8 14 0x81a3b40b52f50a3012d140619202381b19018ed1a017ea258254b05bb7c908ec7749f01920958cd91ba91749f01920958cd91fa91757bc0de299f27893182d9419e2d2f0c86cb27892140f82d9419a2208763bc4a503194878982063290eaf781b26689d5fafaa168bd5c3d00f04659010012a3202ac3b1d97394bd0a42b6542e15cb2db84804659c4c40d4104501c254560f1865cd1a1072a50090d161a280c99dd6d9696d13fd76195069932718b75f82c31d76f1fa778ad3ed140689b79a8252dd214c0259ad1e20119f3 (by decide +kernel))
    (k 8 14 0x1af1ef4390ad0a15cbe583f0a523cd008d720112bdd12d4c2805e2a963b7684b45a241411d27c028d12b15b23c4488bc0d9b6c5267c9e247503e0b06dbf4396886883344e13d78c4c8d2b037ea95e317848e32404775b2676b4f80466423e302dd225c285297c9a2e25a4a2023aeddad3e1c80f154b74e00a0966b60900f0467ced5d48bd5fafa8568bd532f828cef5a29bc19be11973 (by decide +kernel))))))
    (s 138 (k 8 13 0x5aba917abf58ad1709eae12836f840b1e08fd687e14197123b2dbc3c53103e5a1fe28578b23b6cb0e1f26888a0757b95f502a1dba9881cac8ed102e1d2ef1edb7fb22d5fafa886a95178ad5d3264c4b542988ec77ca0b0f96ab45cec946a8778af5f69682b85b8308840e15870eeb79fb2c8254600840050ec3bdd9a5849f146b83242178bc74175924099a48835c88192059a73 (by decide +kernel))
    (s 18 (s 174 (k 6 10 0x4da146dc126a436a7e509a2c141a365f08e8ec62ad70a14a5c25008ef77094646f5e2136387468e81a11b93849b719ad4c1345f96a40844d1a73 (by decide +kernel))
    (s 54 (k 8 14 0x3b6db1aad30469e224458edc2d6da3324a4b4c11a7081e2445a2dc2fdb66c9060b4c11a6ea45deeec7785ddbf76c165b6e702d0ec2b82d30469ba810822eaf63341bc676b5582f11222c66837076b4cc16ea45d8ec2683b592d5282c93b7c82045d5ef037e95a6176b3619b0dbcdbcddb6f4ad19713656acd866c36f36f376db0f6895bc42578464781bcaeedf04e9b6d86687e15c1698234dd3208babde5776f8274db6ca6d0ff82d3d5fbe2840d3f522ef76198274db6e32b524b4c522069ba6411763b7260b6df31b24b4e86a9494164b5296bb260ca4b1a78bd78a056be045a73 (by decide +kernel))
    (k 7 13 0x1abc414e4237090b7a4740d08dd235f11222d560bc1b07be569fac90d39503c488b7cc883c11a6ea45deeec7608d73582df2208babdfa91fe313234af511e128191d8ee93e12876c8df20a2322eaf781ba48521390288f5789e909cad446159fb7ca1050288ef7775b0523c1234fc8192b23724e6091ae0922fc818e408548dc9933 (by decide +kernel))))
    (s 66 (k 8 13 0x527c6264695891f04ca0cd11043ccd90db4d8f4467c1a64781b31bd4658ae32dbc374c0f0f67cee7a17f2d0ee124207e9a1caa108e1dd6e32f523c14d34c0441a2cf03749c20e5a6c7a293841cb4d8f1d1e1ee86cac9eb366980829d16781ba5dcaca64f818343954211c3badb9384bd4925784c9891ba529ebc1a7848cf9dcf42fa1d09210306872a84238775bbddead0e91d8b0345aa46287ea15f298e1a73d5a1d23b16070a8287ea15eaf1512d5290f8757b (by decide +kernel))
    (s 150 (k 7 12 0x26e89ec687a15e1e38caa90f18ad0a48f036caf46be3d160d6c1201e08f0f7eb43ffc9bee196da1d0da7d03badda8724ef5a2c1af8cb6a011deee93a2c1af8c76a01e08eaf6e905924ade8d6477942f1b93 (by decide +kernel))
    (s 54 (k 8 14 0x864fe34117429632da234c8d1884936d97c1a6e6815a9c654968cb84bd02f8c32958ad91ba91781be5304db54d37340ad4dd265a6568f223b1a30f608256b4a05f1a323c0db93a5dc25e817c6336463352be4c50288e4b750222e193f8d0ab630c8f046e4eaf723428d225a22427b15b71b44463ee11063bd4b0fd44f71aac1e0160a231db2442e36098c7d8aa031dc2c3bdd96d13e3f5e2159a44b4502f21faf1f62bca2589ec55018ee161b93aedba709e9d2958245885e3ec8f148d26391a73 (by decide +kernel))
    (k 6 10 0x2868e559e8b18ab5caa96d9604047ca578e54603161a2dd043b54103bdda0d16f8d620c59889794226da73a4a323f188968e13630cc5487211b93 (by decide +kernel)))))))))
    (s 144 (s 36 (k 8 13 0x2b24ac560ab6a7a840f0c8961911e8eb2d44a559670b46f533bacb542746f408d002ac0f709abca9a97385a37a12ddad5ed479c055bd42079e44b6511e8eb2d4797ce0cab2ce168de80f7ab4be1ab84d56ec7a12ddd6d4681214cb2508855bb1e94681214cb2508855bb1ea676a34097932c9422156ec7a03d9f32562b057bd353ab508d192d82bde81d1eab5733b25b057b53d2e4468c0f66db (by decide +kernel))
    (s 54 (k 8 15 0x1098646f46be387466b63870b6f021e08e130c8de897c70e8cd7458cb692d02f576b702303d9e5cfaa234501b56ad8c52d4f5a10625b156a05f380d9569066b63c413b58247988c55aac62838cf8b003bc8276b702399d8ad270fa18846d48a03b4d8c52d4f4aa07e8d0625b156aa4a3e301b2a0e1d1632db7902c13b5b81181ec1b7498646b9f192b108d736384c3237a25f192b108d736303d8a5ea96ab85ab12dc25ea191ae7c67911d899d956c569fe2aa5ae50017ea8712e328f8ec00ed255146ba31190ecf2e73ce811b5584501b13 (by decide +kernel))
    (s 45 (s 78 (k 4 7 0xf1e1407ebb0ca5580c66b4eface16e3 (by decide +kernel))
    (s 60 (k 7 11 0x44a5783591d252bc1ac8c0f7794bdea478054bdebc48bddc65ea478b1d82a5ef523c55ee6760aa7de52b5a359182a9f794ad6a1e12303d8387a53d783591cceebb60aa7ad251ac8c154f1cad6946b2303d824586b23048e4599ac8ef76091c8b33591d5ec16e8d64763b99d933 (by decide +kernel))
    (k 8 12 0x50d93864ab8f12b2da4583a24b355ac542fa0a5d251f1e8b020f9bcd35802cd48ca95c222860dd0b1c64ce86c9c168f12b19a45d5f5eb9908879259aad7b9002a15a96caf48f8f4166c620f98247d2a97e34d3154976a2ca0b5ba482562bc2464cc0f7e9f206025cb04c988d39222ca6907cd33b10a4729a50ac328c8d0b6572deb562a55eb11dd6c7322b7e4aa5c2b588b10e8ebb625b (by decide +kernel))))
    (s 18 (k 8 15 0x169abc94ab6a6511159ad7242b488f46297ace6b2f8b155b2888ae95ab14bd68a011a30fdd64a99444574ad5a2bd699840b844b8488f4643b1cf10a42bd5f1210b6572c40a5eb1ceaf16290af57c4842e3321cbd584c56237a06d83d7f8042b00995a4267370818ac8f66a14f5459f2802ac87775b048d724dde45f92283345ba72ca6907cd32148c7235c1245f9031550fba72ca6907cd33b10a461fb0491e09f034fc9148033729581bc39190ec99f6409579532888ad96c786ad143e29eb2ada2b922dd076ef3740e0d4d9b301a57a17eb25318f324ddf220bb5b04df46172b59f24c9735b13 (by decide +kernel))
    (s 78 (k 4 6 0x5e41f1f50a880ad86e83bc470d46a1e03 (by decide +kernel))
    (s 153 (k 7 14 0x1d34b8582a56f5e0a6907cd32148e1d3be6c6f48f8cd6a01e08e936a8347a9b1a3e3876f1e08f0f6abf7914575515e5c08eaf70e9c13637a47c6197023b1dead84bdebc48c0d9f384c32385ebb541a345c78f53632cbd4e62b11d76ef297bd48f00a2cba3591933bc904bde81385c884f8ebb68cc3384f50c8cd7c6f9b1da5e8aa284655b (by decide +kernel))
    (s 3 (k 7 11 0x33850c8e3321eb35c1e335b1b0d2a7a958ac474a0911f846474a0911f8464757b948539223423badd282447e2458ed13794adea4783e6f9ba13828b12bf10f091d76c1c3de92bc1ac8c99a33 (by decide +kernel))
    (k 8 15 0x3a709e8152bf02a8f0e470bdfa194cb791558d1f19a9b782403c119f314e17abd70c8cd7c659b188444e250817a3aeda26f295bd48f1097a220516257e21e123aed8387bd2578359193346749d161f223f053483e6990a460e1f24f40a95f841a85234e60e1ef40c960a95f841b5990a4757b84bd0721d1b2d8e977194591c2f59af8e13ad1cab958e15051c2856877ab15c311dd6d95e9d7462be341a04b19a9b782403c119f384c323657ad171e3840f12d19670ac709d3bd156e7845623aed836e128af5c32345c78f97858d56475e5c057c04655b (by decide +kernel)))))))))
    (s 153 (s 36 (k 8 15 0x397549b6b92a34da0d9ac1284d4ef265a247da7ebc5eac568bb1a23bdda2e0088ffac5eaf1a2f544763b151c98c8ffad5118345b2f5757bbca1732ea42b4bb34e679b057bd03a3d56acdb769aa1cd86afd69a632d85a384bd608d002aebb7db488b205feb65eae8926bb1e8467cd16d0d1a6f9625a6e942352db68b22c36335a98a34cf2e4b4e732789108d4b6d9640ba148b0de1ec6ba8b822fe997aba22c88ec762a608ffa2c88e8917ababd9cd04a1332ea09b210b4e6b9aa84bd769767cb79019575dbd4a10200abb4bb33e689c4c40c862d51dab0ef20326631b (by decide +kernel))
    (s 54 (k 5 8 0x12b9fef256211b56ad8d948ec106191c9510c580a1603 (by decide +kernel))
    (s 45 (k 8 15 0x1e3c1faec42a0c92e3f502fca1e208663657ad08b8f1ea6c7498a119f381ad4c51a6f9625a7a902e8522c364925c8917f4cbd5d108b1d8a9823cd7eb1144cbd5d5ef56a9a915eb76729575dba4dde85ccba9142d3997326e8245ca74584ade8d646cbe324904bd6a1e123e4f8ec0e6e8475db39a8404fb8f0c6d665d5db7122fea8847558ef26990ce47fd5108eaabd9cdbca1304ed665d55db2e62b2a058ed03f860916197d44cd1996d5af43af34fb6a6a469b8da7cd4d48d3b1dde50aeaaf7a923be50bba448b3266ccc540f301c2a46072aa36008b74201b13 (by decide +kernel))
    (k 8 15 0x10a7557b2da88e2ba5f0d5a2c53d70e1fa776429d5574ba1ab04a13d65ccf369aae95ab870fd1bd026110438af9401576b57b532da88e2b84c53d655b75e22bd6092e3c5500109cab65870c5283002dbc5b851447b148b3e500558c6c1fbec125c6d96001098a4a3e4ddd063bc223d9a8a5e906005b70a2cc1005590eebb68c1ca8d54609821ae4e9868a03f48a48bf2060cd72ed5048c6368c1d1219aa8ca985e5080643b448b77ca1775aa222b6664cd183954af851b047e90f01b13 (by decide +kernel)))))
    (s 54 (s 180 (k 8 17 0x3128404b922c8ed2478d0cb92dd2a44407f132a57059a4003324f0840b2198d65ba1278b2772bab491e4b46999725a2419a648b14560725c164981c2102c8607b048974222c9c968d732e4b74a24590c148f420333534f997541625bf491104590401982d1af24991a7a705d46eb287901591a2dd7e933f5509a10b32e64bf7b9ec6a81e2483d5b0d5c647baa8b00b45c623bca100c1b6597a258aeaad284c5d2b5655b156a1552e102c122c12e323dd545805b811de5080643b15838254654c00313 (by decide +kernel))
    (s 189 (s 150 (k 7 12 0x1728a97ca804b35018a9b7403c11ae4554bc540259a80cd6a01e08c0f6b95212005b4465ce06b50aa97ca804b00197023a8dc227e2b560032091e623844fc56ac00a8247988c0f7089f8ad5800c825c623a8dbae2b560054465cc1b6796af3bd580c865c6232ad8ad3fc554b8580960032e04643b2cc050c00313 (by decide +kernel))
    (s 174 (k 6 11 0x113cb59b2be181da680851824345161001a26181a24335518280ee3699148160aa04663b85bcd01182d31a650b91151c78fb05ae740c3 (by decide +kernel))
    (s 168 (k 5 7 0x1d794ab8607a9bbd46888218aa00a4225b0c17b68842c5803 (by decide +kernel))
    (s 171 (s 138 (k 4 7 0x1d5c7df0b45f502d921e08c1dbc58408b (by decide +kernel))
    (s 132 (k 4 7 0x2da54dbe0908535683492c3239166408b (by decide +kernel))
    (s 192 (k 7 12 0x1c3de817c78b231da9582ad1822e12f40be3f4a56336460ab4608b06da2d057a6846582c3320811655b79af5c1bb288dac96a94160edf208117834168f108b4c522069b2c161990408b06d83b7b2c161990408b2ad896ca6ede24057a6cb05a101568c11643bc4caf0dac198a0505b13 (by decide +kernel))
    (s 204 (k 8 12 0x85d541030ca8c1618243f53045c2865470c0fd52986090dd4c117abbc2eede0b27db6f1482d3756105e289c69ba981045896e95d5078ad5de4800c168f046b9b08014580305b243c1181ec76e17f1482d3064fb6d8a4144634dd4c16d1191625b06d84d6520b4f92236b35fbfaa2a0b7c8822c14c68331488dacd7efea8a82df245eaedd36dfc520b4f731505be4411625b2adc0d840b52f50a3012ef240066b50610f04643b (by decide +kernel))
    (k 8 13 0x74d0fc76bd319a54d08ea608b74d0fd36c13d3f4bd0a9a1115a22c0f653468bdf15c417ab85cd02a0c4b62b55bba68763b5e9865eb953423a9822c56ab774d0ec76bd319bb454d08ea608b03dfa57bd2e1734e941bab082c4b60db74d0fca8847a3e48b25ae9a1d951088bd37c8822c0f6e9b6fe2ad314c16f91045896cab62b55bba68769b609e98cd2a6841512304590ee46ea76fb1b3c2356105cd313 (by decide +kernel))))))
    (s 138 (k 4 6 0x11300028ac99c860b558c3 (by decide +kernel))
    (s 78 (k 5 6 0xcee8ed6a61932e6b120c6582dd446d781b4506eb16333 (by decide +kernel))
    (s 33 (k 6 10 0x40d00e9520f00b8cad0960952c96950123cc463b48357f51add244ac32c56950c64b6494bd2d96d2a6de8b60b657a68444488bc0d8ad0479951080a45a325b33 (by decide +kernel))
    (s 18 (k 7 12 0x116e17edb3648305a608d381aac5222c76906afea65fa8d6e931bcd2252f4b7894203b592d5282c12aeaca7ca445e06c32e5216bba6db608d305aaca7ca44598d225ee2982e970b9a74a0f4b785df54a90b4c11a64b69f2911781b06da2dc2fdb6acb53d2d3652045924c0d4d696c76db68cc85a6ca408bc0d956c26db62dab5eb36d6e91a6192045b33 (by decide +kernel))
    (k 7 12 0x4307001951fab0e14410c16d3e56291163b48357c570658d032798c96c9297a5b29bb792d5282c96ad3d34212da7ca445e06d736100e6c00c33242325a4467fa4122dc9a9fa8d7935d24ce818c954bd2dc25ebd295fa7c65b6464b69f2911781b06d96d41aa58ab032cc0646b9a054f15606582631ad2d96d5aed4423d194811781b2adc647b951080a45a325b33 (by decide +kernel))))))))))
    (k 6 9 0xb4e1d89ced5abc2c6ebaa078940c8304182a10b00609952cc958670f630be4b0a1e22cc9589c623 (by decide +kernel))))
    (s 45 (s 180 (k 8 16 0x1596a21b27111583a345ba7ad338a416bd51125de482566bf971c8c12408f74a52d0d3f205420668b74e584d0a3091896d134a224b52c55aef2412b0580c24607b65a1c3ca96b5a11b19a813811d46c9988d063b1c817cbc59197365adfd29160a95eac978ab5cad052d969441160a95f2981e4966ab5aa8529607b35a335a9d1267cb874625b95f5a1d926477c2d7440cb9d76cd78f0a7a1488c66b96e942c46831c91647e5697665cc154f5afc9022e44261c496ca2c4ac66b5736517943c34625bbca529012e32e75db18da30704a8ca855868a1e88b301b13 (by decide +kernel))
    (s 78 (k 5 6 0xbc83e307ab042b4489870f92210f44d10816603 (by decide +kernel))
    (s 132 (k 6 10 0x233e2c43a37a957bf408d32895ad2bf208f37c91725a65692888b69149607b2cc5353d2e5068c4b75dbbca15d17314be50b14f910df375a2459933 (by decide +kernel))
    (s 60 (k 7 10 0x5248bc06458412b1591a25eaf2412bf06bd52303dd27458105991f8a8da24154b355aef3b4412bc5eb96449c8c123c154b1cad7792095c26ebc1548c0f75db44a90e56b054acd64699555aef2412b3591eaeef37440d64751b2678ea98c8f25facd68b3502fa0463364fd5973 (by decide +kernel))
    (s 24 (k 7 13 0xd78fa50af550ba572d15eb2570f7e811ba486d8d095c0d02919aad6aaa58a7408dd3840b35c13573679511aa0d1896ebb749874762d64739f18647823a4c3a3b08350bc62911d46cf98a9a98c8ffa65eae884173 (by decide +kernel))
    (s 138 (k 4 7 0x24e2608b65bf5e2f566b45b0dd023 (by decide +kernel))
    (s 174 (k 6 12 0x1cd0d918cd91c13449b579bcbc95fe47845d0dd0224b5a34d052c1bda24add233482d1e5e6f2f257f91e1160e803e4b355af10be829607b849b714b9353f2a2874625b (by decide +kernel))
    (k 8 14 0x14a17e29842e95cb04bd749d02319a97ad290325be4288b9545c50ed1610385414344c970eeb6caaaa5ad0cd4ac192dd2042045e96fd3e5e972c198b237c8822df2b5c11a6e95282c66d66f5021a63c22f337297a4285cb350aed44775b048f5552d6876c8ef295e06c4b6ca940b56b52062a4b464f02101511917195a52e48892c66d6615a34c7845e66d96b7fa2c2962ad6d960404775ba51047ad2aa97794af03607b65adfa92d6846c66a04e04751b2674915e1e3d08d8c76a01e08d95e857878f423632da0bb5b81181ee93e21d1d835da7023a8d9f3 (by decide +kernel)))))))))
    (s 6 (k 8 14 0x734937fb0ca10c88b65eae8a1d004faf54a31e740cec46736ff7aa2059160b23aba22541a3eb3cb90cff54cb62303df274faad5c26ab84bb37a12d88d14faab90ced06e111ecb3a732dc26aba8d926ffe193222dd5c7d70b45967408d97ab2e673796ff66348bb4e8fad97ab15a2f54a846eae3ef0522faa88b3a0465cd7309d1c25ebb4bb30468015607b84d5f4ad5ae70b46f425baedf2910afd6cbd5b2d16634b23cc47c922eaa2105cf948857eb65eae168b39af42303d8afde450b45f574d32c23a8d9f3 (by decide +kernel))
    (k 7 11 0x1ab09aac72d5c2408ece12f5d65a915eb19b24047664b791acab2e68922eec0639791cd4291933c5a2a458afd7d4cb45c3b78f047c922eaa231a3cda119731545c1162bf5f5517a50ba28f3da1181ec57ef22ea65a2cb6ed08ea367cd169385da5d9f2802af56a9aa12f5bb394015607b45c27612de46b2acb9eac26abd56ae12f5bb04b75db (by decide +kernel))))))))
    (s 171 (s 72 (s 132 (k 8 15 0x6ad809be37cc508e9245e12ad7a4db6844961fbd55ab0f911a504df190ec13c7bd05080ca16e425ba4916a7c69409f292e12f445a9f1a50e6ea4b15d8e4894912b5a516d32114965bba491784a04f8f292c4b7097a22d4f8d2873752590eebb609202c1ce81125a2edf744059c92211258aed176fba202c1cf90375c961fb4cad2502916f36872108a4b2dda2dd101628d1a41795d49643b45dbee880b17283c81bae4b12d84d43c580dd688821ccecdb68b74401325a2459933f4c3b58310f35f082ebf49b7c9b11059973 (by decide +kernel))
    (s 33 (k 8 14 0x2153e102e112da914eb8cd8f003b52bd0a2c19d865c8cb7c98ac47cbc38f7a1c856299085c2b96cb6f20067665b54df72a822b11896ed4569f601951f1e802cb6c9097ca011506a5f240f65e2c32b5a50648623aedacd6a840b1552f95009639019664ee5e2e8808cdb6091f2584f4e92095f895e1232678fd3bc569f63901e2b852dd21412e52195ad97692b20233e68c1ca81371f35026a344868a0384dff0a57b3a61973 (by decide +kernel))
    (s 6 (s 18 (k 8 14 0x728d6e3c72158662a42170ae5a2bd66b4e8af428b067665ad69162bd1588c5235e544117e40c916972c99d27c25495b7d976fc2dce432235a7c98a1034dd70ba058288c8b0ce17d16db6c15e80ed6b4f93143b44634c3320811781bc1ae95a60993c480c1a6e990408b75448d00b82d39e175d36db0cad319b2445c207801dbc4231a6e4cdb6895e1383f5d86a948e4468475c2508060942750a1a367a3c9075db (by decide +kernel))
    (s 153 (k 8 12 0x460ea082e586023247833182d14410f3378982063290f0372b66aaa2a15011edc9b2bd68b08be3f5a22023657ad16117c65b6096a88808c3374af523c428b067e3932d88c9367cc468ee2cff249b653ba6c515edd5a8011ed069962cdaa44e143c9b619b848a7c86a280c8f70b79118ceea90691308cb649baedc2d52b44709162100e950354ad8a11a280c576cb44e01aac02a0c3366db (by decide +kernel))
    (s 54 (k 6 10 0x108a4cb08d26986aef2840307e91407aa2107ab6349ad58aec54af09fe872200749d021076255ab0fdb2d1383f5a280daac0250619b (by decide +kernel))
    (k 8 14 0x35de3df8f4299085e28570ae5be5f233b8a11c252f65a1c91a2bd70a15c3c7a213637c997c9ba69b0714230fdeac9e8a95966468af5f80cd88d848a6c4698e2bc33b39b8447ba5d065baa24d88d1dc59f2bd6b47314ed069962cc47b651621136d968ef4a7639d22e3fb21a8a0323d8a48841b1cc9c58a3502164db0fda0da9a538cb659b5489c287936c336cb0914d90d450191eed400819dd56a917c232d926ebb6caf5a2c22f8c468cfe132dc508e93a2c22f8efba6dc790480461fb657ad16117c65b56a8928808c33629dbc89c676597611eea914d3010cb649b3e72b61335d54542a023dcaf0d522ec1068a2c20030fd933 (by decide +kernel)))))
    (s 138 (k 5 8 0x54c41c94ab35dbcd6eb51a2434501c8d1e612656906c3 (by decide +kernel))
    (s 18 (k 7 13 0x35de3c2833210b8572de8b69a7f40d181188d1af2a208bf2064ac8dc899e1776fddb058cdb9c0b43b0ae0b4c522069e217a11c84116135952b6bc6b7eac5282c93b7c82045e06dd2b5dd234c72408b75f49101705a73c2eedf04e9b6dc276f5a7435592434dd3208b7266db5c813b3870a1a3660911a436a6991145f92223475db (by decide +kernel))
    (k 7 13 0xef4468ee29dc235d29d8d74af635d1cc44c7f6590e2280c8f74ba3c106d5540d792026dfa7d52b6b063ab640b82d1104375840b22c92478a81f05c28333534f9910d398ab558c54188d2bc3ff26c2305162100ebb70c9fc68b4d0b1ba4a83c11b9336dba414ade914aa466b77a23de0859a178cf9c25eb544496e92095de7c669718bc391933 (by decide +kernel)))))))
    (s 36 (s 6 (k 6 8 0x5e4e681384d8b5f1d57c96207c00ec15609910e1e85bd74a80ebb383ebd1ca8d6ab0dab (by decide +kernel))
    (k 8 15 0x356077dad576a2c42a5aadd8c588d60734981cc099e47203b05590db0d5b2a152e16f5f274e39aaf52e4d583e309d9c25ebb48e6ab1cd86ac73e485a345c27af7200ab2e67340b8e6ab2562b055e87517a724519eb456acab7691cd574be1ab84a168d161c2deb1511e7ea451600cabaeda0d4a0137200abb489fc3b319a8b259467acf9da6128588d72bac7245fc85983a0878b8e12326631b26ef955e137ca41337e52c240e47b8481ce8af66c6aa561a75b55fed96e1e0761a75d4ec6b78b08970a35d0863c50a71917ea87a2434647d5ae68bb5d004fae1467e8ba72a32dda937d0d451b5c9bec4643b (by decide +kernel)))
    (s 54 (k 7 12 0x2d387256237d8e70fc3eb73da5ce2c01a60dbfd68d8a322cc5c61588e55ab352382408a30e1558f1dcadeca05865c01e4587375a4e802e06890e922186830c8e4a88759c242e94af6a16603 (by decide +kernel))
    (s 45 (s 78 (k 5 7 0x128b7bc89fc73b5809fab04c5ee70ac13a46ec3878943d569376a16603 (by decide +kernel))
    (s 42 (k 6 10 0xaa1d36a121d152bc2c56d70bb52bdc8f9201a9eb0503a6d9271f8e57045e0465af4ec62c5275dab86ac466a88d763 (by decide +kernel))
    (s 132 (k 7 10 0x11a8aecc16ea2bf204b96895244ad695291ee647c91725a254bf244b58652b047b9935245c9625b1c91292256b4a447bea56845c9607baed828b1142c1d3bd5d65cc52135c90b14b95d629f221a27c859933 (by decide +kernel))
    (s 60 (k 8 13 0xc5bc78a5eb1c8570b96cae5e2e84639220552f132e0b5de76882568376baa46091e0aa5e265c16b19bb4412b7c8a4472312d827c024582a9689f0b5de482570f02cf572303d8274361e0916097ac92412b87848ef322ebc733baedd27c115e76882562b23a4915e48257e0d7aa4607bf5bc904ac40323f151b149362286c684ade8d7aa477991e399d9f31c8b7bda24bae9220870f091933d48172019bacd7aa46634c859973 (by decide +kernel))
    (s 24 (k 7 13 0x1ae946e3e942ba572f550b14cab5709d188d16e9eb05f39102c976a200a46434458d095c3c16b8cb8a0a5ae4086c39b14e4d4e8933e583c1068c4b65944868c0d42e50ec31c95392100e6775db44c90abd68be3153a91ca44bd2e34ae930e8ec5e50bc6297608ea3699c56ac4b14eb1c80c144733b3e639b1578e6c356b9c2d1c2509ebe50055973 (by decide +kernel))
    (s 138 (k 5 8 0xbf4af56ff156bc54be5b1da9374da14d588e1e1a3 (by decide +kernel))
    (k 8 13 0x946b871f4a15fa76a42174ae5a8dba7ad72f4aba3118e488192c57ca8296d960b5bab070958af0918e4122f192d554bc593c8bc2d6eac1c2562b8bc39181ec468d7f20646649cb957215119162bc24625b6c952280d8228b2440e1a5e190ea364cd36f9cb6d6e91e5f466d6ed2bd5b045d0d11a24b0550c16bd4b8a0a5a6df396dadd2305af42db79bcbc95ead810459af1faa05c970f05af534052e352c0f76959b846cce6c539353a24cf970e8c4b75db65157ad171e3d08d8f73c1c08d95e9171e3d08b8b188d6c8cec0301181ee93e21d1964cf636c806023a8d9f3 (by decide +kernel))))))))
    (s 144 (s 18 (s 78 (k 6 11 0x19bbe40b01214448d345c4966a8a0319d8243b6bccf3609be8c2dd7ef0a02631e63340f9105ca42ab3e4992e6b (by decide +kernel))
    (k 8 14 0xa5f157c252f90222b25b055dab813d8f0d5a2c53d7e90671e390ae33b78e469c842d129521cb84c5f6b4059a38495623457aeeb6391cbb32a1cd86ae3321068e628c238ac52f5e285d5c3463976154664088ac7361ab14e13d655ba5f157954297c81115f2b57097af1eae1a321dae61c38570148d66cc52e4d4c1a2fb3e5ba88840bd187ee1244f495e2113b948d19d76c66c911e09f034c188b74e594d20f9a642918248f04f81a7e40c7295c5e1c8c3f60920f991a330491e391a7e40c7295c7872321d933 (by decide +kernel)))
    (s 78 (k 5 7 0x2f20f8fa810aed445a91361c3bc80c73d40857c172878b00655b (by decide +kernel))
    (s 153 (k 7 11 0x21c3c192d29ebc14d20f9a64291e47516e16cb6cd20bcdd8dc5ed66edb64905c7c2fb67ce9711241f8d2ccd5ca508eb017fdc1c23aed82dd1ac8e32f5e241f384913d254804f8ebb60a97bd48d5f182a5ef52357c75db0cda338709ea1918af0f1de6c62a793ac5879c2c4655b (by decide +kernel))
    (s 3 (k 7 10 0x387bd25783591c65ebc1ac8cf9c25e88af295f887848ebb7494a91e2f297bd48f15db0cdc3eb85cac8d55829f21eb3571e3551ab1a647869f5cfd66ae05f18e652202c999a98c684655b (by decide +kernel))
    (k 8 14 0x297540f1241a2d5ca508eb008b7169a6c9b08c2fb61f14a96197064c54c0862e113d0e110e5dd6d330896d5293ac0524aa28467cf14cf8606834191817d43fd2bdc3b4b8c99fa508090af88132046e549224af08376a475dba4a548f07cc1c3de92bc1ac8c99a252a478054be46af8ebb619b4668b27657ac57878f1d1ea4aac688d43a33534d88e868e559e855b18e40f5ac9502968b49b4269b11d76d1325089ec684adea1e12365162178cf998d43f14cb5581c2a002c17ab948170ef204719330fddafae16995a7ae1919ab8f1aa8d58f72e0c7328932db27da02c684655b (by decide +kernel))))))
    (k 8 15 0x1168670b6f99064c26b9485a7499162d50bc7ca23b6d96d0bdcad446458a7c9ca4030140f0172c31a7e90bdc84117e90522fc9d2e5832d64631b460e54890628cd486c1140643bbcdd1ac8c121a33bcdd02436664cca6fa81180e1511639518a9881dab0d143c06c4c13b42a1cca88f46061951a2434501daea886ad865cf92e715fbcaf08e55abc5ebf81d639dd02cb1aaa81a6a01be6ebc915242d075db (by decide +kernel)))))))
    (s 72 (s 138 (k 7 12 0x5923c002546890e00a95e61c282546890e1818ab0ebb7ab73f75a1d96da9dc2b0e182c0eeb70aa084005867ccb247802581866e946890c161be5abe28f3c532d486b54418e9760d138048964bc0c60b0cf9eadcfc1702543b0c8154edb201870e1c39081dd6f3f6595001181a2434503861a73 (by decide +kernel))
    (s 18 (s 186 (k 6 12 0x35360d6e3de9950b7215020ae1288f340231cf1ef4290ad950b8572f554868c0f046e4c6bbc7bd0664216e46ab415c260904a47988f3f60a35c8bc81808f731239500e5a73 (by decide +kernel))
    (s 174 (k 6 10 0x355ab8f01235997a9a64b31c285297eb88f3d56a6091ae32b4658a5e8b574a5faa94918ef764a14c068dba668b19ad4fcbd6010840bd1a73 (by decide +kernel))
    (k 8 12 0x995ae53023d0b37458c668378ced6ab05e22445e06ca6e17dd2a4b4dd36dbc51a788911763bc2ee2c9dc969db6c51a6ea4582480b24999deee93e30688f4424096384bd4323f1ca23b1ea42940bd1d8ec3305bb48b7ced2d3e53034dd36dbbddb936572062d705b6da664a0b11a4001258634c66f05a22d39fa91fe076c8d28146bba811170599b051aeeb8902c8b5582ec77e97522d560bbcdd106677bb1c88b4d8e95068c12478e6e869831c9191d8ed95c81979db0c45ca78ee013200b1a68924c976dbbddb931cdd1023f1480d30639023dd48c48d39933 (by decide +kernel))))
    (s 33 (s 180 (k 6 10 0x232d5c11e72a014b048d6136418df31465a26481c2de9d295f8047ba9189193394e224bce52e29f6cab454f110acc7200294baedd281e1505802c4a5402968903dc0f0466db (by decide +kernel))
    (k 8 13 0x4296d02c49d2230552c16e85924ccd964f122ac160c44410d1485d0b199933448e8aa32ab56184d7201b64121c303b561a280c99dd6f55ab8f01235c6568cbf55618c7200294baede3f4efa7d4a03250a09689b704cd704a59ad1e20119f3b500099522c0b129500a5f29811a2bdc0ff5e2c12a6491aa7da2885670a14a5d76e068001a259ad8274cd6a5964cb16684d36233e62aa7c205892280d06e830342336dd26492bc2664749924af08c8ec770aaaa5890a88cf9ba709e9d295f895e123bddcaa9e04248a036511dd6c99b93 (by decide +kernel)))
    (s 150 (k 6 9 0x527c3ae8ec18d71c7d12d101190d93bd1af8dd7476056fb1b782403c11e7eed439277ad16057878efba6dc7880477bb (by decide +kernel))
    (s 174 (k 6 10 0x1aad5c78091acc896ad4918cd343d42b52f93a1abe23cc1235c6568cb55f50ad4bf55234c9663bdda0d16f88748988d16c59b8529fb2d1fdd291ec6b63916e41bbcc826da73 (by decide +kernel))
    (k 8 13 0x436154b5ab5d1c26c68e81a119e5c9ab823ccc8689698e554bcfd824b3fca64e9214218b444f438510e5aa85296e4f26f8d2cc5786b68348b62920dde5089b69cd126d0a69b9a04906a6092065d2417c6194ac76c8dd48b4cad2223d1090258dc9d2ec146683385604069a66164b82f11222d399b6e924524e94afc264c48e93e313234a84bd072d363840fd1b93a5d8a7c8180972d191e307a264e24e178496940c8c832590f3f749924af08c8dc9dd6e92440c96e94afc023dd48c48d39933 (by decide +kernel)))))))
    (s 54 (s 180 (k 7 12 0x652bfae4007349b8752d69c6c1f24541da3cc468a0d1faddf23121d8e138c8cf2076af18a64f7acd409c08c141a3d520f870a8058c0f62aa790db3a002c06e012cf21c60234516100190ef73c1eb8a40b5261c558b1cbd3560a0d18245804b1896d1838051e933d86690221973 (by decide +kernel))
    (s 189 (s 150 (k 6 9 0x5ca2a5f2a012ef2031536e82523cc46b91552c9500977901865c1b741291e62303d8aa9e4a25de4062a6dd00f04643b349050018173 (by decide +kernel))
    (s 174 (k 5 7 0x3d5a808f3f51add4b681665ee4542b00a5a26f23cd4863 (by decide +kernel))
    (k 8 14 0x65adfab21d1ba9802b1baad688d0f0460952e940f1210792380c876535a985f65725a6e9b6de28d325a0d3ed488b12da26088357c4cbf51ae532798dd2a58ed20d5fd46b750232c5698d488763b48357f51ac324465ba4c68952c4b7a5b1ca5029168c9749f0940a45a32590ec26db6da1a0291625b6668980a3544e43bc80c96b0cb9b2d15c38739552d6a1d182d1e08c8bbc90aa9dd8c86a5ef50c8e15abc70e8c8bb8d4eec689bef9b7470b403c1181ec554fa54005c225de508066b70900f04643b0cc16ed22c26b923b5ad315b623389fc2d6180b1a60c9f6db12db93 (by decide +kernel))))
    (k 8 14 0x995a0e1e5a8470e8c1483e1c00556321aa4b5834470e8e1204d16312d828715406fbd5fac7221ab048012c643b1cd6fd584aa5ad43a311a5433803011c29558e161b005893a54b14b5681190ec5255c9027871562c16ac141a384812c625bb1db2d0e1285296b5ca60471b6c7081fa371a5413f10ae113c4f78f81d502ea76b922e095663b45c206181ee95001ee912d111ee400a856a590ecb30c56f41930d59aa0d1896ebb749f1a2d3632dbb4e04749f1a2d3639cedee04607b1553c07a4290e0c4b35da702321d9f3 (by decide +kernel))))
    (s 18 (k 7 13 0xc8ede65af5983264b0dd288b6da24dab314d469b1cd8fae9235ba66bb1db2e1feaf5f8e530232cd8e976135c9191e265c26ad3d39222d398ae125feaf5a323f1ca5b4c623b499d068e125563aedf66afa5f0d583159e41c19568af5be7111e8eeb60923c13e069f9031c8b6a91891933 (by decide +kernel))
    (k 8 14 0x1968e439e3a3b490a1635a44472aa5c67d5eb46469962f1aad8d11a11c67d5eb9079f1d871a671a11deed330ad61ce511f2d0b1d2ee320af5d87c88d13e346469ccab60e1ef5249579f1a6478624779dc3c89e8192d2bc264c48d39de770f227a064b4af05b548c48ef776b87bd07196c78e8e9764cf1d3b571e194646bf5055998d54294baeda26481d1612b7a35918adde2c42f19f3 (by decide +kernel))))))))))
    (s 147 (s 126 (k 6 10 0x6ad79d1aaa7001e35d8e570426c65b7088b2a548528d808c73c3a829c779a4b57165d615cc68934f160160a56d78aad12d859603 (by decide +kernel))
    (s 72 (k 7 15 0xe5312971fad908cd4c04d7188e530997188c6da2caa4e3107cc15cf0c68b9e7ef974bcac728b7d2c18555ec5454399160d28d655caa8d181f27721475b0f54a71130ec3c629de6b70e44ea6e1f4694dd688c61d8bbbe5547536c207cf385ba91129a31af13531b5603 (by decide +kernel))
    (k 8 13 0x11557196db211d0d126071ca141cc8b54f90215a8c5468ab46060ee78051d6c3b50ef63152cd6e8c945b9d381180d14606a90a5192b9c68ab0654eb61daf0353193719aa36ac4c0d76a1dc4165eac60e8eeb01a739553c0bce1cab250afbd87ca6ad59e42ac12e8eeb01a32aa3460779c3957c961b646916ae9517477580d39a32aa3460779c3957c910c36c88d1fd7583b7e1f40d66ad580eaf66db (by decide +kernel))))
    (s 39 (s 126 (k 6 10 0x4ab5f29607592ca4eb9d05689721575623dce9d969d62352815f0603355a13c288a19289763b4f901f4310a0a7eb6a6aa1455904cfe8f9fe54bc42f32f2bb59964ac384d6e3 (by decide +kernel))
    (s 72 (k 6 8 0x16ac7dce908f92d5606ba52245afe59ab1b931561f0f9207f109dc056b9048d097e35abc6d9dbec856c5d6c58e7748883fdbbf48ebfc92fca70910b4a603 (by decide +kernel))
    (s 54 (k 7 12 0x699551ee4ab06bf2d0930d729433f0b26daf549c3a53bac0688e70ee7818a89c2f51835f9684987b92aea68244b04b578c3374c5a2a064a603abda32ae781caa8f53d455835f968944b61d4dc5b77b578c498ab2f4819550b4a6034e62bf7965808e55abe5539558dd76f2531f09489e8aeb01ccecd5af250a71ca88d46b528dbac06a37caaf7a6ab1b93 (by decide +kernel))
    (s 144 (s 27 (k 7 12 0x12a3a5f9025550b4519daf3fc94e93d252885dd0a801a2531a28122b86bcf53a9b1c30189738577db366ea55c101f5e214c94c63cc06d04bd54c033e21ca1732a48110b02e0b3535dc8e6d6ba531d8903d7c57858ae10e744b966acdce408d78b92e6b (by decide +kernel))
    (k 8 12 0x1174aea92e48433bd5ba428a04947f5366cd96c288faf10a76b80c63cef20431a657598d91c17b9f5122cd83c70278588dc2c9b59b39b598ca4b9ae150f85c1f92287c2dd68a33b5e7aaa350bd5e0bcf522a15df6cd9e215c1faed7018c79aaa5e8833e231a6417a101705834a6386030b84b8c9b59b14ebd42473659a4b9ac277536a681c299a88e2c1c1f5967af45c198d112b1a4d1c8b33cc8f09c65bb (by decide +kernel)))
    (k 8 13 0x12ae715818208d6558a881a042b51cafded474c36db77f9f544b0492e8dad8b61a77d2a06d092980dd7171aed0231a21cc5512231a2ac95cf0325138d0215a8ed586a37145a1f8d576f62c0637b5c9d38b0890d5271a36322cd532e70ae2b15f531f5744aae30ff592d80aa570458e58b568512980e55874b63d91d83150ad462315151a81fada888ac4986390a09ba5a8f72e71a2ad9204611687e76489609b262c95036250b4a6034e74a4a6304b8c543992b9c68ab158182340856a35ca317ad1d6c325d24240c4b43b4593c49a57c4c78c13b4c58900e6765bb (by decide +kernel))))))
    (s 159 (s 126 (k 6 9 0x255af94a3760758642fea11a668e6942597b403251bf95a80788c4ac78d061a146a74a030f8e1d85ceda935ca996a4e3 (by decide +kernel))
    (s 144 (k 6 9 0x392671c857d38cf214578b6c17d623e5e014d5a3298a3262a2380935a15f19d64a15ebc3b48d763c5d3e5295d469336a42dd52f01bc5dd603 (by decide +kernel))
    (s 72 (k 6 12 0x4532e3108b2a938c44e6c54c091730449c0a87322f94ab1581caa8d15be284986aa234c6c7f80cdd0d097cba30f7796db2d2fc68910b4a603 (by decide +kernel))
    (s 153 (k 7 14 0x39578eb8b8c94c6887304ab22c942947017274c394d0e1225762f024030469794b8ed38cc0a980e7889cab22c54461c29462b03b56a618259b99704c09347c6c488960312dd2865c64a6315301cc95ce345583870a51c05cfe5ce75b0e534543a52671268f8d8b544b0196ec94412857d6d960d59a79546556365bcb537e929e0d46b568c066db (by decide +kernel))
    (k 8 14 0x337db084e61c221cc95ce34558ac0c944e3414a314ad1ded4c35571439162d11264933f8ec68f2a70960344560779ea738d15608d0528c52b477b0ea6b8d1532694d54c3168f8d922580d399a497cba8ab9551b00494fcb281b41136a5db65a5a1032aa1694c0688ac0e9429464be5d455b06db7794ff93e71265ac59136ad540c4942d2980d39a24ae78192f9751574a14a360cb54e53f2ca06d044da846a12060cd0c3e8d2980eaf66db (by decide +kernel))))))
    (s 171 (s 95 (k 8 16 0x78d2a55c1b8454c81f442b5c7165bb24f1e04ccbbd084b733b722a50b412967cab104f16759133a62b5102aad1489a0e9b8a1da3a7d649975d94a81e608f6c973e975707b36a90bbaf49298932ce9c41a78fbbf16628f07ab4583870ce8c6b12e7204e0c71c56536462eb518315bf5c34e875d0fc6aa15c0695fde98aaad1053badd756a309e8ba054b0e36bd536e438bb8831b173b5e84977e29770aa8ee108f4bd51ac38b335225de4ba129b5596fdb (by decide +kernel))
    (k 8 12 0x394c1270e0785e43d5601f8aa585e6fb1481e09f1e1feb71f27af59bf5d7b163959a57859e0e92d961f795e3a7297185623e4a37d1d789c131d78d7b9f246e2ac3e180d3ae0b00a017c415b562b6913dc5a4c7d7b0f9264bb447b34c7e7d2c1fab013b0d2dc07ecd03ef76e30ac5652e119b0e19d6ea757902225bb55127edaaecd31917791db237268c0d19b2d250a3ac399e70052235a8c1c38d15763 (by decide +kernel)))
    (s 207 (s 144 (k 6 10 0xf2990adcfaa39c1b2d361d7701588e52e1abc5b23fc57e6841539119d779c4586a65e0a468cef284a3250e64a3455d8ef3d9b16a6f82bbae574b6cf514feb760c449a1603 (by decide +kernel))
    (s 126 (k 6 9 0x12b802b89c069d62370e5415ca9c403e503e80958f9203497eb3e72be384d7f995e1b5996a4e3 (by decide +kernel))
    (s 153 (k 6 9 0x297171980e0a928d6558ac0d52271a042b51cafded52b17ad091d6c39cf150e4512695f144bc4568663c6c403 (by decide +kernel))
    (k 8 13 0x54c4a6eff3b178d12384a6240315bcdd00e07792dabdd56853baeb33d146892b8c68ab8ca945e24b4c3252be5546c1163d57c6248893019660024077951b02e659548528d822c78901225aaf8c0739bd4f515f0255460ad0930d163d3377f8c492803a8d96655460ad0930d194dd764033e688ac0e5547a9ea2ac76d7e5a1261e252baaa970af184d33b17191655096034e66dbe49be6a953adb6e158dd71718a87322f94aba51be55c703d4f80a51e265d6849868b1e7965a53bbbc684bf1b77b578f1287a53019d3 (by decide +kernel)))))
    (s 144 (k 6 9 0x12ae7d5150af938311823415c1abc5e020542b3aef3f98291a3771b59bad46cb439f295763454ae8b176a0798f1e289603 (by decide +kernel))
    (s 153 (k 6 10 0x4a34bc15302a60ab44399162a3414a381c91489356295a123ad86a940c85439d224d2b82d0a51d8bb512f1a063c603 (by decide +kernel))
    (s 54 (k 8 14 0x2c8ac0d430b1ac78904bc00c560ea1858d63c4825e00739b252bc5606a1822c7893c0900ebb67937feafd6ebe1ab1da6cc29ab1d2ed724a258804b1e2412f0033e64a57caa8d822c7b27c62424019295f2aa360aac7e343c6242401e96c12550013b4a3601922d9996723b7780e05e546c0b99a6f255caa8d81e657eaeff189048075db34954aa8d822c7890491f180e736599551b0458f4449f812019f3bdda22b03955192956c2a689701a6762db28dd7e325bbc4b01a73 (by decide +kernel))
    (k 7 12 0x459549c7f9baf023750e117ca558ac0e5547f95a1261b8d458b1272e1d80960d1fc603750e729572aa3802931c65d6849868b1e096af1824684be48910f4a603bdd9e7c0922a5303827cb0e4a3595639bbc58a3150480e070b7f315ad7644b61a73 (by decide +kernel)))))))))))))))))

end First

private theorem excluded : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H4 := by
  intro c h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 h141 noRed noBlue
  exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h117 h105 h93 h111 h123 h99 h129 h87 h81 h75 h135 h69 h141)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H1_R1.H4 :=
  Colour216.excluded
