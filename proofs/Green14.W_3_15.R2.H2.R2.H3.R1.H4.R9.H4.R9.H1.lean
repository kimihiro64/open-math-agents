import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9

-- Credit: @kimihiro64
-- The 338-bit lane validator, adaptive picker and decoder are adapted from @para1lel.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293649
-- Earlier propagation and prefix construction:
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/230059
-- Our previous two-case application: https://github.com/lefttosolve2/open-math-agents/pull/294084
/-!
# Two 216-cell progression exclusions

In each conjunct use all the prescribed colours. A binary decision tree covers both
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

def initR : Nat := 0x1000c04000000000000000000000000
def initB : Nat := 0x428140200000000000000000000000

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
    (h106 : c 106 = true)
    (h93 : c 93 = false)
    (h98 : c 98 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 106 ∨ i.val = 98 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h106
    · exact h98
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 93 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h93

-- 24911 leaves in 191 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 84 (s 97 (s 126 (s 144 (k 7 11 0xb0ea6f52749f4ef25eeb7707f7fea9e8cdc67627749d8dfcaf63756f5fff03b4bdca7653a6bab7707b7adc0f52ff13d83d99f62bf0790b73fd81ecafe0f53ee0fb13a3766db48d96f52711fcf3e5bd40d9afe07b49d2fdcaf657b03b77d9dee27b19d40d9e641dc0f527a7fb83ea5ece36a5b99ec1fd97b83f45fcf74ff713b96ea7699f9d759ff59fa6d1bb7fdd3765f731b (by decide +kernel))
    (s 137 (k 7 10 0x8aede754bf2db45ecef4bfa5df45dcfee63727d99fa2fe7f4c7e0f6a3d21ebe7d4b22ee5b4464febe697d15b95dc1f54b4ff663727d9ffbe765f4aee2b73fd9dd45d52d17b97d11a67719b9fed5f6774bfe2b73fd45fcbfe0f759d8cccbd9dd69a234aed17a9d94f28693dc9f67f27665e997697f3bb45dcc6df373db (by decide +kernel))
    (k 8 12 0x3e764ff49d88d03b67ea4fdffa9db88ea2ee1f71bd3feb3e8dfc3e94dccf5f724f54ba8bb95dc56e2bb45d7cdc5754b526d4baf9907719b95ebbfe3340f6374b7e573fee07acfd8ddc3e94dcf6cf3733d88ecc75e771bb95ec3fe1fb29b87ea17e2373db45ec5fe57af3f8bd1bb95ec5e49eca6e1f74bb43d9d75ffb0f92769bd43dc5f5ffb2bb48e9fe93ddd6e67aeff87ecaee4fb75b8afca75ff5268cd9e6e4fb119e74af5dff17b88ec6681d97f5dfb3dd2fd9aee1f68bb95eb3f5dfaa5b88d97f54bf17b96dbff65bf47d94da9f52fefff95dcaf62f71bb51daaf637b0facb68bd4fdc3f5571c75e722ee33b319eb46ece768bd45ebee7aec6ece7679ba4ecf677d11f8decc6e33176e7ff15d7fea2e9ffa9763371ba936efd88c97d7ffc6eeb771bd8de9b6d2f29ee576cfd7dfc6761f685d43ca3b8aec1ea4e9a7cbba77b52da2ee2f72fb (by decide +kernel))))
    (s 78 (s 144 (k 7 11 0x107d89d5df38e887503725fa6db3f65b6cfd7ffcf6d03b13aa7a5fb23fc1fe57a9fd94dc0ee33a9399feffbacda2f4e32074dfeffd92f9fed37703f08e9e7e57a71b49da96ce7a0599724e1ce9067febe628dd574a3f4db28ecb6d0b681d7fe907e9be93b96c6db9aeab769b651d7ffcb6ce3731baeedee91ec0fe47b0fb95ed6fe0f753b83eda6d03b07d94f9e6e7b6f5b (by decide +kernel))
    (s 135 (k 7 10 0x113a839274574f34575f7f17b49eca6d0f693d34fca7cd3b29f35d9af4d3ef58f373db4be9bf52f2aee47ef7b8ceb27677f31b9efdb763332766374db7fd3bd55d23b83ea2fe77a679df72ba074a6e27683db0ec264bdbef55719ee13b41a4ba71b39dd0749fb3bd2ed8ded1768bd4bea87e53a71b49d9ae53d2bb49ea8667fb2f5eb2aee63b19d7ada1ee6b687d2eea2ee2f72fb (by decide +kernel))
    (k 8 12 0x4f76274ffe37e978d7b3df94ea7fe27703b83ecd75f7f1bb43fc9767fef9f45fc4eed36efd83c6bd7cec1e89da2ee5faff92f725d92ec8e83dcef5ff44edef69bd42c879073dfd57b23f9aec9684dc9f6336ffd8dd9cece7a9bd37dc1fd2f625b49ec0fd0f41f647b03b3cebfee7b65dd44c67f83cf9f45fa2f60fa9fb81dc4ecb7733b81ed2f637e87b7aec6f4e76ffd93ecce83da5ee5f693d81fc4ed0fa69f8debd6d13b6df7fc97f81dbdecdb703d8ad17d81c93a33afbf8debfedffb03b9ed9e6e2fb1bd7dda1ed37acff93c9bd92dc0f63773bd65c83d42dc56def681d36e9becf31c74db27fd0f2b696f9475972168ada26d4bb31a9bf29d96dc66e63af9f91d03d94dcf6e2767fb (by decide +kernel))))
    (s 86 (s 67 (k 7 12 0x1ff61f24f5f3f078eb677d7ac81b7de8ffcef3ef54772bd39fa4ecdb68bd7cec3ee4ba71f44c5db83ea267ce9c6e23613d90fa2f61f681b50dd2f61ff1ba23a45f2ec89f26e91640dc3f67fb1bb36ddb6cdba77d2ed9b7627a89b88d8d6d37af3903e5dd40c75b2bec6fe2fb1bf84d9b6c9f65bb7aebdf4ef677d2ed9075eb206cf36f9d88c9bd7dd11f7bdbe7657b57b7cea86deb3e75f7f07d95dc46e1f66fb (by decide +kernel))
    (k 8 12 0x2fe9c7d17e6dd51f9c7613a6bb89d96fd136ffd36fb27487e43d2efc1ed17709d3cfd4fcf3afff33d9de91e9ae2ec5bf4fdc3f4bbb41b3cc8bb44d9d6ceba5bd39f9ff537691b84ec4fdef1ffd13671d3cd13daffc4f5e76f3d8adccf65fb7db94ec46e0f643b87e98fcbf675d3aec575e765db44da2ecdf66dd2de90fe7ff3fda5d21f89d1bb7aebded3f6f3d79e817cbfacbb98da468bec467ada2ecd7a6f917ef9d3ce9b6cff731d8aebcecefaf589fe51b7bda6ed0370fd95c67d35d9df4ff28f4eff21d38d8b6e7765bd36e9fecbfa65f44c39d32f96e36da8ee5fb09f81ed5fcb7b27b97d09d87d86ecd7729b50ec274cb689d36c1bb32ed4ee43b45f2de86ee27a8bd90d9bfccb54ecbb70fd2dc65aa71aeceb693b (by decide +kernel)))
    (s 150 (s 54 (s 144 (k 6 9 0x24bb138d7a9b947f11a274c765745e95eb3ee376ffb38e9de92ea6ee4ba77f4dc91b51eb3f63772bb81da1f66b1af59f703d9afa5f50f46ecef707b (by decide +kernel))
    (s 60 (k 6 10 0x87d44ea1e55c6f92f729d44fa5f4cb1fe91da4ee4bb17d8dc75b7ff9be81ec5e3fd99fcdfb17d7af9feca767fd3febfed4769bb (by decide +kernel))
    (k 8 14 0xfbd89d13d44dc276f3717d98dd4766bf35d97dc4e83dc5f697f09d3bea97e13446def717dbcfc2697dd86e0faa3d8bdcc76376f5b38ea5e4dc7ff41e9ce48d9c760ff31d7ad07a7f6efa2713ee07b13f48ebdecd7639d32f9dfcd3a7fb84e9a642d9df467f3b8efb1bf3ada46d47677d8aed2698c69b9fea5f60f6458e3687bacd9c752f26e9aee37d23711d91d1baf7e71d4dc85b88e9fee2bb0792371389f683d55d35f7bf99760766bb1cea27d9f3be3be8475136abb7dea47607697b81ea4fd4b196d476fbd8dd15d7dfc1e9adcff60f25fd27711d9afbdfcdf687bc8dbbf6b3b23d52d17b95ec6fe97b17b7fdd67637f03badedf619fd6f4bf725a136a3b38ebef66f456ec3f23d7ada475ff40eddf49760f1a762b73fb7bdc6f5e7b15b8bc87b44ec1e51ecaee27641b (by decide +kernel))))
    (s 30 (k 7 11 0x45f62fb13d98da17cebaa3f49d9e74ebe71d4dc83b3fe907defa799376a390b76bd98c41923651b91d9a74ffa778cbe91b48ea4e7ffc0e7bea1e84d9d6d0fb79d95dde74a3709d98da16e13b03d9edde69bec66cf36cfb35ea164dc67d49dc0fd3fa8789fa9ba6ba4f90f691b7bdc9f4dfe71f2de9be65fc9667d93f683e5fb34ec47c6b68bb83da4f507e778cbe8bd92ea6ecffef5d51f9decd7a83b34d9ff507f03d45dca759f24ecf36a5b (by decide +kernel))
    (k 8 12 0x127a8b907497d0fb33f9dec57d9f21fd476a1b34fbff6631ffe43a97f37ea2ec9f693d45c6bb81ea5fd1748f607acfb4bc93b51da4f4df21eceb641d35e9de10ddb749f41eef3b07f83ea8637ea86bcde86e13b2ba7f5b7e2b639d8dec1e84c75b98db3ec63a87f43e9be10d9d62fda1f623a87f91ec27ceb6a3b28da16cb7b11d93c6fb45fa1f527707f52cffd90e9fe7bda1e4bd9c6cdfa9399fa8bf4bc35d83ec664dccfb99d92f4ef486c6f693d38ea2ecb7717d43ebbecd3f15f7fea5ecd3b2bd84db3ed47693d7debff6336cfb34ec5f613715b81e9bf64766fd7fda5ecff679b (by decide +kernel))))
    (s 158 (s 152 (k 6 9 0x99ec8f66ba81b90dc1fd03a8bd23da2f4d7755d31d3f91370fb8de98fe7f3fee33b1bd31ed5687dcd6ccfa81ab7486e43acbfaffaae9fd97ee47b0ff77dcbf517e6fd45ea4ecb7a85b44da7f677e67d43dbe7d43713b (by decide +kernel))
    (k 8 13 0x83eb2fdffb03b3cfa2f5031aee23a89b37ea87ccfa8b8ef677d50d198eb68bd37e99ed1362db40ea168af906d2fb0fd88c8bb7cec46a9ec9e90ddd6c53a899ff59683ebfe99fc0eb5dbbf61f3fe97d83f29e9dea7d9e6ec7677d50ec87ceb689acb4bf62355e8ad7fb9fdcaf6773fe10ec8edf3b71f50fa0692d9af543287503733db8fa26e2376db8ced976e3b47a33721b8cecbed0ba89a23781b2ad9e767f48fdffb23a23a8bb22da4f51717e77c5bd35ea2fc8b711b40ec96ec772fd87fa2fd43e7fd4ddcdeccfa7999fe93f67e9fe4dd91761fb37b77e96ed9fe8bb9dda2f55773fd67fccf61f41ecd7b0ff97da87627ea1db6dbe6d0f669b (by decide +kernel)))
    (k 8 15 0x3ff657f1bf87ecbfe2f713d33fc4f5ef6f9b98fcaf607f17a9fb2ba1f669d4beb2ee075a76774bee0f72bd89dc96cb3a899f3b79b89ec1e91ebe6bcfcaed27759d44d3fd9bfcff60f679d95dd86e6faeff91ebe695dde6c8fa6fd49d4bb92db2ee27a898b34af6f3725a776f7da4dc56ce7b2bf87fc1e49fcbf5eb71bd51fc4e81dca6e0fa97d65ec3ed27b03ba7ec3f5ff32eccf69bda7d238f3763b7feb2f60f729d87dcfee0fa9b937a6f923707d3bda4760fb13a63685b52ea4681dbdece3b49ad3b17a4b707da9fa8e7feb2ecef4c6e37721b4decc74d3f15f92ebdfe0f729d90ebfee2ff1bdacfcff5ff73fd7bdc56d0fb59a13749b3bdcc76b7b1bd91d35b84dc3f523b07b89d21b8dea8e48fd6f52f6f7d84fc1e4ddc96d13a97d48c21b9ded67e93691d34dc56d976ffd99ec1ed2feffd7dd139ffb13a136a3b37ecd76a3e5dd9fd99ee43b298df1e6ecbb25fa8fd97653709b87da4ee37b17a474d7e5faa3d87ecbee3771bd52fc8ee13b0fd97dc5ee6371bd8bfa5f61f671d65d07b90dbd6ebb66df (by decide +kernel)))))))
    (s 69 (s 86 (k 8 14 0x1d7b09d92ebe6de76e795faf3d21cf9b2fc978df673d3fc5bd2af9afcbba6fb44d957607a97f27e96ecbb707d44c5bf2dea5ee236f9d24e957ccb25ed131beceb689d90c7fd2ed9bf55fa5f8b7713f81ec86cd7703d79cf7b38da7ecefa75a67a5fd7dd0fb8aebaed5fa43f9deca62fdc4ee8bb29f31d21b38f9df657b15a271c6d13707d87d098dfb2fd4bdcafd13b21d4bdd06e8b721d75e96ece3a6fb2ad9d6cbb70fd51ec4ee13b07f51d03b44ea8e44ebe681f86ee5fb09f75d9d6e77afbda9fbae97d98ecb7a738df3cecd7693b92ec5679f977cf3a75b73ec5e7cec57627715d7bdbcecdfb45d8aec4edef3cec0b731b88ed7631c79d90d17b7ad8a74cbe91b40d9d74b7e5bd2debced3f67fd7cebced03a7f9d769bb3aebe762b1e6d47687b (by decide +kernel))
    (s 78 (k 8 15 0x21fb2ff8aea9e3ffbced97af3f3ff9c7597486e2fa7fd79da175131bf4e36abb89d93ede7a9fd65dc2760fb09a83709d95db9f677456dd7671d8afc57557e69b52d1bdaafcc6dfb6abd55e9cee63b15d2ff9be2fe94ece3725d38ebaed971ded2770fb44e9bf4e369ff2fec1fce3e89957713b89eaaf61f67f9ef655d7ee8e7e63681a83afdf2acfdd98d9c6e4365db38ea4fd3fb17b7ee9574b7e9ff89dbde79d9aecbbb41d90fc1fce3af3d3bf976e6372dd84dbf74efe4ff37e90e67d2bb34daaecefb0fd3bfaaf4b3a6fb39fc1ee836cbd98ec3fd9f72bb49da56e83ac9863f1bd33ea4e84d966caba5da1fafd8bbef5d8cd0fd8adbafcab631b2ee966d0b6a1d2ecf5d26dbaf54fe9b8ab681b79ecaf62b3eed4f1775f7efbd29dcbf463e5d9ef3ced3765fd2efa1760f256cef2aecd3687b (by decide +kernel))
    (s 126 (s 82 (k 7 9 0x1af4dfe29fa0ec4f547246d1366bd43e96f55f1aec8b713d4fe96fd5f1aeccb681b83ea57d1328f5bb729d51f8c7c63aa39bb665b08ed8768346f653631b7ae9de79eabed3711ec7b679ba4e8f7663749d8cd65b4aecdf52be9bb79ea8ee9f669b2de9dfe93b11fa4eca6cdf631f94ed77e93f1bd89d5df1efcc6cd3665d4dc79b44c5db (by decide +kernel))
    (s 72 (k 6 11 0x81d73fbae8beabf62bef3b89da8e49e9a7c53a81b35d9274d7ea38cbe6f90fb17a27b31b38eabf54710ed371be90dbaed0fa6ff38fc4e83d997623a49f37d9afcb7aa3b44d9d6d0fa95b (by decide +kernel))
    (s 52 (k 8 12 0xb0ec474b34f6e8fb4da23b039f34f6e33687d16f8f698d967527a6bf67ed1ee3373dd8cd29b25ea4e98d9d6e57b31f0efa56e5fac1d77ec56e2373df38ed67e3353f67b729b79eca6a7d31b2edcbf6b3b49b2efa4f487a35f43d977edbf0fd2eea1eceb166cbba95fb6f9c6e8fa75d4deaae2edc6eeb3b15ba4dca6c6ba95f97ebe6aafc4f4e3e3db2edc3f527e75b98dd76d03a71d35c75b4ace7d79fc0f5e72bed9fa8794774fb9eec47d933cf50366bd4ac799276cbb67e9afd0f1374f366fd6ee87695d9bf60f695b39da074b7ac98d772bd98fc1fd2b6abd94d31d94cabf29da4f663f2ff32d9c6cbb645b (by decide +kernel))
    (s 122 (k 6 8 0x103aebd55dcbf4ebf29d97c93b75ec868bd9aed13a93d42da4f497e75b51d9bf62fa81b44e98e49d9cf49beabb3cd9c7667ea3a53b07f7ddcbf65346fcf3b29f8cdccf54745edd7687b (by decide +kernel))
    (k 8 11 0x24e8e767b176d0be6fd83faaf4ef4af60f65db38d93750bf47d83fccf60fe4db38d9cf473e4990be4bd44dc4f453a89faddc1f6b3ef9a67671b2edd56e27af9f94d19d87d3dd89d8decdfa93d4ae9bec8b7218e76f3d87d59d8ddc4e25d937557a5d8e3687b3ad93f547a77d27d8e6cdfacff2dea0e60d966c9ba4ff2ed33da3c2989fe49b42dc5765ff55da7d4fd8ada4f60faabba0dc86e9fa77a5bb41f8ad07b43d9c6e6fb15d38da2760fb15f38daaf5df2274eb51ec9f713b41ea264dc75f51d8a749be59d3adbef5d741f65744e9ffd1edd7a97b38da1ee8b6abd90cf9d49eaafe83e71f97dbe7667f21b2eda2750b46f61f26e3ada8ed37a75f18fccf683aa79d7713d8acf3b38da1ee6362db (by decide +kernel))))))
    (s 110 (k 8 14 0x257b35d51ecaee2b73bd9ac87d89d3fb8afbeed03b27f99d15f89ed2f5573dee4b72dd9dd15f9de9e692dcaed0fb25a334d6e0f6a5d51fc67cf3b2bf92dc0ed9fb2bf95ec0ea5ed17ce74afe83496e0f747d92fc26e6bb27a6bb03a4372bd9ddc3ed97b33d79c65b49ec3ee9fb21d51d2bb81dc66d5fa71d31fcefd3f687a4bb2bd92fd1ede766fd52d3fd49daaee276f9b2ae97644f9bf4d7a7f8bb713f38dd1f64328e96e9a7d2b6afd9dd07f84c5db55dcef657f078ef1c7cdfa5d8f365bd55ecee75dc3e34da1ee97aa3a2befbf7ceabf5f3f37b77d13b2de9fe90d3ff99c7fd57cebb83dd2f667f07d7ddc4f60f4eee1f693b9deabe7dd13f44ec1ed47b0790f33e9dfc3ed4b729b94ea1e83eaaee67aabf4dea063cdbcf50f74bb83ebafe9baa5f48d03b90d9bf64f40f5f727eeb7a6fd75c4ba8f689d25fc9e99daaee27717b (by decide +kernel))
    (s 46 (k 8 13 0x39d88eca6b6dc87513b29b95da6f5131e68adc47633217e2b4bf68fb79f94dcbf6236fbd88e8e6edb22762b74fbb8ebef60725ee23f33ba2d8b6e53b1bf4afc87527f53a6732ee0fea3d9aed3e77ed06dd7681d99ccff94ed07ce724ed9770fb94ed2fcdf4ce95eccf5973e6e83713b98dd77653f0fd75d03a07afbb1f645f2dd0fd7dd37b21e917cd7a5bb49ecded036cfb49ebee49ec3ff1f65ba23ac9b55dc575f7e53d4ddc3f6ab4574bf6a1f51d99f557687b34d9a74d7a29b1ce9afcef1d6d37a358f366fd1be877cef1d6c63689d49e9e6c87a938d365fd3bcabd49c79b34c21b43ea4e3cf9a61eda86c8fa5b9d72275f3f4bb2bea87d0b703d81ec4665da1f4af1d61dda6ed03655b (by decide +kernel))
    (k 8 14 0x1e7633eabd49d3dd8cd3ff95d33b7dfc46df7a65d37c799e7709b7decf75df6fbd32f9de48d8d74d34aee076cff47e9c649ea47cff24f557486f4373189fa75d92d86f49f256d9f663d27f9a62fd9c74d316f55700fceb711f1adc1ed3fa67a7f1264fe8deccba69f7ac75f51db06c9fa49d35da8e32f8df537a7fb29fc4f60728ecf372bd89ecc7d5faf7d51d916ccb669b52d9df4efa27b1ae9a679ed66c976f3d37d967633446e27b2fd99dc8667e9de95ec1ed2b6f3d42eb3ecf36c1d79ec0e67d97e51da4edf7b07d89dc475efe69d95fa56df7a5b8f3733b83ec47657721b7be9a7e2bea3b55d94f463e4794faf3d4dd9fee23acff42e9e68ada8ed0f683d51fbde41e9be92d9a7d4b64db (by decide +kernel)))))))
    (s 83 (s 81 (k 8 12 0x39e98f5071fe36d9b759fb23d1edcb7cdb15ed0b685d2bebffe47e3db96fc8f65befff36da47647a57f8be98e3fda0e7fdbe763fef3b64d98f4dbf1bd7edc6f4b7e85b67d9d6c9ba6589bb09f2dc6db32ebef4cbe67b67e97f4d3196e13691b95ebcfe5bf098cbe5b90b673d91d31d18d937627a5bb4bcc1b7debbf5f7e73b7feb2eccf659d67e9b695fcb6c63a73d95dab6e13675b49d94750befbd7ec4df34d967637efb8b7e3dd41dd3e75ebee79d1bd88d9674a312edf7b1b993647b79ecafcafaf3a57f09b60d0fd7fec96e37673b7dea0f637effb95ebcedef66db2ceb07e37eeb9ebac9a37a5bb8be96fef7631b95ea0f583ecf93746ee9f6ebd67cadd2cd94e7aebbfd07673b95ebdeceb687b (by decide +kernel))
    (s 77 (k 7 11 0x46f5ffef7a2fb29da0eb9ed03b17b7edc5f50fa9d99f709b75dbff563eb1d3ffa1edfbaf9a2ff27d37fc26d2b725d93d09f43e937cdba4bf31dc56def6f3b67ebffe2f2c7647683d3fc3f99fa75b43c69b40ea7e43c85b75ea4ee5fb23f94ea1e8dda1f633723d8bdbd6d0bb258b3e85d8cd9b696fbff65f3de43cadb97ebf6e236fbb (by decide +kernel))
    (s 101 (k 7 11 0x193a6ff35e997cdb24ecdbab19bba69f20e997cdb693b33ebf7cdb24fe57b13f4fd9c6d1f697d6eea5636cb1b6eea47d3f67fb67e9bfe5be6d8a3a7ff4fd9af58fb19f58ecaede7693b42d97f59f4af5fb653d37eac629fcaecdb691f4fea7f56366b90b6f9d33ecafd2b693b3adc47647acff87d94f4ebe639e74af63f4cf69bf31d56fcf6ca373dd31d906e2770fd6ef9bf4cb1b6d63713d47f98fde73dede7a63d20fcdeca3467e6bb23a1faf9b64dbdf4df70fd36fbf648fc3f627487c83669d8cd996cd7681b (by decide +kernel))
    (k 8 13 0x12fd94fb3f6131af52b19ee1f72fd3af9afd2f66dd4ffa4e94fc5e31ea47e5bb1bf2dfa164fd9af52fe93b32dc5f583e97a2fb23b7ada0ee3fb2bf57c6dd32f92fcdba65f35db1edefb31f89d1b9f7197d8fafba37466d076f3b48ea1636fac7d9fafdd8dce7b89ebced03729d8ffa7766bf0ff7ece7b8febced0f709d4ac75f43c73d95e9c6e5370fd73da1f47f687d7cec57e1f5feca7727d73ccfd91da3edfbafdd84d2bb79da4ee2fae79fba6da27693d35dc5f61feddf7de9b6d6364fd25ebee8bfbd6e7fae7f39da1ed076ebb (by decide +kernel)))))
    (s 55 (s 85 (s 125 (k 7 11 0x24f6234275eb1b750f735b88ecaee27a87f39e8bee47b2bdb7d90ecd757f563b3da47b57ba7dcced8f643d38fa57e47af5f77ea4ed2f689d21cefd49d9cee4f6cfd49cfd99fb51a7b667d39c93f9ae9cf65f757b97ebd6d3b70fb9eebbf613b35b97db7753b48ed3bb3dd7cfc3f66b693b9eeca7e4b286ecb743d89fc27527b13b91dc2765f717a93735d8bcf5b75dcb7613b11a1f4cfe5f707d9afc57657f49f9ac6db84eccee5bb2dd38db1ee476f7b (by decide +kernel))
    (s 137 (k 7 13 0xe7a9dd87fc66f07af3adbf31a4bb31aafef9f83dccf62f466de7b17d96dcaee4f66bd96fc46ceba85d98fbe6d0fa5df3cc419d7a69b92dcaf58fb2fb99dcf6e47b41a83b4bf39d53b63eb1f663727b88d41d25cf7da5f9cea9dbe762f49ee234aee8fb2bd8bdc9f667719b26dca762327765f6f9d7bfb77ce3a89a434ae4edd06d3bb45d7cfb76e13785b41ea3e47ecaff1364bd95fcf6aedc9f5efa4bf93d2bb99ec66cebaf9fa0fcf6e63667b (by decide +kernel))
    (s 121 (k 6 9 0x47ec97e13b2bb57e9dfe4f41ed8fa87b7eeabf64f4afd5fac7a83707b96e9d7e4b426d2b69dd8fec5ee83a6bd8bdbf6dd7ac798fa77b93d07b63eabf53b72da1372fb9aecb693ec96e57ac7a83456d3ba6da136f7b (by decide +kernel))
    (k 8 12 0x111d8aed0697dc3fea7b11a63b0fba9ed4f5ef70fa13673d4afa3e63ebbe36ec3ed27725b95dd0765fe89d88fa5ed9fb2fa4bb09b88cf7b7be9ce97c4ff9eed9fe6b73dd63dcf7527acfb95dc3ee67715d8fed06e0ff35da0fc3ee6bb09b99ec26aeec9766b721a0f6efdb1d5bd49fd4ee1f729b3ced5fe4ff41d84d43f99d1fb7cdcbf6a7e43d90d1fa67717b75dc5f6231e762f3d746fedda2fa79f4edc26dd768fd47e9a6d37aa5b92fcf7623757d9aecced8f426def679da2ec863cfa4ec93b2190b6aff44e9cf52b725d57d31d97da4ed8f6ddd1cfccfe4b4d758f49f643741b7bd97769ba6db90e9e7d3b6c7d9aebdfe4b791b8cc97b83dd975eb227527a8fb3cfbdea6dcf6a0ebdfe43487687725d92ecaeabdbd697d8ffcb7a978e741ee4bb33d7addaf5eff1fb29da76e1f723b (by decide +kernel)))))
    (s 77 (s 129 (k 7 12 0xf3dadea5fd2fb3db90fa5f6236ffb8cec7eafec1ea6d3db8cebdf643727b88d23b88ed7fe5348fdf773dd9eeca6e6baf7f79dab766ff1994ba91d52d33b95d21b3cea969ad1fb7fdac767b41fdef1e752b1ff4d36ffa7bb1fb2dda3f563ef7a53a7991f4f6e6f681d34fa964edc8ee4b69fd7ce98ecf3aad8eb729a47ec9d31c759ff66bd4afbcee13639d92f9d62ae9ae36ed36e4baddb58dac74d7256d5fa678cbeff8cfb43d57da46e43717b (by decide +kernel))
    (k 7 11 0x243b1fac7f4ba47eaff67ec87647697a67711d99f9cf5ff6f7b43e9ff4d7257e4f709d49fa57d5f733d9afcb699ecae43ecd6e4b691d95fd068ad9df50ff09b7bdbcee57b1ff57eb3f63f717b95ec5631ea0e93d2ff90d17b7edd0765fb25b49eb9e90dd4765fb25b9adc5e83dc8f53bacfb4aea1e91ed2fd5fa97a5f69db6ec77b84dbaed3baf993f18f5fff23a23b41b7ae98fd4b697b9bec27527b19b97dccf65ff19a2b48ee47b17b75dcbf62bb09a6bf23b8bd27b67ec8fe5facfd91dcd6def6fbb (by decide +kernel)))
    (s 65 (k 6 9 0x57ea7f5e7713d84d2ff7ee92fe7b23ecefb17f79ce7d79c47b52eac66efa7691dabedd7693d58fbde97cf393fefbb40ec8fcc7a9598fa6bb49d9c74d7e9fb94ebbfe13af5b35ec66d1f6cbb (by decide +kernel))
    (s 101 (s 79 (k 7 12 0x137d21fcb7e13207627b45f7dda4f4d74ceea3157df7af38d7e55da5ecce19dcde89dcb6e0faf3a5ff2fd7ce9d69bdc4ee136c7b7de9d7613a75d35dcbee434ced2f729d47ea0692dac76a3747d58fa275231aee5b713d84dc0ed0ba7fa9be63f94d23f6eea47e4bf03b79cfdd3afa167eea06e276afb (by decide +kernel))
    (k 8 14 0xebd81c6bf91fbce81ebce92eca691d9ded23f25d3bec8fd63695b3ce9e759ff67b77c95d99ed462adc8765fa77b92ecaed9faefb3cda574ef37684dbaee47a91d3afcf7e27751d96d15b88d11d99d9e74d725636e9dee4b6ffd79ec8e97d9dfe0fb11b84db1ece7b33aa333f683f33a7bab1aa3667b2aebd74ab0feceb1ff65748667d9e6e6ba7799f4bf5bb6ada1370fb49da574e7f2dd7eecf6e236f7d3cd11903681d29f97752bf41f39dccfdcf681d91d9d74abe5dd3cdca7613e89d48e957ceb66bb2eec1f4ab6758f372fb35e9df59f1e6e43693b4bdc8f5e740f647e51f9edca7623711d96e9ce81db3ee7bb13f87d0fd9eec4edd7106ccfafdf89eb76d23741b3ce977e7be69d34e936e7ba41b95d9574cfa81f81f9a6e33723d91ebce2dda0752318edd7a93b3bdc96e07a5b98f0f664e9b6e5bedda1368fb (by decide +kernel)))
    (k 8 13 0x40f647f1fd4aea3e81db3ed2ff25d9efc274f3ecfb39ec8f59f496d9fb09b58e9e759f73dd91fb3e92dc9f59f426cb772bba3ebfe63fab74eba9ff48ecf7e47707b9eec8fe47acfb95d9d74b7acfba5dc96d63b138ebacfa5774ba1366bb4fed0758f727f67c95d93fabfe2bb238eff5fd93db1ed9fb47d89fa5693d96ee576fdd44ecaee4ff4bd95c77b63f9aede7715d91d3df7cec4fe0f506e07b07a4b72fd3bfc26e4bb13d95fc6692fcbf613753b31e9e63ac95d92dcf6d5f72bd8afa77643f03b87ed06e07b21a07b29d87d977e7b725b8fea77697709b67dbaedd7b0f8b7e97a1fa55d50e9a6e7b679b4beccfdd74f761f687b91ec0e88d0f92b729d3ac7fa67f13d97e86eceb3ce93d9ff563b07b81da7edf7693b (by decide +kernel))))))
    (s 125 (s 34 (s 85 (k 7 11 0x25f657a67b87ea4fccfecfdbfcfd92b4b75fb1c6d2f679b96ec8fcdba73d7bc9db9adc27d4328f613aebb6eec27d2f693b94eca74db6f5b44dc3f547a73a37f41d97fa7752743ee6b65fb49ec67deb19ed47aa18dbb23f7ada7ed07733d25fc1f4d3e5db50f92f54b3d6d47b2ba5feefa5faf5a6ba5df9ddc3ed27687b (by decide +kernel))
    (s 73 (k 8 11 0xbbb13d9ff8ded93a71d32d9cee1fa67b58ea567ce9e6c77e73d75c63b8aebbecff66bd3ce9d74d772fb4bdcaf52b4a7607671d4ac7fb39e97687e99ed0f74bf39eccf45bb09b4bda775fb3aee5f66bdc0c55f3fe92629c95d33d9a6d234f6d9f665d44fcb74cbe75b84e9b7e5fb29f39dc3f5ff18fcf3673d0dfbae3ada5ecebaffd79c73b33dc3f513e63d95d3bb43dbff66b2575ffaf9b31dc0e91ebfe77d9fed47713d9ffc9e29fc1e40eccfe5fa6bb84e9b7d0320e58da5ece3a6b8e76f3d89f9feceba8994769fb (by decide +kernel))
    (k 7 12 0xf5d48ec274eb6cbb43ea0ee7bb33d89eb1ee136f58d7e89f40c89d58f94f4c74ffe2767fb84ebf752fec7a37b2f92fec7a67687b8dec2650ec4ecff65fd2accbf3fe8fecd76f5d36f8ffd433ded0769fb52e99fcff2c74ffa89f52d98ecd7a758ffe5bd99ebde31d9b7e07af58bf29635dbd754b1fed13665d3ad09d2dfbd639f9ff4cba5ba376f794b66db41da7ee67a5bd88dbd644fa27513b15f7cd33b7bc83b44ebffcbb286d0f6a3b (by decide +kernel))))
    (s 20 (s 79 (k 7 11 0x127d41eb2e89dcb75bb2c6d0ba6df55fbd74dbe83b7bdc4f513e6bf99ec0e35fa6ee67a63f88ebd635da1679ea1ed576c1d43ecb7cdb6fd9076c7b35e9af4c721e55da77667e63d3ac6bb40eac6d27671d43ebd75ef66db7ec83b4bda8753ba71f42dc27523b25b4ddac767ff07d81dbcf64f693b79ecb7d0baf593b66bd9feccedfb683b39d9b7523a75b43eab6dfba65f2ec75873af990fa91a2366db44dc4f54b4b7cdbefd9076a3b (by decide +kernel))
    (s 67 (k 7 11 0x41ed2f4f341f67be5bb2de9e639dcbf5d765dd9efcf764bf0ff88d19a5f697b49dbaf637a6dd7bd93ee5fe6dd99fd0749ff33f4bdc4764ba83a2b733f63dbfeca7a6dd7bda4f65feebb67da6edf3aa19fbb11b88ecce49c5fb7eecafe83a5fb28ebdf5d7216c9f72fb95ec9677dbdf5fbb11f9dd33b36e9774cf69dd9ec73b49dc3ed57711d8dca1f2ee9d644e9b6c37679d52eda6e13ac7f77cfff79d15b3cecf7d5b3e6e6773bd50f977513693b77ebbf6574bedef6a3b (by decide +kernel))
    (k 8 12 0x103a83d87cabb35ea47d131d74e7f2fd7afa0ed57663d55d3dd67d90e2dcebd2ee9d6cd7acfb55c73b42e9d684ebafd136a3b49d97edffaa392ba71d4ed2fb1eeb764ed3db67fc3fe7bb25f8cd1199ff03b7aeb2639f86fedb28ed2772fd84fc3fcf3e93f7becbe97ec3e67c73b87ea4ed0b715d7efcf631c939076abb33d9d7503a63b16ecbfcf3a75b9decb74874263ada8ed27691d21ec274e7675b65f8ff4c7f37f2dd11f31e9d650da6ecd7b09d8cc79f84ebae35dcbed276cfb49ec469aec8e88c93a136fdd7ada27cbbaf59271e6d57697b (by decide +kernel))))
    (s 41 (s 73 (k 7 11 0x3bec4f6ff41e43db3f557b13f58c5fb1bda1f67fb3bf89fac64fd96ecb7acff65eaaed9fb03b33d90753ff15d20fa6e67c79b41ea7fd372c6d37a87b3fdbd7513a798d7709d38f9df53b6ebd8cd0f8bba47f84d9e6d9faebf35dcbed13b0fd7ef9c6cd74bf4e3eabb43d96f4dbaabb58da5ee07b29d2dcc993f709d7ac9fa4f65bd43cefb9aecaf67770fba8ed076136ebf77e9a6e5f6a3b (by decide +kernel))
    (s 85 (k 7 13 0x177597ef58e3a71d31da7fd47aa193b1ded43a9b8cf685b50ec6768bf09a8f6a58ebaddd4bf976d97ea194bb11d52cfdb3ae9ae2ed8beec76cbd96cf7a27427d4b276cefa5df39ceba83e97d95d9cf627741d88d09f7bd9c6c9fa5f9efa71b7ada26cbfaa3d0ddccfcbfa43b8aecbe3bec4f53f723b7bda0ed2faa3a5faebb89ec5e63da5f51331f67f286c5f6a3d96fcef53b711d8dfcae7edcceddfac7f63eccfe1f66bb96ea8f61f4bedef687b (by decide +kernel))
    (k 7 10 0x9dd67fccf54bb2db8aeb3e7ed9ff53bb2d89b725ba1ebce6ed93f507687b4dea962aeb2fd37206cf3acff3ceb7692d2fb4dfcef507687b4bd9ff623aeff95c63d28db7750b67fd8bd8ef677687b51d9074ab15752366bd97d9af58f4b74634263fdac6d8fa6bf91ec9fd23b3fb3fdc4ed43a6bd39d63b2dc879bbe9bb43e9df5236f7d42d9474bba6d92f73bdbcc2ff7ac65b0decce2eea4652c6bb2dda26d4765bd8ac87f39ea8f50f25ed8f4cedebac9a2728e3fdc8f64bb09f97dbded0769fb (by decide +kernel))))
    (s 79 (k 6 8 0x107a7fa8fa83d91dc0ecffb13b65f9ff58f1cf4ff44ede7691d93ea4f5634ced2f691d41eccee233dee5f65bd3bf98f4ff6f7d32f9dfd236ddd2ee9dfce751ee5baefb42db07507f2dd60ebf6cbf6918eb6a3b (by decide +kernel))
    (k 8 12 0x19f65f1fe58e8ff513a6bb52d98eccfab1d3fdbcfdd7b17d9bf9fed9f69bb88eac7e47b3db9ffc276234bed37f11d97c73f65db3fd2f697d75e98ee1fa77b4bec3f4ef663a6b6ebd79ebae3bd99e7fe8ffceba77a8f67fb3cea5ee7f75fd84ebafe6ba5fb97dccf4c7e63d9add2f6576ffb51dc0f4bba5987f67ff4ddbaf543e39d95c97b33e96fe5fa97b35d9c74fff03d33dc3f65f70fd8acddf9feb2ee7b679b87ec1f4ffea1b3cc95b67da4eec7b0f94ba89f49cddd44fd8edd7a93f9ec79d7edb26eafb2b89f43e7ada1752ba69f92ecbfe13673f2eda76cef673d67c77f75ea8e3ac93b3bebd641dbd74abe9d893a3f86365dd7ac9da6b689b2fda0f527acfb49ea0ec4c3fb2eea17d07156e57a5f907a93a1f6cf8d7667b35ea4fcebe77d2ef8bfd3b17f5eb689b26ebf74bb62ff2eea76deb1e6d2f6abb (by decide +kernel))))))
    (s 132 (s 27 (s 85 (k 7 10 0x4c76573d6bfd2bd97fa4fd9f72fd91ccbfa4e96ee47af5b3bdcaf4ebf45f63d11d67d33f7bdc8f5e731f627675d92cf7b36dcb6e47b2fd22ec8edef723d8bcebb42e9af497226e276ddb57ec9761f6afd98ec9687da56e97f33d79c5fd9aec96cbbe77f75d9df657f25f8becae99ecfee6b70fb97dc975e7f239ef64bd44ec9ee2769db (by decide +kernel))
    (k 8 13 0x247aa3f7ffa6f5e772df79ea6fd474b7d9f71fd4bd5bd35fa8fe07a8ff67ea8ed97725d79fa6ee5b6b1b4aec4e3bcffd95fbae51da8f4ef3afcf3a83a2772bd65fbfeee3677d36d5df75e9dfd47376cbfb2db96ec0fd47aebba3dccf61fecbd7cfcae89dd2f64be77f36d3fd92edc7e576ddb75dcbee53713d1eecbfd97e77b7fec4e97ebfeb8dc0f65372db35ea5fd2fa77f75dc4e8fecbe7fca3b56d9d6e8bb0ff75d2dd81da7752fe71d3cc9df75dcbee57b2bd81fb76d476cfb58e91e51e96ee5bb25d75eabe92fcaedf3276cf372fd8ccb18efe83b79da4ede7aadd51db77547f2bb58ebde56ebdfe0769bb51ea8f6476a3d3afbfee5bab1f79dcbf657b29f91dc4ed9769fb (by decide +kernel)))
    (s 41 (s 86 (k 5 7 0x4bea3e2fea8fcb7e89b4ffbaf53f28fe4ba75937687b75e9afd0f3af63fb03b51d99753fb1194716ee27693b (by decide +kernel))
    (s 78 (k 6 12 0x87ebae87ebdee1facbf2ee9dee5ff0fd7bdc4e44dcd761fe85b2fe9e7caf20ed07a85d65c83a676cbd3fda7ecd7b0ff92ebced97b0ff8aec974f3f2bb75dcbec97af3d55d27b89da4ee27af3937b1fd8add2763f506dd7687b (by decide +kernel))
    (k 8 12 0x89d2efb2697fc576476abd4fd35b65f95f513ecbd4ff9c6d9347ee6bac9f27f92f6576abf4fcf5b35ec8fd97f0ff2beac658e9ae83d2fb75dcbf5d7ef3ba9eaaf4afea3b89da4ee47acbf3bc89f7cea16defb23d65dc97647ea3f81da27557f45d7cdc9689da7ed47b17da4da17497687b98ed1692d0fd51faaf627723b87ed2fea7af9f95d13b94da5f597f0fa7fb1fda4d2bb75d99f6cbb25fa9d9af547713b97da4edbb6cfd51ea16d9fa9bf3adbcf50f6f3d18fb3f657f139e748ed47b13d3fdb2ed27693d55d23d92db76d27a83d49c71b4dea4e3ada174b769bd38eb2ee83e93d32d9fecebb13d79d2993f693997e65d92ec1fceb69bb48d8f6deba7193fa65b55ec46ecfa5fa6b6cbd8be8bed3faf5b38c4bb65ea7fcbfb35f95cabb64dcbf597f23d4dd4ba076f3a07b2fd51d9fe89da4ecdb72db (by decide +kernel))))
    (s 150 (k 7 11 0x14bd35fc4759f4aed9fb258d7a83b79dc5f607197607f49d89dc0f4ebf25a9766bb9bea563afd2f64b767d3cec96dffb11a93b23b3adc0eceba9ff89dcaed4768fd44ea3e67f98ecbfa5bf2fe9b6e4ba7fb94ebce41dc4f4e369fb3feac7e7fe5ff67ebce92da4ed23acfd51da5e1cec4f6236ff93f6a3d95f9b758f693b3adb2ee4ba71d49c9587b723d79d138b76a3a47ac9a8fb2b907aa3f8bd92ee57b198bf4d6cdb6abb (by decide +kernel))
    (k 7 10 0x1a763f52649fcaf64be69d9adb2ed57b53f8bec6ea8fbde51dcd7deb69fd51ea4ed0f1d7527a878dbe918b772fd49fa1e4bdc96d5b707d44d2bdbfccfabb65fd41d2bd65ddf6d3fb2bd43ed4ee4f33e49d9a7483a79b95ea1e35da0e55dc96d57a73f49eaae2cda4f597a41f35da0e36d9ff50f1a6d3fb03913735b4edc4f597e87913a5ffa8cabb95eb3e51c93b98eaaf62f71fda3fd667cea27ce3a89a57693b94dd56d0fa79a33a8fb3ce9a641dcaf527e93d55d9c6e4b6ddb (by decide +kernel)))))
    (s 139 (s 34 (k 8 13 0x57e92f6a7a6595f66bda9fa7ede7665d4ac79a47b19d79da0ee77b1b8cbe798bb226cdba79d47fa2696dac6d13a918eb65bd8de90677c5f8b7e6db3ac7fa6fa43f2dfcb7cbfa4fd7af96ee37683b4fdd375ffe839ffa5bf95d9a754b52fd07b2ba67f4b897713b41ea8644ebffe67b0fb2ddc6ed43af59133aed0f6a3b7ae9afd13ef5d2de9b6cbba55f35e9a6ddfaf5b3cdc9f55fe43d31cebb38da3ee5fb138a7a71f75f99e92ebf62edd4ede7b13897669d47fbd74b7e6df44da8ed0f70fd91fd3e44ca1d8cd9af5fb3d6d076abb (by decide +kernel))
    (k 8 12 0x11bd3beabfdd76ddd2eea76ce3a7793f72fd75f9dfd13747d52d11a27ec7f3bec5634ebf7d4b13edd7687b58ec4f4c721eb6c4fb7eeabfd3b13f4e3e7994b741b8fe9dfe23456d07723d7ec5d8f3e5dd90cfd90b721d87dabf4dba43b25ec9e99db3e75da3ed57733d75fbce7ef8e760772bd7cd3bd83dc876076ddb75ecbf5e76b1db6fa4681dc96dd7b219d7af9b81cf9d58ec0eea767fd43c4bb88c83b4ddc3f62bb11f2fea96dfbeefd41d25a1f71bb36ea1f55b71fd36fab67cdaaf4bfef5d8fcefb41d4bd94fb06e57b1bb7edbaee3fb6df2ffc6f507669db6fa4692dc0ed83a6793fa8f8d7aabb44ec7ed3fb19d3cdd1edfb6c1d4ffc0ee276a3b (by decide +kernel)))
    (s 121 (k 7 11 0x24faafd9dfd8763f72fb34edb7e6327f647e819236f7b8ae95764fb31b56dcae95ebdee2767fd4fc81f55ea4ed231ff53fe81d9ac9bb55ea4ed57a93da5dabef0369fd3feabe49dbdf53773bb57ecbfd57af7b8fda4f557aa5b9ffd0758fa31b95dcb6e0f72bd49ed17647783f6efd4765b6b1b48ec8fd37e839ef703b (by decide +kernel))
    (k 8 12 0x14ba75997b07d75c9bb40da3e48ea07cd7f23d3bdc1fcabb29d91c91b81d9ff4abb2bd36d9d62de9b7d23703b4dda3f54b1d648ca3b4fdcef65f44fd47f07d89ebe6dd7687b97ea7f647733d91f9fecefa3ff4bdc1fe57b2ff3cea8e91dc3ee3fb2bd65fd9697fcff66b47e91dc3ee1facbd4bdcbfe0f6ebba9ecf657f99f54773fd91fb2eecbacba7bb1fa4770fb50ebae83dc4ed03b29d3cda5f69716f537783b57eca64feb3ee97b6dd94dcf691dcaed3fa6dd58fa8e91da46e07693b4eec8fe2bea5d8ffbaed3bb3df95d13ba3e9a764771390fa69f88dbdee3fb3394bb45a4771fd57d83f2eed07e571d6cef24ecf3a8fb8debae43dc1ed9fb3df3ceb2e8ad2b927e93d65fd36cdb735da0ecbeddfa83d9adc8eecbef7d4bfca68fda76e1f6abb (by decide +kernel))))))))))
    (s 99 (s 85 (s 60 (s 145 (k 8 13 0x149d89ec66e27ab192b51f5efe93d89da36e1fab1a271f7e5376db89e8dfe9fa89f4ad07b7dec5f4b7e6dbbced263edca6e27b07a4375db83ea8751b26e36d29b8cc97d90dab6eafb5dfaeec86c6fb09b8bd05b10ea57d27aa5b94e887d6329695fa5f537297eafb3ba57f4192b76db3edd27613ef9d39ea56cc3695d7ccf7d7cfdb6e8be97d95fd76cfb68db4be94752fa71ba7dab6e4b693d22ec864bc9b94b70fd65fd268cc89b44ea5e56d98f4efe938b3e7df46d9df677f33d65dccf52766dba6da2769326e90ea5fd5b669d2de986d1b697d44c45db6dcae9dec7e93ec8689dca761f741b3edcf6cb3b218bfb07f36dbbf5f7e95d2ced27d47a2ff2dc95b46d96f4db709b1bda5752ba4db44e9b6c8b66dd56e9b6b5da5f52b136cdf72db (by decide +kernel))
    (s 82 (k 7 10 0x267b17f8bec87653707b36ec67e57aa3f9dfc3ee4baf9ba1eaff4d3ea3b8bdbeecf7aafd3dfdd765bf2bb8bdbe75f3b25b36ec06e336f3b3eecaf52b667f95e88e44c6fb44ebef4af71fd2dda1ecd3a5fd1cfcae50da574afa7db57da2ee57a8990fb6bf03fa275176f9d93f9bee8366fd99d8cf50f19e25fc96d27713b (by decide +kernel))
    (k 8 12 0x117a5f917a6db4dea867dec7f65f44ed1b6f9b99ebbe7dc97b8febbf63f1cee7bb13f84d39b75da275d721fe0fa89f22dcff653b07b2cfd76e13b3ff75c97d18dd26d1bb25f65f96e34c6db9eec16aec4595bb21b4dea2f6436adf46c19b4be9ee84fac646c6dbacd976e13a97a27a31a034fee3fa978dba8db75da3745f47e75f92ecfbaeb92f22748b74dd44fa5e79ea2e46d9b6d43b21b1cdd1ee67af79f3f07d45dbe750b65dd44d9374fb1f74276438fbb5df82c73b83fc4f5df44f60b6ebb4ad98f597a2f8e7707d97ec3ed97f33b4bd9bee13b3392f5076574bee67b3bb87fc274e7f2bf99c3ffa9ecce37dc1ecfba8df83ea5645ea36cdb68bd84c87aa7b2ff37da1f4fbe8dd96d09b18da26e27705d7cd39d5fc6f8db709d41c89b79dc9764bb2da1368dd83edb7e4b623b92ec261cdbe74fbf13f44f8ff5df3e646dd06dd7693b (by decide +kernel))))
    (s 68 (s 54 (k 8 14 0x7debce65ea0edf7a61dabfc27657769a27711b96ec7f613713f42e98f4b76f7b91dc4f4fb4676274a7df76f3daeeca6e136bfd35d4fa2f65bd22d09f38e9167dd9174fb723bc0ebef50718ee13b17d84c83b9cdcd6defa9fd89dbd74e33eed17446c736fbd7bccbd97ebd6e6bb11b84dbd75176f7d91ec3f65f745f9ac75d2dd97f507e69b84d96f4bfa69b45ddaee2fa5bf34d29d45ec66e3faf5a13671d8add1ee93b09f95ebeee57b83a27711b2fe9a7507735b19dbdf57f427d7fafbb4dd976e67a8bf19ec4e1ffbcf57f709b49da0f527ef7d4fda565fecbe45d0fd5fc63d94d2fb49ec4ee13695d7bde16e23a97a6351f4af24e84da575176f7ad766fb (by decide +kernel))
    (k 8 12 0x7aecb762f677d3dc758efaf3d3dd97ee13735d84ed76defb1fa2b67db8aebdfcfbe7dd7dd9d755b2369aed7694e9af723715b3edc26ce772dd35ecfe3edbee87eac695ed7761f6eba5f709b4bda574bba5fb52c5dd89ea4edeb1f6d17711d29c9b9f7ebfd1ffa4fcfb70fd75d2ff43e9af65f67dba3ea1e58cfbb4bda7f527afb97f6efd2dfca762bb3bf7ad71b22d976d17655b56ecd74fb71fd3efc57e67b11b7bdc4f647e5dd8fdc4f51beada23709b51ea5699ea86e47eadd4acf9d8ad35a13e8db88da574df673b37ec8e65fcbf4bbf23a3f68dd7cfc2752b711b4bd9776cb1a74bbe77d52dceece3b2bd89dc46d17661b70e907cb3b11d7cd956d27afbd4dd9a6cb7a8bd8ac9ba7b65db2aeaff4bb22ee23a9ba83e31b7cc31d45c95b7edc5769bef583b3bf69b16e8cc59b37ebe6e9bb15f77fcd6cfb685b (by decide +kernel)))
    (s 88 (k 7 10 0x83d43c6fd43f9df4b7697d57c6fd33dcf6e8ba73f1ef9a63be96fd0f1b6e5b695b84ebcfe13a73f3dd9ef4f7b09b4bd9cf49318636c83b36ecffe23e6f90f675b20eb86bce937e5be29a3367bd96e9b6cd3685b25ec57cd3a85b30eabfd0f2164fd9b74c3b5db39e98636c59b25e9b7cd3695b39e957caba7390b3aeea3a43f2ce956e131b6d2767db (by decide +kernel))
    (s 80 (k 8 12 0x53d3ac55f7cec6630da0fe27b6df34ea6e8ada0fe2f717d34ebe74cf6fbb34e9de24da37633a458ebb21b41d9d75f3a69b43d986d4762fd4fc5f90723750f683d43c6fb3ae9774e3e83b7ce9d7cdf707d4fc8df7cfc6630dc96caba75907ea7b34e9a749362fd38c61b46fa6f433e719eb3df4ab683b4fea1edf7673b2ce9774efe8db52e97766b65bd4adc574bbe45b34da574d3ebfd4ad29b38d9774e7e59f1ce96646db875eb4a7d7fa879f3671b89ea9e83ea1f4ef715b21eb7652d2bb34d8f6dbba45a2be87f2cfca7df337754b3774b3645873b159f3669b2ada375f3f19873aa7a5758fcb74ef62be87b34d986d17721d33e907e73e59babea9e7cdce762fb39f91ec66dd76f7d9fe9be7dd57b8acf7d53dbe6c4f685b (by decide +kernel))
    (k 6 10 0x227a8bf45e97fcfb72dd3ee96ed0f426e13a5bd43c8bd89ec26e0b66db42c95b4bea1e92ec1fe57b2fd89d07b84d987e13b07a0fb13b45dc1f4b30c63eda36e4bb07f94fb774db4af647577dbb4fedbba8b8db44ee1366992b671b (by decide +kernel))))))
    (s 121 (s 86 (k 8 12 0x5dd91ca78dfa91a27a91f46fa9ed03af9f21d23d84f96fcdf226cffe6fd44fcff50366db4fdb2ecb7a8791ba8794367dd52cf991be878f3657d43c6b9f7246d0fa5bf2fd139136a3b43e96748b16fce718644da3f4dbe81b47eb2e43e9dee53a71d84dabed23723d3fed2fe2f709a07e8ff40ea3fd232becf367bb52ea97513731d43c7d903f19d53dc4f4d7a87a2b66ff48db2ed4ba6f9efa7dd2eda06cf7a81a27aa5b3cdabee53a59f8afc2637f9bf5136a5d3cd9dee4bafbf8cfca765b297697f25b3febeee2775dd94fc9652ebefe5b717b7cec162eca38abaf9f43dc56d4368bb (by decide +kernel))
    (s 83 (k 8 14 0x65ea574f76fdd50dc276bb4b650eb2e92da36d97afda0bb31b9ceac7543526e5bf25b48e9b7ec3653b84ebee7cec2698dc4f66bb15b96ecdf65f576e27e7dd7ed2da2f739b4fecbe89fbe6e6fa91f48ea36e13773b42e9ef55fecb8fb6fda9bafda5b4c6e9f665b4fecc67cebe76f36f9d7dfd36e2b675d4aece6e53577e9325769bb379436fdb41ebe74cb67db57ea2f6dfeebb51ea2e2fda36e2773db75ec97e97b13a4b45ee5bb23f82da8755f2874df715b82ed3f62b6a1d0cd94e7fecbe17da2f4a71c6e0bb37b96ec4fec3a6f9431c68add66cd372fd89fc5e9cdbf7647a71d8adc16e53665d48f9ef527236ce3e6fd46c6dd65db0765b737b84dcaed1ba73a57a93b20fb0754bacbd45c8db40d9aecbfaa191bea3b41e9b7e7b2174db4b6d63719b (by decide +kernel))
    (s 87 (s 62 (k 7 13 0x1efa2f8bbe83da3fc4fcbbea392768dfa3ec4f4b7e5db45fa96e2fb29f9aea3764f24ee13695b1ee917ccbe45d41da9764fa93b1fea4e4ad96ed6366fd2de98e51da37d4b2974b7ec1d52c8bb92ec1748fe8db75da4ecf368dd2aec6749310646da4ed17aa5b9ce967cd3256d0367bd91fd77e03a49f40d29d2cfcf7653456c3374db49ec1fe2b4a7e53b35daed09b3cc15b22d9ef4e3691b (by decide +kernel))
    (k 8 13 0x143a55d4ad41a27719917e79d8aea86d2b496e7be7fd49e996d23ea1a4baa5b48ea8632f966e13a75f42d03d42c59ba4dcaf6334d6d27a75f8bd2bd49fa2ecf3a6fb4ada174b3e85d50e966e93735aafb79d95da56c9b72db97ecafcbbea3a2bf47d95fcbea0d13b45fcbf517e8bd51dc5edfb6c1d3cc5bf95ea0e3dc71b83ebe7dc3aa58f3747d8cdb074f316fce3426cf7a83a2f661b3ced0695ea4f60f695f3bc5bb3de95e32ec2754b1ee83da4ece366fb8cea0fe0fa03ba6fd37547a77a0fa95ba5d8becdfaa1d3cc77b84eca67bcc1dbcdcafd2b717d41d96eccba6fd83da4fe0fb158bfb13b7bd9c6d1768db (by decide +kernel)))
    (s 88 (k 8 11 0x149d84fd17e53a61d43dc56e57a9ff91fb2e51e9dee57a53927725b4fea0f5276a3da5fc0fe2f685d4ffa8e7ddd36e33a55f4ffa8e7df9e760ff15d83d3fb92dcf6cebaffd50d17b41ea874b36a1da4d8a757f256df7693d3cf96649e94fe9faa3f7ddd26d2b136df7a9ff44ea7f657aa3b7dda0f62f645b7debffd4b27fcb7a83a4be93b29d9b6e5b677da4fb2e82edc7653e83d2dd49b8adceecb3b39f2ceca6e4b709d89eca6e9fb29f91fc16e5fb29a53a59da4dcefd0f715b49e9b74c31662ddaff507693d91fa963cdc96ebb727d40d0390b27fcefb49f7bec57e0b4eee0728eea3b3ba674674f3496d2774db7dec8e94f9ef60f496d0fa83f51e96ee93f15b92ebef693ea3b32e9974abf51b4fdc66e7b67db (by decide +kernel))
    (k 8 12 0x92ea1f62fa7bf4adc4f513669da4fbefd2ba61b3ec8db7ffa87517a87b7fea4ee5f683d95e9cfc83256e6bb03927226d3f66dd2fe917e6b689f7fe9afe33e89f81da1644e91e2df9374d767df49dc6766f227653f15f8cd2bb9aed1e34f917e5bf17b3ddafed476fbd3ec79d4ada1e51f9af633a7db49dbef66751f65f287e2f66bd9decb632dcae89dca76dbe5dd34dc56d17691d35e97644d9e7cf3b25f3bda3f633e77f81c7db48e9e692fa4ee57b019f7e89d96fbefe2b72bd8afc1e92d9ff6a3a69b8bd9eed7f6a5b (by decide +kernel))))))
    (s 117 (s 139 (k 7 10 0x23755fe5dd48c8d91fa91903eadba9ec87cffb2d95f44ed4b68bba9ea9764368dd82da6ed1fa2394fe8dd57d9af62741fd5fe8bb37da2f56314f4fff2f917eadb43dab755f25764baf9b91da0e40ea47d1fb23f56dabf647ea7b82d9f7523ea7a07b2395b721b53ea9f55b187e4f23ed6367bb (by decide +kernel))
    (k 8 13 0x227aaf8ebe87913b03a27f15aa3ab1f84dca6e27aeffa8e9f7e83f0996376bdabd13f57dc16e0bb07a0fb41b57fc175636afd45dc5760b21ee77707d89d4bd92ec268fd9bf683b2ba334dee276afb83e9e760b67df4be9bfe0ff33b84cb1b89ec27563709d8ffc4e56da1ee5f681d3ff8cf4a729ed0ba5394fe8f96364dda4fa564bfa3f54f673ba3e9ffd5fea790771fd4bfac7e43a618f3e7ff8fc8fa3fa79f4ddab6e4bb03fa3ec97e0b6b1d84dabee13ab1d4adcb74d3a81f57dc16d4f67bb81ec57627b0392ba91a0b725b4aea37cf3f09b57dc176132c6e53b098fbac1dacdcaf6bfe8ff1bdc8682da9ed27723b (by decide +kernel)))
    (s 125 (s 139 (k 7 10 0x2b757ff43f3fea87d3ff3fd33dab757ff43b89d9ff6071e7607a7fb50cbfb4ddac7507689d52fb074c329e46da475131af54f44e46d9e7563663bb7ecb76976fff27ea174af6a5d3cf9afe4f679d2bfd2ed7f67bb96ebffe8fe87b44ea1e45c6df7aea463ad95fd63a919171aed3f6a3b (by decide +kernel))
    (s 145 (k 7 11 0x4b750be7bd31c6db31ecffe5b57761367fb89e9b656da5e48ebff67f44ee53a95b53d9ef633b098fb27ed63a7bf53da0eebfa7ff3dea7edefe79d4fec47d4f695b4ddbdf653b2dbafebdfe236effbded7f54f7339ff6cbd89d5fdaeeab694dcef6534b6cb7a83abf3ded63703d44ea0e2ddb06d3f6a3b (by decide +kernel))
    (s 127 (k 7 10 0x45755b4b7e27f3fd96d13f53dd0f66bb15f9ddcb7e1fb43f9eecb68ad3bb92da9f633f11d87d49d8cdd46e7b4aee2bb3bd56da1fe13a89d33fc4fe5b73dd92d98ee676a3b2dec6764bb15b51dcefd47aa7a23b3db95dcf750fb2db9deaff69b687a2b725a6769bb99ec6767b496e77b3bd8adcb6cc7a7594f683b (by decide +kernel))
    (k 8 12 0x9bd52c89d8ae967e7fa79f44c6db94dca767fb13f92dc57543f3dd88dccedf36adb51ec47d636a3d95ecaf4f7771f3adcaf6274cf49767b90f719d65e947e2774df84ec97ceb681d9bccbd99da1edf367bd3dea0ee27aadf48eac6d976cbd8cec2681d9cf6d3ac1f2dfb2eb5dcaf4f7711b51dca6e67b3795babf8eb689d5fc87b92ecaeafdc1f54fb37f95ccbdacfccee2372dd99fcae8cdcdf627729ba9dcff627f33d51d15b9eec9755b719b51ec57e0fb25a33737d89dca6d37b33f3dec0ed5bacbf89da0e9ceab7d234b75636f5d3dece620d9ef54b6c1b51dc46e7769fb (by decide +kernel)))))
    (s 129 (s 73 (k 7 11 0xb1d58ed46cd7ab194b306cf3b47d7fcb1b35f9bed37b27d3ddcaf5ff6a5d4dea47d5f6a5d58dc8ed1bac1f24ecef647ac1b31c79b52dd474b3ac1b7fe98e82c79b58dca7677e91d3dd23b57d9f6cf7b19d95fbfed5fb05d58dcafe7bb29f57ec16cf7723b37dc96cb7b2dd3af96fd1372bd9bf9f646dafe91e9c7583f2bf3dc8db3dea46d5f695d95fc176bb497cfb72bd36edf6e0ba6df92dcb6d63709b (by decide +kernel))
    (s 77 (k 7 11 0x7bd9bfabfdebb058f7e9fa2f6add4fd27d8fcf7d7bed363ddc8ed03a3d95bf67d3cec86d4b6ffb92da974c7e9f8c7a81d48c9fb90dc1636ea8640fa4753f6bff82d7bb9cecce3ded4ed4752ee2f653b52ea0755b663d48fa0657da9754748f60be8db56ea3e48ec8fd032becf7717b3de9e74c7f19d60da96c5facb91be79f40cadb7fd9cf4db48f52368993f67db (by decide +kernel))
    (k 8 11 0x1ef4f7aadb4aed1f507695d3cc91f3fdac74f3247cf76afb91fc974dbb51b41ec97e5b67dd48d23d36dc26d2ba91a13e91d3dfcdf63ff23b92dabecd7b29d96dccfd03b25b89ea27e136adb4fda0f673af99efe7db92fa0f66feaffafee3e2dfca766f71fb84da374c7467583ef78f76b1d25fccee33aa5d29dbe751be63f3dc7db92d96f64b32e46e9ef6f372bb84dbfed23a6bd35ebdecfb4cecfbab1f57ea46e4b729d93ecd6e8f247513a6da47eb1b65dca766b47f68f65bd94d23badf9eecb7b2dd88fcded2ba5bf7fd9d751f4a691dcaee1369fb41ea7fdf3a89d3cfa97d13a9fbadd9aee67a57907a57f2dda274fba89fa6da974f3ef9b35dceee03affd57c57bade91e41c6bba3ed0e2dfbd67cec8ea5da274cf24755be5fb60ea7ee47a8395f75bb8fd9eee2f6a3b (by decide +kernel))))
    (s 137 (s 81 (s 67 (k 6 9 0x92ec7f62f719d44d17d2df986ccba898b7e7db9ddcdf61f24f4b772bb34ea87d17689d30c6df49ea2644ec56e83e79d8fca5b3edac6cfba8ba6ff0f917b3bf8fec5ecb76adb (by decide +kernel))
    (k 8 13 0x16f63f4ce9dfa3f55f297d17723d42fa1751315ed23a8994b65bd56c63d3eda0f65be4bd31c67b53da36dff6cbd91fabfe2fa8ba23683d57fccf5172c769b685b4aebe75174f7e57236d07a85963665d8bfc2644d96eed76f7d99cafd8bdc8f61368dd52ec47d13691917785b58eabfcfbe6bd8feceee5745ee67a6bd95dc26d4ba89f48c8bb9bda7ed1fa27d35d9d62deac751f747d2deceee5723fd83679d2df9976b7e6bb60ec16a3f96feb7a6bb92dabecfb691d36fbff657a95b2decafcebea1b60da9ee1fa89f82e997d97747d92eafee1f4176334bee57709b5feca760b4dee0bb378f3a5bb57fa4757f747ba5e96fd5febf913a9ff9bdabf4cf5074af70fb9ddcef6df4ceb7ed4ecc7f05a6f4ef4dba91f53dbe74f3eafb87d9b754311f513e63b5fdcbed17693b (by decide +kernel)))
    (k 7 11 0x21f52ba79d3ed9f762b679d3efa26e13a7dd3cda276231becdb693b99e9f767f733d36c6ff96dcdf60bb23b84da7ecbba6fd48fca7df3506df3b23a4b723d48fc26d3feafb36ea475f323761fe6f8db72fb45ed4e45e9be8aebe69bdcbed3f715d95ed26cd3e8dd9efbe6d03a8d91bb25b8cdbfecdba5b8ffe6393fe6dd29fc6657ecb69ed9bed1ba6f8dbe93b91da9ee5ba8df53fa375ff72fd43d9074d7207df3a43a53a6ff84fa26cff66fd44f9b6cd7b3bf7cfc16a5f9575f3ef9d40d9bf4d7e89b9bda2ed3f6adb (by decide +kernel)))
    (k 8 13 0x41ed6fe1fe79d48fc1fcf7723f31ea47653723f4fd9a752bb29f82d2bb99c8dd4aea4ee4770ff87ea47e1fa8db31fd2f61f24fd47709d4adc274ebe73f4afa8e40e9b6d03a7bb95d9f74c7e93f51fcff613e95b91dbfed4f719d3ce94ee4beffd91ec3ee0f1bee7bf1fd49ec3ee7ff05d84fbffcefa93f87dc8ed13b15b3ce9df66727e37dc3f54f74db36dc8f647b05b8aea8fe5fef7b43ecee8afc276d727f5274fed27a79b91dbfed5faa7a9ba6df8feca7cf3e6f913693b91ec27d134f67fdc3ee47a95a53b23f31c6ff4fdcf74dfe59d95fc8644c6d8f3693b83d9f6e5faa7d84d3bda1fc56e4bb63d8fdc8edff66bd99fa7fe13b23d37da4ee0f72db58dc5763ff2ff39ea8e97fbded0fe47d37ecbfe6769fb51ecafe97b0f947f43b7fdc174fba63f2de98fcfbe7bb31e9b7d5f1ef52f66fb83da9f52f43ee7fa6d94f1e769726ed473fee476adb (by decide +kernel))))))))
    (s 75 (s 129 (s 86 (k 8 12 0xa7a79f7cfa8f48bef98c3ac9b3bdd6f63ff21d65da474f326ecdb679d36c77d3dea463deac6cdb69bb37d9df4db1f692faff5f7653dbbf8b7d7fe8bb8feabea3dabf647693b95ec27e4bb09a37b25f84c77b58e98692f9f695ec6e84d9b6d47721d92ec8749be6fb3bdc174dfe7bf48d21d37fac6cdb69bb7fda2f517a8bd37eac7cdb725b4ddb9ecd7aa1d58d25babe9c7e57f05f58d09b5fea274db2c6df7709d92d05f92e987593e7db90db2ed1bb09d3afac6df7a63d91eb2ed97b1b8bf709b44da8eebba31f38ebe6defb058db711d5ff9b7623ef7ba2dc1f5eff3da67671d50fc86d1769fb (by decide +kernel))
    (s 88 (k 8 11 0x9fd51fa4f643a6dd91da6ecdf65dd52e9374f366db35e9fe36ed4fcf3effb2ee9e74db723b37d9e7633a798c36a3b7fe9e74db296e4f4efcefb27a5766f927725b4aecafe73b23f94d45f8fdcaf5273ff537725b9aed6f5476958d7a9f8c356feb7b05d95da4ed9faebb17e9be7fc9bb36dcb6e1371bd96fc6641ec67e7772dd67fc6767be95d36d2db9ddc46cf3b5d8ab177e4bb47d67d4db41ea7fd9f4b6cdb729bb6ebd632ea8f4f775bbbaeca7e4f65df92ecff603f4fa0f29763374db9cec26a4cf7f4aede7ec346f693759b96d9b6e476fbb (by decide +kernel))
    (s 87 (k 7 13 0x1f3acf9f3a79a476cfd41fa074f76ebb37eb9e4ddcaf623447657f21f8ddc8763365dd40ea96e43e9fb87ec07677f2ba43721d8cdb9ecbbb29d50fa96e57a95b6eeb7746f6fda37729d67eb9e95dc3eebb68bb4eea3667eb3f52becbb4dce7d8deb3ee436cfd75d93ed3bb29d49ec3fd1b75df75ea76cfb693d52dcf75cff3bf9eeca6e47516e576f9d7bfc175d767dd4efb9f527b3bb52dc86cf768dd40fc1752b2fe46d29b90ea3664d9e648dc96d37a9592baebb46eb3e4fc95923709b (by decide +kernel))
    (k 8 12 0x1df587effd7ae977d3b30ed0365bd7ec8b93f68bd7ee977d3ff07b92e9e74abf01d32da2ee1facff4fcfbb29da4ecfbacff36e9de61dbef68be7da6fb35f88cffa13689f10eb3f50b47e7bd1bb84c91b4fdbef513f29d36fa2684da274dbe778f3693b3de9de49eb77613e9fb44dbe74d7a9fb46d9874fb4de7ffa37df7a75daefb767dec1765772db84da7ed3fafbf8febffc93f09b3dda56d836a3b45e9bf5ff26ecdfafff99fa6fdef72dd92fbee3de9de3eda8ed23a7fd4df9e6d3fb23f7fec6ed93b2df88dbded43b19a53247653e39b40ebe6d23a9b8dbb4df28f9f6d9367dd83e92e3dc8b8df6dd8ffb4dd92fbfed37679b90db0edefb3bf61eb7765b4eee33acfb88d9b766bea3d92fbee67dbef4fb27ecdba79f18f9df4db4e6cfba9fb61dca6cf3b33d8dd33d8fc9bb29dc97d37a938fb677d96ecd68dda6e61dbfed7f6a5b (by decide +kernel)))))
    (s 124 (s 117 (k 7 9 0x8bd82ea06d43b05d31c53f3cdc7f60bb09b44fa4ee1fb1fa77ea1d84ea4ee13b1fb97da1ed5b71fd67fa0fe1fa8dd31d9e7d0bb0ff8fc81b49dc8760b1af54f18f65347ecdf679d40c93b91dabed0fb338fbb0ff84d1fb93e9bfd9ff23d38f9de49dd7f62bf3dda0fc3ecefb09b8fd9e6d0bb0fd38cfbd87fc5677da4ee67a7da1347ed136abb (by decide +kernel))
    (s 125 (k 8 12 0x2876efb45f60dcbf647f2bda3dc26e3348f55baffd46d98ecf3a6db8adc67513aab957a79b9edc27557b3df88da56e23b09a13b11a8b693d56ca78db72fba3eb0fd43f3dda9fa4ee4bf47d84e9efd2772bb49ecbed7f73fb84ec4652ea8ee6bb23f8cca3d8add66e4bb25d84dab764bf35a23735d8cdcbed5bb15da0dcbf67f447d57aa7a3371591773db99dcd7587ac3d49dcce92da4f64bf09b55e9e7e77abfb5febbe3ce9b6d3f28ee2b74dd51ea8627dcf753b73bd49cadd4eca1b92da9e8cdc9ed57affd55e9dfe574eeeebea3b52ec57653286ce3e9597f6a1d60ea2640c7db51ed4f54f6aba8b73dbbfe9f750f28ee23b53ba1d35d88fc6699dd37653681d60eea6e8b4f6e5f70fb (by decide +kernel))
    (s 97 (k 6 9 0x52ea8692fcef647b29d45fceee63733d31ea2e9ddc66d57a9da6faa7943681d49ca194b72bb87dcaf64bf33d4eeb2e7bda27d57693d99ec9690dcd7677e71f92cf7b52dc1ed4bb33f4dfd27543a8999f446e576ffb (by decide +kernel))
    (k 8 12 0x97eab649ea1636da56b5fcc760f47ec2dab750ba9db3eea174d7e9db30d9f75efb0595b671b64da77693a95a6769fda0fbbfcfb705d38c95a3fa959ef707a13689b8aec9762bea3da2ecaee4b426def73ddc8d0fb38ecf752b733d92dc1ecf36afd55eaaf55b4fee2372bd99ec8ee2b67bd39e9b7d0f721da9d09d51dcafe23b33b55dbded03aa7f99ea9fe471bed43a8bd2eec1644e9decdb4becdbb23b56da4ed13a79a57e7df84d09d11fa374e366db37ea8e39ed0ee7ba71a676a3d91da56d5770fb3dea7e91fccf6471e751b693d84d2bf91c9fda0fcced136abb8fe9b755743f52772bb37e9b649ea2ee67729d44e9e63bd9b691dab6e0f6cbb (by decide +kernel)))))
    (s 119 (s 125 (k 7 11 0x97ec3e9eeb3f6576a7f48ecd7e7b2c6e2371bd97fcd7623b2fb51da874e3a77a7f446e1f256e1fb15947b3da236b1b88ecbfe6bb1bd97da8ec73729b92ebf6a4ea8fdff6b1d94e9b7563e7bd55dd26e4766dd51fbfee2b73bd94fc3ecf36fdd55eca7e1f735d0cd63f4aebde38da4f50f6abf48ecf7d6372dd36cadb88dac7653ef7da4e9f6d576ffa2b689b (by decide +kernel))
    (k 8 13 0x15ba89f4ae9e6e3fa778a7f25b94ec7fd5be7db67eca7d4f6cfd67ea2ed63a6db87ea9e45ea9ea1d98edcfb11d80d2fb3ceb3fe876fdd88ecd687dd4ece7741d8fecbfcf3725947679d4ad0ff44e9e64fc79d4ad9e759ff27d80ec6ee1f1aee9f67db58eca7d5ba75f87ea97d3b2c636dc4752b6c9b53dac7653e9dd4afc3fd936a3d36d1fd4ad9e6e4b723b55d9cf52be85d44fa7e3cea56cd7ac9f82ea57cf3711d91ebde87d9dfe4fa6db44dd3ecfb695d4eec8f61fe95b3cdc96e4fb25d55dc9f653f23f4fdabed0fb2fd44fa2f64b3dee2366fd45d41993b23d3cdc96e0b68bd55ea4e90dc8f4dfe6db87dab6d976abd8ac89d8afcbee7bb53f55fc9754f49754f24ed57a79f37dc8ee1f73dd3cfd0f52722ed4f49751348f6ef62db3cea5644ca78df6b1a0b6ebb (by decide +kernel)))
    (s 144 (k 8 11 0x497593efff64ec97d93a7db83ec8ed576abd37eab6e0fecbb80eb27d4ba7df52eca6e3341ee33b2bf7fdb0ed93aa5d42c79b3de9ef52729ed0fa93d8cc79a0f70f95b6cbb94ebde87caba2bb118f3b07b50e9f76531e6e1f6a5b61dc6765fb1bb50ecbfe532b762bb19b97fca63cdc1ee83a83d9dd9f755732755b72fb50eca6e1f67bd53ca1f3ceab6e0b6ebb45dc1761f2af61ff059d768bd80ecf761f6a7b94dc975032474dbf5db4eeaaf4fb73db65ecae53fa2e36fcb6d9367bd92ebafd5f6ebd91c6ff45d1bd91c6bd28fc3f4df72bb3edaaecf3695b (by decide +kernel))
    (s 149 (s 74 (k 8 13 0x223afff65d3dd94cabb73ed5e36fbf652ec2687db9f6676e7da1dcb74db447d63f11d53da9754f22ec8ba77d52c71b55dbeed37aaf9d7663b53ebde3debaee1fa4394fecbb83ec3e7dec3eb1da9f67fb09f7bd96ee0bb078b7ef7f3ce9f7cf3a6ff4edc3ec876abb91dabf54fa8b9f767bd73ca7f58fbaedf7a7ba5bb09b36e9c664d9274dfa5bb84e8df47fe8db30da26e0fac9997b07f37dd1763fb0fb91d9e6d57673b7fea7f4f73eed13b099fff2dd84fa7fcf73eed8368dd24eb2650c7bb53dc3f613e45d84fbeed13f09d7dd23d87d9e6d576a3b (by decide +kernel))
    (k 7 10 0x4975fff07d64fc9631ec7f67f709f7bec9683dc8ed57705d83fb2ee0ba89f55fa968de98f54b6ffb61dcd757ff29f24e9f658ea4635dbf75436c3d52fcbf557671ba4dccf623e89d94d15b6ed9ef6672c7d27ec3a13a6bf6eea26d47737b8cea8f65f467d23aa1a53639b8cecb69aec46ce3a93f3bca18d7a5b8e311edefa7bba4d926e4b6fbb (by decide +kernel)))
    (k 7 10 0xa5d83fc475efeabb51ec47d4baaba0f73bb9eea27d87a71b99fc1fd97707d7bfb2e97ec27e03b3fb84ebdfd0bb33b93ecce94dc1ed57723b8feccfe2b4275ff6a3f50ebff60f296d87711d7bf9f758716e7bec8e61c6db9fec7e99dc1ed5771bb51ec675434a7613e5dd36d39dadda5644da8ed7f649d6efa276b7f09f24ea96c93a9190b4474a7226d4772dd93fa27463f37d84dcfed2766db58d9df50b2c7e37acbf8cee6627da8f613f33d51d11ba0dbdf5471f7e93b09b8ada26d576fbb (by decide +kernel)))))))
    (s 81 (s 74 (s 83 (k 7 12 0x253b1bf50eb2690dc3f6133afd93a7ff50e9eee37717b89e98759332edd71d7543ec9a4367bd48cefbb3ebefdf7ac9d75d31b87db074ff44ecb7ac1f48cefb3aea87d93486c8373db50ebe7ca3a7bf84da375231d75ffa498f76a1b34d9a75233ff4d3e7bb91fb26df3b2dd36db27c6fa5bf64c59f2ce9d7d43693b64ea36dffa5bf64cffd25c59f50d9eec5f6f9d7cecb74db6c9b30e9f636c8db60e9d75436c992763dd42c59f34ca1f49ea868fe96ed836f7d7ffb26cf7641b95d9ef583e918f7af999369bb (by decide +kernel))
    (s 62 (k 8 13 0x16f51fe9dd3bdcafdf3abfb2de9d646c8dd3dc51b3de98684dd1766b5b7527b13f9edc96cbba4b91bf5dd8fec0e46db3ee07abfd2ef96e95da4ee2fb03a93f03dbcdb7760367bb94dc4749b2ff4b771bd2df9decf7ef3d2decafebb693b84d926de7b2bf57f96fe27afba0716f4c7a47b95dafed27f47d7cec7eca3a47b8beaffcbf62fd26d5dd9dd99ecf7659b60dc2753ff1bd89cddf3dfafed2371fd94fc968fed06dfbb29f57ec96e57ef3b81eca7d9f663d90cffb2dec976076cfd2dea6e17f98ee4ba2ff95fa96d5f68db3fe9de89ed07dd7a63f31e96e20dcaed5f70fd7dfa2f4ff4862de96f4c723e25dcaee27729d81dafed2773dd3bceff90c77d49fbe7cbfb13f9ef9474ef723b5fe9de52dd06e27a77d49db3e57ec7e33fc7f4ef6a5ba7e8de17fa3e92ecf628f9b652c77b91dcaed57679b (by decide +kernel))
    (s 69 (k 8 12 0x1e7657a9b91b64fd95c49f3cca5ba0e9df657693b23e96e52c77d44c5fb3dda37537f05d7bd37f0eec3ee576cff95e96fcbb237d4b3cecf3b03d70f9e7e57693b57d9e7593a59f30c79897691a37b179f740e4dda4f5dfefbd48ec3fc8f6c9b42ea0ed0bb038f3689b87ecef4f745ee2fafbf3cec3edd7679d2dd218d7b2f9df71bb80eabfe1f3be81d9ded6f679d34eb2667ea963cf8bee5762dd24fa87d3baf9d70d9b7593669b3cc77b27eb3f4af661d34c77b7dec4e82ebe6e5bb119df65fb44daaee43ab7f98ecaf4d3ecfb55dc8759fef7b4eea7764b689d3cc93fa0dbdf4f72bf52772bb88eade70e9e7d4324ee43727da3f9ef4ff6abd31d33b8bdc4ee37a7f98351f5f36fbb2eea476236cff67e9a667e93ed9fa759236b7b82ea4ee076bfb (by decide +kernel))
    (s 48 (s 68 (k 7 11 0x113d81d13d96fce67edc0f53faaba57711b87ea776276abf7cda775fb44f65b69fd46eadfe6f6fdd5bf916e236fbb4ee9b753b40edbbb11d31c798eff2bb55dcd76374d746f703d35fc4ed3be9fb95ec7e55ebe7d57b2bb88dadf60768db84d9a74dbe91d52d41f96fa976236f99d7ab7f55ca5a736fdb7ee9dfd3ff1fd95c77da0daaed3b6a5d81f9a660d37f4fe96ed1b717b (by decide +kernel))
    (k 8 12 0x4fea362ee97756f68d94badd923649b3beb3f60bb31b70d9df56fe91b5fea8650ebeeeb3669b99ecc7d1ba73d95fa37d5f71fd20fa37ceb20e2dd9de60daaf56fb31b55ecaec83a41d39fcaed1be9da4b69dd46d17b46e99fd3b3eed436f9b31e9dfe3fb2d8dbe83d3bc9db4fdc5f60716f55fef3f24ecb748369fb31e907ceb72bb46db07d6fa91b84dc5f64bb2bf91da37e67a63d46d41b5bdc87683f23d8bd2df7ed2bb52dcf76574b76077218efb03a5740f6276fbbacdc5f60b486b8ec4fe7be41fb0ea76e4b6f9b3becafe47ef9d4efb765bda3f647eaff95fa36e13679b (by decide +kernel)))
    (s 125 (k 8 14 0x77ec5e42e91ee23aefd81d1bb9ed9a753be89b4dd03d3decf6c83a67f95dc8f613f03f95ea4ed1369ba6fe89d2cc79d6ef96677dccf657effb2dd96753b6c1b44eb2677ecae44ec4ecd3b17b7cecae84da76d57713d8bd5df8bebf754b717d60dc6ed7f70fd95fa4fd57227483a8998369fb8becd681e9e7c87a939dfe7bb9edc5f5ffe9bb77ecb762f679d70fa469edcdfcd3a9db64c89b5bdc0f62f1b74f3497483e5bf8bc7bb60dcaf62f1efd4b69dd7cdafec53735d3cecf6c93a83f50c69f52ecb7e2fedda131e6cef6c9d21ec5fc9320edfba79b44d9e7527a41f20e9efd3f72bb24ea974f3677b96e96fe13e89b60d9e761fa9fa5769dd70c69f87ea86e13a79b3bdbe749fe69f52e926cf3226d5767bd48fcb7e2fe79d94f9e765b6a5b79ecafe2f4b7d83669d4efbe6d7f645b (by decide +kernel))
    (s 132 (k 8 12 0x26bb75937aabd60c89ba2d9074eb0bf657e75983f03d44d926e2fb03a47e79baedcaf67357634e9e660ebae49fb2eaeed26e57725b91eb2f5ff717d75dcd6d3b679d81c93d55d47f7fd2bb89eaaf63f55f62772bb91ec0ee8b6ddb92ec8fcf3ac1913a8db82dc7f653703f8feabe91fbfeaffbff55fb47b82dc4f55772bb3de9e7513ac1f9bdb2646dc4f5d7276e2f72db9ced2766b723d60d03f7ccabd3cfcaee4b659d44cf9f87c91d98d9e75f3abfb34ecaee4b76db94ec7f62f72ba0bb29a57496e4bb17d98d9a7e6b75db75eb0644c59f3de9ef5236898d36b7d91fbae3cdb075d7a79b26dcb6ebba9d913e79a47b11ae3b11f44f9e695dcb6dbb645b (by decide +kernel))
    (k 6 8 0x4e76fb1a76bb721d9ada474efaabd3dd9a6e4b669d3cf9df6631df57f246c7b781d5be9efe07677d4fc7b9ff69db96da27653f2bd3bf8f6cf3ea5f3be9ee9ce9e6cd3679d52fbae8debae5bfa26d236fdb (by decide +kernel))))))))
    (s 79 (s 72 (k 8 14 0x32e9b7cef1af4efb1bd8bc5fd84d94e44dbef61332fcbf326cb3a898cb66db7bea27cbfb35f14fa27ebbf09b3edbef5f7af7b6edac6d3ba75993b03f81ec5ee131deddfa63f3bd098a3e59f49ea2f527e59b9aea2f527e59b84d996cbfa63d84d97f527a63b2cda36cfb6afb7dea2e36fc6f627a45f45d9b7ccb65bd8df96f637f09d8bd27b7ddc7f4b7efb8bff1bd4ed01b81d9ded6f651d3ae96eceba8f8ef1f63eec4fccb645b9beb767efca63ee9efe27659b8dec2764b67dd32c93f42d13b89eb76cdb725d7ffc6fe03a89d94d15b8dec9684dbcedffb1bf88d29da4f97fe03456df7735b7bed5754b3dfe37711d32e9f69bdc4ee43677d44e9f63bc37b8fea1645ec4fe6767bd2dfa168dd93ed17aa58d7f13a4f717b84e9cf4d71f61cdc7f527725d88dc6f63f45f4bf693d45fc4ed1365fd92ebee80c77b52d9af517376e076bfb (by decide +kernel))
    (s 68 (s 124 (k 7 11 0x22fb338ffb27a476c3d7fdccf58745e79d9df627a85b88eccecfbf11d2deceed5744fd876f7b3ee9774fba65b49db2e2ee96ec97a39f16c65d49fb2e1cf9f6cdb6a5d9bf96e81fb2e30d9f7663ae196f685b45dbef5bb32eb6ed17ceba7db0b665a2772bd98d47d97d13bbcd92f4bbe6df3ae9b7d1b2aeceba6d95b65bb32ea4f4c31f6eafb13f8fd35d81d9b6dbba8d96f67dd2de9b6e2beadb9bdaaf4c321ee1366dd84ebcfd4bb27f9dcfbb3bdadf50b735d84fa961fe9465ff9f6e0769db (by decide +kernel))
    (s 154 (k 8 12 0x7fd3be987d3b6dd8a3a6bf2feaff4cb685b2fe97f557649b8ceaffe7ba51f2fdbbe30d9f6cf7b09d30da77ccba83d2df986d1b711d84d3dd60eb76ec7709daad37b2edc5767bf5da9b4276ab4decbfa6193b67db0ed97762ba77f55f9f6cb7b03f65c6bf5fe9de65c77d5ff97ecfb709d3be9ee2df906cbb6a5d81f85750716fcf7709d7dcef9071decc369db22d9f74fba65f24eb776cff85b81c77bc0dbd7517acb957e618fb68d893addb31dc0f5c3a7d9f7709a13a6bf7dec263bda76e53659b8cebff7136c996342765bedda23733d79ebfe77d1bbb3fdbf6af4bedffafba072fee07b03d64ec46c7f665d42d96e7bd98ed83b19d6ecbfb47dc2757faefda5dc0ec83a5f8efaabb84eac6d7f3eee5366db (by decide +kernel))
    (s 139 (k 8 12 0x16f4a3e5da9ba85d9bdab751b16ec93685d28fcdf51ba5bb24d9d7637af5b2de97e3bd97f613b29a27703baed8c6c7fa5b8ef3f74bbec1b3aecb7d5be7d89367fd96fc2765bf5bb96e926d5be7d8d7a3f8f7a5bb81fa0f4ef69dbb8dab7627b1fb99ebd6d07a83d8dd9decc3a4fd4edc4f67374bd8ffc4e94dc0eebb645b82ec0fe07b37b18ed27e47a6bb8cdc7e35ec6e7dda7753bb29b7aebf6d076fbd8febd6aedb0f64fafbb7aec6ee936efb3ae92e32c5bf4eec2765b276addb0681d9f76b749f647685b89d966cafa3f90b23f4c72175176efb41c83d45ebbecafb03f42d13b81ebee45ebbed17a83b1ae99645ea16d83b03b89d81eedf683d8df8ffc97a83f2fc5bb2fea3e41c85b27dbbf5071fee2bafbf2de96f517e4bbb6f9962fe9f632f8a6e276f5d9cd11da4dbbee4f66db (by decide +kernel))
    (s 129 (s 54 (k 6 10 0x42757ff27d5beb0edeba5bd70da2ee8fb05f89fc4764718ee3fa83f94dc26c9772dd70fd7f653426e27effd84d119ef6c3d88ec6f653709b82d97ee5baf5d61dbbf5bb4afdf768dd2fe96ed7f426c83665d84eca7d7f67db (by decide +kernel))
    (k 8 11 0x105d96ec2691da774fbf29b5fea36a6c5b893e9dd3efcdf613651b7dec263ec6bf28fc27583176d87a85a0bb09f2ed97f51b1f6c9361dba4d9875bb4274bb625fade987dbb4b6e97b09a53f13f84ec7ed4baf3fbbebfee53466d3b65dd12fab765b6a5d2fc5d8bfa7db4ed9d7583749b84ec17e73effd91d23d30fab6e13a9db96d9f74cbeb1a6fb09b8fd29baed916e33b45d30ecf6e2372dd60fe06e57b19a3f18edffac1d9efc46e13b05b89dcb76dbb3d99f276e53649da2ea161bd9af497649d22fbee42eb0ecf7a8bb2fdbff6232ffcfb749b88eca769b6619efb099c3a61ba2d9f750b66bd3bd29f4eda2f4fbefdbc2dbff5c3b13f82dc8e96eb874fb46ee6fb79a13677d84f9f64edca6ebb659b (by decide +kernel)))
    (s 119 (k 7 11 0x1f7583177ca34b75ef4475c32967ddc475176abd3ed926e47b1ba3fa93a2765fd2dc49f88ebee82e9f6ca3749b18dcc76733f760b4a6e2bb2dd88dc47673711d89d11d7ddca6ee3677d2dcc195ba5da2baabf3ed926e93645bb4eca68afc4694ed17623713b3eec57ed3f05d9cda7765375db0ceb868debd6e23a49f3dec47d0b6abf3edd26cb3713d7dd11d89cc3f91ec17e232afccb1f6e2bafbbaddbf7667417587715d7ddc9ee2bb13a53f13d82d92f4fb446d1766db (by decide +kernel))
    (k 7 12 0x233b11a23b198db6f3d8dd1bd64dbef4b7749b7aec6febb663d84fbfe3eebf7dfbb15b79dcb753bb15b88cfbb6edc6f59768bda4fa2f613a75b3eccbb84ec46e73b4d90bf4dd96dc27527307defb2dd84d966e67b45d84d9b6ee3747d42d1bf84ed5ee2ba7df42fbdee936ffd49ccbabb76bbabec275efaffa93685b6eec46c93a8b8dbf09d3adb2ef0b747d84fb2f4b7a6db88e9aecc7a5bd35d926ecf67dd61c75b7beceee53b05897f09f5fe9f6d4b22ee6f713b (by decide +kernel)))))))
    (k 8 12 0x117d96fc675fbef9b14ec67ca364991fa838b7e53d25ea0fd17659b81ea2e43ec6761340fd1f65bb9aec27df34cfcdbb17f47ec0fe6b6f9a336f9d7ef9ded07661b4edc274e7e73d7cd8e7ca7e73d98ea0ee6be8fd36fc67507f25d47dcd6e6ba19b84dc0f627aaf907709d81fa3edf3661b2dec67e33a7f94bf098cb649b46da0f4bfb018b7e8bf30da3f57fa83b20ec4f65be83d91fca6e13659b45ea1f483759f8becd647ec8ed5fa779f3709b52c61b4ed967613e85b5be9b7df320f4dbe6bd56cf9b2cda36d936fbd43cf7d7df997ca720ec93a6d8e7a6dd2cdca6cdba59f8cd9b76136ddd6eec46d0f68f8eb639d9de98e3ff9ce2cdc876bbb35f84dabf507e59b30da4f473e83d7bc59b36d9f6df7afbd2edc2749314fcdb717d99ec6ee77f4dd91fc2614d9f6d0b6b1b (by decide +kernel))))
    (s 69 (s 144 (k 8 13 0x3af68be87d56d4594b186d07a87d3edbaf62ff61b3ee9f75876f5f19e9dec8769ba33af9f87eca6dbb65dd3eed1ed9321f6c33d748769b94b6adb3cd997627a7bf3edbf762721e88fa1f6271b7d6f6e1d81fc4e49d96f4cb44762767bd5bfa4e88cfdb9cd966cf7a358f7a9382365bf36f9d63aea4f4f71f6c93713d8afbae49fa1e5fe9eecb3729bb0e99675e9d6ec3b49d89dc3f597b5db96d31b36db26d93aebd3efafe49d9d75fbe93d3bc6db5bdab76c31974dbf2fd56d90edbb296cf3691b3ce967623a45b55e976d0f6c3d9cfbd74bb731da2cadd0cda46a3dc6f62fb03b9add175eb24688d9eecefaadd99ca78cb6799276a1b (by decide +kernel))
    (s 129 (s 91 (k 6 9 0x133d57c9bf42e9e754b6ebd3cea96d23677b34e9e652f9a7593237cf3aa5b32d95f54be91b41dc6761fe7fd3fec5ec9fb27b5ffd2f6774a7e1f713b3feb3e2bec1687da0ee1fb11a53f1b9df689b (by decide +kernel))
    (s 73 (k 7 10 0x2b74f71ffe97b09f57da875f7e7ff57c91d35f9fe67fafee4f6add56e9eee33b25f8cec27e8f6afb48eb075bb4efebf6bfb9bdddf60b51f66ff11b77dcaf57f2b699c59d9acddd95dd76cbfb3bf33e97e35da97523f29fa5fca7677713b33ecaed87689d36fa274cb73bd35fc1648db074cf67f99f70fb (by decide +kernel))
    (k 8 11 0x14dd25cf7d44ed7edf3675a57aefd3fc7bb44f9e74f73e6d5b67fd87c89d48d0fd9ddd7f66ff0f9f3663b3cece632e9e644dca6d4b65bd3dfc274bbf3591b725d82c5df2dec46d23b11f3adafeccbaa1f3dfcd75eb236d5f735d8cfc6f633b2ba1f74bf32ea27e6b729b41ec974b7711b52db3ed23b19d32cc1f46dcd74cbaf5d57dd2ed4b74fd48c89993ef9d56fb0646d97f66b26e52d98edf3b13d44d9d656c89d4dd358ffb13d44d9e648d4bb52db0ecafaaff2deb3ed13a89d7ae977d4b1e6d5b67fb3ddc5ee2fa5bd44fc66d4bb19f67fb06e6fb258ffea5d47dab6e4bb2bda5d92f5f3ac9b23d99759f20ed5f6f3b (by decide +kernel))))
    (s 139 (s 137 (k 7 13 0x111d2efd9696c85d9cdaff54ba69f26ed6ee5b689d7cc85badea27d832ff4ff3e6e8fea1b5bea962ee9efd6f306cf7a7ff7cdabee9772fd95cafd94dce755ff47b75dbf76e7a7bf46cf9fa4ca1b7cecae88daff5572bee63b11d64dcb7623497697685a93709ab774dd84ecb6e5369dd5ffc06e4f6a1d88e91edf3a91acb6e1a9bb11d8ccfdb44dc475433e7583b19b5fec46dfb65db96ea2750b6f9da3fa86cf3733b (by decide +kernel))
    (s 121 (k 6 10 0x55ea3fd4ba7fb42c89d3bd09d47dbf75f71de3ffbf751f775b97d2db2ee9a7d57e8ff3fca1b80ed2e55d4ff41fa475f352754f466d4ba79d52f9f6d1b406ee7657d92ca7a576afb (by decide +kernel))
    (s 125 (k 7 12 0x3bea463fea26d13a5db46c7fd9ddbaf5f33275f3556e7721ed4bafdf46cadab7af5b46ea86e6fabfa5f4eeedfb5baebf3bdc1dbaed4fa7f8ffaad94f5d6eefb4fae7f2fb8dd98eccfaa7f77fa976e7aebb8dca1da5d9fecd3b1bf3ffafecf772fd2ffd07513e5ffaddcef68713e97e97ecaf6abb (by decide +kernel))
    (s 117 (k 8 12 0x64ed075dfe89fa4dc569cc6bda8d19b8cea869cec6657dc3eeb7b0ff32ebd76bbb3595f68db57eade3cdcded07426e57b47a93f2bd8ada6f66ff2ba5366bd8cdadf593167ebb2476774d6e1f737d7ac8df57ebd656dcd751beada5b709b8cea8768b4c6e573e6eeb71bd2bfcdf59f737d5bf9aee6fb53d95d49b64ea969ddbe6eb7acf90b1ae84dc975ebb3ba77a89b9bed6eb2dd8ee6fb25aa770fb97dce766f56e8ad49d3bfa47663286e57aafbb0fcaf613747b44e9df5236b7b98e9d7cd3a9db34e98fd13691993705b (by decide +kernel))
    (k 7 11 0x29764f2274bb2974f3733b52ea86a5fbd75f3aadf35ebbee4b446e57775d82d31f7cecc74d7f2badf751dbcd31a2b6cfa6f6a5d8ad31a0373bb87db07623b11dccd9b6e4bacff98cc9913ab7b52d5db92ed47e674a69ad96750b2dfd4b4e766baa5d57dca6e1f6a5da6ed068add27d4bb77a536fdb94ece644ea2750b6fdfa4dc46ddf71bb (by decide +kernel))))))
    (s 119 (k 7 13 0x93d99d47da1faafdd7727f56ea275f3f05a9372da4bacfa5f3aed27aaf99772bba3ea27527e8795751fe536fbbb2ed0f5d7eb7b94ed7fe67e8fd43d2bb61dc3ee53b29d67dd7771fb73a9ba85a67749b7ef9df5eb527e0372fb8dda4f6bfab7bafed06ee7a93f3ac89d49fe16e8f747d50fd1f55f747d7dda8755f43ee53777d49eadeafda8764fa93ba3dc16e4fa93f3cea0e50dbef693af9b42dcbee27689d57d0fd57eb2ee5772fd87cfbb7be96f5574be93dc4ed23a899ef33feb7a85a93f49d9adcbee37711b (by decide +kernel))
    (s 135 (k 7 12 0x53ecafe77a89f50d31b46eab75276cbba0ed7766317f55b777ba0e95ecf3aaff53eb2ecfba59f42d3bb97dcef50f765d49e967cbfe8f993a67b9ddaaecd3a89f57cb7b89daaf4bfaaddbbda974af6add55da1e9ddd1767bf3dd94fd76d13a75927e6bb56d2fb7ddcc766facba576c9f49eab63cdddf4dbb29fb5dc4fd4bb37f89c85a27add8dbb29f32ec4ecbf693b9ddb2e8ceb77657711b44d9e75436c3b (by decide +kernel))
    (k 8 14 0x115d67eccfe4ff33d97dabf65ff35d92d27b84da9f65f62f55752e9decbee4b6e1d92fb8754f72bb8adbcecbfb15d9bda4f677f098ebb47f5bed7ee33727b5bed1fe33f09a4febfb92e93f69bb4bba6ec9ee3364fd88dcbedf76ebdb2ea4f59774bb5bea4e99dd7f51f2b7697e5bf49fade57ddbf67752fd7f76bb79e9e7d5ff2ba6324f51f4cef0b74bd99d87f60d33dafdb0f51f693d5fd9e768feb795f737b49edbfe67aabf47da4f68ff6ff5fdbcf557497cd721657dc9ee23b45a73b15ad3741da4fa4f5976ebb7deade57ebee5fc93b94ec5649faaee4f741d55fab7557e4fb47d33b97dc4ee57b35fa3ea363cfc96d97a83d9dfbcee57456e232b755fef3f50eaffd87667d57d77d47daaee276f7b (by decide +kernel)))))))
    (s 119 (s 59 (s 97 (k 6 10 0xfbd43c8f9efa85b50fbdf48bafbf2dc67b48dca76e3aad95ba6dd19dcb6e57a67b91ebdee2b727d95e99ee6bb2db31ea967bdc46cb7b27f8bda26cb3b23d81d21b7dec9fe4faf7a4766bd49d2bb8ad96f4ff1a74d7727a2f679b (by decide +kernel))
    (s 62 (k 7 10 0x2dea27e37e79d44fa96e53a85a53afbf2dfa26e47b11a37e5bf8bd96f5ff67bba5e91fdf746f5f73decb7aeba8f52f63f717b2dec6fcb7afb89f6ffb43d9b751332fdf71e7d27693d2cf9a658fa9751f2974b32c649da163cd97f61f43f50b45f63f679b88ec8fdf73decbfb29d88d0fb3ad1bb7bea163cd0fd82d11a9f749d8df9afe3f45ee47a9390fb11b7ddd46defafbf3cebaee23af7d97dc5e8dd8ced136abb (by decide +kernel))
    (k 8 13 0x60eac636e9a7e4fa69f4edab643ea96cf3693d81fa46e6bb5dd4eecd6e47739f4eebe6cc3693d93fd3f693b5ff7bdd3752753753b2aee4f723b42eaafe83b3dab7e7fa9f689d31fcb7513e7bb44e9aecff3fecd7aabdaddcbee37691d7eea9644da27557e7b86f723d48fa265bfc8f5ff227d5ba91b3dda87527645b5bec8f4f765bb43d11b94ecaf55770fb7dda274d7f01da5fc7ed23ab7f43c89d8ffaaed3baf9f43ece6cc369dd3cfbe76472de50da774f319e48da9756f27755b3f6c2d9ef473e5d887ab7b19da26c8b6ebb41ed2e22f9efccfa8988bf5bb48e9d75fbb85b55fa26cd767fa37691d93d4b923a45fa7f98fee7b83a9fe45d7fca5a9767bb52ecbe96f98fe6bb4bf93c7bbadd90ecd3b49f42c918d767f9f7717b (by decide +kernel))))
    (s 54 (k 8 12 0x46ea0f50fa5bf41c9db20e9a7df31a74a768db60dca7623aff8fb6699275374d3e85b58dbd755b16fe0baadda4dc474734e7dfb693d3deade8dda9f56ff2db94d966d1fa5bd47c838a76ebd53fbd6cd3691b41eab632ebd641ebeec8b65bd34eaaf6536f5b8fcb7d3fc8391f2b692da474d7e839273eeca769dd46c9191f21f61faf5f21dab6d876abd49c7fd49fa4643eab6c7b693d93dca750fe87d49da96cfb679b89ec3e3fc69d2dcf5d35d916e5bae1f49eadfd236fbb87ea1e47cad9f7ab7b61d96f4ebe6bf5bea3e3fc61b8bfc5f4c7e8fd55da4e3edadf48fe93d49e9ae5bdc5755765fb7ddc4f51f24f6dfeadbabe99e35faded8775bb58ebef4d3b2df7ae9e6d1f6abb33ebefd2776fd56fb0ee4f689b (by decide +kernel))
    (s 49 (s 68 (k 8 12 0x95ed076bbf35a376f5d60f97656c85d1fd1f9d7f75d7afdce1fd1bb29d91f4b34175d7afdb9cdbe630dc5ee07a61d9afa97d1b715d3cf976e27a43f3ce9fee672b6d87647da6ecde2fdd5f627b178f7687d95ddd6e73af9ac3f2dd7cd79ba0dd2767bf35a23e7bdbacb7d3cdb0694dd2765b6e1b42eadfeb7e8d8d3665d7efab648d8c7607e69927296df7685d3cc5bd88fcd623f99ed1bb17f58e996cff717d47d9e74b721658ed27e2bf29a47771d42e96f463306e93711b49c85d55cc19efb49f8adca69addd6ccfb6dd2dc85b91ea4e3cda374b3e61f65ebd63cdab6defa8ff55da3766ba5bb7acc1ba0dbd7527456baecd7df3186d4b67db (by decide +kernel))
    (s 60 (k 6 10 0x94ec8632fa1632ea167edb762ecafd48fa163fea36cd7723d52f9fe75ebd7d4be87b91ec87d0b6ddd29eb774836f9b91ea4e57f966d1b6afd48d9f6e93af9a3fe67d1be9fecb36ffd21ec86d2367dd8ff90e61e9fed0f6adb (by decide +kernel))
    (k 8 13 0x49e9d642eab650db0646ea1657ec57683725f46e97ecfb691b43ec5f6432c7d0fe7db1ee9efd1b6858f7a7dd46ccfb32ea3675dd3f4b71f7d1b1966eda46cc3aa7d3fda9f6dfa59b3dda37debaa1f42d9cf4d7a7bb48d926e73711d49c7591fa8dd2cd9ef4ff237c936a1b60c75d24f9cf51ba7bb3dec6fe2faafb3ed966d23729b57ea47dfbf35d30fb0e7dea9ed1b685d7ae9674cb691b50e936debb49f42f9f6cc3a85da4f96670da469aeb06d1b75bb47e9f622c75d46e9f6d0b58ed5fa85d47dcdecb7b3df3efa863eeb07e6be5991b641b42e9f7d5728646cf5b21e90f5236b1927a31b50ea462cdca7563f3df43ea1648d2db9ad996c7b665d3dd17d46fb07cfb6a5b34dabf51baad8cb37751be61b42ca1b43ebf7d43ea1dbbf8b7e6b236d836f9b (by decide +kernel))))
    (s 60 (k 7 11 0x46ea0e75e96e43fab6d57b1f95f216a0ed27e533d6d13af5f48c45b8bdd175c34e7df3237637acb90f733ba2eb867cd25b30dca7513ead8a7b3dd94fa26dc367bd49c3791ba6bb7fea4eb8da3755b3e6c83693d48dbeeccbb29d44d8ff50b1aed0faabb3de99fd0f40f4f7af5b3fdab6d8765fd55f9ff51b6f7d65fc876b370fd56eb06a0d976c67a5bf65ec8633d9fe7fda1ed57b0ff3fcaf92767db (by decide +kernel))
    (s 148 (k 6 8 0xf5d8dea4e58db0f46f237ccb286cf7a65943e8dd2ed2d8f7af5d8bdaaf4fb71bb44d926deba69f35e9f643cabf35eaded1369db39eadfd3b2df507e8db4ee9cfcfb24ee23a93a2bea7d75da1ee43aa1f46d25d8deabe2fd9f6cf7691b (by decide +kernel))
    (k 8 13 0x9dd60fa17543ea1d8aea1fd3b6c1ba4da875f36a1d46fb0753b685a7365bd30e99655e96ed13e89d42d9aee37a8df5bf9af557683b67eb0e25f9fed23a67d24fa26d1be49d42c75b4ee94fd57b15f88d59fa7dc9f6b34f6d3ba7d913669bc0d8decd7a7bd46fa1653d9d754fe7d94fa7da7362fb3dea1642e9efcfb5174ebe67a9362fbb5da0f4fb3d6e73ab195b64db9cedb7d0fa7df58f9ef51b49762beeb8a7749f70ec169cda46e7b739d92fd2643eac6dd7a7b8e7b23d3ddd26d236adb49ea174f775fd91fc5e3dfac75276afb2de9efccf721d96d1195ba5bf55d49b43dcaee8bb11fa4faaf4ff21e4eec16e37b3df7bed16e2376bb88ec0ed87b11f2debfed1bb11f96cb7b49c67b44dc4eca3a87fa2ecafdf3e69d7ad39b50d99750fa9395f2dea4d9975d7e87d6edce6d23741d3ee9efd0f446e93eebd8dd17f8bec467ddaded136fdb (by decide +kernel)))))))
    (s 124 (s 59 (k 8 13 0xc3d7dca5f34fb27d831d7587b47d4efbeecd36a1b7dea77d4b2b7613687d56fa767fec8fe2bea5b3eda976132b7653aa5b3ed8c6d27a7fb3cd8474f3e87d4dc79f3ed9e7543687d52f9e7d5b6ebd47fb27d1fa37943669f30c61d1bc11f3ec87d3fd09b8bec0f69371994b679b4edc96cfbaf3f8ffc7f5e7f038f7f3bb49ed5f64f3ced57693d97fcd763f717d87da27557a89f94d9e691dbaed13a85a93a79da6da27d0b1b6d27a7f8b7b5bb44f9f6d27b5fd97cc197f51ed3b6fbb2fdc675f7277607f25b52fbef5436ffd8cfb0fe57b09b97ec47e4fb0fb7dda26dbb687d3cfcaf613f0ff95ebded57e89b65da8753b2774c3703d52ebaee2f6ddd44fa1f4f7276e13657d3fc57d87e9fec7f7479f7683b (by decide +kernel))
    (s 54 (k 8 14 0x49eaafd3be69d52f9976fbaf7a576a7f46da0f607e93a57a8ff34da76d93703d5fe9a6cd3a7dd2cc5bb49db8764be93f47e986e4ba7df47ea6e3ef96ed071a6d4b649d34d79d8fec9751ff03bb0dc6630da36d83683d35ec66d57e93d3efb0f4a723fdfba93d92d9f6cd36bfb3fea6fca7a9bd43e8a7c87e2f8b767db8fdc97507a7f937703b35e8ef50f1f6d276a5b52e9f7d37a8fa0767dd43fb2ed5b68fd4dc8db3cdc2759318fe2f27761313ecbfe4fd87d17d8fdcaf5f7ac9f88c4fb19da1ed87b178f3e93d2dc87a1372bd7bda3ec8ba45daddc4f64f717f4deb0edbba2d90ba939c368dd41c67f4ec69b7dd98f6071e764f709b5bdbef62f45f63f74dd9ac5f8bfafbf5bd9d681dc4f62b1e7df717f627b29f6ed97f5bb1aee13693b5fdc4f62f4a68cc7dd8bc5bd49fdb7cd7f1fd49fd56e13705b3eec56d5b689b (by decide +kernel))
    (s 68 (k 7 12 0x2eeb0f6072ffcfb763d46ec26e2ba7df7bdc4ed973ef5f7b33b81c67f7bd45d84db76defb09a13af791bb11b1fdb2e7dea4ee6ff09d2ed5dd6ed916dbbabff3ae99ecb7649ba0e9f7d1ff37d84faded0b6fdd2ef9f633ea1e56dc2755be8d8b7a878ff24f57f67db52ebf7d5b19f50f1f6c536ebd2dc67f43c87d25d816e2767dd3ded3664c3fb50c858bf709d56fb2ed7fab79bb679b (by decide +kernel))
    (k 8 12 0x16f66f2bfd5fb09d87da4edff297663af7f20f8f7d4fe53d57f9ff47fa7bb8aebdfccf0f6d4f659b20e8ffd1fe6b8c368db64d9ff65fb25f57d9f7d0f2ff4fbe9bb81ec7f4ff3fe65fa1ed5b653d8becefd27a37b1ff8c747b416cfb661d49c6b9576afd84fc274a766bd3fc7db56da36cf3717d92faff627669d14e9e6edb717d3cea4fc8fe5d8fb6fdb4de94f51fa61bc4dc163fe9aed1faffa0b1ae49d1182f669d29c69d3cc7db2fda36d83641d90c8ff3af9a751b675d53fa37d5f67bd95ca7f46fbded4fa758bb14f51b6c1b3aea1e92ecf7c83a7fd3dd3bb1bc3fb82ca7d7bfc9762f2bee6368db30d97755b21fd271e6dc3b3190b6a1b (by decide +kernel)))))
    (s 59 (k 8 13 0x14dd80fc67603296de7effd8fec8edbbe7bb88ecefebf2fe94ec3ed6ff11d2fec0694dcefe1fe93b7ddd2763340658fcb74afeb1f7fd91746f47fe53f23f8fecae7fd9eecd7a8ff5fd2bd7fd9ef5d747ed27685d36d2dfa4ec064edadee136c9d4ed1ff35ec7e91fa4ee9fb23f22fa9753be61b47ea4e58fa4f52371fdbbd9f6de765bd58fb77cf3a57faeeab6e476c9d3eed27cf36a5b47ea4e60dbfee13b5dd82c53b41e986d6f725b91eac7e4bb1fa47f23d9dda96cd7a8397f297d63187563e57b79da3f50b24644cc1963e8fd44cadd48da96cc76fbd27e99675d9ffe3f2deccbb23f41caffa3ebfeccfa89d2fdc8f55f75bf9ced6e4eec8ee97747d57ed2edd771fb3ddc5ecb7addf44fc8f5132dee33a5ff44fa3f4f724e91dab6defa91f28e9ffdffa91b49c79b88ec666efa26d4b6c3b (by decide +kernel))
    (s 97 (k 6 9 0x3cea4fd93a75f49c91b2feb76a6eca74eb727d96fc2649dc4ed1369bd31e99e96ec6e89dc4f637efb8bf689b5bdbff4bfe5fd49da27d97a93d2fdc274ebe8fb91dab6cbfb018f72462fec9762f717d3ffa6ecf36a5b (by decide +kernel))
    (k 8 14 0x24f56f43fd6fb1797f68dd58cc9d46cc9d58f95ed7f3fee4fabf92771fd4dfaded07b0ffa3cadd5bd0ff49dbeed1fa69f4efa9641ea4e58dd2754bf23d84dcef6ff6fff3cda4f56f246e4b6b1d2bfa3f54babfb58ccfb58eac747b679d52dafe31da274b7b3bf7dc83b4dcb7b8bd94ed1fab194ba79b48cadd48d4bd49fbaf56f689b49ea27d27ab1b35da474a3709b44eadfd6fa7f97f24edf7683d34e9ee41fa46d1f33f507ab1b2fe9a75076b7b44dc5ec8b691d56f9ff4d768dd60fafe60eaded07641d84fb3fc83a69b46fb07d1f65fd39c8396fe89b30dbcf677a69b33f9e74cfa7f8f3a67f31da6ed9fa69f60fa3ed4b709d7feb06e13ab1f3cf9fee57b47f5fc898f323ed276b1d34c9bf2dea46cf767db (by decide +kernel)))))))))
    (s 87 (s 129 (s 132 (k 7 10 0x193ab18f327f4cb6c9d58c9ff3cea3645d9eed1ba95f64c8bd4dc7bd56da376dbf23d95da56cf3695d4aecb6d63745b46eab646ecaf53bf05b3bda3766fa93f89da2ed63a7791bab189f723d38ea37d2772bb4adbaedebaf7d5fd35b31e9bf5ef1eed3ba83b22d9bf5ef2fe2cdd774fbf13997e5fd2cc718d724ee6ba5993769fbaceb3f6bbf5dd56d9df4cbaadb96d916e2fabfd94da3765bf59b1aed7742b68df3cd966cd7abfa6b68bbaee9f7dbba6b9bba9bb4fdc1f53b2ded2b691b (by decide +kernel))
    (s 146 (s 72 (k 8 14 0xe3a8bd9ac6fd45d4db6edbdf51b653d49ea6e37da76d03b1bf79fcff66b5af5034d6a7da7e8bdc875bbf11b58ebde31fac75cf6b1d9fdc8ecb36f3d82ca5d8bd9174efea5d4ada774dfe81b91d9e6e93e7ddb8f957563723d9efab69bea36d03735d4ee9bfd1b206d07acff3eeb76d63659b82ec7f62f6b1d37ea06e47679b2ced2652ecde6edc8f45ff3791b6cbd4ed9a6e73651d9efd7749febf88b69592bb5dd37fac6cb3693d3cdd7769716762770591b645d91ed2e35d138b36adb22ea5634f9df4f3e95a27166d3b729ba4ed274dfe6193f2ff6431ded3b68d8f3a81d3dfac6e2fb21b3ed9174efe77d4eda3694da7751b3af66bb07b58ec1691d9f6e3f6c9b (by decide +kernel))
    (s 149 (k 6 9 0x14bd94eb9ed9f4ee9fedb766f4a6e0bf23b60ea9649fc1f4f3a8fb45d9af6c7f07d4afdb6d27f23b49eca7673e8bb67dc3ee87b3bf52d21b67ebe7e6fb3dd73dceee97af7a7b48eeabb23a0fecfdaefa2f6dba71b4adc3ee53745b (by decide +kernel))
    (k 8 11 0x103b37a733e7ed322f61f679d5bfa0675da874bbead92ba2dba2dc1f627ef7917ea5b65e9f7697aa5b45dbe764726ee97a8bf91eb2ee47a9bb1bdbcf59722fe47a9bb9fea97d9f22fe47a9bb1bde0ed3bb17f3eca586fa8bf4dd83b90d9577032576bbe7db67e9ae41fa96dcfb3dd94d6fb67d23d94d45f8fddb6d17b23d4dde0edd764fb3cec4f527707d7bfa96d03aa1b58cf7d52fa975436f9f52e957cc3237483ea58f3681b1bda874c3aa1f47d98fce3a9fb30e9c75e7e9dd4dd9bed03653d50fa3e2eca5d3cda2ecff71fd40fa2f68ba9d903679f9edd4753bb6d8fb48ee0b717d73d13b75dac7503a2d943f1fd88cadba2d987527a619636c9d4ed9f6df3ac9917b17f3cda96e4367bb (by decide +kernel))))
    (s 139 (k 8 14 0x149d48fc163bf91766fa3bba4ecde35dce7627681b9cea07647eb1b79dc67673b35d7ada3f59fa7bb8cda06d2b4174f7e77baaea97cfff39f8dfa7763371f9e7683b41ea0f53f643d90ebae90ec07d23663badec8fe4f695d82c8db83ec46cfb743d79cf9d9aec1ecd76f3d83c958a3a4dd80c7bb40d9fed5ba9da5bb45d25dd4ed63b05a6bb07f5bd21b3bdc1751b71fb37da6ecb3b2df3deca7e5b516e1f4a7523f01f48ec1ed2b6f5da4fb7680cddd3cfab63ce97650db774f3ea195b666ccb749d7afb77603783b42ea87debaa1f2eda974f367bb3ceca67afa9759f1f66ed01b83c91b90d9af4ff207d7f70594baa5d40dca757f247c37727dadec86e97b29b2eda3764f52f6536adda6ed168cdd1ee736a5d5bfc6755b1eee0f27ee2768bb (by decide +kernel))
    (k 8 11 0x273ab1a0b247cf7f1fd90d21d91ec7ed03b19b41dbaee37b11abfacfa0b47f6433e6d3f695d37fa0e79da3f4f3517623721a43af9a6b723b65dc17633b1b9fbb1ba4373bb40ecd7e3747f6336f3b40e9efe0f39ee7bb21d80dc4764356ede7a79a3f723b4ddc1f697b01b9bce7d94eb3ee5776bd9efc17e5b53766fb3df3de9c646d9bee53713b56ea9689ea3f677783b40e9e652f9e755b67bb4aea7f5cf33e94dcee95db775c3f35a57a7d96faadb94d9f760b691b90dca7653a65b3dd8da0bb35d3fd29bc6c91b3dea963efca755b6dda43721d79ea6e94dbf6e376a1d8cfc67677b21ba5dc9f643b4ba5766fb8cea0edfbb2bf47ec9e87da9751f14f6571eee0f486d7fa7bd52d21b8cdb9ed23b47d52eab635d98f59f287cbb721b67eb263dec86e37416d3f727da5d19d41fd2e8ddbcee9f68bb (by decide +kernel)))))
    (s 121 (s 139 (k 8 13 0x247b13f3beafed1fb25f83d018ffa8ff48cbfba2ec1f51bf25ba4ecc68cc5db80ece6e276b190371bd91fd17697a6ffa9dc9e89da7ecf3b1f93f51f4f3e5bf75c79d7eda56d57681d64ea7e64e9bfec7f1ff53c81b97dc8f5032c6e6bb238b7a81b53d67d4ec6fb4ada6ee33b13f58d1bd4dcfdd22f9ded2b691d97ebf6d0372fd97ec4e9fdd9768ff47d3fdd2edf3683b83e94fe5715e48cadda7d19a9fb4dd9cdc06e0f1fecafb01d64f9e6e5f76fd53ca5d48fca6e73b47b2be9fe30ea362bfc674ff739b3cd95f68bea5d3fd9bf7073f74af6a5d3fdd1ecbb713b37ec1f66b72bd83ca5b8dec06e97b2ba53aabf83dd1ed2b68bb (by decide +kernel))
    (s 124 (s 132 (k 6 11 0x20fb47d7bfcaee27ac9b7bed0760b72bfa3ed17ce3f07a276c1b89ea7e3cea9e45fd1ee635f6e5fb318e3b25a0f76dd98d25a2775db46fb2766bb2bfabd9e752b3aed3fa7fb4eda4f5c31c7e57b15f75ec96cf36adb (by decide +kernel))
    (s 146 (k 8 11 0x13ba81faeea87cc3a8df4ec81b34dcff677f1594b747d9cc93db6d3fb9cea376575b767b73fb89da2f68ff13f9eecbeb1fa07697679b8adbaed37b5fd4dfc9ecf7b3ff91dd0768fa6f917e9f8f774bf83d9ef4dfea594ba63a831e6e4faaddaed9564ec81b89dc9f697f3bda5d4bd93da0764ff69b7bdafe37ea969eed77dd722fcf369fd45c81b89dc56cff6f7d1ae9063ec79b3cea074f34eee0f679d9ee8c624f9f7cf3a41b40dc4ed03a8df5fd49d3efa07e7b681d9dc8df9ed07b4adca7657b3bb3ce9e74fb715b49e9ee9dfc1ed4b745b (by decide +kernel))
    (k 7 12 0x1ff663a81a6bf23b3fec16d3fb15b56ea7fc83a95b40fc4edfbb29a3fefdd9ffa7e3cebafe4fafdb95dc56d57a7ba8b1fe83da0f63367fda2e9fe91dcd7cffb05b3febae8ada77503e9fd56ebafdfb206f07693d4fd47d2dfa4fd03631b49ea4f4f367fb89dd06cfb66fd75fbf697ed37cf3f19ba5ed1fe0fb3fa63715d97dc9f45fe7dd46fa5695dc9f4b7f31d3fdc1ecffaadba0dc4ed1766fd95ec8ee4fb2bf31e9fee3f705f31ea37cc3a63f40db2fe57a638f7747d97c8dd19fd7ed0722ee276a7b (by decide +kernel))))
    (k 7 11 0x45ea9764bf39d7edc4ee83b59f92ecffe53707b67ebf7517f29b92e96fce349753b669bacea4649e9f6cf3705ba9e9deaefcc7693127d83ec1db6da36d3b1d76aff23f92ed6ee4bb4fd91dd1ee5b709b8aebf691ec97dfb44fdefb25d67dc16e73693d92fcffe9fa91d92dc16e37afdb94dc6696ea3746fe71fa2dd2752b237d83eb18b7671d38e9f6d1b27648dc26cb3b01f4dea47e13695f95e8ffd3bb31b84fbdee6b69fb (by decide +kernel))))
    (s 117 (s 124 (k 8 12 0x2df467b37b35ea6fcdf75bd67cabb8bfc3e55ec3fcfba9bfc1fce6a0ecbfcbb59768b76bd97d79ba7dc5ed57b1ff55ec8760b1df67367bb8bddced0773dd98d19a5fb2fda0d39b95dc3fcf3a95a3f693b3cea3645fadfe8fa8dd8bd9eecb3a8dd40da4ee2fb39d97fa4ee5768dd94fc66cf3a7bd40da5642e9bf4f768bb9bed27e3f4bed17b4bd92dadee83b2fd92daaee7b713b31ec174f31decf3a9bb82ec4eaedaaf63fb17bbedd1f68beefd31f9e7e2b681d3bd13d46dd76e0bb13d52da56b6d9f6e57a7bd8cd17d4dda06cd7a79a8fb25f82d9dee6bb2bd92da56d3b731d3dea4ea3dc7f693b2bb8bfa9e3ed15b4ee9efd2744f63f715a4b6adb2becbe89e9f7e8369dda5e9e76775eecfb76dacbb2fa7f52f67f47ee2773bd8adc96cafb05f40fa9ee7b723b (by decide +kernel))
    (s 74 (k 7 10 0x14fa41a7be77a53f0ff94eaaf62767dd53d23b82da6f66fa9bf27da6f523705d4dfc8ee8fb29f89da4765ff1ba13a9bb41dc5ed43a9194f417503a81d48dbf6e73641d48ebf6d23b07b2cdbf77331f764b4e764745ed23679b90d9bf627ecfd40ec8e3ef9674eba79b37da6ed1bb17d52da2ecc7729d87fc1653f9e74fbe69a47b39fabfc3ee0f496e73b2ff3ceca7e5f23e91dc26d2772bb (by decide +kernel))
    (k 8 13 0x257b39f91fce763f44ecdfb15d37ca7a4769bb64ea37673705f8cec3ee5fb19a274e7dfb683b40ed4647ed8fd07737d35e9becbf33f4d720ee5f709db2ed1ee0fa6fda3dc27653753b94ec2683e966d03236e27719d8bfca760b6cfdadcb7ab7b2fb87dca754bb29faddc1ed57b07a1f4a7653b05b31dd0ed1fae7d55d05a37679d52fc3ed076b7d48e9f7d5b4bee4ba79f83da4ee83b07f94fc1f62f713b90da2ed57b25f64fce68bd4fd4ee9f7d174f6d57f3dd3ef9f754f166d1724ee5370ff8de9df62745edfb691d21d15d8bda4751b24f56367dba4ec8fd57b23f3edc8f50745ecef717d95d61f48e90ed17633d3dfcf753bb3df8bcc9b49ec5e34d90ed27a7df58da06e0b6efb (by decide +kernel))))
    (s 85 (s 137 (k 7 11 0x93d30ea4f4fb68db41e96f4c3e8db8bca1b2cea37d1bab193bb6bb92da3f51b23f563f25b8bc8dd49c59b95dbbecb3b1f9f3e6fa2f377657f23f83cb1b90ebe637ebe652d2bb37ea97d7f67dd37d21f8bd41f1ae9cfe57707b3cda56d07a7bd42fac6df3af9d30da37e0fa85d7edc868bda86d3f6f7d95d07f3eebe761f68db37ea96cf3e61d92d07d8bd9e74a7f2bfa3ec5fe33657b88ebded4368bb (by decide +kernel))
    (s 145 (k 8 12 0x1e74d715f67bb05a3f679f35d0fb3ced07d37b25b7bd9f75431c7613e61d50dbdfe13b259eff09d82d9c7cf368db31dc974f3f09f97eddf68f16fd1f709f95dc863cec863cec5e3cecf7e43741b38ed67e4b4975f3f45d58c73da2f9e6e136f7b2dea7690d4bb95dc1ecefb07d8fed3ee4355ed63b1fd92d3d8f3741b92ec1667eac6aed98760ba79b50c8db82e9e764b69db3cec969edcaee1f695b95ed1692fcaf6aff15d84d45bb5dd5f64316eabe96eb5d98fcfbb1b9f3b21a4f729b83da7edf3b11a8bf35d87dd1753bb3da1f661ba2ea3f50751fe43717b4eea17643e8fd87d98f4d323fd2716ed63677d2cca5d95fa56e4bb0ff2cec56e8b651d4efd3fd07b41b90d9e6cfb6efb (by decide +kernel))
    (k 7 12 0x1f763faf7f87c83b7bec7f62bb0fa5f695d90ebdee23aefba9d9cee57739d93ec7e8ac7df77dd0ed1ba77f87ea9690fa2ed0ba7dd4ad91f5efe49f45dc87d2ba8ba1f717d45cfdb8bec2634c79937257e1fb178aff3fd87fb3ed17743b31da376c7a9fb87ec27cf3a7db4ad9774f7edd8f3a95b90fa2ece76efd7eca5d87d9ef68349635ec5ed4baf7f45dc86d0771bb (by decide +kernel))))
    (k 8 14 0x5dd7ed07d3dda4756f713d87d23d83fce764743ecc7ecfb40e9e74df725d89ec1e45dadee43695b67ec3f507f3bba3e9f7643695dabd9e7697681d3cc95f50c6ff87dc8ecc7a8df47ec7f4c3e8df53da87d031eee47f25d45ec1ed2beb7b89dbe6e87b1ff8dc8ba8fa77f41e94ee0bb4bf3ddc9f62bb05a9767db91dbbed17a6f867b53dabfc6e31dc27643b63f37dc875634d7643246cfb729b91dc6f507f4bd8dd29f94ed06e2bb29fb5ed8ee37496e476efb92ea37cf7a7f92bb23b2dfc97d43685da0fab74fb496d03729d94ec1fdf3506df3b25b90dcef487f6ff92e96fd1722f4a7747b95dc4ed3f6cbf (by decide +kernel))))))
    (s 96 (s 77 (s 129 (k 8 12 0x73d39ea4ecd3a8bf4efbef517216d07a89b2eea768be9b6d03717d8ffa0751ba6db92dc16e2fa298dba818a7681d8ff9bedc3b33f45d9e6cdfafbf45d59f4eecf670da77667b2df28d8df4dbe8b91b709b4adadecdfa59d3eda57df7a6f92be4dd2ec81ba8ebff4b7f25b3ed9cee33addf2ec81f3cd9f757fe6f8fba6faaf6b7d37fbaed3fb09913a818a7681d5bf9bee33b3bd9ad9e75fff25b3ed96ed13b09f40ea27653669d70c79b37d99f4fb737b36dac6cfba95d75d9a74afb37d20fc7ee2f6bfd37e8ae9bdc96c9f6bfd1cfbe625ebee29e9f7d636f78d365bb34ea0e2dea06def276d07b25907a55b35c6df3bc7dd24fa56ccf667d36fc97503653f31ebff47ba63b33dbff4ef67db92ea4f4ab1b6d0324f4d7497d2b66fb3cda575176a5b (by decide +kernel))
    (k 8 10 0x22f54be6dd42fa9ed0ba739173df54fb1bb45c95b95dbdf6674575176a5f49ebf764ff33a3f6a7b7cdac74ffea7d97fa2ee2f723d53e9ced172c7613f118b7a73f52ca7a37695b52ea064fea9f4ff733b9debce45fc8f6771fee4f6f9b4aea97d0348f4fff27b9cea9759fea79fb6a7d4afafe96ec467ad39dbddac6cff71bb8bdbeee0bb1fd58dc1f54b71bd5bd05a4bafda5fafdf8cfbd6e3f206cefb2bd42ea9ee5b725d8fda56e2f709d8cca7d7eea96cf3aa5f42d17b53ec26e93655d8cfc675fbea5f8bda86e53b25a2fe95d53dc7edf36ebb (by decide +kernel)))
    (s 117 (k 8 12 0x3bea5681fc274dfe93a27a5dd1cdd0646ec4f473f03b49d9df5f3f29d92ec976af705b81d9ced0bb13f82ec8fe273e6d2ba8fd46fc4ee07723d82fc4e8bd9eed3b6fbd87ec667dfbe6cc7af9d92d9cedf3b03d89ebe6e4b705d89d17b3dda86d2ba63d97d997487f13b8deac762f747d89d9eed4b6b7b87e9074b371fd3dfc8fe47add8df24ee136b7d94fcb767bf0f943b05b91dbbecb3b13f40c67d95fa56cb3b19d47fa7640da0eef7b39a27f09d82da2ee2f713d39c95f4ae9efd0f22ee9ba7dd8cfcf6d0b70fd3efcf7d17b13f43d19b4aed2637fbf754372bb49dc3f67be95a7fb3df89dc7edf36a7b (by decide +kernel))
    (s 121 (k 7 11 0x4aec0fd07a93a33b03f3efc5e41fc0f5276a5b50cbfb96ec27e5bafb9274aecffa7bf8bdac7d07a7bd8bdbde41ec5fd27af9b3fdbe765f45765344ed176a5b4fd9ef507b1bb84ea2ed0ba938e7e65d50c8bb8fec6e7bc7bf45c95b95dc7f657e7bf8cea2fe6771fd37e9cee57e93943a8bb93dbe6d2bab1963b1bb3ffa0e99ea1fd2b22ee2f6a7b (by decide +kernel))
    (s 125 (k 8 12 0x7eec5fdf3b0fd81dccf653afda6740ee271a6cd7a9594b6b7ba2ebd681ea27d6f6a593f665d89ea1632f9aed2b29ed2bb13d4ac5bd3bc79b45da97e07a67f7ce9e6d2b286cffa95d7be96fcdb67fa23b298e76b1b7be9b7cd7a8bb24e9fed4b69fb7cec4750b22e32dbd653da0ed6faa5d53c9fd5bfa9e99da2eceba73a8fabff94eadecff727b9eed97e7ba63d5bda86d4b4f754f70fb53ea9f4cfe95b87f97768be6994b29e45dcaee53b2bd4ada2f4f7b3bd42d9ce58da7ee7baa5a77b2bf94d9cf5175e7e236bfb94e9c7d3fa8bb33d29d5ffa77d432c6b6dc6753ba67babdcdf4b7e9ff3ddadee07693b (by decide +kernel))
    (k 7 11 0xb7abfd52da7f53fb11d5fdd7747772bb35c6fb7ceaff4d36a5f34eac6e0bab7f5fea7e52da76d6fa79b2deadfccf67dd39dc96d3ba7bf9aea27cfb54f667f2db58dc26e0ba93f34eaffcdbe81d89c69f87dca74d3f339fb685d46cfda672375fb2ff667673b4fdaded07a8fd89dc1f52b6b7f2eeccfe67b19f7eda7ed4b68bb (by decide +kernel))))))
    (s 78 (s 86 (s 79 (k 7 11 0x4a7643b81b45e8e6c835774734b7e1367fdb0ec87e9bb05b36d9f6d0fa7d8a366dd2cec56d17e61b84ec0f66348682cf9b38d9c7517e45d2ec8bf36d9775dfb69b2eeccedf7af3a0baefb8febe6def6cbd35ec26abd9af59722e99dc0ecb7645d7ce976cb7e71d37d9fed13703d90f9f7e631ff4b3a8bb23d9ef5ef1ce28d9b7527e73f2cea2ed7f6e7d3bc6fb2fea2636ecf7633731d9eec66d136e1b64ea2620d9676333d6cb7681b (by decide +kernel))
    (s 119 (k 7 12 0xc9d75e9cfe4bb179d7e7bb2dec4f5f7693b2aea0750fe5bb44ec0fcdf68bb5bda1f4aba93d3eda1f4b767bd43c79b21dc0f5eb24e37d9cf67bafb8b7687f36eb27d2324ecb3693d92ec5643da06d27a81a07a9399367bd27f9761aea1ecb772fd43eca6e5bb27f95d4dd81dc16cdf68bb61da9e36e9bfc6faebf29f9ce3bd96f4f3e6fa43a73b39e9dee5ba519efb138f3657d44d9b6d0f6fbd49da4f4fbf2dd30da8694e9bf5f3671b2de93fcbb226d176abb (by decide +kernel))
    (s 129 (k 8 12 0x1e74ffe8f8ffab78f3e9bf37d9c74ff1bf4ffa79b4dd96f613ec3d93f9e6d1f67bb3ee9c635ebee5fc6f923693b29eb2fd373274df705d5bfa6e3dd9775372fe49d9dece3a898b7a5d987e4fd38cc996f67bb44e9c670d29f79d4dd84ebe6e0b6c3f2eea4757f729f7cec5ed13b05b5bd9bee0ba71f2ef9ae2eeaded23b29f7cec16d7f693b45d94f4e730e3febafe4bb13f90cc3b3dd9ff633f3dd7cdbce90ec5ecfba91a2febfb5bc8bb89ec168ceb0ecb7af9f5fda4edffb25d8fd9de7dec963ceb0ed171fee0fb55f27f9ae92ebd63cd9bed37681b (by decide +kernel))
    (k 8 11 0x25fb07d9cec16d23b0ff49e917d23f07b94d966e1fa7dd98d05b64dbef6673af543a53b89dbd754330ed23ac9d97dc4e79dbcf517e53d79c9bb90ea2f61f719d7adb0ed03717b37edb769330fcdff21d61f9eece368bd61e99fce3066d0fb33d2ed3db61fa6e70da06cf3a87f3cea2655fa6e2ddcc75efe7f9d726fd0371fb39ed2690c6df50c5dd98fc175c3705d55c6db38db0f517ac383370fd1cc5bf70da1f517abfb3eda06d27671d49d0ff7bd3bdabc8bd36d9fe79dc574ffb27f92daff4e36fbb50ec5f693689d50c45b45d25d44ea1ecf32aecf3a4df4ddbaecef6f9b (by decide +kernel)))))
    (s 83 (s 64 (k 7 14 0x7bd50fc175d7e7bf4dc6fb87ec4e61fc8f693417dd76efb45ec8f5d76f3d45ecaed374e6e2f6efd45ebaf60be73f65ea2edefa6b83b72bb65ec175d7653b35e9be90fbaf62f69bba4dc1761f33fe73659b3decafd0fb31d91d05b28d21b79eb9ed97a9ba3f6c9b97ebcf517e55d3fda7ed0bb2f9fbaebf90dbaf543ee7a27717b8cd9ef4e7a7f937653d43fbaedc3a7bd21ec4fd8766ff46c69b42d97f633a73b37ebef4cf645b38c87d95fccf5e76eba63687d7deb0edd7af78f7637d45d9a6d436f9b (by decide +kernel))
    (k 8 12 0x113d2dfbdf613b33b55ecafe1f695b3febe75ef6cbd34e906d2b72dd65ccbd29dbd645d9c6e47a7b92becbd29fa3f4e7f2bb36daaf647a95f4fccbb3eeaafd9726e8fdcaf5e726e73d966e5ba6df77faaf63f3dfd3f721d65fb9e45d986e57aab9dff17d96fb9e45dc5f483f25d20f96fcf7f2bb4dc95b34db26ce3acbf2debee34e96675dbbee2fa8dfb5e96ee27b2199769bd73dc274d33d6d1768bd65d3df47e9cfd0fecbf95da6e4ada46d57a87d61fa1f55772bb34e9efd57a4fb3febafcd3a8d89f67bd43d92ed57af7f39e9a630e96625da1ee6b68bb7ee9efcd3f0fd90d3db34e9cfd0fa69f0eebe6d57731d26fc8f62fa2ff25dbaec5fa418b7669f3ddcaed2b6a1b (by decide +kernel)))
    (s 85 (s 69 (k 8 12 0x87ec1750f1f6e27af9f8dec4ea4fcaed2b70fd89ec2661ebbfcd373bd7cd96eccfa77843e6db38dcd76431c7cbba61a43f19b90eccfcab41f653aebb7ad966cb7afda1f1df4bb44f4f76efba7eca7e9fa5da336ddd27fcae3dd39b8bd9a6e0fb13a87b0fdb6d9374d3e4f8f7733d75d49b37da1f52b21f4d3e53b4aeafe38da4ee33b15987b3bf87dcd6df36a1b7ce9f7cef3af4eff2db3eea4fe2ba6df79c5dd75d9decb3713d87cbf8f7b2bb42ecaf673e87d7bdceecfb6f3d7bc7bd95d9decd36c9b77ea7e3deb26e27ab7b4febdece3a69a27b27f7bc6fb5fdbd75cf43fe57b13f7ccfdb29ec4fde716ec9f671d9acc3d41c83dadfd2697dd2760b6fdd89dc5ee27a53f41d67f77d976de7a5b8bba85b89eb9f61f6e1b42ecb684d977487a71b95f96f4871eee2fa5dd95dbf7de7a5bb27d9a6d2b689b (by decide +kernel))
    (s 79 (k 5 8 0xbfb09f7cc85d64dcff6273e7df3a51f90c7792ba5bb64dc2767ff67d9dd09d99cf9b89d96fd136f7b (by decide +kernel))
    (s 74 (k 8 13 0x84ec1e2dec17e3f6f3f35ebeed7fb13b92ebbee67b1ff83fbcf613705d9ed47a6744ee57707d83ec8ee67b25a27721b9fe987c7fefbd27d9b765ff1f8ef671d64c5d97f6fbd77dcff6571ee3efc86e13aa1d2ed9cf6134d6d93a7df90dbcf50745eccf71bb89ea0ea0ecae49da8767bb2bf8fdc8fe271f7657a6db95ec8ed2765bb98ea2692ec8ed27b13d82ec8eeaf707d91fc7edf3645da0f9f7e4375bd7debe7cdb24ee53a6dd97db2ee0fae7b8dec274fb48ee3f72bb39dc3ecbbb31d3ec79d3bda267cdcc764bf09d3bfbe6e13b6db11dbcf62742763facf9df116e2fb098df781b8bec5f61362fb34e9f6cf76ebb37ec8f49f66dd92e96ecdbaa1d99ec7ecb76f9b79dccf513f33d7cfb86e134874cf683b92ec8f61f70fd77dcc760b47fe4bb13b34e9e754321637dc8edf36c9d3efc86ce76f7b (by decide +kernel))
    (k 8 12 0x1e7afbaafb69d91dc867bd9574d759639f96f4bfa7df39dc8ee1f725d43c7dd84c27f82c79b75d9ef50fa799d7f23d9dd9dee1fb25d2df9ce92eccedef63fd3cfbaee3f671d84ebee87dc8f4f3eebb49d9b6e47a83d75dc3f64b48fcb770fd30e9f692dc5761f3eece767dd92fb0e7decb7627ab7d35dce6d1371bd87cc9b39dc97597afbb7aea2661f96ee27a89f64c73b7bd9df69fa53f7ac778f372dd3ee8e7d93689b75d9b6e47b23d8bd9af587689d36fc8680ebee8ddc4f6dbf2bf7ac4df2ee9c619dc3ece7689d90cf5d87d9f7643f0f8e7687d92c5bb7bdc4f64bb05bb6c89d89fc16abd9174efef9d9ed9e7cd3afbf3ec89b8adbaecb36efb (by decide +kernel)))))
    (s 82 (k 8 13 0x89d2dfc8681ea27e431fedf3a89a07ef59ef661d47e9a6d1fb03f48dc8759fe7d8df1ff453a6fb7cc9bb3cd9b6d13a6bf38c5bf8cebd6e43b03f3dc9bb40da0752313fd13a69d47d9aee27a5bf44f976d17679d3bc81a2fa81f4fc7ff44ec4fce3b21b81db0edf3b1fd92fa07643703b4dd9df523e6bd40dc0f627e6ff44da2ed6f651d41fb27ccfa53d61c6f8ff69bf37e9fe49d9774a7e7d907679b49e9a7e53a9bd61d65b49ec56defa93d41d03b92d9e6df3679d37d17a07e83f3bdc674df24e41c5bf44ea275076f7b4fd9af4b7f03f35ec5fcff67fd37e8ff4a7e6dd92fbcfe2f1bec9f67fa0769bb7cebdfccfb17d2dda6e81da0ed036bfb (by decide +kernel))
    (s 91 (s 129 (s 69 (k 7 11 0x113acfd5fda6f537a6fb34c95b94ec5e36fc3e7ecbff94e9bfd13ec9d37ea26cbb6fdd44fafef07639b7ceb3e5fe9be44fbf6cdfa359f3e71d40ccfb64e9be44d9fec9f6f9d38fbaf5fb227e27671d44d05b44e9a64ad9eee53af5f38fa2638eb3fe0fa89a27689d38e96fd9f705b27dccf4d3a69d47d9cf4e36cfb34eca7e0f629d34fc4f4df689b5fd9674c3a77f44d9ee64ea3f4df6e1d2dd9a6d2b691b (by decide +kernel))
    (k 8 12 0x81d48f9df51f679d38f9c764be89d8bda06e4bb09d9eec96e0b677b8bed1f613645f64ea2648fb3f4d3707d84d9bed2b67bb9eec8fcf7a53a53653d3ff98699d9ef653f05d30d95f64f1dfca7725b83ea57cefac9b96ec8fe534163cdc26d97717d44c71a8fa4ff36da274f3a71f36d9fecdfa7bf47da274dfa5bf8de9cece369fb61daff4db16fe77e77d94fa47dd7671d93c5bf3fc7bb36ea374dbf3bb38e9b7cf76c3b47ea5638ea7e4ac9fd38f9de4ad4bb3dd9df4a7eebb84dc6759ff3d923b29f5fdc4e3be9ee4adbeed27667d3ce95e99c4fb36fb0fcafabf8b7a7b8a3b058e7681b29da075874dfd2bb5ff93da574e757fe47657f91ea574cf75fd0ddcceccfb23d99f9b639dc7ecdf69bb (by decide +kernel)))
    (s 117 (k 7 11 0x8bd99fcbf5fbf15b94ebefe53a89b89da4f5f7e8ba53f0fb98ecff62743e48dc97e0b695d2ceca7e0bb19903731d87f9cf527416d9368bb90dc17647e95d89f9efe2ba69d8cdc67627749b42dc274d345750ff0591b22f4b7681b3bec27cf3693b8cec568aeccef03a69f98d25b50dbe6ca7a8bd29c9bb29ed1fd23a81f4ac7fb1fe8dfcdfe81d29da3f48769bb91da876531efe27717b (by decide +kernel))
    (k 8 11 0x45ec3f64be73d4aec1687da2eddf731d29d25f2de9ef4db326d17721b65fc9f61f32f4dbeefb3fea4f4d7f0fb7cfcef6371ee33fa1761faf5b3fdc5ed0363bd8dfccf6271fed3f73bd93c89d5ffc6ecb7a6fa53b21f8bcbfb99dc1fe43acbf8debd6d13a6ba2ff21a7770fb34ebe7503b19b46e9be40fc1ecd76f9d83f9c6e5bacb90b226e2768bb61d9df5df24fe1fe93d4afa175eb27e8bdc4f61f43f66724edf367fb7aec3fe77aeff65ebe767b653b99dbbf50fae189bf299f3693b4aea175136e1d49fbe6e2f44ed176fbb (by decide +kernel))))
    (k 7 11 0x8bec3fcb7e738ffb179f3a89a0769bb2cec3f5f3673a07acff81ec16cdf70fd7cf977cdf30fe2faf99f7687b90e9c759ff0fb7cfbe74e3f17b61fa1f62f3eee43af9f82d33d3fc4ff8bdc0ed0368bb7de9cf4d3afbb87dbe7cffa81d83dc975f714f503e55b7cdc0ecd3b07d90f9cf60ff03b94dcaf62b3e6df7af9f83ec0ecbb669d3bea4681d94ed17693b (by decide +kernel)))))))
    (s 83 (k 7 9 0x1bf4d3a83b73ea0fe73681d50eb9e89da1f527167d0fa93a53721b45dbf7647a93f50d05b89ec8e82fc4f62f3f74db416e93669b91ea2e8bfc4f527e93d9ffcb634dc16e73683d87ecf7e5724ed0fa69f39fc3f65b24ecdb76bd29e9ae49da2ee536efb90ecf7e47a8b8dfae78dfa81a47673b95dc1760bb21b79ec5ed37695b (by decide +kernel))
    (k 8 12 0x109d49d21d3aec5ed03e67d3af9bfd2b69bb49ea2e81ec5e9cfa2f4f3681b4dfab6d0fab1a53efda2be8bd97e99fd276fda27729d87d9e755bf25f45d05b92ec9752b649d3cd05d8df9e760f69bb2ce9e682fab6d17721b89ecce9aec96d93b3ba4bf05b49ea6e89e9b764b7098a7673d50ea963ddd7f53766fb47ec87627296d17729b84ebee4aea6f60b725b91dc0ee5bb29d4aebf6d1b286e07a53d27fd1ecff296cb7a7f95b733d81d138f3b03db0dc4f6136adb45da07667b03917737f92d33d96fbf64ada6ee2f6b7b (by decide +kernel))))))))))

end First

namespace Second

def initR : Nat := 0x1000c00200000000000000000000000
def initB : Nat := 0x428140000000000000000000000000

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
    (h106 : c 106 = true)
    (h93 : c 93 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 106 ∨ i.val = 93 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h106
    · exact h93
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118

-- 41284 leaves in 338 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 84 (s 86 (s 70 (s 68 (s 160 (k 7 10 0x41f60fa55a63763d9fd11b98ed8681d11a13703d84fc1f647a93a27729ba6d99f63fb03f87d6dd70ccba37729b88d3db6eeb2f67b4c6e63b13da4dc26e2b71fd7dcfbdb0ec5fd2b767b8fed875f7707a97749d97d95760fb0388373dba6ecfe8ad1fa2bb1fa13715d8fd17d84dcc6e7b3ff667a33b7fe9d6e13a7ff5bdd26e2772db (by decide +kernel))
    (k 8 12 0x18f653ab7d94fcc6e332d6e27ac3b3aec3e31fa9ed27a95d89d09b65eadf5b744750f713b5adbff5c3a5bf3ffc4ed8764fd2dd13d33db6f4c76a7ba8ecf7d03b45f84dc8f68bb09a67715b89ea3ea8d15d72dc2698dc5f52bf23d8bd4bb53ecf6e3fb31da4cffb89dcb6f53623b97ea4fd6f3fe97ea4fdff2575cf709b3fed1e3bc4dfa6eadfe276b5b6de92fccfe95d3ff98ed4f693d7ffc0f4f329e89c7fb61d8df4c7a79f89e96ec8365bd53fa3e3cec4e3fd92ec83a498e766fbaddc1f67fb3df7dfc4fe2f3e6d2baa7d8bdb2f60f693da6fd16a6ed16a4db2f54fec39f74f6e27729b61eca75f7713f27edb7e5729e8bdcb6df7a819f348f5f34f6e07b07a3f62dd43e926cab2df4a3729b8cda9f6cba81adbb29b98dc56e63a4df96e906debb29b53ecb7e8b386cb7b17f31d45d2eda06e13775b (by decide +kernel)))
    (s 89 (k 6 10 0x39ea57e2747f4ff21fcd7f25d89c87f3bdad6d27adb8a764dd35f9ce4cdb9f4efa93b2ce9ff61f446dff41fe23affa37687b45dc3f5ff39f5ffa6bf9ed9e6cc7afff3febffcd7677a37e87b29ec6e6ddcf762b43e91fbfe65fd4f5b746ee2766fb (by decide +kernel))
    (s 40 (k 8 13 0x151d7decfe89fa2f4ab73db3be9ce26f9d67ad97758739ea3fc5f62faf59bbab5987526e0f713d98fcf67cdaded33aa798748ee53723da4cf5a47af9ac3e59a7b711b8feb76a5ecf7e53536df3b3f9f3adb8ab74bd4ce956e9b731b63eb762af9df45b723d9bd07d6edde6e07a798e7266e8b679d6dcf5b8cda9f5332674b3a91917707b8becc7e7bb31f8cdbe6e5b6c7d7feb1e6ed19b89ebe767b761b43e836e33b49af373bd7ffcb7547f17b96ebffe5f4b765f45eecb72dda0db1f56fb65f6edca6e63771da6d79fa0d31d7fcfba7f596e53affa93711a8b681d65e9cecd7b11d43d9ded23715b (by decide +kernel))
    (s 110 (k 7 12 0x8ce9274731e62afc96ed3b0ff83d25f8bea9e84dc66a2dd7764bf19acb723d92fc8f613b2fba2dc974dfb23b9dc39ba8dd776bbb13b87ecbfcdfb23b48fd16b0eb86e4b723d2aebe6e3373db43ec8e97eabfe3f45ee2b715d98f8e7d27a6ff20da1f47309f4dfe41b2add274dfa55873653da2ec5637d906cbb6c7d8bc7ff87ecbfd27f23a57f178df66bd43c678ef659b87ec4e2bc6ff3fea2ecf3729b (by decide +kernel))
    (k 8 12 0x10fab5f45cc3987ac3d1bdad6a4f936cffb03d45db2ee63b31d96dc0f50fe8bf9eda56e47b4d96fec3a97b0f8b721ee27667d4afa4f4cb6a3d35dbef58fa6fb9dea8f5f76dbaf362fb9deb6e37ec97e07725d9efc5639eadfe53713ba6db6f52714fd27a6fb37ea9ecb7679d88fbefe3fb11a2766fd92fc0ed0f6a7d2dea1e89fd77d5facba9b707d8ffc5e96dcc6e27a55d88dcf7e27b15bb0dbff62bb13b8cd8d6df368fd35c73927a5bb47ecdec9ba55d3adbd6e07b41f8cd118abf0989ba99b53c87b98ec5f613547e13b37f8cdd36ea3b61d88dcc68fecdf6a3719ba2dc4f50fb11b2aead7e3373db73ec4f54f16edcfb09f9bda1e8ad8d6e2fb4fd39c75b84fa1f4ebe87d84f9aed4f687d84f9afce72d6ec3b25f35e9ce98da66c336ebb (by decide +kernel))))))
    (s 76 (s 60 (k 7 12 0x44f62f1ff6476cbda6ee26a8dc96e07b1f8eb48f67b721b65e9c694dcf769bf07d94dc8691e937ce3b1f8eb4f690dc67653745b16d9bf5cfb19d26da1ee33aeb95f23ecab723d8cfd1692d45d91ec97ec3639b74ec66a6fbaf66f675b87ebae4edca684dc0f50fab3f91ec0ee47a6ff57dd4edcfaff9cfb19d81dc8ee7b723d7ddc76cdbaffd6dc5fb37ec0fd1fab39ff719d9ffbffe07656c97671d43f9fe36eacec97a5f8fff23ba3ebaeea76ebd83d239f76f5b (by decide +kernel))
    (k 8 11 0x7fea1fe7bb1df40dbdf4ffa71d43dc7ecd7a7ff8cec9636fcf694c87b81d9c750fee7b5adb6f4bfa93b26c71f47eabf523a93b94d9ceccfa5f927e75b2beabf4d7e8f89f731d7bfcc76cb639b1eea6f46f17e27dc97527b31f7bfd468ed9b6c9b65fd1cf99fceb681b32db2f5ffefb927afffa9fccf4c7efff25dc4f5b7f0ff73eb2e49cffb9ed97ec9fa6b8d7a71b49eca7e1fb1ff25c4db36c87b8fec0f62feff897703d26ebfee7b681b59dba76431b7e27adb927ae9b9eec3fd27b53f0bdc86d1fa6bb2fdc0f67bf1993ba4da3b681f47c51b91dc2764bee1d84c9bd25ecf643d9fe8fd936cffa6bd3adc4f49fe7fd35dcf6cffa6bf91db2ee2fb3dd48c7fa476afb87ec8f62773dd3af896ce3b31a7ba91b6dd97f653a55b26c71f43da4edf366fb (by decide +kernel)))
    (s 73 (s 55 (s 58 (k 7 10 0x24e96e6dc71d7bd21b6de9663be9c6e1fa5ba4348ee1faf786fe3fd1bfb6edefa9da43715b2fdc575f71de36dbdf5b738761fa77d89dcc6c936719f3687d3bf8df5fff0fa7b783d89fbff61f61ec3765dd39c8bf43ed06d0fa11b38d53b6deb9fe3f689b (by decide +kernel))
    (k 8 13 0xa7a55f32c45d32fbe6e27b0fa7bf159bb637d8af8e673c55f90eb2fdefb69f39da1e2edc8751711632d97ed23ef7d6de98edefadbf23eb2e1be90e8af8ef5f372fb2edacf627e7fb2fec3f4abe5db3bdca6e43addd59c5f85b62bda1f91ec8fa91f33c43f2fcf7b2feace8aea2f643643b2eda1ece3687d33f9ff50f496d870f750f1767beb0ecef713d33ebde1edbeecdb667d31eb862ff90626dc275ef457493e67b45c87d33fc0ee7bb119b762db24e9cea6e94ecc736f653e63a53add90f76db59ce9d31fa1e73d916d17b2fda0da2f523f11b74ecbe7ffdc6ccfb119f321ee27b13dc3fcbf6a7687d48d69b59d5fb43ea2f623e91bb6d9275efb09acf6f9a5fa8bba1dca6e97b0fd45eda6d6744edef386cbb689b (by decide +kernel)))
    (k 8 14 0x1674aba91b45ec3fc8ba73b44d92f50fef7a13f03d83cf9d3beca6e1f68bb7dc71b3aed07e23a75f38da4750344f56f557d23b41a7fee5a0f673b74ed6752b3a6a0dc47d471d6e5fa75d74dcaf4ebe95b88fa2765fb33b72da8e1bdcbf5d339651c53b84dba74ffe9dd9ff9fe89dc474bff07b9fea7684d0fb61d91f50ff0ff70e8f636fcaf4e768fb6ee9fedf765bb9fec7ea5fc4fe43b139ef71dd81dca765f43ecffa63f2cea462fea47ce7713d72c7ff38dca6ccfa5ff3ff92e2fea8eceb681d51e9d6ca7709b7fe9d7ccfe71d3bda3e3ae9b74fff29b22d9ff4a76fbb7fe90fd03b15db0d1d9c30b7cb7a43b51ec0e84d9d6cbf645d1ffb8636db0ee3bae1827487d03aaff1ee977cbf691b57e95e3bc3dd8ac5df4ac5fb87da47653ae1967737d16ec86dd3117653e95b2fd9fed17665b (by decide +kernel)))
    (s 64 (s 55 (k 8 14 0x17f4871ce36e92ee7b1c75cb741d38c4bd1fdc46dc3a41f7bccbb87ec2673d9cf61faafb73ca7f21e96e6eebe681db9e43db8750f0e659e92fd0f0f6cef69db91ec0e90fbff4b7a49a476e1d98cf9b28dc8f5cf3fe59dc8f607eddb27ea7626eb2e3cdc475973decdb69bb8aec7670c7fd8dfade81db8749bee7b26e9cfcf3a5fb65dc5f567eb7d7cd98f4eb1968adabed17717d99fbe7627717d91dc47e67a3fd7fdc775b7717d70c5f93748eedbe5fd91fadee0768fb90eabf623146e47e77d22caff7cdcf7e9baf7f91fb16c7faaff73c6da2b691b (by decide +kernel))
    (k 8 13 0x43f54fe8bd65d97f517edbf43d03b3bca3d31d0f90fe9bd8bda47487e9b9176e7b31ec574bb651d22c77d3ad8a74db6ffd8eec2688d98f4ff39ed4f689b84e97f59765fd43fb9ed1767fd35c51d3bdcf7c93a77f2ed15b48d9b76071774ef68fb5adc7f4cfe77a3fb0f8efe87b3be92f613efb98721ed3b72fd43fb9f46f653a5fa7f98769bb91ec0e89ea8f613b13b88dcef513b41f8bdc0ed0f703d8bfb6ed1f663d3bcaf883b09b48d96ed87aff89fee9d73fc0f58767fb6deade81fa3ee1faaff8eec2681db6f5d339ed1763fd20fc97cffaa7a436c5a3fa77f8bec8e57db9e8ada46ccb663d8cec5f607687b4de90762fedbf47d94ed0fa7789fe7f937ec3b84ec3fe33b03d73ccba67725a13f19d8ed9fed17679b (by decide +kernel)))
    (s 67 (s 55 (k 8 12 0x38ecc68acb3a87ab38abb2bd84dbe6d67a9bf47d57b87eccf5ff711a1fb17a2363edeb643d95e98ecdba73f4eda6e8fda3f62faddba0ec468bfacedb7a67fa0eaded1f3e6e0764fda1c89f31fc0e33eacedcf64db7bec3e61fb775eba8fb39dace38ed2638ec275231c648ed06e4b6f9b59d43d8ffc5e6edc0ec7f72dd7dfb6f63ff13b81c59d7cea6ece7af98f3709d35f977c87a6b8ab691b6ee917c67a4db0afc27653b1d8a3e5993b625b26e91751f645d2fd8a6d13741b87e957e1310f4db63db2ddc7f5f7b2fb73eade73e90ee076b38e3a71d2feb762ada46cc7713d8aec6fe9f72f987677b (by decide +kernel))
    (s 45 (k 7 12 0x81ec3f51f45ee67b41f25e93fdf3f33d9fdcb6e5f733d81d13d39ec1ecd74bee87ae7b84ec3fe13b138ff72bd51ed0ec8f6a3d7aeb1f61f446ce768fb44ea5688fb9635dc5ecc7a95d3ffc3e81dcff623b51b88eca6e2f689da0f92f65b72fb7dd916df7b138bf41f49fafbb97dd4767f40fd23b11b87da474ff6c3b7decbfe2fb47b7deadee87b13f7cfb6ee2bb13dc7da474e7a75b28e9cff03a75b44dd06e1fa75f36c57b88da9ee3fa9bf9dea3fe2ba41b36db6f613a51da0dc46d13711d35c55f2eec26d236b5b (by decide +kernel))
    (k 8 13 0x36ec0f4e3703d1fdb6f4e7e89f38c4db45e9dee8fab788b3efdebaa7b3be97e87c8bb51ec47e67aa3d87dc47cdbaffb53d9d74e3b0fb48c8bb73d946cc7affd2ec75f36ca3b36ebffd376e1d28f9b62aec2692ebefd37671b84ea26e3fb07abf11fe4bb0fb97ea9e7be9c7e4b6fbb1fdc46dffa8bf38f9ff4bf1d6dffae1d23dc5e36dc474d7e718ffa5f8eb631b2eea47ce31d623ebdfcdb63fb81d97f493b1df2ac6db38c5df87ebef61f1c6cdba8fb31e957d236b7b83ea3e9ffcbe92fbefcc7b53a4bf0fb88d9ded13aa3d81c75b8dea8fdffa9bb36dacf663b1fa1ff15d98fbfecc77038e36e7b5adadf61feff8ebaebd38c5dbaad8cf4c741ecefb15f87ebe6d3b4bf4ff447d376c3b3be95f61f675d26f91fc5ba5ff18d8af567e4dd81db9e2ed9fed17679b (by decide +kernel))))
    (s 91 (k 8 15 0x5bd32e9ce1ae96ed2367ff9eed67663721a3b1df5cf39f4ef43edcfa4bf3fd9c755f6b5d38e996c37729b87ea2760767fd3cfabee2f6e19ffa79d39ce78ef13ee2bb0ff38fabeca368bb7dec5f4cbe73a27a8b8f36afb89e94fc97b238e7677b2ce9b63bc59d84c79b81da3ee47adb8b3a658f31ffcef256ccba5ff3ffa46d13a7ff48e9cee53b43d8adad751362dd98fbd628d9c6cafb0ff16ea263fd9e6d17663b44e96f4bfe79d31d9ffd2b73fd81eccfdff651d39c4ff5af9e687dc875fff0fd7fc799136ffd28dc56d87ab5f90ec5f6434c6ccb679a0f68bb3adc5f627edb94fe89f96e9b689e9ced5f1fe48dc5f5f7147e5fb13f87ecc7e5fa63f7dd9df4d71e648ecf6e2b44eca36f9b89e9c7cefa7f8f36ddb74e92e87ec0e7dc47b26f9cf59767791368bb91eb968bcfbf3bec4ee47af5a1f64dda6fc4f5f377fdabfc3e91dc0ed1f66fb (by decide +kernel))
    (k 6 9 0x36ebd75ffe77a6faf58f3f53f2fdbd754f689b23e9fe3bfa2ecb7b11f74eb6e7ad96f4dba9bb48dba7523227cff667d7cd03f81ecbe8df9ded1766fb (by decide +kernel))))))))
    (s 98 (s 85 (s 71 (k 6 8 0x3ce9df67fe3dd96dc26e27a778dba93f87fc4e95d9bee67a69d88d13b45d9e74dbefda0f5476bbe6dd98dbaee47b11a27717b (by decide +kernel))
    (k 8 13 0x2bebd74ef1bece3ef5d2bc79b2ee9a7cd7e77907a83d7ddbd74e3e83f37da96deba77947687b87ecafdf7e43d7ac6fb43fc27627a53f25d9bf5f7679b84ec3f5d7b09b97ebeeca7723d8ff9e76a3b25b84d0fb87e9e765f6fbb37d9dec8fa79907693b95ec97653addb83ecb6e47b2b8efe37b84d97f46f44683e97fd2765dd3bdbeed2b70fd2dfbd75273d7507ae7f7ad17b49eb77cbb426c8b6c390f653d84cc38eba6df84eb76ea3677b87ec476a31dfe5bb45d89d3fb49dbd67dda4f627e93d3bd31d8adcbee1365fb2eea0f4eff0fd7ada76d0fa5d8f324ecdf689b4aeb7752be5d89365fd37c5dd24dccedefb2bd83da57cdfa498e3721b89eb776376aff27e90ebbfd2e99ec4fcdf72fb7edb9f4bbe5dd2ff9c6d3bf13d8bc89d95dbf6e1f68bb (by decide +kernel)))
    (s 67 (s 55 (k 7 12 0x1df4c758e90ecbe87dc5e38e99e39d2dd88dbff51fb0fb9edccee87a89d97dc47457f17d88d2fb2edbff667f17a13b2d9f345e97d8fee67afdd97dc5e33dbeece3ae7d2edcbfdfba67b38ea2633fccec9ba71f8beb9e2edd0ecc7f0fd7fec3eb7dc864decbf4ef68faf772fd6efa26d27711d47f9cee1fac3b95da4f4bba41b96ec4695d9e7463e7391ff19b47e97758ff11d95da4ed13713b (by decide +kernel))
    (k 8 14 0x13fd83d179ffefdd26f97767bf178b7711b41ecffe0f45e7adcbf6abe95d2fc71d3cdbffe0f693b83ecffe2bb2df7ce9aed27b25d99d9c74f3707b7fdc1f527f11a5f713d23fa3f633f078e3a839eb77bba1ea8e52ebd7d0774fb7eea8fdf7aa3a5b713d88d96fcc7a3fd41db9ed07a6d9eb689b8bda4f63ff1fd4edbef60fb2bfa5eccedff733d97dcaf6271d68bdcb6e13645b39eb7647ea07cd33ff537711d7fcf5b41dbef66bf65d88dc475cf6a3d95ec4639ecfed1f6ffb2dda9ecefa5df7dec4e2fdc4f4ff717d35fa2687dc47627af78bf6fbd1ffcbed27a71a1f683b87e9fe40c93d3bc5db3cdb0ecefb0ff38e9fecf3e8bb (by decide +kernel)))
    (s 64 (k 7 12 0x4cf607effd87d03a4766ff3ceceedf7ae7aa7a6bd3ccddf4ed23b89ec0e90ea97d2348ee9b66fb81ebf74ef6c3b28da474ab24e35e997dfb6fdd26db2f4f34ff637486d07a6fd4ddbdecdb679d7dfa4fd17176cc769bd44c89d2ada4f5174c6cbbf25d4dec0fd27536cdb731d48cfdb3add2764b377633753d99c63f61c65d2edde762bf198f372fb37ecc753b733db2f86edbbb31f2edd375bb4c753b723b90d92f58723f667467e571bee27717b (by decide +kernel))
    (s 97 (k 7 10 0x247547b138ef17e44d99f643e89d89d9fecdbaa78ffa779236899efa6b8efb038bb68bb3bea8fce3b13b49d996e47a71a271d633ebd7cef0974d36ffd3adbdedebb4bf9ac758d31aed076a3d7ff96f4d320ee5fa3ff49d97750722e2fda0f517a4fb2fc77b4dea6f647723d26d97649e9d749be9bb36d9fecf3719d7bd03a1f26f523f23d3fdcb765ba7ff81dd36ca3713d87ec0e28dc8765f43fc7f729b44ecbfe1fb33b7fec3e95da2f607663b49ea4691fa4f5f36898eb66fb (by decide +kernel))
    (s 73 (k 8 15 0x12fd75e907e43e6fb83ec0e45d3bb7ee997e7fa7ff7ddb7760faa3a5b709bb6ecf62ef9bedbba898ab695d45fcaf5bbf09b98da2751f22f4dfb23b47e8cfe0751ef07b8baab4afccb4bed17b21b2edd1f60fb47f22dd0768fe7ff7dda2e4ada3f4b7e6594761bb87e9e7e5fea3a1fb2ff87e9e6cdf637d51d0fd87ec1ee5f709b3fea5767f73fd91d9bf4cf117e57a71b97dbeec7f729b98ea27d17a65b45e9b690da2f647377caba5db87e9bfe7f43f55f72fb9ee9de37fa2e90d9e6ccba678a7a77b51dc9765bf23d84d0f8cfa7f88be3fb7fe8a6df768b92b663b84ecaf4cfefff7df96ee13a65f51d9374a7a7ff37c6db3cd86768be89dc0c55b98d3df38e8fe37ed16e1fa8bf98dbf6cbb675b (by decide +kernel))
    (k 7 9 0x15fb0ffa0e9fecffaa3b45ec3fdf722750772fb4ae9ffd0724750714ecf3a8bb90da275072574af1fee5bafbb7fda57507e71d41c53b25ec5fd176e7b44e9e7643e6bd96fa46e5ba5bf89fa26cff69dd91fc4e44ecbfd13b2ff1fd9aee47b4df7bda0ecf3b2f8cf45fd1766fb (by decide +kernel)))))))
    (s 74 (s 69 (s 141 (s 126 (k 7 10 0x2af53bf2fd44dbff5ebe4df06ec3e55e93ed3b72dd97ecd6e93f4194bb49f88da26e6764dd7aea76d4bb35fa4faaf63b296a0da975eb446d13747ba7ea97557a91b83dcbf65776dd38d07db6d49ba7ed27d13296dbb6dbd8bed3e57dbd6e5fb4fdacd07b99eace87dcc6e5372bd90cafd65d35b73eabfe6bb11a1f68dd44e99ed333fedeb65dd83f9cf653eddb95ea0f5ff707fa4dca7597b35b98d9a6e0facbd44dc1f5076b7f43cab92373db (by decide +kernel))
    (k 7 11 0xbfacf99fa5fa7f689d8efa366ec4fbaefcf74b326e72dcf76a3b35a3b683d7df97760f713abb659d4dce5b9eecb75eb6cb8bba63f73dccecff707d7ad29f4ecb7daed3df67e84edd3b03f83c7fba1dcf76532769adc86d13aabf98eca7ceba5d91371db34e967e4b49767b4c6d1b735d3bfca7dbb75df43eaae18eaaf4e7601b4edc3ed6faab8c7aaba0ff29f3accbd99da9766341e3fd07d57e9d6e4365db96da275bb691b (by decide +kernel)))
    (s 53 (k 7 9 0x113aa5f99eabf61f44ed6f6b7d43c47b81ebfe39ebf7d33729d44ca5b99ec5f4b3a23b90e90ee276b7b32dadf5bbf219bba63f3fd9e6c9baa5a67b07f7ff98eccfaf5d7efa66db764dd57ccbd34daded076b7d7ffccfcd3a5990fb11d94d93609dc3ee53b11a274c74ebf31d9ed9676634a6e1f6fdb5bebfe26fc1fc9ba51f7ada1fcff68db (by decide +kernel))
    (s 152 (k 7 13 0xfbd99d47d99fc86dffb33f83e9fed23426debb33d73d997d33a83b8edb9f5234afdf73ff5ebf07d73dccee2f6cbdaeecaf6bbf4b9fb665f46cb7d6dc83bb9dadf52732fd4ba739f3a93b95dd0ee87b2bf59dca760fa69f9ddbd694ecafe0fee7b73eade39ea4ed97733b87dcf76cbef79efb59d9edbffe5b729d25d4794b41f50f721d87fcb6a4cb7b3bdcbf67ba5fd9ddc3ed57efdd8eecefebbefda1f6a5d3fd996dffa7f91b693bb2e9d6a0ecf6e13adda536afb49ea4f56f236d97713b (by decide +kernel))
    (s 163 (k 7 11 0x84ec4f51372bd89c77b9aeccf59fa59f90dcb6e27aabd90dbf6e0f721d34fc5f627197cef24f657f21f55e96689dc1ee53677d52faae2fea4ed136ddb95ec0e83fd17653affa43713bb0ed17cd32af523711b9fed7f68b721a3b73db55ea4f613f3dd89dc5e32dcaf6133efe2f10f61344ecef733d99e9fea8d93f50f4a756768db65e9a648d3db4ed07b92da47607e7ff8beabedffacbb3fec0fd6f691d2fc5fd49fcafd5f665d9dea46cff68dd4cc93d38dbfee0f651d4ccab91f6f5b (by decide +kernel))
    (k 7 11 0x48761ff13a93b11b3ceacf60f4966ec59b5bec1fdbbe71b90eccfe0ff07d89dd26e53713d90c83d67eaaee1f69db32e97fd27f1dd6eec3ecc76abd2eda26cf3a73d2cf9c64ed9975bbafd8c765d913643d57fadf61f226ccba91f8eccfb3adbd75233f667ec0fdfb476e3bafd9fbb11923713b89ec0e83d21b9eecd7e7bb11b95fc863ae95fdeba898c775dd7ec65b8edc3eee7629b (by decide +kernel))))))
    (s 83 (k 7 11 0x96eb762dc5fd72c65b3ff98fcffa65f51f9974c7675b31e9964cdcc763718fdefab7d23d9a7dbb689d3ff98fd1fa73b8fea2689d96ed0f6f5d7cebffea3e89d7ed92edeba3fd2df9a6cd7675f8be9b68bec6e28f98ed13e67d36ea8ee13a63b7adc5f6270cfdcf1475ebe658c76afb1fe96f46766da2fb23f8beb6ee13affb31d906cff689d2dfc4fdebb1bd24d98ed0f68db (by decide +kernel))
    (s 76 (s 158 (k 8 11 0xeba79adbb1bf8dec4ee5be2db8dec9694cf5b28eace3ac3dd67ec8ea8c4db3cdc76dffa7399fa75b96eb07cf3667d32c4df7eeb067ade46c53703d81ed16e67a29ad7b47b60ec8ea3c3db8edc8f60ff13a5be79d1af9a7e4b68dbb0dc4f6071ff60f72dfa3eca690d45b83ea1e27c738d3723d96fda7643683f41eacfdffb07b7edc8f567236deb659b55eb9f4cfa93b39ea6ec9baf5b41dc775fb3ffd07e69b41e9d6ccfa75f8eec4f65b136dfb20eccb6ffd7fec8edffb2bf96fc6ee37afdf87dbff4d3aaf9b7669d43dc4ed1b731b (by decide +kernel))
    (k 8 13 0x103d36eb3f49b707b8de9976076b1d49e9d6e0f703d8fec8e7fec8eb9ddb7647f47b83dd16c5b675d84dcb7dffb2bf32eac6d27a65f4dc75b8ed9a768fb47d84d9a75631b6cf3aa58d342626dcb6cf3a63d36c4d8f3e9bb38e9d7e5313638ea4f4f366db32dc76cdbb29f9be9d7ec3669f3ae96684da36e4b723d7bd4fa0f45f643afff8edbf633fa6ee0fa83f46c87b83e9fec9be8dd4dc71d90d07b63ecb7d27a71a3b71fdaed2db433f6ccb675b83ecd76bb68df57ec3fe373f6d37b2ba3b729b98dcc75fbf23dacfc0fe2f4b6e63b23d3cfd66e3b76586fa87907a65f8edac6cf3aa3d3fc7fdafd23facdbff6b3e4df55c6db96da3687ed77e63ac1a5b703d26d9374f3e6db8edcc765bb21b8ecfdb3add174db167e47ab3adba71f28fc0f60f166cdb72db81ec76ce3b17d8deb6ee9f671d39dbf6e536f5b (by decide +kernel)))
    (s 125 (s 34 (k 8 15 0x10fd8ecb7d83ea2649db2ee8ba89f8efc0ee53b91d58e996e9f767d7bed6638dd56c8d29f83dac7657757d95d13d3ffcbf67f5cee9f5e6eafb2bb23689b96d8cf6a34b7e5bb29d96fa769adb2f60746ee23247607f2df88d17b83da77627a5fd9af9fe8dd17a0f67fd81fd3ee5b6a5da0fc5fe2fb35b94d119fb689b49eaaf647f51d8bdcb6e234aee93751d2eeac6e13a6993b711da4ec0e4edbff59f52e7bd2db95dc96e4bab1f41ecd7d6f6abd91ec96e374ff62772db47ea1eafec8fe3b2dee076b7d9ae937507687b83fa4763b226e23707da2d2bd20d9e74d3713d44c79d14fdbeee7711d81ec76e4bb23a0f747b49dcf6dffb49f91ecaea2d11b55ed4762f665d48d29b91ed2f6a3f17b26dcb6d57b17a0fb1bacfb17b94db76d27a75883a79bbcf9d76531c6ca3b11a53226e3b711d94cddd43fa3e94fc5edfb6f5b (by decide +kernel))
    (s 20 (k 8 12 0x2af63ba75f3bc71f49f99ecbba77f2dc73f83ea4edfbb41f48c83b43daaf4e7a83d3bd94760f446d0f677d55fc4765bb2dd48ecf6e2372fba8ec5ed0f73fb27da0f4c7ab7f7aeaaecc7a93b3bda7763716f6a36f790f72bd8ed17957a71b38ed4fe2f2ded07b11f8dfc2649ecbfdef687b1fdbd7557f17d44e94697ec1ee23687b27dc3ec7fa63f49fc5f47fe83b5bf9cf6a3e79d41c63b49f99eca3a51d98dcf75f3693d9eecf764b733b83d9475eba51f98dc9767b3e6e4bb63f99d07b41da1edff673d3bf9c7537679d2ee9964ec77b8eea7633da4ee3ba9390f6cfb5beaae55ea4ee57a93f81d3fd87c93f81d11a0f67790f68fb (by decide +kernel))
    (k 8 12 0xafecbe5bc7fd7fcb78c76cf91fa77d4edaaed6fa65f8eec8e55d9ff54beb78e3717d41fadfedbb2bf49d96edbbb2dd92dc5e8be9ffcd3a8fb96ecae99cffb7adbff4b7717d1eec968edc1f653eddb38de26c7f67fd7aeca7e07f1791f6b7f39e9fe67dc0f683e8fd95d96f4bfe7f9ff1d6d9f24ee13a77f4efa3f5eb6abba3d9ff4eba69d88ca3d7adc5ed6f6e5d3ffbfe5bc63b9be997d1b33ed3ba8fd87cf5b55d9aed57b53d94fadfd9f32ed57b17a5b6ffd31eca68bcb7b47ec3e55dbd6e0faf9d87d98fdf3a23a831dee13b1da1f4aed27731b (by decide +kernel))))
    (s 132 (s 27 (k 8 13 0x45f43bf07d7ac5fb7aeb07e0f1d6e4b1a753b6dbd92d1db6ee947d1ff31d6ec7fb26eb768ec83b5bdcc768f4a7cbba89a57b29f39dc4765bf1d8eb65bb94e8ff4eb683b49d9d765fa89b3ae8f6d07a77a53f2dd97fa26dbb6e9d35ecbfe676e7d7ad0fb4edc3f6574968edaaee8baf5f92d47f55e8c7cd7725d72fcc6d67b25913b2ba0f1d7d6fb07f7adc96a3da275831aeecbb17f5bed07df3226e47af9a6faffb55cdbd89d1ff89eccee2f675b98dcb6e2fb1ff44f9a683eca6d13a89d9bc75ba4d9a766f1d7e57b29b92dd76ccfa778a3e89d2cdd17dbb68db (by decide +kernel))
    (k 7 12 0x7fd94c6bd55fa1f5d3689b3fe9974977118ebf2987b713d7ad2bd92d9e74f3a79d1fddced0fa6bb51ec1f513446e8f75fba3ec1f5eb717b26d9ff6a7ea39575774e3e69fa2d2d9eb21ee53e93d94f9c7cffb41b55ea8ecc7aab92721e25da26dbb687d44c4b84b4975d7725d87da76e9fb2ba53f45d96c89b4ee9d695fa1f4e31465be9374bb21ee23689b74dcaf64b71db (by decide +kernel)))
    (k 7 11 0x3aeb3f60fe75d95dca6e37a89b34ea76e07b13913e7fd91ec86e5f1cf683eb38d733ee0f6ffd67cffd51dcaee5b703da4ec1fe43669d4edc7f647acff83dcae94dc6f683eb190f40fd136ddb23ea47c7be41d88eb3e83da8f65764db8fec0ea7fcae8ed9a763b276e4b6b1d83eca6e93b03aa7e83d52fc0e51d936d83b2df3afc475136a5db3fd174eb729b7edca7653a4bb6edacf653b53b34ee27e5328ee3b6f5b (by decide +kernel)))))))
    (s 68 (s 122 (s 70 (k 7 12 0x83d61f947e2fae1b2cfb87723f3d8eb71bd53e9e663eccea4ddc7547717b96dc5f5b7a51b8cda1f54745fe37aa3d8bdbf6defb07b94dc3f5ff3efdffac3b7bebdf65b6939efa77b37db6f653afbb37cddb91ebfe7dfb2ee2fb31f28ec66e8f1b750fef7a5b6a7b06db0f4ffb3f9fba59a63703d3ffbfe96dc6ed47aa79fbaa7d47ca3b94db6f663717b6de947d47b29b8cde56c6faa7a23ba9b18e90637e9e6eb76dbd5bec8ed4fb29b95ed27e8b446eeb709b (by decide +kernel))
    (s 78 (k 6 7 0x5fd6debde3be92ed4b729d52cabd5bc4dd45d8e6c63aabd3cf936defb3dd87db6f56f625b28d9becabaa7d61c6dbbaeca6d4fa23f81ea9f5d766fd7eddd6ca3667d26f9bfd4b687b (by decide +kernel))
    (s 54 (k 7 12 0x157a3fd41fa1ee53a6bd43fa4ea5da4f5ef6fbb41eb0eceba83d43da9ed07a8fd55da4f5efb07d22da1edf76a7a23b0fd7fce99b720edffaf7ba3cc3b96ecd750fe75a97ef79c371dd88dea6c47717d6dfa9f5d365fd55da4e7beb0f54f0fed87aa78bf675b33ec475b7675d88fba6d57af7b37dd6ed0fa9388beffd53cdb90faab957b1db7bdcff5b7ef790fe938f3116e23671b (by decide +kernel))
    (k 8 12 0x17f5bba7fb96e9ce51fac76634f7e5b136e1faddb96eca7d47edb9fb6b7b8ceb6e8bc8fd26dc3f60745f5b7efdb5bd8ff5d3adb89b6c3b37dbff61f30fd1743f5f76e1d61fbdf5c33eee3bec7d51d2db26da2f61fb079f77099bb6fd92771bd7bd4da63547623e0dbbaf9bf5f73ff5f728edf7b17d63fcce37dac6def4b6c9bf75d94d19a2fa8bd83dca75f772db6ed9bf5f728e94ec6fcffe8b9b76fdb52d9e769be37d7ffd4758f4fe87de2762375db60e9c655c798ab75bd63fbff54772db8fec8ea2fc8f54fa8ba93e55b88dd4766faa7a770de9edde769b71db58eac766775bd38c5bb8eec5e63dc7f663af7da6d88fdff6a3b96d936c47a7194fb3db43fbef54f63fe1fb5bb51dc6f51736edfb675b (by decide +kernel)))))
    (s 140 (s 82 (k 7 12 0x4a76fb5b753b791dbed49d97fa76d27b1bd99d07b5aea2e6dfc0edbb735b5aec5e87e957e2feb591b717d87fa76e9b713d46fc4f4cb6fbd61ec5fdf728edf7ab1b89c4db81ed1e8bfb76e5b665d27d6d947ab1a93757d97ed26e2750ee93b29a93b2fb74d2dd89da76eab6a3d89d6dd89fcb749b68dbb6eccfd3b6e5ba6ec5fe5baffb87ce9d4edc7f44b3f6e8fa8bd4ed0fb2dea4e7edcdedf7b179b750ea1ec3e26fccee5344ed27b1fa9ba65f8bfc0edbb71db (by decide +kernel))
    (s 69 (k 6 9 0xfdd8ecc3d37dc3f63bf03d6edbf640dcc762bf0ff7ec93b81ec4622ec4637db6f597206d6b711d9bfd17e9bb31b96d0fd37ec3e94dcf7623711d24fa074ab43ec9b71db6deb9f5b7f31bbaec76dfb675b35ebf7e1f1bfd07a6fa1fefd90369db (by decide +kernel))
    (s 56 (k 7 10 0x111d6eea06d87a6ff6eeb6e7cc93b84eba7db73f68eeb76d03665b49ebefd0faa7b53ea1fdfbb1d927645b2ded3620f99f483f8db8bebef507ec1b25ebee20fd46e3b681b36dc274f3e51f37fc5f627ecfd74da06d3b65bd88e87746319f4a371189b71db89ec4f5f336e98dca7583f31d96dc76dfb675b (by decide +kernel))
    (s 186 (k 8 12 0x58ea066ef957e8bb3df58f936d27af9d98f9bf5274b6d87afb997b2ffa8fc26e3b64db49ec76a6ea07e136ddb7cecb763b6fdb32dbef653f1194fb23fa2fa1f5f3f31b25ed17cb7f09d51dcb6ea3afbf97ed47e1371db26dcdf63f447e530b694ecafdf34c6e07b2dd94dc76dfb675b7deb1fe07ab5b88edb6ecba81a0fb29b7decb754f6f9b53ecf7f2b655d88c8196b745b83ebee7debf694dbe75cb77dd2acfdd94dbef50faa7b7cd9d6e636dbd6decbee93b15f8aed36e47715d9adc5f6a3f7bf51fdef5b7713903709b46dc0f587e87d7ddda68eebefdd7681d7cd31f40ec76dfb69db (by decide +kernel))
    (k 8 11 0x65d47ea0753b681d8bec4ed630dee13687d49c2bd4ed927527e45b91eac649ec4ec6f6fbb88ebfe43f9b767bb03f89c81b47dc4f627a81ba2ec46d1b6b5b88e997527e4db43e9ff627667d7ff9fe41da36e07a9db61dbaf503b23b74fa1f623eb7d65dc4edcfa83d8fdb6ed4f645d63eb0ed8fb0f94f771d46fad6d1bab5d53d3df6ec87b9adb1f65b64dd46ecf6dbb2d7ca3a8df61dd16dfba65f40e9b6e5bae5b1aeb0f54f19eceb731b3aeade40ea1e53f8fed03afff53f99edf7b13f7deb7681da9f4dbab5b40da3ee3b609b (by decide +kernel))))))
    (s 158 (s 69 (k 7 11 0x4dd37f917caba81b65eba749b703d65cb7f37dc0f5cf206c8ba81927665b35ecc67ef9af503e6fa1f69db24eb6f61f71dd74fba768b6dbda6e93ee67e49b88ead6e27b1df8ee916e3bb7bf9bdc3ec9b6cbd3bc6bf98eb6edfb675b55e97fdc3b1da63b33d87d03a3b6e7b8eec46c9b737d73e99640d9e74dfa91b5bdb2edffa678bf117597e5ff37da4ee1fab38ef65db (by decide +kernel))
    (s 160 (s 90 (k 5 6 0x20fb03a63a75d48dc6fdfb715d3ad31f26dc7f6074462afca763fecba6368db (by decide +kernel))
    (k 8 14 0x10fafff7efcafe37effd94ecb681dc7ee07b29f91eca696dc4edc3f4bd87cf7f3aeb06ea3b1ba07f75b8acffd87cffd73dccf65756e5bec4ee0769db8edc6f4ebf03d89c93da3fbded97b1bb2eda46dcfb2da1fb6df2fda4f5ffef7d60c9da1f683b4debe626fbdf51b70fd95fbe62edb2edefa9dd4eec6e6ddc7ecbba8d99772da27731b96ec4681ec4e70da4f4ebafdb49ec4e49eb76d6fa9399765db48da77597f99f9afcae65ec4ebafb77627156d6fa9db81dc76e27b2dd7cfa7766b6cbb98dbeecdfa678b728e3fd6dd70d49b26e9d7cbb1bf6dba65b2ec93b87ec0fd3b65fb87ec0e46ec46e6f64dd46d0ff49f9de88c83b48ecce3fd2f8dfa79f81d0fb96ec0febfeffb89db0eccfa81f87e96e8ffb9e37d98f56ff5fd8ffb9e40d996dc3ae1d96fcaec9bf2bd43fbf6ceb641d65fbdf6273875ff70fa3f71191b6a7b (by decide +kernel)))
    (s 173 (k 8 13 0x307663a67b4de937db7afdb3adc6f65fb13bb4ecded67176dc3a8f897ef9d70c41b46dc0f53b6cfd47fa0e67ebfeb1dcde4ec83d7feb3f4b748eec7703d49d37b4ec29b91ebfeb1fc0f6534dee07a9db37d937653afdb48ec7632d98f67f58ea4f9bf523a938cb729b2eda7622dbeed27b03d3ad99f53740f5476a3d81f99f54724eccb64db3fea4e81ebee89c5bb33e96e2fd63bb4ecdecbb6fbd83c83fa6ec4ed1b69d987713d31eba67ffade65dadf5c3a5591b711b6decff4ebee9b73da9ee63a51fa2ec46cefa55d8ed9df6536ddb48eb9f66371bf7eddb7653e55f94ed16e2ba81a534c6d1b6b5b (by decide +kernel))
    (s 186 (k 7 10 0x2aec0fd6fb07b81ec76dd3b45fa2ea36e23641d9aecc7d2346edfb6cbd89c4dd46d11b8fec468fec4689dbe6e57ae7f8dc5bd97fc4edfb6a7b3bec463fecfe7cfc4ed9fb3fa934ff66f72bf37ea374cb1fee27703b4ee97fcbfacfb83db0ee53b15d89d15d89c5bb96dc1f66beb7f67ccbb3becc75f3f3fb89fa4edc3b1bf89c87d65d13a3b703babe977e7fa6f91b6e1f48ce1d3ac8d923afdb94da9f5233e6e236fbb (by decide +kernel))
    (s 17 (k 8 13 0x1cbaf7903addfa8ea36ebb731d28fc4683ec0e6edca7623236e37afdbb5dc4760fa8db6dec6fdfb707d81cddba7dc47527b138b7acbb98da4687ea4fd3b476dc3a9dd49d1db8de97648d916cffacff55c93a07ab7b1bdca75234a766371d96b6fbb49ec4fe47b35b7fea4fe2b6e1d49fa8f627f03b8edb875f348fe5b6abdb6f977d1b446d87673d43fa0640ea76db7b13f33fa36dcfa4ff74e98ee87b13a3fedbb3ada9edb7afff91d35a2be55d48d11b81ec76d1bb03f5bf9ffe1f44766f1ff597723d8ecddb67d98f58f32fe2324e7fdbeee27b359ffa93f8ada4f607476dffb07d2dfc8ee5b65dd46d11b61db8750f2374cf651d43fa0646c63b88ec76afd1ff6df9d6d4f7a9b (by decide +kernel))
    (k 7 11 0x227acba63f03d87cc7a3b675d48d95751be35d3ad98f4b7a93b2ed8ded0fae1d8ec8fb2eea46d27116d1bb15f49fc6f65b711a1fae9a47b1ba0f77fb8eec6f65b711a6f693d2ffbfe46e9fee276c3b31ea47e37efdf8eea3fdbb655d94fa36d6b651d39fa1fdcfa65f40d957627a67b31c8db2de93fd230ae89e99eceb6a7b (by decide +kernel)))))))
    (s 152 (s 38 (s 142 (k 8 12 0x1cfaf7d65ddf7dfbb5fd40ddd6db7b1bd7bd907defb2db7dedd6ea36f7d8ded4fe2776bd7ecf7a5776db8decb699ebf6e1f44f61f3dee9b675d7dea4ecefae7d45d9bed0fb3b997b4db73ec5ee2fb37d3afb2edcf1bedcfa8bd18d996d03755dc2d6d883b13db6c5dbc4dbdf6dbf4daf36e1b65ea77ce7efbd51fb1e7ec67b6debf7d17651b06db6f5ef5d7627acfa27afbbc4dd56db7a77d89dd5f587ef7bb6da4f66f32ea5e9be27d13b9dea9f5cf687babebee49fa0f5976f7bb4d8a6e97b1fa7ff17a3fb35b87fb2f6afb1fba9fb0f5476e9d67dbfed47b35d87dbdee5bacb9f7741b (by decide +kernel))
    (k 8 11 0x247a93f97ec7ee13e59d9adb2f4a328f5ef386db7a5bf73ea9fd0f675b8ad9475cfb35bbaeb868adbe76b7b359f3426dcb76db9ae96f4b3456cb3b0fd2ef9462cfc56efb69db89ec6e7bec4e49d9475cf69da2fa8dd49fa37597713b7cdd36e6bb0fd6ddd07cb3f2bd6dc75b8afa8f65f47ee3faffd53cfba6bea3b73ec7e9afcbee67adbb8ddd17683f4d9fff41d97dccf5f3713b7edcef683457dfbb1bb84ec576374276976ffba5ebeed47707d95ec7fe373fedd371fd84ec8ecdb4275ffea3b7bdcaf683f5ff9dd49d95d33fa6dbffe3fb23b83ec5ee2772db (by decide +kernel)))
    (s 50 (k 7 9 0x1b75fb14f54f236d87b13f46fa9696dc7761f20f51bf09b87eccf65346edfb6dbf53ea9f61320ed4772dd2ef9b674db9eccfa8df8eecb629cfbb67e9d759f3feccff0fd39f97687ec7636d97ed876fdd33fbf74bb17ed176c7d96fa374db47e12d99f4db3a6dcba8d9b7691d24cfdd33d976cdf693b (by decide +kernel))
    (s 170 (k 7 10 0x43f65bb4d8736dbd8dfc7f4a3f75b8fee46dfb6fbd8dea2ec0fc3edf7b75b6deccfd17f41d89fcbf637749b7edc4f62fefdd8edbe696d976cdfa8190fa35a5b32e28d93f4df1dfe3facba1fe5bb2eda76e3bac3f8bd1dd8bda1b7eeba774375bb7de96e37cfdd87cfba3b681b49ebdfd3b43fce3b07b94dc4f627a67b89ebdedf366db (by decide +kernel))
    (k 8 13 0xe1d94f967e2bb75b8aedf6e1fb13987536e53b15faefd3636dc7f597276cabafbd61c6db8ed9b75fb6fdd16e967d03a55b4edd6f5f3a25f28dca7627f5ba53b07f84d75b2cda36d57a8d893a5ff37dbe759f28e45ebf6d2368bd87eb0fcb7713d35d0fd45fb0e38daaee37a778a344e2fcdbd8bd61b7becaecdf71db2ed96753bf09d49eb0ecb3e8db4eea074db68d84b66dd74da2f58722f4bfe6fb67ea8e96fa2f5fb691b6dec5e59ea4f4df6ab91765bd61dc76cbb61dbb6dbff5ffb15b84d2bd87d9df54fae7b43d977547a83b3bfa374dbb4db7ece7b36ea7646ccbb97da3753b23769b577637f0f9fb6e7b6ddad750fec3907ecfd65dbdeca3ab5f61c8dd53daaf4bba8dbaddaaf5176c3d2df977d2365bd72ddb6defb1bf38cfdd20d13b94ec265aec262ddc7ed03a758b3ab5f31ea9ef1fe8db65dc3f61fa6db53ea2e7edb9ef0b635b (by decide +kernel)))))
    (s 116 (s 142 (k 7 12 0x161d61ecff683713b8fecff6276a7d16dc46cdba93d37c8b8db196e23adbd8fd3fd89db0f637a8bb95dd06c9b711d38fa7768ff1ba8372dd95fa4fd87675d53d8b6d97ae7a7fa8bd65fcaed4fb1fba0dcdf4dfe8b8cbf37db6dd86e976ffb88ec6e4ec79d63dcff54f737da5ecfed1770fb2eec47e6bae7b9fedc766b62dbb6ecd6a5db9f63743ea1dbff66fb11b7feb2ee57761d99eb6febfadda5773f99fb5df51ed77e8f64eebbb0fb3ac2db9fed2ee836ddd4dc4dd3add16e3f709b (by decide +kernel))
    (k 8 12 0x5074bbf45f89ea0763fb41ba2dcbedbbf23da6fa76dbba9da1fb23f6efd16e47b07d48d2fb4ed4db8fec8e7bfc1e9adc56e0fa67f3cd35db6f9662adb0f67ff1b923711b8fecbf60ff15b61ecbeb6ebfee2776dd8fed16ea36c7db6d1fd89d45ba0dd0768bf03d61c55d45dd17ce3ac3f67e9bfd5722ed2365db81ed57c5be5592330febfaa7b36dc46eabaa3dafdc7f59f64dfa0ebff587ea7d91fd1eca3f79b3adb3f55740f6fb3ff6fb586ca3781dadfac6eb7aabd38dd6f5171bf45b0d635e966d23761b88d9df6231ff5bb21ee47b139bb2aee8365dba0ea76e1372db (by decide +kernel)))
    (s 150 (k 7 11 0xabd43d47fbafd9f62feb1b5beb3e8bd4bb84ec5e97dc8f527e87a9fafbf58dc275f74bee0f6fbdbafbef69fb37a571beecfeb1b81da1f4efaabb49d07a47afbf45d03b32e997547665d48dc26def66fd3be96e55d9af4dff23b9ded762fea3e2ada4ecefb3f96f713b (by decide +kernel))
    (s 142 (k 7 10 0x11fa87a1f44fcefb2b9f7f3b9276b7d67d0ff9afcff527b4bb9bdcff6276f7d84fcaed976a3da0d1394fb29a1f6dbd95ca3f87ea8fe8772fa1371fb7becd7e67387527f33f89dd5f753e5ffa0fd468fdcff63f4ee37ec8eebfb09b3b5b7e3f33ee57703b (by decide +kernel))
    (k 8 12 0x8be9675c3f49d48dc6ee5fb1fba8ec8ea0ec7edf3713d8bfc8f66f24f667f13ba6dd3f63ff2ff2aea07c9bb75b91dcaf627a93f65d2fbb2ed1e9bec1e99dc8ed6fb2ff8fd976e47a93a0fb41d97dc7ee2fb23a0768dba2dc26e67b41da2fccf62feb7f84da36e47b09f51da1f54fb0991b6a38b7735d5bfb2ee77ab1d8bdbaf60f4ae84ecff683713b97dbef4dbab5b41e9bee47677b70ecd7e57b07a13f2fb84eaaf5f7723b49dc56e27b73a0fb2ff89c8db67ca391bacff58ecff65f71396f6cbb91eb3fe0fb1396f717d8dd15d8bd2bb41ec8e83dd26d4ba8ba77637d84fc4f4df687d2aca5f5adc7ecef733d8aeb8770351687dc4e7dd9df4abf0ff45dd0f60f517e8fb55b46d07d32dc26d27729b (by decide +kernel)))))))))
    (s 122 (s 70 (s 71 (k 7 12 0x4cf5ef1ff61f266db7a83f53dc0f647f198dfb23f87dbf76f3e4df4ed339b7f17b6edc0f4f3aa3b8bf94f6471ce8bfb6fce7a87b99da1f5474a6cb3b11f9edbaedefa79d7bc53b2bea0e4cdc1ecaba79a8f48f6233dee1fb11a2f546e97a87f3cea8edef4a6cb3a4193b66db (by decide +kernel))
    (s 83 (k 7 12 0x129d41ec8ee2f46762f3fe43f9a7e47aebf3adc3f647edbd51d17b35d9ff4ffa6bb75e9d6db7eebd7feaced0f747b3fec5f5ff2cee5b64db43ec274ff651f35fbaf4d71becd7a5bd41dacf4b71bee5bab3d8ddc263fd9a6e2fa55d7bd29b43ea76cdb641b87ecb766b45fccfb1ba136ff9b770fd7fc83fbae9fed47683d6ec6d9ef665b (by decide +kernel))
    (k 8 13 0x35e9bf5171e6cffa63d84fa8ec93b1bf37fa1ee8fb29f29f9e6e2fb3d8a7f0fd37c87b3bdb7767be5589721e2cf94f4df106cdfa8b8a721f53364db35da2f5fff3dd3fe936db767fd51d996d676ffda4fc1f6374a7d3b4d6d67afff81dc7f63fb51933a4f8cb136cdba75b3fd93769ff1f8df699d33cffb6ddc3f53baffd26da66c83a67db7fa975ff64db37da1ee3fb09f4cd0fd32e9feca76a3b26e9b74cb735f7fecfee47addf28c4dfa4dc3f623b3df9ee946e0f655d4ecddb1eebee36d966e07b29f37ec8edff106def683b (by decide +kernel))))
    (s 78 (k 8 13 0x1df4dfe8ff55ea3f4df68bb7eec1e75c55d39cebf8cda6f4dfa8fb98da1ed63b17d3bc8fb7eebde6dc6fd35da2ee33b179bba9387b66ff47fa1ecb368fd1fea9fd0f641b3bea3fcdfa8f9f7a73f61ca7b43dbef527ec3d53c87b37c83b36da2f50f26fe0fb23f8bc6fd27fe0fe47adb9b7b5bbabdc9761348fdd3743ba4ec8691ecc6bedac7653496e5b466cd7a3fd43db6e7eda0ecb3e75b65e9de37ebfe7fec5fea71aed97a6dd7fdbdee7faffd81da67dd361fd52ebfedb7683b83ec87db7afff7edba75ef43ed17721d37c6fd49db6f4e717f4abe43a47e6fb4cda3ece366dd33f9be4df8ff653ecb8e366fd3bd9bf5efa6df33da1ed0faffd75c5ff26fa66e0fa67933b3ff2fdb0ec9fae98a7683b49ed1f5f74f626f92f4e3699b8bebafd33a6bf7bed1ecb31c691d9bed1f679b (by decide +kernel))
    (s 54 (s 148 (k 7 9 0x1bf4e3297ce3b6df7de996d27717d7dd1fd37da46d0fa99d8fda1f587a79b3fda0f4cb1bed3766fd43fc97527699967717d96ed3f63f46edfb71194f6a7d49e917df7ea7813665d4ce9be2cd95eecba43f6eec1f65b723b83ec467bd8f6d57a9388be93d7dfa66ce368fb (by decide +kernel))
    (k 8 13 0x20f50f26f4ffe9bd53c87b25dc0f61f5ef533b23f39d2db7fda8ee37b59f8efbeee5bafbd41e9bee37683d7de9ded276a7d4cda3ea3dbf750faa793712ed4fa79d4cda8ecef47ee63b4df47ec0fd47affb96dcff50fe47f98d1db7bdbef62fe79d91ea3fdef70fb90ebde88dbff61f45e98d4db8feb6e9afc6f6436fdb98ec5f64b6ddba4ebdf61ff31b87ec66e47af7fb4fcc68cd4db59ec6fd833f6c9b765b37e9fe21ebde53fa0f4dfea5b34e94623fb0f493a6fb70dbff5ef69bb43dc776231be92fc1f61f20fd8772dd8ecfbb49dbef5c3e93f7fe9c7cd7b17b53cf7d37da1ee57a6fa57afbb8bcabb47d997587e7ff41eb0fe3bb119efefbb49dbef56f44762f2aed1f639ba8dc9763341f5ff4b6d4fa999f7a779276c3d49fa1f4df6ffd81ebfe61d9e7cff69bb26d88f527e83f37ea6ecb3675b (by decide +kernel)))
    (s 58 (k 7 11 0xf7d90fa2f6ff446e47b69fb8d43d91fc1e90dc1f5ff4c6c53a8bd35dd1e88dd16d27b23f7fd07d87d31b99e9bfdf724fd17446cab719d41fbffe2fb7bd61c9bf7fdc1ee2fa83f60d9575473ff4bfe83f3fd9474ff26ecf3b07f49dc8ee37afff49e9ff523146e47693d49ea0ed87afff4ddc1ed830f6e5b75dd41ea4eebbaebb49ebafc7b6e9d2af90fcbf30649ea6e1ed9c6d37a79f57cebf60c5fd49ebaecab6ffda6ec8ed834b6c9b71db43ea9fd33a83b8bebaed0fb03d41db06dffa99f41ebffcd7687a0f6fdb (by decide +kernel))
    (k 8 13 0x117a41937a7ff45e9dedefab19bb2c765b683b26dc77507a8bd1ada6f4536ddb3cdcb749bf2dd6efcef5fb729b16eca7d37671b87edd74ab20ecf32974ffe79f1cfa97613a5fb41fa47df7a79b58dc0f527a91f90ea4fce3707b41ea96e5367fd45c69d49c79b7be9c6e7bb3dd90fcf751f68386f71fd7fc83f51da66c9b72db96e9c649e9e6e43a83a9ba79b41eac6cf3ae9d59dcc69eda66d27a79f37ec3fe07b0f963affb2fda0fd67a8bb4cd8b6d17a93d45ca5d4dfa3e9bda9747fae1927725b3cdca74e363db8edc87647f0fd90fc5ecdfe91f94ec87e1fb21f37dc5fdb7296d6f4ef47ff0fa0f4cf61f1becf3b0ff45dc3f653b07b7dda2f48336f4e3729f84da4edbb683d8deb6fe6be99d75ea67c9b721bb2dc5f56f2df4d7747db1edfee2fedbb4cea4651dca6cd3b29f49d1bd87c739ffb07f94e966e43adba63683b4cdcf6dfb665b (by decide +kernel))))))
    (s 116 (s 78 (k 8 13 0x121d83ecb6d07b0fd45dceee43b1fd89eccee1373dd99ec9698d3ba7f68fd95da6764b4c7e4370fb99ea6645d07b97da6f667e87d53dc27533e79bb5e9cfe0ff03d90d19b41da3f657e83d47d19b36eace95ea4fd9f659bacea068cfb3f537671b37dbfed07a8f99fa93f3ac9bd3aea0ed03637b41ea3e8cfc0f507aa5b92fc3f613677b92ec0fce3effd84ccfb41eb3f4e3675b4dd9bed03a75f53dc0f51ff21d92ecce84da3f643a83b81dc66e43a83f47d07b4cdc8ed67a5b87fa778a720ed03f19d3bc6db1cea6647f94f4ef20ecf3693d29fa0684fb9f503ea7b20dc57633a4df92cffb8cea2f4ef70fb67ebffd67b0fb65ec7e75dc26ce371db (by decide +kernel))
    (s 54 (k 7 11 0x27fb4df90d2bd92dc1f59fe93dacf906cab4b6e57a99d23dc76d33b0ff4cec0ee47b03f83d2db88d25d49fc9754f157533719fa6da1f51ff25d83eb0ed27707d2ac99b96d936ea3683d4dccfd4dfa474af677d41fa6e52dc96cdfe41d20ea6ed0feb5b37ea6e4cdac6d97b23a2329e53ecfecf333f523ac3b61e9dfd0f69bd95c83d61da4edef71fd73d1190ff2dd97fa0fd87707b8ad9df527e55f3cecc616c9186b62dd2ac59b49e957e8bb31a4be59b98ea6fd33a2db48c35b96d9df63b675b (by decide +kernel))
    (s 46 (k 8 11 0x75d37d2bf37eb3f4e3f09b3bda4fe57a93f8af9d667ea4f62b6758e3e77b45dc574efa79f37fa4ee5bb1da67e81d9ed8e68eec3fe23a79f83fa1ee2b68bb59dc87647b15b8aeb2ee23b15f88eace7fdc0e92d9ff62b4574f3687d38d8d74e341fce3ac3f43c51b2deb2fe4b33eceb72db40ebff64b709d67e9bfeabacbb92c75b38dc76e13b07a5ff09d81c6ff91db76d376cfd3bec566efc26ca3a8bb6ee94765bf1daf3759dafd23a6b4bf5ef22f60f72db45ec268edc56ce3707d88d2df88ecb7e2b723d8af907d17ab7f37c51f67c65b9eda46e0fa4df6ed3d8e3a55ba4ec8e67e937e2b4b6e1372bd89d15f87ebfe9edc76cf368fb (by decide +kernel))
    (s 142 (k 7 11 0x1075ffa8389b679907afff8ac71bafea2f567e2d9ff699d90e8f6d17a99a9be55b87da3f503f55d96c93b84dcef4c73ff52720fd336b1b28ecc7503719d3cda2f503f21d4cda2f533156e1f73db45eb77517f0fb0eea3f4bf68ba13715b32d96f613e9bf4cea0fd370b6d97a8ba63a9bb95eb2fe57a99b7fe90e4dd8b6ce368bd3bc77d45ec3fe4bb43b9edbaf633683b8cea9ec9b675b (by decide +kernel))
    (k 8 13 0x5a7503e81d4cda3f533466e2bb59b4ced6e98d997ca7a8bd4cd4ba0f6c3d16dd17e0fb07d8afdc7e23516cab741d87fbfe45ea6683dd6e65d31b41f94f54f675b37ea0f533731d83c5ff41fa67c7367fd48fac6e83ab3f49fc274f3721d45fa3e8ced676634f6d4720ed3364db3bec675fff23a2b22f4bfb21dadd3db4cdc1ed07719d53da0f5ffe65d48c51a4772bd84fbff46b69bf67dc8f5ff22e7fe8d7d07e71937707b1ed9d6e5b671d48e93762b24e5ac55d4dc81f40eac648d9beccb75fd81fc3e37fa96e47655d43e9c6d97a81f47fc27527693d40fc97563691b32dc1f537296e5f6ddb (by decide +kernel))))))
    (s 110 (s 83 (k 6 9 0x22f51fa6db35ea774d7eb7b6deb868bd15d48dc7ed036b7d91ebf68bf9be37ebded5f6f7dafeb6ed6f45e8fda36cb7a6df8decf646ea8e31fcaedd7b0f817466e3f687b (by decide +kernel))
    (s 77 (k 7 11 0x81d81ebee58d9ff65befbf7de9ffd4b673d4eec8edf7f07d9ddb2e40db3ee5bb29da1fbdee43b03d92cfbf58dc5ecefb4fd8dfc0ee53b17a5bf039f7703d41fa96e9fa8fa07e81b91d9bee07acfd83d9df60ff2ff7bd09b81ecaf62bf099ef66fb48e9e695ec57d1faf7f1bda3f60f723b92ecb63ceca74bb709b97dbeed27693d8bd2dd49d2fb83ecefe071b7e0fb038e36b5b81ea2ee57b1ba5ba83f49d2fb8aec5ecdf687b (by decide +kernel))
    (s 71 (s 50 (k 7 10 0x103d8bfc5f613a51a2f40ed03733d8ad17f29fa36e07a5df39e977df773bd8bf9e6e0fb3bf1ce8ffe47f03b40dc27607e5391b6cfb91ecb69eeb6fc734b7523eb1b67ecf7ccf1b646dc0ecdf68bd87fc8767f44ee27a8bd29f9a750770fb8aec5fcd3f07b9dd96f4e31a7e0ff17d7ddcb6d17a71d38e976e27a8db8bdabed6f6dbd63ccfd81ddbf60f14fe136e1d3cf9de67ec0edf7673d38c6d8df693b (by decide +kernel))
    (s 131 (k 7 10 0x213a93f99ec8e63cfbd9adcb6d6bacff91fc0ed9fb33f96fa2f677719d90d2da774bee77ab5f91dd2ed17a69f48cfdb94e977d1b42752768dd55dabee13aafd91e9decab723da4fbef65b715d9dd9a6e47b3b8d3b23d58dcb6e47ab1f81db3ee8fb33d35dac655dc0f507b43a2b72990f717b (by decide +kernel))
    (k 8 13 0x11dd81fb6f67736f67f4bee27703d45cdbf65ecbee7743ee07a5df58f92f527679f58e9e7cbbf13d46dabfe43a8da0772dd8afac634d8d6d17afbf6decde87fceedd7aafb92ec5e92eb3ee0774fb45ecbf6531a7e5b6afa83a93b89fabf517b3bb87d94752733e81dcf6ca76ebd25ec27deff0fa47717d37ec5e58eb3ee47703b8bebafdefb09f87d23b98dcbf61ff17997b09f4eeac7e2b717a476fbb81eac7e3bb3ba473dee43b2fd9fdc56df3a9dd29dbefd57af7d9dfa1ed6b6abd45ddcee43b47f9fecbee43b23b2cf9e750f1c6f0b703d7ccfbf92ecbe91c6fb45c91d5adcf6e27677b84ec5e4ee9c6d3ba6d853681d5afd5edf3b09a27efdd57ec4ee674a68bdad7677f0fb27dc8f613f13f38ecbfe5343ee2b719b (by decide +kernel))))
    (s 65 (s 69 (k 5 7 0x83ecef61f669d52c7ff3cdc1f4d7f138d3a8194b1e6e2f677d27faaed1bb3d8cbe5fd29f97f677f3dd81d996cd36dbb (by decide +kernel))
    (s 55 (k 7 11 0x9ba4dd2af9dfce370fd58f997e2bafbb8ae90f493e6d963677b34ebdfcab487503196e7b691b3bec6638f8f75c3107643e3fb48f9df6531c6ccb687d1efbee36da4ed63b19a2fe53f36c4dd57cafdb0dc6655e93fcef671b4edb876534f7d6fa39d33d92632da9763370fd89d3df24eabf627e67b32dc4f6336f7d89c03ba6d8ff567653d2af967d3b64dd81c41f26e9ded0f68db (by decide +kernel))
    (k 7 12 0x2af65fb0f92764fda4eabf607066e9b6dbd32f96edb7ab3b46f99f51be8193b709ba9ebee52f9c74bfa7f8db707f33eb2fe53e65b7dfa4eccfa87f8be97e1ffbef627107ccf681b7de9b6d3b645b52eac7d5736e6dea76d6fadba1336f4b76a5d7bcdb93b68db23eb8689ebdecf3acbf7bd07b9fecee81dca75b7f65d97dc3ecffb6ff32f9de7beb6e46dc26e53b3ff87cf7d2ffcbedf7693b29d9574efe71f1ae9df4db6a3b2fec0e9ee97fe77f17a3f6dbf55d07d2ae906ce321ed236b5b (by decide +kernel))))
    (k 8 11 0x3fea2e46ea2e37dc4f5f71be46fd4f67fb3bb89fa2ed6f647d95ec3ed3ba37a1372fd9ffcd753b6fbb3cea2ee27b2fd17d9b764366fb49dc875f3b29f89dadfd17e65d94fa2f62b44f65722f48f41ee5365db48ea2e7dc8bd23d997657a77b37dbdecdfb09d7dd2fb7cc9dd39e976e57a658ab729b3cda4ece3679d2dec3e58f9e637d9b756be79d38d03f38e98f637e6fb3bda96d0f70fd81ec8f61f679d99dc4f6071c7e8366fb94e9e7e27adb8cb709b49d8ff54740f61347f4ffedbf8bd94ee47b0ff9aeb3fc7fa6bf91dc0ee7bee1d91d178bbf13b8dec5f4a76dbb37da36e43a6fd49c77d43dcf6e87b47f49fd0f62f713b95ea4f597f1ba5371bd8ed9e76431e7527687a77721d8bdc3ed176b3b (by decide +kernel))))))
    (s 56 (s 146 (s 78 (k 7 11 0x29f4bb1d7527653d3be9ae90c9bb40d9df63faa7f67e93fe43e9bb40dc3f537a69f90da2ee07adbda4ec0e1ffb3e2eda4ed1f66fb55ca5d83eacecdfaebd8ec99b47d9e6cefa21f29ea66d33a77d52d95ecefa99843a9bd3bd21b26fa96cdf6a7d29c55d37dcee20e86f54b486e2f703d8cd07933681b1feabfd3764761371d983a77d60f90e12d956ceb683b (by decide +kernel))
    (s 142 (k 6 9 0x267a6ff8fd2bd6dda975334bee63a6df7bd99765fe87d8cdc0f537b1fb20dc0f63f1b7d33e79ba8da6f533a9b84b65d8eb74fd4dead6e77b1fa071b6d9fb03f87ed3ecbb729b (by decide +kernel))
    (k 8 12 0x127a81f3bed875276f9bb6ebdf71bea5b48d11b8afcaf51fe9191fb3fd48d96ed0faa591fa5db3bdbdf4e7b13a63af7b83dd2f657693b94dc3f59f26f497641d49ebe610d9dedefa81d4cca5fb2dbdf6a376dd6dfa4754b3dee53703ba6d9b7e13b55fa3ed16e9b3e7df7a99b4deace2ef8574ffaf7d90d886cefea5ba0dc8f58fe6d9ffb17a3f66dd81fbdff53753d7ffa97643f03b84cb3d36ca5a2374fb60ec5f5f3733a33765b2aea67e231b7defa83f37ea1ed4b751b49eb6f527e8794b717d43cab94ba87937693d43cb3b2edcbf5ef447cdb715b2aeb1fcb748753767fd4cc9b8b7b21b1ad9ff527306df3a55d2dc43b60d19d7cfa9ec6ba9bb88ec1fcd3aa79f3721b1ed96f487176ceb72db (by decide +kernel))))
    (s 78 (k 6 10 0xdfa99d47da2e2deabe65c83b47e9a7d87b179fff0fa63683d52da3f46b1a754b5a6d17a41d41dd4ecd7721b45ea3e57ea0ed1faafd41d93ed27aab957a9390320ec83713b4ced5759751ed8729752726641dc3f63b267d1f679b (by decide +kernel))
    (s 142 (k 6 8 0xdbaa5d37dc2684ea6e99dcbf5b747ecdba87f6dc87d36fa9ed97546d07a9b9174cf627693d6dda1e3adcff62f32f6076cbd7ddda76a736fdfb729b (by decide +kernel))
    (k 8 12 0x47e917cefa81d47da6e5ada9e2cede7cabf47fa8ce7d49d29b4cdd37533b59b43ea4e20f9b6dffab5b4ce9074db6b5acb745d99fbe7e27b37f9dcffba7ed37eb3b31b97dc56c6baa5d1afa1ed33a6df52d47d98ea67c7b665b6ddca6d37b1bf43f8b750ff45b83ebaf51722f48b6cfd4cdd66d27b33faafe56cd3713d4dea2e35fa1e7cdd3f56b486d4fadbb98d9d6dfb693d4cc77d97ebeecdb6fbd52dcbf5f7ee5a676a5daafd667cfc7edffb31f8bebe6df3b1fb8dec5e7fd17d7cfc5f583733b7cec7ef27765b23ea97d37a6db41ea97df7a459331b6c8766dd43fd2fccbaffa5f707ba8d9a76b34cfdfb2966ded9623c41d49eb06cb3a55b39d9b6e5368fd49ca5a8faff9f7e6db8ad9a766355750fe2db95ed67c8fb21baafa675b7196c7b721d4cc6fd45f9aed27a99907edbb83e9fe43d936ceb72db (by decide +kernel)))))
    (s 70 (k 8 11 0x159d65fc7f5fb683d99fc1fcb7afbb96dccf56ff71f37e9d6df3f0fd8afa2fe2bb31b2ce956e6b65bd37ea2ecb7a41b91eb2fcefe838ab703b9edadf5ff4b7d5f29f49730e8beadecdf1aed07ac3f28fd9762f6c3d2cc57d1bf8b637dca6c83713b45ed374ff651f29ebaecdb29f54fb15b59d9ff5fba75b96ec7ed33a1ba9ff1fd73c73b91d3db84ec8fceba73b8ada0eca3b65d99d9a7533f3db84ec56d1f6dbb29ea675076b3967b2df59ec6edcfb2d94fe5bd7de9ced07731b72e9ffd4fec388372dd8afd4641e9d6e13775b53e93fcb712e96e96f54f641b2bda0f54b6a3b (by decide +kernel))
    (s 126 (k 6 11 0xa6edc7d07ea3d41fca6df7a93f36dc8754fafff34fc7635d9a754f36ed17e938eb68bd34f837537e939f3acbf20c4db9eda976b34876b3f8db8adc774eb681b94e9af53768bf40c8f947a67d02fd3ee07ab5b6dea8e73f9ced07699b (by decide +kernel))
    (s 54 (k 6 8 0x26751fa938af679d53e906eb3693d98dc0f537f25d49da96cafa6f90723e20e9074ab32ecaba73b49dcb6d37b1fa7ff13d81cfba5b6ffd7de99e51d9e6a8da6f5272c6df7b03a5371db (by decide +kernel))
    (s 142 (k 7 10 0x73d4ce8dfe774df51f26628dc8edf7a9bf47ccfb47ea6657fa674f36fbda8ec26eeb693d29ea3e40da662adbaecabb23f2decde4dda96e53a8bd49c75b4deac746370fd92d4fb9dec8ecf369bd9dec5e47da6f54b6b1d59da06dffa83d40ca3b41eac6d67b4fa471e6d3363db4dea6f4f3693d41fac7d27a9b9071e6d3362db (by decide +kernel))
    (k 8 13 0x1ffacf99fb21d5ad23bb2dcef5334d6d9fa81f4cc55b58ea064cc63d35ea8e67d8ff48bacfb3cd957507ef9d3cda66cd376db47ead760faf9ad76afacb58ee47b03d7cd6bbc6ecff62b74fba6dbaf59f4dec7facfd47da07c8368bd3cfc57cf3ae5b16dd66cdfa9393724f643a5394726ed1f206c5fb4fd5ad21b4cdcc6cffb25f02ed3fd076cfd90c7f917e938eb6ffd4dfa3e34fbff537e75b63ec567cccbd67da4ecf3675d90eac651c83b53e91ecf3a55a1332ed3374fd41f9374d3aa594baa3b94dbef6132c6cf36dbd58d6599720fd37acb8f3699b18e8c766367fd84da9f59fa9bb34d9d6c7b72db (by decide +kernel))))))))))))))
    (s 76 (s 126 (s 128 (k 8 14 0x51ec7fdcf21f5474eed7fa59d43da2ed7faa38db73bd21fa56e53f33d9dd4ffa8ed67e6bf1fb8edc0fe9fa89927a8bb97ecf752769db9deabee3343fe1fb2fa3766fd89db6ee5fb13f94ec7681dc7e63da7769baafd45d4ff9adc7f54bb3bd59dcdee5374fd8edc0ee53b2fa0f713a43695d8ceb6ece3b75d44da7768ba89baadd4767743e52f996e3baa592b745d8cece63edd3f667b3591371db26db6f4f7a9193b765d32ed36e73ea5b34dc0ed4babfa27e67d4ed7dfbaed46e0771fb99ec0e94d03d37d91f513296cffb29d44fd36d4b2ce6ddbd6e43a6bf52fc87503721d40c81d51fa96e67703d59d03da1d7fb87e9fe51dce751b6dbb73da574b3b1392b236d5f717b (by decide +kernel))
    (s 140 (s 144 (k 7 10 0x107a7594fa6dbb2ecdfcb371fd97ebe768f6a7b52ea6f6ff737a8faf9d8fda9ee9f747d96fbd653e987d4b717b7cea2e53ea97d17a6db34ea961edcb6e374ceccb73bd7aeafe5aea7641db1f65befff8bca7ba3dd3f6b3ea7daadc7edf3b55facea9765b765b99d9c6d03b55fa6c75f8bea07e67ab3b4edbff67b67db (by decide +kernel))
    (k 8 14 0x40f513b3198336fd8f51ee07b1fb57eb1e97dc6f4bfe8b927adb8876dbd63d47b94da2f6eb4a7723717b8beacfe075974e736fe6fb03bacdca75f736f713157cd745ef2366db99ea4e57cdbfa8ec77ccbe93d57c7db95d95763b197dffb13d8ed9f6e076e7d6dfb9f58fb1fb95da8f6a3b759cf713d57dc5ef0b681b41e967db7a8f8abab3f59eb1e31c45ba3ea1fcabe81b41dacf62feffd8bcdbb53dce76674f689d996d8fadb8aba9d90772fdbafc5fd5fadbb53dcf762767dbb8da7757fa9df12c9dd02ddb6e63a75faadcb74abb45b37ea0f48f687d6dd4fb98d936d4ba4d8aba47d52da4ed47a8b87be558d3665b5febaf6dbb13dc0dceed4fb1fb34dbff72320fe67b13b81dc3f607abfb51d13d99da4ed136f9b (by decide +kernel)))
    (s 122 (s 74 (k 8 11 0x113aa7f2fc7dd46cafba3eabfcff68dd6deb6f72b629b4de997c8fa83b21d8a76632aeccf71bd90ecf7c9b663d98e9a60edc6f51b729b6decc7ceb65fd26c89b45dcc767b45f4eb6ffd9ac839136c1ba7ece68bc8bdb6d1db81ec5e96fc5f51771fd39d4fa37729b2cecb7d1be73d55d9d6e6bb69da5dc77e3fb0fa73649d46daae44d9b6c57a65f45ec6e46da1fe5bb1b90fe8b8db693d98ec6e26d97e41da0f4afa8db39d90f63bac1b35ecc696dd67663e43a376a3b43ea2f6f3e6db52d8ff49b45f637236d4f661b (by decide +kernel))
    (k 8 12 0x4dd3ef9fe5ffa4f66b17e51daff6b3e9df38dc5f57fe9dd90dc5f57fa59b44ca3b9bdc6f637afff5fda1e9aed06c8eca6d7ff17b98e9b7723f1bd83d31b26d9d751fa4dd41da76cb366bd4be9d7d7f69df38dc86d1767bd3ed21f36e9ee90e927e1f1f6d7f735d51dcf7667a7bd8ddafed474f76db65fb87ecafd47a87a376fff51ec868bda9ee6ba89f22fc6f61f5169dec7f5ff703b94ecb68bd966e37a8b8fb4ef53b64dd96ebffe63e65b30dc86d076b3b3eed6fce3a97fa7ea0ee77659d94e9c6e6f733d9dd47d94d03b96ecae53ec87e634cee9bb31907f75d53dcf6dff71bb7fecefd13f5584bf69f96d21a43b33b90ea0f51f226b1dd0f66fb7fb25d9c7513186d474a6e2f6dbb (by decide +kernel)))
    (s 152 (k 8 12 0x105d7ffcd695ecd663dc17667a87b7cdcd76571d76377139b7a8ba1ff1398f733d95d33d89dbe6e5b21f50fa6db7fea9663dc7ecd36ffd43e97fce34afe77f0fbaeeacfccbf3df7ceccee276a3d31fd7758f697d5ff98f4abf13d33da9636c87b59dc7ed27671d82ea9ed83b2bf36ea0621e966e376dbb73da1f51be839ffe89d3dc7591b2ae25dcd75ffb2bb8edcdf513e6d907aa5b44eaaee37b51f44c61a5b739d39c83d43c61b46eaae36dc7ecd36b3d60fc776274b6e27b33a3f66dd45c67a3bb2df33ca3b1eea96ccb667d32e9fe52da0eec7a4bd36c47d2ff9ce1ed9c6e57b21b55da4ee37a73d8dfc3e49e987cdb227e9f2af4e771fb95dc6f63f1363ad3da436e7ba7ea2e3af9fe32ec1f51b673b87edeea7cabd32c73b1edc6f5b7e73d95db06d5f695b (by decide +kernel))
    (k 6 10 0x103d8ffb3f5835e7c9bae7a374a755f6afd24db062cd9f6cd34ef677a93f40ea5673ddb6e07b45b95fda754fb29b4ad2bf73fda759fb3ba53703b8dddb75c33e7d2baa7a57f45d81dca6e07b39b8fdcb752740f657f69b45ec0e97ec7ee5b4e6e27689b (by decide +kernel))))))
    (s 140 (s 124 (s 86 (k 7 14 0x28fb29a4b47f647acbf8fd3fb87d3db8bec7e83e9e6a8d9ff67b72db99ed87e3fac7a674bf597f51b96de06d0fb2bd49dc0ea6fd3765b66df9fecb63fdcb769b486e4bb03d96dccee3f24f4ffb23d90dbfee47b03b49ea2f52740e37dc4ee7b6e1b5feb6eb6d13a8fb2995f72fda8fb2ed5faffd43ccbf06dabf59747e1edb2f697f3f90facbfa8d956d3b4f6d7fa4bd5febeeedb671f9eeb2edf7ae1b96dcc6d27aafa53b25b7de997443e4bd7dc6df38dd96ea34cf48f1c7e536bfd38fa26e5b6a5b (by decide +kernel))
    (k 8 13 0x47ea9e6de98f4c36bfd53ca7d6de956c9b675b53eaff49bea5b36dcb6e5bb4d9c3ea5a43e8fd41d47da6fc4ee27aaff81d33a3f486cd76a5d3cdcc766b48649e9b6d7f69db70e9e7e9bae1fa6ecc6e5f6afda2fd1fe2774dd96d31f6dda36cabacbf81c8dfa6f98758332f5c3a69b2ada37e7b725d65d3df9eeb6e46d9a754f63dd51da9f47bb29b43ea1f53768389b6a5b96d996cebabfd96da4f557ea7947aa7a5b66db53ea1f5b72cee27affd43db6e04d8bf54fa87b96eaceeeb661d36c71b46d9c762729f65b6a7d26d1fb26ea0fe2740ed3b689b (by decide +kernel)))
    (s 144 (s 158 (k 7 10 0x89ec6e59ec0e67ddf76636add59fa2e56e9f63fdc4f517ab3a376e1ba3db8764bf1bda7dd36d27b31d98eb6edcf74dda7fda76c7ae1fa6dc96dff73bb98eb8670ecc65ada7681eb87cfb735b81edf760741ebcdacf5fff0793bb81f70d1bd21edd6d3b1f6e8b40ee9f765da7fc1fe67723b (by decide +kernel))
    (k 8 12 0x65ec1fe0751feb3a69937a93d4df996d9fb458e36a5b80d8f75635176ebec7d59cffda2d9e6eeba79f40d1b87b6a5d51fa0767f71b8db701b3ed9f74fbb35d3efc1edcb6a5d2ccb3b36ebd7cb3eb3f7feba641da2ed17b35da6d1fa671f6dc3707d8bebd6e3fb43fa3d33a6b717db0fb0f66b647f7ae9cee4b755d8be9a7deb496d87a4ff81eb0fd03ab38d767bb53d35bc6dcc7517acfd59fb9f5176ffbb7edffe2f40ee8f761da9fc06e9b671b4eda2f66fab3b65fc975276fff57eb2e83dabf68becbd8bd4db81da4f60ff03a67717d72d55f9bea9e8bfd16e3f6adba6ed8fd8753f64bb2bb67ec6ed676b1d63d91f69bae9b9bcdbb8de9d7e63f1fb7ffc5f667f7fd61d17a9b68bd2cc47d32db3ee07671d36fc0f667566e37b17a63671d1ee996cd3717d23fa96e0f72db (by decide +kernel)))
    (s 114 (k 8 14 0x4cf62ff1ba3bb45a476e7f57ed1fe2768dd9fecefe5f4cf62f751d9ed23b73ddb7667b3db89dc06d67a7195fa7db91edefe27b33b49e9f7d476cfd91ca3fc6da76e27b29f94ed56cefcfee4badbf91dab6cffb37f43d37d43d75b4de9ee59dca74c73a63fcafb4becff653733d5aedeea3c6bb92eceee476adb3eea275c369db9eda27667aa391333edd3b29d36dcaf5d34cee7f72db32eacf567b4790f657d92f9f6d134f6d97a89f67ea1fd67196d4766fd89dc76e0774fd9fca3d8bda8f647703faaecffe4732ecfba71aabb3ff43da8e49dbeee7bae9d89d7bdb3c79d1ef9f6d3b4f6e476afd81eaaf55f713b8bdcf755beaddaafcd69ed83b49ea0fe273a6e5f707b (by decide +kernel))
    (s 154 (s 109 (k 7 12 0x45f603ef5f51ea27653747a07643d3dfc0fd272be92ec0fd574a6e07b47b52ea4e9fec3fe3f6afadb67db3feabe44ebd7dff703a07b33b38ec3fd4fa71afb71fb53ebfe7afc7e81d0fd4bcafb34ed16b0dc3f557701b46da3f65f1f7487665f8feabe3dda4f63f3feeb3b47d46db076471565fd758fb703b9edccf5ff29751b45f69f4dee0772db (by decide +kernel))
    (s 99 (k 7 11 0xaba8b997f03a07b47b94d09d49fca768f40ee1fa6dd34dc7fcdbb25d58f956d2776db3eda3f4c3f81d34d31913687d45d0fd9fc43b81ed1eccb73fd1efc0f6c7a93b2ad9f6e7b73dd81ec7ed1751f607f09b8fec3fe7f71db18ed1e26fdb74e3703d65cb3b81ec2651da36d13ab1d32d937d1b2c74cbe3dba6ec0fe8fafbb99edb7d9741ecdb72db (by decide +kernel))
    (k 8 14 0x4bf57f4bf55f206e77a87f44d1bd37f9f6ce3b7da9b47680eca6abd2bb236bfb8eecb67fec3ee6fb01a77759b96eba6d47b1df5fea76d5fa55d4edcf6d0fb3df74c43b70e9fe9efd1ed036ffd43d3df8eea7695cff97f6e9917703b30ea1fd1bf2dd1ef8af50fe8db32da8f57f277d1b226d3ba9395f1f6d7faa399fa65b43ecf7527693d67dd5ed0fab19471eee47ae9b81fb2f6afb25b81fd876476ffb60ed2e9fd2da0f6ffd45ecef5830fed2721ed3baa3b92eac6e1f75fb94eba7cdfacbf1ada27607b2db7ad9b7eb3b09d51da36d63a93f3edd16d63b5ff91d37a4b40fe5bb53d8ddd3f62f47edff74dd3efa7694fc3ee576b3b (by decide +kernel))))
    (s 184 (s 64 (k 7 11 0x7dd70c6df5acadf4ed17d97eb6e3ee98ed47a798dbe9bb49e9f7db7b2fb8bd7bba8dc5f66ff17d97dc06d27aa59d3a9db5fe9f6e57b039c3689d8beab6cff747ba6db6f5ff5b681ea76e77b03f70da6f5b7b0ff63c55b4ec7db9edc3f5cfeffa574bf657affb65f9f754724ed8f689d59ceba7f2b74f3f01d51dc4e3ddb9f55f703b99ea8f6a3ee7b80eabeeabaa3d9cdc7ee2f71db (by decide +kernel))
    (s 54 (s 109 (k 5 7 0x9dea3625ea1fe07eadb81edb67adc0f67ff2db3aebffd1fb37f81da4f61ff03aa3717d9febfee6ff2fa0374db (by decide +kernel))
    (k 8 14 0x12dd73cf5aaba8ddc6fa77cfbb8df56dc96dc3b2bd9bd519ff69bd52fc5ee9b733d7fec96ecff59a274b6cfbaad97ff3fd4ecb1ba8ed3658ecfee036ffd65dca760344ee3b703b99e9875ffaa3b8eeb2fc8fb25b67dde6cdfa93a6faffbafdb3f54bf6bd7fdc7759f33f5cf296e53b47a1fb53b30d0fd67da4eea3a8bda9dac74c36cf9ff779b73eb3e30eb3e49dc976a3f03f89cffbafdcfee03aa7a2708f547a87f46c8987f779b81ea8f54b6ffabf717b67ea9649d03f7aea97e2ff0fba6eda7e7f4b674e9bfe3ba4796369baa371f9ff72bb59db2f60fb3bf49dc5f54fa439133fee034ef5f740ea3dd36d17ab3db4fc0f677536ea36a5d3dea4ee1fecbd7fdcfee3b6a5d7dec76dffb47963b3fb2aea9683d996d27afbd7fda26e5b6c7b (by decide +kernel)))
    (k 8 11 0x1bf55ba93b94faff55b276a3cffb43eafe67e9bedff45ed27acfd81e9bee67a7d88fa9db49dca6efbb478dff17b5ae9f65aead748f69db7fdaced6ba55a8ff2fd46d03927496e3fb03a7b66fd7fcadf96db1ed27b099eb407517b01a7b3fecf7701da6fbff4a34f6dffb4da5b1463ddcfee7ba55f3ef98762fe8db59dccf6533aedb769dd52d33f87cffd8efad6cffab59fff4bd52dc5ed6ba69d52f91f5c33fed13e9db43e9ce65e9eed5b70fd7ffa4e2af9f6d67665d70ead7c9b67fd81fbff5976adb49e9f6d8f645b (by decide +kernel))))
    (s 194 (s 64 (k 6 9 0x89ec8fdff39f63f3ffe57701d70c6df9fe997e3b707d9eecae7fdc7ed0fafff51c93b63dc8f60347f5ff6dbb8eeb9fe0fb0195f717b (by decide +kernel))
    (k 8 13 0x81e9d684ea8fe07f1f87baa3f91ea275ff73db6dd8f7637e6fd18f9ce57c55b59d9f6e07b03d57d13f37ea2fd0f6a3967667d81fb1ecffb3d9cfeb3d8fdbffd67a55f80da2768fb4df8bda8f55f48ee076dbb46dd1f6fb0cfcbf3d681ecf6ce3a7d91b496e2fb3dd7fdc0fd6be8bb4edc97653b03db2dc0f653ea5dbedc96d3b733d80fc1e73fb1f5976ffd49fb9e91eb9e46dd16dffab3f7feb6edeb76db7aec4f5d33ffd97b51f7ffcaee2f2cee8fb65a5fb2bda8fba7dff6cbb63de374df3ffd273ff62f407deb6dbb9feb2fe57f37a6facbaa36e9da2fc97ea3f01ac7afba8f723b89e9efdff45ee7fb51a47b25f7aed8ed37ab1a7f745b94dc0ee9b6e7d95ec7e7ffc4f5134ffe036b3b65ebffe7fec7b9cea2eaceccfec3b39b4edccf673306edfab1f9fdc0ee3b66db (by decide +kernel)))
    (k 7 11 0xe7d87fc77e37b139ff6cbd73ed1ee3f3ffe5772fd9dea0f50fe79a7f751d95dbfee5faffa3f72bd7ffa8e49db1ee7bae1f56ea8f627226caba65b57c6bd89ca38f771dba6ec7e67ea7769b73db9fec77e7fb3db30dd6763fae9b89d1fda6ed4ee7f4f6cf76ffb81dc3f6034df6a340fe9be55d9edbfed5fb4df2aecf6e5f6dbb (by decide +kernel))))))))
    (s 112 (s 122 (k 7 13 0x139dacc6fd7bfc76e3bb47daedc16cbfacbaafb91b2cd65dacea5fd3b671b90dc7f647b2bd99d17b2cecc62cecc690fe4eebbb3da43f79b43e97fcdf4aee376ffb3deabe24e9becd7aa38f75e7643f618f365fb37ec77e37affb4be9ee91db2ecfba45f2cc7dd4ec59a43683b81dacee67afff9eecb68dfbdf67b476e076f7d96e9b7cdfa978c3e7595b64fd38fa76e37effb36ee4641e966cdba97f38dc0ed3bb2bd56ea0e8ddbdee1f721b90eafe90ebef64bf31a435e6e43a71f41d69ba3d9e76434cee2f68bb (by decide +kernel))
    (s 86 (s 152 (k 6 10 0x87ebff68744ed5f3ff52f32ee3fa81f8bdcaf62f44e8fecfe82fcafe2f22f4c327689ecf6e436ffb59dc8764ba6df59d3dd55cfbd37d9b74ff2fed2773dd45fa3665dc4ecdfb13f57d17b46ea4f55f536e1f6f9b (by decide +kernel))
    (k 8 12 0x5175f3b1ffa0fce682dd776bbb39b36fc0fe67b1fd7ffc0e36dacee67b17963a7fd9cdc7edcb72db65ec4e36fc0fe07b13f59dc76ed3b21f81fc5e87ed46e3bb21a6771dd7ddacf63becbd81c71f90dacf4fbab3fb0dcb7513733b89dbe75ffb03aa7ae59f3663b96ecb760b396e67af9b38ec86d67721dadeafe8efa26e43a71b40dc7eeab6e5d7fd23f8dce5d7cd1fb82fabf673a59f44c6fb7bebff4dfe6bb2fdcafe43b1fac3b1ff90d23b65dc8f63f4b69ceacfe43737b81dc0f51322fe73b2df72dcef607e59d96d219ff6b3baeea4fdffa6ff81d967e43ef9b89dcf6dffb13a1f47f503f17b58ec5e55ec8e9cf9b7e7b44ed63b09b72dc4f613f53d99ea2ee27abf8c366dd37e9eecfb2c6e3fa59fb0d39f9edbfed6767fd9ce9b6e27f65fb0eb2fcaba65f49dc4fe7b67fd2ce926cdb1d6df3725b (by decide +kernel)))
    (k 8 12 0xf7d91eb2fe8fb13b81db974ffb03b82dbef5cbf2bd89d03b81ec6e91c81f40ec4ee0b769b96ea37d3b40fe3ff139f366dd91ec3e89ccbb84ec8f6133fee1f28f50fb39b58fa9689da4ed8ff13d9efc87547e75b72d9b74ab4f62cfd87563f89b65ea4ea8ed3636f936ef36b1d9ed3bf8fcb1d9cecf6e276e7a0b70996768dd96c4dfb2fc7751b507e5bb21b30dbe76c3ee5d7cc8df12dcb7643675b38dc96e5bb2dd90fe27ecb75dd8bea6fd1b71daf3681d96ebfe51eb2e8fd0fb63dc7762fe6df82facee3fa8df4ed0ff7feb2e49d4df59ea37d3b4f6e276bfd96fc7e8bdbe6d13731b (by decide +kernel))))
    (s 77 (s 154 (s 70 (k 6 9 0x587613b61aa3ef9d94d9c6e3faafa53a95b59ebe644dcc6e37b03f92eacfe0f73db96ea27cdbe95f51ec0ed2ba6df59dbd6e0fb23f7becbe8fdcbf62f71fd8bd61b48d01b (by decide +kernel))
    (s 62 (k 7 13 0x4f762fb1fd49cafa4766dd41c07b80fd46e7ba6bd41d17d57ec8eea3701b24dc8755fa83a0373bb38eba62ae9b638f936e7b1575d31b7d6366dd52eace37da0e80dc96dd3b17da6fcde80db2f643ae5f80dceed83ab1a4b751d7fec0e74c6dd94f9c6e4b6bfb43e99fce720ec87751d7ffc0e90d03d2bed77e07e6ff4aeafecdbeb1b92db1f567b51f9cec96cdf669d60c55907701bb0da4f4dbf03f63c91b (by decide +kernel))
    (k 8 12 0x103d2aead6bdd07baccf9a13a959d3f2db34eb3e80f997d67a73f40c65f4adb3f603e71b81eacfdd731e1ed01d44fad6e7ba89893b01b4ad8b6cd3a6f84ba65b37e9a652e996e03e81d32fa56c7b68bd7bec9680ca5b2ad936e3b701d92cb5d7aeafed97b21b67ea3e5ad23b83dc0f57faf5b8bdc975eb3d752371bb80e91f6473ffd97693a2fb1fa0fa93b7ad25d7ff98f62f703b5fdb1f597f01d52ec96e076b5b8bebdf497f03b37dd76e07b29f4aec1fcdfb23a076e9b96da2f5ebee9913ee9d58dbffce3ab1a4bf03b7beb3e32ea5681ea2eeb36f7d74dc06e3b66db (by decide +kernel))))
    (s 182 (s 139 (k 7 10 0x203b31a63b259ff66dd44fc9696dc8f66723759f41ee97aebb99ed7fe0bb2bb34dc7ed2bb31f40ea3759f1fe91dc1ed13a81f82dcff4f3f25fa5fc06dcf6ebd8feab7e03a7db40da5756341fe0b497e0bb31b46ec06e476afb46e967d0fb25f36dc174b3effd52c6db45dca75f7f29d3cfca74db723bbcebfed2b6f5b (by decide +kernel))
    (k 8 13 0x3af653a939cf41ee37b1dd8dc87b7fda8f65bb1bb7ffa0759f5865ae937cb3725d5ff9c6e0f6cfd52d29f67eabe91dc1fe8bb3df49fc8e82dc8f63f41f68be6db49ec776b3b1bb7adc77493f1fb99da9f5eba67b31f95e51dbfed2b72bb49ecafe673ffe0ff4bd41cfff9dfb2e9eeb9ee37707d9dd25d49ed06e4bb3bb7fdcaf657affb60ed07e77705b8fda274fbf09abbb39f9ed01b56ec6f60f1b6c87f09d73ec1eef7725ba0e9c659d07fa8ec16e5b723b32ea57d63f25f8feb9e82d3db8edb96e3fb07f61d2dd83ea4ee47707d49fc17677e93a9ba71997723b91ed4765b723d65dc76e13b31fa9fcef527576e67e49d28fd4fd67a95d7bc71baedc8ed0fb2bb8fdbfed8f73bd94ecaee0fe8dd94eab6ec7af7f82dbdf4e3eb3a0f723b46ebdf55b66fd91fc16e57a93d91dc1ee3f6f9b (by decide +kernel)))
    (s 161 (k 8 12 0x90ecbe83eb3ed8733f5cba6dd31fc0edcf703dbefc5ecdf6f9d9dccfa2f3e765fecf9efecbb8eece764bf01a2f703b81ec5fd5f701d2ae9b6e3fb2595b721d9edc5f607476d5faa3d2bda1e21d9b755b246dcf681b7dec77603721d90ecb6e0f6bfd5fe93feebb21abf506e2f725d80ce7b81da96df7ae7d81fbdf4e741ee43689d9efb9fdf7476e57af7a0f40e8fda4edf3aeba43ac79cbb219cf6fba036f5d7dfbe75ef6e7a1373fd84cfba2f693d3ff9cf4ff2bee5ba71f9eec86f23695f90eba7e7b3d6addd2f62ff3dd90dc06e0f723b (by decide +kernel))
    (s 168 (s 124 (k 5 6 0x8fece751be6da7bb17d96f9b6d2b731b97e9bf527731d8bdc7fe0bb31f83ecf6e476adb (by decide +kernel))
    (s 114 (k 7 9 0x117d8bed86d07b2df83fab760fb23f96dc7edd36ffd82cadd74eab696dc8ed13b1db9eda3763fe7ddaefd369cfc1f67b723b80db9f503f29d8ec93b49eccfe5730756740edff6c1d3eeacee9bb1d8db77bf63ea8e36cb590710ece3a69f38eba6a2dcb6e47725b (by decide +kernel))
    (s 64 (k 7 9 0xfbd8efc7f4fba89f8edcf6d4baadf39e9b63edab7607aadf8ed9cf49ba6db3ede46d2ba43d3ad1df2adbdf6bbabfb36d9c6e4b75dd36f9b7513e3dd4adbffe0b476ccba6f95b731b38ea57d2ba55d52d936e3be49d2ac7db81e9f76bb6a3d7dd77f39ea9ecedc76cdb701b (by decide +kernel))
    (k 8 13 0x15bb33d81dd874fbf25f81ecae38daced0faadf41e9f6dffa63d39d23bbdfa36ebbf37d3afc1767bf018fb663dbdfa36e8b6a5d49c93d91da975ff703f75ebaf4e367d8cfeffd39dcaee4bb61f46fab698ecb6e47e7fd81cffb8bd8f6e03a7df26fa374a373dd96c65b60dc0754bf1fd57c7fd67d8ff68baeb95f717d3fdb9ee4767fd9bfa9627eacedff705d9ef93765b71d927679b4adc97547b25a3b72dd92d07b73ebff60bb3b9ffabfa63f2db34dc8f5cf695b8bdb9f60fe87d7fdc8f64bf07f95d9a74dfae7b8bdaced0fa95f74d1dd80d9a7e47afff65dc1f4f3e65897e93b63da5763bf61f8feca674dc7757ff17f52fa8f563a95ac36e99cfa71b7fd9c755be7fd4add875671c6aedc8ee4b725d7bed668edc06e0766db (by decide +kernel)))))
    (s 145 (k 7 11 0x93d33f9af54fe89d33d8fed9f24f55f681d36c8fb3fe9ff587649d90e936ccfe93b3eebffd5f18ecf36a3d59eb3ecdbb2df35cc3b57e94766fa4dd92da8eccfe6dd63cf994f6ffb31da36e07b1fd33f98ecffb03f61dad6cc7b3dd56fa2631fbe6c67b25d92ec06cdb63fd65c63b72db2f55f40e40d99f56766fb (by decide +kernel))
    (k 8 12 0x81eb07d03aff9f36ffd7dfcbe81eceeed3a819ff4f7d4bb29b95dc1ee97b3df96eacf5eb733b7bcfba4bafff99ecf695dcaf64b30eabeb9ee7f6e7d49cbfd52dceee0771db9eeb3f4ebf2df99dc167ffbaf54b4f76576ffda7eb0e96dcced27b3dd7fdba7603296d4bb25f7cdceee07729d7fecf6e57f07b90dabf4c7eeb927ae5f7cd53f59c87d49cc7b7ffccee13aa3d65cffb9eeb2e83dcaed0faa5d4aebe6cc76b3d60d57f49dc0ee3f675d7afccfd7fa63f8fd99f51f4be47ebfed67b33ad766fb7aec97607ef5a537019f3b53f31d1fb52dc0f603ee7d36fc76a9eb9656dc7ed03717b (by decide +kernel)))))))
    (s 70 (s 154 (k 8 12 0xaeeca7e57f0792bf51d4afd86e53b07f83ebdfe3f691d4ecdba0770fd7bc61d87fa56d5f671bb0eca74fbe699f3b61b4add0760fb03a53689b9edbdf63fef7d57da9f61fef9f8ffbe7597659f44dca76bbe59d36d9a763f689d87fa2f60f6cbb3fec3f567b07b39dabed2b731b81ec27e0f56760ff03f57d23b81ea5755f717bc2ea27e0f3dfe7336f53b19683d59b8fd8f74d3edbf8fedb7cd3f39b83eb6f63f759bb0d9b7607eafd6dda46e1faaf913a9d9b7f1fb55dc06e4baf7f51c83d45da7761feffd96fa8ee8fa49f96ebffefba59b30d8af4db687b59dbff64bb03bacea77ce3f03a37769dc8fc5ec13a71dbede47eb3426db7729db6fd1f6535f630da2f4e34a667ed9fe77226e5b769d83eca6e2fb038e34a7e77a89b96d9b6d2b6f5b (by decide +kernel))
    (s 161 (k 8 13 0x20bb31a57b5dd72cadb92dc174db3d6e07b1fd43fbe6debb03f55cfba2f701d72fd66c9775dd36d2bd3dea8fcb375df39e9b6d6770fd63d0fd7acb3957b098e7a7ba0f615b95dcc760b4ef55b496d5faf5b56ec97e8baf5b0adc7f60faafb36ebd6c97717b4adb9f613f07d55d13a036e5b56e957d57a69b87ec4e65dbe6e4766dd97ec7f5f3f23b72ec8e36ebe641e8dee2f6e5d97dc16e3faafa47f1fd57d17b89d93edf3b03d7cd6fb43dbe755bef595ba7d8e35becf366fb57ebae57ebdfdebae7b84dc8fce3af5a4bf3dda5d59d9fdd074b3e899ef705b48ec1637ea467bdc06e4bb3dd92d05b81dc7ee47b1fd2cfaaf513701a0b71bb7aec27d2bb31f57ed1ee4bb1fb82d9974e3a6df48e996e9f731d73fc0e9dc89b36ea567adc06e2f73dd4aec17df34f7cd369dd56d03b82ec07cdfaadb8fe9be9edabee276dbb (by decide +kernel))
    (s 175 (s 55 (k 7 12 0xfba718f3f25f80ce5f82eb2f50f731f3cec8fce3496df36f5d18e91fc9b48fc63a5389b36ee0b723d89ecc7db767dd39cafd29e9a6db7669d57d17b82de8ecd3aafd29e9a6db7689d56cf7b12d876d5bab38fba8ff81f9e75b72cecf76afd6dfb6f4f32cecdb14ee0bb1ff97d2bd26eb2e8fdbfee0ba67f97d17b31ddbece7a8ff6de9efd6764dd26eb6edef096c6f671d44d71d6df9575172cecb369dd44fa474ab2b6df366bb (by decide +kernel))
    (s 145 (k 7 10 0x147ab39ebaafa63e7bd92db6ee3fb25d38ecc6d676a3d59c59baedc97513ab3f81d01b47ec97db7eb394fab3fccdbd6cdb659d6de9e638dca764b406dcb665d53face82ebdf60b4b6cc7a9d9674f6d13663d31e8bfec7697d92f9c6d5fa979676adb7cdcdf59faf5b35c8fa3faa3d3fc31d2bd9ff4936f5b39dc0f63fa2ff9edc1ea2ebd6cfb68fd1fe9fec4d9cfd5f695b (by decide +kernel))
    (k 8 12 0x51ec168ffc4e98eabfdeb45ed87b339ebe9dd81dc976033d63fdc97607eb395f717f96ec0e3fc47d2cfc2657dc4ed5fb31f97ec4ee0bb3df95dc0f62fe97d81caf8cb725b87dc17547f13d51cc1a1fab3b87e937df3687b17f99f607a63ba2ec3e39dabed13a89d43dcc75d73d6cff71fb6ddb1f65bf2bf9eeceee67b2df4ae967ce340ee136f5d7aec169edcf7607e91f7aebd76f370992b725b87dc976c3b03b44eace82e9b6ef3a95b7adc5ecf7b0388fb2db98ec9665fcf765b761b95eb2fe5b52ee7bb25a5b4af5efb259f36cbb87ec97e07659b89da8f667a63f53fa574e7f07d31da1ec8f6a7d23ed5fe2fb31f33da1ecff4ded47a87f59ecc6aedd2f697b33b72dcae73da8f657e71d81da5ee3f6ffb (by decide +kernel))))
    (k 8 13 0x139d4ae95696da574fb39763fb039673963ed8f755bb37f3ada56ec370fd57fc0e5aeb1ec8fb96cdb2af4c33df48f67bd25dc8fdb72cf5ff695b38dc96e07b07a5be7dd6de9f74d348eec3689a0b695f63ea27edbb1fbb6ec7fe0b6f9b9eda275b7e89d38cb3b82e9d644f9b6d07b1fd96c4db87eb2eceb36f55fe6bd91fb2ed5b6f9b8feccf5f745ed8fb59b9beace34fc3f4e7eafb57eb9f55f1cec2b67bd7cfabf62f64bb91dabf58f45fd5bb1fb82fcaf61f75dd84db6eccbb1ff84c73d9bca3b8fec7f6fb6cbd34cc7b59dbfed2b731b99ea27673f23ba0ece68fde4764b739d44fc975cbf038cb66db9cec1683ec96efb36f6074f6d2b701b (by decide +kernel)))))
    (s 63 (s 154 (k 7 12 0x12ba71d4ac3db8efa2752b51fe7b4b626dcb7563a55b8eeb96d13e89d37da2756b707dabeba681dafecdb6b1d29f957d8fb47b9ee9aecd7a55a07f17d7ddc0f60f6bfb51ec1f5cbe6db63c97b3edc876c347f64358648c7db44ed868eda275fff21d3efa5765b703b90e9f765b48ee0f6e9b49eb2e98db0754f1b7d5fadbf3edbd6e8b64dd36d47d53cbf92f1f6cdbb03f5ada3edcbaa3f44f9b7deba53d36ea8ee0767db7aea97d0773dd44fc0fd6b6c3b (by decide +kernel))
    (s 168 (k 8 12 0x4aeaff52bee9d38f9c760fe4fd3dcbfb4adcb6c7b689d40fa568fed17d2bef9a7b71fd30fa27d2bf2db26dc0f54f13674fc1f463ab597f671b3cec77527b0394b6bfb4ada8f60bab5ba3eca7e07b2db74dcc763b58680da26cdb73dd81ec96e03a83da9eafee4b73d88b655d34ed76d8f671d5fd1ff92fa4f60facbb92fc0663dd8764bae9b80d03b36da1f60ff41d9ecbfb4adba764b15636c97f44e9bedcb67db7dec1e7dea5f647f07b72dc275cff23d31ce5f82eba636da5ece3ae792bea5d25ed87dd348ecdb6818f36a5d92fb9fdd3a1df31ea0635dc8ecdf703b82ec76a2ec8fe3fb4bf81eafece3725b98cafd81d47b52ec1fe8bb03d52dc96e0bb31b96da576471be73c95d57dd86e2f717d9ed07fb0ecf68fda5f57f4c6df36adb (by decide +kernel))
    (s 86 (k 7 10 0x22f527f03d49fcefe07a7bd57dc5ecc7b03f73d8f6c97b17d73c87d0fda06c9fb23b5adb1f527b239f3693d73ce5b4bdd1f6a7efb8dbee5987b47f91c6dd72c39b30ea96ec3703d61ce79cbb23b74da97607f47d73c53b61c71b3cda2f5f71b76076a5d92fc0fdcf671d81f8ffe07b1f89b67bd57dc5ec9fab183bf21a4766fb (by decide +kernel))
    (k 8 12 0x74eabf54b41fc9fa7b97f695b5ae97f547e79f3ae97fd27695ba7eaffd2bebfd38d8f6e3b703d45cc79eba75b30ebd7cc7a89b4ad98f5ebb458c3675a63ab5b6de98e7ced16d6b5b6c5fab5f2adcf6db7af5f7aea2652d98f4c3a3d97f683a0fae9f3cda56e5b64db83ebd647f9e748f14f57feb5b53c71b2fea9683c79f81e92fd47f79d7afcc652dafed2b6dbd5fd1dd31e94e2adc8f65b703d8ddb964bdaff5171bed1366db74ec6e73eba75276e9d49fa9681dc8f4c7aa5b8bda56e4bb01d52d9e7d4fb09b63d9bf4a7e638d3af594bb03b25da27613b01db0c79b7ada8ee07b23d89dcf6db773dd51ea4ed5f14fe0f11766f226dcb67db (by decide +kernel)))))
    (s 56 (s 154 (s 62 (k 7 10 0x49e9574db477c9b695a07af7f29fa074db2fedefb1fdc4dc86d3b703d95fa7757f66dd55c95b94dc0f64bec7d67d07f94dba6e13a4ffbee92edb7edbd6ded36e536f5b67ec7fcd332e57cc3d8eed66ec36c3d55ccf9cb41ed3bb21f36e92edb7e959eb701b (by decide +kernel))
    (s 142 (k 6 10 0x2d3ae9a07b59fa3eda6deb703d84cbfd81fc7ec8da5692fd46d67a95967ae9d59f956c9b6abd59ec5e98dba636da26d7faf7da1ec6e90da2edebf03d7bfc0f503a25b5fdc96d3b723d7bcb5d90d538dba97ab3a6df65db3ee076f7d91fc0fdf7701b (by decide +kernel))
    (k 8 13 0x4875efb23b9dcb3d9dd0fb52eba6a2eacfe03703b91ec07d97701d8bfb6fe073d6cabab592fae994b687d5ffa97c6372bd7bcbff8fea27e472cee4bb25d87dc0655da4ee03acbbb2ea9e44ea2f6036abb7add76e57adbfb0ea0fdef653f81ea0fdeff07b84eb6e95eaced9fadb9ff40ed7f73bd95fb6fec3b2b91fb07b7bda3f4aba81b5fd896df3b03db0da3f59fb03f7bdafee67b03a0f721b92fb0f4f7a979ef761a5fa6bf81eb967bdc1ee07adbf8febded13753d7dcf7a07afb91f6bfb80dc874ababfb81e96647e8ceb3da5f4df23fed3a59a43e83b92da0f62fa8fb9ddb6edefaf7d8dfb6ee37afffaefbdfe07b0791f721b45dbd6d3b72bd84eabee13a95b81ec1e53c6db44ed6751325760ff03a5366db90eafeb3ecee6dddff60ff21f45da76deb72db (by decide +kernel))))
    (s 142 (k 6 10 0x87d75ea1f4db701d90dacee1fa8bb52ea4e4add87627f0f927b41d90e9eee2f703ba9dd776432cfe43b1792b70ff5fecef603f21b49ea97d2b703b67da0759fb03f8bc95b7dda0752bf2bf74ce5b (by decide +kernel))
    (s 150 (k 6 8 0x4976534a764bae7b90dc6e8dec8eadea5690dc8f5f76add72dc1ed27aadf4afbe68ffbe755ba95b91dc26d5badbd72d2fb83eba7e47713b (by decide +kernel))
    (s 62 (k 7 9 0x74eb967ad59d40ec5eea3b23ba2dc4f603517dcbaadfaadb6f52b3d6e53729daafe475d3707d80daff55b3a760354ee8b701d6dfa567add175cb721b81eb6e72e93ec97ae58f3729d73fc0fe57741d94edee23dc3f69f6f797f6f7d57ec0ea8dc0f4db39694dc8657e9e6d5b74dd3ce92edb7e959eb725b (by decide +kernel))
    (s 86 (k 7 9 0x155d7ac81d97cf5d91dd16e13af9f52ea57e8b703da2d13d84db96e07a6dfb2ed1636fa56deb729b48e9d6a6f9d768b675d81eca6dcb4a768b755ba0ee268bfca67adc86e2fb09a13b53b7ceb2fdf774dd90c6dd8bec4e4adca6e8b717d36ea56db73d6e636fbd7bc93f72eabee27ee7d97fb9f62f679d4ad23b87dca7653af9a8f6f9d3cfa56c4fc8ee13729d9dce7917a4dd43dc5ee07725b (by decide +kernel))
    (k 8 13 0x94ec3f607486dd3e81d83ec86e03729d83ec86e53b55d90dc06dcb721d2cd29d5feb6e8bfc86d176f5b59eabfd03a8396747ee0740f5cfaa7b74eb6e29cb3b95da3f643a8bb7adc5f517f21f1eea4fe2fb03a436f9b87edb7d07aa5b98d099036bfb92daff5cfaf59f3596e0340f6a3693d5ffc0674d03f80eb9edeb4a6e0fb01f90dbd75eba4bb8ded4edf74c6e03b03d7adbd7523b01a9b721b7aecc6e07b2bf7acf7d49fa2e47cbfb92da76e27af9d81dbd649ec97deb24f54bf25f7ac9db91ec06e436bfd30ec3ecc3b07b65d17d7adcc6ebb66db (by decide +kernel)))))))
    (s 62 (k 6 13 0xf757f41f63747fcd3f61d81dabe1efb0f487306ccf73dd57fc1f52763df60c73b26ea4f4e76f5da9c59d55d29f9edc3fea7aebb57d956cf7a9394bacbd53da4e37d9a75272c7ec3ef5a07ae9b5fdc075eb2aecdb67bd81c6fd23c93b6decf7d5f691b (by decide +kernel))
    (k 8 11 0x3ff517a8bd34dc06ccbe93d57c73f32fa56d07a65d4adcb6d07b01f7ae9567beaae30da26c7ba7bd57c8b8ab6b3d40f957c87665ba2e98640e8f6d2b775d1ece9d3dea0621dbe62adc6f4c3e3d917b31f81eda6eeb695b44ec065adcf6cc3a55d32d8cf50fe83f4af987deb72db26dc0f57fe6bf43ec0fd2748f54f665b5fe9afd4f21fd1729f567196deb703db4ca390fb03f35dbff60f2cedebafff53dba6defaf7d25dbeeaeec1f48f6bfb43eaae5fd53f51c7bb2fe97f55768bb4adc7f69b157e53abfda6eaaeedb669b7bea8fe3b707d2ad2dd8ffd16e47b61fb4cfff8edba6e3fa93a53e69d65ed36e03717d63ea1ee1fab3b8edcc6eb7ab3d43da9e8eecb64bd9be4aeb6e55dbd6d1366db (by decide +kernel))))))))))
    (s 88 (s 140 (s 99 (k 7 9 0x7dd56ea0631dc47647226cdfa79d3ed49b3fcadf47dbef68bb1d96b6fbd7deafecdb721d56f94f5f7e6f8db679b2aec0f67fa79a3b66db40da5ed03b1df37c6fd36dd1f4f3e8fd2ad9f6c9ba65d36d95763ba65f36da06e07a8f8f71ef4af67db92d8f7503f1df51e917d031f6e13693b7aec874f3eadb40e9974efa7f9c31f6cf3687b3ee9974fb496d276fbd5ac799136a5b (by decide +kernel))
    (s 89 (s 139 (k 6 9 0x73e9de3cf9e7513701d3efa9656e9863fe9f6d0f6a3b56ed0f66f751f3febff603e7db9dd9bf607b51f80c6df5fe956cfb725b4ddab76573fe87e9dfd47a77f4dda06cf7addf2ccffd9dfb86d0769db (by decide +kernel))
    (k 8 13 0x103d87d0fd1ddcdfd37b03f51ea1fe1f6ddb41c93d56c87d31c93f4bc81b8ee997d0fea5b41eb3fd07a93b4edc0f653b03fa8dc074bf6a5d87d9becc3a9d93740f5c3e93b4de94f6bff3f927657b83eab7ca724fd372fecc3b1ba2bb21a2bb1d8db679b4eca5b3edccecdbaad903effd4edab74f3e97f3cea4ecaba9db30dbff4cbe65d3ffbfe40dce75c31f6d27f4bd3efa6ecb7a478b7a7df4dda76caf739dabebffdc367df56ea5ee97a7df4ddc77503edd95b0b7537e7db4edafecdfa79f40e8a7cc3747d3cfc874db186d27721d2ac65d16e9f6cdb69bb6ee9f64eda96e4b703d95cadd3ed4dd4ecada47749b43eb3f647663d7fea1ee3b681b4dea4e3efb3f5c3276e6b709b (by decide +kernel)))
    (s 109 (k 7 11 0xfbb17f3ce9f7e1370fd8fec26d6b67dd3cfcef61f1ff4fb703d9ad1db5ada96c7baddd3ad9f63eeaaed03a61f3cd33d39e9d7cdfa79b2de9f6e93655b56da3ecc7a55a7bb29a07ebfb56ea96d1fa8fd81fafee6766f907aa3907aa38ef681d44d11b7fd3fd26ecf7e37703b5adc77613697b32e95761fa63b40d9574e73ff4a7e7b88fe7397f67db23e98f6736a5b47ec4e3cea3fcc366f8c7a3df23ca5d44d9ce3edccecc7aa3d31f9f6e13693b (by decide +kernel))
    (s 129 (s 64 (k 7 10 0x22750fa5bd3bda76dbba8ff26eb7644da5ee67b3bf47e987d0f693b52e9b7527683f47c89a3ba5bd43fa96d5b6b7b56e99e33ea26d5ba7796baa59136a3b36eb7641f9b76cbe89b4bdb9f5f7a3fa1f71f95f24ecc766dd9aec9667f967647689d8bdb76d27a87913aa5b56d9fed3bb65a77eb7d73c6fdb2dabe31dbff4dff65f43db9f6473feb2caf8eb74dd8ed67dc1d25b3eea77707f25b5bd01b8eec7ef07b35a3b4cee2f69bb (by decide +kernel))
    (s 54 (k 7 11 0x1c3a7df74ca5d41fab68dea963eda2651d94f4ffe898fb1ff5cfe7dd7fda1e35dad75f7537653f25b8dd9ff64ba7db56da6ecf3b3fd8dc89f7dd8fb32e9e74cbe9bb7dec9656da96d9faff97f697b5feab691eca6d2fb01b30ecff4fb661d1fd9874df6bfa67683d3ffd1fdf7693b65e9dfcdfa9bb56c9bd56c97b56ea4edc3a9bd80dba641dc6f537f1bd4dfafecaba9b92715ecfb69db (by decide +kernel))
    (k 7 11 0x5aeb87e4bab5a536b7d92ecb6a6ca5b8bdb9f59fab5a4b4a6d6fb17b6ee9f65aec8fe8fb17b4ede16cb36b5d44fcb691e9e754bf17b9dea27e37b3f8eb6b5b6edc274ffa75b37e9e6d5b6a3d34ead6d3b6a3d49e9ffcab6a5d51fa76d7fa59f51e9663cdd16d7fa1d8afb23f2cdad6cfb749b6eec3f52fe4dd5afa96d1374fd8bd01d87dad764b67db80e9665aeb76e2fb259bbe61b67ead7d4716756bf3bbb9e9ae87d9f6d3b735b4eec8fd4bb3bf92dcef69fb23b5ad9f753b407e3f23f53b51ee2f721b (by decide +kernel))))
    (k 6 9 0x79d33ea1f5bbe55b44d9df4c7e7f983aa59136a3b47cafd3ef957d3b71dd44fc474fb6adaa3f3bd47fade91fc06e6fa79d56fcd6b6dc768fdc7f62341fe6769bb (by decide +kernel))))))
    (s 77 (s 89 (k 8 12 0x35e9de4efab640fab76033ffd27a79d3fd99752f3ff59f1fed03725b40eb3f4ff717b29da5762fe95d7fdd4743b643d36f95fd47b1b9d721ee0fa5da47eeb8ff633b82ecaf5eb2ffe03a7fb81dc0749fa87f51dc8f6376ffb36e9e7e03e5dd5ffa56e0f73bb8de8a62be9fe33c69f33e98f683659b2dd9b74b3f29f51ec26ccb687d8bec8e83daff5cf64fd43fbfecf3725b3edcdf5bb2b766f376a8d97750317755b1e6ca3b03f2eecf7d5b11e7fdccecffaffd40dc26d13af5f3beab7ea3717b24d8ff5eba4df80d1bb19dc8f5c3b33f40ed5fe67e3fb7aed4f63f71bb7fdc6f50fe87d95ce7b91d23d8bdc0ee4b66fb (by decide +kernel))
    (s 74 (k 7 10 0x39f60fae5b83ebae96ec8ed5ba63b41eadee2f717d84c5bf67ebfe4bda274b7ebff3bc73b88ebfe81d179236f5d94fca75ebe83d3fd29fb6d966d9fab7913717f1bdbeecd3affd81fba6d830d7cb3a57d74f96648d976cb7a83a0be6df34fc4760b16f64b71bd9ad966ccf67db (by decide +kernel))
    (s 114 (k 7 10 0xbba81f9ef9e750314fcdf1b6d2fa53f37c69f36e9e6cd3b25d36d966d3b703d3aea767fd8d753bf09b3ae9a750fe9db5adc7f647eb5d23ec96e47ef7b99ea5e43ea96cebb23b7fd9bedd36fbd9eea0ee034074db71bd91d05f5afc776473eee7be4db44dbff4f3426a4f96f4dfe81d14d1fb7dd37b3ce9bf4f3e97b2be94fcdf1b6e4b6adb (by decide +kernel))
    (s 129 (k 8 13 0x8fd1bcfbf18e9664efc066ecb5b48eabfe23b17f43dc8f5276e78fb6a5d8dea0ea7fc7e91db9e41eb066eca5a2f66fba8e9bf56f733d9dda4754b1567fea76e133ee8deb9fdff2b74c7f23b37dd96e03b3bf92ecee73fadf6476ff8eb725d82ddfecdfae7d3edabee3fb25f6ec9dd8eca3d3ed3bb52ec96e03717b40d9ff4ffae7b5bc5bd4ece9f7fdbee8feafe31fc5eca7e35d32c75d23dba7d0fabf9ff20ecebb1b8ff687d41fb7680c89b5adba760fa1daa36e9d6ec7fd80dceecffb1fd43ebfec97a7fb52d98f4cba879ff67f8af669d3ccc19ffa67b5fdc96cfb6ddd80ca5d6ed23d80dc96dcfa4bd8ffbfed07b23bbfdb9f5ff20f647647b29e8ef637eb787baa58a76ddd41dd4ee9fb1bf91da274cbe4d96fa5bb31dc5ecdf66db (by decide +kernel))
    (k 6 8 0x5bd36c83d91e96ecb3739a6fae7d2dc6fa936a5d92dab6df7b15d3bd3bb7debef4f3689a236ddb7deabe8fd39d92db3f4b3f399131f7e77701b (by decide +kernel))))))
    (s 63 (s 154 (k 8 11 0x207613a6192b653d37c89b4beba7e37aaf9236959cbafbf44dcf6cb3ae98b3af5f44da27523a37f84dc275f7709d74f986d2b72db96eb1e48fc274cbee9903661d74fc77df7b49f2cfbd7623b09b74dcb6d2b63db49ea4f4abe51d31d0fd8bdb6ed236cfda6ebd66dda26d9fb23f81fd27513f17b40dca74b3ee9923a63f2cfd275ebe59f60ea26c8b717b2cea268decb68bdbeed2b6ddb74ed1f4cbe81b7dec7756b701d1ff94e5afbee4bda26cc3a95b36dc0f6471774c76dbf33ea27d4b6b5d36d47d6dfa3ed67a87b51d8f76c30e62cce9a07a87a8f707d31eb8629da3e2ada4edeba83f3be96ecc7a91b35ec6e28dba7d83aafd92eb06e8f711d8dd966d2b67db (by decide +kernel))
    (s 112 (k 6 11 0x187507e5df3ecf5f89eab6e3bb17a47a93b6edd2765ba93d8edb76cdb65bd89fab7d13ee5b56ed2765bf219eb661d49f9f7e4b697d90f9f767b689d2ae9f6e936f5f4be92752771fb81da9755bacbd3eda4ee276b3b29ea4fdffe89a67a7da2f40fdeb6c7b (by decide +kernel))
    (s 168 (k 8 12 0x17f607addb37ed27513a45b7adacfcdfa7d8d7a7da4b6dda07687b81ea0e3eeba7deb36fcbf677d87f9f76076ddb3eec9750345ed5ba8989faa5d36d9f6e07689d72da1ed4767dd6dfb9758fa818f76adb47d9d7507a6f9136e9f36fc974db39673f9ef4df48ed5b725d88fc77607f11d92fc3edb76ddb4bd9b75031e7503196e07b25fa4ec27d036adbb0ec1f5ff526e73a53f3bc53d3cf9b6e076ffd47cc7b16e9cf4c76dbb3eda4ee3baada4bedddc8d987cc3b39ba4c37d3de866d5bf49a136add7af9d760b48fcc3f09b3be96fca31f6dd36fbd2deb7624f916d13695b (by decide +kernel))
    (s 161 (s 74 (k 6 10 0x97d32cb3db6d1db73eade81fb6e96dc5f66f3eee53ac7abbaf5fa2cddf8bd9df52f19631ea46d03a6587b729d2ef94747b72db84d916eeba1df9cc19d56fc26d23b298b36f5d72c6dd92d97763b41755b709b74d986d7fb078b3e61daef977dd367db (by decide +kernel))
    (k 8 13 0x8eead7db7b13d24dc6ee5b37763745fe07afbb2adb7748be79b56eb96d8fa7dd44d03b44e9f681c3f967687b3ee9e7e1340fdcfae5b3cec6e3ef9f76136dbb8eedb768b701f8bdcb750340fcf3aa5f40cb3b43da8ed5ba7bd84fab7e93a53f3dec26d5bf17b40d9ef647e3bd56fc5ed8f72dd3be94fcb3a5fd31d977cfb6afb6dda46ca7adbf8beb6fd47703d72c5fd3ddab6d1f6e9d3afa263dea3fcd3a45d3cf996deb683d74dbef4df226cbb755d92c75d1ada074cb6e9f5aead75f7406d1366db88ec0fdb7eddb3bec97e9bb25f72db9fd5b697b31e9a7cbba779236818dfa79f40c6d8b36fbd8eeba66deca7dbb661b48ec0fe27497d23a81a136fb8a766f8cb681d94e987e4befba7ff09a07681d72dab6e13a2bd87dc8f60f6b3d36d03b81ec1e63dca754ba6da07729d89db6ecfb693b (by decide +kernel)))
    (k 7 12 0x5bd3bc91f52ea26e23aadf47da2751fa6fd3dea3e84da46d13aa5b56da4f4bbea5d56d9ded5ba898db703b49e9e755be8fb72dad74efaddf8bfa96d13e5dd47db6ee5bb17f41ec26e5ba89d96fb6e84dce74b3e65d41c89b84d17b22d9777133776736add41d09b56e9b694f966cbba51f1aeab6cdb1df5eb36edcb3a6cc3695b (by decide +kernel))))))
    (s 91 (s 74 (k 7 10 0x9dd2dc91d96fa0ee93f03d88c87f6ee927cef691d41dce6e2faadf47ec8fcef65bf41cadd2dfc1f63b20ec6f709b3aea3fccba87b83ec869eec0ed07683d20fbff66b166c83a6dd2cdca6e9faf59d3725b20e9a7cb33775eba87b41c41d34da1f4b3729b8bdc0f50fef5f92ec8fcef65bf83ec7641dc26cc3707d41fb0753b43ee13a9dd34da3ee07b33f30fc9763b1b6dcb703d87f96f4d323ee1faffd3bedbed23637d36da0ee2f6fbb (by decide +kernel))
    (k 8 14 0x8fd80fa2689ecefd13a77d48d9e751f711b4eea4689ea1ee3f6adb48e9874df277d1f691d41d9374f3e918d3a7991fe9db80d9bf4f7e8ff4efba6d47aa589be79d49fa8e2eda26d97b13d65c6fb48f91754ba6fb43da4e30e92f4f3723d3dc91b47dab6e47b3df8ec83f47c5dd41fba6cbba89b52ec274f76658a7a91f43c79b44ec174f766fb56da06ccfa83f44c91d37ea1ee4bafb8cbe93b56d9b6e076e9d52f9b76031e649dc0f4b3a69f4efc06d1f69dd43fa07527681d90e96e3cda3ed5b6e5b8bea47deba83b5aec5f5076a5f9bec6e87fc5e84ca3b44d9774e7b11f87fa47693b258f3703b56dc5f4a7b17f3bd01d8bfc3e39d96edbbb018f36f5d2cf9de37da76d1f6dbb (by decide +kernel)))
    (s 112 (k 8 14 0x227b55f94f9df627efbf9eda27df7a7bd37e926d13eadb2eebefcfb1a74fbe6fda4f936d3ba7bd4efa8e91db2ee1fafbf96ea768bda0edeb6fbd48ec5ee5bea3d49d39f2cfcaf67745ea4dc86dbb691d3ecddd3ec59f9cdc8f523e59a53649d65eca7e5b246d1371fd84dab6cef71fd41fa2696fa2752fe93a3b721d49e967e73729893a89b56d9b6e07691d47d0fd7fc7bf2be967cf31b6d2767dd81fa26d1fb1fa7740fcfba89d49f9f7e7770fb96ea2754b1f6dff687d52fc5edeb6c7b3cebffcfbe6fd3cca5b43fc2763ff09d89dd1f4dfb09a4747ee076add7ae9ef60b52684d25b3edbfed27683d3cc97b81ebfe49ea5e8fd9bf627649d3cc978f3a938fb73db24e9bfcfb40fdff3d6d136b3b (by decide +kernel))
    (s 74 (k 7 10 0xaeec47c93a77b88ecb6cefb2df84dc6f4bba91b36ccff43e9ce1ecddd48d9df4bba73b22dcaecefaabf43d17b7ddc276c34b760ff25a133a6debb2df26fbd7523376cb3661b48ed2614fd874db1a6e0fb09d6ddc7f55f40edd360dd48c67d30dcef4cfe5bd3dd8f6cb367db (by decide +kernel))
    (k 8 12 0x67d36eba7cf7a7dd33da26d0f66dd81ec5e3eead68fdcbe33dad756bb1fb80eb7687d9dedf7ac7a5fb0f9b765fb5aeb765ae9b6d13ec7d63e84eaedc6e30ec5e40d9f6d0f6a3b3deb6f4cba6db41d9a7613407cc3a83f59ce9b40d9374bb1b62ae977cdfadbf6edb774db765b2ee9b75f764dd34ec0763b66db5ad91ed13697b7dea0e36d03d87d33f96e97684dbee44dc775d3e898c3afb9bb689d36d9b74a7e65b40dc3f4c3e73d2eeaffcc36c7d2eea8e6dd84eebb65dd2cecf657d9774a72ffcc3655b5fe987d5f206cfb693b37eb6fcbbe59f9ee977cdb36f673ee99bb665b41f9bf4cbedbf9ee9bf67b36ecbb717d36da26e93b09927a77d57dc0ed27b1bd51f9ded27a538b7a7bb57db6ecefa6fd49db1ecfb691b (by decide +kernel))))))))
    (s 96 (s 82 (s 124 (k 8 13 0x4d76dbb118efafbf7decae37dc4f517715b38ecd6d1b707d8fc71da4ea06e2b69dbb6ed0695fc4f657f15b83ecaf54f47ee536fdb40ea2e49c41dbcdc4f50f677daefd2697ed86ef321e46da7662ed3f653703d94fa6fdc3b13f9aec1ed2778db36ecb6e5fa818f3a77ba4ec7fcdb653d33f9b641dca762b26ef1be8dbc6eb0e4ed9c6e4b715d9ac8df36ea067edcbf5b7137e5bee5f5feb6e36d55b38dc5f6074bf4ef7299fbe71d4de9e6e5b665b8cda2f693e8bd9ad9374c34474db5b6e4b66dd40d35a53527dfb717d94fca74e3671d30fc96e5b695b (by decide +kernel))
    (s 60 (k 7 13 0x49ea1e94ec068cc7df6ddc4f5b71ffcfbe8bb08e9df4cb677d3edaff50f22e92ec0616d9f763f67dd37da8f5ffb25d37dbded0faff89fb17b5fda6ee07729d92f9c7cffb19a03e7db6dd9b6cdba6590368dd94ec563edbff6475b7cfbf01b72da6f657a7bd94fc5ed8b71d8c7a57a53e47d45d9b6e57b17a03b25a3f763d17fcde45da36d8bb1dd80dcaf64be63da7d2bfa8db166decaf5b7496edb701d8edca6cfb695b (by decide +kernel))
    (s 52 (k 7 11 0x131d8ae9f7d7fac5ba4db0f66fa83b21e977e2768bb36ecb7d27a41b94e9c6d37a93a6bb1f947713a9371dd20ece6e2fabffa4dbd6d7faf7a3f1174fba9bd4ed9b6c83645d36d29b3bea6f723ac5b36daffe3fb13ba4dc96e93b17d7afa7651fcd6d1722f537f57d41da8f6271f6cdb701b81d9c751bf59d8afcd6b6f9f6e03ee5b94e9ff4cbb35f61fa2e41dc06e6ba77d9afd26e2fb35fa7fca6dffa63a53496cfb6dbb (by decide +kernel))
    (k 8 15 0x15fd81edb6e3fb07f7dd45d8bdbf6d07aaffa7dcd760fb45faedc8ed27a8bd57dcc6e47a7dd6dd9f7627a8db83ec0ea8dcd646e9b691d07d89d4591b24f4db671f95ddb6e3b256e4b723d95ec0f6bb717d8bed3edfb695b8bec0e45db16ebfb85a07e6df20e9b7defafdd6ddcd7d1bae5b38dc06e6bafbd45c6db81fb16c73729f6dea2e4ee916e6b22f5cb67df41e9f75b721ed171b6e3badbf6dea2fcdbf35b49ec763efb96cc366dd4bed2766b4a6db766dd8ee9f6dcb671b30ec563dc61dbadaff66bf35d8bda76d47b17f6dcfdb38ec76d03717d4dd03f6dd99917a61f46e996cefa6dd46cdbb38dcd6cdbb1d89fa6d937236ce3ee5b5fec5fe2bb4d9fb196d3ba9dd8edb9638da06c7364dd3efb1645c61d3efb1689ea2edc3a9bd91d9b6e076c3d41f9968fec5766b67db6ddc4f6dbf51d7dd1db88ed57e6b187e2b5b7e53b1db3edb96c93719b (by decide +kernel)))))
    (s 78 (s 124 (k 7 10 0x43e987d0fa59d37da3634dbf74dfb0fb34fa2ee07a59a0bb358c3386d0fa518ab74dd94fc7f66b747d83ee46e73b7db03416e4b669b36dcd766bb3da3378df9cd19d2dea0e37d81f2cd956e6bb25aa3497673713d8bd15a9365bd81e9becb3669b40da4f51743f4ef715f84e9a7e53b07b8fd35b70e937e5fb15a53537e276bfa33761db4ceb8d3f09a0fb29db4d6db34f9d759f527e3fa6bf75db6f667709b12dc96ce3671d9ae96756fe71a6b526d0fa758c31c64de9c640dc96e13695b (by decide +kernel))
    (s 109 (k 8 11 0x267b2ff89f95750ff1bb3eec5ee2fa8ffa7e95647fc06e9fa478fb669b80e9f7cd3f29b81e9f7d2fafff9ddc0f4fba55b87da574d3b17fa4d9eee93a39903689b96e94fe47b138ef703d81e9a6e03681d3bfc27d2b709d8ffd0f63fa53b8eec2643e9a6eab71fd35d9bed136b7b40e9d62ac7da2fb35f80fd9766b496dbba75facd9a6cdbb35927a41f92dc97693f53d95fafe8bec963bdcd6cd3729b94ec97e673ae47eadee03b31927a95a53f25b9adc26cdfab7f1feca7e93afdf27fc3e8bd9eee63b17f40da26ce368fd6efacf4e36ddd9aea0638dc26cdba87f82d09da4ec57cd3f01b9dec7e98dc5ed1368db (by decide +kernel))
    (s 89 (k 7 11 0x20bb23f92ea6f64bf19a0765fd4bf9be8fdbfedc3b3df8bec96e77b1797fea3a336e7b3bebfe91ec1637da36e4ba9ba334769dfc0f6cbe71f94da0f4fb4262ed1dd94cbfb89da5636ec064ad05b49dcd761fe8dd87fdd75ff6a3b38ea56d13a89d46da275fb705babe9b63bea268fdc8f61f6ffa2767bb (by decide +kernel))
    (s 139 (k 8 13 0x4dea3e43c8dd37c8ff1cda37537ebfd82d1391f6879ff719d89f9eed1bb0fd51d0fd51d83b27d96764bedda83705da3ec4ecf7677b43eafe89eb0ebadbd758b1a7e532262edc167efa2760bec5d44ebd6cbb66db43eafe84ea2682dc3ed17739d2ccc5d98c89ba8eaff63baa3b8fdc66d07abffaaed3684fb86aaec76e77b1fa63689b41eaffd07a87b62d896e77a77f8fd49d8afb16cbb683d8fd31f44fc16d03681d9ac87d7ada076637398f7a73d89c7bf38da6e40ea074b365bf5bdc26d07aa788b21fd07a5df3ddc2763b206d13695b (by decide +kernel))
    (s 129 (s 74 (k 6 10 0x8fd75f9874cfb33b51dadf547f29d43d33b14da1f4b7e81f92fa0766b67df45ea1fd37eb7a73687d75ca3a13659b84ea1fd17a7bb40c89b (by decide +kernel))
    (s 69 (k 6 10 0x119d8ecbff7fec4eeb3a69f44d29913b29a93b35a5b697b80ec76e93a89a27729da7ebfee3b466dfb681d9ad35d40d29d06dc67653467653636c63733b94eca77336bfd43d33b43ecd757f643b8ceca61ed806d9faff97ff1dd9ceca6e277058db70fb (by decide +kernel))
    (k 8 12 0x44eca75d7689d51dc8f5f7f258d3eb7d91c89b49e9a74a767d83b749b6eec17527ec5b7ee9f6cd3e87d91cb7913645b43e9f76836a3d9cc71d94d9a7e4b6bfd51fc26e6b6a3d2aea1ed47b23b62ec27e4b416cb3651d49ecd6d27abff89cc3d38fca6c736fbd46ea1e4ddc0760bb25f62db7647da6f63babff20dce7d7fb29b23eb164dd59b3ed9a6cfbb35f7fe9a7dffb2db61ec969add26d0fa9bf43eadee73651d3eec8e99fd66e33659badeafe5bec4ee67eb7d7dd97750fe5bf47ec07d1b66f987689b36d9c750fb25fa4dccf4d31f692fd27e4bb39b2cdccf4e3edda1373dd44d9f753719f4fbe55d44dcf7d0f775d4dc7df51dccf63b3fe89dc9767bec5d99dcd7e4bb099ff689d8edafee33681b (by decide +kernel))))
    (k 5 7 0x93d3de9c6d3720758ba9b90f71fd2fcbff7dece64dec26cb7693b2cdbf761329e8eec2640d96f4f7689b (by decide +kernel)))))))
    (s 74 (s 83 (k 7 10 0xe3a898b3a5bf32c7fb7ae90672c75b32ebd7cc7afdd7fc65b73da3f657e73f31ecced13afdf89d96ed0f709d73fa5fe13a65b40db97657f23d75dc4e59ea2762f6ffd95dbff657b5fb44ecae82dc5e26dc7ee47a97f62ecafceba89b2ddc46cffb2bd1bda27deb717d8df9ff62ff23b9ee96e44fcaedcf67bb (by decide +kernel))
    (s 89 (k 8 12 0x3fe987dffa9bf32ebf6dfba61f1fdc0edffb39f2cfc2622ea26deb67dd11d1fd94f98f48b226dfb72dd4bed0ee53a899fb671b73d8ff653e83d43dc8f60ff07d87d98ecdba7ff92dd1f607f29d95c2bb3fec8fe0f67db89e9ffe1fa67a0f1c6d17661d3ffca74e3743f8ee9f69adc26d27709d3ed09d87cbff2fc89d25fcd6ce3735d8eebd651fc468bd917e27a8bb3fd86763b3d69eec0694c7db80eca625eca7623645b94ebe628da2edfb67bb84ea2762fb31b7eea2763b7098c7661b84ec5f4c7136cfb681b38eabfccba7fba1fc5f663b01a53735b6eec968fec5e44fcc6cc7a7fa23b1f90f731d8bd906e5bb25a63b01a6b709b30d8b745baf9b7ced6616f9e6cc3a19f9ae987c93709b45dca74c3b23f6eec063dc5db39c73d9ae986e13649b94ec0767b146cc71e6cfb68db (by decide +kernel))
    (s 87 (k 8 12 0x8eebe75f3a7ff49da0626dcc7483e8db98eca7debb2db3cec76d6fe81a57b3191b6f9d47c63da0f9fed6fe8188b717b81e9df4cb44ee1fb17f8dfc0e31dd3f4b31e63cebe667d9d6c5baf9a8ba79b46dc0f60fb13ba0fbf748fa5fa1f72bb49da2ece7b49d2ed9cf5cf68df2fec97e57efdda4fd06d2775dd88fd07e4b24fe2fafdf62fc47cb7b25b40d98f64ba81b9cd966e7bb018c7b25b6dc63d88d98f657e93b3cd9f6e5bb298c748f4b7e4fb41e9dfd07b17d3fdc7ee5318e91ec4e81c75ba0d8975bb1974c3f31d30fbaee5b619fa0ecae8be996a0c75d6dfcaeebb6e7db6d926d1b67dd8ec81b89eb6fe07507e53a758c3b0f97f67dd30cc5d88d96ecb7a67a1f067e6fa63f38e99ee63a61f2ddd1f6db649b46dcaed27709b (by decide +kernel))
    (s 81 (k 8 12 0x227653b5db40cfdf3cecb7e93ef5b8ec93d3ac59d18c5db81ea4f5374aedbb737d8edb774a3e19fa2e907d371ef663a67b95d926e0baff9ffa67f95dcb762f689b46d9ff4b3e898bb40f527ec5f5bcddb8ec45b84da0751baffb88ebd681d2dd7ffa6ecc7a5fb5bdc0f5f3117f07b2bf97fcaf5ff663b3cea26a0fa3f65f48e95dca6d276fbb7fe9ffdf340e89ec9622d98f503e97f47c5bb3aec5e7adbff4bbe77d3fc77d3fc45b49d9e759f1974f32deceb729d7cd1fd7dd59b98c75d84da36c83693d2fdbf74c7e7f927e5bd7ec7f90363fd47d11d73c2fb25e96ed1b673b30db9f51bf03d17fa37cf765bd3fc8d9276e7d28fa06a2fb6f62f517e2fa7fd3add76c93725d62f9efcefa63f49d8a6e1375dd31f9d688fa4fd8ba67d7ed9eed0318f58ba7bb40d39b31ea0628d09b2cdc9749be938b7237cf367db (by decide +kernel))
    (k 4 6 0x79d8becbecdbb339ff72fd1bdbefe2facff7dfbfe81c8bb (by decide +kernel))))))
    (s 70 (s 81 (k 8 13 0x4674cb20fdf3a63b34e9ffd67715d6efacf49bb19b6ec89b40dbe74c7eddd40dbeedcba65d40d9b7607eddf40e9b681f996d1f64dd23eb6ee07add8db717d89f92fd1fa7f89b681b44db0ed13af9913adbb73ea275c3f09a0774db44ebe6b1d99751336e47e8f636d99762fb09863f75fa0c89b40d96eccbb01f6ecfbd72fb774db73dd6ec81b31e9a76130c7d03775b1beb6ea0da26e6f725d7ff9fe59d94edbba83a6ba89b9aea27cc7669d44fa3f66fe89d43dc0ed1fa8398bef9b36d99760bb3dd9bd03b8cec5ed13681b31e9ae32ea1ec9bb3dd80c89f34d9fed67661b2de9a68fecf6a0c3d863689d34c31f31d96f4ff3ff50fe7f90fa7fa93631b59d9074d3e63d3cd9ff4c7e69d3cc3db80d8f76336e5b34ec57e27add913689d33e926c7b466d0367db (by decide +kernel))
    (k 8 12 0x41d31fa0647c79d59fa0692fca75b72cfd03426e1fa7996722ece36dbd45fca7627eb3b7be926a3d25f0ed9a75cb6818fb723d87ec0f5ef671b84e9efd1f693d72cfdd81d9f6df3a618c3b07b38f9c75bb196c63a7db73e9e63eecd75cf687b9edd0f4c7b35a1ff1bb6ddc0760b6b3b4bdc674cbe719ffb078f3e79d40fcbed13b05b8bdc4763f44763f4b763f4bfce3725b40ec974e31aee336f9b9eea1fe4bb05b81dbaf5f3f01a0be71d40c79b92e9f7e47ef9a073ded5f679d8fe9f7e2f4075ff687b80ec16d6769bb (by decide +kernel)))
    (s 83 (k 6 8 0x83d7eec67dbb47ee0bb1df51ec66dcf683d82fa2edfbaa3f32ec4e3ed99763fa6da63f05b40db9f683af5b32fa1ed6772dd9eec663adb9f633477cdb64dd88ce78fb6e5b (by decide +kernel))
    (s 77 (k 6 8 0x1b751fb03b43cfbd88ec67e2f6c3d27eb763efa1ee07681b82ec7f623206e7ba6dd8fd05b81dadedffa6ff37e9bf49b6ffd5ff9c6d03679d84c6f9276b3b (by decide +kernel))
    (s 81 (k 8 13 0x73ec7e8efa0f4cb47757f719b22e96e8fec3e7add0750f65df61ea1f50765b8eb6e1d62d5df2de96f50f6939fb67db7dece7587675d70eb0f48f687b11db0f4ebe5fd47c799276f5d5bdd6edf7a93f5fd9b6e1fafda3babf8c7735d6ec63f5bd3db7eeafe8cda06e0765fd3dc45d43d358ff683d3ccb7b8bebf6cc3b1fa1340f5fb1a6ccb717d41ec26baf94ed6fac3b3ad9976b7e7fd61dcdf60ba83b98fb0f50ff01b8bd9b6e6faddfadec06e1fa81f8cd98fe07a65f4bc65d31dd5761fe47b7eda1f4ff67db6ddcc76033ef5f7a5db8eec5694ec4ecfb6f7d61fcb75f765df96ebefcdb731b70da4f5f7efbd3edbef4eb2063efdd6e33743d9ac5df43e9b6d0fa7db3fdb96cffb098cbf19d5ff9f6ccba6d8c3e79d32d418fb687b3eec5f4cb45f4db731b89e9f7cdb466d036b3b (by decide +kernel))
    (k 5 7 0x4d74df4cfd173f75c31f6c8ba6f8bbf01d3eda1ed17a5df3ec81b (by decide +kernel)))))))))
    (s 82 (s 60 (s 69 (s 36 (k 7 13 0x537673e478fbaada4b71d8fbb4df74f97f643a95a2fac38db67fb3eea5636f8c6deb6fbd6eec1ecbb25756ff07d4ddba6e331a6e1fa8dd89dd2fe27b13da2db876436b7d74fc6687db76d5ba6fb57da374ff4675c367df3fea56d27729b7ce92f55fe939eb4a6c53f03d7dd17f56ec4ee936add63ed1fe53536e43aaff6edc66d8b69bd88cb3d34ea0edcf669d3efa4ee2b71dd8eed77e1f67fd4ad11daef8c6deb65dd11f97f4636e7b49c89b (by decide +kernel))
    (s 61 (k 6 9 0x129d30faae94eb77cc76ddd3ffabfccb751d8ccc58bf6ffd3ffb862ffb774c3a47a3365fd6ece1b32daced23ac79bba31f7afb9e3fda26c8fa658c7ac58bf695b (by decide +kernel))
    (s 91 (k 6 10 0xafd8bfd37d0f20f5d3eddd62d97755feadb30eb164adc86d5fa89d4ad21d89fa5656d8b6d13a6fb32ec6fe2720f4d3711d89f9dedbb67fb4aea0750f18e89e9dfcdf6adb56e976cefa8db48d9df4ffa6f98b677d73c65b90eba7e1fe7f857ec592b66db (by decide +kernel))
    (k 8 14 0x3fec5f61ff0fd11dbd6cdfb03f46e9fe89d9dee1fa6fa2feafb1ae85e97dc874bfa6f8db721d21fb17d23689d8cc2df43cddd37c63b3fdc6ed37a7fd8bfb76d37add84366dd7afb9e57c17b8bebfe73c7ff27db0f4cb2074c36c3d2fdbd755f18ec6b707b89ec875bbe6fa1f69195ba6db7aed1fe07eddd87dbee44ea1f55b713b3fd97f4ff43f5f743f607631b44ea4eccbaafb0bdbef687e9bf70d21d89eab7e4b71598b72fb36ec0759fe77d57cdda53677d57cc39bb45ee93ae9913446cfff43b70c7fd36d49daefd575bb721b62dc6ed27addd88fb3ee2f1f751b64bd3ffa6ee4ba35d90db774634a6d8b707b2edc3f5f744e3fed2ee43a6d957ac5b3ee9f74cba7da1f66db70d90edb7acfd90d997507a65f74ccfba3ea4eca3b179b767fb80eb6fd27246dbb66dd73e9fed37773d7feb6e11d97f4d36dbd3bdc3f5ff24ed8f653b (by decide +kernel)))))
    (s 62 (s 74 (k 7 11 0x207b07da3d98f547e77b87eb77deb4af6bbf25b95ec97ce3b25fb6db76afda36d7fb25f83eb3ece3a93b4ddc4f4ffe8d91ba7f947755d4bed16dbb47638dd0ed27a3dd7afc96a8f9fedebaabd92da36cc371dd28ea6fe3be71b9cec9646dc06e2fa63daefc87e1fa71927eaba53745ba0ec3f673f2bb95ed77e53e678e318ee4b6c5b (by decide +kernel))
    (s 114 (k 6 9 0x8ae9df693b15b4dd9c7677e89d2fdd0ee07b3bd49f9c6d07a63d2dfa4e38da6edd3715d46d45dacecefe2b76db80dcef513a5bf56ddb61ae9de94fa276035f6ca3b89a235b6e8b76dda4fc56e73afba3b719b (by decide +kernel))
    (s 54 (k 7 12 0x1bf52fe31d9dc9bb67c6fd8cfbd670ddc764bf51d3ffb8633e9bee53b71a03b21b4ddd36dc3af5f92c9df9cec8e4dfc97e5375db16dbff643e6fd9cfafed37f1bd4dfc074ff739f70c87b8bdc5762318f64b711dacdc9750fa7fb14c71a9f701d49c7ff7fe8efe4b3ff637f01b4ddce6d27b07da5f9c7603486d37723b7aebff64b6e1b59dbd74ef24f63f6a3d49ec7ee8767ff4bec8e8cdb6ed47b01d81d90f4b767797faff8c7e29d43d9ff58769bb87e92fd8714e4bd94f4ef18f5ffb25f70da8ed276c7b (by decide +kernel))
    (k 8 14 0x557673f29883f29d44dca74ffee9b7aec77ec3b25b9cfc5f6cf52e89cdda536b3b92ed0e3ffa366ddca76234a753b496e53b01d8ad98f64b701daeeaffe4b69bf38d97750fe5b947236e53a3da0fb15b3fdaceea7addd3fdc0762be8db6ddca747b31ee93707d92ce9a53f25d8ada2692ea268ad43b3ff9c7653ec7f62dacf64bac7b70db8758b276a8ed16e8fa93f80ea26cfff03d70daced8bb29fa8ed16d8f771b62ec7f4ff687d9dec96a1d9ffe97b17a336b3b92eb763ffd175bbf19b6ddd26c8b69dd9cfc5fe47467d27a5198b73bd6efc6670dc076a7a71b80ec8f62b719b6dd98f4d7eada8fa93f1cea6ee03a87f31d499bbb01a53671ba1da77673f17d99d23b8cd9c762bb19b70dacee07b45d62ed76cb76e1d51f9decd3b07db1dc6768b697b92e98fd0f41f653701937697da6eb0edc3b29ac7ac5baeda4ed8f721b (by decide +kernel)))))
    (s 55 (s 89 (k 6 8 0x23bb1ddaadbff6abf01b46ea267ada6f653eff9cf2b6dffa7fa1fa93b40e99ecd3b1bb99dca762b22656e9ef5bb6f9b90ec3ee2f6e1d4dd23d43eba6c6b713d4dc8795b729da4d49d3bc87f22dd2f4f7b13b7cd92746b45f5373862edc86ce3725b (by decide +kernel))
    (s 99 (k 6 9 0x49e9767cea36d1ba6bb8cecbf61f677b3bea1fdbbb13d92f9ded276bfb30ec3f653687d8cec4e3fdc0ed0fa978db3d6cb748f52fe878ef6adb87eca76bb6ddf46ed27c63713d96ec66df365dd89ea36dcb689b (by decide +kernel))
    (k 8 13 0x29e9b635ea36d37addb9cec5687e98ed5b6b7d75fc3e62ea2756f70f88b6c3d8bec96d5bb0fb56ea1fd6f721b5fe9de62ea77493376d37721d46cc5f30cadb40d84758be29d94ec97e4bac5b20da6ec4ba97d1fe976ca765f8ef2b6cdb703b35ea2692ec9758b671b46fc0f52faafa9fe31a576919bb671d90d03d57da274e316ed5b6ebd92ea3662dc875bb6add92f94f53be63d46dc3f4abeadb38dc3f5c3a91b6edd3ee27b038e3a63f29c8db6eeab64bdc0f62721fd1364bb3bda1f64be77d35d25f20fa36e5fa77f4ee9564ddb76e2bb17f43cadb40da4f453497cbfa77b2fe92f4b764bd3bdab6cdb6f9b46ea7680c71d4dfba6e67b55d2eda3644dbdf6272274dbb13f94dc0edcf0ffd0fa7fd38ec7ed37635d31c89b2ddbe74bf1ded5b6e5b (by decide +kernel))))
    (s 97 (k 8 11 0xffa81d3bd11d3ddadedffa4fd3dd9af4ff6c7d89e9fecef68db49e9df62f376e07eddd3bfa5fd273e6d8b6e5d40d53d3bc77d8cce5b8cebe6c5b72fd89fc3e6dfc4f62f4ffe23b0fb7cdb76d076f5d6ef9ffcf7addf2ec7bd3ff8c6d8f6f5d2ff9ef50719ee03af59b7f03d74d9fecc76c7d72d2fd2fdb3e7ce97f607f19d89cf9b6edc4f58f67fb3bda26ccba69f81eca68bc5bd4ed90e91ebde63fcbec9f6c7d38ec0663f946cb7b119eb4cf66f16fc73ac592f703b31dc8749fe89d7aed2ee4319ee2f6ffb3beb97d9f64fd49e9b6d0345f5f328e7dda074db0c74efe818db3a6e33a81d36cc5b90dc0ecff69bb (by decide +kernel))
    (s 48 (s 125 (k 6 8 0x87add88be45d63da274c7f25d4efb175bb677b7cda2755b396d5bb1190371dd56c7fd62d2dd7cfadedbb693d6ecc791b695b (by decide +kernel))
    (s 146 (k 7 10 0xdbd59d03d3bfb17c8b69dd90da3755b206d6fa3fd20fa36d2b69dd99ecb7d3b486caba9d903719b46eacfce3e65d70e9c7ebb645b5be8f7d5be41daee8f6d1b695b94dca7633e6b8cb21f527377d3b1c6d0fa35a33f03d49fb77ccb6ddd3beb77d0f69d91b1c6d67687d3bfa77ce3a8db62da3752b6f9b (by decide +kernel))
    (k 8 12 0x151d8ed11a8bb01f9cdb7755bae5b43ec86dbba81b8cda0755be45d44dc4751badda736ddd8eec06e53695b5bdd17603eddd40fc66d2bb11a074a6e1f719d90ec7f653745a07b2db6edbe6d27a9592bb1db44e976debac59ebb0192b68db38ea8f51369db4aeadf62f6638ffa95f51dc0f64325ed5b6dbd7aec0659d9175f3226e43ae595b62db81ec8752b3d6e33b11f49d45f7ac8db8cec76d8f63fd67fc0fccfef5d94f96f5f3645d11e917ccb256df3226deba8db3fdcef607f03d67da5eccbaf9d29e99e32daced132374cba7fb4ada4edbb733b (by decide +kernel))))
    (s 125 (k 8 14 0x24f59fb29f4ddcb758b69bd38fa2662c81a2f701d4acc5d70cb7887695d6eda6e81dca7487a9b927ec5b56c77d38fc97d3b729d2fec96dbb72fd44fc6765366bd8ad98fe4ba6595b1b6e53a95b96dbe6d27b019131b752b6ad9cb687d7ae9de56fc7655d98f667b3f90f6ffb63da775cb3d7507b29d38db964ac93ba5dc675eb4a7e031b7d3b0b6cefb03d7cc65b2eec0758b14643fbe76df24ecdb671b3bea26e3ba95b21da1f4ff1b764bb2db62da1f513466d8f72dd7cfbe762f2de87da5759f729d80cb7dabd98f513e39b4aebe696f996cff6ddb22db7753740fd27a83937497e33a65b94e9c7d3b24fd8b6ad927addf3bda065fe9c7cc76f9baaec07d132b672d98f5ffe77d44faaed8f653b (by decide +kernel))
    (s 41 (s 146 (k 8 13 0x2a7ac5f40e9de5bd9df55b2dfdb7b138f768db5bea6ecffb17f8ffca763feb7d94fc7fc676f9b8feb7649ebe6cef6add74cffd4dec5edf36f9d46e99656d17b9cda06d6fa83d3fe9ded276dbba9ebffc8ff178bba71f4dc93f94db1ec7f6ffd96eb1765f2b6d236dbda1cc59276f9d6dd2ff46dc7fe67b51a2fb33d7cdb16db7af9a536ddb90ec0fdffe77d62fa46cbba71f23c93b63d8bf6232ffd2fa2f98faa38736ffb41eaded2726ecc7693d46c77d89ece6df3671d48d2fd90c97b63daaee67afff49ec4ed8feb3a77a8dd8fdc4fdf36e1b (by decide +kernel))
    (k 7 11 0x44f497b139cb156dcbaadd7cd976cefadbd22f9ffc63677d7cdb76deba5da03aa3d3bcc5b36dadf47fac7b88e9de38f9ff62771fb56da07513af9b6eda46cefa818efa89b2ee9b640eb16e3315f4f7386d0769db89ea074ffab3ba5da27603edbd3dc71b56ec4ee3f6f9d6deacedb7a7fb89eb6e3ddb76d1b6bfd23fadf5bba81f5ff98ec9f663d27fbfe33da07677e81d73f92ecff69bb (by decide +kernel)))
    (k 7 12 0x123a65f94eb17d2b65d8efaf5d62d29d8ddca748ff4db62ebd6aed9c6d03aa3d3bc57b3fc65b21ebd760320ece3ea3d3bcc5b48d9b6ccbb4fd94f97638da5644d1db94ece76534b662d9df567a719071de94d9df637e81a03687b24e96e5bc83f1fec474b7687b89ec47deb46f61f3e681d9fee07b19d87fbae41d88f56fe7fb3bda26dbb683d2de90fcef65bd20c83f6edb874b7e5d91369db (by decide +kernel)))))))))
    (s 68 (s 114 (s 140 (k 7 12 0x4d760f1a7d4fa49b9aea9ec8c61b83e9ff6bfa6fb89dc0f5b7f07db3dbe69adc560ee9f6beda36e0fb3bfb8d17f83ec56d47b17dc8cbfb9adbef6d328e8fec8f65fb07b73dcceefb69db8bec7fe5319f4dfa7fb12dba6b6eaffcffb13b30dc5f647a6fb7dd17d8ffc1ee8b707db6d15b56dccf58f44f4ff65bda5fbef58f791b56faff627136e5fabfa274bf653b13b89ee46d5b72fd89c8db30dcb6db7a5fa2fa9d90767fd89dd5f627ea79f771db (by decide +kernel))
    (k 8 14 0xa7d7decb6cbba6fd22dca7e0fb13d2dfc5f627e6fba1d9fee67a61f89fc5e94fca76236e1b88ecb76a3456ec367fd53c8b9ffb07a2be49ba8e99fd1bf1fd3fd8c6e936adbafeca7d1bee18cfa9d94f22e8add0f53b236aefc5e7cdc5765b4575276fbb70ec7f62f767d9dd9193b5b7edbaadb8ada6f67347fe9ba879cf71db3fea2ea8ed476936f991be31b46eb8630dcb6dff713d40d2dda4dd0f5f722e99ec7e96d17b7cdc1ee63703d4efbff5ffa5db33ead63ed9c69adcd7623e7dd88fc1ecfbaada53f03b3fd9bf4e3e8bd4ef976cfb26edd3745d3fec56ca3a9bd3fc31b30d35b3efcef69b4a7e53b35b43e93fd0fa5bf40da2e4dda76cffa6fabf45f66b735d9cea4ebed8cee3fb03da6fce7e2f723d8add46defa51f61d1fda4d35f02d98749b6958fb4eed1b701b (by decide +kernel)))
    (s 124 (k 8 14 0x2b762be7ff31ecc640d39d9ada0763318f49be9395b715b46fc0f657b2fa6b446dbb711da4fb17dbb29f5bbb49a2f711d8bd51b9cdbf6ccf665d6ee936e07e6fd49da2ecd7a53f7dfca74bfec3b6ee96fd07117d0fb3ff96cfbb61c7fb6ee997cefaabf41c45b59c8bb2adc674c7a95a634669adc5f57fa8da3372dbb6ecafe83f2bd45ec4ee73713d9cfcc6e333f6e3fb5da7ff51d97fc4f63f739b12ed77e5370fd49fc66a2dcbf65741f65378df8bec7e45ec4ee736fdb9decafe57b11bb6ec7ee73f11d8fd55b9ade37647f07f88cfbd70cfda2f719a5b6ddb30dc5f66345f51743f6274c6dfb655d19ec0e38dc5656da2f63fb03d8bdcb6e27afdf88dc1f63fe87d87de1765ff11b9adb76d2370fd6efc7f517b13b8fec5f66744edbb739b98d19a57b31a0743fe67aa7a3f719a6b677db8fc668adbef5bbb17b59c8ba5b69db (by decide +kernel))
    (s 74 (s 48 (s 148 (k 7 12 0xb7d8ef9df527a93d49e916e5b4069ad9c6e1fa5dd31fc5ed6f6bfd31fc5fdb71fedbb677d3fc51d8bfaae5bdab6ccba91d87ec6e2edcc6e83b69a0366bd8dc87d55d2bb6dc63f51d33d49db76dfb6f5d49c71f59ec0e1ffa1fc4be6bb8debd758f40e1ff99ed9fa4bd5bd8c6cff68db (by decide +kernel))
    (k 8 14 0x3bea1f4d76ddf80ec5e3bec5fca3677d8bfaaeccb2dee63b2df2ecada07b3ff8dd45a2fb01b8becb6e27b11b6ed9fee07b2dd88d97662dbdf68bf01f97eb77deb446cd7b31d8bf9fee5b68db8bec474cbb17b32ed46ccf651d8bfaae32c8bb95ec0ea3ec5ee5b6fdb9aec77e37f17d8efb77d1bb2bd88fb76e6b775b9aec47cbbb1dbaedb77603b03a3b713d88dd16e6ba65f8bec6e46dc0762fb1bb7aed1fe0322ecbb6fdbb4dbf7663f13d95fd076076c5da8c77d5bfbf7517651b98ebefe272dfc5fa7ff45dd06e2f72db81ec6e45cffda8d9ffe2fb0396f6abd28ebd6dfb71db8bec0e7acddf8ecf5d2eec76ebb733d95d6df8ed41f46ed4633fa2e9cdbf6d8bb61a27b03f6edcb6e23779b (by decide +kernel)))
    (k 7 10 0x3d7637e7ffaeec6e88e90fdfbb11a27667b53d9af6bbacfd9ae916e07f1bb3fd93760720f6bbecfd7edbd6d273d754f667b7ddb77623af5f49c5dfa2d1db2ee947653196d9fb118d7a51b73d9974f70c6d273f6d17683d21cb7f96fab7693b35f3bed6fc876fdb8ddcd7637f11f3feade56daaf657f0fd94fc5ee63b49f9adbf6d47a43d2ed917cbfe7fd8bfadee5b6fbb3fea9edeba6995b31765bf17f88cddb87eb9e27e9a6cef3f6d17691b (by decide +kernel)))
    (s 64 (s 129 (k 7 12 0x48f69bf1fd7eda7757ff17f7beba691dcd6e03f63d80c8df91e987d5b6dda8be9dd61fd1f56b6fffa8ecff693717b4eeba66dd23ba6dccf62ff13d6dd39b7ed9df603b3393bb0fb5fdba69adc66e57b3fd99fba7647745baded16aec8d99fb1797fee99bb735ba4ece689fbf6e23769d30d3bda1fa6e95eda6dbb71fd5fc5ffbaea77723683ba2ed3651cbf9bb73fdaaeccee27719b91e897667745d4dd3bfa2eccee6b466e0371db (by decide +kernel))
    (s 109 (k 7 11 0x8ceb7621c67d3fd17b6eead7d07e7f87f719d6eec5fe036ddd8ad19f7eea363edcc76734668bdc3ed1baf7b6eec5fd07b2ff8bfbf6e93677b87ebf698fa1f42f701d8cec56d17a51f43d31f8ccfdb21db9ecc3affd8cdd17cffab7a1fa61f31dadf61ff01a77751d7ffc5ee3b68dd53fa374fb717a2b71fb (by decide +kernel))
    (k 8 12 0x7fe8fe43ecefcef723d3dfb7756be67d51c7db43dc7edffb239ffb2fae3663f87eb0fe7768dd7ece1b7eeab67deb76d0f711b3beb9e80ea0f6032d6d0fa67a03e7db51dc4761feffd8ddc3f5ff41f5cf733b5fdc47623affb37ec8ee2769dd74dacecffaa3a0fb51b27e99f49f276cab2ded3bb19f4eec06d47f2fda5eadfdff67fa276bfa7fb13d7eda1f62741ee63b01a7346687d9dee77733d97fa8eb5ec8f67374bf7fda0f53ba83f97dafe83dc07673afdb89dc7ee33a9dd20d33f80dd2762bf07b41e90746be9df41fa1ecc3b19f51dbf6dcf683d45cddd2df98fd0721ed474bfdf7b3ff8dcbfb56ed17d17b39f7edc4ee23717b (by decide +kernel))))
    (s 154 (s 109 (s 24 (k 6 9 0x93d8fe9dee53f03a1fb2bf7edca7673affb9bec77e373f6deb68dd7ed299fba718efa3fb61c9db3fed268be96f587677b2adc06d3bb1df4eebf6a4dc5f603e9df94dcc6dffae9b (by decide +kernel))
    (k 8 12 0x7eec3f517afdb98d92756b40e8cda2f6a7e8bd3bd9c753b717d7ec9d923701b80e9dfcfb4075bb4dfd1765db94ec3fe075276534c6e3340f5efb038ef6c3b3feace2aec07e3f6a7b12dbff633addf3ed03b74d9df663a7fb7eed37e03add9fbf37b45da2f62feddfa9e9de45fbf6d236ffd33e93ed8743f5fb22ed3b729d81d2bd7ed9975fbf31b45ec0fdbbf1da336e996b701d3bfc5f667b0fb8fdcef61fe93b80eda6c1e9ee8cdc0edbba3ff2dc4ff45c65b8bec07e77b0ffb8ec0ee77a4ff19edf6d1b775da2d1db8cd936cb7a8da73b19ae372984ba51b7ad986c13737dafe9dfcfb47ee53f03a6fafdb9ded3f607717f8fcfdd6ec55f8bebf7d3b749ba7ec7e45ec0fe3f45ee53701b8bec6e7efbd6dffb039d371fd99d03f2aec06cc3a8ba3b67da33645b (by decide +kernel)))
    (s 89 (k 6 8 0x41f62fb33a1f661f3fe916e93b0fd98d937d0719f4efa9db80da8ee67b0fd8bda77cfb46f663741d35ec5ecc3a55f4ed33b80dafee3bae9b (by decide +kernel))
    (s 99 (k 8 12 0x51d7ee9ef66ff1db2ad8ff4d7ea3893711d48dbf75bbf45d48dc77653b01b2ad976e33b2ff5fcbfd5ac49aeb667f9fcddd94fbdec4b72bd3dfbef4df76bda7c4fb7bec4643da4f4abb03b5fda8e3decaf4df64fa07abfb49ec0e43d99f5fbf29d24da8eeeb6bfd8aedd6ccff2d8abaa3d7eda3694dbdf587b3f9ef186e73625b18dbef63f3168fecb662cf7f7adc7f6036f7daad55d2edbdf657efb9efb07bc8db167bebd6e47af7f80dca6e5ba87d99eafef23377cab68ba33645b94ecbf57f466e33b1db8eec67e53406e2fb45d3fd49a037119bbe91b8fed163fcbfd97d75d9cdc46e03b45f2ad29b80ed16bad19b2aec67d1b65dd26cf5d9cd9fe97ea8e6efc66e3b751d45d39f32cf59fb661b61ea1e81e98fd7f6ddd94fbded6b609b (by decide +kernel))
    (k 6 9 0x61d41c5b93bf41d8bd51f1fec5e87dc676032d7e2f4eed7f747dafec8ed87b3bb30ed46def711d6ef9f674da77693ec3d35dc776234a7637e77d8cdba6e0768bb (by decide +kernel)))))
    (s 164 (k 8 11 0x23fa6fd8fcbfb37ec7e89dcff57fa4fa27ab5b33dbef4efb2fb61e9dfe27655b63dc0f5fbaa7b34e9f6dfba7dd7fdc67587e7da07663b94e9c628d03923addd3ffc0ed8767d8ef6dbb63e9763be9a681c69d35d9bf66fe5db89dcbf5fbf03aebeffd7efcdfcbb6dbb45dc7f5fbb51d9dd17b5fdc5f4dff1fa2766fd2ef9a74dfa77b37ec0ee2768bb8dea2e24f95635e9de37d19f4edacedbba7ffa6ec5fdfb6ddd3ffb7762fefdb94d9df62b651d24fc0f603377d5b156e336dbb22dc7f653afdf96cbfb37ec7e89d9bf60722ed0fafdd89dbd769b4c74cfe8b9fb6bfd89d15b24dbef57fe878ab6c7b5ae9be33fcb7623137e0328ecfbb2d9fb2fecdfb3bda1dbf689dacee2fafdf7eecc6ce3a7d9bb40762fefdb94d9df4b7e9df80fc56db7631b (by decide +kernel))
    (k 8 14 0x1ebac5d30f956b6dba74e36e9d89dcb7673ae9a236ddb96ec4637ebde74d03b45dc575ebb41f98dcbf62bf1d9d371dd8eebd66ecfdb9cd9df63f40e5bfcc75fb729b6ddbd75b7ee994fedbd87fc1e94fcc7dd31c6e63ae9a87f41d7edc4ed676c7d96fc5753bb2dba8db867aec77e5faf7a07a61f6edcb6e236b7d7af9ff627b4df81fb16e5b6c5d97e956a8dcbf62722edfb6f5d8becbe6edc46e7372dd70fb875b71066eda2f493a5598f6c5b94db6f6071ffe1fb0396f6e9b94ecb65fee3621dc7769b4b68cfb1670cddb8bec7ed8bae196f1bee03a6fd3bc5db3be9ffe7720f4df446e27691d6eea0f4df67fb7bd29d3dce9b81da2edebb01a03b17fa1dccf627eadf3ed4dd37e91ed3b719b4eecb7e9b467dc36b3b9cecb75bb4a6e2fabff61ea1f58b713b3fdb865ae987c87f2fd45dd4765b1df69b6ddf56c55b8cdb1eee3645b (by decide +kernel))))))))
    (s 64 (s 124 (k 8 14 0x31764ba71f91ebdfd8b6fbd30c95b46d9bf6bb13758b496ecbb1ff57d15b56da575fb6dbd91d03f91ec46e47b078cfef7a3f6ddb38ea77dffedb92badbd99d986dffb3f92ba61bb1ec8645dbdf60f20f61f6c3b31dceedd7b21f5bd3ba07a4bb51e9df4e3276d7faa3937631b8fec97e7f5164eec86d4718755b497d2b723b4eec9755b725d46fd275fb695b9cd90f53ba53b37fa2f4cb6c5d56fa9e62ea4620dc4ecdfa9df5fda8e32e99e30cb7f33ea9e3dda56c3768bd45e9b753764fb90fafe51ca7d98e986d2b663b8bdccf4c3b3f9ef496d1bb0fd8ac9db26dc5f5bbf21f89ea8e8cdc0edf7a91d4dd17b6eea77c53677b7bec8fe072bedc36add6ec31d81db1762b3ee56e9becc316ed2ba61f8ad13d72fc0e37fc7f5c33de6ed936c93711d53f9b762f683d36f90fe7f6add6ecf7b6ee93760768bb81ea8e6efa76c53687b (by decide +kernel))
    (s 116 (k 7 10 0x44750f1fe88eadee3fa87917466d17b19f1efa2f5bb765b26fc8f607f07d9ae9b7ce3703d36fd364dd9f6e47a5fd9dd03f91fcd6dbb6b7d59ce7d36d21b8edc06e9faf7abbe8bd87fa2f66bef7b8eda1f5cfa6ff45da6e56dcd7517e87d38dcd760f397d3767db8adbff607e6ff7feceee0faff9cbf07d7fcb3b67da8f537eb790f69db (by decide +kernel))
    (s 140 (s 20 (k 7 11 0x29fa61d62e9b6e7365bd31f9c65adc774b7aadb36f8ff4ef186e7f6fdd56e90ecdbf25d6efbf630dc6ee37ae59cba5bb24d4bd8bec6e51dcff62ff2fb21fc7757fee5b36da6ee37aa397f31e3eeb766ddb6f63b396d2f731d8ef9475c32d762fee189f713b8bec0e36e92673da1edbbab7f6ee98edb768bb3eea6f5bb6a3f89cffd9ad1d97f723d6ef9b75ffb13b38dacecfbabfd89c71b72da6f49fb13f9aeafece36c5aabaddd92dce76ab476c83735d9cd03f91cfdd8ed51b5fea8e8fddd6e2f69db (by decide +kernel))
    (s 52 (k 7 12 0x4eeb774c3725f4ee9966ecb5b7debff567723d7fd03ba6da7753727754fa8bb4ee906e2768bd6ddafe46e9f7ccb28ed8bb01a27ea39bbaa7d62d95756be71b4ed9bf67f277d3763fba8eb776036c596fa6bf6dc8bba8eb1636e95680da6ecf7a41f6efb165ae9c6d3b609b8bdb1f5bb36fd471c75bb2ffd2f721d35fb775b768bb27ec87cdbb01f51dafe4dd98ee73b23987ae5937b21b35d9974cfa7db51da6f4fbab3d38da76d7f6cfb (by decide +kernel))
    (k 8 13 0x46ea766efa7758b2ffe6b69b9cba8b917a3db5fe956d9faa397f3764dc9db26dc8f68b187d3bab5b6efc6f547a9db90fafe9adbff4a7e9bb1fdc5f507abf96b68dd38f9965afb6f5372768bd96ed2fadbd99d95753b45ed4f136e3f6a3d4dfa6f5b7a97b2ad9f74c3725d7dc83d89ca397f45ed3b677b70eb3e30eb1699da9e4eec5ed7fa8d97fb6db8ed35b90ea8e5fc9bb73da2f69bae194f713d89eafe4ed9af66b22ee2f6afb81eb1e6ec7dd9cdc8e72ec0fe67739d83ebfea2dc1f673556e3f64df38ea3755b67db23e7dd83d23facdab74fb186dffadbf38eafee2fb03f8eeb7688da1edcba05bbaec3e51ea1e3edce6d2fadbf51d23b26dd46cdfa8bf7eea6e99ea2ee67a6bb90db87517f33a276bf98b67dd5afdb74fbe4db91eb9ee2b649b (by decide +kernel))))
    (s 52 (s 164 (k 7 12 0x4eeb166ecddd5adc075bbea3a274be4eec0681eb16dff74db4eea3749bf01b5feb16d2b48753bebfd62dd3f647406dbb6fdd83e90689d9ff603ea3b41ed3fe5736ed3babfb48ea56c3768dd4eea3637ed3e4ef9c6e036bfd62da77643ebf9b7376d23a95b1fdc5ec7baddf6ee936c9bb51b4aeafe62dc874fbec5a2b71bda6fbf68bec5f5fb739b1ee9f636d4df8bebf6e4371fd4aeafe8bdcd6d07a7df90fa8e8adc06cc769bd5ffa8e3efcc76433f64dec5fe43456e0366bd5fcddb4accfb (by decide +kernel))
    (k 7 10 0x123d57d23d9afc07d6b4eed8bb1fd9dd31b6de8c7def4bfdb7ab7a3b67dd53cfba47701b31dc8762bf01f72ecbfe474c6d9f695d8beb16e4bf17d46c6df62fb1753b725f20dbf758b4c6e2fb25d2deafe8bdc5f677b51d8bdcd6d1b77db3eec5f64b65bd8bfafe9addb6d7fb17f8beabed37b17d9adceee9b721d97fcd68fed3769f72fd90c9bb8bdbf6e03739b (by decide +kernel)))
    (k 6 8 0x11dd36f937d1b38646ec7626fa56e3fafb8dfb03b98e986cdbb25f92ec3eea36adb36ec0f55b749d98d4db95ec8fe8fb13d90d1fb8bdc96e6bb11b31e9af4b720ea4fc5edfb6c5b (by decide +kernel))))))
    (s 72 (s 124 (k 7 10 0x31eca74abe61d8ad2db36dc5754f236cefa9db41e9a661e9c6c9fa71d81c77b20ea9ecc3703d3bf9c7d3b6ddb8becb7cb7a55f36cf7d38dc96e27a5dd36dadf5c32df4db78db45eade70c5dfaedc5f4e3b49a0f72db94d9074efa71b49edafe87641d31e9de38dadee27ab7ad7b43ba4dc56d5b747d5bfcc67ecfdd31e9fed0fa71b6edc7f60fb49b96fc5f6633f6e53695b (by decide +kernel))
    (s 116 (k 6 9 0x9dd94fc0fd2b4a7517edba071fed5fb29f88d13f45fc07507a77917f0fb6ddcff5171b7d87a8b95b729f4ed03b5bd9c760fb29faed9b7e43b1f9bb735b (by decide +kernel))
    (s 52 (k 7 14 0xc3b2fd7eec86d17a77a6b701b9ae8a6e2ba45d31fb6f57f45fdbbe55f2eec5fdfb739b6debf7e536ddd3beccf62f29e45dbf6e43701b32da7757ff01d9aebf7d1b407e936fdd7ad29b6ddc5f5bb23663d9c6cd7b17d51cc3d9afbded172ff5efa77b36dc0ec8baf7d9afb76defb35f46d9b663db16e53a71d9ce9ee62db76d8bb1bf45c51da4fca7d6fec5a5b66db88ec0e8bd4ffa4fd3f6c345fe736c5f45ecd7e0368bda4fc0687ed7762f71fa93b17f9add3ee734a6dfb695b (by decide +kernel))
    (k 7 11 0x45d3fea56c83b8db27eb9f4dfe6bb45fa5662d9774efafdf90db6f507eb7d3bd9b6e27af797f1dfd5fafdf8bebd6db766dd53cc7b38d9c750730f5472fe3bdb1e45cc5b45e977dc3a71f81ed26c8b661d38fa2e63ed6663ec0ecef66db56db17517e8df41eb1645fa0f54f3ef5eb53e8dd9ff66ba83f57da2ed2b6fdb8bec8657fa2fcdfe95d7dfa3638dabf52beafd49c8bb3fdab6c93729b (by decide +kernel)))))
    (k 9 15 0xadd36ec97dbb3dff1be7ddaadb1ee07ab3ba4ec0fd5bee5b3bec0f52f703d4ddc87607f0f8fbafba4b44ed27639b3ee9b7e07a97b3ee9865ffa4edcbb1393b735d36ce5a2b126e53a9d8fbadd90febfa6b693d7dfb96c53719b7de9df53b68da3fafdd89dc3f6274cedf723763fb0390f717b6edc4f653e87d24fd56e2fb2db56da1f68ff29a57b1394f72dd43e9dfe8f6fbb90ec4e96ea1ee67719b96ebefd1baa79ff456df7b17b3bea3659e9874ff1ded5bb3ff29f98636da4ee27725b7cdad7507e87d43e9f6d0fa7f93764bb94ed57653f5db88da6f647eddf43e9efd6bec38db66fd91fcee37ead694da76cef73bd36c83d41e87eca3b03d94daae31c35b61e9ded2f683d0fc9dd61c77b49dc0f607a779076f5d36fa9ee53ab5f18e92ecfb687b6dda4f6071b7dffb1db3de8cf4efb3bb41da76c93a9bd4ec51a53e9dd67d93750f64fb18e98ee23b45f80ecd6d3b51763b66db3edb96cdfa77f83d21d37fc66dffa6f9376ffda1ec3ee3ba55f4dea76cabb21d4edc96cffb33b37da4ee3badd8cf4576531df653f5db53c6db43dacedeba6df8eebdf63bb45b72c49b2de9b6cdbb01b3eda56dd3671f (by decide +kernel))))))
    (s 90 (s 72 (s 109 (k 7 11 0x41e9c674c7da6ba77d43cfdb27e9a7cb3a69f37e9dee2767196f689b46ecc7e6ba6fd5bda368fdbf75bbf11b53db775bba71d34da0ecdfa5bf3ed9c766bf09d34fadee27b2ff87cfdb44daaee6ba69f3bec4695db77d7fa779134c6e43a7dd9adba6d2f687d81fbdf62be59f46dcff637b1fb8fec4fceff0fb90ec4e9fec6e8fdc0ed6f6adb (by decide +kernel))
    (s 99 (k 6 11 0x23faad9372375372b684dbde4dea362aecffdef426a1fab6e67a55d9fdc266edc46d1ba6ff3dd43d4bc87b65da3763fb0791320767ff0992f6abd53dc5764326edbb669b43e9fe2cea36cf7afbd83cc3b4bdc47537677b (by decide +kernel))
    (k 8 12 0x4d74fb1ef4d7ebf9fb68d90fa8da4738751b1bec87a8da7ff0989ff1fd90c87b5bdab6e37a6ff7bea36dd3ab7b4dda1f4f7b23b94ec4fe4313fce3a75f38ec87c9f1eedd3689d43daded6fa6988ba89b2cc6fb4edb77603377603276e43b3dd4ed05b82e9ef63769da7370995b683d6ef9f632ecae53da776732df56fb15b84dab6e2f681b5be9ee2cfa1f4f73a6d9fb53f83eccedcf6c3d37fadf56faadb3aea6edd3677b38ea77dd3e75d88fb76cd36ddd6eea269ddadf4df2df6776ddd44eab6e23677b8de9cfe6739ee2f6b7d44ebfec47ae7b37ea27cd3689d43cb7f44ea0e37d9dee4bb29d11dc876233fe65d9c74f7e8796fe89d61f9becef6adb5bea27e0f26ee0768bb (by decide +kernel))))
    (s 64 (s 75 (s 68 (k 7 11 0x65d98ee47cdb71dd80c6da13b2ff81cdb9bb66dd6ed35b38dc1760336f5bb67fb73ec4682eb2ee0bb39f72d31b72ebdf607701b46dc47517a9da2b731d6dfc6ee2ba67d51fc168fddb766346ee9372bd88fb1f63b75fd88fcbe8fdce6dfb73bd3fc3ff33c23a1fb03d59d57f88ddd6e1fae5a5f70fd22ec0ed476ddd88fcbe81eb3ee7bb03f7fdafec7fb0ff7fd0fd3bdc6f65743fdfbb3d9ff711b6eed5641ed1ee6740edb7719b (by decide +kernel))
    (k 8 13 0x203b03d67c9dfa4ea37ce31f6d3ba65d31f9fe90ec47e63b3bb38dc56dfba9df9aec56e936ddb34dc5751b21f5c32366de8ffe87e9db8aea762ed9c6e4bf11d6decbee87b11f3fdc0f5c36ddb43ea1f60fa7db4ec71f9adc0f5bb1fecfba8db80dc26c73acb8c3abff9eec566dd9a6d07e8f97fa69f3bd9df61fee1f3ae98ec536a7d67eb0e87ec0e6dda0ecebadbf3bd906d67a87f81eb6ecefb1f8b7a699ff71d9fb687d70f8a7cdb665b36eb767ec3fd65c6d90f6cfd81e9b6d3b2fecdba3ff1cfc3f6a3f11f6ef9d6cd3b3bf8adb6ece36cfd2fe9d6effe7b8c339759fe35d9efc0f50f276e2b386cd36ffd6de956d1b2fe38c5bb5fe9decfb719b (by decide +kernel)))
    (s 83 (k 8 11 0x3ee9f74e314e8bec66d3b719d3efa36e1faffdb8dacf50f6dbda4fc16e33b51f5bd17b6debff4c7751d5bd17baadc1746f689b98ec675136e5f43fcbfe27ac7f82ea1e95fbf763344ed676ffb82ec175fff3dda6fa3760b713b59dc8ed976add84f9d750f466dcba51d9efc8e59da26cebaadf84f9c751ba8795b719b89ec26aacdbd59d3db6ed45d43e9d68edc66d1363fb20e98763367dfa4eb76cfba7dda4da2f4fbf19b8bea1e6eda26cd3711b3eec9755be7dd7ed01a93659ba4e9f7cd3725d80c7dd32dc5f55b709b31ec27e2fefdd59fb969edb6f5fbe8da7bf2bb84ebf687e98fceb45e51d9b75fb21ee8fa8df82dcc6e2fb95d43dccfe47406d136e7b (by decide +kernel))
    (s 78 (s 68 (k 7 12 0xff507ecff5ffbff4cf45fd0f68bd8cfcc760be83d3bfb6ecd3b03f1ffb6f4cf687b2adbf6dbba87d87ea1fcef713b12e9afd47b01f9dec7e89d9dee2f701d2fc3ff1ac43f43f9a74bf1eed1740ed6f64bd5ffb6e6de9bf56767bb65e97f4df40edcf22ee07adbd9dd8ff4b7f17b7beb3ed07671ba6edb743b719d7ed1586b66bd37d05d6dd9574d31dfcdf40ee7b68db (by decide +kernel))
    (k 7 11 0x237547acb91bab78831dee636ddd98ec06cab6fdd3edc074fb4e6e07ab3f3ecb7d3eebf6d6fafdab36ddb34dc5f627b03b56fd37693edd9c368d97fadb967a7bb73e97f59768bb2ae96e81fb2e7becd7cb3e77b41d9c6e136cfd5ff9ee38fc3f5c3e6bd67eafed17e71b3edc8f5f7b138f74ae8bd9c74e3a7d8d36b7d2cdceecef6cfd72cfdd3decd683dbfe8bdc7ecd3ab395ba719cb6cbb70ea2f4fba83b3de9bf4e366bb90dc7762f51f67f3fee27671d8bfa0f5ff6bfb3bea8edbbab78ab21ee07719b (by decide +kernel)))
    (k 8 13 0x36ec274ff67fd44fc662ddc2756f12f4fb166cffadd913677b45ec8f67bf21a4b4e6d1bab791368bd72ea2ea3da2f667719b3fe9d7e13703b8de98f6136ddf41c5bd3fd09f34c65b24e9a6bac5bd75edd6e2fb01f84d9874d3663b3edc5f613a598ef709d81db87dbbb03f84f9fed1f719d31c41f2ce9674ff68f95b701d3dfb6e8bc8f8fb68db59eb6e33fb774efb01b3efaff723e6db32ec0f5bbf018fb701d6ecbfb8cda1f4efb1bb6de9d633dbf6cc76cbd8fec5fe27709d81fa3ed1b6ddd6eea0e8ddc2687f987507e69f3bd17b84ec0ed6f711d8fe906dbb4c74d3237cb3aadb6ec1fb8beb6e33dc3f48b40751b6dbd6edc26d1ba45d9ac6db72d9fed136a3b (by decide +kernel)))))
    (s 68 (s 114 (k 8 13 0x1b7463ae9f5fe8e6e7ba7bf43c51b7fe9efc7329ecfb69dd61fcc763b277cf76a7d6de9efd3b735b38d9f74dba4d94766f9f7afbd53dbff62f3ee51da9f4dbaa3b9ada1ed1fa39d84dab7cf767fb91ebee9efd17e3b4a7e2340f5571bfc9ba7193be7bb1cdc1f5f71ff4fb73df7dec76d7fafb8fbf3df89e9b68eda8ee0fb3bf9ae97ece3276cd36a7d3efbef653e7df9ed9d6e33703d37e9d6cffa6f8d3711d38e90fc67711d88ebfee7766dd3ada1ed37703dafec4ee53f13dadc41f38d45f88dc7f68bf11fb0dd9f5cfb35aeb76df84e937e9bf1fd91ec5eb4dd4763fee7a1376db82dc17677a19a0bf39d84d4db26d9a6e87b51a9beadf94dcc6e97b17f82d09d1cddb7c73b6df26dc1766b3fe3edc06c9bb07b1bf6da0fb6df9dfcd6e3368db (by decide +kernel))
    (s 129 (s 77 (k 5 7 0x187af7d9afa1ecdfb11d21ecd6e77e87b59d9af56f22ecdfa69d9df9d643da368feba7d6f66db (by decide +kernel))
    (k 8 13 0xe9da4c7bf43c7f8dfa8bf36cb7b84e9dfc9be8db7feaffe33ee9d1ff9c645eb6e7bc6fb8ccc3b38ec663febff57ff49a336fd88b647d8de98ee1fa69f23c7f87f645d6ef9c6e6b6bfd16fc67e6ba31f9fdd1f6376f78db687b8ceacf68fef7d6dc77ba4db3f597671a6bb23d7bdc06d1b697b46ec7f5b767bd43cb796fb45b3bd9ff4b3f47f23ea1fd6771fd3fc77b34e9f68ec7dd9afc76abf836cdb71bb7fecefd1b3ded47735d38e9dfd17466d17b47f6dcdbd9adbf6cf7ebfd2ad3bf9afcef5ff0ffd7febfd2ad9b6db7b3bd87d35b3bfbf6d0f73fd27f9efc9fa43d27c87b37d97f683a45f30fa1ee13a6fb51eba667ecd750f73db34d9dec97a6ff34c8bb8cea1fcdf1b6d6f677d94f9df4d3f3df3becf7f03709a33687d3bfbde9af957e13406d1b69db (by decide +kernel)))
    (s 89 (k 8 11 0x3f75fba7dd24dc774fb47fdcf546db76e9a2fb138ffb09b3becae34e9f688dc6ed47713d2afa8f5b74d7dfb749d9ac71b4edbf749b527463711d38fab7cabb1b9fb645b8de95616c63d34d9b6cdbb198c7f35d8eecd7ca36459fb6ffd8decdfd9744e88d9fed4771dd7ec63d3ff9f7dfb0c6e23b19f3fe936cabafdb22dc6f447e718db6a7b26eb9f5ff137623631b26e9a7cdb69bb43d9a767bf31a7fb3df98d29b27eb9fe0f1ff60f59e19d98f4b7a71b37c49b88ecff49f6cf8ff4eee93709d51fc675b764dd87e957e634f6c13735b8fec5f63ff13b82c7fd3fec6ed4769b897adb8efe6bd29c6fb4ed966e27a71a8bb01b98e876cdb68db (by decide +kernel))
    (s 109 (s 136 (k 7 13 0x1df61f46749f67ddc4ed56c0dab751b4262de9f6e9fa63fcac7df84c31ba4db775fb517693645b7bebdf4a7743fb0eccec8ba5588ba87b41dcd6d1bba3a0bb6fbaac6db53dcd75d3f35d46cfda5771bd87fbfe8cda5ecfbaa7f6ec77d3efbf74fbf09863749b84ec6751b75bd18f9f6ccfb0989f67dd3bdcd6dbbb09da4db7766b645b6ee9ffc4719f5ef56ecdb6a3b (by decide +kernel))
    (k 8 13 0x4d761faffa336f7d8cebfeccf735d6efa3638da5fce3b13d43dc3f56fe4ff33c8bb4edbff48fab789f6ffd33c6dd21fa1fcff11eca7136dfbb37d87fdd6e1fb5bb2fdbf74ffa8db2cfba76331b6d076a3b82e9a7663e9df7ed31d82dc5ee5fa9df89dcbf6573dee27b05a0baf7b8ceb77657e83a6bb31f8ddbde43da8fd0fa8d93b70fb9dd9dee0bb37a47b09fa1dc3f4e33ff637f0f9fb6a7d9efa36e57717da1fbff66772394fe67d8dd438c7f2392f749d26fbff637f35d84da9ed47731b73d9df45fe71d3bfa1e27dd2751ba59f84dcd7663e51d8adbfee87a63da4f9b6a8da37cdba6396f705b53dc8f60b3fe36e9a7e63ee7da4fcef4db751f82d99ee63b0ff7fd1bb46e967d1badda93709b43ea37def6a3b87ecd7cf744f45ff05f89e9af4dff23b17faaf4e7e6f90f4cee1f6b7b82ed27663b05b9eda36d3b71fb (by decide +kernel)))
    (k 7 11 0x2b7627a69f4eda77677677f22e9dfd5bf11b39ecce73d9ff627a8db88fcd75efa4ff91dcf76236abb7be9efe27a5f9072afd1bb23f9aec8fdd367bb8fdaaf627f3dd46fbdee236a7b99ecbfe0fb35f74daafcd3aff987709d88ebeee3baddf9fd09a23f0fb31ea0e7fda1ed2f6f7d36ea3688fb0ec9bb1dd18d9b688fa0f4c7b33b7fda1ed376c7b (by decide +kernel))))))
    (s 56 (k 8 13 0x243a69f4bfa6e2de9a65fea5fd37176e53f1fd73d09b92da9f587a9bb2deb976431a6d2f719b3aeaaf53726f58fef7f24d9a694da9f52f397e13725f89ecef607536e3368db84eb77e07b4df90f9df51bb29a9bf03b89dc66d3b703d3aea7684dc0f68ff1fa336e7daaec27df7396e47b13967755d7bfc8681dca6d5b6a7d21ec8643f9d694eb96d57a43d43d9d750f13ed0fa3bb63db77623e7bd81ec1fd0f6aba6b735d94fc0fe3368bb28ea1fcdb697b2deca74eb1a6e2ba69f63eb96bfda1ed37675d81fc0f487e75f45db9f56f1a747f6e5d6deb963bdb9f5ff22eceb67bb45eaaed3b6e9b (by decide +kernel))
    (k 7 10 0x4ef6074ef49b68bf6efca762b21fd37f1fd7dc97b29ec0f5eff138efe7bb4edc8f547e9bab7a97b53ea1f5cb721917713d84ebfed67725b7decf74f7e8d9fff3bb59ebffe3f71190fa8bd90da5fe7ba7bf4edbff4b34d69aeca6e9bb1bf4ec3db51dc0ee3367db (by decide +kernel))))))
    (s 78 (s 60 (s 112 (k 8 14 0x155d44c87d3edc67cb7f21d90ec16e27b71ac34b6e73b1df9ced76c83b5df9cfcb76b3721b7adce76c3b39f96db76e67b1da9b45f70b74dd90dc66df7ae5b95ec7e8afd868beb76df7b19b7cd9b6e53b0ff37ea27d6fa89f6ec87b22d9f762f486e53a6b9f7e4fd94ea46e2f66db84ebee8cfb96d13b4dd38db17e5bb09f8bcddb9eecb68bd19b7cd9dee2bb17d20dd37507af9b8bd19b90ed1f69bf33d81fcf6e336ddb40d9ef65bb33d8bd21b37ec4edbb733d8bd138b7a61f99ec8637d9c6cdfa7b91367da33721d37e9b6deb6b3b (by decide +kernel))
    (s 70 (k 8 12 0x20e9362bc69f82eadfdff3e648dacf5b73d6dcba91d7cdbeedbba578d3edbd2cf9b67ad9df537246e2f689d6df8f7567725d6efbe6c9bb25947396dbba81b84db7751fe8fd7fc9bb44d29d92f9c6deba59f84ea3f5eb66d9136dbb2cec0fd1fe71913396d0330edcba89d72c59b40cafd4bcb3b30da475f3ee58efeebd59da0649e9dfd27af9f72cddd81da6edd7b0f8efe6d91f677d6debd6d1367bd67c59d44d05b59ddbedebb33f4df9a62dfb9f613ef5897e69a1f69bd4de9a67cda0675da075f3246cd766fb (by decide +kernel))
    (s 77 (k 7 11 0x40eb3fcd3af9f96fc0e5bdc0f50f733d48c59d21f9b6dcbb73b40c93b40eb3fd03ab7b1fec1640ec26df724eca773bd81f9676dbee5f7fd9c74a7577ca7b05b49d9f6d13a9389f24f58ba69f7cddff62f23fcb7b5bf92fa4f49b6719ff703b36dccf50ff03f27fa06d876c3d61e92ed7f24f5ef2fe7cdadf5271dece7aaff8feabe7cd9af47fa4bb61cb7d7fc6dd25db0e29dc0ed03703d49c818d7a5bb99fa5f5f3486cdb396e0bb01d7ffc0e29fa06d6766fb (by decide +kernel))
    (s 91 (s 109 (k 7 9 0x125d57fc3fe2fa359bbf4f8a766dd74fc0687ec27dbb677b8be9a74c3677f4ad9074c3b25d3bdd4f627a77b87dca760771db3bec4fcefa71b37fa46d5b66dd8efa1f61fea3a13661d84e976ca7a6fb3bd9df4dff29f9fec07e13709d82dc7f603476e076e9d22ec06e13e6f9cf689b (by decide +kernel))
    (k 8 13 0x34ec763de9df523e698f7b13b21d9df547673d57fab7d2b3af6474ee3bda06e2f68fd49e9ee83fa2622da3f60fa93b30d98760bf05d29d9efcf7a95b40dc775f7ec391fb07f37ea26eb7657987a7bf29ea4ece366db67e96f68faebb51cfb90faa3a2f645b90ea1f5d7643d75fa4ed4716e30dc5f61fecf927b05b29d94f513a4bb21ec8ecdf677b81dcb749b1b7e4ba4df3bfb16edbb0788b1864ad9a7e4bb4dd87da8ea4ea06e5baa3d83c61f92da56e13713d4ac89d4ad3db2cea5661e9c6e4b691b7cda1f4e321f55b6fbd9fec27e07a4fb99dc8674e9c636da3ee0fa93d2df986d2b6e5b (by decide +kernel)))
    (k 8 14 0x3ff4df21feb3a6fa13afb927677b34ebe6e2fa83f99e8b649dacecf7a7bd30e9f643da1f6b364bb3dec8ed0fa6fb2ce9f649db96cdfb17d61c6f8f76c3d82fa4ee77b09a0be77b43e92f52764dd49f9dfcd36f9b28ec163bec8fcf7b39b8bda47df3b178efe69b40dd674bfb09d1fdc8edcfa81b7de9a751ff05f3eda4ee4baf9897a8ff8bd9eed2b6c5b25ec07507b25b6ddc27693f09d92dbe6d57f33d48d25f2be9f7d874eecefb09f61c6fa57b55f92fa475f3729b36e94fd874eec7f66dd6dd25d7cdaaee3bb03f8ad1dd87db3ed276e5d8eec87c9fb0fb59da566eeb0fcdb67bb61ea4fdf33e74df24fcef693d3dc95b62d9df4db4274db0fed27eb3d36c7bb55c7bd36ec875676e592762db37e946e33671b (by decide +kernel))))))
    (s 68 (s 64 (s 129 (k 7 12 0x48f667537dd7a7da0b741d91ec06e7b705d8febf6e9bb33d8bcfdb8bebf7cab76db4dec5f63f3f6cfb68dd5bd4dd99dc26e7371fd9ef9574fb406e3fa55da4eb86e476f9b80ec5fdef426e6b6c3d99c5bd3dd75f8bda2f627b17b61c55ba6ecd62afa6e3edadf49ba9bb46cb7d22d9a7e67afd8b3e55b45ecd7cfb781b99ecf7547733d89db86e9bb35a13719b84e9c7d6f2df5374e69edd37547406cc3a6b9473af4dff13b8beafee3371db (by decide +kernel))
    (s 115 (k 7 11 0x19ea5f67771ff8aec8ed7fb05a7f6e1d67ce1d67c5bb8aec765fec66ebf735b87ec1e7ed41d3dea9ee0b72bb59fcf74e3a8da036bfd99fa8e91ec06d17b33f83dc66dcb733d51d15f3eeceeca3eb7d46d05b43cdbb56ea0f58b671d46c6fd45ca78e3e8da67715d9ad23b80da1f61faa3b83e93fe572fee33717b (by decide +kernel))
    (k 8 13 0x89eb87d47e67f8be99f587687b45eace51cbfb45eb6f66770fd61da5ee2fa6bf33c8db3eeb6f5473ae84dbaf5473e7df7655da8fa8e41eb3e3eeb8637dbf6cdfaebb8bdd0759faa390f16fe1fa8db6de91667e956d8ba87b41dc5ee77677b43eb6f4e76bf94fb17d39da36cabadbf53f97e39ea1ed07687d4bdadf60bb0ff75d09b82ea6f56f45ee3b67d9efa719c366fb35ea8f4cf687d5fdb8760b29fca7a6d9f3a4fb4ddaff4cf21ecdf643d67e94ed6725ecd371dd3ecffd43fb17d0fae1b72eb6e3edcaf56736e37dccee7fb2b9b72ce84da6f54726f4df683d46ea8eccf6add7ce976ccf28e43dc5ecb7705d8ec6fda0c7db8eec3fdd7426d47b07da4ec676a36fdb75dc5ecef71fb84e9df59feb3b41ec1fe27a9b90f67b9cb6cbb (by decide +kernel))))
    (s 70 (k 8 15 0xdfae7d82ece6ce7a718d345fca7eb7d37dd26c6368fd7aecc762f661b38ea9ecd3a878df709a6b6a3d87e936cd3b098b771ff8fec0edf3719d98c53d1ce9c6e67a71fbac1dbb6dda754736f4e3f33b26db96dffafdf41f99fd87a538d7731d25ea1ecbba83d26dc16e0ba1db27e9aecdf731d98edb6c3bf09d34c6f89b6e5b2cdc176db0d74ab3774d36f9b9aeb77e03b39d6ed9a7e3f6e7a37b31a6b3d6db764fd7dfb0e20ebee80eb0ec47697d47c61fb7e9beeb7683d47c61f38dc0ecdb70fd72d09f67eade7cebafe1f426db7a83f6deade89dc4f56fef9f26e9666ddd06e27a69d27fb6ece3717b29d92f50f14e41c6fb3bdb6f6134174a7427cef6dbd41d0fd89e8fecc3e7bb53dc075b70cf67bb1ff81cf9b87d13b2eec5f5eb5d6c63a53f26f976a0dc16cdf6b3b (by decide +kernel))
    (s 61 (k 8 13 0x22fb69f70ea8ecdfb41f9aec5edfbf09d94fc5e38db9f4a3e69d75d1dd81fb9e87d9bee37a6ffa0fc5e73cfdb22db6ee47ae1f30ea46df3e5fd30ea46e076dbd9aebf66dd41b3edcd74b7a5ff5bc45b38eb6ece3aa39cb65bda6ca386fb43f75dc3e7cdc26d07b0ff51fd2760320e82dadf51fb29897b1fb7cdc4ee03afdf37eadee07b0fb6ddc5ecef667d67eb3f62f671d22d09b3ee99ee7fb0f9ffa3fb53d96ee13aa7a13aa78ab683b7cec4fcd3a71b3ee8cfdf33f6dfba69d38dc3ecdf6b3b15ea0f48f1ded07b1fd3bdb16dbbab7b3be97e38cb7a07a5ff35e97ea0fadec8b709b23e9a7dfbf17d87e92f66b651b2df9c6d4f695b89e97fd57e69d3bc6fb7cec4fcbbe5fd4adc6f62f1bf5ff6dbda7d93edbba51f7ce937cdf667b7ed97f5b7ae78a3677d73cf5957705d9cc71d70d5db81f9bee1f68bb (by decide +kernel))
    (s 67 (k 8 13 0x30ec4fd6fafbb61c5dd4dcc3f11dbff47f11fc87b299fb69b97f65fd9dc5fd51e95687dc5f677735ba0ebaea0e92ed6f677b2ee96fe073175bb1a6c5bafbdc8d92e2eca7d7fd88ed7f387497eb78c344f4d741e30d09b35ea0f60f6fbb35e92e81fa0e37d9dedf364bd83ec5f54f5b6dff6f9d22ec5edf7176d07a4ba3faf9a2fefb8bb62bb2de9cfdfff09f96ebeee13af9b89ecc74bbeff907717b62d97754f26ee27aabf5bda56d47a45d25d9b74df645d3eca3f37e83e23c5bb2eea8e3bdb0f447e6db70db0f5ff1be2ec9bb72da8f63ff0fa1fa51b8fec2763ff0fb55dc4f5d743e27e9768fe9df487f03b22dd06cdf6ddd7ce986cfb29e53ecce89fbe7cdfa3ff3eea8ee1f647b81ec5f4b7effa77733d89fbe6c5770fd81e9ae37dadedfb6dbb (by decide +kernel))
    (k 8 13 0x36e99fd3729e2dfc1760bae1b36fa5edeba8fd4dc6df87ea2ee0766fb45e9ae4af94f5eb23fdb768bd6dfb9ed17a5db28f9df63fa6bd29c77b7cdd7f61f22fcefb13d45dc16cefa8b9d3703b36e90fe3fa53b7aec0e47db9f6bfb13d87dc0ed176dbb37dadecefaa3f53e9c6c9fa71f5bc8bb8bfaff5470961fec7f65f64bb3be92fcefaa3b38d23b6eeb7765b677d3be9aee3f6b7b7cdaff4a70fe89ecd74bf6e1b72dc3f4a7e77f29e93fc7f1cee1fa6bb8beafe9deccfe1f6fdb3bea9e7bec3fd17671b6ddc7f47fe6b96fe598e3a4fb73eb8672d97f48be618d7e95b38e9c765b695d87c71f73db6f5eb68bb28d9df58be77d20f987d171c6c9fa838efe4fd89ea0e3bda2ee2f677d9afc3f4a7e77f35cb7b87ea2fe1fa77f8bdbf6db7677d72d976cefa8bd2dd1f907a77b7cdc0762743fe3fef58a7a77f38dc5f5eb3f6db76e58df6abb (by decide +kernel))))))
    (s 64 (s 116 (k 7 10 0x6dec7653e9be91dcee90ec3fd07b07b67db97527edb907a93a47709d73dc763adbff59ff2ba7bb23da6dc0ee07b15a774975ffeb3f72ccfba6ec0fceb671b8cda57667187dffadba9bb03b84dc7764343fe072b7cdf6b7b3ee9f7507ae7f45dc86e47b07f7fce5b83ebfe67fcaf64750e82daced17b3bf92ea5fdff725d5bc758dff23b8fec16e0769bb (by decide +kernel))
    (s 124 (s 74 (k 5 8 0x29f5f7a5bf34da1f613e67d2cdc1f4d365bf5bda4f60fb03a4bf179f76a7937697d9acfbf53c71b (by decide +kernel))
    (s 56 (k 7 11 0xebacf9fbb0f8dfeafb9deabe57e9becb3537e0faeba27b33b8fec86e4b605b10ea2f55f4c6e2bb3597fedb9b7af797f4c6cb3655b98ed37e2b37699ebdf59f74dda1f9d6ebfb2bd99ceb99f65db92dc26dfbac5d6ed35b8cec5681ec7e6efc86d8badd9ef639b49eabe0cdb86e43a5d97f2df5ff1ef677733d98fcbe8fe9bfe63f21b59eafee2f63fb90e977def467643b25b5fdb3edbbac59c3669b (by decide +kernel))
    (k 8 12 0xa7a83f4dc55d8cda0f5472fe3bd8f749fee1f27e9df47b731b36ebf6c6e8fe3dd19b4be887c7b4c6cd364db59eb87d6f28f60fb3bb49cbfd37d03b4dd8a6d0fabf907a83d39d957dfb6b7a2fb23f81ecd7d4f3ded1b659b2eea4fc9bb1fd2edabf4dff17d8fdce6c0b68bd27fc676434f7e1fa87d8cdcd6c5378df82ec3f6274c6e736e1b82e937663731d9cd8d7507e19b8fec9643fbdf64befda67606cb3655b57edbfd3721f4ef67bd89fabfcf7b03b35da1f55f1afcb7633d35c61d13f936c3ba59b46dc3f4db2fecd36c5b2cea47e0ba29d43dc26cb7f13d82ec962cdc3f62f53fe63717d81ea1eed3b05b84d9becdfa1998b687d26fc974bb63bd26c59b84f96fe3fa59d48fc0ecdf69bb90ecf7e07f3dda6ec5f60b639b2ddabf4efb31d7bdcc760b639b99ec0f647486e7bf49d9ed05b14d9bedc36adb (by decide +kernel))))
    (s 140 (s 139 (k 7 12 0x83eab7547733d83fa0f60fea7a5721ed5baa3b97dcef67fefdd57dc2763b406e6744ed8bacfd7dd33d37d9c6d7f71fd67eb863efa8edbbb33f95ca78cfa83d1fda1ed474bee77b2ff81ebfed5f44ece7a77907b1dd73d93ed47b2bb87ea8e7fdafec836fdd62f9c6a8fd2f5fbea3a3f735db6fc7680ddb763b5b75fbeebd8edd46dd7b31d51dc7ec53735d80fbf763f659bbadd1f5bb557537a71a6b69bd34dccf66be59bbeed57eabb03f9ade06cfb70fd7fd35f70dc7f663721b (by decide +kernel))
    (k 8 13 0x93d3aea1e70ce7b43ea5fce3abfb34dcf7673167d17a9bba6ea6ea3ecf66edb86cabb2bda7f9f6e7353f667377cfbb3dfa6dcfe70dcd6e13a87d5fc97b5fea8f4fb6cfb89ecfedff733da7eb0fe67486e7bb1ff51dc8ed47a7bf30ec4e5fd3fb65ebaee47476e076ffd92eceee27a8d93748fe43b139ff651b3dec0fe9fb21f7fdb86cd7effd7fec97e7773bd73f946ce3b31d38fbfed9f6bfb9dec7fe1f39fd4faffb81e99fd9f6a3b59da1f4d3f59d9df966cf7aa3a87a69b51e8e6d9fa5393767db83eadfe5fee1d91dab6e77b3bd3ac93a67b07f81ccfb5fdd576277218e36e5b (by decide +kernel)))
    (s 132 (k 8 13 0x20fa95f49ec7f60f257cef723d99d038f7b17b56d96ee3fb17f81cadf37dc0f547b05b21eace37cadb2ce94681ea1ee67b51f45d4bf97d17b80dc5f5bb693d81c93d91ed07d2339ec6f697d53da8f4fb695b4ddd274df37670dc5f567b178cfa51b2cdacf6074be8aec5edbb68db41e9afd7f497647f13b59c5dd8bdcaf5b76afd92e966cebeafd3ed17b4adc1f57f597cb3a6999fae192771fb92ea5760f6bf95b39ed67acf97fa9bb33eb3f57f683b6dea5ecb76b3d8bea56e9bb07d8bdc06cebabfd67dc96c4b733b59eb6e8bd0fb2eec5f6276ddda7ed37687e75b92db6ecebb35d8bda56dd7671b (by decide +kernel))
    (s 52 (k 8 13 0xfbb35d92ca3d8bdbee95dadf4f7a71b83d9f74a740f58769bb59eb1659ec06e5faf79b7376d1b671d3efa1f603735d97cddb38ea56d2f721d4bfc0fcfbab3a07a578a773db6eeb874e31f6d1bafba07316e576f7d38fc0f4a76b3d35ea1e81d8fed37725d6ecc5d21d94e59c77b37da2f5470fe6eebff62f406ca76ddd36cc5b8beb3e67eccee4bf43d90d9c6d7f697d9dfccfe37ae5f81d01f4acdd937ec590f6ddd90fc5667da5f51b29fe0b759b46e9bf4db14f52f69bb37e96f51b6b3f2cda6f52b705d67d018a7e9bf3eda6f54fa53d4ddc5ecdbf17d37f9eed8b739b (by decide +kernel))
    (k 8 13 0x32f52714f4b7651d1afb9f53768d8d763dd27fc0fe07a9bf2ddc0755b2becdf723d92fc0fcdfefb8d7a539f7addd80d86ee9fe7387faa3a47717b3bdb0f5fbafdd35dbf76031ded23641b8aec969acb3d57e9de8bda6ee47a73a2fe5bf57e9de37dadecb7adda9fb17f59d01b46da575fb731b75e89682ebaf62f6c5b81ec1e8acdbd7edb76d0fb3df59ec5e98dc8f62fe5fd37da46e03655b3bea8fca73af4cff17d29db16cefa53f39ec874b732eccf6fdb57e92f69bf35a43b15b28dc97687efd8eb6cf8e367db7ee9bf56fb05b56ea3661e9ce5be9bed37651b91da5759f701d2af9df51b677d80eab637da6ed67739b (by decide +kernel)))))))
    (s 72 (s 124 (k 8 13 0x20f657a7bf4deadfcbb65bb39eaffd2773bd81d09d1ef91e37cf7d9ada4ed17653d37c7bd5bcf7d4dc6fb27de0f66b24fd7f677b3be9d7c73a77f2adc9764741fcefb17b36d9b74ef06698dc1f66bf1fd53d9bf54fa8db6dea3f4df687b46ea0fd276fdb2cd9ef5271bf527e8bb37e9ef537a6fb27dbf7527ebfb3bdc0f5fbb31f87dc4e6dd9c6dbb713d84c5ff37c93fa9fbee84e8ffcdf1bf4f7677b36e9df50fa59b2ddda74b7eaf8b3b038ef66fb5bd93f473e77f89e9b6e93f29d90c39d8fed26e5b671b70d9bf52726ed5b725d3decd6e2fa5df87ea2f57fb17b2eda1f4f73fec8f67bd38dbf6d3741f4d3f03d43c7b8ef16ed6f695b (by decide +kernel))
    (s 109 (k 7 11 0x93d49eceecf7b29f8bc8bb7bec0f6436958eb6abd3ded26cd3ef5d3dec06e53715d21fc3f5171eee13735b43e9ce55fa574f7e738a7b17f87d3fd91c61f81da3ed2bb01d81fc5ecef65bb81ec0f4ef3a6e47af5b47f9df4dbe77d74d9df6471b7cb36adb37dadee2fb319ebf17d8bebaed27b15b75ec5694da0f527e879bbf39b2cd9af67ba8fb3bd15d75ebd6c5bb59f87ec5e9cdb76cb3671917aa7a73aeba2f695b34dbf6cd7a7195fa53f9ed01f2cdb774a7addf9cda2f66b426d0768db (by decide +kernel))
    (s 74 (k 6 9 0x7feba634e97639f97f517e5df9adbf655dc5f4d3b31a0f3fee63a47f7ff91f4bb65dd23f966dfb687b2de94634f9f74bba8bb38dc5f5fb67bb45e9ef62f6abf53e9df487ea3a2f67bd3ac7788beebd83c87f30dc0ecb76b7b (by decide +kernel))
    (s 69 (k 8 13 0x38ea4f60fef5b83e917cbb24f4df1162ed41b65e946d8bb65f67e8e7d6fa51b7adce6debacb8ef1c757fe6f927729b2cda6f49fafdb2cfaaf5272ffd9fa4389f1bece3669b94ea6e37eadedd3673d29eb17d37a5df47c59b67eaffe2733f5ebb29b90d9c6cd3673d41d53d3dd13b3bdc5ee43b919ebb3fd62d9bf55b749b49ec4e7bcf5d90d9c6e43acfd7fdc168bd3bd28cf5d67db769cdadf61fe87d49d07b9aebd7d9f729b2cdd2762f1ef4dfec5b29ec1f537e5db47c59b3deb3e5feca6e6bb21ab3671b34dc1f48bf07d67c59b27fce749fef7b62e917e53b179bb33e2cdaff5ef4d6f3f6bfd89d33b84dadf5d3703b (by decide +kernel))
    (k 8 12 0x5fea0fd8be93d3ed9ef55b693d61e98750767bb46c71b61e9f6acfcb766b146d0fa7dd90f8e6dbbb01ab3687d46c51b9cda375ebaad90f683d80e8b6cbb23649dca6cb36c5d2cc75d4dd9a6d37b25d37cb7b74dbef547abfa2f6f5f3dea4e56da6f5eff05a47ea3d5bd9c75eff35b92d9d74fba45b9ac71d3acadd82e9efd27316c8b6bfd92fcd6c73709b16e96fd6fe87f37ea8f66b6e7a4ba6df7de9b7e7370985b683d22da4ed0fa6b8dfe8db2cdb2f4df387cdfaf7f5fc1df62daff51b14f4df659b2ae9bfcdfa4fb5fc71b34da6f4a7a6fa132dedd3677b (by decide +kernel))))))
    (s 56 (s 116 (k 7 14 0x8bd91ecafd2beebd80d139b76abb81eb6e81ec0f61f65fd4ac75f99d986d67b25d81ec3ecef66fb99ec3e84db6f607a5ff2bc6db87ebd683c95b3edc1f427487cdb47761f68bb49dc8767744f527b21f87dc76d07b3b8ebadbb83eb96cfbaa792b723ba7ec0f683695d75dca6cf7707d7fce5f67e9d684f90f4db397e071f6d67a6fb49da6ee07b03d95ec0e3dd9b6d67affd45dbff517e69b90dc0f5cb719b55e9be45f90f4efe95f87e9be47db6ee67b07f72da3f4c3f23d47f9bee076b7b (by decide +kernel))
    (k 7 11 0x7ce9b7cdfa8bb7cebe755b65db6eec0f5eb6f5d2edc3f60746f4d767bd3ad17d7fda2f61f639b8cdc0f5ebeffd81c8bf7afd26c7bab3d61ea2ecd768bd59c7db8cd9a6effb1fd87d9ef63feddfa6ec66e0770fd81c6bb2ecf9b90da3f507377607f19f81ea4e7cd9b6cdfb19f46fa4e59dcef5974af5fb66fd35da4f4dfeadf2eda2ee13af99f7b09a336ad917a5db84ec67c83677b89dc4f58b3e7df743f613677f6ee9a7cdfa8386f677d89fcae9dfbe7e1f68bb81ec4f5873e6cdb6f7b (by decide +kernel)))
    (k 7 13 0xefa7bd59d9bf4eff35d36c6fd90da2ecdfa9391b2cec9b719d81fc0f53768fd3dfa4e43d03f3bda3f46fe4ff43cb7d37c6bb45dc4f567703d47fa6f50fb17f84d03b3bda3f4dfa4fb4dea1ecdfa6bb45dcc7627eb3b26dc4f567e41b6ed9bf50f1ef607e8fb8bebee37ea3681d9ded0fa5d8dfe6df2ee94e81ea3ee1f68bb62dc3f4df3f74f7b5bb4bdd8760bb35a43526e5323f49fe878af66db7dea8f6076e5b25eb77dffb49f90fbd7e43b19b4bda1f55768bb45e9efd6767db (by decide +kernel)))))))
    (s 86 (s 64 (s 60 (s 72 (k 7 10 0x16fa6ff61c57d37fa36e2fb45fa0ec16e9bb5d8a7f49f1efadf4db725b1cdbe762f44f5b7f13da4fbe6e4bb17b5bd98f64bef9f1debe764b6dda2f69bb1deb76a4fc5fca7b49f1dfbe6d1b715b87ec0e36ec96cb3b05b9cf94769bb03f82d1586b653d1af9b6e936c5b (by decide +kernel))
    (k 8 13 0x2eeb1662ecf758b4e6cb365fd8bea6ed97a8bb81edefd37e6fb81ea6fd87749b46e96f4bf48fcb7b11b47d9bf5f7b1fd8bdc462ddcf764bee7b65c9bb8cdccf51f4f76ab447df769bd4de937d0f6c3b46ec47d1feffd7dd39d8bda6eca7f15d6ec53d59dadf48748fd6fac588748fe0768fb37dd16c83641d3ff9afd1bf17d88fabe99ec0ee47affd9bdc0fcebf23d82dc0f667f03d57d19b8bd9fec97b0781345fcf7b25f82da36d1f68dd81e97fd6f661f4adacf63f3de32ec9760b66fd1fdc5f4c7f25d82d8e6ea36c7d21f9ff4a7eebb88eb76eabb11a4b3e6ceb711d8fce7a0ba75a2f137dbb1aed87b07b8ada6ee136c3d74c75d81fabf62f719b47fa563ffc5f60718752b6b7b8ae9b688eb76df7b25d9cde46e2bb15d1cda575bb496a8d906dd337768b47f5f7b51b36dc66d3771db (by decide +kernel)))
    (s 72 (k 8 10 0x247b07a0b16f51b496cf7a35a73651d2de9461edb875efe8b8db6f9b7ce9bfd6fe6fd4ddce75efaaf8dfb49b7cdb86d4faf7f7cfa36e7b731d92cebd88d967ebbb25fcecb7d81ec97cb378db84dcef60b44763fb3d8c773ba0b2dedd3661b82ec9689ec87e4b536e07b059ef48edd71bf64ba6fd90dc0fe0b1eee07aaff75dc8f4dfe5b91baebb24dce6d8b6f7d83ebdea1da37e2fa9bb63ec5e62da6f517b0ff6dfadedd3677d3dea9f663711d6edc5ee136a7d46fd0f527eafb2326f55fa6584fe7b91b659b92da2f4b7a9bb37eadedefa5bda6d13b46dd26df3715b (by decide +kernel))
    (s 54 (k 8 13 0x23fa93f5ffb2f6f7ac589b69bf37dc0f4fb23fdb7a7dd45ce597f693b51ea6ece3a9ba93b3fd43fa8ea2db86dc3a61f49ec9662db9f527456cfb65bd5fc75face9874eb51ed17703d7dd59aa371db14dc87453b1f927ebfb4de9bec93719b49ea4f5174663fdc874832ded27ae78eb26edd369bd65fbef4b7f05d32da4ee2badda23b55b8aed26d37a9bd65db0f5f724ee63641b8fec6760769bf90ea3ee7fa8ba4bafbb61ec6767ff0f9f765bba6ebef6cbf25b32da4edc36f9b49eb77d47a93853661d38eb0edf72ff5c3ea3b70ea3ecb7643d3fc8bd5be937d8ba5bb81da3ecdf689b (by decide +kernel))
    (s 48 (k 8 14 0x1bf51b4c7d1bab7a63f25d91fc5f49bf31b25f9ce47e97ed67386cfb166e07ab3927f11d81c8fb4ae9be5bda576d3b79abbee1d31ec169cd936e4b659ba3ec5f5d7b05ba8dc1760bb51b46dc5f56f731b84dcc75bb32f66fe6bf6dc67d84ec96e13b45b51da36e13b1da2faebf9cdc2763b36f4bf67da476ddd9efb86e07f3fda2fb9688dc274d7a43b57da3ee13adb967ae1f59e98ed7f693b8cda4f4ebb09d72c5fd32da4fe8767fb82eb9690c5fd37d03f84dc17643476d6f6e9b70e897dcb4675c3eddb9bea3f527386d8b38749bee78ff6bfb84eafe49d09d7bc77f81ea4ed27a8fb70db161fe92e84e97e73dc5f51f67fb2dd8ff48ba5f8ffa4bb26dbdf647ac5b5bd03f47d9bee07a4dd8bfcc6e13f17d99cdb9cbf19ba2fa9f4fb5d7e33f3db53ec5e84d13d84f9cecfb416d1b689b (by decide +kernel))
    (s 30 (s 138 (k 7 9 0xc7a8df9efbe7dd32375d32374b7a93a87723d73fc66c33745b46ed0e82ea6fdd370fd97fbfe8cdcc6cdfaf7d46dc8f4e3af7ba1dba6a4ed367fe9c767774d8c774fd43dc66cfb6afd73c8df8fec4663fc8f567705d98cdda2f69bb91eabfe2323edf3ab3d83d98f60b0ded27709b (by decide +kernel))
    (k 8 12 0x50f663f11d43fcee65eb9f54f731b8cd9ef567467e7fac3927ef9b70dbe74ffae9b46ecc7dd3106e2fb03917e8bd45ec46e4b636d47b45d81fb76e07b3df3ddc66d5fa8bf8cec8657ebde92d9ef487396d276f9b70db87567f47d3dd9ffd2ba9391b1ceea7ab3f39eb86a3db875ef68bb4ae8d7e3fb17f8bed56e4b4aee8329e4de9cfd0fabf917629ba8dc26c9b68dd37ccba0be7ff3deace45dc27cffaa3d2dfa4ecf7ab39176e1b35e9c6a2ec67c334c6dbbab3a33ebfd89fbfe8fc4bf92fa4fdf36e1bb2dcc7693b23d98dc17e1374dd3efb6f647b4dbacdc66ea3639b (by decide +kernel)))
    (s 36 (k 8 14 0xe3a59f49fa562fec275131ced13a95b49e98e51d8a6d2ba89d3bfd17e2b376dc3a9b947e9bd45db9eca3677d84e8fe87c87b70f9ff483a53b3feb0eccfa59f9ffa1f5cb7039f76e1d3eda4ecffa53f27eabe3eda6ecebae7d44fc27cff645f4ad96edcba7ff5bebff5ef19ed0fa7fb65db9e65e9d66eeace26da2fe3facb8e7703d6efb77597af9b1ad9fed3766fb8bea27d8bb13f8bd4db53ea2e70ed76e7b689d59eb768bfc8f5c325762f64dfa8dcbf62ff31f81d13d81c77a2ff49b44dd16e27af7913f49fa6dc26cc7ae58cf517ccfb3db51f9f75b7719baeeb17e7b18f62f06675d8e75bb751d9ecb3b92dd47693f17fa8ea26a8edb7d13f49b84dd17ea3b09d44db96e0b6b3d31f9ffce71bf537e5bb3bc7fd3ee99ed47ee7b84ec17cc724ee2b68db (by decide +kernel))
    (k 6 11 0xb7d33f8e75d31feccfa63d39d9774a7e89d22dbe75d3196cff6bfb5bea3f5c3651b98ec57633639d8cd159f364dd8cc89b46dcc7613ee1d84cbfd26fb87d1f26e8cd8a6c9bb09f38d59d8cd8e6e13a7d9d364dd38c93d47d1991b67f91365bb (by decide +kernel))))))))
    (s 60 (s 70 (s 74 (k 6 10 0x207aff84bf25d26dc5f4ffa8fa876f5b1eed0e5bd09b7aed0751f25e84dabec9fae7f5bcb7d7fd9ffd2fa8fb20dbff4d72af5ff41ece7717d7afc2699cc78c7a73a1f741d88fc4f4c712ecff68bb (by decide +kernel))
    (s 114 (k 7 11 0x2cbb15a07a8bd83d9bf587f09a2766fd94ec563edc7eebf689d28c6fd7cdcee3fea2ee876b7a67b03a2f4cf62773bd3efa27cc347ee67a6b9f3a51b8add86e8bb49f84d09d30ddb752fa7dfa4dc268ad9df5975bfe7757fd2fab3997b6ffa6dd0ee53725b28e927d6f4ee89ecfee67b07b88e987e674a692db0f517b07b45ec1fdf3156e5b749d84fd276db72da2b719b (by decide +kernel))
    (s 124 (k 7 11 0xf7667efba83b25f75fc3eb6d957cefb47d5bd29b3bec97e2b691ba6e9c631face84dc4f5ef4a7e4bb05b5bc63d7fd98f4eb607cabeb3d31c41b31ea6e38dc4f693f3d92376fb2de937483e63d2ada5ed3718f4ffe9b92366bb37dcbf66744f58ff0fa2bb61fa8ec66f03677d28d956cffb03db0da6f4b370fd38dc26e27acbf92fc5f56fb13ba4d9c694f9df597456d2368bb (by decide +kernel))
    (k 8 14 0x84edd7ea3a7bf9eed4683dbff51372db63fcb75ebe8ff6ddb6f5ebaffd84daceca76c7d3fc7fd84da2eca3a8987b18f567e5bd99d9fe8ad9f6c83a87d59fccf4ff527e2b711d9cd25b3eda1f567f09baedbaf653a91b47c51d89ea47cf76dd98bb3da0fedd923f03b45dc676b3f03d3ec8ba5b176e77a57917446cf7add8df745d88fd67e23b45f9cda6f607a6ff2ae9c768b711bafdc474a341ea1dca6f0b621d11ed6e1add17e53b23f7fd118ab729d44c7db7fea2ed13add8d7e6fba4da274e3acb8f7677d37fc469eec47e876ddbaedb1ee2bb59f28ed0fe73719d1dcf7d6eddc6d17a6f9bba75b7be9f75476918a3f15b47e9be6ec89ba4db6ed0fa61d3ec7fb63e9be26fa6ed67659b (by decide +kernel)))))
    (s 91 (k 8 13 0x44760730e81e9bee67b59d8ed21b24fcff50f1be36da2ee13a7ff84ec0fcb76e5f88e94760764dd25fc0fc831bf4eb156db7659b57e977497b05b90ec0e3ad9fed1766fd3ac519cba53d6dd8feca7a5bb88f97f4dfa41b61e9beadfa2e2adc7681d9b6e07a2ff2dc6fd43dc0f4dbf21a3b66fd43e886cb7a5db84d9ded1f707d37e9dee27a77a2bb13d87dc1e65dc86ca3a35d3ffcf769b73dd2efc1ed1322ecdfacbd87ec1ed17721b44e9df653705d14fe0fd1f6658db703b2fec8f62b1bfe3f711d37ea2e57dc87487e538dfe77b89db6ec7ba6d873b2db38fca7cdba77a5bacbb44db0f4dfb1fb3bec4ee9368bd2fd07d89d97f647b07a2776db9edd274e340f4efefba53671d90fc56e23a8bd83ddb69edc96df3691b4dea3e48eabe89fa474eb40ee0faf989fe7fa53e91f38eb9edf3b3dd83dabecc768bb31e94684ec0fcc7a7ffc4d9d6cc3695b (by decide +kernel))
    (s 61 (k 7 12 0x2ee8e61ce9be61c39d45dc46d2b42755fa8bf37d11b72d29d90fb9630da5ed23b17f72ea5fcc3713d94fc47e07b47b8bfa2ee47b11f7cec3ed87697d37d8f7693e8bd36dbe64ae8b6d17a8bd25dc463add46cff711d44cf9d3ac6dd28dbe74db22f4eb67fb47d98f4dfb03b3aeb974df22e16dc96dcbb09b4bdc66d1fa63d7cda5f5ffe91d8bd98691ea5f51f40ecdf6c7b90e92fcc340f52f6919176c5b (by decide +kernel))
    (s 85 (k 6 10 0x3e74e7ef9d37da2e88fbee37ebe764314ee43a6d8c7697b7ae9de31ea2ecc3256d13b05d36fc1f643697b4bec8f63fb09b3bdbe6cc7b3391f22ed8b65fd43d09da4fce7517f25b3ee9b67cd218e3697b88ec4fe7348e45eb16d1f719b (by decide +kernel))
    (k 8 13 0x5bd3ff9df58be8fb36ec0fcc7ae5b81ebfe7bcf9b4ddc674ffec5917ac5f45e9b7cff6f5b47fc0f5f7a6f8db703d81e936cdbe7fb37ebd7d1769bb3adc57517e77d61dc87487af9b37d9f74df18f5f3e7d89ba8bb88dbee4bda2f52f2cf4fbea3b3eea8fea367fb88eb0fe2ba5188fa3db3edbe749ba63d32dbff4e368bb28e9f6ce3a43f1fccb8df697b39ec47cef1f637c51f47dc66e2fa51d51f9f6cdf30f4df3e6d2fa8bb62dacf5cba2db3efa2e83ec563efc1f58767fd3efa2e61d6bb2edcbf5f7a8ff7de93fdf7a8fb26d9fe61da3f4dbab3a53f1585f715d72face3fd9f6d97a11f73e92ee6fafb89f67ff45dc46df3ac5d8ac7db81ebd76074ced176ffb7be9b75f3a25b31dc5f5bbf17d7fcf9b81dbff607ae7b59d9bed37687b (by decide +kernel))))))
    (s 72 (s 124 (s 138 (k 7 9 0xa1ebae8bd29d99cb7f94eccec2fd0ee27733da7fc4f4ff71fb37e947d6fe9ba3fab7f8fea6eedb68bd7dccbf45ed2689dbdf5171afd4f68db9ed96f55f1de7fea37d2726edefa8df89edb638de17d47a8dd7bddaed87a93937743b45e9de89fa2f55f486d6f725b (by decide +kernel))
    (s 68 (k 6 7 0x227b4dfa6ecb6a7d9bf4aba5bb3dfc4750f67fb82ec4f653717d95fd4f4ef47ee5b729d89fcf6dc366dd49fa2f597e778df6b7b (by decide +kernel))
    (s 148 (k 8 12 0x6fda4ec9696d17fa3d8774d729e91d9bf51be93937641d89ecb638dc4f55f537e63713da4dc3f517b13ba5ec4fd17e8db9edc1761340fd17b0995f44ee4b641d96e9c6e27b49b36ed37e63695d82ccbdaff9c74df2bee3f44ee4b789b83ec3e9efc7f647416db74e7673b47f8fd03babd0fa2776db5bdc97627acbd49c8bf89fc96cb3693d45fc4fe5b597627f25b38dccf517f13fa4db86e7fb6df7bec1e9eda4f597536cdfab7f81fa375ef693d99eb2ee0744fe9b707d9cec0e89dcf6cab6b7d81fcff60b713d49fda760774db36dc0f5f74f769341ee5b743b (by decide +kernel))
    (k 7 9 0x92ecc637f96f63f47f5c367bb6deadfe3fa9bb3bdd374b716f4bb6558ff731d55eafe45f9b75ef725b81e9dfcff4b6ce3731d5bfc8f63f26ecbfb03f3bf967dc3649d32c5191b67fd28d13d37fd27e63126cdfa45f2cd956d17a65d98e956cdf649f3beb0fcefb3bf81c8bb92e9ee8fec0e6ed9becb3659d37fc862cec97e0b67bd3bc65917a7fb83dcb6c2373db (by decide +kernel)))))
    (s 74 (k 7 9 0x2ff48bf11f45ea5f62372dd6ddca6e23a89f2dedafcbbf29b55da2f623f8dd92fc27d174a6cf7709d45c8bd4bd29f87ec27d13711b94ea2e3dd9fed3729f51741f54f4a7e0fb29f3fe9de74d986e4367fd3dd13913a5bd94d98ee2f705d94fc27cb7e87d31d07f94f996e076b7b (by decide +kernel))
    (s 109 (k 6 9 0x44762b3df4f7b03b94dc4748bf99d94f9b6d136ddd37fd0fcf7affd7bed0ee2b749b2cfa36cdfb17f8fcc3d8fec6ea0dc6f513f17b82d9c74dfb41f3bd13b87dc8f667a8b8c36e9f37eccf63f186e23b3db9cdcff4efaafd37f9eee47729b37ea26e076b7b (by decide +kernel))
    (s 129 (s 54 (k 6 9 0x41d7beafe38dd7670ea3fcf7e93a27ab7ba4dc1770beb7d30d9bf58b711d92cc5a93693d37d13d3dfb8750f651b2ed29b2cdccf4dfa8bb5bfca7dd366bd70fa1fcc3a93b74ea2fd6f689b (by decide +kernel))
    (k 8 15 0x1ff4b3e8df43c71d3fec97d8b7438f763ff91eb2ec7ba8d97fa51a27a8db12dba651ea2750f693d5fdba6adea1e70e9bed8ba93b43eba65bddc6d6fa6ff31e96e74ec8fcdf655b51e9efd271f6d13b23d37fbded7f1c6e93645b70e9bfe27ee1dc8dc47627a5fa5373db94eba6ce3a7bf2fd25f94fba692e97fe7b705b0b747d46e9ef51b56ed7f446dd3b3dda0fa1ed6f741d5fc93bb8d98f5271be43e9bfd7f116dc3a7bf43cb78a366bd43c8dba4d966d27af7f4bec8e94d94758bf23d5beabeebbb1bb9cdcaf60f387647729b2cdadf587ee9b90d9dec7ba8da53b13d44d976cf7ae9b37e9ff6934b7ebb53637fa26dcfa43f32ec26e0f645b38ea37d1bae1d1ef8cfc9f1bee9b65fd65ccbd1afd36cdfe89b44ec47e2f376d0fb6df49f99756f6e7a2f3df5d32df50f4f6e23707b2cd93f4b3ee9d30fb76d6fb11a2f41ee4368bb (by decide +kernel)))
    (k 7 11 0x28ec57c8ba61f3deb16e736c5d87fc4e95eaaf687707b94dce7627aabd5bfc1ee53649b4deade9dec57e23f0fd5bfca6f136e9ba3eca6a1fa1f66765dd99fb9ece7ac3a23b13b4dc77ba1e98fe53a7bf89dabee2f671d2cfe0f70be7bd2cfa36e77a7fba1d9bf647a7bb3de967d1b6c5b4dd17d8bea1fd57446d1baabf88e9be8bda3758b3fec7f6f5b37e9ee88e9af61372ff44ec2662fbfed0f6cbb3dea3750f711f74e9efe47689d43fb162cea36dd31becef6c7b (by decide +kernel))))))
    (s 68 (s 54 (k 8 14 0x4bea2e55f90f51f23f5876bfd2dfaaecdf66fd5feb8757fedbb236e99d3b33b45da2f60bee18dfec3b89ecc7e27ae1b7beafe81db967dda4ee33a5bd7ad23b55eadedb7aabf4bc8fd6deb0ed2fafbb3fea9ecd7ae1fd4d88ece323f57f687b21ebde5fc5fd4bc8bb37daaf5f7abfb14f9575171c65fe9be7ddc66caba3fd82d03b62dade49d916d0fabfd49f97f517eabb38dc4762b31fd57e6fd7cc87b89eca7e0b40fd276c5b47eb0fcd721fe27aabb7bec4e45ecced17a6ff61dc0f5f33eed276e1b8beaafcdf2decbb729d88d45fa4ec462feca6deb6c7d89ed37df3731b2feb6fe0badbf31ea56c8f667d81c8b8df6b7b7debe754f717d7dcbfb6deafec8fc0f5d368bb8cda4f51f56fd1740fd7fa87f96fbe6dc3675b (by decide +kernel))
    (s 48 (k 8 12 0x2af65bab3f46dba75ebb09b45ec0fd674b6dc347761316f4f7e7fb37e96e3dfb86d1fa6ff5bdc46d17ab39c3f29b3deade8cea4ecffa8bb55eb174ff1eed8f713d49cb3bb8d916cf7a2ff55f98f5b7e63d49d9bed4fa5bf3dfc0f607ab7b47f9bed67b19f49d916e83a6fd94dc4f67fb3dba0d11ba2ec47e23b05ae36dbb7fe9ffd272ced1b659b2eec3f4bfb33f23d917d2765dd8beaaecefa51b5bda4f52fa63b31e9fecd7b05d84fbd69bec274c7e5bb20e9367adc5ecff64bb7feb6e49f9fe39da36d2b6abd3fe96fcb7b3ff53d9eee53b07d88fd17e13466d27729d38fc7f613f2d8f7b5bf94dcf698ce1b2edaaf4aba7bb55e9ee7dec66dc3651b88ec5f4a341773bf29b98db6f653b13f96dc66d1b6e5b (by decide +kernel))
    (s 36 (s 73 (k 7 11 0x22f4bf16e33ea36c63a4597faa3b33cbfd5fecceebbb0fb45da3751bb29b4adc0ec8bb09f37e99edc3a8bb59d9bf683e8df99ed27e336dbb8fe9de37c8df3bea37e330e6d7fb1fa27f29f94ec26e33386dcb659d8fd15fc0f957e9ba5d98ba75faedb967deb0e9eed76c8373dd87fa2fcab731b89ec3e61ea8e45eccee1f4c6e0b4cf67bf19b70dd5771bb55f72d05ba6d05d8ffc56e136f9b (by decide +kernel))
    (k 8 11 0x77d53c4bd6dc95f7ce97fcefaf9f4bdb16d17af9d91fafe51dd275f325ee33723d3bfb9f5cb6e1b55dbef5f31bfce71bf4bba6fa8767fb3ee916a4fb966de917e93ee5a536a7d98fbe6e33747d2efbfe31ec6748b6e5f53da5e70da1edf3a51d45f9fe4adadedb7adbd31db6f557e77b3ee947e0badbd8add06d67b09abb631b3fe99f547659b84eb6f4e7a77a836718a7709d37d96f62b32e53dbe6cffa739574a762b47fd4f663d39caba27a7ff53dcc6e53b75f38d6dd8adc66dcb6ffd81ebd67ddc274c7e678c7a678e3663d3fda9ed2b68db (by decide +kernel)))
    (k 8 13 0x44748ba5bf3dd9ffc73a4df84c97d39c47f28f9f6e3364bd96ebefce3aa7b7cdc6743b59741b651b98fbe7663af9f26dccf5f3e71b84dce76bbb49b8aedd6cfb68db6ee9f7627637d75c8df2dc63d72c7dd6dd9cee0fb2fa672ffd57ae1daefcc765f3e6d7f70fb45da4ed27ac7d1bcdbd29d8e74b3e93d3bdc4edf3a75f26da36dbba45f3deb7750f65bb3ee97e88eb6e7ccddb28d9f749f1474ef68db39d96f4f7e4fd63c77a27e8db3fdb874f7eb78a3ee5d99cf5d87daaed1768fb7be9efd5723663f98f4b31efd1736ecb7a878e7aabb6de8cfccfe8db72da9ee47a77d35c63b72ecbfdef1f75b768db83e98f5671aecc7afbb59e9f6d0f70fd5fc77f7feaff4e3f33b38e9c75f370fb45daff5f3ee59f765fd3eda4ed2f655b (by decide +kernel)))))
    (k 8 15 0x1cbaf7f89d65d3de937ceb22ecdfa93927b65b59dbfee5ba93d90dc0ed27ae5f3dea4fdcbe3db4deaff63fae5f81d13b49d9b6d1baf7d7dec4ee1f21f5ef40ed2766dd4dd966d17af7f89fc3e89eacfcdbb23f7bfa6ee43a97b81d926e536b3d81ed26dffb339674cf607721b36ea5e7dfb96e33745d45d13a07e55d89e986ebbb29b59daff527a97b1be61b73ed37e8b47f527eb3f4bd55b94db96e13709d92f9b7627f25fb2da2f627f21917b13f92db16d0faf7833a3db8fec4fe1f40e36dca6d17b13f62f9df4ffe73a27b0f91775dd2ad9b694d976cbfa41a13a7ff45d13f7dcbfb87ea2fdef639b3fea2febba49b3ada4fe4ba75f24f9974b71b6d37687d7fd33d84dc0e94ed37e1f697b94ecb692c19f1efca769bf57d92d926d1b6f9b (by decide +kernel))))))
    (s 68 (s 85 (k 8 12 0x69d88f9df4d322ee8bafbb88e987d47b11fa2cddb96d09b38ebf76276ddd98c4797fefdd6eebf6c2d9ded07a4bd89d93f4c3e6db43da56e2f71fd91fd6f647e83a1f70fd7ddc4770bf13bbaec3fcfba5d9bb4f6ce3a77f97da5ee1fa7da3fb3dd9ad11b30da36cc3b1ff2efc2765b48ee13afd8db4d751bf09f7ee9a6cc3711b4ad9bf65ff09f89fcbf47febfa0f66dd4ac83a2743ed276c7b34e96f4ef126ceb23f627a93b2adc5f4ab4af60f44752744ed176fdb38e94fcf32df4d3f1ff84e96fe8bf11b30da36e5fafbf61cbf8bfa699f7a93b22db0f62f16ec5bb55f38dbef527f17d61c5bbb5dc7f4e3af7d2ddc46cbfafbf49d8cecdb6f9b (by decide +kernel))
    (k 8 13 0x69d36e9a7d03669d4ada5745fe79d36c87b7cda3752b47f60b703b87ec275bbf158bb645d30d11b7de917663a61b11d9876836ffb43fccf61ff198f3f13d84da4edffa7bb7fec27e2f1efeabb09f49d9874f31274eb65fd3df9e752767db3bdbef4c3afbab76b7f49c5fd89cdd9bba23b3fea3eaddb0ecdb703b61eb77cbbe8d8cfa77f8feb2e31d977e13a679ffa7bb31c8db30d9d762bb3dfa2ec26cbb663d30fa36cf3661d43fa0fe2ff5dd49fb774a719ec53ae18f36fbb89eb7661d9b6df3703d5bfcb756f24e6efa4f60bafff30da36e13703d5bf9a761324edf76ffd34f9e67ee9eecd3b37f2dc61f46dc5ed2b6a3b (by decide +kernel)))
    (s 72 (k 8 14 0x1e760fe95a4ba4fa0be8dd92ec17cdb679b45ea56e0772fd34f9de36fa363cf9e767342682d9d74db3f64adc5edcfa8dd34d9b7673709d8bfb2f4d34267fdb2f4dba69b40db1ed6fae7a43e6dd34fb9e8bda2ecb7addd1fec2620da1ed03256d4f71bd7efc47627e93f3edc6f673b13b46ebf675ece6d03717b49e9c74df1e63dd9e756fee7a2f41ed1ba75a0b427defb05a4b683d82d17b3dfc1748ba8d8f36b7b3bdc5f507b37f37fa2e46dcf7693f05f3de966cfb681b81dbf764ba79d84dc1f4c7f17b7ecb7b4adabecdba978dba57b7ffc2762bb11b7fc87b7fe9eeccba59a13e7df49da4f4d7a7d8f7729d34ebdecd3ab792748f653f25b61ea4e5bd39b7bd23d7fd4ff32d2db5bebfe8dd9e6cdb729d7bc7dd84d9b761ff1f927e79b3bdc0edd7afda37a798db709d84e9de3ed9eed2b6a3b (by decide +kernel))
    (s 74 (k 7 11 0x67a938fbeaff7febe7cc7ef9d8bc63f46d94653dbe762fe8df3ec8dd7cf8776576a7b30da2f57fa93f34e90626fcaf65bf09f6ed916df3afff20e9de5bd986d2fa638efb0592767db51da0762fb2390339ecefb2df84fbe7673b17b83e98f4ef709b30dbe749faddb45dadedbba7d91724ed5f641d84c61d20fd274d364db9eebe7d2fa41b83d0fd45da36d17a6db31ec8752725e90ec9690ecf6e47741b3bea5e87fabe21e96fd1f723f95d9f6d57679b (by decide +kernel))
    (k 8 11 0x96eb1fe93f49d30cddb55e9b6d5faa79ffa93833723d53fa4f60be63b36c5bb7fe9b6a6dbff50f6f9b3ee98649ebe6df3af7f57dabf64bb1fb7cfa9ece366dd4df9bf55f26f51769bd7ae94ed47e6db81d8f75bba59b3efa2f4fb2aed8f66bd36e9df40774db2dc97d5bea4e55d9c6cb7a718ef2bfcdf66bd55cabd38f98ecc3671d38eaaed6fa9bb45dbe6cf3651d82c51d82d03b45e9074d31e6e2f68bd7be98fe0b496d2fa6ff45cf9b37e9e7e2f6afb7bec8fcd3b199ff719d89fce760b717b20ec8f5ff3dee23aaf85fe61b20eb2fc83a69b36dbe6d4f681b (by decide +kernel)))))))))))))

end Second

private theorem paired : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H1 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h93 h98 noRed noBlue
    exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h111 h107 h120 h118 h106 h93 h98)
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h93 noRed noBlue
    exact not_goal216 noRed noBlue (Second.force Second.closed_root h102 h113 h104 h111 h107 h120 h118 h106 h93)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H1 :=
  Colour216.paired
