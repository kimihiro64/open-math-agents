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

def initR : Nat := 0x11000804000000000000000000000000
def initB : Nat := 0x2428542000000000000000000000000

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
    (h98 : c 98 = true)
    (h121 : c 121 = false)
    (h97 : c 97 = false)
    (h124 : c 124 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 98 ∨ i.val = 124 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h98
    · exact h124
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 ∨ i.val = 118 ∨ i.val = 106 ∨ i.val = 121 ∨ i.val = 97 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111
    · exact h118
    · exact h106
    · exact h121
    · exact h97

-- 29286 leaves in 244 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 125 (s 91 (s 87 (s 148 (k 7 11 0x22fb6dd87dd576276ddf93ec2689d6dd87dcf6d47a5bd46fc66a2dc5fd5bb37b92dd076bfb0fa27719da2fd07627b45ba9d977643f63fa7dc5ecd7b6dd9efa06d1743fe7baada27737b2eea27e7ba9db89ec0eb5fc5e40dc4f55b727ba6dd176a745f6c7723fb5ec9ee0f69fda4eb96ee7b0ff9ed9df53ba6bb89c4fb8cec269eec4f68b727b9eebaecf7773d49fd2761fb49f35ddce51dc3f64f44ee8372fb (by decide +kernel))
    (k 8 15 0xa9ec97e2fe93d9bdc5f64faabd4afcbecd7e79d86ea56ea7a81b41dc9f60770dd28d17a47677b5deaae91fcbf6471afd476a3d3cc71f8bed2fe1f256e2fb4bf93c6bb49dc1eec3aa5a5fb55babec1e8bd13a9b74dd88dc1f6234d6e1fb2ff91d39d35f9e7e2749ee1b689b49ec4f61b737d49d21f97d4bda0fcbe89dc96d5b75bb93ec6691ec9e88cddb91ec5f64749ee1b6abd4afaefe47f6bd93dcd6ea36a3d84fc6691d19d8cecbeeab693d97fcbf6476bbb67ec0f64b4dee07b6ba4f693d51d2fb81e977dc3f0dd55dc8ecf3695d3fea8fd3f69fd28fc9f6db727d97d59ba6dcbf6a7f2fd45daaee2773db46ec5fd17acff9bfc9e93ecde8bda4ed3fb4da6ff6bd93dd3764ff83d4dfcdee2f6a3b92ed7fe6fb27d9bd5fba6dc4ee4fa77faded8fddf6abf88ec5ee47715b (by decide +kernel)))
    (s 81 (s 136 (k 7 12 0x193a858ffa85ab7a89b44ea2ed43a89ae3663b90eaaed13a87b45ea8634e99fe27a8bb44dd36d13a77d44fa96ccfe85d44f9b748b709b45cddb91ed47d83517eaff47daffcbea2fccee1b6abd99fc5f65f2af52bf09b60cbbb27ebbeabfc0e99d13b52c8db (by decide +kernel))
    (s 129 (k 7 10 0x387513a7ba53733d87fd36e6bf0fd9eda27513b3db9aea97e13b35f44d9b6e47b3df9ace1f92ec5ed3b735d91e98fe7b74bd9bd29b09dd76d0ba89daefcf6e9ba89f42d09d44fd76cdb737d4ffa5761f68db1fdcd7647b19a7b719db7dcd7673b13da6dcf6d3f747b (by decide +kernel))
    (s 80 (k 7 10 0x4a74c7b35b31ecf6cbba83d20c5fd2edcf760fb25b34d9b6eafb6f97f1df62f43ec2775db5fec3e3bec3f5bb68db136bfd87d73b1fdb774c7e69d3bdc9f64bf49a2f6e1d8cfc5eb7dc1f69ba6df20ddbf60f1a6d7f64fd84ec663bdc676afb09b31dcbee8f725d18d358f3a638c3665a8bb4dd8adc3f6134d6d136efb (by decide +kernel))
    (s 73 (k 8 12 0xa3a5fa4ba69b2ecdda2fb25a1b695f9cea2e43e9e6dbba71d7fd99636da26e13a5da7bedda1fb33d93d4db92d0db42d9c750f147d0fb09b5fe94f6331ef4a36878b7669b7fec5e8bedaee272e6d3b695d42c899c3f25d93ce1f36ea27d57709b6eea27d73729d70d15d8bda1753bf4ddaecef8db651d46deb6cd7a8df35ec66cf3a9597f65bb34dc6750be6dd44da1ee9366ddaef9ae9eec97e430ff4cf1a62fc6db2fea27d2b6efb44eaafc87a79f43dbbf513e9d8a7677b4aea1642e876d0bb09d44da562eda176a3b09913669d4ad9b6cc7757b (by decide +kernel))
    (k 7 12 0xc3a69f33d09d43d5fd34d9b6d13e69d94f9a74f369db3fe98635ed1f4d757ecd364fd1fc9bb4adc5762fb0fd9ada6f6db456d3b6dd8f3a9df34eb06e1b6a5b34eaafd0f48f4ff66bd7ffcbeb3dc4f627b2fbb3d3df3cec36cc7679d3bdaaf65fb138f773dd97e8dfe1b663b77d9e74c7a6bba1e98f69b3868bc5fb28ec5e35eaafebf669b44d9de44e9a7d73466e13a3fa2bb17f35da6ee93685b (by decide +kernel))))))
    (s 93 (k 8 14 0x4bf61f18e4afaaf667e53f4edc3f50fe7fd87c95babe9b7e1f4bed4b70fd87ed07e5f69bb3cea5689ea36d4fecbb86e9e7503641d38f9e7d1b687d2cec263cda2e44dc4f50f10f4cbe6df45f907d0368dd44dab6e2fb2f983b65d14f9e6e1f69bb89ec5f43f6ef9ff1df5dfeffadba77f3be9c6e1f749b2ae9df5c3757b4eda4ee1ba95f4dea36e27a8df33f9874ab257ea3695d60dc374dfaadb55ea36d17681b46e9b645cad907a95937775d33fc575176a5b44dc46d4bb33db7d9ffe67b33da9dcf7e1f703b7fec27e1f45e40edd753b176e436c1d4ec37f90c6df41e99fd3b206e2770fd6ef9ff61f4a7dcb4cf62768ec3b70fd9efa275ffa93b97ddbed27affd44c7fb83d917483eadd6eca5b90d9e6cf3a81d94c7fb9efbff4fff07b87ea0e31d179bba63f30d9ded2b6a1b (by decide +kernel))
    (s 78 (k 8 12 0xb7ea2fe87a79d45c9bb97ecf7557653b99dcbf5d7f23b55e9af51346645daaf697b2fa13a79b37ea2fe27749b21da16e47aefd89d90f667b25903a69a134f6dd76abb99e9df64beebb4dda86e13abffa5faff62fe95d4fd96edc3b15d84ccfb4fd33b8bec87643b29b89d13da0fc56a4dcced17729d22e9dee5fb27da5dc5eddf5b764f3be2ddca76271deb6ec9ea4d17b3fdcf76dbf4df83d29f6eec4ee27b49b45dc3ee43b13dc0c69b5cd4df67ea87613eefb67ebbe2ddc96e6bb09d92fcd6abdcbedd7693b9aeb3e40ea563fdc3f4ff4d761fecf8cf669d40faffd2b1a74f365bb49d9a7653ebff2ae9a694fa56e4bb13b45dccf66bb29d9edc3ed17a579272fed37703b (by decide +kernel))
    (k 8 10 0x49f55bb0fb53ed4f50fa93b99db2ed2ba8da936add5fc79d46c95b81dcf750be7792be8dd42ea369eda86d0ba63f33fa574c7a85b50cebb46eca7ebba8da4b695d4ae976d1b4f6e0769bb88ea6fe7baa1b99e96ed9fb0fa7bb0ff33dc0ee9fa77d91ea7ee67663d35fc3ecff683b46ec97d9fabfa7b73dd36d29f87dcdf62f4f761f73dd1bfcbedd7703d36fcf7dffb0fd97da6ee73b15d2eda86ccf6bfd41d33d22f9decdba95d46da86e27b4bf91ebfe99da7ecff693b8cecf646e9b7627e85b4fda37497b2fd31da16d37715d8bfa37e1b296d176c1b (by decide +kernel))))))
    (s 86 (s 134 (k 8 13 0x141d89ed07667f2fb4fdcbf627e89f3ccabb45eb2f57f4be51dce7527eafb9fecbf627727d51ecbed1769fb91ecfe58dcf767bb23b95d2bd9cdb67627a93b9cfc9ed57713d89ea2ee57b5ba73e819576a3d6cea2ed3fb13f57db26d0bab1b16dd66cdfb25d91daafd13a87963f23d51fa7655da4ee4bb3d93f2bed0fb57dacf9aed93ba9b20fcf7e4b4bfe7fb25fadeaafd0f546a0dc8ed97709b53e9974a3237d83a8df58dcdf5df226d27acbd5ddcff55f69d90373db42ea3691eb2fea72af627a9fb4ed9c6e5fa89ba0dd1f6e353628ea37d83ab1b91ecbfc9faa3b38dd86cffa8dd38d4bba0dc96dc3693d2ef9c7ddfa718ab72fd57f9e6ce3a798f3a718b7ac1f49dc4636dc5638ed87d1bb3bd38db07d27715d57dd76dd7b15fa0dc96d5fb13f93d13d9dfc96e7fa93faefc97e77f11a8f757d92fcefe234cee736a5b (by decide +kernel))
    (s 146 (s 82 (s 174 (k 7 12 0x2af5471c7cc7a9fd51ec5ee7773fd5fea8e9dfd9660d9c6d1ba97f51cb1b49dccf4f72ff68fb17fa1ec56d8f715d4bdceed27aab927aab977757b50da8f64728f62f73bd89dcff627b4bb94dcdf62f4efe2b6afb45ec4fcdbb13f3adaaf50fb17b43ec5fe2754ecf36d9b1fe9be24d37d9fc9fb91d79d58ea86e6fb43a43679d6cdcff66f4a6e2f703b (by decide +kernel))
    (k 8 11 0x43ea87c7be79f3beca752f687937a77f4be98ee97b13917679b2adcff6970a7d8fb4b8e3755f81ed2e38fc8f53fb47b89f9ef68ff17b50dce6e7fa93f9dcd9a23586cdb681dbcd69d9dfc4638dcff547b23a8f761b8ad9c7493e798fbaa1d3bc87f45c79b1edcef5b344690ea1f62f52ee07b33baad9bf53f29e45fcef62f44e60dce6cdb6c1d51ea2ee8ff37da3d89db1ec46e77755b3cebafe83715bc6d9df52f21e2afb074e3e71d2dce1f60fd5ee2fab1a73a9fa27719d83d57b50dce762ff03b89eb66cdb77db (by decide +kernel)))
    (s 112 (s 63 (k 6 10 0x4fea37493727d4bccbd42c8df51dac6cf7a5992feb1f46c77d4bf957d47b09f36d9d6d37aa390b6a1b3becee89eb66d17a778eb675d4fda4f5ffb47aaf73fd89fb66d0f671b57eccf55f4efe4f466d27b3ba2f6c1d49eaeee27681b (by decide +kernel))
    (k 8 13 0x133d7ff99fd27ac1ba3ea7f527727a2f6a1d49ea6e60dc66d0bb23d49da1eabfc26d27b47d99dc9e45dd1f613eefd4fd65d9dc71f7fdcced27a9fda3dc9ed2f6abd33ebffeafabfb49db6750321ed77723d40ea7e84ca3d90d17b49dabee67aa3a2f237cc7effd40c9fb4bea8e50fc5f647366d0f6efd7fea8fd3f673d5fdabea5ee86e8fb09fabfc8f683a5bf89dcfecdbb65f51ea7ee2faafba5ddb6eafabbf5debbecdba97a0fb4bf45dafee43aafba9da0760fe81d2dfc4ee2fb57d9dcbfb40eabecbb733d9dfd5e46dce6d27631b90ec4f55f55ee2fa93f49eaeee976d9db5fd0feafad9a27727b5deb0752f68ba6764bb (by decide +kernel)))
    (k 8 14 0xbba859571e7623a93d27d4db42dac6cbba9ff58c7fd49c518a3aabb57ea4fd0fabff55ea1e89da2ed93671b3fea6fca3aabb4deb26cf376db49ea9e89fa4f57f75bf99d07d88d3db49eaa657ec46d3bb4df49fa4f62f6d9bb6d8a7537f07fb0eb67e2f68bd54cafa237a9b3decff463e97b3acafd51d558a3697d3aca9b90e9c75b3e7bbb4ec8657f946d936afd45d33997ac7b36c81b4fda175971e7d17a9d9036abb4fea8e39e9fe51c93f93ea6ed836b1b3edbff547f57d97fd1eaefc4f4f74bfd47affb9ed9d6d47b57f42ea8fe23687b51ea4e4dca3d4dc63d49da8f51b32f4eb685b53641b81ea5fe87e8da7ba85bbcda1752728fd436b1ba5ecbfe474bf55f606e075b768ff5fd9edd5688da7ed2fb39dbced4e9ed9cf65fe67babd9b7563e75d43ca1b9efc46d57709b (by decide +kernel))))
    (s 138 (k 8 11 0xafd9dd37d58dcef69b24fd4b55ed47a87f43ea8fe77687d43ea8fe776b1b99ea3655dac7647e97d9ffc8fd6321ee47aabbb0dc4f67ff29a6f4cf68f779d99fceee9b6cbb4decef52f681d51c9792773bd94d5fd9dd3db46dc5f597b3bba6da1f547e9b93ba9ddb6d9c75b3f59ba6da2f547e8db64db27527abfdbcddb6d97a85facd9f640ec263ec8db55dd07527b3bfaadd87683f23d9beceee4375db6ced5f647671da7ed66e77729adb6a5ba1dac767fa9fb8becffcfbb6df9ddd36e6fb6df52dd4762fe93d51d3bba3d17d51ed1eddf69fdb6fa8fe6f69fd53dcaed1bb51fa0d59d9ffcf6e47741dacede6a6dcff67732fe87a35f7ffc8e53dcf6e67711b (by decide +kernel))
    (s 158 (k 8 11 0x24f627e97f4be9e6e7fa41d60dc66acda6f633b299276c78b7b11f49eb06cf328ecfb729d51ec47e533fed0fb2992fe7bd3afca642ea1ed4772fb84dcef5b3f07dd4d9f7d17aa990baafb3efc46d47afff49ee0fe27a87b97dc26d93707d89d118dbeafd91fcffe5fac1f99dccf597f19bacdc8f60ff21f8cc55d44ea1e3ac8bb81ecfe57dc46cfb703d43eccfe5ff11b84da7ecf3a85d9fe99e45c41b42ec66eb3685d89eceee1fb29f65dac7547f11b3eda175434ae4eecbfe4f757f51eca665da27547abb90f6c994fb2bb88dc26d57703dc7ec9ee87b39a97713fa3e9ef543f2fb97ea4f68f727b84dd2f687e93f40ed375ffb57b44db2ee47b03b91ea27d5fa81b83dc86e7faffa87e93f7fee7651e9efe5f6a1b99eddfd03b21f99c6fb58d21d99d4bb65d9f7583eb1f35ea1e40da9ee336e1b (by decide +kernel))
    (k 7 13 0x28fb5b91bf41a47f29957b29a33693d89fc3e81ecce8bd0f90370fda1c89b3ed09a53e5bd43d33d97c9fb65e9e645ea06d57719b70ea7f4fb78d8bbf33d83fc5f6db4e6ecb721baadb875273fe22ed66e6743f50fa93927a81b44d13baafb87e5374db (by decide +kernel))))))
    (s 81 (s 85 (s 154 (k 7 12 0x4eeaefe1feafdabfc47707f0fb35faee95dd776676d9d5feabe52f9aedb3b73ab7733a4f733d5fea968ad29d83dc9eebba6ba87a93b99ca5aabb39f94dc3ee77729d84ece7e4f69ff86ebbee476a5d9dd2b8efb51a77f23a87b0fb49dc3f657ebbb84ec97d4bac7fabfd7e88dccedff677d5fc63f84fbae52ec9ef07a63aaff0fa13b27b9edc9f6b7b0fa2372bd83d23ba8d98f577427eabb7fd5ddb96e4fb3dd88dd46e6772fb (by decide +kernel))
    (s 193 (k 8 12 0x125d94d0dd87e9b7d3b536d93689d77fc3e95fcce88da4f54b437e0f2fe4fd27f31ec37d974e652d0dd64dcf762370fb9ddc9f64fa9fb92ec3652eabfebff11b77dc8ee8bb0fa57e93da1dc8f64355fe23b0fb35f99f61f24ee7772bd70f99fe4bf25db2fa2688dccedff729d57f9f7e67a8db84ea76e73b45a134976433fee33b33a476e5b99ec9e92ec26e4bb11b6eda4f6d7f57f36ea7664d27b83d0f9c3b25d3edc66e13abbf43fc46e7b723d84fc3eb9ea26a4fce6a6d27b88ec3e64e9e7e4f73db84eccee1b72fb (by decide +kernel))
    (s 24 (k 7 12 0x139d94fc8f643f07b97ea37e47f45f84dcaf6a3b57f97dcaf69b711b94eca74fba8d893685a2fb39b49dce751bb39fa2dc8edcb72fd35fcbf577733a83b13f8ccaf91ba49f42d3bbb2ebfed27709d64dce760f46691da17517b09913e6dba6e9d654c3dd58d9f6e5fb09f44f9f617faef50f68db88dcf6d27b27d91c9dd97dd6f4eff2ff11dd5ed93b2fd91d93ee13b3da674bfe67b2ff91dd06dbbab9a5770db (by decide +kernel))
    (k 7 12 0x8bd5ffcef6471afe0f72bd77fa5e21fa2f64fad9b2bdc9f67bb2b8d3a8df4ed19b9dd9aeedf663d7ffc8fdd73bf57f49ed27739d38ecaee472eee77b0ff95ed7f6237079ff733b4aea1683ec4684c75b64ebbf50f733d7ffd4633da8750ba53b72dcf76cbf3dd3adc26ebbaef91766db95ecce84ed07e7b4ce97d9b750b427d5f48ee1b715d97d21a5fb2bb92ec66cc7b07b5cf9c74d3e75953685d42eabed0fb09b58d9f6cd3b2f8e3a51a57a69b7fda875b35f7e13b65b91d9af64ba69b64d9a74e3296d3b769b (by decide +kernel)))))
    (s 79 (s 151 (k 7 10 0x18f6b7f11d8cd47b8be95e4be98ed27657d2be93ecc7b0df88d17a7376fb6ced1fe1bb17927729d35fb2fdb313ee4bb19ad7aa5a1b76fba8eca6aefc375b3693f86ec2664c838d76afba5dd8761bb73b38fb264eccbd91eb2fe232c6db3b1195364fb41eaa7f0bb47a13739d60da5ed27b11d2cec66c67675d49f98ec2ddbee67729d52c85a27aa5a5324ed27a51d44fa0e35dabed5fb0df8bcd9b86ecf63deb66ea315f53b24f5837178d7a9df8cddaee77727b (by decide +kernel))
    (s 139 (k 7 11 0x83ea4f653f39ba4eae64efcaf5a7f63d95fd36d1b446e2b67fd4eea4ee234af60f693da8fdbf677f1394b49ee7370db35ecafeb740f527707daee9b7d07a8dba3ea97d3b657b31ea2fd1b1aed4ba8d9cbb4b9a7576d1bb4db2cea164eda4ec6373bda4d49da3fb66b5ec0eaed95ed5fb3791bb03b35dcef657b19adff4bbb7e9ee81dd275b329693da4ef0767bd49eb268cedaee6f52ed5fb19d4ed8ce93d93f4f740ecff725b (by decide +kernel))
    (s 145 (k 7 11 0x21bb078af1f7653f07f9bc57ab777bd7fed1f70b657b63d9f7653ec7d72ea9694c7fbafdd1754bf45d9ed29b9ddd17653b3dba3da976534dee076c1d34fb974e3a8df60de5ed1bb5fd9dfc36d0fa9db52dc976734a6e67735d3acc1d9efca6e6baafd9edca7e73727b (by decide +kernel))
    (k 8 14 0x40f583acbb9eec0fe73749d8ccbfa97a7fb92dc47623a63b89ecf7e53737b8aec1f633725a2bb25dbbfc1ec1d8ced17b59d63dc4764b44f67376fb77c63ba2ece762774dd88d258d3e9da53b39bb7dbbe49dccee0fb0dd8ad49a4b74dda8fdbe8afd67607733a2372bba4ec0ea6ea976936d9a4b70dd81eb87527713b9cdc9ee23b45f92fd2e95c89d92eaa69edd37697737b83ed2764b74dd88dccedff729d63d25da5ddb764b457e57719d88ec968add4699da2f623f03b65ed17633f19d54ecf7e2b76bb92dc9766751fd1bac1b88dbfee07aafd52fd6f6bff4bd52dc0ee4b733d81ec96e3375fd81fc6694dc1ed83b39f8aec664ed398d3a93983747d92fe06c6f76bd8ad19a0730747ff0df9cdb6760741ed4b729a4f711da6ec46a2ec47ec7b15f81c63b94d25b9edc5764fb0dfaaed8fe4f456e4b73ddb1ecf68adc8688dcaee6f73bb (by decide +kernel)))))
    (s 82 (s 67 (k 6 9 0x63d92e9f7d53725d3efc3f5bb73bd86da2e4ec77b33ec1fce334f6db2767ffbbe92dccf61ff39b49dc5751b37686d33d8ac67b45d11b (by decide +kernel))
    (s 61 (k 7 10 0x111d90d21da2dc5f52756e77ea2f55f67dd5fde0eeb7b19d94dda6d17a71d49f9a636d9fee4b72fd83fc46adfc4763351ee33b27d83dca6e6b717d93ec8ee93b3995fb4bb97dcef4ffb17b49e9e6cffaef91769da8f70db3be98e8be9dfd2755f647743b8bebff57fb17b2eddc762ff0db31ed5fe47725b9bec8762f723a23715b (by decide +kernel))
    (k 8 13 0x2374db3075bb256cef22f53726f6bb67df46d25d88edb6cfbf11d46dc56e93a77fa3ece688dc36d37b35d9bec57d83e9bbb6d9f7d77a8db99ec3e6edbfecc7671d46fa7631eaffe8ff5b8fb69dda3fc5f55f747d36fafee97677d3ec9d887677d3ef9df4b7a7db36dac6d1ba63f31ec5e91d43b9dec5ebdd17d58c5dbb0eac691dc96d63b3bf69ec5ed1b446e2b68bd9dea2e57c7db9ceca7d1b69da6b721d83fca764341fce3723d83fc4e97ec3ee73675d44f8f7e6b446e73a9da0ff25b6edc8f66fb2fba3e9d6d83a9da47386e4bb15fc7f8ffe2ba57b19eccfe5f6c1d5fd47b9ddd17697507ccb44f5df49f57f747b95eafe8adc5ee1b693b (by decide +kernel))))
    (s 100 (k 7 11 0x27ba6d8ebea7d46d9b761b43f51b73dd95e9b6d1b3fecc7665d8bc71d44c69f3ad9d743b717d87fb4f6134bed7f1b6cbfb0f94feaf91b6bfd5cd17f4eda4ecdbb03d3bd3bb4eec0e4ee9e681c6dbaae9deca373dd46c69d39d358db713d36ea2e3cdc36ceb6ebd81cff8c767bb36eb674f36cbd42d47f6cc63b99ec47e43b2ba7b75dd4eed1ee4b6ffb9ee9b7e57b098cf1e6d13b3da2772fb54ecbf62763fa1f687b (by decide +kernel))
    (s 88 (s 67 (k 6 11 0x133d3cec8ecffb17b77fc4762f43ee13b47f99c63f92ec27e8feeb8f3b33b91da9f6674675cb426a3d8e6e73b339a7f33dabd13a7bf09b88dd474fbb09a7367dd75da4ee5f6a9d3cc6df46c7da4beddd44c7daa3b13b88dcaf667f098fb4f7d0b6ffb (by decide +kernel))
    (k 8 12 0x22bb59f44ea164dd43b42e9b6e1faddb42e9ff5371ce36d90761331ed1b677d97d0f91ba858ff663b31ea17ebbac7f3bcafb93ebbed1bb0db07f25d77d9774ff717b3bed2eabebae9efc26e1bb35fa6dd6f67bf57f86ed5fe2fb11b9cdd2e9bdc47653486e5f689d44e96ecf3a59f36ca1b9decf7d0b66dd6ec7d8ef6ffb3dd9b74c7a8db36ea16dcba6391be859ffa5ff36db86e73a89f94fb8761b689d9ceb869edc3653e9ceecbb29f70c5fb36dca766fb2ff31da36e1365dd44fc3750b6b9b2fed1f62f1fecc7f2fd2fc7f8db729d8bc79da6db4f643677b2fe9fe36f97f62fa7fb90c63b1edd374e71b7cef49ecfb693b (by decide +kernel)))
    (k 7 11 0x83ecafe27b0d9df707d36fa26abec9e38c95b5fdc8758341e34eccfe4b6ffb86ea7687e98f5ff6b9b9eec9761b6a19132fec6fb2bf4afc9f5bbb0fb45dabee776efd3cea57d5f723b3eec97d0bb25f86dc5ecbbaafdc1f95f4ff2bfcbb67bb91ecf764b18ed77ea1d65c63f53dbfeeafb09f92fbffe1f3ff4d3a53b5ddd1f65743e7fca7b4aea2e91d25d8bdabed2768db46ea2f53b673d9afcbfca3a8db4ecbbba5ed1fdffb23a5f4ced73687b (by decide +kernel)))))))
    (s 96 (s 79 (s 134 (k 7 11 0x45f627b4bb57ecafe4724f517ed38db723d49fa57e271feed36a5da5fcf76274be57fcbf62722ee7f72bd4aed468bdcbe69da176dba71a6f53649da974ff2bee4f745b41ecefe4febfd89d25b58ec8ed8f6a5d41fc4e9eecffe2732ed2bab1a0f73bd54fa4e45f897683e97b49ea97e2334ee5f733b (by decide +kernel))
    (k 8 13 0xbfd50fa17563715f89ecae2dfa874ffacbd83c5bb4adabee2bb39d20d9574ffe81adb675d42d09b58dc67597447e67b23f65fc1ee5f2a6e7b6a5d89fc0f62ff37d3de96ed276b1b40ea2e5fdc4f4d3abfb70eac6e4bf4db69eac7edb21749f713d63e9ce40da2eb1dcbf49ff1190bb13ba6da0f58f4af5a76d3d94ec8e63d94ee27b33953b03f91db2eedfa8ba4bad3b63c7bb54ec1ecb773fd91fb2fd63a7bb97d11f65ea9f4f772fa27737b9ed9b6ce7a839271fe4afb2f65f46689da574d7b49f89dc97d73707d4afc4f4a7456d4b68db97ec0f54f71592fad39a7b7b8db713d4ac7fb4aeccee4b69db (by decide +kernel)))
    (s 82 (k 8 12 0x4bf517f17d37ebfe2ddcde99c9bb89ea6f56377bd70d3997f693b3dea2fe93b29f4dda2f47fa45b3ce98fce37379276bfd38ea4fe0f707d88d47b94d6db3eda574d726f693e6db83ea57e27516d63b11a275b6dc3b19d3cfcbee2746756375db46dc5f57fe9db92e8b692ec8e31dd27687f29b57ea4eaedd07693b29adb6c7daedd1f6b3a93a47757dbedd5f6bb771babec8fd5fb23f9dda0f62f78db46daff53b715b4decefe2320f5a725765f48ecdf6afd9cd11a27b23b97c7bb3ce9de5fea6e4ad9b69becbfcb7abff9dd98ee67b2397fb47b70dc1f68bb15b9feafea3dc5ed2770db (by decide +kernel))
    (s 88 (k 8 12 0xe7a838dfeaff2de9f7da7b2bb53da57dffb0dd25e977d8fb0db3dda0ed2f65bd4afa0e67e9eea6ecbee9372fd9bf9bfcf720fcf7b23b57dc5f607723d3ee9b667dccf64b70d92ba7d91b456e2369bb3fea0635ea16e7ba1bfb6c8db3fe8ff4db725f65ea37e2b70d91bb25f84ec36ef3645bb6ed769ed3fd95d17fa3cffd92ecae9ddd5ec7f681d36d03d92fca6d2d94ee47b0394fb2bb8bc7bb2ddc5761b23762bf0da57757d70e9eed974beb2ce1d4ae98e37d9ff4f31f6d1b73db9bdccf62be85a2bb6d8bbe6d8ab70dd8cd25d8cc8db42d479c3641d97fc67e234f757f44fe235ef62f725b3be98e65d478ffb17b8ad9f6e9b693b (by decide +kernel))
    (k 7 11 0x4dec8f4f72bed17a81a7bb07d86da56d5ff0dd4afa9ed27745d9cc93f95fafe45ed1fe674bee77b53f86ea6e4dec3751b2bee0f695b4de9d69cea86d7f725b49eabfe1ba9bd4edabf51b695b2eea4fd43ebfb8ad98f4f7e69d2fea562eda4ed17a7d92fe7dd3eec97e33681b3ce9a640c75997a95a13b6da6f65db49daa6d03a7592fa85b35fc3762b4bf633679b40e9ff4e7e6bdc1fcbfd27737b4adabee33a75f9becbe81ecaed0b737d4ec95b8cec363cda9ee7b6cfb (by decide +kernel)))))
    (s 101 (s 85 (k 8 13 0x12fd33c7dd37ca18dbb0d927733d9eea86e43b11f9efa56ccf6a9b43ea262aea2642d9af507b33b54da7fd0faddf44e9175636798db6a1b91ecce42d33d39dc4f5cb713d43c67b3decf7e53f13d7ffc96cc7b33a47679b46db1ee43acff87fd5f65f721d9dfb3f6aff2fb41dc4ea7ed8feb748ed5f713d91eb1ee7ba7b94f1cfea7e7bda1dcbfe5fb13b49ea9e91dcfee53b39a77f43d97dc3ed0fa9f8f3acfb54ed4640fcbfe4748f4d7b3ff97d90ec9f73bd88ec2697dc8e9cdcff6afe87d44ea06c9f73fda0dcbf50fb3fb49dcff54f50639dd4ee67697b (by decide +kernel))
    (s 79 (s 84 (k 7 10 0x4ff647f61f9fe9be91fc6688d9d7613a6db64e9f6e4b6d3d45eccece3b33f4bf9c7667e8bb35dcbee53acf917b35f35db4f4ffb6df3eda4f64740e6ed93f4fb5b69ed976e43719d57c85d20d9df64bf6d8ab689d92e9b6e1b426d0ba63f41c89d9efa161ed9f6d63663d91e9462edc8f4eb73df9febffd8fb45a8f675da2fcf7e33725ba2ea2f67f675d45fccee5f713b (by decide +kernel))
    (k 7 10 0x9bedbf67f44fe77695d35fd6e94ec0ee7f48ed17a7ba9734e97d9f7643b13a33b13f36dc4f627b3bb45db1ee47b19d89dabee4ba7df28d3fd81d47f9fea0fe6765db36ea36d2f6b9b9becceace9f689dc976273fec83a93d36f956e27b158fb73bbbbed674db1f6a6dc3642dc37513a7dbb7e94692e9f6cdb655d32ea1fe9b1f6d0b6c7b40ec26acd3df4aec87e47a7fb6edb1f61b657d90f9fe3edabed6368bd2ffb4f50be63d63fb4e3fdc4f51be8bb20dca7517b2fb69fc8f58f665b50ec3663ea36e336a7b (by decide +kernel)))
    (k 8 14 0x7fe9c689fa4fd77e7bd57da2f57721fe1bb3df3ced17667496e67a85b8cda36d4f72fd36fa575434874f373df36ea368cda9ed17a958c7a8bf40da2f4bbf21f3cd19da9ecffe7bf25b3ada5ee2bb25a4bb0fd90db76dd7a97a43a95b3cc6df31e9e6bad37dacd6da7f779d22fcde84d976e7b671d9bd0db49daa6e6fb21d97dd4fd2bb25f9ffc0ed03a81d50da07623a89b4ada0ed5f6cfb87ea16b0ec46e7be6df99eb3fc87a69f3afcd69ddc36e07aafb86ea2e45ea36e1fa93d45dc474db256da7a8bd57da36e7b6a7b64da074dfe7b943e7fd37ea3639fa0e67da56d1ba5ff57ea57d5fa8db20da374cb6afd46fb868cda9ee4bafff86eb76dd7b11a3341e43ebfee1bb11a7bf19a7767fb92ea074c7466d0b721d9bc5dfb6ebae2afceee13b3df94daa6d276b1b (by decide +kernel))))
    (s 131 (s 66 (k 8 12 0x12ba979434274fb4f7e4be63d9dd33f31ea2e5cecafe4343ee4ba9da4bb21a7b703b49db3ed27a93d45dc87d17a87b4fdaa6d3ba95f91ec86ea324fcf3a93f64dc8752b24fd3f70fd90d2fd39da5767b4afe5f4bf4e7eddf4ed3da43693b67dabecdbaff90fe97f4aeabfe4ba9593f693b58da2f55fb5b99f1ced17a63f67e9cee876afd4bd27f63d23b4aeabfcc7a97b95ecfe93d53d87d9cee5fb3da1fb41b45da4ee77a9df4ee9ceee7a81a83e8bb38ec8663d93767f55e3ceac687ea1ee77651d1df9bfcdfa95f38c81b45c43b38e98ee1faff917a6fb49da5ee676abb (by decide +kernel))
    (s 61 (k 7 13 0x24f58f1e7527e97b69ec97cf3acfd4fd25f36dd36db3acfd4fc6db2fd25f4ad3db50dc5f4ffe93f49ecff62f1fed376c7a43b2fd90e9fe4ddb4f4dbf3fd93d4db90c93b92da1f643256d2f6b1b52ea7f517697d86ec964afa76d276b9b46ea0652fa0765f6cfd3bfca7643e9fb4fe9ffd9f496d37717d67e9e6e07e8bb9fed2e90fd2f4d767dd58da7fd3bb35fa5cb1adb17fe5fa6b97f1c6cf3a8d963496d03689d5fc89d3cda2ed276afb93ed0fd17ea1d57ccf8e76abb (by decide +kernel))
    (s 85 (k 7 11 0x111d49ec86e23b21faafa56d77a6df43dc8f59fb5bfabfc86e23b21a7fb5190f75bd5fdd86e4faafd93ecfe49dc86eb7f3bd4aeafe57dca6edb721daefcff553b0fb49fcbf62366dbaadcd6e43b5bf5fea2fe535a6e7fec7aa7f2393bb11d97dbff54355fe23486e67725ba0eccfe67a87b88ecbe95ec3ecefa8bd49d9b6d2b70db (by decide +kernel))
    (k 8 14 0x97d50ea1ed4beffd99ea1ed776bfd40fd5f62f4a7647695b57fc8766b43fe43b03b6efc365cecd74bbea9b4edc874d71e640d2bdabfa56d5f6cfb3cea0657fb26d2fab9f4bec8654dcaf5b3f29d9fc5df90dd2f653b2bb4adabed3f72fd90f95e97eca7643745b69ecbf64356eda7b47fa5da3753b2774ff66fb97ec866edc96d53abb9ffa67b57c9da6b717d5dfabe86da96d2774dd4ae9be8bc93f57dcaf607e9da1b24fd53e95d39c6bd37c7f9276afb67d9f7553b3b8ebb1792773fb97eaa692eafee536b9d90eccfcfbb03b54d98ed3f68bb (by decide +kernel)))))
    (s 61 (k 8 13 0x2af527b1394f73fd4fd03b9eeb7644c7ff92eb764dda975172feda76a1d3eeae7d3f721d89cabb2aeac6e9bf23da8fa2f68f6abd6cdc36d57a81f50d09d58dcf6d7faa5f9decbfd27b09aafe6db8aec663fdc8658db4ed3facf973f3bda6ccf963703b4bda2753f48757f296d3fa43d84c97f41d9576132aed636c7b4fe947d93ab18eb73fd67dc5762feb1f2ce9d68bc9fb90ec0f5636cfba6dd57643f2fa27227e43a55f3acb1baaea27e73e89d3bd5bb52db76e27aa5a7331f563e9bd49c89b52d3fb86dd6f62b297e2bb21f58da27643a8596374dbadeac76a36ddb49ec8753f6b1a7b67db49e927cff31e58fc8f65f20751373dd8cdc4ed1b6afb (by decide +kernel))
    (k 8 12 0x14fb0fd99c9bfc3e9774d3693b9efaa6d07a83d81dc5f5174af607693b57d9f7537ea9f57cc9b49ec4fe27a53b97c69d2efb4f50f72ff97ec4fd0f436d53687d69fcbfd4f69fb9eed4f62f537dbb74dd8cfb1f52f4bf683e8bb44da8769bb19b99ea26c9f713b54e9cf527eafb46eb1ee27ab9f46fa5ecd7765d6ef9df68b436d2b68dd54d0fd86e9b646d33b6cfa2ed1ba8197325ecd7b25d9ffc4e39fcced8f687b55dc9762b34f687a93b1f25ed27a5dba1ea4e46dabf5a72af50fa93b20dcdf6d7b49b95fb4f6aff33a5f709bacd9ff54f34fd9fb2fd87dc8657d9f6e7b693d46eb4f4db6b9b53eb4f55f526e57f33a77ad3fabeabec83f3dbacd9b74a727fd5f1f6e9b6d3d69e906e7334f527b57b63cd3d99dae6e1b6b1b (by decide +kernel)))))))))
    (s 117 (s 91 (s 139 (k 8 12 0x2376bfb47f98fabe56dabf69354fd4baa3f89cd9a4f6d9d99dc36ec7aa3f89cadd37ed1ecdbb39a6f703b98fd2f6a7b39f98dd4f4f3ea3f89d27b99d0db86ec56e9b6a3d89d49f6cd15a5f68bd37ea86d17aafb99ed2f653749bbcea77ebbb559136ada43eadd99ea26e73713b49ea8ea4fc4f5dfb4bba4fccee1b737d51ea9f5276a7d43da27703f4fa93f2fba8dd5764344f57360ec8fb65f86ca7b99da97693f2ffa5d29b8cdbf6cb7a5dfbdea8eec7f13a27aa393bb47f91daef643eadd89dd3f57751fe4769bd8cca3b50da2f647aa1f29da8755b71994fa9bb49dd96c97b4f957eb9d8ae94ed27f45d29c9ba3328ee97729d8ad23ba4da3f4dbea58dba8b93b66dd52ca3d91c9db3bda7769f68bd97ea1698da9656db66cdfa53d4efc876dfeadb6cdd97697b3795b737d57fd2f67f69bbaddd2f5374a6e07725b (by decide +kernel))
    (s 147 (k 7 12 0x77d67eaae50ea6e81f9de37dcced27aa391fb158f7276e8fac1b97ed1e86eaaea9d9ded4babfd81ed1e2dda76d83206d7fb03f4eeaff627705b39e96e4efaaecc3719d67e9efd3740ed57a77b4efc6758366fb92da3750b1ef543e9b963a85b34ea87d276c1b4ed23d82ec0fe1f6a3b46ecff50b685d49cc1b3cec0fd3b681b51ecc7547e41b9efa4f60726ed2b6a7b55ea17e27b339cf67fd4aeb3ed27733d82ec96e07693d81d13d94da4f60b6c1b3fec3ea0ec96a4dc3f64b40ed4768bb (by decide +kernel))
    (s 145 (k 8 12 0x227b47a2bb15d86c6fb99dab768faadf4ed2fd94d35b98da1f5634cfd83f57f86dc26d2babbf21ec174f36bbf49ec37d83757b98ec3fcffb5ffa7d67ba9d13d9fdc57543f0fd8acd9b77dd0ed1baada6b3076d74ce9edce6d4f74fd86fcbf55b695d36cada7b6efd8ce9af5b3a81b9eda9f61b6adda3fc26e7f6d9d65d49d84fcfee33b57b97da1ed1bab9f9efcff67fa77b9bcb9d9edabf53b2b6e9f51ee0b713d82d3fd89fcf6e93b57d97da5769f715b3cea6e99daaed47aa5fa7eabf583577e3368db84ec16a7fc664eddb768b4f6e53725b (by decide +kernel))
    (s 129 (k 6 8 0xa7d53ecce90da9f517537e7baa7a9bb5ff99dc86e8fa8b94f4df613ea7a7b729b89dcff66f5af67bf35d9fccfb9beca6d4f721d7efca69ad33b8cdc4f653b4bf4eeca7d7f713a27a9dd5fdc66e7f74dd94d29dbcdd4fe6f725b (by decide +kernel))
    (s 137 (s 69 (k 7 10 0x14baabd32ec6649dc97667b0fa5f6e7b4edc6769bb0ff97c93b51dcc76534ce90eddfe1fb3df42dd0ee0ba8dd4ecada1fb41b99d3db97daff557aadb92db66e1fa93d55dd4fea7b6b927f37b4aeab682d29a8f68fd4ac539fba89b49ec66ebfb09f82fab6e5f6afb (by decide +kernel))
    (k 8 12 0xc7aa5f31e9fea3ecbe43dcbf67f2aecdf4cee9bb47f55ce78b3ae79dfb3fa9773db97ecfe8cdd2f68febfb82ed2fe5fb3f95772fd8cdb075472765fd986ddfb47f5ceabf68b72fb4eeafee331bee4b757d4ef9afe5fa89b55ec97d5b685d49ca3f8ae9ee49c9db36dabf5dfe61d37d53b82eabf5df757d92ed96ea7693dabf9ee9fd906d7f4e761baabf42da26d2b65dd9efa87d27b3dd36dc9761b6a3b9be977d43aadb57d98ee1374dd9efcdfe73b4da7bf53f9bf93ed27b57da1fcc76bfe6fa8f685b9efa1755b6efb6ceab7e63b25aa7f5fda3dcf6ce7b57f65d3dfa9fc66e7f6a7b (by decide +kernel)))
    (k 6 8 0x8bd6cfd0fcdfaa7a7bf53f94dc366ced0fe9f50f6bfead93b29ee7bb2ffa6d29b98da2757350f69f6b9da2d4dfa9fd4f663b3df9add0ed4f719b (by decide +kernel)))))))
    (s 86 (s 85 (s 146 (k 7 10 0x98ec8e38e9d651ea36d1babbf45ca5b51ec7fe77a45b91da86e67b17d8ffce6caba77f86dd3f66729e4de9f6e47679b84ea5fcf3aa5f8afd3f62f7098ef71fd4bfc7f547663b3eea5f673aa3b38db674efa33b3cda2ed9368bd42c79d89ecce45d92ee2bb17a9f68fd36c67f53e9e6d77679d5fd33a3f21f57f1f6d3b681b (by decide +kernel))
    (k 8 11 0x233a7df53ecc6eb3b219b3a81d42fa9ee63713b8fec26e47b1394fb31b82dc7f677ea5d8ff9f7d4f48ee2b755d8febbecfbb55f89dd27683b13b8bea2f6b7731b82dc57683b13f98dc4f56347f647715d4efa06ddfba9b3eda1752744fe9321763f709b9edcbee93ae7da4d13b84ea9ea6ed6ee6372fdb5ea9ee6722f69f43ee0b24f6934bfebfb1fb84dcf6d27a81a6745fd47a8ddacfa16d4bb3bb8fda0754fb17ab36a5a4f70db9cda8f677f1fd89da4f64f506e4fb1f93b4cee67b1ff97ea4fe2767db40ea9ee3fb13f40e99fd77687d8fec4ed27276e4fb2fabfb39f8fda8ee2f6fdb (by decide +kernel)))
    (s 82 (s 146 (k 7 11 0x137a8b917b3bb82d13d50e94f4f3647a5f679d46fabfd371f653d23b3dda374c7a5bf60f9c6e0ba8b943693b2eecbfe27e6bd9dd23b51eaff677f43bbdfcef647733d2efcbfe4744ee77b0db8fda1eebbac1f46f9c7d37a87a73a49f46da06d47b1ff63d1fda0d1fd9cd8f7e83b15b46d9df547e87b31ec568fc9bb3cd9ef52724f53714ecc7ac793722ed43717b (by decide +kernel))
    (k 8 11 0x10fa71d51da8f657717f43ea8f6dbf37f51ed2ee2f713b89ec4f547aa3db0dc7ee2f721b40ed7653ed97667749b9bea9e23f9e7d0fb17d45c8788f681b8bec4fd13751b8cdbf7693f47a2ff2ba57b55a8ff21b8bed1f65778dd97fd57e27741b82da27527f47f8fea2e9dda27547f17b51ebbfe27b41f4bd51a27a7195f67db4bebbfd47b37baaec4ed1772fb4bea2fe474bf6abf33a5faa1d2eda2ed4f21ee87715b49ea2f627a658efaa3f3cdc5edfb687d45fdf764f51e9bea8fe6fb6ff89dc7ed1fb13da5d1fb99dc5ee7370db (by decide +kernel)))
    (s 88 (k 6 9 0x22bb59f86ec5620ca7ba3edf7eab48f513b49a2ff39b86da4f513f49a2b685d89e98f63f67bb36ea4ee5ff3db84da9f61323f58f723d84c93d36fc16e2fa93d84dc56d4767db (by decide +kernel))
    (s 100 (k 8 11 0x43e9e7e9bb13f82d31b31e9668fed67e6328ee4ba9bb92ec1692ecc7d27ea3b22dc5ed47b15d73dccf547b17b43dcf762f4169eec7fe83b13b8ad906e4ba5dda6d15b43f956d97b27d99d13b4dea8e8bfb9f50bf13b92dc5f6c3e9ba0b731b45da8f68fa6df4bd9ef50f1e6d0fa8bd57fa8e49d9e69cdcbf683456d0fb05d89e9eed0f55ed27a79d43dc7ee5ff3db51ec7fe0bb1fd82c7bbabedc763f687b97dd1f6aff1f8f7a45b91dc96e13675d9cd33d89fc7f50ff2ff84dcf6d27a6dd4bdcf753b705b91ec17e47aafd4ece7f91d6db89da4f527b1f937717b42ec26e4b67db (by decide +kernel))
    (k 7 10 0x57e917e0baa7b8bec7fcff2be45da2f4e3b25b2ada8750349748b45ec87a8595fe8bb40ea9ee63715d3aecf7c83b198a36c1b82eabfd1365bd57fa7640d9f6cc7a81d53fc4ed17f15d53d0dd8ac8bb20da6f4ef1e7d032bf62f6afd53da87497a85f3cda0645dcc6ebbb058f3ac1a4b68bda6ec9657dc56cfb68db (by decide +kernel))))))
    (s 81 (s 85 (k 8 12 0x2a762711fcfba49f4ee9c6d13689d46c71d89ebbfd0b67dba0dd874fb587513e8db8aecd64edd0f63ff61f77ed2649fc4ff0bb63f8fda16e7b709b98ea27e0bf17ba1ec4e8ad2ff52ec37e7771ff97eca7517f27ba0dc3763f227e3347f627b0da3f296da7b0dda0da4ec6372fd93d13a1b47e44fc6625dc5edfb713d98ecef6db64fa1f70dd46d13d3edd06e63b49d9efcbee27f2390bb0da3f709b8fec3689e9f763f6fdf93ea968fd0db44dc374ef717b9cdc5f64f597e47b15b9aec8e8fdc7f707b1ff33d9dece7b2ff49ec57e2749ee13b13a3f715d8ffc8ee7b673d4aea2e8fdc9e5fdc5762fb5db93ea5ee33725b (by decide +kernel))
    (s 82 (k 8 11 0x48f4ef21e3bea4ee3fb1fd9ddc4f61f4576271eed0f4bee27aefd3bfa1ee73b2f927741b45de47517a47b35ea6e3bc7da4773bd91ec16ca7f47d82fd2e8aec8fc8770dd9adcaee5fb19b49da6f51fb2bf8cc93b86ec7fcef687b92dcdf487e93f81ed1f5df24ecff665d41c8fb9be9e7d072bee97b21a5752f5074eee43b61f90ea26d37577633737b8fdc87707b61f8ffc56ebbb19f94ed77633689fa4dbf6e5f75dd3ceabfdfb727da3cb1d8fdc36e73667d47ec8f5276678a76d9d33d81d57fb669bdcaee3fa9bbaeec66e4b717b (by decide +kernel))
    (s 88 (k 7 10 0x51f63fb5d8fbf35b8fea4ee57a7dd60d9b7673693f36e9eee4772bd43ec8ee3fa93a57b23b60dd0e8feca667fc8e86ec7fd9ff238c7739b4ded77d27a7d8db44f6af687d36fc4fe93663db1edd7ddf72ba3f73db97dc26e3fb15fa6d2ff3eea1763ff09d49dc36e73717b (by decide +kernel))
    (s 100 (k 7 12 0x43f59fb35d87dbf762b71fb42ecbfcd7b2fd98dc3ee5fb13ba0da4f553e6df31ea37e7373dd91d3dd89dd47663f858ebb5db45fcae9efc7ee5f709b3dea57d0faa9ba6c87d45ca9f7edabf55fa7bb43c9db47ea6e41ea2ed1b725b95ea6e92fa37e47b25f45ea17dfb693f5cdcaf64b51f63f11681ec7e45dbf6d53717b (by decide +kernel))
    (s 73 (k 7 10 0x2ce94e9cfa5692e97f51f4e6cdbea1b8fecdfd1ba95a13b37d86fc5ec93739b38ea5697d9e7d5f709d20e9a68bea3ecdb709d4eda87e13b17d38ec26c83f2bb8fec3fca7725d8cda36d83673da0c79f53fc675fbe79f8bd9e75fba5ff3fc65b32e9fe43c5df87da2ee3fb3798343f63f4bee4b49761b6cbd97c97d92d9b6e136a9b (by decide +kernel))
    (k 8 12 0x8fa9df34fa1750f673d36fb2f553f0db3adc7f67bb1ff84dbf7583a7bb60ea36e2f717d8fec26d17a6395f669d8fea865fdabe3ddc275fbb17b84eaa7e4b675bb5d976d5fa45f8fea574e345f66f641b86ecaecd3697d3cd09d3edc5f5fb679d54fa2686d9d6c8ba75a3fe87b54e9f68ffa1f67bf2b913b3da3ff39b95ecf7e3ff2fb84daff613aa9b92daa7513b2b95f717b2edc9762f177d43e89a0ba89d8bdc9767bf09b3ada9f4f3e6df9ee93fe6fa37b3cc8bb46dc2763fe87b1cdd1ed3bb0fd57d09d81da36d5fa89b4bec3fe9bb03b42c87953735b (by decide +kernel)))))))
    (s 96 (s 88 (k 7 11 0x93ed2689fc8f61f67df53fa4f5374cfe53b23da1dd363efa9ee33739d94fb3e43ea4e87c93d89fd26d37a93a3f72fb84da37653e93d46fc27e7b705b67ec7fe1f517633aa5b91eb3e8cd0f8fb6a7b99d23d84dcd6e47a2df43ec8fd4fa85b49d33b57ed1f673717ba2fa1f66747f6c3f49a2ff39b52dd27647e93d8ffc5fe934e6e1370db (by decide +kernel))
    (s 82 (k 8 12 0x13bb41f45ea9e94dcbf60721f57ff13ba5ec8f67375ba53416e2fabfd89dc7f62ff13b23729d95fc4fedb67dba5ec6689fd6f68f45ee07b13adb687da7eca69ded6e8bdc16e27576d1b655d40fa1fd0fb91bb0ed06a3fca682da76e4b729d82fd0751bf43d97c9db87dcd6d27b13f3bed27e5fb2bb8fd29bb0ed0623e9e6e9fa95ba5eca6e97b47b49ec0e8fdaff627725b8feafeaeea0fe5ff4fb43ec4e8bfc5f64b47f6bb72fb23dd976bb4ceb2ecdfd074a6cbb719b7edc7f4efe95d43d4bf89d3fd31fcef55f51ee3f496cefb49f99eceee3f4e6e2f733d53c95d57fa1f667695d3dfc5fd0f44e8fdc96e4772bd53c7bd37ea56ea7a8fd3bd9bfd0f74bb89d3bda8cafda3dc16d2770db (by decide +kernel))
    (k 8 13 0x497627a8bf54dc6762f49760bafdf8bda86e0ba878dfe9db5ddcf7657b17f7eda57573e75da6d13f92fd069ed9f6d5f67dd7ed2bf8cd45d43ed6634d9b7d0fb4dd28da2f4eb67db9eda9ecc3a77d37daef543725d45d17d40c7dd45da4ec83a95b57da36e57a8ba57a5db95e947d2b725d82fa4fe13b47d92dafed4371fd92f94fe5f22fd1f47f50f26ecdfa8bd9ef9e6ca7b1ff43dc9762f256cf3a8bf97da4ed5370ddb3fa57d17b03f49ca9f95ea16e1fb0d92b745d3ed19f86c79ba3ec27e3ff0f90f73db93ed3f53745fe4b703d34ea5636fa4ee57705b53dcdf4df22f61f725d8bfc7e8bea5763f773b41dcbf683f57d97d09b95fc6640ec17d2b46765f717b86e9e7e2fa95b8fda4ee7bb1ff8ced3fe134aed27a8dd82da5692dc0ed5f6cfb (by decide +kernel))))
    (s 126 (s 82 (s 71 (k 5 7 0x283ae7f93ec0e9ddc9762bf33d8cdc9fd5fa93a67b49b89dcbed73b03d45ca9b53ea76e07a7795f717b (by decide +kernel))
    (s 61 (k 7 15 0x89e8ff627b05b8feaaee5321f65ff3ba5fb1fb89e8ce9dd05abb31f687747b94c53ba3ec7e4bed76d2fa878e3e97d3bda6ea1d986e4b697d55ea76d5f1f6e3faabf81ec4e94cafb45db9f55fa8b927f47b53dd3f5df31f63f713d5dfc4f54f67fb89eabee9fb25f82faef52b713ad7683d81ed3fcff6abd9dfbbed27b03a2747ecdfa6bf41e9ded5f7a7b3aea27e33f39abbb25f8ada4f62747ee3fb49da9f9de57dca6e5f717b (by decide +kernel))
    (k 8 10 0x11fd37fa2e43d19d93d1f9cf67fd49fa4f54f693d43c6dd41ea06cdf6bbb92ec17d5fb13b44ea6e4addaee2f6afd8bfc9e9fece694c87d8ad3bb8fdaaee9fb17d95fc4e44dcaf653f39a2ff13a936bfd50ee462edabf62ff4fb92da074f325f5432e62eda0f62ff4fb3aed263bea1e3ad5db44dc66e5f683d53d3bd41faeecc7497607ebbf86ec5f63f683b73dc7f4ababbf3bda8643da0f50f4e764bebfb92e9be8fece6d0fab9a1b677b41edafe5f45fe3fb33b44daaeddfaaf973b47f89fa276d763fb9cea2753b1bed4f19ee7fa7ff95ec4e57dd2762ff13a573bee8fb7ff90fc4e43d1fb29d9e762ff49f44fd076f7b25b95dcbed27671b (by decide +kernel))))
    (s 85 (k 8 11 0x2bfb41d90c89b42ea074cfb57927753b9fdda767be73fa0d33aaff25d99c85d9ef9cee73507667226e9372fb8ae9ee9eec4fe4b715d45fccee1bb25f45ec57e6773bb94d1fb9eed6e39fcee4dec4f6b7753ba1ed7e53dc9762be93d89dd06cefaa9f47ea5762725ee1bb13b0f68bb4aea76e67727b82e9a7ceb3bf64ba75a0b693b8fea27d93687d4ac55f82d33da4fc9643ec9f52b70db43ec66d036e7b8cec4fe0b19f51f14f4cf5aed0376bd44ecbee5fa85b50e99ee27a8fb49dc4f673b1fb64d8c6cf3b61d44d7fb97d7fd3cfa1e97c85b8fec7f65f1ded4fb19b33dc67667e89d89da3ec97717b (by decide +kernel))
    (k 8 14 0x4ff66f2bf66ff21b95eabfeff2ef657b2ff57dd4ed53a77b97eabe53cb9b8bdc9e4eeae699ec5e54da5f54f71fb2eec97cefa5df3bea56d2767bd81fa07d2be95d37f9a7cf3e87937a7bd3cda1e40da76d4f73fda7ea0692fc668bda074eb2576e7747d90f9d752b703b97e9e697e99e4ada4ee3f6afb42e9d69eea2f62b719927671db4ec97e87f59d99da1ed73a93b9eec36e3347ed17b33f53d2591fb19b90ed3fe5347ee0768fd97d33d4ddcbf65fa85b2dea768ce9e6d1f693b8bdaa6d9f725d3dfa4e4bfa4f64ba6f927216e27a7df8fec4e45da0753745ed1367bd3bf99f4fbe81b4edabec83b17d3edcbf627f2fd57fa6e8bdc96e8ba69927b17ba2e907cd31bece3a5dda2f906ce3a69b45dc56d536c9b (by decide +kernel))))
    (s 101 (s 88 (k 7 9 0x4aeaa751f715d54ec7ed37739d3efc3691fb2755fa6da736afd42dcf7e5f709b84ec3691fa4fe1bb23f43ec7ed27ec7b67ec376a3f098df723d37fa6ee7bb099276a9b99da5751f2a7d9ff4dd36fd1761b67d953ee7b9eec36b0c75d43c85b9eeca7e0b4e6e476a7b (by decide +kernel))
    (k 8 12 0x92eae69eec363cfcce89e9d767b70d9176a9b36ea87e53a759536a7b5dea87da7a8ba53b0590363fd20f94fd2725fe27ad3b3cda9ed1b65dd49c6fd49c8df82e907cf3e73d4ada06e7ba4b8dbea1b53dd076e71d763f683f45ea2f52f695a7bf3dd8ff9f6e7bb1ff8cd2591b703b57dd376b3b1ff8cec7e81dc3e9edd3752b436cbbb4da2be6dd97ec27cdb4f6ec3b4da7bf0db87dc3f65fb09b36d3df4aec36e3f693b3cecaf68f537e4372fd42ecf6e1f74dd86da06d536cfb81e9be3eec4f51b67bb3ee9e751b69bb57fa2f663e75f87ec4f5cf66fb9efa4f613e6db89ec268fecd6e13acff92d9f6d536c9b (by decide +kernel)))
    (k 8 12 0x81d4eec3653ecf6d2b6aff4aeb4fd3b29fd43a93d20fa56c83b19937206d5f68db4eecf7627e8db57fc2762726f62f6a9b64dc4f5a7e8b8ef44f62f2e6e5fb13f69eabe91dcff4efaafb8bdc5762bae7b94ec8ee7fa77d57dc5eedb67db3feb1fd2f4af503f29f89ec56d5f68db57ea6e45eae74c36718d76bf953a87b4edc8f697b17b5feceee2fb13ab773bd99dc36d4b72fd97ec57e9ff13d9cdaff677f0db93dc5e4aed3fe5f1df4fb53f6afe8db94dcbf66772fda7d3f8fba81b4dd3db91daaed0ba95da1c8bb93fc274f7ea7f81da4f4efe93d4adae7d4f276d4fa95d4efc9fe67743a2fa6ff49fc0ed536cfb (by decide +kernel))))))))
    (s 129 (s 146 (s 103 (s 81 (k 7 11 0x107b53d8ffb2ed2fa6bdafdceee3fa5bdaed3bbaffa874d747f66374bb83dd3751be69d4edd1751ba67f84dc9f4fb6b1b84ec1629ec27483697b50dcd74b7b3bba5d3bd4bdaa6e7b6a1d3aeaa6cd32c74fb719ba9edb76876a1d93ee0ed2baa189f66bab7717d98ec7ee976f7d94ea77d2b24ecfbaa9f4fdceed7f739da5c9fd5fd9afebfb27f82dc9f69bb77acf3ded2f72bb (by decide +kernel))
    (k 8 12 0xb7b6ff4ff9bf54f695d9eea57e4347ee97b2bb57da9f4fba8191f6c9d2dcb1f57ec86d3f6a9b57ec7f54f73dd3afaa6d2baf7a7bb1fb47ecaef1f711d95d21da7fcf68fddd6d2f68fd40fa7753f2364bfae6e2fa95d5fcfdb99c8fd90daded2bb11d90fa87d2b45ed1ba9792b1f6d5f695d36ebf682da77657b4392f721b53d9774d3e9ff35e97753b2fed0367dd35ea06defa97d35fcf6d7f60ec7373dd3afa5f5834a64fdaff5ef48640dcaed4f2a6d176afd4beabe5cdcaf67f52fd5369dd57c9dd2dfd2e45c9dd95daa6d5fb4bd54d9aee4371fda5eade3bdd5f64f22f6a7b4bb8fdcf6e57416d3baa98f7b07b4ee9efe0ba8bba5e9aee7b69fd73fd2e95da56e73a6df60fa5e3fec864eda87d7f693b (by decide +kernel)))
    (s 91 (s 148 (k 7 13 0x3ce9b69efd2f57741e3ded7fd3768db56cafd2dc9ddabd1fd51da77613a9df3fdabe3ddd2ec9faa3d7fd93f53ba7bba5da6ee87b1fa0b20f6276a39776afda5c9bd33db2eca7737d57fc8f66756f63f5b6eb7b5fd8fd9eed3771fd82fd7f62f44ed7766fb51edafedfabbb65cbbd65d19b3cea37d77eadb36ebf65dc9d94745f6b76cb9376a7b89e8b753b6add38da9760b306c9fb4bf47c63927b05b3cdc7f5b3b17b89fcf760b6bf90368bb (by decide +kernel))
    (s 139 (k 7 12 0x28f53baaf94f28e3dda7755f18f66f3f7e6fb21b51d65b90ec1e5fc9fb45dcff60f4876874fe56daeee43a9dfa1ecfe5dd9beb6ea777076bb91773fd4fca7b4ddc8f4ffea38f7f3fdb0fa9656cbbb37ea3e29e9bf60f669d5fda76d7fb31f38fa974f36adb45db66d77a5ddb2c8bb3dea87c3f2e640c9bdb0fcdfe97aa5f9cdbf6cffb31d51dd77d1b721da9fcfe45ea96d5b641b5fe9a7d4faa5ba1ebfee6fabfd90ea9656dd0ee73ad9f9fddb6e6316eebba9bdaadd9768767bdbaed0fd37b4bbb6dce6ebf71fb (by decide +kernel))
    (k 8 13 0x1ef55fecbf84ea774dff5bf46e8e6edb69dd40e94edff657dadd21d6cca3a3f67bb4dda2f647b6d9ff1ee4dda2f6bb36650ea06ebbb45947abb943f6db5cc5db9eda8f52b22e7eda6f5772ff623e8bb56daff4abe85d37ea86e7b65dd50fd0f517ea5b50ec8eebb68bd3cfab6ee3663b4eecf64decced3ba9bf37db2f643a9bb53da4f6671be53ccba7fb13d9ffd0ed7763fb5de9bfd43e5df99ed5f4df6a7943ea3d58d9b6edbb13d98dab6cc774db9eedafd43b6df98d4db5cecf7d17abfb47ca3d9feaeed47a8df47cadd52c8bb1cddb6d77b57b29ec7f55b71fd4dda37573f37db7fb2f53719ee87426e7b67bbafdcff67bb3ff3dea6e29fa9e8fda4ee47705b (by decide +kernel))))
    (s 79 (s 139 (k 7 11 0x49ea8e9dfa8f6976bfd51d3bf56ea8ea5da2ed4fb4fa6fa9d947eadbb7dab74b7e8ff83cafd3fcadf83c7bb60ec1e47c9bb60ea9e82ea87643eadb3ddcff60f68bb4eecdf55f2763edd2f66ff0797f22ed4775bb9bea8fe7fb5bf9cecdea5da8e3ddcdf67f56fe0faa3a73f4bb45d9ef673b3192b41ed3771fb9fedafe8bb45da2ea8ef07713ab76add3dfc4f51f6a3a97729b (by decide +kernel))
    (s 145 (k 7 9 0x9bec17d5bab1b65fa375632b64dda774c3e7fd29da8ee6faadd64da6fe97b05a23b3df57ec16e6f6cbb41ea5e5cfac651d9f6d3bb3ff3decded4fb3df4adae74fbf1fd29da8ee53b3fd8fc63b58dab751f366abd5bd56ed5ee6f75bd3df9ef583e9bb8fdc16d2773fd9bd3fd47c5bf4dda5f4ebf3799769bd7bdd1768ba6db3ed3df47eb76d63685dafec7e29dd174e31f6d476a9b (by decide +kernel))
    (s 127 (k 7 10 0x9fecce54e9b7d0b596e7baad8eb66bd4dd37d65dcd6ca7a8f8a7a4bb3dc8fd3dc8fd3dc7db90ea7767b653b49d9ef643b3f91f69bb4bea5f4d7697d2ddd5fd1bac1f4ec61b35ecdfdcb2763eda8ee77693d56fd5f4c7e8ff65ca9b56ecef57f653b40eab7cd3ac98eb2a6cfb721d9fec4edef29ee9b733d54ecf7e7f783d9efcdecb7b3ddabfa76e77ecbdb1fcdee57466eafb49fabecf6e3f72bd4bea4fd4755fe77733a27729b (by decide +kernel))
    (s 115 (k 6 9 0x1ef6dfe7d94faad8e3a6bf5fda2ee0fa7dd3dda3e4dd9d766b44f55beb1a6fa8ff9fec1ecc7683d5fe9a6ceb75bd93fc4fe0b74db53eb07e27ec1d4ed57f3eea2eaddc1ee53693b (by decide +kernel))
    (s 69 (k 6 10 0x35ecae51fcdfd47b05a4f663d95c57a0f67bd3deb27d5b705d35ca397367db51ec4f5ef23fe7fb5ff89fbde83dd7f547663b34ea0e69cf7d83da8e3adaa6edbaadf83ca1daefbdfcd723ece3aa993b5b7e53a69d60dcaed476bfb (by decide +kernel))
    (k 8 13 0x3df5071ff5ef16ecffb6ff3ddaa757f2bf4d3aa593b727b9aec467bda8ed5fa51f5fc8fd42ed8ed5b2a6d3773dd2df86f52f757f2bd7ffb1e9ee25e9ae0fc97f5fd57bb7d27b94e9af627f33b9fda4ed83a9d94bebfd1cdd5fd3bac1a5769ddc7ea5eeafe8dd4efa5e57d2bb35dac74a3f27d82d9eeca7aa9d47d92e58e9eeda76f7d95cd39532beb7e9efcff69bb37da8f573ab1963a9bf60ea3651ddbeca368fd69f96f54768fd51d3db47ea0e51fa76d7f661b72eaff4c7a8387372b973a9db54eb96d476d395faadf4eedb75cb0e6d3bb2bb51d9aee6faaff57eb1eda72c766fea3b3ddb4f51feb1d57f9eed3767db (by decide +kernel)))))))
    (s 82 (s 145 (k 7 11 0x20fac7d4ec7bb47c9bf3dec7fdff30657c9d9476afd83fa5f5ef66fd99e9bfe0f707d56da0f5efa97b4ec7bb47c9bb7fea7755f1eed4767dba2e8ff51feddb4eca9b3ae9d758374bd46fa56cdbac1f56c6bdaecada2f73fd8fc63b58dc7f63fac1b4ecaf94768fd4df9df4db2b6e0b693b (by decide +kernel))
    (s 139 (k 8 13 0x2b7643f45a6323f57feada936addaed37fa2d31937eaddb8ed76d7fb71faefd0eef3b45b98c5dbbddb075ffa93b3cea4fd4775ddbcfd8f53b526d47b31b4ddc1e36eac7d17a81b45e9e6d5b765b3dec87d4f5175433f753bf49b47ecc6d376bba9f6bbd3dea9fe43abbba7dc874f32b6db375fdaeeab6aadd0fd77a9bb0f2feaefab766f73fae3765da5c9bd7efcfee93693d9bea2ee43a9bb56fd4f66fea3b98da4f69fabbf38fbf7d77a8bf4dc9395b743da5ca3bb6da9ea7edefed72b76cb26f6bf74bb3ddce6e3f73fd7eeaff5b328eaed8c6e7fb45947afd95b52ecbb66fd5ffe2e5df9bf57ff6bbb1eab7dfb52ee73729b (by decide +kernel))
    (k 8 11 0x133d90eaff473f07b5fecfe0ddd96e7fa79d3edc174af72bd7eeab693daff60f66fb2edd6f67fe6fdaeeab694daffd47b29f3efaffd7fa6fbc3dd2e83dce6e77a75d82d6fb83ecd688cbfd5fec4ee77705ab76bbd99db9ed2fabbf95ea8ee33b1fa6faadf90da6ed5babbd90e9e74fb28ed37753bb8dab74f7a93d56faeee67b1f937753b3eee0fdbb4d6ceb713d90cadd56ec86ecb69bd47ed76e43f4fb47ea8e95cada8baada236a3d4efab656ed76e436f7b5deab7ebbb21f4ddccee776fdd3beab6d4726f4636add56eac6d472ef55be9dd51dc4ed37aadf8fd976e536ffb (by decide +kernel))))
    (s 100 (k 7 13 0x2ff537aa79cf72388faadf4dea9e73dc5eb7daff4dfebfd83fce6d63b4dd49f9bf67fb3b8fb69bb83da2f57ff13b73db2f53b32f643ea9b4dfbfed37afff58ea8e57dc8ed17aa9dbded0ee0f26ecc7b23947717badda9f54faadb51c8bf42ec87663b21f28dab6d4726ed37a9dd8bdbfeebbaadd82dabf54724fe97723b8fdc8f5cf4c753bf21f31ea8edff733b (by decide +kernel))
    (s 88 (s 73 (k 7 11 0xdba77937b5ba9be63b60ec4fe0b6afd3ef9f76db745a53733d4dfa3e39eab6eb7f6dd95dbfee0fb3fa3f58f67ba53ab7a7dbb6dd1646ed7656d09b94dd5f66fe57d9fdc7f613709d56d63b82dc8ed7fa79d5ff8fee0fb29f2bdb075473fed2ba858631fe2af9beda7aafb0fb39b82ec8ed83a8ff90ec9ee47b07b69ebfee7b727d99db0758feaf9474a6cfb73bb3deaff55b4decf7b4bba2ecde91dd3751ff45faded2e51dca6e0faad8f7e9ba3f717b (by decide +kernel))
    (k 8 13 0x51ec874f3f3f93766dd4dea5ee6b6a3d9eed96e7faa3dc3d8d69efd7ee6faa3f65fcff537753baeeae63ecdddaec57fc1dcd6ceb67bd4bfccf67f46647ec86d3768fd9bea0e3fd98752f6579efa7d8f76a3b9ddc6751fead937f45d4dfaa751f6cbb95ec27cfb15e3ee9eed47729b4beca76771eed2faad8df6cbd53c8f997a8f93766ff51eca7d1f4dfd4faa38b767bb3dea3e53fb07537657b3eda8f4aff37d2efd17d37a8f8fb73df6ec6fb54dc8ecd7aa7f4bc85f4bea3fd376e7b91ea3fd5350f5836a9d47fca6e87b39a4347ed37f11da2ec8ecc7e7ddc1ca7d3fd9eed47717b (by decide +kernel)))
    (k 7 12 0x137b07d45d97769bec1d9edca762f3f6cd3a9db5dda77573695d3cfd375fba5391ff45d82d4dad773db94d2bb45ea7750367bb57da2f4f7eaf92faffb57e9efd5fb2bb47da9ed43abfd38da87703655f45eaffe73b13f3aeafed8368bd57c81b3edaff4dba759436bbd40dcc6d5b723d4aeabfe97705a73a7ff57fc4ed83a69f3eca7d5dd57b89eabfd1f516e536bbd99da9f6db29f4fb737da2d9f74c7a8ff53dae6e7b68db (by decide +kernel))))))))
    (s 132 (s 158 (k 8 15 0x147aa3d65fc7ed63ec1d95fcaf64f713d56fc7edff16f583f2bf36eb07e73416d5bb79d60dc4f60f729ba3fac6d2775bda5d29f49ea4f4b7e6dbbcfa76afea7693dcaed47a9df8fda8f6b352f627f29d8fda4ee73693dc1ed66dc3b79b98c8bd94da77657f1fb83d96f5a74fe88dca76233fed3f739d60fae76b7b29b83ddaf69751fd17b47d6efa8ee0f729d4efa8fd47b079176c1b4bed7fed3b4bd51de3ed2fb63b65dc7eee7a939173ff52fb47b51dc46d9f74bda1d47f9bd29f51ecc7653b07b45da6e93da87583a95b45ed1fd0b6ad8f3b29d9fcc1b5dc8dba3eda75836bba97b5fd93dd2f4cf6a3b5ded0f67328ec8b78fba3ed0fcb7f69fabcc1f5dd63b57ed5ea3ece6e6f69bdbdf9b7e6721760bb298b7645d99c5391712fe53b83bafda8ed17a5bf3fda76e3f6b7b (by decide +kernel))
    (k 8 14 0x12bd8fd39f98ccff98ec5f67369fb88e9ee98ea7edbbe5dd94ea2f57ff138c7e89f2eda7ed6f2b6d6fb43f51fdaf5172ee51fd1ed63b1ff9bca3f91da8f56ff17f67d31b3cea269cfca6ebb6e5b95ec8f62727ecfbf31dbed17d98fcaeb6da36e2fb07d38ec1fd27707d4fdc8edbb745b50ede656ed56d972df6876b7d5bed0ee6377dd67d2bf49ed1feab2df53b679d5bed1f54769dbbedcc6e73705ba2edceaffd3e91fd4f59ff4fa4f755a73acff7bece7e47711a47acfa0ff29d4ffb3f64f6c1b88d6df46db0767333fe0fb39a47723d60fd26d3b72bb4eec9fe63735b (by decide +kernel)))
    (s 153 (s 154 (k 7 10 0x8fdb5d61f9ed29a7ba9bd5dd4fb91da6f50bb99f45dd376c34f64edc86d2bab7f4efb87dffa9f973acba7beb7bafda8f6d7f4fdaeed66d976cfb8fdb3f60ff43917e5dd42d21daccb7b9ded6651fbde60da76e3374dd4eec66acdb9f59f466a5dbde60ea77e7b72bb (by decide +kernel))
    (s 158 (k 7 11 0x89ed37e9fb57d7ecfdda7dd16a9dd976b3277ccbf59d4ffa77dfb753dacfd5ee77719b91ecee70ec1fe47ecfd91d53b9dd79b5beab6a9eb3ed9fa9fd7edceed3b72bd4feab75cf68bd5bdc4ee9b731b50eac6bcfa8f4fbf3787b73bd4fea07543f59bbcdcde45dd7f597a9ffa7dceebcfd7f5834fe65fcdee4769fdafd83db9d5f99f759f4deaee5ced66a8dbfee57711b91eade5cec9f6a7b31b5bda2ee47aa3d5cfc46d3fef7b83ec8fe47b31da6daded3b721b (by decide +kernel))
    (s 126 (k 8 12 0xb7da2ed66d37aa5f67cb7a3fb39f67ecc6d27ab799f2a753b3064fdadf54f719bacda8eea7b1ff8bece6ea3b2ba2f4a6d6fa9d93fa9391fa65f49eb3ed83a9d93f6b7b0772b947719ba5dd276732ef4dff31d7fdc674c75c7e8ff31d9ddce763345ed276a5b37ea5625c73d4bc6bb60ea8ee7fac19976a9d49d2bd31dd2f62f665d9dda2ed3f66fd8bfa76a6cbbf8fec469bea768cdd37623ac9badf98ed176b7b89da97537e9bd4bdadf54b28ef07aa794fb55bbbeb3fd3f4c7d53f4db42e9e64bfaee67ea7f56f28ed77556d43b4dbccda2ed73aa599f4eeacf9f7657587d4fab7f98dd36d3b721b (by decide +kernel))
    (k 7 11 0xcfda9fd1e4feb2fe63685d2dfb2e67eb2fe63745b65ec1e67fac757741fd4fab193f32ee8f721f88d4db60ec4f6b322ed17b47fa4dcef53bab7f9cddaf627f17f9dcadb98db07627f39a5368bdbccb7d38fc1fea7b3babb6dda63739d4fd13f56ed76e53755b5bea2fe6fe7dabbf39d6edd16d4fb13d45dcae45ec9eeb3f45a57aad9c3f45a27f29b5becaeadec5ed5bae7927f6fd7fd5d95be9fb89dcc6e9b6e5b (by decide +kernel)))))
    (s 139 (s 130 (k 7 11 0x2a7b6dfa5ed87eb377fdaadd67547f43b9cc9dda8fd1ea6f9ef54f44f51367193ba718f35f6e9b327503a0dba3da4f643b6df52da2f53728ed3b50ed5b69dda3fd1f53bf7db3fea77e1faadf5dfdb6e876a3d2aea77d3ba6fad768bb51ed6fd37743d5ddd36d6f731b (by decide +kernel))
    (s 110 (k 6 9 0xa3ea7f66f71fa33b3bf57ed77e3fa9fb9bdc86e8fa9fa6f27f643abbf52dc7ee7374dda5faee90fd1fd77b1fb9cfc1ee73a9fd9bfd56d7fb2193fe7bd57fac6e9b711b (by decide +kernel))
    (k 8 12 0x51f67fb47a7fabf94becfadbf43b94da8f4f7f5bd45dce6a3ec86e2769fda6fd1fe87b3bad7b21d9ddd1ee4f6a3d9dfd0f527b5dba6d4bb90ed3768b28ee8baa5b9dfb07547e9ff5bd4bba3dcded9fab794bb459ffa83ba5ecded7f745d5dfcdf68b52ed47729b8cda97693f4bf5fea8f69775dbb2ea6f53f52f517ea3b52e9efe8f2beebb6a3d4dcb7a97a9fbaadc86e6fabfa97aa3baeed2e52ea565fd63ba4dd4766fab7d4dd3fb5fdd0f64376db94dd67547ec7dafedb7d4774bba1ed3f6b36b7d9fea7ed7f69fd5bc95d3ed6ddafda76edbaa3ba5da2eeaba9dd51c5bb4dde1f6bf52652faeee7371fba2ec8eaaed7768b719b56ece7e8bb4db94da8f67f5165fed1651d5db51eadfd5b577e876a3da2d65d8fca3faedce6e0fa9ffa8eab645eaded7f73bd9cd39d4fdd1f543eb7b51dd36e636e5b (by decide +kernel))))
    (s 83 (s 167 (k 7 11 0x223b21a57f21d58d19b52ecd7583efd8f7b2bf88da6ee7bb1fd8cc75f58db2665dbfee43b2bd8cdbf7657f21f95ec16d17f19d90ecaee3f32ee8f6c1d3dfac7633f3ff60ccbb7fda7ecf7a6ff90ed1fe57e7bd4ae9cfe8771fb4bdcf768fefdf7ee9e7597719b88c97d65fc7fd2fb2bb90da2ed9f735d9aecc760b68dd9afcd7663416eaf6cbb88d23b (by decide +kernel))
    (s 174 (k 7 11 0x243b23d91ea8ee6fb23a43731ba1eb8768f73dfa9eab769b731b9cecf7cfbb37b94dc4edfbb37f7fed0ee87b3ff51d3fd9fecc7e8768bbb5dbf754bf0fda3d3fa472ded776e1d56fa6f51f2c6e87b6195b236d97719b9eecdea3ecf7e4373dda3fce6e43b35d64c9f997efdb07675b4de9f76c3735f7eea7758373db82dd6f5772df53f32ed3faa3d5bdbf6e7bb3dd91dcf768f739b94dcc76b746651fa3752f32eea7acbd9ef9a6e6bb21a87efd8cb6cbd8cda2ed9f71fb (by decide +kernel))
    (s 188 (k 7 11 0x4f768ff23a43f53d90fb1f583f29b9efc4ed83b57fa3fc3e91ccbdabeb9fcfbacbf67dc3ee474a6d97b47d7edc86eb3b4df90e9d6a6cfdb3aec8ea8eb9f69b6b1ba6ea7ed3fa6df67dcf6e2372bb56ecf7e27b4db5bfb7756fa6df9edcf7647f2195b6cbb67eade94d05da3fd3689d9d76c3f3da8ff21b7edcc6d63b4df6efa8f4ebea9f50cfdb91e9af4dbac1f57cb1b91ec9e51db3f56f49fd1776bb40ea865dda7f56f48e7eed16e8fb3f93fecfa636add70db2ee7b719b (by decide +kernel))
    (s 140 (k 7 11 0xfdd56ec467ed3db7eed5f5cfab7a8773db7eec9f6473f765373dbd2d96ee7bb23d4ffb2edffb11b7ed27d7efcf7ee373dd65fd1f6876e1ba2eab758355edfb4f7e53763b9eed47547f3dfa1da8f547b29b7eda76e8fab1f7bd3ffa2eca6e27b43f98da2f68fea3d67dcaee27a9ff51ea2fe87f2b99f73dd45fadee4f74db (by decide +kernel))
    (k 8 14 0x16fb3dfaaec1656fa7f6dff47f7fd3db94dadf64ff4dd5bec16dfb2b7edfb53a8ff27a7b713b82eab761fecbb91dcc6e53b43f9aece6dbb4e76533f6e0bb31f82ea8f53b735b65ece69afbf632dd86dfbacbd9ccfd8cb6cbd5bd31f5beb067ed29b58e9b759f6b796fafdb22dd8eeafacbf5dccfd4bda2f5775cee471b751b4a7d83afda0b68dd49c8392f48eb1d94ed77a8b9ffacbd67da5ed6fa8bf5dd73b91c65b2dda2f56fabbb5bea2fd77196d3b73db51eca7dfb2df663f05b58e9f7d63b29f70d9e756ff31b9edab6e3f76fda3fb2f5ff6a3d98fc1759ff39faddcd646eb2fd9ff29b87da4f67bb29f4becd6d976cbd3eece6e6bea3b7fcb1d49ec16e4fa9da7b747b8fdbff5cf28f5fbe9fd9eddc6d63b3da7fb47b7fd4db51eb77e6b32f563f4db9cea8fe7b6cfb88db2f58343e9afce76234f6d97b3fd9cdc16e4772bb (by decide +kernel))))))
    (s 69 (s 167 (k 7 11 0xebb21d9adc8760b711d64dc47633236e23a97f46cbf943f31d7efa5763facbb4bd9d7defa7992febf9036a9b7ee8e7e9bacbf95dc1763fefdf3dd2b8fb6afb67daa7633f07d8feb2ee5739e56e9ae9dd9f7e0fb77f39c6b953721b65e9f7cfbacbd3ecfdb8fdc16e3facfd88fa3ed7f69fb (by decide +kernel))
    (k 8 11 0x1cfab7a9befdd52fb9e51ebf64fdceed47b3bd9edab756ff4bfa6fadf59f3f6e63747d56fcf768ff37a73693d4fd4db89dca6e77a9ff5ceadfe97a9df67dd0fe0f74dda1d379fbb3bb98dd1f53fea3d56c93f70eca65bdcf6e77b47f4ffade7edc4ee436b7da1ed1ee87b3fa87b4db98dd1f57fa9bd9edcfee5374dd5febde9fdb8756fe7bd67dd0ee6b74bd4ffb9e65e98ee97afdf94dcdee33735d3afbf7653689d82da8f593713da5f98f60f56ed27f13d51d5bd65c63b51ebf7ceb6fdd82d9f6d3f731d52cadd9efcdf68f681d51ea26d4b4a6d47abfa6bb43bafd98eccfb29f52fbf7e6bb35d9ed5fba3d43b82dadee43ab7f82ea7ed7faa1b82ebf7eb3a93a436afb9eeca6accc1d44c9dab31f6dbbb53f98da8ed9f71fb (by decide +kernel)))
    (k 7 9 0x4af54bb19b52eb06eb7b35f91fc1ed63b1f99fec9d58d23b82ec8fe8fb07a9baaffa3fcaee436c9d38d35f57ec86e3f69fb65dac7623f21963af7d52dc66e87b1fb58ecd7d4ba7ba0f73dd88dc8ee7bb59d88fcafeb76e7b90ec47e57f21d91fc1ee77b119073f760f546e33707d91fc7ed3f69bb (by decide +kernel))))))))
    (s 93 (s 91 (s 153 (s 137 (k 7 11 0x1bf65feabd97fd9ee4bae1fa6c83d50fe0ed13aa7d46da3e25da4e77dd37507f11dafdd7f59719febfb59b47e9ce41c1bbc1dc27527659d6ceb77613446ebf667db9f84e97daaee7f755d88ed36e93a9dd90dd4755b446d03b19b7eda4f527aadb86dc5ed97ad9d65c1bbc5ea97ebfb11b43ed7f62f71fb25d99f65ff2fd90d1fb55db7753beab92768bb (by decide +kernel))
    (k 8 12 0xf3a95a2bf59d53fc4691dd6761320f65ff09d86c79b70db076c745754f5be84dd7ee3fb5ff8fe99fe97665d51fe1eebfa77d51fa0ea5d89ed13aa3f49d5bb8bdbbee73b4ff98d4fd98c8bb8bee0fe9fb318cb741aa374fd49ec37e33516d83799d27fd0684dc6752ba9d8a3779d88ea1ee8b741d84dc8f66373dba2eb2f613719a5f70fb4ae9ffd17187647e87ba6d2991fb3fa2f693d30cddd8bd996d97a87f30fca750f426d2bb11d6ccddb8bdb976b3a61a13376d9724f64b639b6ee98632de0ed2bacb90ff0fd3bfcfe55dd9f65fb3fb84dd6f623ed9a1bb1fb8bd9ff557b43b8fed2fe2f68bba0dc1ee63b25a3fb259cbb21b8fecc6acd98eebfb09a6351767bb09b92dd4eeb7a67f29ea4ee43a93d92dc1ee634fecc7a95a6b19f63f6a7f92ec26ddf711d83fc7e98d1fda5dc7f663486e2f6ffb (by decide +kernel)))
    (s 145 (k 7 13 0x233b13f4eec4fd37a9d89fb13b47eab7d3b147e7bb43b87dd06cdf747d8fd1fdb3d63b44ec4ee3fa4fd51fa76d5b3fed27b438f3f11d1bea4ee87226e5341763f70fb84da575c34a690ecbfe4b4ffdff759d28ed8ec9ff2fd88c51f56ec8767b743b9fdc4eea7b57d9eed4ee3fb13a7f79bf28dc1767b53e8aecf689db67663743b87da9ec3faaffa2ed7e57fc7e89dbfe92ec4f6db497e27b5fba7cffacb75fd7fd49b57e9bf50f1fee3f74bb86e9b754f2b6e3344fe7f705da1fcc7e1f717b (by decide +kernel))
    (s 137 (s 69 (k 7 10 0x51f557b5fa8f3bee0ba6fd8bdd1fd5f753d33fce764b45e57dc7ecdfa8395fb1ff88ea27c6f6abb97dc9755fb07a43b1fbafdd07663b59b57ea4ee8f661d56d1ff8fed3656fc6692dc97653717ba5dc6767b2af55b667d8bd5ff41e9ffea766bb49eaae83dd376bf20e55d25f56ed175bb74da836add57eb76e2f721b9fdc7f6a732f65f721d8fd2fa3fb53ba1dc874b3b41a134bed2770fb (by decide +kernel))
    (k 8 12 0xadd49f9e767bead91b729d97d09f90ecbe37eab6e2f689ba8ed4768768dd33da8767bf53d9fca1f8cdde6cdfb47d8cd937d57b3ffa5c69d26da4ee43a9d91b4f767ff19b49eab6ccf725b41ea4e8ceab633dc4749f71fd9cfca6a5db77643b4bb8fd3fb8bd9b6ccfaa5f4ed3d95b5174dff0f89ff1fd9fda3753b4f7ef36add46ecf6e836a7b4eea864eeab6e7bb3ff8cdc874dbaabf37cadba9ecfe8cdd0eea7a83883a79957693b92da1f6a7a65d3dd9beccfaa5f8cc83bade8c7d5769dd6efaae41d3fb92ece633ea4f4ff653b8fe9bed4ba9d8c3749da6c7ff92fa36e97717b40dd0f4ffaa1f3cc79d17dc26d43b3fd65d907d4f73fd84faaf6cbb4bb8bdc1edfbb2ff7eec86dfba69f3feabecc3693d87fa4f61f12ed1baaff3fdc26d13695b (by decide +kernel)))
    (k 4 10 0xefd53e977537e95917f21f31fd7ee0bb6bb90ecc7e5f70fb (by decide +kernel)))))
    (s 82 (s 153 (s 81 (k 6 9 0x12fd83fbbe55cc7d63eb8633da4fdff687d89e8b6e3f47f6bb71fd95d15b9dec4752744ee1b683d33f9fe8fea4fe1b6c1d4ed15b29dc5edfba67d90cffb86e9e7d576c1d31d119b313f63feb9d87d9ded0f661b (by decide +kernel))
    (s 86 (k 7 10 0x8bd90f98f50f77fd89dd2f64347f513b19b89dd96d27a6fd29c77f44ea1e49dcbed13b11f49d13b86dd5750ff43d89da9f4f3a6fbb1fcfe31ec5fe2722ec9f761da0fc4f693761dacec4ea4dc86aedd0f583b2fbaadc7ee2b679d9fed4ecfed3fd2750eb1fc7ee5f707d90daaf517b2fd29daafe23affb33daaf6876a1d45fa4ee27725b (by decide +kernel))
    (k 8 12 0x73ecbf4cfe97f55d95753b177cf324ee8bb1fda5faaf65f70db8bdaaf52fe7f8efb0df43d986dcfa93d45c6fd41dd8fcbb717dbcfa6f65ff63b4adc1f53b45f65fb07b7fcd3ba0ec968feceeaedc6760f596ec7721b8fea2f5b3a61b83da0f4dfe63d30dbfed0f72fd55ea2fe77693d25ea4ec2dcae97ec66e0f45ee27693d4ac61d37c87b49ea4f50f713faeece7e834becab661d4aec5ed2fa6da27f45d4ad9bf4c321eccf751b30eb7752b697d43e9be2ada06d0fb61943a93a9766db69dc7f643e83d2eda075cfe6bb4ed9c6dfb6fdd86cfdd8fecd760f687bacdb9f52719fdc3a79b7fe987527a8bb83da1ee97707d9afcd7507b1fa2b725dbeda36e33a87f8cec56e4b276d2bb07d43dd3fe93a5db7edc5f4dff0fd3bfa1ed17b0f92770db97da4f697f1fa276c1b (by decide +kernel))))
    (s 145 (k 7 12 0x9aecae86cc1f8fec4e8afab6e23ae7a273ff63faa99ef6c1f4bebdfe87eadb37dc96e23a93d56fce7e27e7fd89eab6cf7ed9d57fc7e83dd2ee97b39ad728ee4b6a3d88ca3d8ffabe83dc36d2ba7ff3fea1ed5fad3a43a63b44ec4fe1bf11b3ddd7751be9da4bb05b86cc1b9cea3753b496e1fb0db51d986e87a93da1fab6d83b21d88d9eecdf717b86eabe7bc87d4dc7bd36fa76e1b306ce3b53d31ea36cf366dd3cc9b91b206d5b6a7b (by decide +kernel))
    (s 137 (s 139 (k 7 13 0x12bb39f38c7bd88dcef63f46646c9d983e9dd8ce99ed4768dd9dea76e23b3b8e3eddb83dc87543e71927ec78f3a8bb88ea3629c81b56dc96d8faadfa4ec97e97731da8fcc768f739b82dc7f5474ae56d49d98ed26a3dd2755be93d51dc7ee7372fadbb39f92d2b85fb41b88dc36e57b65d9dd2ba93eefd5fd41b92dd275b356f65772fa8b741d56ec669ddc86e5faafadfe81da5ec86e8f749da1d43da5d9ef6c7e49b8fdce6d5baadd9df9c7e77b4385f739b88eb1f633689f9cd2fb53e9bfe974aeea36fdb (by decide +kernel))
    (k 8 12 0x90ecefe87ec1a73b43d9ddbf6e77b07b6cec7eb1e9eedfbf1fd60dc676734368acadb97d98764319765f6bfaa3aa9a576fdf40eab6dfba7bf3ceab6e23a7bf60c79d56dceedfba7bf60cada5f6fdd95fc1e56c97b45dd06ebfb11d7fdab7623b79b7eecafe23aadba0dcbed4f693d50c838dbaa192b186d43afdf37d9bf693a71fbbda9e7efaff69721ea5ea4ed836abd49c53f51dcaecf7afdf60c67d51dc66cf7aa9d63c93b43eaffd8fa67b30db07697a93f3dda2ee0f687d3cf9e750f2874f7a71b37c93b36d9c751be81b49e9e7557687a87a79f90da2ed5b725b (by decide +kernel)))
    (s 149 (k 8 13 0x5b761b307dffb2fd8bf9c7e1f6fdb7fec1761b43ed5b6abd4be9efcbbf2fb83ec3f55b707d7edc86e73b41d5cc89b7ef96f6432b6e0b6bfd3bebf7683f25a77687b82eab7d4faadf87dc1e55dd175573bfdfbb51f87dc5ecc7743ba8ea2762feefb8bec965cd07ba8ecbf62feefb88eb9e92fc1ece36e7d9dec468aeb9ee2f6c1b69dbbf61f44755370fd3bdbf7623eeff3fec1ed5bb0fb45dce761b1ee86eb06e1baadb3dec174cf70fd4efb06ccfa71f56dd2f673f1ff3fd07b3bdab768bb07b46dc37583f51da2cfdb5cdcbf5fbf0d913b51f8adc46e2f6bfda3ec36d2baaff46fce6e0fe77d7ef9c755b6efb9fec867fdc96d276f7d88ebbee23affb77ebfe29dd2f677b51b94ece6b6dc9687ec56e1fb0dba2ec7f557257e4b4e6d57b1ff6cd4bba8ecefd83b11b87d986ddfaabd49f9decff14ee2f6a3b (by decide +kernel))
    (k 6 9 0x88ebf763344692fbfee87b39d94d2f9cfb4ff77fd0ee33b2ffa7ec664dd25b9ddbf6dcfb4bfa5ed1ee2bb2fb49ed2694db06e2f67bd8cce7d73eb6697dc96db3b25f97d17b8cec465cebf7dbb45ee87707b (by decide +kernel))))))
    (s 85 (s 86 (s 145 (k 5 8 0x149d44fa8684fc275ef3fe7fea5fcc7681d40ea86ce7687d49d9bed1ba8dd3cfa7750371fb88ca7b (by decide +kernel))
    (s 153 (k 6 11 0x44e9e695ea07627681d9eda4f4e722e40fbf6d43b13d4efa06c5b759bacecaf5ff713f87ce1b89ec97e27a75d43fa4ee27b17943e939cf206d17681d53dbff69f1bee63725d43ea4fe7bb1fb8aec46d13675d8ff9e6e27b3df92d15943709b (by decide +kernel))
    (k 8 12 0x3cecc763f6d9d50c6fa43a41f50fa06edbb1592768bb63ea063cea0653db67687b07a1ff3bf87ecbed2768bba0d9cf4abe93f3afa3698ea4f5c3671b7fe9e6d27b218dbee1f7fe99f63f693897f31b40dc96e4bb39da5e92eeb3693d7fc31f98dc5ecdfa6fd50dc5f51724ed47b2ff9efa27e23709b77ec4e45fa9e89ec3692d9e75b3b4f917739d8bdc1754f759b37ec4e8fea9ee636efd53d1ff88d09b4be98fdffb11a27675d44c8bd38dc5f4dbebfa27693b2ada8f4dfa89f40c93b43dc7f517aa78ebb09b88dc4f4df71fd50d25d84c93b53ed67e13446e87b69d89d9bee5f74bdabceff40ebded17aa7a1343eea7709d53d11d92dbfece772bb (by decide +kernel))))
    (s 81 (k 7 10 0x111d83d11d46fbfecf325761fa77b4edc475ffb33b97ea775df6ffa576ffd4efbde5fecce19dc47663aa1f7fd99ecc3725b5ce9a75733f75ff739d91ddaf5fbaffb88c53b90ec8e88c61b18dc675ffaffd49dd2ed27afff33fa1e47d33b43ea3e30d23b25dc5ec8bae5d3ad9d761b637d38ec97693661f50d9e74a725f647eff8c371fb24e94e9ae986cf7aef943711b46dc8f4efb078e3735d89d35d91dc4f5cb735d99dce6cc3a8d8efb078d3667d3cdc96d3b709b (by decide +kernel))
    (s 71 (k 8 12 0x91ed0f673a93b95fbbecdba8d9bb287d03f2fd8bc93b49ecafdbbb75f40fc66e47713b9aec4f67b286e7ba93b36fa8762f24e46dbfee13b17a47e81d6efc4fe471a74a7f33b9ddc8f503257dbbe45d7fd17d3deb4e45da06cdb667d30d17d36da36d43733d99eccf4a7717b38e96f5bb68da13693b83dcd74dfaa790f6b9d90d90f64bb35b44ec4fd0f1bee9b66df99ec1fcc3b3ff36ea27e7ba95ba1dc4edbb733d37ea06c7fea7a1b66dd6efccf65729fcc34d6d2ba53d3bdc26d1b711b83ec5f5dfb179171bed13b21a83f17927b25ba5dc4ee23b079a7e41d29f9bfe27725d8bc93b95dbff48bb0d92beffd30e956d13751b89ea2ee676fdb (by decide +kernel))
    (s 126 (k 8 13 0x1d74e7a69b30e917d7369d92ba93d34ea76cdb677d45f9d6d5366fd9cf9ce45fa0e37ea4fceb6a1b20ec163ad39d36da87e67affd97ec4ece770da2fb07a274e6d3b70dd3becc630dc4f65729ed2b681b3bed0f61b226e2ff2fda1d07b92ecbf62f66dd90c8bb87ecbfe5fa8bfa0dc87687f41d97dc5ed1368bda8d07b89dc3f65fb0fa23711d40da77653aa9b37dd1753ba69db6dae618da1f503f6dd22fa1e5fc93b73dc5eceba93f1aec376a76779036ffa4b635d88c81f53dcaee3fa95d87d9dfe1bb21d8fda1f62fe93d88c8bb89da26e1faffa5772bd45fc3fe57b1fb8be9867fdc1ee67671b83ebbf697e81f73fc5edffb539dfb179dfb1f90366fa8772bb4eea07d2bb25d92ea86d2b206ed3783a2767bb (by decide +kernel))
    (k 8 11 0x4dd45ea0636da87e1baddd34d92634e9b6e57ea7f34ec4fd17695b8bebbf4a750fce74aeeb3b23b91ed17e734977476dda3f4f768bf09b89da36e4bb0da67a8da47ac7a97a93f99dc36e1370dd4ec77d46da4f62f68dd89ea37d0325ee27a79d99da4ee4b653b86ea57ceb19f50f50f4f325ed1b661b9dec4692fc97683713f40e9b7da76afd40eb76c93e6da1bb0fb95da2ed2ba97d43cddb1fc8bd4afafee43b3ff8bc8bd2ffd0eda7769da5eabecbfa8bf8bca1b40fa2f5bb237613711b89da3768bec7a13eafd8bdc8ecf7707b (by decide +kernel))))))
    (s 112 (s 67 (k 7 10 0x7fec4e65fa37d4feb9d95fa2e2ee8d640dc3fcdb1a7517f0dd1ac81b87e9dee6769db8be9774c372fd7fd13d6cda36e2fa61f49c9db51dcf7467b25b35c75d37f946e2facbd49d13b95ec7f6136d9d49d13b92dcbf61ff2fd37eb2ed2722fe2770db38dc7f59745e3bec176876cb8df689b53ea4f4dbe65f45da3f4dbee7d4ed9bed036adb (by decide +kernel))
    (s 73 (k 7 10 0x45f543ac7b8bec3ed47b25f7fda77627b0595b713d40ec16d8328e9cdab7687f1fda3d39b84dc7f503aadf77dccf6573fed47a6dd9fed36d1f6a1f3ae9b7d1ba7fd2ddc7f57f681b56dc4ee4b653b36ec4fd43f33d9ee9e7c5f671943ecbb36ea77d8366dd89fc3f54322682dbff4dbb13b5fdab6cdf705d87f9c74e3b47b89da77583705d77fc7fe0bb33a2f6cbd82fc3ee7fb0fa83a75883a7ff37ccbbb7eaffe87747b3dec97cdfb43b8bdc4ed5b68bb (by decide +kernel))
    (k 7 11 0x287ac1f56cadd82ed0ee1f6add89da8753bac1b89e94e56dc3f60beadf87ea8ecc7717b37ecafd43aaf9ef68bdaefd0684d59f89da9f62b47f613709d28d53d53ecfee87713b91da8f543ad9a27717b3ddc17543f2fd3cfc8fcc7ea7b41ea77d8370fd35d2ffa1ec16cc7eadb73dc5754fecbf8cec269efc27597aa7b8adcbed47b3fd89dc27657f3dd99da8f677b3fa3372b95b44eccf715d51fc5ee4b6ffb (by decide +kernel))))
    (s 70 (k 7 11 0xa7dacfae695fabf54f48ecf3a8bd4ada2f53b695d50da5760b287d3b45fd171eee0f67fd20f9b7d17f05f4aca1f82ea5760b206e1faffa7fb45fabd0f8c7f23b3cda9ed97669d45f9c7517f45d30da56e2fb2bf82dc3f4e724e4aec5fe476afb43eccfcdfab9b43e9b761f22ecd369db60d9af50f1af4a765bd95ec8e3fda2f4f34f7e2bf33b20dd67e7bb33f87ed0fcf3aa7f91dcf7667663b82ea4ee636adb (by decide +kernel))
    (k 8 14 0x95e9e755b4cedfbb2bf99c9dd4eebf6e9baefd7edcafe67606cd36afd7efae6e9ba9da67afdb50eaa677ec374e36adb20dccf4cfeb9bacdc8f513afdf54ebf7cd36b9a5776db60e9e7e0b1ff4f34ceca7717b87ed0fe3fb43d87dcaecf3aadd43dc8edffb2bf43ec8ee4b743d54ed17d0f2fe50edb7e0b6fdf5cea867eea76d43b05b60d9576632b6e5767bd91dc5ee53b1fd8bda77597486dcbb31f56fb0755b276d0f677d38ca1f50eb2ecf3733b37d9ff62f1ef513f3dd86cfd95370fd98f95656da7688ecffddff25ba5e8df4cf58ecffb459cb72fdb1fc46d5fb0fa5ff53b8bdcaed2ba7fd83f98ee9ba95d7edc5ee0fac1d9edbbf65fe9590f3f6d53759d40ecc6d0feadb4aea1e34fa76e6768bb (by decide +kernel)))))))
    (s 105 (s 115 (s 131 (k 8 11 0x1b767be7fdadd9f7cffa6fa676b1f2fea2fd53693d54fb2fd53aa5a8faa590bab1b92dc4764b4cee57733d49eaa6d17697b49eb2fd2b4af6471ffe4beb1b4dde1f65f4afd27f2bd82fa96e9ba75a57b21f31ec8ed27713d82fa96e9f1f6cebb3fda2c93f95f98ed1ba71d42c6fb9eec17cfb695b92d9c74f726f69752f4fff23d49dcaeea3729a2f6afb95ec4f6b7e61b49ecbfd5f4a68bdcff68bb2bb89d25f39eac67fe9e6e9f48768373db3edcff4e3e93fb7ea3ed17687da2ec9638f9c767f65fb4eed8764b671f3bec97d0b6ffb52ebf7673a97b3cc61b34e9e767367db3cea5645da3ee676abb (by decide +kernel))
    (s 96 (k 7 10 0x2a7623a7db91fa4fcffb33a57f2bd88dcef5ff725d8afcf7623723b95e90fd4bf25d58dc4ed2f72bd25f9f689fcf7d2be8bd8bebf7d03a87f82c9db95da96e7bb15a2f24ed4f67bd8bfa1fe0b1ef4a752f517713b89eaa6e77b45a9b45e9eec47e2f20f64b66db58dc8f627a8bb89ec4682ecf6e2fafdbabea3e4edcaed4f69fb (by decide +kernel))
    (s 136 (k 7 10 0x143a9fa73b6bb7eec8767b741b90ec9e92dac765f547e2f747d92ece754f73db95fc975ff751d8bdd0ed0baabf95ec5ee6772bd8afc9695ec57e4b236e5fa85d58dc36d1baa7f35f9f7597aa7b35edc6e8be75b47ecafe7fa97997687b9edc8ed1bb33d44fabf65774db93ecce95fc96ebfb39daddcafe83a89b86da2f68be6fd47daaf673e85bbde9563efd06eebaa1db8da87643725b53ea7e4feaaed17aa7f3eeaaed1f787daffcbe65dccee7b713b (by decide +kernel))
    (k 8 12 0x27baafd55d15f95dcf768bf2bf53fa4f61b723b8cebfed4ba67f57ea9e55c7db3eea9fd572375574afd7373db37ea168cdc4ecffb25d49dc97557747d99ca9b8af9e74bba7ff4df9f750b27ed6373bfa1ec66dff745d9efccf527a7da4b6a9a4bb25d43dca653dc56d63b25fa2e9d7d1ba85a7fa7fb43da9ee1b723b92ea1658f9bf52f1f753f733d4ffa2ed53725d97ea0699daaed53a5bfabfca76334df517a9fa8f73dbb7da2f66fb3393f73df9eec9690d2bbafddbf497b4dfbdd9b7ebbb0dd46d2bb9cec9627e9b7d0b73dba2da2f66772fb53dc4ed976a5da3fa974fbe9394faafb42edafe4b2aee2b725d5cec97e336ffb2be9fe97ecaed5ff2fd95fa1653ddaf657b2fb4eed0ed17aaf8cf681d3dda4f633a81b42daaee2f6fdb (by decide +kernel)))))
    (s 82 (s 131 (k 7 12 0x21f547f25f91ebff647f41ba5ebffe67725da3fa26adebffe4767db4ae9b6a5fc5f4f7eabd5cdc9e37da2eb2db6649daaf557a67f55e99fca7725b6cec97d37b25d9cc61b7edc5ed27a9bd8bda3f55768bb50dc8f6cb1c7d8fa7bb97ed1e90fc8e91ed3ecfb67bd49d2ff6ced1e3efa3f553723b92dd4f657f4bd49eaafecb671b31ecafd2ba939576a3ba8ec8e3fe98ee27a81b3ddc5ed5f66dda2c8da4bf2fd95d41f9ac71d9ff957667663f45d25b6edd6f65fb45f91dcff6a7b41a4bb45b97dccee1b711b (by decide +kernel))
    (s 127 (k 7 9 0x26f69344e49ea868cdc4f667e93d92da8ee4bb15f92ec5e50dc5f4fba9da33693b60dccf557a9bf9dfc96e83a89f5fd13b9dea4fe77a53f50dc97e33725d6cd25da4f987d436b9da5e9f651da4ee2f6fdb31e9ee9dfaffd1ba9bb92fc97667eddb90ec87683745d89fccedfb711b (by decide +kernel))
    (s 137 (k 8 11 0x52f5b3a6fb50eafed43b19b63ed7761b4e6e97b25b9cea27d57ed9b86ec5fe5f2af53f2fe8cd25b57da8ecf7aa3f51ea27cafe6fd8cd33b55dccf687f39d8bda27d57ed9b92ea076d36c7d8bfa274fb6a3b57dc975174efca7b3394f22e97ddbf673f2bd3dd47b55eccee2f6a1b7edd2f58f4ae92eafee33b2bd46dd27693b19ba4ecae4fec66e4b6fdb50db06d7fb2fd5fd47d95dd07e4b376e2fb33d46ed17ea3f17b44dafe9ced06adfa275831b6a8dcaee1b745d9ded2768b4bec7fa6ff95dd46e57b47ba4ec5f67372bf53daff68fb79da8fdd6e57741b55ed97e8b4cedfb711b (by decide +kernel))
    (k 7 11 0x92ea8fd83497513446e4bb25d8adc9761b689d55fcbf5634eee23727b6ceabea1e9ef677711b53ec475476a3d45fa7f4f7773b32da87677a9ff57cfdba7dd0f557eaf9fbf37d3dfcee51ed0ee23689b8bdd1f6772be91d23d57fc97d47ec18fba93a8ff2f9fb715b97e99e50eb06d13ad9913b05a47a9fa4b6afb51dc5ee93b15fa4ed66e434975bb72fd90cfdb88dcaed83a9fd60fa2f547725b86fcbf64b456e4bad9b46eb0650dd17647ebfa4bf25d9dea7ea2ecbfd1feabb99dc36e236f7b (by decide +kernel)))))
    (s 79 (s 137 (s 101 (k 8 13 0x57765fea7fb5e92e29ed5697dd57677733b42ecbfd53a8fb60ec976132c6d2b625d84ed66d03aa9babea1f6df687d9fda374db4bed4f657d58fd27cfb653b12ec276b36a9953a8fb50eac630fac74df695b40ec1628faa650ea0646da9ee0bab1d54d91b3ed906d93b6fa13e35d54fac697fccee47a6dd42e94ed174bed4f665b9edcbf613eafd58eccee13146d0bb41f99f9ff6132bee5fb3396367db3ee9f768f741f9eecbfe13635d99daa6d1365bd99fcee53ec8ed4fb3ba6f643d21e9b6c87b25b45ed17cc7a5386f10e45d3df36da9ee5f76dd82d6ba97b41b25ebf76aff6bb92ddbf4974cee8f72bb37eaa7517733f54ea87e4b681d54f9b7d4f719b (by decide +kernel))
    (s 136 (k 8 12 0x293b33d19d25b5fe9a7cc366f963a61f54e9f6e93a53f58e9f7d4774db46c4bb30ea9e84ea9eabdc8f693a7ffb5d94ed13a8794773dd7ed49f47dccf5fbb2fb3eea8ed53a8fb1ddc5f69bb23aafe7dd51dd26ea3aa7a8f4bec9772bb4beccfd13a4bf7bdc8f6d729ed4fa7d87f6fddb4f9d7d1b4bed0be97d84fa27e73b33f7bc63f7bea1ecfb6a3b8ce8c642faa647daaee2faa1f60fd1f6771775df635dafda16d53aabaff65dd46ca1f60f97751b216d53aa790be53b97da9f5531d655c8fb54e9a75831f7553747b42eaa7ddf6a3b45dabf67ba85b3efac7e2fb3dd84da86e7bb09f84eac74976b1d3fd966d1367bb (by decide +kernel))
    (k 7 14 0x51f673ebfd46cc1b99ebf7dfba4baa3e89f51daaed47b4bd45fb06d53725d92ec8ee4baa7d25dcbee57f2fd9efc9658f9eee67b39a7bb19a4b695d7edaaee73b2592bb31d3ec25913733f7edaaf54f683d3ecb1b34ec8e2dfc5f5176b1983749b7eecf7667ef79936fdda8da0692eaa6e4ba618fb2c6ca7a8fd45faa6d8373bb42d977553f3dd38ebfe36dafee5fb09f99d3df34e97767b66db46cc1b42eaafe2ff17d45cbfb7eda86cfbb2bd8bd9ef65f6c9d92dc5f513a6fb3de9f6dfb6afb (by decide +kernel))))
    (s 127 (k 7 13 0x109d9bfc67653f379fbf17b8ce9f7e7ba8d8a7e7d8fbb21b4decfed63b5bd5fda3f59753ed63aa9a9f5aecfbb37b46ed77d37715b3eea5fcfbab1d37c7da8b747b8cdc96d83a7fd88fb063ddc5764bea3b8bdceee13ac1a33b31d84dcbecfbb45f8bd8fd58ea36aefceee93456e93a9bfa7d09b92dc8ed63b25d58f96ed53a9bb3becf76d768fd4ddc97d57733b (by decide +kernel))
    (s 123 (k 7 10 0xbfd50f8ff4bbf27d9dd0db84ca9b86ec37613216e67b0df6cda2f61beb1d42fc26e736bfd82c7dd42cb1b6cecd762b4eed53725b51dc8f657b23a13f2bd53fd26d0b723d46ec56d43733d9aec96e1be8dd92fc56e776c1b86ec9e3eeac7d532fe4dd3dd97dc96d63a8da4be7dd54ec96d1ba7d94f73db91d9774d3f3d953f4dd54fac63edc97d4fb45d97fe16e83b2ff9dc69f54dc36e67711b (by decide +kernel))
    (k 8 13 0xa3ea8fe8fb51a23e7fd60dceee77ac1f45ea8ee67725da3ea2e60da2f667745d8bfb07d63b11b9ddc9ee53afdda6d47b94ed5f667b49ba3dcf765f725d93dc26e4ba7dda6fcce65fa9f5fb76dd9bfe06a4d25ba3da9f52f4bee2b73dd46ca3dadda9ea6eac7ebfb4d9476a3d3fc87ba3da1f51fb21f92dceee7bb09f9eec96eaff2fb88dac765f4cf487e8bd44eb0625d9fed63a7df49da8ee2f72bb65ecbfcfbb4ffcefb2fe93496d97b2ffb5ed3e92dc36e97b25f82dcaf673f3bda2fce660dc5ee2fab1f3fea8ed27aaff4bd25d65fc97547737d58fdaef0f663b93ea3ee23723b (by decide +kernel)))))
    (s 88 (s 131 (k 8 13 0x4dec8fd97e7bd42d23f57da276dba87d5cd35b46da1f547aabb95fd7f5974bfe2772fd93dcf6d5fb2ff95fd476b7b45b91dc36e136afd3dfb2e97fbff67feabb37ed4e55f9cf69bf2fba5dc4768bb4bd84dd5f68bf05a97b3f94732eb6dd1ed276a3dc7fabfd97b45f97daaee576cbda2eaa6c8bb0d9ffa4590f1bed27747da2ec46e73a45f64d5bb3edc8ee4b72fd1eebfed0fa93f60d9f767beabf37ec37d57e87b42dc8f537e87f91ecbe37faaee7fa5fd35eb1fcdf72fb49db2ee6770dd6ec7bda6fa86e1bb39d3dfcaea3da8f6536afba6ec36a3d33a23717b (by decide +kernel))
    (s 96 (k 7 11 0x12bd36ea6fcdba7994771190b1bf597e9bf92f9eee5f75dd3efcbf657e8db91d9ef647acbf95ec46d0f6a3f91ecafe1bb11a77697b77da8f50bb0992f67bf31ecbe51fa0f4ebe7d92f23688da5f50b687b89da6f613b25f49dc97537e87d8bd25f49da1f677497edb67db9aed3f4f3b8df4ddc96d1b6ffb (by decide +kernel))
    (s 81 (k 8 13 0x24f65fb25957709d3eecbed27e77d93c7df35ea36d27b25b55dcaee57acbd86d33b88ed17e4b723ba1e9df4f7f4bb3bea4fd57693d92ea36cbba7dd49ddd762bf11ba6dcaee2f711d91f9ef647e7fb9dea9f4fb1b7c97ac98f366399769b9dfaabb84e9eee5f6f7b77eabe35e9fee57f11d77ec47d1b6858d7e979576a7d65fc5f58f0fee47aa1a8fb2bf88dbbeddfb2bf9dc4bf3fda1ee33b2fd31fc26d13b19a2f67bb89dc47667f178fbb3bd29db1f51be7d8f34a69de95fddf44ee7b6ddda2f9f68cd94f4fb26ee4b6ffb (by decide +kernel))
    (k 8 12 0x97d49cffd49d33b2dd3bfa6ea9f67b687d53fa5e89dcaec93b25f95ea9ecc325f4dfea7d77dc5f54f236d27a7dba6da274dbf3fda2fa9fe476ff8fba6bd46dc4ee7b725d8bca7a1b6abbc8e9d74bb73bfb0ed17e47f3df77daff5374efe473ded5fabf943e97a27727d9ed238c7b13b84de0f55fe8597fa939371fee2f67bb9ee9f637e9f69eec46e1b516e4bf33ab7aabf8aea57cffa7db99d2fd84da4ee5772bd3ffa1f657a6fb4dfcbecdfb25f9dfc976bfe6ff99da9f4dba85f40e9e6d0f695d4dc6fb97daaedef72fd84f9f767be95f35ec4646dcff6234269efc6649dc574bbadda47b3db2ad9e74f3a6db8ae9f7d5375db4ddc96dff73fd8cd2ba4be6fd99da576132bed0bb3fd36fa1ee5fe7ddafd57d97d9ff50ff3fb91da9ee276cbb (by decide +kernel)))))
    (s 85 (s 131 (s 87 (k 7 11 0x117d9eeca695dd77503b2ff92e9f7683e81b91da56eb7723d88e9c7e57e85d38c95f4ed23b37ddbf627b11da8dcf6a7c7db37ee07e8bb3db94d25b84d2fb95ea77627f97b9feca6e2f66bbb9ecbfe2f1bf4fbb29d92dc26c7d9bf64b42697dc2765345ee57729d92ec2637d5bb8bea174df765b51ec46e47693b (by decide +kernel))
    (s 136 (k 7 10 0x8be9ae99ea1ed43a15afbf21d43d35b92e9c7d0f236d53a6bf45ea1ed2fa8dd35da8ecbf72fb3eeaa635fbde4bfa6ea2eccfe1bec9d43d3db97d9bee83b3ff97fcd768774dd92f9a74d7f7bd43da16cd3aa3b99dbfee67aa1d42f9f7593ea9b1fda2f52f28fe13b3390f743b40e987d1b68fb (by decide +kernel))
    (k 8 11 0x8ceccf64b6ffdb5ec26dffb59d86fc8ecc3651d34c7db47da074d73274d7e71d3cd33f40da56cefa5bf7febf6d3b66bd99c97b37dc975134cfe67b4bf91dbffe2fb3ff38e9b7613685d44f8c74f366fb7fdd96d2772bd39fa5fd2ba6d9eff2bf43dd4f667e9392fa7991b663a4bb2fd99dcfecbf719d9fec97e2773dd3efd1764b723b7fd9af657af7b38ed4fd13ac7b97fccecf3b2bd44da6ed73b57f4bed9fd13ac7b99fcbed27757dadfa4e91f9af4c7f13b36ec8697fcaee7bb53fa9ecbee67695b37db2ee4bb09927b31d51fa16adc53d3bfa1e38dccedff717d49fcc7547e47dabcfddb2d9c6e6775bd33ea8fd17afdf38dcced974bee67a7b863a71b9fd97edffaa98c3497e47a77f38e917cd31b6d0ba8db84d9a750322ed1f6a1b (by decide +kernel))))
    (s 127 (k 7 11 0x1f7663b09b89e9f7e47b09b65dd6f627e85d44fc4fe67719da1d29f99d17b7edcbf62fb3bb90ebf768bf17da6dccee43b3fd99dcf6e27719a23647d65d11dadda174d3a6ff65da4ed1fa9792fb3db47ea6ee233dedefacbd35fcbee7f4ff5ef466e27695d65fd6e97ec669ec93ba1dcbf62bf45d8cd9f7597e6bf54ebdeed76f7d2dfbdf4b7e6db47fa6ee476a1d46c53f8aed3ee7fb5da7b677d88fa17e7fa9bf88ebdfcef68fbadd9df69f1c6e67725b (by decide +kernel))
    (s 137 (s 140 (k 5 7 0x4ee9afe2fe8fa67b3bf88ec9691dcfed13b83953ab9a2f1aecdbaa1f4eca7b42ec4644fa2fe6772fb (by decide +kernel))
    (s 68 (k 7 11 0x3eece7e5fac9b7bec8f6136c7d97f9bfd934ced9768fd99fb27e67a81b7edcaf65f547d47e6bf65e9f754768bd2bfd6edef506e5fb3df84da3f4bf57fe8ba35d3afa369edcbee67711b3eec2647eccfd033f6d1fb2fd45db7751ff33b65ea1e9efcbfe13711bc1db2f50baf7d51dbbee13a5fd37c57bb7f9bf4c745eb9ecee45dccee5f64bb (by decide +kernel))
    (k 8 11 0x11bb11f46ec4755368fb7bea8ecafaa9d3ec6bb5cee6e53da16d0faa1f97fb1ed0bb0dd47dd7fd43b33d6cdc469dd2fb45dcbf65fb11b91d3fb94ea87643f11ba1ebbfe7f0d6d97aa7d77fa9f67f711b91da3f46bef7f9ddb2f54fed9d91ea8fd436c7d9fccbb22db67667b3bb40ecffd97687b4aeb26e5f641b47ed5f623b25d42da8eafdbbee23b23a7f695d88ea36db3ec9dbef9d65cea36d4fb11f86fe6ee67b0df9dda16cd7ac7f99ea9e9fdb2ee5f62fb38ed37d3b447503236e5fb2fd91dcff54fb2fb65db27543b3df40dbf6ce7b4df3eca9a9bb33d5cfcf6d1b711b18dbf764bb11a1b6cb9dfa8fd65d3fb91dd6f5ef4eee7bb09f92ecfee7fb25f84d41d9fc57badddbe88ea3fd2fa6ffa0ea07d0b6fdb42eb2ed4f72fbb4dd5f50bea39dfecbd9cea769efa16d3ba6ff4bd39fb7dcbec9772bb (by decide +kernel))))
    (s 123 (k 7 15 0xa1d9dd0dd8acd9d53ea16e5f66fb3ceaa691d9bf64bf19a4bb15f9dddaf66b427e3349769bf9dd82d73ad35169edc56e4bad9f42ec27e4b1b6e1b74dd92ec56e1b4eee5faa7d86dc66a9dcaed37b2f953b35b92fb1f65ff25f84dcced97723d63ec8f64bf3db8cd09d92d2bb43ec8e77dcbee57b3ba5fb0df64dd5f65ff23b47da8ee8bb0df3eea6e97d25b92e9f751faa7b54e9f7e4b73db91dcf7517b73bc0eae6addcbfe5fb3df8cdd7f51fb3fb47ed6e97dc96e67711b (by decide +kernel))
    (k 8 11 0x447547b4bb97ec27cef28fea773ba87a7b90b44649ea8ee2f725d92ec36e1ba7da7bb4fa4b715b65fa174fbb05a7bf25b49ec5ed47751d54fa3690ec5f547677b86ec37547f17b44dcbf553b25b53d3db88dc8ee77b45d6cfcbfe2b711a5fb17b97ecbf62b6ddd7ed0990f55f613e87a7b711b42d9df613a6fb4bea1eb7dc574fbf25f97ecf7cdbf09b49db2ee53b23a4bb15b53e9afd0f446d1bb25d43ec46e7b66ddabd3df97dc26d1f725d8bd5ba23b25f9cea2644ec47eb7709b8bc6bb97ec5e91ecbe8aec5ecfb687d45da4ed4772bb (by decide +kernel))))))
    (k 8 12 0x93d7eec4fe0f216e2fb6fa0fef7d29ec8ed2723ec9fb33f65fa2e49c8bd83c7bb97da174ef45753b21630da1764be75b84e9eedff6a3b49ea27657f2f8fba93a47707b92ec2691fc4ed37a6ff40ec1fd27717b57da37657ef7f9eeb2fe5744ee57a93b65ecaf527723b4eea8e8bda9edb3a8590fe939ffacbb47ec37e2f21f67b44ed37a6ff65fbfee4b687d3efcf7e47b3df7bc9bd3efc97dff761b92ed37edbb45a1b671b88dccf663ea3d37eccee83731d99c87d84dbff50f1f6e7b723d9adbff62fa6fb99ec47d37e87b86ea7649dc96e0f6a9b (by decide +kernel)))))))
    (s 101 (s 153 (s 137 (s 91 (k 2 3 0x24f55be8bf (by decide +kernel))
    (s 115 (k 7 10 0x49ea4f6bf4afccba6d94fe9fb3fdc5759324f4bba7d9cbe9fb3fdaa6e57a9f91ba71b4fecf7e83697b2fea7e49fa076b3e7d93fe93adfb59f4ffa4e60dc4751bb15b4fea1e70ea1e8ffa4ee3fb3bb9eda5ed5b675d9efc4767be75f9dc9fb2eecf7e5324ed5368bb (by decide +kernel))
    (k 8 12 0x8bd64fa5fc9fac78976a3d58d3bb63ecaf4fbe6fd45db87cfff6fb9fca3da3ed074df68bf56dc3f55ba6fb45fb26d47ac796373bb43ea2fd93f2fb49dbf764b0cfd17f5fdafeaa6d83a33adf76bb51ed7e72fb0625daa7553a93917719d37fb1ed53b25d46fb06d47669b25ebf643fc9755bee1bb7fce6d47a93d45da1f51757ee13a338972b7593a4bd43dcf6e3f6add9cda5ee5f67dd35fb1fd53a8bb64eb074fff47b56eb97d835beeffb6fa3f74bb97eaa767f68bf54e9bfccbf418ff75fba8eb069efd4755b6c1d9cda5ee7769fba0ea5fd3ff4dd95da5f67f71fd4bfcffd5bb3ff51c9fbaced07623693d3ed9be63dceeea3ac9dbef9d684da7fd0fa53a7f697f83e93e42ecf7e83f09f4fda8ee7fb19a83b07b8fea9e1fc4f8e7681d30ed66e83b11b43ddff48f11f527661d23c73b37db1ee5f6abb (by decide +kernel))))
    (s 123 (k 8 13 0x14fa8bd97fa8ed8fb73d86ea0ed4770dd9ddac6d2ba95d46dae632ecae4dfdaf4f31b7d476b1b39ec3762314fce7207ce7a75b4bd9bf4dfa53f39c81b95ed37e6f1d6d3767dd9becaf61f6978eb6a3b54db3ece7b6bf9ad2bd87da0751326fe23b59f88ea069ded7e87c6fb33da86e83a3ff3ec8391b6c7b46ea2749f66fda9fcaeeb3a7daa7a51b46c77b26e9e644c81b86eb769ee9c63ed9f767be89903643b38ea9e9fe9dea0dcae39da5ece3ad999fa8faaf71fda0da3f59ff2bb51dcd761bf11993adda1b426e83a71da6fddfea74aed2ff2fd27fb1e95c43ba9e93fd8f21769f4aece772fd27fc7f683683b37dc276afe6fd8ffd06e13b53f95d9f6d536abb (by decide +kernel))
    (s 131 (s 81 (k 6 9 0x8feca7647747993b2fb94e9dfe7747e63ec274ef741f97daaed17b3bf91d1ff4beca749f72fb43d9f74ebea9f55d0dd43d83f95fdced17b19f45ec96d17b73ba3d9774ffa75b4ae99fd57731b67dcbf63fe8bd8cdb07677a8bb7eda2f65369fb (by decide +kernel))
    (k 8 14 0xe7a95f55eca76571bfce7693b3ee99e67ec8f4b766fb4ddaa7e57a9b9836add43eac6e47a87f4dd94f52727ec37b21d39c6fb67f9a7683e79f32ed9ee63b1fa8f2e74d333ee5766ff67ec26d2774dd58fc864fdaa6cff67fd35e9bed63e93f87e9dfeaf237643a79ba0daaee5fb2fdb5d9af557f3fb94c9fb63db875934bf64327ecf3b25f3cecaf513741a7b67db9eec26cf3b4dd9dc6ff49cc9b3ee9afd27b1fb97f95764369fb54da8750fa9fb5cdc274f347f64355eea7b2bb9eecae86dcbf52bf1fd33db27623187e7f685d84dc3763fe79ba0daaed2f6b7da9fa1f633f4bf9dea1fe334f6d5bb53f90da1f573ecfd39dab76972e755b4bed277afb32dcd761b4bfce3e87a3ff29ac7b53f90dd06d27b29d54db9feefb478d3a7fb49faa7d9f69fa5768bb (by decide +kernel)))
    (s 135 (k 8 14 0x3774fbb5dd9adb761edd1767353686dc8f61bac1b54d0dd95fcd765325f5274aed9f6fdd73da4f61bf23b4adcaf6bfeabf98eca7dbbb0da576cfb51dd9edcfa93f45ec268fc93f67dab65bca9d63cabb84eaa7d37b3bd49db06d636ddd54eaafd6f4e686db075fb695b98ec8e95ed7fd5772bdaec93d45faae98db3ed4774bb7eed363cfd375574fee63b4df84ecd6dfba79a83783b9aec47683731da6da4f663f4df8fecc7e83783b73d8cf54fa4bb98ecafe57a97a57aa7b9ae8cef076cfb5bc6fd39faa7e23b398f325ee23aa3b95faaeebf74dd73ea2fdfb53762b6c9b47ec46e776a7d3aea9fd5367da234e691dcf6d27ac1f54eaafd53a83927763ba2ed8fd53427557e93b91db87527aadd9ed55ba8ca7da1dd8ee3372fb (by decide +kernel))
    (k 8 11 0x2a7517e8bdacfceee83a87f54d3df9eeaa7ceb567527eadf43da2ee43b35a4b53f6b322fcfbb41b9eda5ee2369fd54c87daefa4f50feadb45dd8755be95a77a8bfacec46a0dcf6e77b21ba7eb0645fcbed2f715b8cea4f67fe9fa3f6a9a3fb41a4b4f753f47fe2b697b91da5f67bf5ddb0fdaf67b735b9eeb3fd9fb6bb9eecf758372fbacdd3f6b3f4fdacfd3f66b6cfba6ed6766bb3db67ddaecffb4ba9f52f547ec1f4fea4e45dd66e8f72bb49e9bf50f6a3d63c87f9efcbee9fb63a4b723ba9ece767b4bee7ba9fda5dd069dd9ff52f1bfcdfb63f97dac74dfaa9b56d25b91dc36d93b41f97faa7e4bb2ff56dadf527aa3f5bd53b4beb264be9e6e5f73db3eea8fd83ecff9efcaee136efb (by decide +kernel))))))
    (s 145 (s 135 (k 8 13 0x97d54f9ff55b693f57ea17e1bead9576b792faaf993f11d60c9bf95eabed636afd95eabfcaf73dd83c6bb41e9be4bd1fb55dc57547aad927735d64dc7f62bf1fd9adc8766b1e755b65bda8fc46e7b6abba0d9f6e0baadf4beaa649fb26d5ba9bd49d0db58dc7f6bbe7df4bec17d5b677d42f9bf4e3f1fd2dfa16d5372bd56ca3f4bc93b86daaed6f426d83aaf957a8192f679d55fac663dc374e3ec7d49ecaee1bb3da7f779b95ed3ef57695d4bcc9d73c8db7feabf58f387d5fa7db86ec26cdf6b1b63ea5767f4264bdaaed6f16ed83ab1d54da6f4f3ab19276c7b58eabed57a79d35c93b4bdd8ed1bac9f58c79d84e9f658d9e74c7f2bf70da4ed476a7b (by decide +kernel))
    (s 159 (k 7 12 0x10fa8ddbacb1b8afa4f4f3aa7b8cda4f527aabb55e9f6ddf72fd8afd7768f14f543e8f8fb4f6d5b496d5bb09bb1ea4fcb7a75f4fdaae53dc4ecfbad9d9efab63efc97d5ba7ff4fec7ee1371fd46fa075636a7b89dabed57b15f55ec3626eaafe2b725ba0ec47cfbf15d86ca7b73da4f55314fdb3a7db92fa276a3b2bb86ed468acadb84d9d7593e938f3a81a13a5bb55da9ee27697b (by decide +kernel))
    (s 165 (k 7 9 0x14f527b13fa0d9f7e5fa93db1daaf5df693d49ea7f55b71fb89dc96dffa93d3fc87b4fc79d55dcbf55bb6bf89da7f4f33bee4b67fd3ecadf4ffcaf63fe79f83dcd75ff709b51db1f53f47fc672df4f74bf547eabb3cda576bb497e0be7df77dca753fa7da4b747f56ec97d8f49767be6fd3ecadb4fdc7ee276afb (by decide +kernel))
    (s 171 (k 8 12 0x14fa93927b47b84eaafcb7a7ff53f9f64fdab7e3f69fd9ced16b1dcbed1bb1ff3eec9643ec26d3f719d92fa4edff681d90e90fe0ba5bb3fdc7e89ea7fd2f71fd55dc4f4dfe81d58fc97dff71f927707bb1eac7e432a753fa9fd3bd9f6c8770dd4afd1751b6add46d63d3eda7ecc7715d53eab7613759b55ec9750ba7fa1369fb54db2755710f53f67db89dabed5bb15f3fed4765fe93b3eea7fd5bf1fb84dc7f6d7f25b8fecbf63f3274db687b53dcd764b50768b61658ed17e6b546e13707b8fec57d3fb41f56fc57e6b426e53b458fbaadf8adc96dff6a3b (by decide +kernel))
    (k 7 11 0x8fedafe23f6bd4fd9f7d3fa43f31ed1ee4b2c76d7b21d94da7ecfb707b4fe9f753ff47ba3ed17e8fb39a8fb45b3edc96d1ba6fd95fac6d4f713b49ec9761365eb5c7dd90fa8e94da7ee73b25f84cb1ba0ec37673496ddf72fd49fc97e33467643735d97d25f84dbfee3fb39f97d0d957b45fa0dc7f5274e7e4b72fd43ea268fdc26e276c7b (by decide +kernel))))))
    (s 137 (s 132 (k 8 13 0x4fecc695cafd94dc97657446e57af7f57fa8f58f2b7d8fac9d88c87dabf92ed4773db8fdb1f52fa6df9efd1663ea4ee6373dd92dcfeea76abfa5eca766f729d3fea7feaff1fbafda576a76b7b31ec7fe7bb1ff4ffaaeacda1f59366dd3eec17d3f697f47ea7e9bdab74c74ae55da4ecc7b37d4ffdeece7127d57aa3b57d9bf4fbe6fd43dac7ec7a93d88d7bf9ef9bf50f22e56dcded2f27ecdfa938e7f57f56ecf7513763b55db1ee83a8bdaffa4f52f687d64d45f63c33b9edaaf527ac992f751b9fdab760bf45d94dd8f54faa7d9fdb26d2baabf95eaafe0b326d27783d5bdcf6e1f72fb (by decide +kernel))
    (s 146 (s 140 (k 8 13 0xa1d40e92e37daafd27aa1f54c9fb40ed27d47aa1b54cafd54d3ffcad9a6ebba8ddabdc8663fa7f53faa3ba3fd2ed2fb47f63ed1f693e97b9edcfedc375dd36fbf69fe89633c93a936afd63c6ff45d97f49ee2ee7b75dd36fadf68fefdb7be8ce49c67a93747d4bd97fb5ee2ee7b653b3aeaae54fd2f67be6790b697d4becf6d1b66bba1ea1636fa175fb6f7d37da2e47dae6d57a97d37da2e55e896d47a67b4fecfe49da7f5572a6cd7f47d40d6ff7bed7ecafea9d40fcf7eeb685d4bd3dfaeed1e46d986d3fa97a8faafb7bc6fb54ea7fd176a1b9eecefe8f31f4df6b7d45da3eef3a75a7bef7dbcfd36cdbefda93b3fd49ed1eef36b7da1da36d4f745b (by decide +kernel))
    (s 86 (k 8 12 0x10baa993fe9792727f52725e37da2e50e9e6b6da4f68fe97fa5ea8edc36e7d40eb9f4f36a994f753d3fce79176afd64ea5fd4f6b7d45daaf5cb67fd63c8db26daa750bec7d57cf78df679d54c8bb35daaf5935bfd1ba67b3cf96f6d7e9ff55ebfe5bc67b51ea4ed436c7d40db9754727fd53653b98dd7767338767b74dd90eb86e876f7d94d55f9ec4fd82d81b70c29ba0ed777036e1a3faabfaefd3651eb86e8765dd46d15d45fd36e8fb4bf9fd41b46ecefe8f4e6e97b3bf9fc8bda6dd2f6836f7d9dfd1e9cdebed1bb3bfa3ea2fe9b747d9cde46edb659b7beda7e97f39a9bb15b25ea3640fac6c0dcff697386e9367db (by decide +kernel))
    (s 149 (k 5 8 0x2bfaa7f54c9fd53eaaed2f697da2fcbfd3fb47ba5ca3b55ed5f543a4390369fb57dbff557ef7b (by decide +kernel))
    (s 158 (s 41 (k 8 13 0xa9d70d91953a8da73b69927aa9b1777dda9ed2eef3745b46eb86c836b1d70ea36e936abd54faa752719e42da365cd9afd1bae191ba8ddbcdd16e8bae1a936a7b2ded17cffaf797365bd45c33b40cabd19ea7ec4b74bd55cc7f4bca3927693d2de8ce3aea06d3f6a9b5bed2f4db68daa7e8b96faffa7f667b50da2f6e3f69a8fb41b57ea37e9bac98cf0ce5cdac646ec176bb2e6d63676e936b1d54cb1da4da5f60b25f4cf633973779b58eaa657ea37d63526e5fb45f97ec56ebfb79fa5d8ce33cb9b23dd4f6c7f79fb8cb1d70d907d1bab19c3526f2367db (by decide +kernel))
    (s 131 (k 8 10 0x163b45fc8c8dd70cffdc5d53dbefd2ebcdd16c8366bf55e99fd27af795f1bed171bf55fa7bb7fd45f70c5fb50ddc76d3517d47ae1b70ed1670ed161dda4f55311ef1768bd4be9bfd170eecdfa8b88f76bd19cafd37fa2e1dd9bf51711ef176b9b37ea2e49eaa6c5da86d2b6abd54fabf51beb1957aa9b20dda751750649e8f7e97b41b45d79bb8ecbf6d374189fa57a8322ebcddc76834bf6d3769d45d41b17693d2bd4bda0da2ebcd8a6c77769d3dea2ee835c765fb69ba0d97b51e95ea5ed06d3fa8bbbcd91ed7367db (by decide +kernel))
    (k 8 13 0x4aeaa7563a1991f68bd4add16ef3eafda3ed2e9fce1b37ea2e4afa5754f096ebfb3bf9fc67b45e957d27745ba4d9bf5171bf51702ed47ac18cf1be45c47b37ebf636c85d37cfd8db5e6d1f63fd37f9bf50b3f6cdb2175171be23d9aed7376bd54ea06d432374d7e9594365eea7b39fc8da9f69728fd57aa796328663da9f54fa97b45d3fb70dd4f52bf7d9ffa67d54ca7bafdd7f6c7af7ad778bba3ece6ebfb63a775a6e73b6990ff21b2ff5fdb5d63d97fda6e7362ed43747da9d87fa3ed2eea7b43fbedde6e8b6abd47fa17ee3b6bf33c8ff50d9775ff25f6876fdd33da56d8fa95d57d9becdba8d9176b9babed2e82d3fda9dca749ff4bda9dd16d03ac1963386ea7b63fbcfa2f6e373fdb8fac670de46cfb641b (by decide +kernel))))
    (k 5 8 0xb7d54ea5e51c7dd3fcb792f2bee8f763d9ded5ed5fb39b94dabf557ef7b (by decide +kernel))))))
    (s 160 (s 69 (k 7 11 0x27faa9d56d0fb9dfa4fdb3b3ff87d2fb56ecff68f693f70da4f55bf2fda5d3df49faa6e1fee7b9dedae97fe0f4ebb29953721d3edd1fe5fac7bb1da4f527ac7b57d47f8fd4bb4bec7fe63b07a234e6a3db1f65f73fb4fda274f32b7d1bb05f82ed66d5f6b7b (by decide +kernel))
    (k 8 12 0x3df55b2af58f71fd95ebded57e97ba6ecf7e57e79a1fe97d64da5763f4f752f31e3cdc375bb3ded5769f953707d31fadfe57af7f8fc9595772fdb5eca746358ed0ba7bf19d4bba3d96f557b47ad74e6a5dc7ed3f6afb42ec3e97fcc698ebf6d0ba8db9efce761be93d7eda57cebac9f4fca9b37e8f637ed16d0b236e57671d42f90686e9c7dc3757db6d55a7bf0ff9fd31b56da9ed0fa93a7baa7b56ce7a43b21d7edb26ce7af7d40da075efb07f4adabee3fa8fd7bdc1f657256d47707d3ceab6e3fa93b07226d8f783d35fcff6573dee3f2a6d57737da5ca3f63d21d8ae90fd2f73fb97ecbf487e6bfc1d9fe82eab6a5ecf6e3f685db1fd2ea3dabed3f67db (by decide +kernel)))
    (s 83 (s 174 (k 7 12 0x4a762b4bfe1bae1f7eea3762b67db55ea3640fbf6a9ecbe86dcc6d5b715d82cc1d36faa646c69bace8de4fc41fa4c7db56ea37e93b0db57eb0682dcbeecbb65da3dc86e73a8df56d29b4feaa7e53b73d97fce6d1b68bd46f9e7cdfa8d9036adb98dcf6ea7b1598fb3db46f9a769b6c1903a8dd3cc81d3cd3db98dab6e6fb319fb719b (by decide +kernel))
    (k 8 13 0x129d8aece69cec5697d9f76abee5f58e9f7e2b729b51ec3769b236e1ff05d64fb8657ea06d03b05d46d9e6e73731b56dcdf4c7eaf9ffa9f95751f68bf29ba3ecc6d2fb63f9bd2fb63dbde9edd0f55fb43a636a9db1fc57e5f745d1efd5fd6fb0fb9bdc66d5fb2fd8afc5752faab9ff536ea36abd58d29b87dbde95dca75fb43769bac1a2b6e1983b0dfa2dc1760bb118cb67dba6ea57553a818db6a1d46da16d43afdb98dc475fb597e43745d60fa3694dcf6e5faaf957b29f49eb2655cffa9b64fd82d2fb87dbff557a4ff97de1f6db51ee7f6f7a57737da2d4dd98dcf7d0ba81a63a85f50dcf7d1b6fda33779b (by decide +kernel)))
    (k 6 11 0x28f677b2f95b693d87fc3f5536e7bc1ea8f65f737d9be997ec776fd9ddae7527e6fa0ba93fbddc57e5f6c7bb8ec86a6ecdee5339e2eea368feb1ed5f4eee9774bd9cd31d9dda5f58ff2fb9fda7ed1bb5995feb7b (by decide +kernel))))))
    (s 161 (s 135 (k 8 13 0xfdd55fb876632b6d07a938d3eb9927b63f9efcc6d536c1d73fb3e82ec875934f6ef7ea3a7771ff49eaafd83a93d4bdab6ce7aa9b49ec7e55fcd760b33ed4772bb8fea6f5ff697d8ffaaee9f67db2bea8fcdfac9b97d19d2eea4fd03486d27b15b54fcaf6632a7e836cfb46eb963ceb97d5b6b7b45dbff4f3e9bf55fb9f563ec1b3ceb9fd6333e54dcc7553ae7b5bc7fb46e9274f3e81b3ceb97d2b2ded1773dd95faa7d632a756339ed2ba8b953e95d4bdb3edb3ab7b9ee9e7537ec7b37ecafd2be97b55d9cee8bb318ebec9d9afa36e63ac9a33b31f31fa36d633fed47705d95fa8f66374df98ecbee43b318c7aa3f73cffa6b6a3d98fcbeebb767d51fac682d45d98d2fbb5dab76a3b3dac7f55db6dcaee63506d276a7b5bec4752fb35b9efaa767beffb95da4f5631cf52feabb9efcafe5f709b (by decide +kernel))
    (k 8 12 0x48754ff25a23f15dabecf7eb3f15fa0dda76c7f3b8fbe41f88ec5656dc96ebbaa3d82fa876bb496d5b697d51cb7a5f4f6e13711d84c93f4bfc2762bacff55d4bb51dcaeddf75dd92d25d8cda6f507f09d44fa4ed0f6abf92ea37d4f47f613e83d55d3df92da4ed636abd8ffc57e2bb57f92da9e9eedee55fc7fe4bac9d9ee9d755b6abb8fdd5eddfb3df8ffd2ee136a3b7fda9f54faa3b53e9eee5feffa4bb15da2fb1e63ec27507ea3b43dcbeebbadd8ebe8790721f6134df64b6a3b7fdac6d53aa3a4bf5dd4bca391728f64b457cfb72fb51ecaed9f6f7b (by decide +kernel)))
    (s 149 (s 81 (k 8 14 0x8fea4fe97f21d88cefb86eb3fdef72fd67c93f87da7f60b47e77ec46d27aa9d82ccfb67eab7677711f9ad11d7fd93b3bec1752f763b55dc3ecfb68fd58c97d82d57d86f9a75934d646dcc6d93a93af36a9d42c93927b058fb671d42d31f46dd06d9f6c9d7bddaf51bacff64d31b9eeab6e1feffb53da4f6e74bfeebb1fbabfd2e9efaaf6234f7e2b2b6cf3aabd98d1fba5fca76bff1fda9dd5ee0f6b1d97ec37e23b55d9adcf6d4fb1fd25f9a654da4ed6333ee23b35f97d3dd97fcf766b70db49eab6e23b3dd9ad9f6d5770fb64eac762b2c761b6cfb54ecf74dbead993715d3efc369adaaedef6abda2d35ac3b4bfaaed4688fcbe87dcf6dff709b33eb3eabfd5f66ba93da3de06e97747d8afab76ebf3df49fc26eaff35da5dbbedff2374fb307d5325e47e9f667fc275ff737f58dc275ff2aedef725b (by decide +kernel))
    (k 8 13 0x29f55f3267bf9efd2faa9d31fc3fd4f6e7b87ebfed4fb0ffadecbfe13e57f8fd35d50c498d3b25b37fcf7543effb7bdaa6e3fb41d92d0fa5f6afb9cec3f54f61fd53d09a3f697b55dbbf54fb09d54fabe55fd8ed173ded57b1fd77dabfd0faa7f90cffd53fac6e83a97d53dc376136abb7bd9ceea76a9d67eaa7ddf707a43a9ff55e9e6d57a87b83fc976c7b15b97ec26ddf697b56e9774ebae7f67ca9b45db0752bacfd3cdaa6d13aa9f39dcc752f697d3edd4759333e56c8bbb1daa7557a97f82daa75ff68bd82ea5ee5f709b82ecf765ff09b97ea2eb5dbff64322f65f6ffd33fcbf517695b60eac6ec7695d60d63f67f9b75cfea9f39d9cf60b25ee0bae7f98e8dfcc7e6799f68bbc1da9ee1f693b (by decide +kernel)))
    (k 8 12 0xefd4bfaa75ffaabb63db275ff2bf4cfaa9b87da0ee97b1ffa9da5f60faa3b88fc1f61ff29b56ecf690da5f58f41f62354eea7acf93f28ee3f70fd77fc7f63faf7d90ddeeea774fb3eda8f59fe65f9cedb7d27f0ff90d977553ead99faa3b56e9e7553693f67eb2651d996e0fa93f3ddc7ed9faa3f7bfb9f65f47ee2b70dd67fa8fea7b1fb5ceb275536e1d56da4fd9faa9d98eb8656da4eec770fb67ea4f697f3faa7f1fb87eca6e0f741b67ebdfea7f4fb45dac760fe67d37fbfed8ff3dd4dcabf9eec4697dbdfe33ac7f7fda0eec7f4bd73cabd63fdef557eafb8fecbe63fa4ee0f66fd58fbfeea7711d67d1fd55dd076af517cfba39dc4dce6d9fa93d64c79ba3eb267edd2ee0f6abd41c83d3edc676c7a8395bac1a6f715babdaaf563b45b41eab7557715b7bdbfed47725b (by decide +kernel)))))))
    (s 137 (s 85 (s 115 (k 7 10 0x153ab7927aadf4ef9f7d4f43ed27a5bd90c9db54c9dd49ea1697dd2f527b2fb4ecb7b49ec1ee1f68dd9efc9755b73dd54dc1f56f4f7e4b276e1fa9f95be81d42fa3edcb733b45da9f527a8bb83d11d8ffbbf527f1fa4b727b45ec47e73a8b91f711d3cc8bf56dc56c3ea2fd3b496e67697b88ec4756fa8592768bb86ec47e2f67dd39f9afd0ba73f49da07563f21d42dc9ecd7aa5a57a93badec1ed6f52ee4b6afb (by decide +kernel))
    (s 193 (s 69 (k 8 15 0x193add9bba81d64c85b50eabea6dd0f54ff25d2bfcce64dabf527685f40ea9663dabf6abf39f99d1fb97d9c767ff5bfadecffe4f496d27b5ba83753b49ed07d27b5db9ee99f527e85f95dd7687dc3f45fa67f4fea26e3f733b9ddbf6d0bb4dd93ed06e4b71fda0fc3fe6750ee3fa7bab75ffe4bb3ff93d1ff3dca7d87fafe33fd6ee87753b64ea4e49ea86d27a97f99fc7ee63a9394b366e5f667d63fcbf61fb43b8fda975eff25b8fe8d7d1b4f74cff43f8ff99f52770fba0dcf763f4bfd93b2ff4fda3e99dceed5b71fdbffc9f6b7b3fba1dccf63feadd33d41d3dda3e9fdceee67b43d9ffbbed0bb3dd20f9eed5f6f7d8fcbfb4aeb7647dd7ed03afdf42fd07edfac7b42ec97eb7b41b84d3fb93c8fd99dcbee2371fd92ec7ec5dce7643b1fa876add44c85f97dc3ee6748750fa9590b69db93ed67d273f75bb226d5f6b7b (by decide +kernel))
    (s 153 (k 7 11 0x7be987e57aa7b4febde47ebdfce71f6e132a6e3fb3ba7ff2ba1feffd92fc1e7bda76e1fa89d9cd6393b4bee0fb59fafc89d4ed2fba6ed5f5b31af50be9db97de2ed3bb1fa7773fb7eeb6688d5fa576add38ea1e31c85b4fda5ee43a87a7bea7a43b55d38dc1ed4bb7fa7ba7d9ff73b95b6c7b (by decide +kernel))
    (s 57 (k 7 12 0x93d38fcf750b685d49fbf6d27a8595b695d40ea564bdaa688dc7f553a5792faadfa9fc7ee4f6a9d5fcafb38ec1fd5b3dee23a97f83eafe57d986d53a9dd7bdc4755bb1fb4bda3750b55f64341ed27a819fb6afb3edc96e4baafd3dda4f67bf0ff42da3752f1efd0b446c8bb11dabec7f61f693b4bdcf7623ec7b56dabf56f709b33ec3fdef4bf5df21753f725d7bdc67503ad9a3f2b6e3fafdb87da76dfbaad98f67dd2cf9c63cceff7fcadf8febf6d2f6a7b (by decide +kernel))
    (k 8 13 0x10baaff9eecbfd8f685d56dcf755fe97a2369dd56fc874f724f503a7bf3edbf6d27ab7b7eecaed27abfb57dcaf657a7bb58ea4fe3f47f64f6f790ba938fb6adb4bdc96e1fa67f4efc67633afdb42ea7e56db1ee5fb39f72c93d90ec7eddfad9b92db974f7b25a7ff3db88da5ed4f723d4bfa17eafa97f49dadeabed164bfb1e88dc26e43b1fa7fe89d9cd0fb7bd1fd70cf7abf6add88d23b56ea77e23ad992747e8fec9ee33b07a23a678a7707d9ffcae29f9f6def697bafecffe4faf791ff2bb3dec8f4fbedd91f73db9fec8e83dabee4b725d83fc3f63f25fd5b6a1d8fea5fd5b711abf709b87ebf64efa1758f71fdbbfa3f63f57edff25ed4f65bb (by decide +kernel)))))
    (s 37 (s 153 (s 149 (k 4 6 0x7eeb6764b39769bf17d56dc46ebf725da4fb6688cffb (by decide +kernel))
    (s 86 (k 7 10 0x2bfa4fd4efcbecdbb41d86dbff5cb717b42ebdfe2fa85f88ec26d13a85f3eda8ed13b11f29e9bfd0b697b4fdc7f62fe5fd4ec71f4eea06d4f711d93d5ffa4ec27e5f75fd97cfdb8bea1649d0dba0dcef63ff5fd47d2fb8ada2ee2bb259fff09d40ecf6a8dcbee5fb0da2b4f76a3727a3f6c7b (by decide +kernel))
    (k 8 13 0x25fafddb7d11d51f9f6d3f6ffd7eed07dff546e2f751d7efc5fe23a93d86dd7f65f3f6e836fdd8ada2ee1ba85fa0ec5e9cda8f5bbb41f8ac8bb5bdd0761bf11b4fec5e4efc5f62b22edfb785ba6ec46affc476d7b0f9fbf15b9dda8f4bfe8f8bfa2fbb8ea26e13b41b6ce907d2fa85f17da9ee5f653d4bfa7750fb2ff45dbf6dcba8bf47d967453a7dd4bdcc642db2753b3f770b751a3f709d45d11b51da7edcbb11da8dcbfd47ec7b9eda7f52f23750b1c663dbffe87b458e3a93f42d55b9dea17e234f6e77a85f49cfdba0dc1eebfa9dd97dc5e7bea7652dcef65ff15f4eea9ed17719b (by decide +kernel))))
    (s 123 (k 7 10 0xa9ec27d13b0da836a7d84cadb4febff67b71997f3ff4cf727d9efc6642fb6647da17647ec7d51c8bd29ca390b671d6cdceed5b725b51ec97e13ac7da5fd06ebfb25f9dda16e0f75fdb5c87da8fc86a9dcf7ea7b27bafecf7e4774dd9eed16d2fa7dd51dc3769b166d1b506e77711b (by decide +kernel))
    (s 147 (k 7 14 0x147b2bf97ec97d5bb2ba2f6a1b54eab7547711ba4ec468aedaed17b17d51dcaeedf711da6eab7e7b4bfce7b5fb92dab765728fe2f685d8bfdbecd772bd4efcbf517753d86e9ce97dc96e1fb53f91d8fdadd3df38ceff63cefd39da2e97dc26d47a8fa43b4bd51db1e5fdd0647ecaee2f693b56ec97e8354fd17a9f95bf25fa0fd7ee3f717d8ceab62ddc2758ff2bd4fc9db56ea5ece76e5d4bc41f27eab6d176a7b (by decide +kernel))
    (s 135 (k 7 12 0x4e75fb24f60f76df6cecbfe2b751d38ea3e51d23d9dfa16caf6bfd9ed4998fe79f4ed3bd83fcc75fb685d44cb7b6ced47e5f68bb49dadf63f741babea4fe57b0da5fb3db49fce6d43b2fd9efa4ee0f72fd9eea36e3f4f7517276d6f709b97ec6645ea7642fcaed3bb1996f6a7b (by decide +kernel))
    (k 8 11 0x1e753fa9db30ec3768b71fdc3db969cea76d27b1f8cf725b97ebbf717ba3dc5d2bbadece7f1367dd92e97f71f645b2fe9c6ddf72fb49dadf683a9dd9edab767b62eea7705dc2fcbff17ec9d4ed6bb4fdc7ee1368dd4fcd9d35dc5fe2fa6bab7753d7eec963aee1fc6f717b5ffc5f5ff693b9cec5fdfbe9fd33d25f9ed94f4fb1b7d3f1076dfa67abf68bb56dc5f6b765fd36fa7e56fc8ee3f74bba0e9f7e5fb09b49fab767bb3dd3eeab6cf3725b56ec26e3f6fdd97eab6d4f75bd9eed4ee3ff39d42fb9762f28ed5bb15f45dcbecdfb39d3cdb9656ecbfe2be8bb51ebfe8cd17b9dddbeccfb399dfb5bd77fc5f61be8bd92dc7ee736adb5febbe8fea2ee63b31d92ecf6e3f775b8bec7fea36fdb38ebfe49fc1ee976c7b (by decide +kernel))))))
    (s 180 (s 153 (k 7 13 0x11fd4bea7767f685d38cc7b83fa174e7497d43ae5b92ebdedcba9d94327ee4bb3fb56dc476576ffb92ea4e8fea7edb3a8bb51fb6746be8bf5bdc4768341ed3bb49fa4ea2fd0b711a33671da4d0dd42e9d6e3f7119b355f543741dbfdc3767fe9f8dfa93f6cc8bb64dab6e5f74dd92fc7f64b2b76ffb2fb8ffa2edb3b3fb9eda87623466db3b4dd88dcaeebf725d8cd3fd94ebfee8341ed3fac78dff39da6ea76cfb73dda0fa2ed5b73bb (by decide +kernel))
    (s 132 (k 7 9 0x93ed07d43b29b83eade94fac755bf45a2375fbb2ecffe4bf5bd9ffc3692fab6e23b2bba9dd0760bb25a876adf95d23b63ec3f527a97b87eabed8f1cee1fa93d8fd1192f6c7ac773fd36fd2761f6c791772bd93cc9d9efd5ed93b11a93b1199315eeb7749d9ed57f8fdd0761ff41d93dd0746fa73f86d3dbabda4ed4772fb (by decide +kernel))
    (s 83 (k 7 10 0x4ee9f74b3727d4bfac6e23a8598fe9d903685d8fec7f4db6e192f759d70cd9b70e9f64ed9c6d2fa8b98fa67f6cecbfd17669d4edbf6e1fa9df45cb7b3eea17503685d4bcb1b56dcf6d2faa1d4edab764ba85b50ea76f37719b6cea1761fefdb4efa4f50bf25d7ecd9ba8ec46d2f6d9d56f967c83a67f93ec46d27216d1772bb (by decide +kernel))
    (s 160 (k 8 13 0x42eaa7ccf2a74b32074b7e97b33ea8ed8f24ece3b3d93baadb8fda07647aa9b7bd99f5ef2bf4cff5bf95dcf64eeafecc36add95cafda5db1f60faafbc0e95eeb76add63e9c750b25eea36a9d4bcc78cf72bd4edc1f4e3f07d42dabed2773dd4beab6e3f711d83fbdecdf6a3da9ec1ee2ba85b88ca3d63c95d3ad07f57da7757faafb63c57badd957647a71d39d95642cafb56ea07d3b693b51ea0755b71fb57ea8e47d25f5fec46def67db9dec463eecf6e0f2b65becbf64b4f6d47ac9f38fa0656dc7ee3fb27a93ad9a1ff5bd9fdc7ea9dc7f5c3b39a1f707d9fdceece3aada0fa5fb9cd0fd9fd0db97da4ee4baafd83daff61b446def68bb (by decide +kernel))
    (s 146 (s 69 (k 6 9 0x147b39ad7a9fb82ecafe0f2b6add9ef4d3b81bb6d11d3eda8f56f4f6d4ba85d3edab6e3f707d9ceceee5fb3bd9cdc3695ddbf64f4bfe2b693b9fec47e9beadd40fab76236a5a776f7b (by decide +kernel))
    (s 62 (k 7 11 0x13fac795fb29a5faaff9edcf753f4e6b7d9aed1faaff58d23d5cfcafc672069edcbf4e7f23a2b693b9eeafe57fb1e39eabfd4baaff51dcf642eabf4e3707b56c6bb63ea8ea9cafd63d23b4eea8f50b2bece7693badda8f67b15752fb3fb4ecadb8fdc7f647eadd47ea8e57daa751fea38d373bb51eac7e8bf3fa236f7b (by decide +kernel))
    (k 8 11 0x67d51fabf4cfe87d42ca9b9eed9657ea7eea7b39bb7d9aee5faa9f42e966d5bb23d7fc5bb4bd9c750b31ed0bae5a57aa593b72fd7fc67b51da4ed3baa5d41dbf753b286d63b6d947aa5b56d9a767b71fb4becefe7faadd9ddc46ccfaa3f9dfbfee473ded2baa98d3a9db49ec7e4bda1755b3ff527e67b56eb96d8f685d54f9afce3b3dd95fc5642da4ee3f2bed3fa7bf83f99f50fe8195b74bd9dfa5e47dbdecdf6afd39ecbeccfe8dd57fabf53b1aeedf667d57fcafd5fb07b4eea8fd0bac7b95eafe57d95eeb76afd5cfdb754b2fee3f73fd83ea5f51f6bfd31eb1e33da8ee777239ef661b (by decide +kernel))))
    (k 4 6 0x9eece656ebf69dfc86e0fb29b57ec3fe2bf2fb (by decide +kernel)))))))
    (s 24 (s 153 (k 8 13 0x86ec3769b4f6e3350765732695ea96e73685d9cc71da2dc8769b6ffd72dd376cb4ee9edc1ed3fb2fa57a79f9fca9f95e9ce27c81d42da76e1f693d93ea1767b681b64ca58c3b3d9b3671d4eda2ee83b2b993f07da0fcae52dc875ff6a3b7eda2f65f45e39eb863ec9df98eb1ed03715da1ea9fe636ffb9eecc7d2fb1ff84db26d47a93d86dc5652dab6d47aa5daffd47e83f17da4d65b86dd6f61bf45b8becaea1edffe7f506f0bb2bf34fd7ee9b74ddb2d87a8329f6e3f41a5f745d63fa2e9dda5f5474fe95cd9d53fcae45dd7ee7b711b6eed07e2b45755b64fd45fa76e1bb17fa0ea2ed476b7b (by decide +kernel))
    (s 83 (k 6 9 0x97d47cc7d4ecfdb86ea1767b697f42ea77dfb72bb5bebf68cda2f6231cf503e7d90b6c7f64eac63eea16e7bb43f97d1fb58ec46d2f681d7be96e8fda76d1ba71f52e9e6db36adb (by decide +kernel))
    (s 132 (k 7 14 0x4af5934374e3f1fd86fcf642da4edbbb2b88ba89f35fa1636f9f61beca76a34aee7b236d276c9a73739d46ed76e8baafd46fd17e47671d38ea16d276ddba9ece7e5fa87993216e7b707b8fecf7d0be85d82ec5650dc8ee63a6d9cb43695ed4f663f57ba8db2765ff3dbaaea168fda8fe5fb2fd8fdcbf67b47e44fcc6d2f693b56d9b7653a8db49fc37513f1fb46eabed6f6ddd95fd1651ee2f6afea3fafda8f547b57fa9dcaed93b53993aa3fb7ca3d8fdd7eeaff85dbad57fa0dcbee7b711b (by decide +kernel))
    (s 160 (k 8 13 0x16f5bbe71f42cddd47ec36e236afd63cafd47c6bbadfcaf55ff27a5faaff31da274e3f07d44c85b63da4edfb6afd5bd96f5b34867ed5bd46ec1ece3f07d42dab663dcaf52756e86ed2ed27b27b51dc5ed13b3b90bea9d44fabee7fb11b82ec5656fa8f50b437e7372fa7fb11b8fda8f53bf07d46dd4770321761b63df8fed2fd6fb11f9fdb76d13675d44fcc75c31c6d032b6d27707d46ec46def68bb57ea167eecf688da7758f2be88ea8eeb766bf94ec168ac69a7bb07f7ec79b88e97fd17e87d7ef9e6d1f2b634ea16d136add4efa06d27739d88cf7b82ed5f623f3db51fc1762b2b6e3f67db (by decide +kernel))
    (k 7 13 0x11fd7efd4fe7bb3994bb0dd87fdaee7fafdfa9dcc6e7bb3ba43739d94ddb6e5fb3bd97d1fb56d1fd5bdc56e23b5bf2bfcc7673e6bb88ece75476ada3f743d47c81d45cb7b93ee5fdfbb85b51dce751f2de82ea8ed7f721d94d07b8fece7e632b6e0fa79d56dc1f56f52f51f6afb56ec7fd6faad92768bb52eb1fe73b4bb46eafe56d27b51d88ee3fb43a23a8bf47da2f56f71fd35ca3b51ec7fd7f6a3d45cadb27ddb6e23aad9fb52f5476ffba8eca69cfa8fe53b39f51fd2eea3b39fa8ec4646dc9ee57717b (by decide +kernel))))))
    (s 149 (k 6 10 0x213b41d7efcbfd27b51fadd17badeaa752775bd49d09babdabed53a7df45cafd84dd6fdfbad9f53dc3ee83aa7d88ea9fea3749d53d5bba9dd47673f17b93dab75ffb2395fa8fb92d9af55fe7dd9ddc1edef6d9d93ec46ebff25d6cd119ff733b (by decide +kernel))
    (s 140 (k 6 11 0x97ed5fd27ef7a4bf27d8bdd4f52fea1d4eda9ee2fa9dd53fc5645dccee4fb3dd7bdb1f5ffec7d45d15b49dcbf62f457517733bc5dc9f5ef45e99cadd4eca7bcddc5f6afa93b99d3bb (by decide +kernel))
    (s 131 (k 6 10 0x8be9be84ca5d3afa0642d79b46ea7629f9be2cda4f483e8bd84d3df2cdab6d03a7bf42d41d3dd53f82c41b42ed6f647f57f57da8f527ef7a4bb33b9ddab7623659b3eda17527ef7a672e6d27b33a133fe45ebdfcf76a1b (by decide +kernel))
    (k 8 13 0x49ea7764fa83b8fdd4fdefa9fb8fec9e8bdabf4df75dd4ed09b39ec9e7efc4654ea8ecfb71fd36ea86cd3afdf5bc9db45dbff53b3267fe99ee735bf5efb33abf6f7d3ddc46cd3a7d93be69d50dc174fbe859736fdb46ea2f53b6b7bb2ebf7dfba75b90ea87d17a8fb50ea9ecdb6a7d45e96ed17a87b46da17547a8f91b6a98fb641b5ced97dfbefdd3adc2754f276e5fb09d3dc6bf29da2e53c8db91ea4e33d39947eafd4ffce67ed8f7553446cfb62fb34e9a7543f25f84c6db34ec264eda7755faa9b3edafee7b70fd93eb8663ec9e3edcf6e5fb3bd87ecbed1775db90ece69cec9ee2f72fd45f9f76afe79b63fb675b3aa7b8fd0fb88eb66a9edae45fa4ee3f49ee8373dd50d0ff63d2ff88d09b45ec47e7bf3dd16dcbf61bee1b46ec26eaba81d45fb1e9ed9f6e676adb (by decide +kernel))))))))))
    (s 69 (s 91 (k 7 10 0x49ec5e49ea0e9bd27b9bec5fe2fb37f31dcdf527733b82ea0e4fea4fd7f727f8fecdfe6772fd46eafe49fabe13da5757324fd0b5dee1f76bb97ea0e3fea4fd7ff27b8fecbe31ed7ed074ceea7b49a3f24fcc7a85b49eabee1f75bb3fec5fd0f45f513f19a3f216cf7aeff5fc37f8beafe27daff71fe89d8fd9fedb3759d3fec5ed5f68dd70d1fd87d05b46eb8657ec16d0f51ee1fa87aa76afd8fc95d5fdc5ed2774bb (by decide +kernel))
    (s 79 (s 157 (k 7 11 0x5bf68f1a7cd3aaf94b74bd49ddbf6db52e8bdd2f63faf7ba0dbdf58fb11d8fdd7eccdd7765fa6bb56d41b99dab767ba0fb8ffc5ea5fc476dff25d7bdd7eedfb5ff99fabf63f45ea5d91ed13b1ffa5fa0ee5fa65f44fb1fe57b259ef6bfbb5dd1762b24fe2fb6fb49e9ffdfbf4bb7bd37b (by decide +kernel))
    (k 8 12 0x253b39f92d39d92caf8f765bd3afc16a0eb87e0b596e0bb1fb49dc9f5efb1fdaede16eb76fdd92d09d92cafb99ec46e57737d5fcbfda6dbdf66757edfbb258b7f379fba5bd5fd11bafdc47667e7fd92dd36ceb671d46fb07d5ff3dd92d1fb94ddcf57f24fdc376bb44eafea3ed2f61b721d99d399fb6add92d96ee73b6bf9bf98f55ba4bb99d96751b49ee6fabfd93dcaf61bf33b34dc46d93b77d54da16edba8dd2dc63b3dcafb2fedbf58f3f764f647ba4ece7e4b5bfedfa5bf8fdd2ee97b2ba73b05b57eb2632cfdb9bd9d753b31e93fafed27717b93eaffd27f7bda0d15a6747ee7bb7bfbded06e83b5f9074cee2fb27b88db2766fe8395f72fb (by decide +kernel)))
    (k 8 13 0x12fd2ec7bf3fecbe95ecbea3da1ee7bb73f77f9774fb5bf64f17eecbb278ff6bfb92edcf5df67dd1bec8764f65fb93e9fed7f717b92ec1e8bd4bf5ffc576efe57a1f73bb49db6755f4dfcb747f48faafd2ddd2ee5f1eecbfaadf8ffc5755bed9b43dbbf58feb9d32fc7ee4bb47f46ec97e2f717d23cafba3e99762f689d23dc7ee976add2fedcee8fb17913a31f82fc1f677717a976afb2dd99f4bf227d13aadb8ffccf67745e8fc7fb34ec674f365bd44dabee6f65fda0ee3ee0ba65a2b18f683657b43d3bd21d2fb87da4ed4b6add2dcbf91fb33b3dd47d97ca79fbb2fa1fe67ba6eccea3f98edfbb25a3feafa8ff09d97dc16d53b1ff56ea269bfd2f4b76afba5ec9e5fdc5ed2774bd8bfcf755b4eee5f2b755bb33b9dfc3ed0f6c9b (by decide +kernel))))
    (s 61 (s 83 (k 7 12 0x183ae595f3de93eadf65f49e93e9b6d63f3db2deac7cdb2b6ddf6add36c95a4ff17b4aec47563ec991b663b97ea37cc7e5bd77dac75dfe93d58fbbfe7b665b31ec8fd5b75bb2cecbfe5fb23b7fc8df7fea4ee8fb23aafe93a4fb11b23ea86ddfa93f7bea37d43723d46fabecb3711d31dac6d27b09f57cff99372bb (by decide +kernel))
    (k 8 15 0x8dd4bd2fd5bd05b70c97d35fa5f687106defa97fb7fcaed3ba63907a9fb8cda8757f76bb31e99ed7fab7f2cfc9fd1bb25d50f9b7d27aa18ff256d6f693d6ce9ffd2b6a5ba5da2765730753b1b6d13a6990b2be4fdd2fd3ba6df88eabe4fdc9ecc3717b44ebbf6976b7f4afa3765f2deabfbde31dc3753b52f50756753bb05b94d47baced5fe5351e49c83daddcbee7b70dd60fa2642c9da57693d4bf99656da7ed93b11d41ea16d432c6d0bab7b36fc7f65f2deabfbde31da174bba89b17ea76d3f661b34ea4e50eaffcff6b7f3ae99664d916e1368dd4beafe49dc7f51bebfd60e92ed2b705da5ec7e92d9b6d4b669d24eaffcc3a65b44db97507e69f84ea7649dabe5cda7edefa83d30fa1657ddafccf497cb7a6dd93dc26d6367db (by decide +kernel)))
    (s 149 (s 79 (k 7 13 0x147d97c7f91bb2ff31da1656ea4fe93663d3fcafb92ecf688dd27647f25a7352764bf3da2365bba3e9cf65f6a9d42dc1762f177d83a8db42d49b92ecf688d92ecb7af7d91da5e31ec8eaffa1752725fe8fb23babfcbee13693d35e91ee474ef4e3a93b86ecee32d96ee2f653b99e9a7667ec1bafecf7e13711f23e9ae31e9c7d1316ed5f661b58e98f48f68d927b11a77196d2f3ff667e5dd38ea4ee6fa71927f49b92ecf688dc26d73a93f4ed9a75ef64bb84e9a636ea7649da7748f2becd767db (by decide +kernel))
    (s 67 (k 7 11 0xa4ec4691fc27e2f1674e31e75c3286e13aa58cb645b58e98f527ea5b3edcbf54ff338b3a5dd3aca9b52e916d4ba63d23fac6cfb70fd36fb27d4f693b30ed275c372fd88ca7f3ec639532c6d0b663d8bea9e31e99edc36a1b25da9f6774ef667b17babecee87dccf61faa7f91dceeafda3ee93b39da4fc4658dbbee4bb49f9dd119ff65bb (by decide +kernel))
    (k 8 14 0x10ba5bdaffa3fddf4cee7bb25a4ba8d993725d6ec5794b733d92d25d2bdac6dff70dd7febbe29d96f4e7257d83a4bf4afa3eddfb25d4afafee8ff25d7fdc9762f64bf3fd9f6e13b17d2cdce764b256d4f6fdd86c7fda5d96f4cfe43d8bd94ecffafdd2df9ff4db717d2dfb076ef663b21da575bb67db52dabf54ba79f33da3f4b3aafb3edc97d5fb23f87ecdf55f72fb84dc3f4fbb2fb46e9f74b36afb53dabf4ff1f751b19635d9074fb16ee2f6b1b46ecbe93eafed5f45fe1fa75a2f1b753b416e13679d47d2ff82ecbfe1f68dd57da9ed93693b (by decide +kernel))))
    (s 157 (k 8 13 0x163a638b7b0dd8cd3d963ec7b43da77623b41d9efd66ea369fb5fecbfdff3ff5ffb19bb3dc8f4b75374b72e753b719b36e9a635d69d2ddcf6d07abfb4fda1f4c71af69754eccf6bfdabed7fe972776336bf93f687d33d986e4b6c7d87d33da8db0766f693f63ea3e2df9e755fa5bb6ed1f8c7f07d92c5bf57e9aed8f693b54eb67cc7ac7aa3e93b54eb1e30ea3fcc765bb43da96d4ba87f31fb1e2deab7e0f297e4b6b1b42e9c638eb96d4ba9db9bca5d32f9c75ff69dd7bd41ba8dac75272a74d36af8d769fb3edbf75634674fb693fa8f997513aad90ff51b9cfc7ed3fb21d56fc8750fb51f32fce6ee765bbb7d9f7527eadd8ffafe49fa96e3fac9ba8edbf63f69fba3ec8764b5beedbb0df7ed39f56ec96e3f65bb4febf75ff66bba5ddbf4b7a45d49d99ee9bb6fa1bb1fbccdbf75ff755d44eab686dd06e67717b (by decide +kernel))
    (k 8 12 0x99edcfe472bf64faafa2f6a5d63f8ffd5f11ed93ac9d53da974fb70fb57ec3f55f2c6c6f427d5fa7db58e997e1faadb53dc8ed2768dd58d5fd8bcafb5ceac634d23d49da275072becfb69fb83eac697ed7e99fc9f66745ecc3685d32fa9ed6f6b1d2bcadd5fd17d91d39b99ec7e8fec8eca7705d9bec5ed1ba73b8ffc17647f17907eafb30da7ed83a9ff58e9f6dffed9d56ec7ee2f757d9cee17e3f723b43d9e764751f4a7b2393f709b91ebfe52fabf6332fe91d25b63f9f6e73b1ff29f9b74bfe45b54ea7ea0dbfe5fed07dff12ed93b0dd52d9a75b3b6fd8fda96ca76b1d3ed996e2f693b84ec968bc7dd91da7fcffa8393ff3dd83c7ff4adc5f50b6d996f69fd7eebffd5f3ff4a7717b5bed4fe1ff09b7feabe7fe92636c9fb3eda4ecd774bb (by decide +kernel)))))))
    (s 131 (s 62 (k 7 13 0x4a768bb5bb93fbde7fec3e49ecaf527f29ba0e9af6ff496def739d38d21a8bf39db6ed8638dcd6edbb39fa2d7fa9f496eb76afb92edaf66b685babda1762fa8ff57dbdf50ba97b57c53b42e9c663fc3f55f663b42eb1fd2f4174e3e8595f693b8bea8ee77739d51d33d97d6dda0fbdece3685a53b05b42ea57d0bab9b9edbdf5efb57b9cfd3f5fff57a6764dda0e9e6d4b52ee4b71fb7bed17e67497edbb41f87fa3f55f751da0fbdee7b711b (by decide +kernel))
    (k 8 12 0x1cf50ba7395370ff49ea4f64f697b8fed2f657e6392ba6390b693b57dd6f58f6afd54d219bbe85d39fa76def685d88d11d8fc3bbadeae6acdcc761be9dd42c8fa6b697d7fdbdf63fa85f88ca9b4eea565cc97b63d41b37dccee67aafda5dabf58f1bee7bb1fa9fb57f99dd164eea17d5fadd93b1c6cdf6a9b92dd6f6b7a9591be8dd57c85dbefbdf4d7236eaf7659bb745b3ceabfd4728f66774bfa0fd6f55f55f4dfa71b49dd16e1b6a9d50cafd49ecc6d1b69d95fa8f973b3395fb5bb42dc36e6b745da5c9b91fa859372a6e4b709b99ec7f55f6afd49fc7fe97f3398f717b (by decide +kernel)))
    (s 123 (k 7 11 0x45750bf33a83b35d4efb7695dcc684dc1762b1e75b329fe7b6adb9ee9f7e0b23760b56f6934d6e57f09b98ec27e0beadb9cdcaf6afe5bf57fd176831af683a53b82d3dbabed2762b705a57719947653d4dc77afba9b90b6adb36ec6684d41d51daa6e4b741d8ffc57d2faa3adb2b63efc96e1fb21ad7b1fb3efd07d5bb59f63fd17573b59b3ec97b53da07553496e7b711b (by decide +kernel))
    (k 8 12 0xa7da1ed2fed3a97f63d3fb92da5f58f29fe3fb25b86da9f5b3f1fa4faadd53fcfed47b2bba1dab74fbb3dd9ffd16e9f526d47aa3d9edd8f55b71fb92dc56e4bb6dda1fce68ffd2fe4f28ee2f721da8d15d86d51f93dc3764f4f768bf25b8fedafd4b28fe4f1f6d5f73dd9eeac6cc34f755ff3dd4bd9f6c63b2ff4bfa9ee7f711b9eec5767b50ecdba85963f09d3cdc96e2bb3fda1d9b763fac7b99d25b56fa5ee13b17a3f4cf6134bee13b1ff56ecf699dc96d476ffb95ecaf61bb5bb84fccea4dcaf653b09f95fcd6e7b4e6d3bb31f82fa374fbea3d52dc56e3fa7df53d3db95ed976fb4c6e67b3db9cda9f657a7dd51fd6eeaf731d84ec36e9372fb56dc7f6b7b31b9ed31d97dd6f5274c7e3f1ce4efa4f62fea3ba1daded47b41da2d6d91b68dd3efa9656dc57d6faa3887f51f57d41d95fd3f55f68fb99ed3e9fdcf6e2370fb (by decide +kernel)))))))))))

end First

namespace Second

def initR : Nat := 0x1400800004000000000000000000000
def initB : Nat := 0x28140000000000000000000000000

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
    (h118 : c 118 = true)
    (h86 : c 86 = true) : Goal 216 c := by
  by_contra hn
  apply hclosed c hn
  constructor
  · intro x hx h
    have bits : ∀ i : Fin 216, initR.testBit i.val = true →
        i.val = 107 ∨ i.val = 120 ∨ i.val = 118 ∨ i.val = 86 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h107
    · exact h120
    · exact h118
    · exact h86
  · intro x hx h
    have bits : ∀ i : Fin 216, initB.testBit i.val = true →
        i.val = 102 ∨ i.val = 113 ∨ i.val = 104 ∨ i.val = 111 := by decide +kernel
    rcases bits ⟨x, hx⟩ (by simpa [Bit, AtBit] using h) with rfl | rfl | rfl | rfl
    · exact h102
    · exact h113
    · exact h104
    · exact h111

-- 43734 leaves in 364 independently checked blocks.
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem closed_root : Impossible (initR, initB) :=
  (s 134 (s 98 (s 56 (s 73 (k 8 13 0x177ac9d28ca9b39ea275176fbd4bdc7f683e97d69d8dfe676bbd87da07577e55d4bdd67657f99d45fcfe84d41b54dc4ed2fa89fabecbea2fd6654dc86cbb673d72ea2eea7afbd9cdb4edf7a97b48ea2f6a7eeb95370fd75c97b89db87673167e73b139d743e44dd4f5d72a6e4366bb3fe89752f739d48dc16d77ae5d4bdc3f5d747e54da2748bea5923687b99ec8e91ec4ede719f5171dea2ee17cc7eebd3bda4748be5d94f23645d97ee3f677d92ed06d4f3e74c7a778b7aab917741b45ec4fd4f65fb91ebae2ffa2652c1fb54ea9e43eaee52c1fbc1db274cb70fb64e927517697d54d9fedf7ae5893a8d91771fd89fc26d3f6a3b (by decide +kernel))
    (s 115 (k 6 8 0x28eaae91c8dd5dfc8f637b59b61da1ee47b23d65daef553a8bb61da5f68be919a772fb55ea47587775d48e8f6da7705b46ea2fcf3f59f52ea27dcba55d45d9e6e936d3d93eb4e4bdb26d3fad3f45eb0ed53713b (by decide +kernel))
    (s 66 (k 6 9 0x237547a8bd84c79f46dcc752fb09b7cdaaed97a91f5bda47553f23f43ec4654fc1ed47af9b51ea26d8771bd70ca7d45fb4e40d97fe13a97b3fec5fe27e3f91369fb (by decide +kernel))
    (s 59 (k 8 14 0xc3d79d67f87ecbf6636bbd1fd9feb9daef4ffaebb79c53b97ebcf557b0fb97c5fb19ebdfcbb5474f366fbadd97f517a978df67f8bfa7f8cf681a4b6ebdacfc868deaafdd7ef3a836ebd69d39b79ecffd4b3cf68bef3da0dbaf673773b29dcbf4f3f05957b09f48ca59476ebd79d45b90ca3d69d39baddd976cbb4fba0fce619eaaf4cf761b29fb276c3ef9da0dce6addc96e3f6bbd8debdede724769bb399136f993faa9badda4753f2a7e4b711b43ea8fcf7aab92f6c3d9cfc2648da7e65db0f63fad3b9dfaa7667723d5dfc3ee97a7bd52d5db44ea9669c7ba8b717da8da0679da2752f2de3cea96dd7749b (by decide +kernel))
    (k 7 11 0x247a8dd5adc4f64fe6192f6abf55ea7e9cd1b9a76b7d4fcf3b52e98f4cfa8bb55daa7513e8dd45da7ed4768bd40d399f315753fea9b4fed1751b65fd54c73b44da5f6733e633ea26d87aa9b1fdc46d8fa87d5bcc9d3cc87f51da2ecf3a8bd63d39b3ce867e8b72fd37d31b70c8db84eb2643faae4bdb0f58f4e7e13246e0fac9f7cc8bd89e9ffcf7713d4bddbee27a97f2fea2fe27a97b24dd66d3f6cbb (by decide +kernel))))))
    (s 101 (s 60 (k 7 13 0x11fd9febce97dd67e73167e5fb39af372fd91d49b3bea1f47be3bf45db27d17ab7b55d31b63ec7fe0faeba73e8bd21e9ee75d39b95ec8e7cdcc6ce7ad39e7566d3765fd45faae51d906d93a519d726fd57a97b2ad97f65fe87f75e9ee43fa6ed6fa8bb55ea5ee13731d8cd398c7a878cbea3d1edac6e67aebd45dc1f5d71ded6f691b (by decide +kernel))
    (k 8 14 0x7cec9f52f697d30da2fd27a97d28db9f52fe61b3bda5f433f45f70c97d4ff986d1b745d63f9ef4ef27f493a77b51d90768b31ed0b6b1b0ce9ef5936bbd83fbae9cdcff55febb9c3705d49ebdf50f217c73719b57ea3756b6c9b42ebe6e63681b3bea064bec47cd7a77f49ea06c7f73bb9debafdd7a6bb31d9ef5cfb3b90b3aed2f21ee5fa19d42d3bb24dcff5d75769dea07e234e6eefb3ba5fb61b95c77f45c45d42c81ba6dcf758f4f7563e87d49d97fd0fb3bb40d8a6eb3a85dacfd96e63f3fd58e986cab18f50318f67f1deca373db42ed36c7372fd49f9afd27aa3b24dc66ccbb39a4750631ea1e3bfa16e13691b (by decide +kernel)))
    (s 83 (k 8 12 0xe7d4bfa2fe3fb09f70c8db72eb1e28eb1f493685b58da7f517f11da2eb9ed0f745d79ec26dd7a878ab693b2febaea2f9475d7517cab6f9d3afc26d0b6a9b2cea4fd2fea5d63da4f5d7e55d8cfa96d17687d49faa6d23659d3de94691fc5f5d7749b45e9fe73f866d17a8bd57da96d5fa49f42ce1b2cebafe73e5fd52d3dd79fbaee33691b9cebe6a4cf3d52fb2657dc9767346759346edcf649d49dcc6d03659d9cd1b8dfaf39e7a8bf40c7bb3de98e8bfc8e45ebced4b6afb2ceaa645c7bd5bc55b42d9ff6d7f25923b2fb8fd31d40ca9a376d3f8dea2fe5fa63d8ddb4ee1fb1f957713b98ea6f50f296d23207d5348edcf679b (by decide +kernel))
    (s 137 (s 84 (k 6 10 0xafd73c79f40c89d48ca3d45c85b45eb9ed876a3d4bfa067cea16cebb11da4c59fa2dabf683f09b44da7edcfb59d84c0db28ed67613166ca3a85b40c5bd79ecbe57ee26e8b709913741b4bea1684ea26e57659d44c81923693b (by decide +kernel))
    (k 8 13 0x58ea263cc89d3cca3f92eaaed2f6af90ba7bd42ec6ed236a3d55c85f55eb9ecf367bdb4fa4f4d7ea3d3ddd26d0bb31d73dc268ddcdf69bee1da4dc46d136e5b4bea5f4c3697d30c8db7cea8fd2fa5991f2de42dc5f4f7af3b75eadee63af9a9bb2f9e7526d4b6afba2eb4fe3faabb73d9e6cc7aa5f46caff75eb9ee83b09b48dc475d7ab7f52cafb5bec476372aed0b72fd88cebd64d1bb73da8f523447cdfaf3b49db0f5cfaabb33ea96cbbaf3d2cd9574b31eed2324ecbf689b45d98752faf9f58da5f47ff11f73cd3da4c6f8f7216da7aaf8ffaa3b8bd96f5f72bfd2f12750b28ed27689b4fdb97517f81d24f98657da3f56b67bd49c199c329755ff31d5ada26cd7aaff52f9e6e93693d79fd17d5ff31d5adb26d5fabbdaefa96df3681b (by decide +kernel)))
    (s 146 (s 47 (k 6 10 0x69e927d0b1874efea3d98d4591b6c9b18e866a2f9d7d53693d5dfbaf553f3194b506d0ba7bb40d957693b1ff73d4d833745f3bea8fd93eb79cfaabb98dd2750fa75b43ea2e2ada96cf3649d9cfa07553691b (by decide +kernel))
    (s 20 (k 8 15 0x2a75f332651ea1fd0b246a7db2768ba91953679af3757d9dd45f9cd2fd9dd39b5f6c9da2fce6c5dbe75d7aa9bbfda5f54b3e6b3de46d2faeba8bee18f3aa5ba4da175270b753f681d70d947553e91b2cdb2750baa9b3cce7d88c7b9934aed27af9d42db9e3ceaef52730e79d77b75ec8e87dc6f5d71ceef373bda2d39953a79acf73bd8dcbb9d74def23745d70ca59c3aa5acf749b64ea4f553679a8bae194b526eb7685d9dfc4673d2bb1ddbe75933275f353ed5fa939cf517523216e77b39d8dd9e75d7767b42ecefe232475cf72bbbcda975d73e67ceaa6bfde46e8bae194b526ca768fb (by decide +kernel))
    (s 29 (k 6 10 0x81d48ea97503e91893739b42ea07df3731d4bed16cefa61da4db9e3ada0664dce75934c7c7bb458ab296a4d95750b655d52fabed2fa55d3bfa2e69dcbf577f23b73d9e6c9fb0fd4feb0e28d07b4bceba8b6a3d28fa4fd236a9b (by decide +kernel))
    (k 8 14 0x123aa9f91ebaea2fb8652c97d75d45f52ce1ab76a9d91fbaea2fb8652d4fba4db9f4f3f31b7ceabf4c7ae7b3cda4f553641b52ebe63cebaed93aa9ac3679d64d31b3dea967cceb993aa9ac3679d64d31b05db4f5e73ae3ceb2698dcded4baeb9f33e755339f59375bb7cee46d53af9a6f69bb88e9ee64cc9d54d61b95da3ed23a819f31574eba5594b731d2aea96e736a5d75ecc6df3679b3aea2f4f36819936ebda2fa4654d94edf3ac9a8ba859232a6d47a7ba47a97b75d45f70c79d2aca5ba4dbe759348f5a721640eabecf3731b35dac752fa79b4beb26c33a798a3a85b54dbcf693ee1b1ceaa7d23659b (by decide +kernel)))))
    (s 155 (s 47 (k 7 10 0x1efb0f987f23d7bd0f97768bd49fce7e373aed17b1f8b7e8fd4fc85b49cf3b91eb9f6376c3f73eb4ed63ab79d771bd47c9190be939e76a9d73eb4edcfb1bf5ddabf5cf3aed23a85f49cf3bc5d8eed27af79a7f0fd48eb9ed77717d9cfc6e75d9674b7a89b69ea4642da4e79d9aed3faf79efac3b7bec3e5ddb9f5272de75dad753fec79e775bb (by decide +kernel))
    (k 8 12 0x1e7a7bf3cea164bdc2750f2a7d0b20649daa761f2de3debae88ebeec5f691b75ea47d3f25e4fea47503693b64e9e64bea4640ea4ecb36fbb49ea7f52f24ebcdafeccb6e7d4fea4e20dcafd27af3f61c93d75da7f53fa93b95d9cf47f24750b6af9c3ab190f24edf7647b69ebce39ebaec7fa8595f2a75c32c643c93b7dd8bed136d3d9dfc6e5dc81d75db4f5e73ae40eb263cc65ba6ebe652c81d3ccebb7ceb263cc65b40e9e61ade46da7b11d79dbae69eb0e75c35b44dd6ed27aa9d88db4f5cf72bb47db0f553afbb79c9fd61cfbf8ceaa679d8feda7a7bd79da476332a67cd11b69e9ef5e76eba9370fd61fdafcf330f5a723ee77685b52ec5fda7eafb64eaa74d772fd4bfcff4f7659b4bec3ede724ed4bb2ff69fc5fe63b5dd4fca5b61d1bb97ec8edcf63bb (by decide +kernel)))
    (s 164 (k 7 10 0x25fb2fda2fb4fe7773dda6ecbee47741d5dfce687dd3750bf2ff69fbdec73af9a13ab1b44f8e75631e6e2fb31903739f75dd8f67f52f5a745fe676afda5fd36a5ec5ee5f67bd8bfa4e40ea4fdd7723b91ebaea2fa9750f1e69fd94fd3faafd40dd6ee3f6f3b97ec3e42ecbfe8bb17b69db0f61f4ced27abbf58ed1765f6e7b91dc5f64f1e7e63aa5903739f75d9e754be7bd3cfcc6e2ff4bd8bfcbeebfb47f51eb1e97daaf58fb67b9fdc8ede763bb (by decide +kernel))
    (k 7 14 0x3cf67fef3d4fdc5e8fec8e61ce7b57d27d93ec8f65f43e42d9de9ddc8f637446da7aeb9cf677d8bea3ee23ec3d91ce7b5beabec3374db3bebe7503709d48dd2f647f41f93ec6e98dcc75f3693da0fc26e63b31d18dbafe73689b22dcc75a7a939d7f27b79ebcf6836b1d51ecefda7739b8fdd2f6833e767b705d73d11ba5eda644fc2679dc8ee67b23a7bf23da0dcf7513e79a6371fd55fce6e3765bb8feb4fe5fb23b51eabfe376afd3bcf3b64da7f677ac3b87d1bd8ffcef5276b79d7721b (by decide +kernel)))))))))
    (s 112 (s 131 (s 97 (k 6 8 0x173a5bf45fc17527705d44fa16d1ba91927a75b42c75d42ea2fd7f725b54da1757fecbd3bd19d54c8990b663b49eb2e3afc96aad97f50be9391f6a3b (by decide +kernel))
    (s 101 (k 7 12 0x9dd97ea2ed17a73a4f693da5fa5e8ffcbe57ebcf4e7f1fb58ecbef03637b95eac759342693dd2f547b27b4ce9df517246c23779bb8ecefe3fb2fa67749b9dec9fe5fb33b8cdcaf6bb1cf63f6af873b33d9edcbec6f72fd45fa4f4e749ece3a9ff51d8e7697f2ff57d886eab68bd6cd1fd48fc7f53f366e37747d4ffcbe51dc6f6472becc7747d3deade99ebce35dcbed2fa7fd5bfdbee57af3f95eaceeb36679f7a7ff49da56e37a9dd45dc6f67bb1ff79da5ed0f67fd32ea76d6373fb (by decide +kernel))
    (k 7 10 0x21f53bab190f24ed2fa87d45dbcee37b4baafb4ba673ced63af392f6a3b2aed0752be5bf30da5fcefa939476abb38ed26aafaaf567416d53a81d4ed9dfd53aa3927775d9efcc66cda56e67b238e3a3dfa4d8df98dabf547506e4b6c9b51ede764b731d3ece5d44fd16d4b21f623517ceb733d55d57da9fa4ee97a85947725b99ea2fd0baa3b64ea1e49da56df7733d4bfaa750bb09b51da4f677e85d92c81f3ddabede76bfb (by decide +kernel))))
    (s 135 (k 8 11 0x4ef643f3bd93dccf54b721d61ecefe4f689b6dea8f683f13b5ceaeed73adbf82ea965ddae75b7e81d5ddda6e9373fd53ea2653e9eee936a9d4bca397f685b4ded574f7b55f45daeedb375bd5dcdbf91cafb97dae7677f65a3bebbd61c9794b4df55ff5dbaded36e43685d8fd05d5cfabee8371bb5fecbea9eaaee5fb13f5ddb0e5ceb26a0fa175b336f55f72fba6da8f57330ea4ea4fdb32be5dda8f527a9b953ec3b51eb26ca36d9d61d3fda0c77d4ad49b5cda8f59367bb91dc6f557b23ba0eaafd736bf933a93d45dcff5b3f23d5cd9ded77697b8fec7f647b45fa4dae6d4b725b (by decide +kernel))
    (s 137 (s 66 (k 7 9 0x1ef65fb41f97ecc6ccfaa9a9b689b69e9ff52f72fd40d9ef52fb3ff3bda2e6cdcbf6ebf41a136cbb84e97f553723f84e9eeca3b11f97e99fcb7ad3f9bdd26d136c3b84ea5f5b36a98cfb75d9bda5f6cbb2fba0dbcf66376bda4fcdea6dd37517e8bd69dcc752b783b3de9fed136bfb (by decide +kernel))
    (s 108 (k 7 13 0x4eea2fd2f4776232ced2fa8bd97f907483b5db88dcfecf7b3ff97fd26ceb699d91c91da4c7bb4bc97d3afa474fb32ea5e8cf6fb659b53d3ff3df956d17697d54da5f4e3f61d48d8f74cb67dd49f9ef57febbf45c99ba9ea46cab6b3b92dcff677ecbd90fc46e77b1bbb4e9efe67acbd9fdd26eafa7bf8dea1ee6372fb9fecf68ffc8645eb4e43ea2fe7b72fb90ec6eeeb73bd88d3fd43d2fb43ecbfe93755b9de9efe5f21f52ff3ffd0ddd7ea7ab3f3fea463dd956e4b695b (by decide +kernel))
    (s 73 (k 7 11 0x277b4bf99c97da8ec47d77737ba0ea363fcb3f52d3bd4bdccfe3f6b3d52cb3d4aebcfd3b68bb55eafe32ea674f7ebfb3fddd764bf05b4ecb79776bbd9deafee77b23aa7b57b92d97753b47e65ddd753b3ced2f73fb4fecc7e4741756f536e63b17a4b737d8fecfee23727b (by decide +kernel))
    (s 59 (k 8 13 0x3fec6f53bb33b4bfa7ed2fa9ff93dc8f613b27f8dd3392f72fb3aea5fd3b1d753bee5d4bda66cf7af392feb9ba0ec26e7f63dd48d33a9bee5d5fc97f4cdb974eb397567f61b2cc95d44daa6ebba97d99f956c7b2e6e236b7d61d2fd3fecfed47b2fd98c89b4bd33b91eccf683f51a7f7a9b5cdc876afb21a7f759b4bebcf64373ff4be8f64ed33b64dceee5fb57d90dd5f56f51fdb7b57f8bd6fb52ea5e97dccee9bb6ff9ed6fd8bd25fa6d31b4bee0f667e8bb3dea8ee5f727b55ed862cd098b3b098cf75192fb25d97c43babe9fe2cdb2f647f57d97dd86d2faf3bbadc8f65f48f66355eeabb33baeda2765fb05b33ee3fc9f6e5ba6ecbeb0ce5d84dac64edcfee936b3d55c9d92fe5bd55fae6d53a9797f697d1ecbf967b3bd9fdadeda771fb (by decide +kernel))
    (k 8 12 0x79eacfd53eabd4edc6f567f1bd92cabb4bdaa752f2fee83b1bf79fa7f4abeabb5cdaef52f30f513761d90ed66d77e99b5cc8bd61fa0757763dda6fc9f67f27f5a7749b1aec1661da26d3fabba93b259876a9b55ec7fd2fe3d913aa9b5cd96ee2368bd4eeb26d334975b72675cb6bbd51c51b91dd075cb25684fa2f5336b3b2debee45ecbf53b727b45eb27d23b09b69dc8f67ff09d97daeecf767bd46c9fd3fdd07523426ce3a87f43ea364ada1f51767fd2cfa57d1b1ff4e3705d72c7db4fdae6d2bb47d30fdd6e93a8da67a75b90ea9fd2b655b3dea2fcc3276d9367fd90d21d48c9fd3fd997523e9fd3fdc86acda7f4ffa7bbb7d8eed3fb2593b3963eda66d2f6cbb (by decide +kernel))))))
    (s 121 (s 82 (k 5 6 0x44ea075a7b37b3dea5fd336a3d57c89b5fd9ef68bf2fd2dfc6ee6746f527187d476b9b (by decide +kernel))
    (s 159 (k 7 10 0xffb25d4acb3f45db274ffecbd3ac85973acb92b68bb4eda4f593e93d65fc8ed0bb23d3fdc875171fe64d9eecefa938eb2c757f1c642dcf756fe95b44db4ed73ac9d21dc97593e9dd65dd275974962edc86d97ab992b71fd9dfbee3dcbfb57d9ff61324f65fb258fb699b4cec87e3fb21a8be75b35ed4e97fc96d97aa9d3bda56d9372fd92fcef6afe73d3bd33b4adae6e3fb3bf92ebeed7f697b (by decide +kernel))
    (k 8 13 0x54ea4638d1dd44dc7f52fe75ba2faff513ebfd4bda16d2fab9f92d97f52bf23f59cb3d45e9fe49e9d6d0b226e3fa97b1bddaee93a59f54c71d44db2f4bfacba77749d48cd3f9bddd6d0bf1fd5fecbed17b69f4bfcc699dacf573ab7ab76afd42d31b8ddcf7637f2fd97ee06e43775b4adcc75a7f1fd51eb27d732bee37723d5ceafe4bdccee4b72fd91ca7d97fa5f56747eec76aff64ec8fe5fb31b8feb27e47b49f53c89bc0daff62f53eb5db4ee47a8dd69fa26d7fa97b99dd16cc774bd51ecbf55f74d91372bd57cb3b57ec7fe5f426a4ecbfe3f477597b2fbb4dd3699da5eeab675d97e9eed73ebf97fb2ff90db2757fb45f42dcbfd0ba93a6f6d3b42ec4692eb27d732bee3768fb (by decide +kernel))))
    (s 125 (k 8 15 0x2af4e72ee61eaef50f73fd1fdcbed77a6fb5cec47d1f6d3d4ae9feeafaa3b51ea7fd47a958ff637b69eb2fd0b45f5a7b2fb6cd98ed27aaff9decbe6cda3ed47ab18efac3b93fabf5a74ded93ab9a4fb1b9a760631db0f54749feab68fa5f74db31eabf51f723b92e9ffe372ff65fe9393b22ed7fa93f57daff65facbf8cdabf65fec9b69dcfecf7685d53ea2fd7325757f6d9f38ea5642da5754f28f5736afb97dae75b3e95d57dc6eda7b61b13a2db2ccb9d57faa6a2f9d6d4fa85b4ad11b44dc67523e9993fb2ff98ed368cd8ded27a8b92b1c753f72fdaafb968cd9af50f1efd3f266e7f693d65fc968cc77f97ea2ed7766fd57ecbfdcb753d97fc96e5fb33f55ed5ed5fb41b6ce9fe28c7bb4adae6e8fb33a5fe95f9fed4fe5fe99d54cb9a67725b5fda5ed77aa7f30eaffd13687d2aea565fda66d2fa939736a5b (by decide +kernel))
    (k 4 6 0xafd46c7bd47fc976372bee5f2eed67b45f99cbfb (by decide +kernel)))))))
    (s 100 (s 147 (s 131 (k 6 8 0x127b2ff4aece7d27f3bb9dec6ee73b53f5bec574ffe93b9ddcef6674bed976a3d9dfa7f5976a9d49db0eecbab9f4afad665ec17cbfb05fb2dcc6eebab5a7b723b (by decide +kernel))
    (s 115 (k 7 11 0x29bb09f45fd17663496d3faa9a2fa7591b71bb51fc975534e74ef72fd92c95b4aea5762716eed375bd49d57b89e95f4eb1e6cf3a97f58dd16e77a7b92f0fe2eec5f62768db51db4ee93b2ba4bb4ddaded7ea6c75b45fcbee276a9d91da8f627aa39176a9a376c3b2cea2fe9bf3ba2bf13d3ddc6f63fb47f89da5ee7fa9fa476cbb (by decide +kernel))
    (k 8 13 0x24f65fe93d61fac649ea7640cc3f58c43b8adcbf6732e763bb39bb2ecc6e4b6f9b92ecff6b76a3d9dd2fa47366d47b2ff91cafb3cecbfcb3f4b8ffab1b65dbe767f4efceba9993b6b792767bb4aece74e36a79b3ea7d57dce7527689b49eb0f51767bd40d99768bf3bdaac95b58eb0e9dfc16e73697d99c93fadecefd8774bdadeceeda76d9d3afcff677739d9dfa26df772fb4fea8fd8746edef69fd98fc5755fb31ba3da7f647693d57c7bd57fc574b7aa3a0b69fb65dd36ed3b33da4dda76932e6e2fb45bc6ed36b4d47da3e9beecb731b92dc2755facb97373dfb4fcf76b3747f8dda8f5b3e5bd3dc81f69fa375476afb51ea2fe63a9df7dda4ecbfa51f84ea66cb3b31f82dad75a7a81ba6db2ee5f713b55eb67d5f22f55f53753b693b7dfc9769bb598f7aa3b97dc4ed17aa998770fb (by decide +kernel))))
    (s 105 (s 137 (k 7 11 0x277a97fa5ec8ee3ff3bd9fdcef4eb237d3fa95b4aea7e4bdd5ed3ba77d4fc97b45d21d65ecced6f74db95e9d7e83ee7f99ed576b347ee7771bb9deb67e7fb69b9feccea4dac76c3f3bf8fea3673ea5ec636e7d3afac68fec8e58d71b9dfd26e8b73bd9feda6e83476d3fb57f8eecee9fdc5e98dc96cfbb05f8bc97d54d9af54ff17d51db9fd3faa3997715d44d05d3ddabed0366fd3dccbfabec5f5476e7b37e9ee6cda56d47b15f2be9ae53d45b73fcef62be97a8ba7bb65d9bf707a75b99eceee2f366d1772fb (by decide +kernel))
    (s 123 (k 6 9 0x75d8ffc7f6afb3ff49dceed27ab1f46d3bf95fa5f67fe8bd9ddc7ede7705da7ea4f65771fa77739b4aecefceb1efdb3f15d4bc7b99765fd9fea77663757b46eaa69eddaf51f426d2772fb (by decide +kernel))
    (s 125 (k 5 7 0x49ebcfe774ffe77a51b49ecdfe4bb3bf9fc8bda6dcbecf7693da2fabf52729ecaba71ba0ec6f62b4c6d2b689b (by decide +kernel))
    (k 8 12 0x22f68bf15f97f9d7e5fb2bb8aecbfe5fb4ba4b745d92d39b9ddd074ebea9da6daa767fb3fd8fda56e7771bbabeac768bf25b8dd25d3bfa5697ec57e13f3fd97fd16f07675b24ed9e8af9e768be79d98dc96d2fa938ef1d6e9b67fdb2ed2fe4bf1fb9ddc8ee8bb25f98d1bd97d15b4aea2ea2ea6ee47a81d1fda8eca3725d59dcc7513717b51e9c7e93f3fd45fc96d2b4c76df1e74ffa71bacd9ef52fa6fb97fcef65f567e2bf1fb45dc8f4f7206d9767bd46c89a43a97f54d9974fbb05ba4ea9e8ada06d5f761d35f9ff547665d24e9f68fda76a2e90f66372ff82da06d47aa9b9ded6684c8bd9ffcc6d2b693ba0eb2fe7753e99ea3fcffb4fa57517e8bacbf3edcfee47671d4bfaa649d45f58ea5fc5bf59b9fe97fcfb71fb99ed2ea4fc5ecef6f3b (by decide +kernel)))))
    (s 91 (k 8 13 0xd9d49fa7e47d13f49eb2e4eea4fd971c7567e65f8acd9b89dc7f5133ced13afbf3fdcced27b3bf99ea4e7ddaaf4e7457587eb3d92da4f5cf536d17713b87dc3f52732e89fa3762be899e76afb59eaa7e37a73b7deacf56b2a74ef2264edcced53ab3a3767fb9beafe89fc7f5e772fd65cfbf5aeb6649ccba27733b5aec4fd6732fe27ae7b59ec4fdb371bb49ecefd13ab3a37693d6ceacee276fba1f68bb7debce44e9ee89dabeef76b5d92eb66e3faf3b79eb2f67f44ed5f6b3d9ffc97d27ac3a5f713f87da275e7eb5d92ecbe6cdc4ed97a93d7dd9fee5fab3d54fad689dc3ee67789b (by decide +kernel))
    (s 84 (k 8 13 0x267a43f8fd2bd84da576473eee77ae7a2bec3b40ea4e95e95ed8752768be51b28ec8ee5fb13a83f45da4da5ee57b2bd45dc4f51bf3bb59dbceeffb41f38fc7f657507d2b723da4dc1edb3b69fa4da9a93b41dd4d9d6e93b4d8fb1d7e83b49da0d53b4dee27e3f655ba2dd176d3f41a3fa9392b71db92da1f613e87d99dbee49ecef61fae7b8adb0ee5fa57d3bfa4ea2da8f503e77f49c43b28ec8ed17a7f91ba93b59da9f68be97b79dc77547ae7f4bda57567741d73f9c75cfef3d9deb9ee83759b8adc6ee7bb1fd91d49b83dc8745350653da9f7cea5e3ad947627a97b3afa2f4a3f13d59ddaf627e97b2add16e5fab3db0fd0689dc7f567a93b4adc76e4b77bb (by decide +kernel))
    (k 8 13 0x247b2bd49cc3b87fb2f657e7dd3ced2ee1348ee0f745d3cecc6d272be51ecde38dc8f5272be53dcc74cff599b3e9392b6fbbabea8f52f4cede7679d89eccea4d418ab71dd84d3df65ecafe73775b4afc4f6472267beb1e59dbcf5ef32f4efa8b9e7713b4bdb2f647f1fd51fcef673713d57fa8e79daceccb677d65fc8f63f3ced2fe77d44d9d6e8b6cbd89fbcf647687d89fb9e65fbce4bdc5f503ec3913757d87ece6de72cee13b3fd95fcc6e0f6b5bb7ed2762f713d7bd1ff49dbcf6275a7d17b13facdb0f627f6fd49cf3ba0de175e7b65b1afcc6e5f72fda4cf7dc3fcef6cbe35b98dc1ee2b677d2feacf5176799476a3d89fa2f627acbb30ea8ecbf661d51faced5f6cbd3eea4e79dcff61f54fd5fb1fb89da5ee4b68db (by decide +kernel))))))
    (s 90 (s 147 (s 97 (k 7 9 0x32f5532e6a4eaa647e9dfd73691d91da37573e77d9dfb9e54dc56ca368fd8eec66cd7aabf84db2f66fa7fd65dc66d97b09b48da3f5cfe8bd65da474e3446d7367bb89ec5642c85d9ddc27547f13d45dcbfe7322f663b13b6dc7fd51dc6edcf6b9d38d13d48e9c6d0b6c7a23689b (by decide +kernel))
    (k 8 13 0x23fb13d57da9fdb7e75d46f98e3dfb6fd336dbd31ebaecebaa3b4aea8e75fbaf4f736ecef74dd82c6bd57fcbee3fb11b89da7ece7b33a13a71f51da5753f367d3fa6bf73dd6768ff3ba3f71bb47ea8fceff07b3aec4f4e3655d3ac5bf9fec1e89ebaece371fb88daaee47aafd3ddc4f55ff1f9cf236d1ba7b923eb7b3dec7673c81d35f97ed6fa95f40d1fb55dc8f5cfa7ba5fb1fd73d93edb722f4ff39fd17a71f46d9af52b1eec47713b91e9ee75c63b35e95f49f651f75c73b4cdb2edb7afbaaba8f8e7f2fd6df98ee67699d82faaf52b72fd6ddc8ed8f6fbd42ea2fcf72dfce7ab9d89ce7d35da2ed3b27edd770fda9f9df6abe63a6767bd4cfcbf4c76e7d3dc89f5bdc4edb76bfb (by decide +kernel)))
    (s 140 (k 8 13 0x77dacec46eb3a91f3bc91d42db1ecefa91f88fcc75b36bbb88eabe47d3fad7adbf75d6bd47cf3b5fdd6761ff4dd9fcf7f88db0edefad9977737baceaef69bb07d3bdb0ed03f09ba4d8e74e3e91d88da3f50bef3f6dec8ed8f6a7b42ed67d87a87f88da1f5b754e3dfcbeaceb0ec73759d24fcf7d1b691f98ecff5f72af60f667b75c81b6deacf5e7e3bab371fd75da66d9773dd3dfabfd33f11d55fcbf5b7a7bb4cda46f23b5dd44edc6e7b73bd75e886e6fa99bbada36e47ac393f447cafb4dd65dd56acd9175d7a9ff1ed8e6e2bb5df97ed67eeb68db2aeaef53f0f6d33671b38e8e7db7a7bd65d9de3de9de18da66cc368bd44c53d3df887d5fecb933667d43fa7f4f7e8bb44c45b46ea66acea6644c8bb57e9c64fd8e6d3fa8da2ba8f90f10ed13126cffa77d47d986ceb6b9b (by decide +kernel))
    (s 168 (s 84 (k 6 8 0x75eae7ea7ab3f75cb9da0fe86e3b6f3d84ea7f57371bb89ebafd6760fe2f733b6ceaff5cf699f3ae9c69beafed8f27ed0bb119cf30ee57695d5dfb1f53f6e7d88cc7933775d89d4b987723b (by decide +kernel))
    (k 8 12 0x157a8bd89faded17b3ff89fadfd9771bd51e9efd3f675f39e9dea0fbaf46be41b6deaae2ff907ceb73dd57eb2ea0d9ff637e31facd966d3fb13f6decff5ef65fb43eb6761f68bf3dd9df53f44fdef25ece36f3d55e97edcfa77a1f677d47d946d1b6b9b73ea77d1f27e65ea3e4fc39b3bea3fd3f166e63a59d2cec76e7371bd73fc8f5cf30ee1368db40da5755ff119b3ae79776afd65dc7752bb339cfb13b89e97ee6371bd83dadecc3acbd21db9f5cfacbb79c5fb5dea5ee2fb11d5dfb2e89daef62ff13d5df99ee47723dacccbf79d9eecff71dd87eacfe6fa95a476e7b89ea566cdc776472bfe2331ee47b23d3dd9ff657731f35ebae89ed66e7ff1db65dc6f5b7a95a47717d98f9ef52b48eec7717d91d11da3dc6f5e744689dcdece7a3d90f70fd18f8f638dae6d1b699b (by decide +kernel)))
    (s 91 (k 7 9 0x41f667ea9d6cd11a27713d3bd33d84c91b3becfe75fa66d9768bd89fa2f4f7256d13e8bd4cdafee0fb13d84dcef50ba8da937079536a9d3ffc4fce3226d87733d83ceb8e7aebf99ebaf62768bb5fdc4f627b33b89ed2642fc3ed8775fb99e9ef517f13b89ec5f663f33d8edbaee0f266d17a5f8ebe718e3b33f83daff667eebb54db6f667ef3917b13b89ea176234cee1f30ed13789b (by decide +kernel))
    (k 8 14 0xc7a49f84d11d3bcdb9136b3d57d23d38eacecef699b4feabf68fb1393f68bb44eabfcd7a9fb73eabe53db6eea7a8fd99dc8f60f781da2fc46ce7a95f45d11f79daaed7371fd73fd17693e918b36abd5cdb6645e9fe39e9be3ac6b8ff31f5670e6eaf67fd2af95767bf11b48da1f4df1fe95da66d9768bd9cfc1f4ef73bf3fec3fdcf739d5cccbb61d8e7557ec3d46da376136d9a6fa959d7acbb4cda6ed67aa3977f33d97cf3f89ec1e3bdd17693f37a93ab3dacdc4ee27b1ba0f1dee7768bd51e9d6d774bfcffa87f51d1bb73da2760f22fd7fa77f35c6f913a55b37ea0638dceee236c3bace9c7d0fad9b38ea5673d9df58f6e7d5fda66d17a75f6cea2fd1b6ebd45f9d7ceba81b5fda6f58f69ff4ae9de59eafed33677d8aec1e37ed6762bf2fb83c85b9ddc3f4ebf2ff73db0eebf6a9b (by decide +kernel))))))
    (s 108 (s 91 (s 137 (k 8 12 0x57ecffd97ebfd53ecef51f6d3b43ecbfe77457d776a9bafec77e63aaff9fd47b98ed1fec3747d8ddd4767fb31b8efd6f64ff31f58ecfee2f6abdafeb2ed1fabbba3dc96e8bb33f9ec79d38fa1eafed17e4373fb88d9bf61fabbb97d9ded1ba6fa8ff0fd9bcbbf99ecfe69dcbee7baa790fb5dbaafb4f50b721dadeb4fd1375fd9ffcce75dd16e2373bd9ff9efea3f1bb1cecbf4a3733da3ed4e9fdbaece3a71d1cdd475a7146ce3b4590b4ffe2367bb99ed2f5572fe38c9da7f6f9b92da2ed33b25f54ec97d3bf11d48db4ecffa99d32e9c648dc7ed23a91d4cd61baaec77cf71c6ccbed3d55dcfed976b3b (by decide +kernel))
    (k 7 11 0x25fad3d93fa7f64feb1b4fed1e93fc86e2fa79d8bfb4ed6752ee4bb1df92ec1ed63b17b4feac669ed17e8bb25b90da6753f2fee4f753b75da4f63fad3b49ec7f62f34ed5370fd65cd396773bb3aea1690ec96dd7b078e769fd3bc75d8bc779533aeda769fd4fe9ff6eff3fbacecee83db2ed6771bb47eaa7cef55f53bf11d69da7ed3fb4ba2f721d9ffd3e8ddac7573b2597f6ebf97edcfd17b4bb65dd2f577707b1aeaefe1f733b (by decide +kernel)))
    (s 92 (k 8 13 0x77d63cebd45dd5f4eb739d95fa56d27b2fa2b695d91ea8e88ea4eceb723d88fc1f6231d6ecba95b46dd46e8fa75d39cbff75d96f4ebea3b4ffa9f4a3f25d88d957d1ba95b28ea7675d59d88d2bb75ec56ceb693b54dc575971dfd2b2c7e47b53d91c73ba6e9c63cfa7692e9e768f6fbb3ae9d74b771bb51dcaf67ba95f3ad71b4bed36d9769fb95e9ee92f90e2aea8f4eb6a9b4eebae46eb2ecef711d2afcc753b71592b693b47ea5e4be9decb7b15f4adaaee4f651d3cd4df8dea26d27b3bf75da4f51b0e6a6ebae49f946e93a9fd1adac6e2b719b (by decide +kernel))
    (s 95 (k 7 12 0x125d43fa4f56745ed63e95d9bcfbd49dc97627699b51ea77527751d98fa4f4ab695b99ec97cefe63d4adaafe4bb51a7f18fd3f6ebb4aeaafe8ff31d8bdc87557f11b97d13b93d9f75d7b37b8cd9f74abe95917a75b93ed4fe4befb93f6a9b8bec4765f45e4fdac7513a95b9debded276d3b (by decide +kernel))
    (s 93 (k 7 11 0x4bf547237567b25f3ac6fb4cdcbf5d72476a7693b3eec6f63b755f8dedd7eb3f13d2afa67e63695b4aec4655d1dda6ecc6d33655f4ce8f6e4b73bd58ecffe47723d9efaa7627e75b88dc8f65741ee2fa9995754fe27eb1a4b745ba8dacf697a7bb49ecbf563723b4aec6edf725762ff17d9ffaaee276d3b97ea47d97e93f43eaae3ada4f5631f7e5fa93d3ec55a9b691b97ecc6e2b719b (by decide +kernel))
    (s 101 (k 8 12 0x29f5371464decefe7f26f65f67bb51ea6e3fecfe42ea569ddd46d67b3bf8ed19b43d9e74fbe97d89eabeea367fd9ffc4f60fa7792b48ee4f67bb4aea6e3fecffe47f51b43da66e0fa8bf59cb3d98d5ff3fda37517e53dafed5ed0f1fee7f677d59c6f9d7afbd3bebaecff73fb91da774e7ea392f1dfe67b19f69c77a4fb19a0f7138bf69bd7bea2fe336fbd69d9bee5f693b3bea3752f476e4ff51d31ea5e51fc9ee8f71fd8fe9ff50b16ed1b18ee63a8daa3e63d3ad31d4cdc9ee8bb3da3f679b3aec7768b16ed0ba8db92e9f7e8b1e6e7f723babecae3cebae4ddcaf51b51fd27b45d3edc8eea3719a5fb4bd3dd23b93dc1ed4fb23f8ded176476a7d46dd46e6fa7bd97db4ee3329f4eba7bbb5ecbecf7b47b93dbeed3f697d9fd19d59fc7ee7fb59d4fdbeed2fad3a4fa4fb9ffa474cfb3bf4adb4fe4f47ee276abb (by decide +kernel))
    (k 5 8 0x157b0fd91da7f677aabb69dc8f517267cf7ad3f2bea8ee4baa3fa3d9e754748ed3f6a7d4ad45d4ad39b93ec96d576fbb (by decide +kernel)))))))
    (s 92 (s 140 (s 82 (k 7 10 0x47d51fb9e5ded674e3671d72da3752fa9fb3eea2ee2b693bc1ec7e9fea2eaad49b44ea5f527a45b38dd96f23b599cb671d3bfbcf6474be49dc56cc3677d73c61f73e926d1bb65f30c77f8ada8f5cf4bf5cf147cef6e5b3cda9f51be79f3be9e7d1768dd45d2fd7bfafe5fe9bed276bbb49e9e65fcf3d49fbded2f655b (by decide +kernel))
    (s 138 (k 7 12 0x8feabe43ebceb7fcaf6b36cbbb3e947ec7b1bacbf59b95ecde8decc7e6f596ea3765d99fdcfd0facbbb2ed6763f6f3ba4dc6f63faf3baadceeecbb3b9e7eb1db2d1bf9debceea3723bafed67677f0fba7ed2f6771d7e8f0cede7707d9dfd67ebb3cf677596e6372fb65eaae4eebae49d9e61ccafd1add6771364657c51d4ef9e665da4f553e51f49e926f2b567f234eeca3a79fcedcdf647526ceb74db (by decide +kernel))
    (k 7 12 0x1ff517b0fb57e9df53b74db57ebef55f4fed13717da9eb9e9ddd7767ba55b88dbaed27abbdabeabee5f693d37fd5f61f4bfd5f655b7ded47527f11b54dbe6e6fb2fa37f2fd9dccbf9dece7df76cbd9efcee8ddc1ed97ac3d1cfd6643da5f533789d9eed26b5dd46a3dc5ec0ecbf6b35f6d27b51d61ddd6e7773fb43ec5e93ecce9dec6eecb71bdb2f947defb1bdacda46eb3a79b9edcc6df7b2ff3decf7e37679d9eed2e43da474a3a7bb51dc1ee476e5b (by decide +kernel))))
    (s 147 (s 101 (k 7 13 0x123aa38eba9ff3deccf56f67bd1dceb8ebe9fb45d9d753fb2bfafda7760b695b58eabf69be7bb48d96ee27a95f58ea46d6fe75dc4ea56d1727ecf371fd51faaecd7a7bf3fec17ce3b13f35c5d93369fb8fe9c64fe9c7cc36abb8fe9afcbb42765ff1f93f1c6cefa9f8bbe7fb49da5ee27b1593fa938ffa93a3f697b3fe9d63ded2ee27b1fb57d9cf58f68db (by decide +kernel))
    (s 73 (k 8 11 0x45f65f2c763f446e3fa71947f11d4bdc1f6476abb28e9de5fea2ecffaa3b4fe9d74a322ed3b713d97fc8e91eb97ca3f4dbaaec3fe77689d2cec3fcd7a6fb28d9d6d536c3b9cee0fd3324637ece689e99fe3f663a97a63913a7ba2768db57dd2f6afb1fb38fa8eca3b15f8be9bfcf7725d8ac9fd3dd9c6d3b6dbb97e9d76d3f4db92ed46ea3b658bbb4db98d9ef4fff4bda6e98e9dda2ed1baafb5bdb9765ff57fa6e967cdf39756373bb9cdbeecefaabd51da5e55ea5e54d51b55ea7f4b373bd8fda2ed53b3fb45ec8f60b27ecb7e9793b6ebb (by decide +kernel))
    (s 87 (k 6 10 0x227a8dd3cf98e87ed4edf3a6ff4cf98e44ea5761f6918f7a79b5bd9ef62faa78df737d8fda36e27713d31c99faded17e5f46e46dc8edb771bd3fca3b (by decide +kernel))
    (k 8 14 0x277b33f9eec6fe8ff13b8deaafdb728edb7ac3953ab1d4bfaa6a8daa767f6ebb3feaa61ed45947679d47fc9747b6a5da6d3fd75fc96e27ac3aab655b83e9ef6276a9d91fbafe7f6f7a8b65bb88dc4f587537e2f44f5d714f60fac3b1cde0eebfb17a0f5368adc4f5d755ee67aebf89d13d8bdaaf647f07b8bece6ea3725da6cc3d51eb6ee5f6abd8bdc1f647667b99eb0e2cfaaf54730ea5da375636ebd61d07f61ece6eabb1bba8dd6f673f1db9ddaaf54746f6a7705d99ea8e9dd99ee73b1db8fda7f55723e48d39d82f8f6ccfb1ff63c55b75ec8f6272274f3246d2d96ed57ac3a0baa39d7671badece6a6dd16e23677b4bec8e4feb6ecb7b1fa27e97f55da3f53bea991fa7fb61db6f6375476373aece3a97dbadaa61ec9db336a9d84eac631d9feabda5f52ba79b4ec7bb38ec17d2b246d476e7b (by decide +kernel)))))
    (s 91 (k 8 13 0xb7a71f52eccfcf3693d98fcff627e95a4b717d8ad31fafdccf517a55f28fc56e37a7bb87ec5766775fb72da46d27a77d49c73b87fb2f4ff677d37d33d49d1fd79d96ed17679d5fd25f98cebb2de96f597afb8ff733b75ce7d7cea263bdbaf517e5bf49dc3eebf725d75fbaf5f743ede7b1ff65cbfd49dccef13693d2ceb9f48368bd73ea4fd2b651b3ad9df4dff13f38da574a3ee7d3ad9e6ea369db88ec47637ec3b75eb0e79d1fa0fa8fd9ffbcedd71ded17707d87ebeede73ae2df9d74d7e75d4ad96fce7b13d28fa563adcded1b693b54da575d7e73a97b53a4be8dd7dda4ee6fb25d92ed36e1ff1b9b7715d3dccbb49ea274f74ded1b6dbd8bea2fe1fadbb3ddd2f4bba75da6dcc6e8fb37b75d9e6e2771fd8aed2f4bf6eba4b717dadfc4f62f51ed274c6de76afb (by decide +kernel))
    (s 84 (k 8 11 0x12fd91fc4f60f527e2346f513ee5f3ace7b61da775cbef7d35c55b4ac91d92fa2752f396d13a5bf37c95b2edcef4bbe6ba6fb25b35ebde2afc56d5fa95b46d9275d745750fa49f37d90ee3fb41f79d119136f7d87ec7e43d9de97eb0fd771beca3675b49dc4765fb25d79dabed17e79d45e96ecebea3b4ffc7f4b7e978ebb6b93b51766747ede7651da0ed4fd136fbb35ec5646e9afd471d6d2b3aed27741da9ed26e2ba5fa93b53f44dd2762b496e0f24edcf30eebf68bd3af9f7517b3bf73c75b61da775cbe5592b1c74bfa71f37db9f61fe6f8a3675b49d9bf647af3b89fc4760f3cf4a3675b8dec6f6cb695b95ebcfe37456d87aebd49dc96d1b751b (by decide +kernel))
    (s 168 (s 70 (k 8 13 0x33ec4f4ff67fd33f9debbda574fff4bb73ec26df3a39a2fa41b37dc9746ba7ff65da574ffee7b28e9dec93711d83c35d8adb6f64b63db45ea5652e9decf36a5d52ed6768f745b92ecae7be8fecab723d3ffbcf517679d4fdb2ee2ba8fd2ada974f3677b63dd775cfaa5a8b6f3d49eceee2b723d31ecf64ad9af6bff47f87d63fa2eb2e49d37b89da7f54faf3b49cf7b2ada7f52b3cf4e31decffacbb91eaaf59744edcf679b4bd98f54fe93823a75b6dfa4f5ef663d3ffa56e4ba95863e99b4aec568bec475d7af3b89da5691dbaf627f41f92d906db7b23fa0ebe61ac59f8adc4f4bf496c7b71bdabc75d91ebcee0f516e6fa95b03b41b92d926ce7a75d8dfc4edb7a75a47f45f9bec96e2367fd3acf3d6ddd06cf36afb (by decide +kernel))
    (k 7 13 0x31e8d7d8f25e24f8d753b635d30dc574fb677d8af9e6cdfa9ff61c7df72e9c6c73737d49e987cfb6c7d37fcef50f25ece3677d73c3fd31c97f45cebb4aeb9fd47679b52da4f53ba7bd4ffbde2ad9c6d27af7d38d986caba7da4ba61b5fda4f55fa7bd49daeedcba9599766fb4cda77527a95f24d9c67bea5630dbef6674ae73ec96e232fed97a9ff2aea7621daef54b66fb57ea2fcc7a43997663d65fa8e4ada7fcf3675b (by decide +kernel)))
    (k 7 10 0x115d91ea3f5173ced3fa3fb88fa2f517af3b9deb0ecef6f3d75e9e7d3f6cbb63dc7f563b33d8fdc46e27e77d53ea2ed17a93b79dc1f5e74e7517b23a8b711b73c8bd49dbaee67b13f3cd4192344f5ef497e0b24ecabaf78f31fed97697b37ec574eb715d89ea26ce765fd75c75f3fccbb65ea5f62b4bee27f1fd3afa9e79da2ecfbadbd48f97ed2f1d753fe55d4ada26d276afb (by decide +kernel)))))))
    (s 88 (s 91 (k 7 12 0x84e9662ce927d2b6898cbb45d8ecebf52d49d31ec5e59d9af5d7709b53ea9684c89b24da16e93a49f3bd1dd32d9ef51369ff3cd997567e9590ba95a7f6ebf89e9ee59fa5659e9ee3bdb4ed2361dd82eb962cf9e61cd9df62bf19b48fc9752b3cf6a34963cfa16e3b695d3beb2fcf3709b4ed99f4efa73ba2ea57523659b2de9be84eb9646db4e4aea66c4d976d23aa5d24da4767ff1dd4edbe6ce7a99b48e9dfe6f466ccb6dbda2eb97cb36e7d65c63b52ec4fdf3b07997687d2fd9decf36bbb (by decide +kernel))
    (s 140 (k 8 12 0x4feace4efc77e77af9a23246ebba3d94f6bbd4bcc3d9dfb4f6673cee6f29e3edd2769b48f6ab6a6e93b67b9fec8fdcfb47ba8dc26d8faa7f97ee7665da9f63fb2f997677db8d61a9bf9db32da46e2b693d30c798f3b59987a7987767db75ea5e61d09b3feb4e61d7bd44ea46d8f737b9fe947cfba7dd1ed9e6d8fea7b28ea474ef4eecc3b1dd33ea46ca365fb28ebe6cf332ed8fac7d4bd9e75a75663cec8fd8729ec73af9ad7ecbb8edcdf69bb3bf1ccf9997691bb2db1f52f1e7677f51facd75f53ed36cfb751d32e97fe9b709bc8e9ffd97a51ba6fa46e2b685b14ea3683ec56e47b17f79d5df3cd9ef5a74bf4cfa798a313fda74cec77707da6d15b42db4f5873e74f317e63db1f577a919cf693abb72fd8adcdee23a51d42db1fd4f6a5b (by decide +kernel))
    (s 147 (k 7 10 0x1d7afbd99fa976276dbb3fc97f44ea767debae42d9df4e71ee4bdbef5276d3b83ece7df3497df3b098c7a7fd3bda8fd3b526e27685da4fbe7627f11b53db0ee1fb259d7b49d91fbafcb7711b20ed267cce5d39eb4ed13725d75e97eda72363cda16da7b07d2fdb4f52b677b63da4768bed3d2cfc56cc7a9ff4fe9f6d0b69bd92c499d7a41b83ec1768b3aecb3739b99ea5768bb89b91db1fd3b266cc7a85f4ad4dd8adc26d0ba95d20dcef62bf45b6dea7e8af98f53fe85b3cf9f6e9bb15f91fc26e936cbb (by decide +kernel))
    (s 105 (k 8 14 0x46ea3768b715d3eda1763be919d7a6bd42fa96d0baa5f9ffc6f62f3aef53641bbaea47cefafb9d7236cd7a73d46dc768eed46d0b761b46ec5f54b749b63ec175f731f523e97b9fda3752beebb2cdce6d2fb1594b17fd8fb3bba2ed1765f789b95ecdea8da176cfaa7b65c85da6fa7f4cbea5b14dde6e8ba8df9ffb97e37b2fa2b659b4fe9efdd739f4f74ffdd7166e7372fd42fb1f46bea7d42dd16d3fae7d5dddef50be85d75db1ed4b74dd79d15f8aeafe4fda8f51b31ecfb749b3cdb1f4e7a85f42e97ee6f65fd42fb1fd4f69590ba39d42f8b6c93a7994fa85b52d9e74bfa85b3edd26ca3b059efeeb94ba859cfac3b53da569cda26d57b1792ba859d7741da2d23b79ec56d0ba39f42ed17e7b17fe37af3aa3629bc8d9e76ab39653ebcf597649f97ed37c53e5fb42d9275e7a49f0cda56ef371fd73c89b8bec7ea6ebce91dc8f69b4bee93709b (by decide +kernel))
    (k 8 14 0x25fb259d7af3a73a89d3cd45b2ddc46defa67d7bcf9b8ee9e6d0b695d47faae59c77b33e97f4ff4fed4fa79b63fbe7693a79b51db2ed0bac7f83ea2684ca3b61da775f3aa3b4ee98f63fe7f9476cbb4ddccf527ef3d79ea4ed2f709d24cf9d31f99753f687f3cd8e7613e65f51e9e6d3b6cbb84e9275f3681d7cc5993b6c3b2ceb9763724f48ba5bb37c81b1fea1e84e98eccb649b49ec27cfb2661edb976931669cfc264cc61b47ea07cef1e6d7765bd79faee3cf9de32e9f63cfa6630ea56d976fbd7cfa16d8f707d84cb3d65da57613ef98ffb458fb166e3baf9a73586e8ba95d83db2e91fc96a4daeecb3a99d30d9e688ebcf60f48fe4b526cef76fd3ffc8f5e71ffe7f6cbb92ea97e3b4775f367990b6c7b46db9f623b23fa4d9e7533496ebba9da1fe95ba4ec9651d25d4edb0ed3bb1bdb7d9ffd3f32ed37751b (by decide +kernel))))))
    (s 91 (k 7 10 0x49e947e5fe5df53eb6ecffb07f9dec3fd87687b43ea17e1370fd7dd33d5dfc1ee37ab3b54db2f637e85d7dd9ce9decff4934174ff6a5d3dc91b8ddcbf4f7ecbf42cfbb69dbef61f457d97abba0f737d8cfd2652dccecf367fd39ea4fe5fe91b83fa97577699b (by decide +kernel))
    (s 95 (k 7 10 0x2974ffb27b69d27d69d09b3feb4e8cdb6f5874dfe5fb49d42ea7ea4ea96e5f713b69dcdf623b13bc4e9474ab695b93da26e27a63957e8bd4bc639b76dbd98eb6fe6f719b89ec5e7dea7eda7679b4eecbfd3bab3b51ea1e89fc4f623689b89ec4f6976fb93f6a9b (by decide +kernel))
    (s 97 (k 8 12 0x4ef637ea7d9bccbd9bd59b97dc6f67f446e9ba859cff09ba3ecee98e98e98ea1ee774beeabb11b2de9fe2cf9efc93aa5b9cdc4f55748f50f6e7f84da06da7b27d69d49b73ed2643d37d7dd3bb8cdc17693e87d45c51b1cdcef517b0fd51db9ed036a3d9efcc693c87d8cdcdf633f3bb8ddbef677e7fd51ce7b9cdcdf68bf37da6dcbf693713f8cc71d45fc9ee23689ba2ec4f5cf749a93a89f31dc9644ea4fe1fef7913a63b40ca7d97ea2ed034bf6a7157e1fb53923693b28dd36e47b13a93f1bd89c89a474bfdcf6f7da8ec4ee23687b7bed27627f25b9bec96acec4ee37759d8afcbee776a9b (by decide +kernel))
    (s 93 (k 7 10 0x73ec2768b236e27a7bf91eb9fd2f713d4bfa36cff6a5d3ffa976634e6e47b07f84da06e37afba47b13a13745d3fd3fd73cabb2dec174ff6e7f52d9e6da7693d3feb9fe6f6a7a13acbb9bea9e65ec1fe13661d52dcbf6a7577e7b23747ba2db12e8e6ecb731b40daaf60ff49f65d33d83fc46d0fa49f3fca39cf679b8cdcbf5671bf55ff23d73da66e5fa95f89ed4fe8b72fda9c55b97ec26d276a9b (by decide +kernel))
    (s 99 (k 7 11 0x137d52faae84cabd3fec8fd4b27ee3fb33d51d39b46db6f673aa5f99dc3f61348ee4f6fbd83ebef54b733b98ea8ee0fb23b8cdb4e3cdc5f50b4bf62fb07ae3639b46eb4f65fea5b97eaae42da974e3e958ef651b6dec5fe23689b57ebef597689d6df9dfd974cee57b0fd9ddaceeb7b51d92d9dfdf7ab395f651d3ec7dd7ddb2ee47699b (by decide +kernel))
    (k 8 11 0x2af6a7a8df9de947e63a59b28ec7e24da4ec9fb3ff55dc66e0fb27d83fd16dcfae7d2fd927e636e7d12e8e6e5fb5db1cecf6e7bb23f24ea4fe7b41ee5fae7d9ee8e6ecb731b48dc66e47b51d91fc4ed57b13f3dda4f55741ee13681b98ec67d0f4e763f17fcdf28f5a7a5fb3dc87d3fe8eed2f6e7b46dc6760fad3d73d97ee7feabb69eb4f663e81b7deb4f64f42689dc175a7f2784b76fb83eb4f5473eee5fa7fd1cfc9ed1b44eeb368dd55ec57d2f34eda7aabf31d27b3eda7ecf36b3d9cc97d3ffd16d1bf2bd99c8bd24dc1f52f4afe471feea3753d84ec4ed5fb59d48dcfecf7a938b3b3ff89da5ecc7a7392fb2ff49dc1ed5fa7dd49c7fb91dc9ee43a7fa134f7527f53d97fd66cf7a73f9fea5eeabf59d3dd3db28da46e33699b (by decide +kernel))))))))))))))
    (s 124 (s 137 (s 98 (s 84 (k 6 9 0x1c750b0b7eb3e9fd45fbaf50f671f49ebae44da4f633e79a33a85b45eb0fd13781b2ad9c7517e9f917a8bd73da1661d9f6ce3b07a53ea3dabfc1ea1d29faadb0f53fa9fd61d83b3adcbf50f675d50fca6e7b709b (by decide +kernel))
    (s 69 (k 8 13 0xa6ec87edba7df92d95750b25ecbfa85f98fc2697ecc7e4b25ece367bd2cfc7f473e5994ba7fb39c65b43ea7e16faef5cb066e63f098e363df9eec664fe9c7e6368d90b6a1b98ed77dfb24f57767dda6ec87e636e5b24f8d769bf33f57c85b40de0f4ff3efd27b179d76abd98f9c7cb7a7db95e96fc936abd31e9c655f9d74b764bb42da8ee1fa63f31ebef62f69fb24ea062ae92622da4ee0fa6fd1cda0655db96ceba93f3aebee4fdaae4bda26d6fa8d94b28f54b4bfcf7ecbd73db0e3adabf52f21761345fd8728ecc76ebd9dce792fe85d65d51947687b8feb964bc89f50e9cee0fb3bd92dbded57679b (by decide +kernel))
    (k 8 13 0x1e761fa67ba8d21d87cb1b3eeac63fea3643c79b87ec5e33dc7edcbb318f3a7db42da1f6aff31f44e927d87b1790f1e6eab6c3daffd1e97d2bf55ed4ee7b709b31fa375ef16f613733d7bc5bd24fa1684ddaed13f09d42f9f658da7ed0ba93d2cda8f51be79b2ce8c646fa1650d98fd0ba85d50d9f7547efbd49da26d3f67dd98e9f64ffb2ed0ba7bfa6ec5e42c93b75da06d5f679d2dea4fe7faff88724fc93679a63ea59036bbb2aea4fcf3a7dd44daaed13aabf27dabf5d7e93d98fcbf6136a5947673d49ec1fe2348ee1fb338674c684c89b55d98ece3a7dd55c89b2afac7597a89b24dcbf647227547685d44cabb27da2754332fd13a7df55dc7ed3f697b (by decide +kernel))))
    (s 100 (s 84 (k 6 9 0x109d9efc963cec268afc769ed25883751d4aecbf6a371db97ed67e2bf41b92c71ba6ecf62aea17cfb486d3bb2faebb51da1fd96d0b71db38ea36abeceeb6c7db42ea1fe7bf3ba97e9dd99dc76e4b761b (by decide +kernel))
    (s 70 (k 6 9 0x22ba8bf6aeb2f693f15b53ea4e31fa9f62f68bd20f9e63adc96d5f675d2de957edbf1f90f725d3afa1e75dbf760f18fcaba8590f6b3b4bd9e76634264aec5657ed2fe67496e3b6a3b (by decide +kernel))
    (k 8 13 0x93d92ec5645dc7764b5d7ea3b1df84c85b9ded57e4b18f5efa8bb25da1f567715b51dc8f687527e13b3db42eb5698dabf44bf8dfa6e81642dcc7d731f692da77557b43ba4fd0f50beabfb2fcc6d57a9f8e7a51f45da77d5f2af52f725b2add27547b65f98dd9752fab9d51dd26e9baab947f41b92d9c6e4f733da8c79f51f9c7677f51f42dcf750bf21b97e9c7eb3e71d5cd51baced06eabf55d93eceeb6da8f667f27ab3775d4bfa1f677226d73749b8ada5f4e3e798abaaff6cd3ddb4d3fda9fa2f677761bcad9f6e77a9dd99dd87e3b749d38fabf67b1f6d73725b7edbaf51fea7d3cfc9762b1c6e3ba8ff42da2ed13a73f3be9cfebf21f4f7e7391f6ebb61ea1fd0baabb92e997caba95d98da16ca3731d8bc6fd55da26d1769db47ed3751366fd35f95f53b23e3cda16d5f6b7b (by decide +kernel))))
    (s 92 (s 146 (s 147 (k 7 14 0x61e9d68bd49fa4ecbe9ed8f7623e7bd51ce59cf6f7d6deda6e9724ee9b65bd6dfabfca3a55d22c958b36e7d4ef996ca7a71b38e8c6dd7a7ff4ee9eecbb765b49ed5f65f4f6c63a8dd4ac75ad36dbdd1dd26d57a77f97ea4ed47aafbadd9cedef19ee9ba59d4ed9c757f69dd97f9cfd3f2af547e979fba7193b749ba9ec5eb2da4ee231c76cbe59d4fda77dcf741d4fea8ed3fa8dd4ec5bb6ddabef0b769d6eee0769765db73ec4658dd37e9bb71a7b711db2ed2e8fc93b4fea77dcf68dd2dfb6fd472bee8376bb (by decide +kernel))
    (s 165 (k 6 13 0xafd4eea8e5ffd3753b24fcff6af8efea3d9dedd6e77b69f9eda2ed47a9d95f27ee3368bda0edd7ce368d9cfae7da6dc5e3fdd0ed3ba6fd46cafb5bda4f57fe8bf5dfa2f547677d8bea574a369992769db7edc7f4eba7ff4fd1f927673da0ea36d5f6a9b (by decide +kernel))
    (k 8 16 0x13ba73d65cbbba3ecbe9dcafb45eb6fd6f1676a7b1fb3ddac7553adbb5bc73b47eade4cec5ea6d43b7ec93ba6ea774eb6c3b4eeaef6cbafbb46eb2ecff73dd65ea5ed5f2a65bd3bd65d3da33723da9cbbfa1dd5ed97b55f5bed36eafb11ba1ed96d2369dd9ed19f21eb2f4b371fa876ebb39eb2e7ed99ed53b57fb8faa76d36a9d7eda768edcfed53af7f2eea961edb6f517467e9bb2f8cff43b5dfd8f4e3467d2f677d3aeceea6c93b54d956ecbacbb0fe97d9fdd8e7eda2f633ea9947b3bfa1ca98876e5b37ea5e3bfd2770f1bfecbb3b9f769792769fd8cfade73da76e6767dd3ad81fa6d65d43fcefd6fa7596fab1ba6dda6e3fb5fa5fa67f9fdd36b0dd97527eb793faaffafddd753bf57fb1d43ba0d9bf6331d7d17a7f8efe51d3ac7bf7ec93b38da5f5631f6d2ba5592ff3bd57da36e93715b (by decide +kernel))))
    (s 138 (k 8 12 0x52f6cbb2fa87723d57ea1f59772fba8dabf6bff65dbded768fdb2ea1dd06e5fb43f5bccbf57d4db43ecbfd97eafa57b65a77665d2aeac6e77a75b49fa7f56f2bec7ba65d48db2ee9b719bb2ec6757725e65dc7e57ecbf553675b45ecbfe83e75d97fade57dd7ee3bb43da0dcae55dcbf667b2fa876b7997e9fd8cfade97fabee9b719d8cecbed57a89d55fa1f63f24eca36fdba0ea27e1fef7a8773bbaad9c752fa55f44f9d74e368da47b3baa36b799772bdaffd1fd2ba8daeba89bacd1fd49fa9649ea9644dd96e776fdb93ecce43e9c699cbbb2deaaeaaed363ef9c61eda8ecefa59d3af9bf517e51b49da76e87749b (by decide +kernel))
    (s 82 (k 6 9 0x7dd3fecc6e3ba95fb2e997d17655d38f9deecbb558abf11b5ddd7765fa65d49fd76e33743d8ed927c7b28ee33b1da0f3f624f9df4e3efdd98d9df533446cab697b (by decide +kernel))
    (s 74 (k 6 11 0x87da8fa3648ca99cb5274ab73dfa1ec8e54eccee7bf49927aa9f3fd55b37ecbeabec7ee93557dfb711ba8eb965beabf4cb55f52f227cab6abd48dbf6eab743d93fa4750fa9db5bdd96e63743d3afaa7d2fabb9533f6ea3b3193b71db (by decide +kernel))
    (k 8 11 0x3be947517693f21e8f7d47655d4fc97b2aea5fcfb6cbd45f9c75fb157d2f699b84eade33ea2eaefa2f597e93d7bd956e3372fdacfc67e3fb31b7eda46d17b2fd97e96f4cb576e876a3b38f96f633ebbda1d9fed17b19f3fd2fd8cfabecab66fd49fa7e8cfb9f513edbd43da9f4dfe93ba1da8f53fe51d49dc46d53675b3feb0f50f2a6e6fb07a874cf513526e67acbf38fa1f4e3a398bb226e9375dbabecffe77b33b8bed0eeafb0fa6726753f0b6cdf4beeab733d83fd0e3ee8b6cc7a5d953a89b3ecafd99eceed17acbb48d9bee0fb4395352ee7b719b99eccf4c7733d93d9fe44fd374ab49f4dfe55a33693d3fda46e77b57a5f4cf6cb717d43eb2eebb719f93c8bda6e9eee9ba93ba1d9c6e636e5b (by decide +kernel))))))
    (s 97 (s 114 (k 8 12 0x98ea2f4c76ffd5fd31fa6dc8761f4eee93b4dfa4ed4eaadca6e67b0fa1fa8bf3cdc3f5efe8fd87c8bb48dccf61f28fe1fa8bb31db576875574fb6a5acba879171e6ebbb31f52c89b9fec3e48d9c6e3367dd92fc4688ea26d034ff67fb3da4b711923711d40fd46df7abba7fa7bb48ec3f51770fd1fdceed77a93d2cf9be7bdcce94dccf54722e31dd0ecff73dd87fcaf4ff69fd49c7f93b70fda1f9e6a4faaf66fb4db88da2ee4f687d99e9bed27f3bd8af98f677466d27b29ba1da4767bb4d90b77fd9fed2ee77725baaed36bfec96e236a9b (by decide +kernel))
    (k 7 12 0x47ea1f4ffe81b38eade48dd4f61349fe33b118ef1e7cff6a3b25ec9e45fade3ee9c7d17a91b3fea06d2769db45e9fe3fea7ea5fd9761fe87f37da4ed0fa9f89fb09d3cdcfee23691d50daa6d03b11d45da47527a71b8cdade48ecff50ff11b3fda8764ff25da5fcce87d09d31d0fd45dd0ee4f1c6ccba89a67b47f88c79b3fda8ed23a75d93cb794368593b6ddb48ea1f4f3e9196f677d3fda1f4f3a77b84e9e63ffc27687f0fb31da8ee3ba7fd59fd0fe2b6b3d3ffc96d3b6b1b (by decide +kernel)))
    (s 93 (s 88 (k 7 12 0x49e9df53b68fd4bc77f3cd9df49be91b52eb968ced47e93456e7fb19a7b297693725b46dcbf5f7f57d37dc5769be73d43dc3ecefe77d3dc95b5bd8f74f321f63be95f2ad9df657456ea3e49d2cc87f4cc87d92f916cabea5d8ac81b8bea4fcef73fba6ec57e13725d91ec47ea3725d8bfd0edcb67fb (by decide +kernel))
    (s 114 (k 7 11 0x133d3cfcbf503e93f98fcbf4dff23f52da2f5b7ebfd90fa8e3ddcbf697b09903ebfb49dd0ece3743d3dfa0618ec8e52da4e99ec8754b723d84da66cff679d52ec66e534ff68758e38d57d65c79b8be9674e30f6d43731b7bea97e33f43d50d49b8ad967463e798abf4bd50ed26ec34c6e4b68db20ea376dba8df49c5bb99c55b91ea4fe136a9b (by decide +kernel))
    (s 108 (k 7 11 0x111d7dec4643dcff63bb0fb55dcbf493a8bf5fdc7761f693b49e9c7533723d43c8bd4cdcef6cbb23a7ff17b49dd0ecff671d38e9ced23aa5b32e95648fc7764b4574a36cbd3ad9c6d27725db2fa1f4e32ce4ac73b4cdbf6e3ba77f45ec56ce3a95b46da5750fe6f8e3a55923a55f46d15b2eea364adc9763be75b49daa6d1ba6fd92dc87523a71b3cea1ecef687d4cd31f65eb2f6bb729b3ced97d4b74bd3cd4bd99c6fb55d25ba4e9e7ccba91b94e95638dc56d176b7b (by decide +kernel))
    (k 8 15 0x55d57ec4648d967e1316f5672bfe67acbb88c6fb48ea4fd27b33d8ad2ff65dc46c2da2f533e4db45ec2753b681bc2ea6629ec2637c79b9decc764b45ed0368db37ec8fe67b11f8bdcef52767fba1da97517a55f3fea3657dacf4eba8bb2afa4ed3366fda5d49dc0d957d4b1e6e336afd49c71d32c739f7a6f997785b57ea4e37ea5665d8cecffa8bd2ef9ce57da37523a73b88d9df52b32ecf36b7b5bed87683edbd91d3db87ed5fe5f66fb57f96f4df21fe13246a0ecf62adc46d03a87f3ac75d46d97750fe759331bed276a9b52e8f753b50ed4ba65d8bfa4ec7be7fb46cd5d52ca5d38dc8f647aa5b3fdd7767b44754b675d99fc3e6dda36ce7b119972decf367fd46cb7943731d9eca590faaba4b68bd43f9be43e9bfd1b687d88ec5ecff743b52ec66d2368dd57f9bf50fe93b57e9474b7a71b49da56e2fa93d43dc96d536ddb (by decide +kernel)))))
    (s 101 (s 108 (k 6 10 0x4cec8f50ff3ff49dd4751b68bd94ebdfdffe93b55d1ddbafc5646dacf50fe999efb31d91d3fb49d9fee8773fd4bf9ff677f3ff8eecde51cffb49dbf6e6fa77a7ff2f9d7f2fd99fd2f6abb15a6f73fb45dc5755f6b7b (by decide +kernel))
    (k 8 13 0x14bd98ecdee7ff2f96feb3d91ea7ed3fb3fb4ae9afe6fa63f3fd9e7cc7b37f37c91b5bd9e7647b3fadbe99f2adcc68cdabecfbaa1f43e9e6cfff1fd3cea1e7fd1fa9768db51dbef64718f63feabb48ea17ce3f19b49ebee49ea1ea5fc8ecff695d48ea2ecf352fd3fb33b46da674ffa8591327fcffa99b8cd9e76d7f2393ff4bf3fea7fe7f68db44ea669becdf69773f8ff695d3cfa8690daded5f725d9ffd4646fc7751b59648ec96e33697b6ed98f47b4f7eabb15a336f7d84c85f50d25d8ac79b3ffc5751b6a3b58da2f54724755ff33d4bca3927a5dd4cda46ce3721d4bf9e657ea66ccfa89927246cab719b4fecc7d33a55b9fea4fd23733db7c938aba97f4cdd46d27b43b3fdd47523467e5355f63ff4bf48ecfed23b33b98dd276bfb6df98dcffe87a99db0d9f74f3526e97725b3cea4694ed0eea3456d1b6e5b (by decide +kernel)))
    (s 95 (s 88 (k 5 7 0x75eace92ec5764b49ee1faeb96f67f93b679d2af9ef533a93bb6ec7e49c63b93da4f4ff697b (by decide +kernel))
    (s 108 (k 7 10 0x11fa8b8c7e8bd3fc87b75fcbf64bb1dfa1ec7e98daa7663b17f3fd957df768bb43e957e4bf21d98c95b59da66cffb43f7ecb78eba7ff31c89a97b43fa5ec5ee87b3bb38da8ed17aa38ff50fe4f3eed2771fd49cb7a3fa89f9ffbf6ce7af7a4be9db3cec9e7efc9f663efdf39ea26a1d9c6d476abb (by decide +kernel))
    (k 8 13 0xabd7bc71f49ebdea6ecc7d5749ee436b7d50e9f7527719b87da4f5671fed27a99d2add1f503a93b40eacee336afb21ec27557b1fb93dc9f62fe7fb51dc3f517e7dd94ec26d13a9394b6a3b49ea07cf310f51725e44da4f61fe8bf4fea5ecf3156cfba93f87fa2fd27a97b49e9f652ca3b38dc66d17a979b7eab93fa9db4bea5f4ab69dd4bc71b49dc9ed17a8f8fbe878afaa3f4fdaa6d4ba7dd40c93b3fdb96eafa9dd8ff9cfeaff27b4eea5e93cafa4369dd49ed36d27b2fb87da075532cee43aabb87ec9e3fcabd4fea963bd99753b24ece36a99476ddb (by decide +kernel))))
    (k 6 8 0x3be9ff54370fd97c93b8fec7f4ef679d39eb6ed67286d1ba93b54dc7f50fa7fd90d9c7663677d92c91b50da4e4eda8761fb218f365dd4ec91b50ec276971e6dd76afb (by decide +kernel)))))))))
    (s 125 (s 136 (s 159 (k 7 11 0xb1edf7e8358764b596e4bb21a9b72bd63eb0fecf73bd97dd56eabac5997b95bb1eb568ced56d2373db2afb6f67b48feb3b3df6afcef6ab72fbaedd3f69bb59b27ec96e87aa9a57f55b8adcdf64b37764b14ee4bab1f39d9ff687f1995330ed63b25facc7d98b685b (by decide +kernel))
    (s 87 (k 5 8 0x26fadbda9dcbf58bb3bb97ecde9cd21aa7693b49ee0f65f6a3b54eb1690fb17673723b (by decide +kernel))
    (k 8 13 0xbbd9bec3ee87b25953b3db90dd57687eb7a7373ddb2fd66a6d33ba3eaefd8bb33d55fc8f52f6c7b9eeaeee9f6c5d54eb0ee57eb9d5bd33b61eb1690db175874afd2fac5f90daaf667655b90eade95eb0ecf370fb39ea1699fb1fe67a97b9ceb1fd97ab7a67679b4fdd8ec8fa7396fac5a437399d7adddb9d39d2afd76a9dc3ed276ebd9de91fe7343ed4773dd8ed47dc4dd6766fea1d9edd7ee7bb19b99db17677f3798fb43f8adb1f67375fd5bfa3e4fd33b5ceb169dfa8fd6fa73a0fab7927753b8eeadfe43b2b96f57eeb3b17b63eb1642ea8ed274eee8773ddacd33b87de1ed77b47d99dd0f643ec7f6deae6d4bb21f62dc3ed47b47d99da7eec768bb61ed7f67be73ba0ed3ee57f37a7bb53f8eed0ece74bee7ba7dd97d55f38dce6ec3b1dd65fae68cdb1767b733ba7ed8691fac768fa71f51fac7563a97b2adaa65cdcaee2b751b (by decide +kernel))))
    (s 138 (k 8 12 0x93d99c93d49edfed4f2876c36d5b94ecdfe8fb61a67eb7b90ecffe47b3bbabeccee336cbb8bed97d47b0fa77751f95ed36e7fb23f65da87677abff49da4f54f73bd93ed36d7373fd91fcce65dc66e6fac7f9beaae99ed96d27737d50dcff54fabbb5fcd9b9becce65dd86e53b5bf4ad41dabfc3f677693b9becce65dbff68f4ae5fed2e94db66eab743b6dec5ea5d65d50fb2e6cd47bb0fb6768ff43d49fc5ed87a9395f4cf6bff43b23719db2dc6759773bbaad9e74b3a93f58fd0f5271c6e53b43f61c79bb6da8767732e49eb66ec7b3f97fa9db58d9f6d5facbd47d83f58dde767feafa976cbd58d21b48d9c75231675231f665cb1b5cdd36ecfb43f51ebffe87f23b9deb6feafb5fa87486e6f693d5beabedb324f573f65f9ddc9ee83725b (by decide +kernel))
    (s 140 (s 101 (k 7 11 0x163ac3db1fac76a773db83fb6f527ab1a4be91f9edc8eeafaafd75dd4f5d7246e5f73bd98fc1fe87abbd75c93ba6eb176bb6a3b97dd2ee63b23f92ecbee43751d45ea67d4727e32f9ff6af757d97d55f92c91bafdd3f517b2fb91ecfed0ff43d6dfcbe94d96ed17a55a4b2e7ceb733b (by decide +kernel))
    (k 8 14 0x2ef6bb397eafb55acb55f677b55b3ded96dcb693b42c93d61ea7769bea1b9fea1feafa8bd9ddafed276d5bb6de3f6d3f4df61ec86d5fa93fa5dcce99ed1f60f52ed63b4bfb0dc9f6dba91a9774db51edd64ecbfd61c93b57c5dbc8dc8e9dfd1f667f75d97fd2eedbaa5a7f73fd49fabeaadd4f57fe93d61ddb7cfbe93d42cb1f48dc769eda774ab246a6dd5ee43b3bf3cee06e3b2bf4f3e55f42ca5bb2dc96e4bae5f91eb1ed63a7df62dcff587eb7aafe93b62eabed4f675d43fccf563b3fb31dc9f687f33acb6a3d31fa8f553733d38fd97e9ba89b45dceee5fb4dd3adcef67f496d5f6b9b (by decide +kernel)))
    (s 139 (k 8 12 0x27fac5da6da4fd474bfeabaa7f9cdcc74e3ebff51ec8662da86e43a9fa4728ea6ec97e4fb21a636a1b9cec86b6ed4e9bd27da1da975734fee4b6b9d37ec9fd7f731b49dd96e9bb43f94d43d5dfa97cf3b2197750f57f765b98dd2f517a99f63daffe7fb3fd98d9fee7fb4badbf61f54dce769bb31b63c93d98ed96d7f727b92db66d8bb61d51d6dfa5dd0f527f69f93dc9f6ebb47f63fd0ed8fb4bd5fcaf9476c5b9cdc97593e7dd54dce754bf25f57ea4fd47497edb6c5b51ec9eedbac5fa6d0ffb8ed37e4f743b90dd0f52bb3faa3731b9ceb27d7324fe73b25947739daaed46e4f50ee3b73bb (by decide +kernel))
    (k 8 14 0xa5edd750baa1b3cdb2f517693d50c9db93ecf7d97b3df98dd4f587ac7d3fd53b62db0f553765d5bfd5f6771f7d4b316e67757d9dd5fd4ddc8f53fa7df65fabeb1daff6776c5b5bd39b99ee27677aaffa9fdb6d2773bd51dd2ee7fb4bd98dd7febfb41b98eafe6cfcbed27b2bacfb71a9bf91b4ce9e6b8fcfeb2dd6f57fb57b9cdceee4f725b83db1f677f43f9ded86d4bf6dd2afce76c3296d8b75dfacea9eb0fb76a6da575cbaa7f3eda575cb246e7b74fda6d3d96fb4fdc0dabece3b39f62fdb7d7fac3927a71f9bcc5baaddd765f4f6e776bbd5fcd9b94da176ebf3df9deabeaadcdf6cbb65d52dd86ebfb65f42fcf6e736a7d61fd976cbaabb49db77543677d5cea2ed3b31eaeed96ea3b55b9ddd0ee3b70fb (by decide +kernel))))))
    (s 117 (s 143 (s 98 (k 6 9 0x87d51d2fa5fb3dd97fa4ee93a63f58e9e7e7b72ff43dc8f557709b51ece645ea1e51fd0ee77f23a1f64dd4df9ef64bf4bf91da4e90ed2eafed7f55722ecef4e6d47717b (by decide +kernel))
    (s 92 (k 7 10 0x1fbb3fd9eea2ee336a3da1f96f623e93f54d9d6dfbaabdafecbfeeb709b9efcc64ad95768350f65f22752fa558e3749b8cda96ebfaabd9dda9752be9dd51dbf7db7aaba87749bafec9e6deaaea1dd06e2b743d99cdbd93ddef683f43da4db6f6474eee87aabb8ada8f55352fe2f725b (by decide +kernel))
    (k 8 13 0xaaec963cf8f69feabeaeda9764ba91b2adcbf647eaff8ada376434be8bdd1f6bbb5ffa1d2fb84dcbf633f27957aa7a876b1b4bed8fe67eafd9cdcfea1ec26e33b43a2b72fd4fd11f6cda57647a9ba13743d97ec66d0ff19d9ddc56d636cbb38ea56a1ec96d57b0fb93eaafe2b64dd2aea7693c95b58dafeeb3b41f97ed0eacfc76eabeb1da5d6df9debf7e8728f4f3e41bacdd26e97b23f51ec8eafda6fe7bb2ff54db57557b55b9ed43b84dcf75abb39bb2ea8f6476b3d8eea8ee77671d4dcabba1dc3ee73b39d97d5fb4dfd2f6dbf55a4bea9b32ec77e73557d0fb21d59da8e92dbf6e2f6c9b (by decide +kernel))))
    (s 149 (k 8 12 0x447693327573527687ebbb3ddb1753760f69bb53b5dda4ed4ba93d5cdb1769bf19b8ace7b9fec47d632fe49ea8e5cdb6ecf7a87da1dac74874fe4ec93b5dfc676aff6fd43fd0ed676c9d5cea1f687f19b2365db21e9dfd2719e40c89ba6ece6d4773bb58ea7f68ff3ba93f0f99370fd92ec46e23b47f9dd15b5cdb1693db2f5774766aecffe43b0fb9eda57563ecbac3eb1d9dfae6ea3f0fda7d4fd65db269ded7e5cdd26e2b723b49ed2753768ff92ecee98ed26d47659d3ced26eabb5ff88da37553366d4bb49f8aec47d2b6b1b5ddc9750fa67d49fcbed7773bd45ea1f54332652e9c6cef749b51db16d3fab193fb2fba3ec8f677693d64da8ed73717b (by decide +kernel))
    (s 152 (k 6 10 0x24f527a87b97fb17e13f27d92eaee57e9de62dce6e4bac9d9cda56d8bb39facdd7755fb5df6afa076cbec5b9cdadf58bea1d57cd5ba6dd8f67fb53bb2fcee55fadf6cbf53f9bdc96e43753db1ea4ee6febbd49d27d64fae651db9ee5f717b (by decide +kernel))
    (k 8 12 0x537687487cf7b49f39e9d652c93d8adae6e5f743d9deaceb7da9e5cea4ee6f73bd9de997eabeb9fa9ecff69760ee9372fb49eb17dab4ded73ab3973b99f27dd57573e65b48d33b8bdac758ff43d5fdd9754bedbd55d3bf49d15b5cdd3766f24f54f6c5b93dae754bed594bad5f8bdae7597e8fda1dd27d97ab1a5fab9ba8dc56e47671d5cfd27d6fb43a67abfdc3da2ed93ab993b743da3c8fd5fd3bba4da7f697e9dda5fa8edb3b3bdbadd0ee83715b5cea2fe9bb53fa6ed0ee7f711bb1ed2767b4f751beb9f54dd0e9fdd1f6ebb43fa0dd268adc8ee77b27a6fb23a73685d93cabd91d67f9cda8ec9fb53f9ffce655fd8f54bb6d96ff65fa9dcdee436afd59ed3ee9faafa6f74fdb1cc5d5bcafb9cdd2752b24f56f73fba5da4f5475276c7b5bb49fa8ea5dd2f593a93f6cd63b9bdcbee2f725b (by decide +kernel)))))
    (s 109 (s 135 (k 8 12 0x155d42d1df6aec86ea3b3bdb6dca6ea7ac3a23b33b93dae769b52697fa4f55fb21b94d3fba6ecbe5bea86c1db57527737b9eea4f66f6d5f7ec93d50d73fa4d2fba5dc57523b53b49fa4f573ebb94772ff5dea4feffe71f2aea966eda4f66f6d5b9ddd775cbefda2bb558e3ebbaffb55f9dfa8f6c76b9b97db776cbb37b6adccee33653d9ed3bd51dd4fe6748e57ea4fd2bae5aa76bfb9ded27667f23a2b6b9b55ecef6b74f75bb6a3b93eafece7b53f43ecced6f6d5b99ec9fd8febfa7371fb49ecefea3b3fa236a9d8ccddb8ceac6d3bb37d54da4f553e73b37e9ef50f68f977693d50c71a9337651db0ee33a79967a49d7ee9ee2ada4ed2f727d4eda1f5bb2a6d7f693d51d19faaea8f6a3aa9b8adc46d7372bb (by decide +kernel))
    (k 7 12 0x267ab9947ec3db6eac65ddc975736c3d8ceaeed63456e47755d3eed66aeed26eab396d23aafaabb39d3cdd7fd5728ed1bb59f2ac91adba919cb6b198f6b9a3f6a9da1d23da1ec7ee7f6b9d93da8f52f31e27eb0ed47aa9973733b92dd0f693f6193bb43d9ddcbed3fb4995faa3973727b49ecbfd73b27fa1dcbf55ff23b8cdaa7693b23bacec97547f3bba1dcef687ecbb9dea8e91c5bd51fd0ed7371fb8cea464bfa8e46ecef65f6bbba1ea7654d4dd48da8e5cdcaee2b6f7b (by decide +kernel)))
    (s 145 (s 97 (k 7 12 0xefb15f9de9dfcff715d55ec46d3f6abd88fd0f693a7f953456e4b73fb42eb2e8cea8f6af6cba97aa3fa1dd5f50be77d51fa86d9757eceb6c5d4dcf7d9ed3ff92fd0e8cdaaee33b15a536ffb9fec9e43ecef56373d977729d7ffa8edcf69bda4fd0f6734469edc3ed37a79dabec26d8b6c5d3cfc3f6a3765b4fec96e13ac5fb2d25aeb749d9cd39d92dac6d37b49d87daaf53727edef68fd4df9de4fc91d4df9de5ddc9f50bb119376c7b87eb9e92ecee88daa6e7b707b (by decide +kernel))
    (s 101 (k 8 11 0x2afb339234af6334fed23b2fb5dfcf750fa99a5f697ba5ec7fc9fa87a5f6a3b3cea9fe7fe43f8ced8eec7b1ff29fd2ee33a7998bb31a13757fa1eb9fe53427cd7b83f63ea7e8fd9e6e976a3b8eed7fd8b5d7697ea3d5cfa46b1d99f5ab52f50fe93b9fdc66d776ffb51eaef6a34974fbe939376c7d3efb16e736c5db3fce7eaf6c5da8c9bd6aca3d62da8f537ebbdafdd469edcc6d47a91d9cd1fd98ddb7d3767ddb6fdb76636c5b92d9e754727f55f6b3d5ddc66e97731daed3da7bb2fb9eec2698cc5b97ed5f6bbf31b5cd4fd92fb9648dc66e67707b (by decide +kernel))
    (s 93 (k 8 12 0x587573b49b9fec46e7fb159cf69bd9dea4fd5371d9ff6a1da7ecfe73dc5ee23b3bd88d11d73d51fb0dd0f61fef7a93715ba8ec76e23ad5d5ccc5d6ad6db87dcf6e576c5d7fce7a13f33d90d17b98dcff6a3b2fbb1fcff62373bd92fac7e9fb2fa6774fd58fcbe8adb9ee7fb2fd50dcff5ab52f4df4bed276ffb8cdaaf61faa5b38eb16e73b75b57ece761f6f7ba4ec663bea1fce3a9bba1cd5d4cdcc6e976d5d52c93da7ea96d4bb95b43dd7e98ea66e5f739d7bd33d99ed46e33695dabfcce7bd31bb2dcbf633f6dd98ddb76836b9dabd49f99dd7f537f4bd49cc5b9cdc96d53ab1d3cdc3f533655d6ac99f48dc976332e6d73a95d4cdcc6e7b707b (by decide +kernel))
    (k 8 13 0x9bd4dec6692da9f4f3b4bf84d1fba1dd6f63faa3b4fe94f6d7f1fb4ddc476336f7ba4ecf6a1fc3ee33a9b8e7e89d7be8d6e3f357e33b4bf38d9e6dbbaa3b92e917d63707b4dea1f56347ee23227663e85b9de9f750b6a5d46c4dd53c9bb8fd9e6cf3aa1d3be9e6cbf71fda1fc1e83ecc7ecb671b92ca3b2aedafcaba71b44fbdf4e3e77f3cda5ed8b70fd31f9e651fbdf62f4c7e133df64b41fe1325ed8b707d92ec1e63dce760f43ed3773dd83fc9ed93663d8cf9df5ffe63f38da8fe1fb19d92da3751318f527707b4bdae6e3fb19d8aec26a1dc7fcf76aba7bab1a67a77ba1ec6658fa16dff6a5d43f9efd5750fe1f6b1da4fa8f5ef496e0f6afd92fc1fe63b09a13affb7bd1dd9efd9750bf31bcbdc1f663f81b26dc27677b25a73f09a0f72bd83d0fb31daa763fa67f51daa753725ed5f39ed936b3b (by decide +kernel)))))
    (s 149 (s 97 (k 8 14 0xa6ed7e45ed1ed97f29da4daeea5fcfe8cfb9f597476d63b43f9cd15d90cd5f9cd4df7eece694d96766f376aaeb776436a3da4fae68add0edfb207547f39b9dda4ee43b3d947b3bfa4fc56e7bb39b7ec85b8aed27dbb28f69bb2991774dd94c93fabd95f517aa392773bb6adbf650dc67573ae7bc1fb9f683759da4fc57d47abbd58de0fe7fb59baadb1767b73bb45ecef50ff219776b9d38ca3b55daa74abec5f5cec56eb3b59d48db96e9b711b87dc9f64be93d5cd0ff88eafe87ec47e7b68bb54dac76bfb25fa6ea1e87dcf6d776bfd88fc9f667b279576bfa4b68bd54ca190b43ed47707b (by decide +kernel))
    (s 89 (k 7 13 0x51ebff5ef69dd8ce9fe55d43d45fa1ee77739da1fbfecffb43f51d17b87dbff667b07b7bccbbc3ea7629d4393ba7bb2aea2e43da1f61ff07b9dfa5756343fdcf6bfdb7e9ffe0f68ddc9c87d6ed49a2ba95ba1da8e87dc5ed97ad5f92ea6fe332c6dff6bbb7be9fea1ec3fd1767fd87cf7953707d2aec2683d0fb54ebded2f69fd92eb2e42cffb84ec5ed476c9b (by decide +kernel))
    (s 93 (s 123 (k 6 8 0xffd65faaf543673f43eaae9dfb2e50ca3b37ed46a5ec3ea1dc5763372ff54eae76336ffb9fecbe8afd47537b21baaed268adc3ee77693b (by decide +kernel))
    (s 131 (k 6 10 0x4ef6134bf51b4f699d3bd51dca6e63ad9daaea96a4dce6e2f6b1da1f9ffd374ff683693d5ffcbe2afd5f503a799476e5b9cdb9758b536dabac58abf3db88dc5f5ff52f58babfd7edd8ed27749da5fa976736a3b99d25b (by decide +kernel))
    (s 135 (k 8 14 0x8bd7ef9c7eafb51a9b68bd90d9ff4ef45fd43affbabed5f4f7663f55d9ced57b2fd2edc5f4f7ee7a73aabb3cdcf7643f15aebf39d55ea86bada2ecf3b6df3becefd0fea5bacd51ba6eb9fe5f4fee93aab957b3db84d98ee13b6ddacd51fa4cd9a2f65fd58ed27613677b29d59d88fb663dfc5eeabb3da73f51aaf54ed57673ba1dac7557a8fb6cec5e73d43b99dc5f5571c750fe5d93bb39b9ddc574f3f09a236abd50da8ee7babffa4eae643dc5f6772369decf6e77a55f9de94ea1f95752b1eed177098efaa393b791b23dc575ab2a7eabad5a2fb3ba2b743b84eb16cbb677d51d09d97dd475b31ef62bf09d3fdd26e2f6d9da4cffb39dc276ebf53d58ec46cab74da13a91933a918ab73db62ebf6e73693b (by decide +kernel))
    (k 6 7 0xa1e98fd7fa93b97eaff65fe93ba5dcce49ecee9ceb66e2ff2fd92d61daad4bf7edc76ec7aa3927b3fb50ea4f54722e65dd2ee336ffb (by decide +kernel)))))
    (k 6 11 0x13dd99fa5fe5fb43d45c91d97da4fd27a97b55ea8ee2b6f7b42e9e75aba8bb8cdaaf52b5d7d0b476e97ea3f7fdccf52fa47d38fcc7e5328ed8b69bd99ea5fe13b09d50dcc651db16e7b74bd51fbf6d27b33a23753d4bea4ee6752f66728ee4b707b (by decide +kernel)))))
    (s 153 (s 93 (k 7 11 0x4ff687f65da4dcff687f31ba6ed6fe43f17f8eca1d5bea4ee3b496dff765d6efd2697ecffd17557e77b15b5cdc3ee93ac5d9edcbf653743daac7fd47ce7d27dbf75ff749b47eb9f557566e63717baceaaf6937319cbec5a77b4ffa7ea3ea4da8f663765b9ded2feb34be65f91f6af297e93755b87ecefe5f4f6e336a5d8cfcff677f6fd4bd47bb3dcef56fb4db8cebf65cdcf6d63a9bd51c4ff4ec97b97dd3f65f52ee4b707b (by decide +kernel))
    (k 8 11 0x29bb21f8afa8f53b4c7e7fb3df92dc76e13a4fd88fc96ea7aabf8cdbded43b3bd51e93fd232aee236b9d7edaaf63b50ee33f0fbabed27d47b65f48ecf6dbb6a3d52fae6e33eabd87eceedefb4db87ecefe7b727b7bea8f5cf6a3d7bea76d57725b83dcbf517efdd59ed0edcbb19b51db1758ba8bfa0d3db97c97b9dea4e62eaaed57b4fda1db1692daaf52fa4fb61ea4e32da468cdaaf63ff09b7bdd2758bae7a7b687d45faaf613f3dfbdecc6d8b731d9dfbf6e3f691d45f9674fbf83d27edeee636c5b4becef63fea3b7edc96e5fac792fac7ab36a3db2e9c6d8faa3a77b99b27db1f6bbaa3babdcc6d33b5dd9ec89b72f9d7693f25b5cddc767bf55a4bf55d38fcef5176e5b48dc66e0f6cbb (by decide +kernel)))
    (k 8 14 0x25ec276e728ee97ac7d9bd9eecdfa8bfa9d1f92772ff7bfc7748fa9bda5d9cf4e7a87b9eec27cf36abb4dedcfe974bed8f739d7bfd5e73cc7d94ea4fd1774bb31e97f58f6abb8cec7ea5fcbed476ffb55ea8fd17b43f49dc7fe87b1ff8adbdfd17b4bf51fb1e7eed0e92da6f5572ce90eace37eac649daeecf3a8ba97ee78f3aabb51dc66dff77bd4dd3fd45dabe92ece7cffb5fa4bf1fa976b3b23ed2e92eb26d0ff25d8fce7ba5ec7fd576a3b9feb17dfb4bf62372fda5faef52f4fee3374bd9fd1fb49dc1ed7fb3f93bb49b9bed2688da7751faa3a23e91d45d8ff43d11fc1dd0f67baa9f51d11b9bea16cff743d94d219776a3d1dc89d9fda77567773d51fa8f50f50ed17693b8cdc3edefb3ff3bea8e9cdc97e7fb25f62ea8fdbbb49a7b70fb94dca75bba85f35fa8f527719b88c8fdaffa8f57f725b93dc1ed8773bb (by decide +kernel)))))))))
    (s 144 (s 135 (s 140 (s 139 (k 6 10 0x13fd44d65d92fa9e52da97693f53fb2eceed532ce5dfa8f517b65f49da47d8b6ebb5de9ef57724ee97eebd59c91db2fd36e776dbb (by decide +kernel))
    (k 8 13 0xb3db4d5fd9efcfed23b3dfabed269eec6edf74fee57536edbb49a7ff37ab36e5d4dd4f8fbb8dba1fd67e2bb13f52cbbd61d37f75d1bbabedb7ed3aeb94bf49b9cdd96cfba7dd59ebaeb2fa46e3775fd48eb76e8773dbb2ea8f6ff597e736a5d6cca1d61fcfe5dcb5b5dea4fd475fece3753d62d73db2db874e3eb7b58ec57e87749b48eb0fd63ac3a73b53f58d6fb52db0f56b677dc1fa966adb76cffaa1d5afaeeee7ac5b45eabe54cb596f6b1db7fd0eeebab5f52cd5b89dd36e7773bdc6d59f8afcdf6b3f49a93a93d4cdd2752730ebbda96e2b54f66ff499d7765ba4ed2ea4ee06ecbb4bfa1d63ba5ed26affabf5c3759baedbef57730e5deb6eed3ac5d51da4f587f77b93cb5d6efceed236d9da4ca7ac3b73a9336ed47adbf61cc7b52db5756b28fedfea7d8add66e9b72fb (by decide +kernel)))
    (s 146 (s 151 (k 6 8 0xa2eb2770730edffa8bd72d4df93dd5f623516df7753da2e9e6d5324f6a7e99b6ddd6f56feafd54fb16d8bb63b62edeea2c79d52d27ba9db175476bbd3dd5bd38fa565de9ce54dadee876ebb (by decide +kernel))
    (k 8 13 0x6deacf527ab3a7f76dda5fce6e2f73fd95cdb963b15d58fb6ee2f6c3d95fc16ebf73fd7dfbae55ea667dcb7b61d3fda2e9e6db773fda2ca5db2dc476dbb6dd9fdce6b2dc9f6936ebb9ced97e37717b50ecff577b13b8dd57b70ecafe936ffb64ece6a1eb86aded0f6ebe79b52dd26e0b753b63eb67ea7efbd5bd9e755330ee93adbb6deb2753b32770773fba4ed0ee0b71bd48fa96b2fcffdb3b1ba87717b50ec6fd53b3fbabfdef5c3b2bba4dbfee9b6c9d42fb2763f7119c3b49b52eb866cdb1752b2ce89fa975f775fb59ec4fe37b49d72d4db88ed1648c91da6faa6dd7745d48cb3b6cea96ea76b7b54ea97657f49bb2eacf5532cf657749b49dc4661dc4f627ac9d8ddaaf547b2bba4da16e57b2bd9cdaa649dbfed2fae1f52eb87c93f39b52ed3fd4bb39b3cdd175c32a6db7741b (by decide +kernel)))
    (s 143 (k 7 10 0x287b43d62fbaee2750f627f61d9ecc5f8ddd4ee87b29917aabf59d1bb5bdce755350e5bea8ea1edb7d2b2aee376a3d55d1bf64ea2f56f6c5d64c93f51dd276bbf69a2b2aee87713ba1ec9fd27aa9ba1eaae5fdaaf687f41f49eaa6d8b6ebb9dda4755faa9aa7ed5a732fee23a9bd9cda8fd8f6dbb (by decide +kernel))
    (s 137 (k 8 11 0x2bf67bec3db6eb6e9efaa7527f49ba0dc9ed53ab38efb49fa0dcfed53b6df70c85d57c8bf54cb5b9ddca756feb7d54dabf4f3b29f54d91ba6dadf553eddfbdeaa7d676c9d50cc5d2ceda7cabea9b48dd36e7b699db2ecf6a6db775674eeef7f45d91fcffe3bb59a7775fb54fd86dab6e1d9deb26ecbaa19876a9fb2ecefec3eb3d9dfc77d87b6db9edadee77b4dfa0ca9a534ef55f2869edb16e376d9da0faaf56bed9f9efd27557ad9f9edd06ea76a9d5dfb276bb506abdaef5b374dd8afabf683f5bba4dc8ed53a89d64dd376d3f59b23376db3b1dab332769b761b72ea2f58b699917ac39ab2a6d5fab7f54cc9b8eead7db373dba9ed37edff5bd72ed37edf67bba0d59db4edefe836bbd5bcb1b8add26e77743b (by decide +kernel))
    (s 149 (s 164 (k 7 11 0x2c76b3ebbd70db97587ea598b30f547ee1b44db1f5cbac3b61ec9ecf3763d9fca3987ea9b70eaef587387d77ac398b631b97dd3759332758776df93d7dda2ce1b61eaaf58f6c5b9cda1f54f3afe2ba8bd49db1f54f6c3ba9ecbf6b373b917e9bd4adaeed0fb3fd5dda9747f21645eaa649db0ecff741da2d63db7d3bb37ed4ed63a93d61dd7ed67743b (by decide +kernel))
    (k 8 12 0x15bd9dfd5ea2fa5f5d73af69775db51ed0e44eaa688dd0f527ec9d55dd4ed0ba938e3e89f52cc3bb6dd4f5873676735664adb6754f6b3d9dca7d61d9fee23ac7f4cfb1f5b375bd64da6ed93ac5b48ed77d87b15933a5fa5ff5bb53d4db9ded16d53761b9ceb663fc87d49c9bba2eca7dc36d5d49faa6e4fa9b9b328f4f3a9bf93ca5b54eb56e776c7b70ea4fe77ee1d97dafee23b6db07b3bfa2fa17d274e6d43a9bf94db0edbb6d9da1fc9e62c7da23aa9d5fdb1649ec4644f9e661db0f54f317dcb1f6edb6c3d61ec9ee53a99937739d94cc3f2adca754f316e37aa1d6adb175ab4a6d53691ba1ecefe8b73db (by decide +kernel)))
    (k 8 12 0xb3d59eaff52774bbbaeb56a9dd276a7ebbf97ed6f56fe87d5ddd0ee776ebba1eaefe37729d97d29d70d53b8dd59d4eea2fcaf759d35d83b50eaeed274eed87753db2eaa7677741b3cea96d53a97babea4fe7f1c7e87a8bf54cebb49ecdfd2f779b9fece69cecfea9ec765feaee97dd6ee876c7d8becfed77b2fb53dcbf5d7ab7b31fd4fd53ac5da9da4ed874bf5d7aa5a77743b9bdd86cf3ad9a87f43d97d98f687ea9d49dadee4fb4394bec7bb7ea7766f6c79876ddb6decee54c97d75d7ba4f4ded6faa9a7f227d2f54f563b43f9ddbaed2b6b7d75cc5d61cb7aa76d9d7fda9ee87aa9da9db1e44eb1e61db76e7b6fbb (by decide +kernel)))))))
    (s 130 (s 146 (k 7 12 0x40eaefd2f387e2fb65f49fa47d23a7bd48cbbb7fec6e4bdb86d27a91f58dc5f693f7dfa0eb0e9dfd26badbaf58b757d48fa9658d926e7367ddbaea96d0baa5f58da97503297563739b3cdbff6a7f65a9b3df6cbf39b9cea4753b6b1b4cddf75e7ad3d8bfbaee93659d42fcef5a7e9bd42dd86edb67df59ea8e4bce1b69ed27597b27b75dcbf64f49f6c747eca7eb7d43dbcee636c9b (by decide +kernel))
    (s 152 (k 8 13 0xa6ed4fe57f3bd49fc8feefb4fd5deafeea774dda4fa7ee57739b61ea6e5dcc5db0ea4fda772bb65eb87587693d69dceee5f6afd91fc8f6ef6bbd57fc8fea767fd93cc3b5deb2fe9bb3bba2edbf69b749b97dd0ee7fb49fa1f9efe2f785d49d2fda2eadeabdc7eea7b57f3bfa0753355e49daef6af34fcf7ec9d70e9efd33753b69ecbed9773bb4cedb7e93527587f2fb61ed7fefbf49f9cd97f53babbb63cf799772bb69ec5f67721624ea07d3330e49dce6d3bb81d3cc79d5dd4bb4eed5eda76cbb91dbfee5fa53d65fc9ee5fb4ddb3fa7ee8f26f5a759fe77596e4769bd8bc8bf63cc5b75da176a7a81fa4ed5f52bf65b8afd163cda8f5172263cc3db91ea57d3b61db32ea67c7ba418a7e87acba95b63c79bc4dd4f503e3df61ea16edb6f3b (by decide +kernel))
    (k 8 12 0x9ced66a6ecef5ff3aeacddb6d77a7ffafeb1fd63b2f97769bb58eb4ed33e77d65fdb665ed66e87b47d69dd16d936f7d9dfb2ebefb4f68b739bb0d9f75a7e9ff5dcc7a8bb43db6db26d8b4bf593e8bfa1ecfee5faa5d97ed16d636d3b79db175fb2975675bed8f4bf5e756e52fce77074a663d2fd5ddc8ee976bbd72cc7d3bdcfedff67fd4dd43f97ea7e97e97fe771f7d636d3b3eeb16e9bb57dbedcff68772f9c36f7ba4dc6f4f3af7b42ea1752b6b3f9bea5679fcfed3360754b56fe7f267eb7af3d9fdb26e8b761ba1ea9765ff69d29fceeda7effb65eb4e9dfc47da7b2fb97eb6ea1dbdee7fb45d44d9f752b34fd6367bd8afcfe4acafd43cb3b64dbcee9371fb (by decide +kernel))))
    (s 126 (s 100 (k 7 15 0x13bd4fe957e77a7db9decff53f689ba0da2762f67bd4fd59fb6ecaee2bb17bb4ec9e9ffcff707f179d76c5fc0ea7e75ecfec1fd07cfb697d3efd66eefa77f9ffdb76b32bed6b775bbae967557a61b4fda2f4f3e75883759f8adcef7131e76b3689d4fea5ed0bee1bb2dc4ee936b5d57eda662f9f6e7fa77f5afb87e83b3ba8fb81b62f9f6e2773dbb6ea5f567566d6bf65dacfc6ed8bb6dfa4ec7e4fdc5ee27b65f42fc76ec373bd9deda7e83717a2fa85fb0fcef68345e3eddb6d5fb49d54ed6ee27e97b32eacedc3725b (by decide +kernel))
    (s 98 (k 7 11 0x24f53f167cf31f752324767f689b54ecbf6336abab3b3ff97c9fb4bda075432bf5431e6ec3a89b52dc9f6a7e8fd93f9ef63f765b43e97f55324ed6f4bee77ab7f55ca9a37753d97c87a73a898f76b791fb1f957659d44c7dd9cea46d036a9927717b75daaf6774ff64bf5da57689d54d1bb52ecfe8bdbfed4bb49f48eb0ea4e966ce7a8194b1e6eefb6594bf49f88fa97503b3db9feaafe93741b44da2ed03b19f57e9f754b527e2376dd9ff9f7e93f41b44da7ed13a93f4bea7ed53713b (by decide +kernel))
    (k 8 13 0x28ea27d3325f50ba61d28da26d532665fdc77513ecbb4ceabf57fe89fa4da96d2fb41dabc77d4bc55b65ea76d136a992bf13f65ed2762773dbbadaff513f13f5fea96e7b596d2fb17a7fb39b9eeacf673699b3aea5fd53725b8aea07d23ec3d94ea86cf7a7bd3dea2eca3ab3b61da46d67b31a2faaff63daee4fd19d89facfe2b4c661da06cb36c3d16ed67d2349f70f68bb45eb6fd3fb13d45db0ee7f685d28fa1fce3a81b59d9d74e3a9fb4bdaa6e7fb3ba3ba97f2ff946ceb1174e3ea7d63da06cbfaa3a3ba97ba1cfbd7fcfbda1dc5e63daaed17a91d4ac6fd3dc8bb28fb2ed6f689bb6e98752f6b3a73aaff2ada4688ec4f55f781f2ceb86d234f6d17abff50fabea3ecbec2dcc6d336b5b (by decide +kernel))))
    (s 127 (s 140 (s 89 (k 6 10 0x65eaef527725f9decf65dc85d9df95e9fdc97e77b25d9fdc56d4b2c6d4bb13a7fb49bacecc665da5f5171f753b6bbf49dcff637286dab65fd89d37d2eea064cd13b50da1627ed4fcf7e99f4ced66e7ba99f98fb56d976b5b (by decide +kernel))
    (k 8 13 0x3175a7e93d5dda9754bb65b65ecffcaba85a9b725ba6eaef54b71bd98faef54b765b9decef4f774bd97dc56db3689d4cd15d4ce93fea767bd89daeee5fabfb65eb0ed6b749d5fea67d27663d61fa86eb3a81d9eea66e636cbb6ada2ece3ab1d69fc96e3f26f4abe9bd3edc8f67f1e7d4b749b3bfa67533ab19aba99fc0d956dabb3dd6afa66e6367bd4cfc57563691b65db0f56bf3bd44f9574f36b1b42da2f62b2c679e947563526df7aa7b52db66d8f73fda5fb2f6277239abac5957ab5b65ec4fe7fb4bb8ade074fb31f503e99a63723b2fdc5762bb3fb58ea66c0c55b63eb163eda3f5a7b3fb70da8756bed98f326698d9eed47ac5f8ac89b95eb1e44ea8662db675432d6d2f693d50cc7d5fea8ed13697d42ca18f36a7d63fb66d4b69fb6aec5649ecf767f6b5d91de07cab725d42cc5f3edc7f65fe93f61ead6d236a9b (by decide +kernel)))
    (s 142 (k 6 8 0x32f597a8bf9bda875a7acbb9bfc4ee37acba576cbd95fb0f553689d9fface5bdacf567ab7b54d5fb4aec4f68b6d3b9eda6759327f58f366eafaf3acfa8ba7375fbc2ec5697ea966cdb4ecf7af3d4fdb67eb3f1bd55eb2ee37a9f9b36c9b5aea66d6f731b (by decide +kernel))
    (s 139 (k 7 12 0x273b3ba73b37b79eb5689dce763f71bd62dbcf667a77d9fdd36ed3b39f52eccfde771fba4dadf58f5ef5a7761d9fdbcfd77abbd91db4f6a7ed9f7ddadf5c354f6ffee5f6ccd3bb2fceee736c7d62eb5756f733b44eb66a3d5fd99db4ee9b6d5d42cbbdb2fb66eb3b4d94371bb98daa75a7b1fb4cea97d671e75c3a99b3dd9e7553596dab4e766f2df69fad3bb4dac6e776a1d5dfc4fe27ae1d9ddb4ee93725b (by decide +kernel))
    (s 138 (k 7 10 0x2af69b4ef63fecbd9de94fd93731b79dd2f527ac9a77731f97dac74f3e95da2ecc63bda575976c9b92dcc7597eb1d9dfb27e4b731d79fccf593f25bafdbcf65f47fe77af3f9decbee63679d3ceb26e4b6d3b4ddcff65f47f5ab73bd45cc9f6acc7d6afc7ee93655d48fcef50bb45b64dc96d53725d6ae9c6d2b4976bfb25fa5ec4ecef73fb45fcdf67f3674ff4ced93aa9a4bf71b44ea3e65e9df5b368bb29d9d754b2c650db4edb3a8bf4aca99776b7b (by decide +kernel))
    (s 141 (k 8 13 0x113a9ff42ea864ffaa6edbf3bd69eaa69fdc4fd67b39a3f6b3d65fd76d97acbd9ffd4f677713b62eb676db72bba6dd86d8bac5d26d1fb44eb575676cbb65eb2f5b3387ea7ec5d3cfb2f5936e1d69d879b3759b9fdb2f597ab7b70fd3ed93ac9d64eaceabdb2769f791b5beb4e64eb674f7f57b5dce1b2cda574efeb3d65dd76e77765b5beb1689fb2e9dea8659eb2eeb36d5d65fce6ea7ab5f65ee1fecb6a5d5ac9fb6cdd36e636a9d62eaa64ae99fd531f662ecc6f4b6d3b5beadf52fac5bb7da2751732f52b667b62eaa6dcba85d44eb2ed8b67db62eade44fadf5871e6d8ba89f9cc81b5aea66e6376db59eb174ef67bd4ce9efcb3b75b64fa56db3689d4afb2edc373db98eb1669eb1662eceecef731da6ea5fe9bb31b70db27d0b6b7d4cfaa650da4770b1f669facfd97725b (by decide +kernel))
    (k 8 11 0x247b65d5bc7bf98d9f753b1ef4ff6a393f665dacea56da7eb3b5deacf53fa55b58ea7e4adb4eec36b7d59eaa6d47ab3f54fd86dab69ddabfb2767f765f9fedd6b2fd26defb3faebe95f6cead6e7b693db2fcf65bdcef5eff45d9fdd2f5c3a77f9fdd97e8b526d536f3b42eafe42ed27d536a3d5dd23d59db166adaa756752756bb3f90b6939176b7ba5ecffd6fed39a7ab3b69ea7ed9774db98eb4f52f386d63ad3f69eadecf3749f51ea1758b25ed3ba95997e51d33c59d8fea76a4d9f6cef6d3b64da7f56334fd3fab7b4cdd2752bb41b42eb26dab1df527507d3f25ed53725b (by decide +kernel)))))))
    (s 125 (s 140 (k 8 12 0x165db7ed2e4bd25b5ad3dfa1c93d50d53dbfdaef687f13b52eb169cfabf6bff43b24ece7e9bf43a4f6afd9efcfed4f753d9fecf7dcbf7db72ea4650db2ee476b7d37eb1eeffb4dfacc57b49ec9757f6c3b69ed37db732e58dd7f667ecbfa7dd3769bb53d52eb0eedf4e6e4b73fb9ddd3769bb3bd5dec8ea6d39bb2ddfee9bb43a27739db2f9ee57fa975772d66cda9eef3b53fb7ed86e7fa91a9b691d62fcefdd76d9da1ed4fec359769b73bb52dc96e2f6b5d5aed36cf7abff52eaeeecb759dabed3e9dd31b45ead6aedd9753fac5b48ed0feb32d6e9b6cbb5ded5e98fd2e5aed0e52ed2eebb6b7db2fcc7eafb27bb7ed66e9b6a7bb2ecefd6fae1f93ce1d45fb6e9ddd36e4b72fb (by decide +kernel))
    (s 139 (s 157 (k 7 9 0xa1ec4e91d59d62fabf58bf6fb2bdc4f6472ff5631efdc3ac5abb6a3b35d8d76c3ad3d98da26e4bad3d2bd53b8ed61d92cb1b52d98f5a731fec3abfb9ce9e7ef3a89b62d9eecff68bd52c99f92fb4f67ff31b5ffbaf513326e7fb25fbcea26dd7a899936a998b693b (by decide +kernel))
    (k 8 13 0x14fd64eb1653fb1f5bb743b4ce94e64ec8ee63731d5ffcff653f4df62da86d17ab78dfab5933ea9ac36bbd45faef56f731b54eb17e4b6a5d4cfa265ffa97533ea997773fd3dfc4f5136a998b693b9feaef66f689d5ad31b92ca9d62da86ecb693dacea9645d43b54cbbfa7ed0e63dc4f53faf3d63dcdecf7b2faa7ab198f743b4fecbe54dd86d7fa7f8f7b3ff5ffaee70daef527abfb69dc57517b65b4ada57513ec9f9fea264acbfb4fda676a7b43b93eaaed8f731b69eb1ea6fcbf58fb4dbc7da5754bf27d70c7bf5fd9ef66329663dd96e4b6d9b5aed37e7fb15b58ec57e27ad3b54d45d97db1f56b517e6f761b69ed17e731efd535375136c5b54ecffd7fac79b3f45b6ced36e4b711b (by decide +kernel)))
    (s 138 (k 7 12 0x257b2bd9fdbcfd6fb4ff6cecdee2373bd9ded5f677f79f8edc775874a6e8b6a9d50ca9d58c719435b6e3bac3af3759b6ceaa644d57d61eade93dd7f6ebea9d48dcdeef3741ba1dcdf66fb1df63ec8eef374dd79fd0f53f48edb365dd88fb0ea1ead68edaa6ec374fda7ed0ede7b4fdacfb0febbac9f8edd0ee77731b63ebcfdb3f45d64dd37d3baa9f6deadf6bf727b6deadf6bf737ba0da57563ac7b6cfa4f6e3f45fb2ecc6d936a9a77725b (by decide +kernel))
    (s 136 (k 8 12 0x287a89faceccf69ff5db5aead767f74dbc2dd37513e9996fa89f3aea27d5375df4ce9ef533e9f9b374db5ada6754bf37f9fd4dacb697d4cfd6767fea9b9dec8f53ff37b75ed0fd3f29f55372fb6cdd16ec3723d7bc859c3a8b96f57642d65b5bea27e87b1d9336918abe99d70daa65add3f54fb3fb91fce691ed9e45d3b9b3745b9edcff52f2474ab4a6d6bb79a27b3fd94c91da2d39b65dcf6d13693d9eea26cabb2fa53a9fb4bdaa6d8b67bd49faae5ffa97577741d4adcdf65f4bf57f69fba2ea7f5a750e52db1edb3e9fd69fa5e58fe0758fa9fa9b671f3de957d17e9f937586db3699b5decbfd8fa9fd62da5ed53725b (by decide +kernel))
    (k 7 12 0x237b3df99ed0e94d9ef55ff23b62eb67553496cffa77f61fa2f57fec3adf743b9ddcf7513ec99bbacbd6efd36d97ac3f9edca6d97b6df9ed4df92d4dd61eb76de7763d4ffafe57cdbba0dd5f55fac99e76afda1dc8ee4f723d72f9ffd5f57f67734eb0dd5f67718f5175be3fdb6f5b34ee47dd775a7b6fa53476d5f743b8dd3dd93fc6e79dcdeec3a89f3deb26dbbb57d6cc95d70f9c6b2dc96e83761d79ca9d6cfd0ee7bf23b54eb1766358665db2f52bed9f69eb26d53496e7773fb (by decide +kernel))))))
    (s 123 (s 138 (k 8 14 0x247acbd5fc79b13729d97dca753babbf3cdb56e63ac9f9deb2fdab6f3d65d49d9ddac6d27b3f917f13f61d9fecf3aab913a93b58cbfa4bac3b4aea7e98cc9b4bea4fd2baabb5fc71b95ecc679fcef527ecbb65ecee61d9fee4f71dd44ea4ed8fa9fb2ae9f63cc7dda6e956e93e89b58dbcf63fb43b9decbfe8714fe636c9b69daef65347f50ff2f9872ee3cda6ed3fb2bdacfa466ad9f76b7abb9abb3bb4beb57e77f1fb4fecaeeb3749b6aea06b3ea4ed7fa9fb6edb0f523f25b54dd0f69bb43f5deb2e89dd5f5972876ef75dd65ed36d6369fa57747ba3ed775e7ecbda6dcaeec3b5d9a7b97daefdcedb7b5fbacdd36a1dcbee87b49acfaafd5add36e47719b (by decide +kernel))
    (s 137 (s 79 (k 6 11 0x79ec47587f53d70fb1691eb4ecf767bd70ca3f45dd6ed67b3fda3ed4e93d9eed13aa7b92eb4ee23b5f8aba71a4f711d4bfa2662db17623ed3badda5f4f7447f376abb92eb4f5436c9d49dd5fdc3b25f8ceaa679dd26e57747d62fcdf58771bb (by decide +kernel))
    (s 84 (k 5 7 0x2ef69bb65da4db27de76b3d62c77d5dda1ee77b23d5dda4ecffa5fd9dd3fb5aeb1645fa26d17b1b9676c3b (by decide +kernel))
    (k 8 13 0xe3ac5977f23f38eca74ff1df5032efdc373bb49dcff51f28f57f6e1f3dea5e27ea26d8b6abb49e9ff4ef75ff3dea4e9dfaae5fdd274f3f31da4c89ba3ec66e7f6c3b64eb17d7fabfd3fd96f4f7ebff5dce1b49dc67533ad58e367fa63ae19936f3b3ded4e79c6f993b1bd88cc5b8fdb17623a519ab13ede74ff5c3ec5a7768fb62ecefe8f1efd7f6abb79eb2e44fa9640ea27e77aa5b3fda7766f50f5a765ff5aeb4e3fdcfed27b3bfa1eb4e44d99f6efe77da3dcef527729d50d9eed7f6c3b45daff4f7e89d5fcc3b5fed7f56bebf98767fb64ea4f5572fed27ac3b70daff557ebfd65ecfed87747f91d19b8feaafda76b3b58ebcfd272fe6ced4fdab49638daff6a7b47997693d65f9fee93b65f38dc9edb3aa3f9dfa4fd47b3bd3dfc9645daaee37b65fa4d1dd45ecee3ddad7e7b6c9b70dd5f677f3bd92daafda7695b (by decide +kernel))))
    (k 6 8 0x133aa5f79eceea2fcfeec3f5bd4bface79ecef6fbf45b9fdd26ebfb77acbaf3fb9ecdea9dcfee7b71fdadd4dd59d4dd52dd0eda7b7dfa6cd5d6deac6d53ad3f97da5edb3aa5b9ddaff59736763fb3fb59db67533296e67725b (by decide +kernel))))
    (k 8 12 0x27ba8bd4ccb7d9edcf767fed9f2add776cbe95b44ea2fd6ff3ffa4ec9ed6b6afda4ed27553697f57d3fb5fdc6f693aa9f9ffa2ed4730ee276ddd35c8bfb0ea2f67faeb93f655b48eb87693f5dacb695ba0eb67d63456d23b41da1da27d332d6d976a9d4bfcffd43aeb93fea99a7695d6ecafb5fdc7ee93a79f6cd4df8fed76e37b5df4adb1f6c3ae1da4dd37e7b4fee372d6ebfb6dab3ed3d9fd61b69eac76bf68bdb6da96a4dc56e576e1d9fee1658d45b4feac6afee27e8b679b9beb2fec7f3ff9ef9576d3699b54c9fd8fea2ed3fab193fa79b2aed87d336959976abd52d4df93fdb769baa5b95db1edb3725b (by decide +kernel))))))))
    (s 114 (s 130 (s 152 (s 137 (k 8 12 0x2a3aa3f3ced7fd776bbd70dc9e42ea2754b6bbacfb2ba93a85b61db4ed03abbd50ed27eaf745dabfd2ee53b51b46db8695ed176aff49b73faae40e9e624ecbf4f3679d12ddbeeb327eda7697d4ffa4f52fa9fb3fd9ff53feafb57ec276b327fd271fee9b649da2cb5a5f727b65da87693abf913727d5dc79b55ec9fd73707b46eaefd43f4bd65fa7758773fd5fdd2f70ba51f8ad9bf4a3516e93689b3fe977d7732e9beb0fe97b89fa2dd26cf36abd46c91d1cdb2f557ebbd3feb2ed27681b84db2f68b5a768bf53ba4d29b45ea2f4e3693dacea96cff73fdb4fb86d73743b (by decide +kernel))
    (k 7 10 0x36f657f43f46ecbeda7b3bd69fd0edff751d5ceb2e59d2bb83dc57d17ab7f9dc9d9cf52760f6d3d5bea4e69fcbee5fa93f7bda4f697f3bf83db2ee3f6bbd61ed27d0b30f57724ee7369bd50e9e646da4f4ff4be61da4f573743b49eb1e5dcd3f69ed17d87b49a97743bb3eceeb2eb1e42da07577e93b9cdbfee73a63d44d9e665fa87693a79b5ddaaf557b43b55ec9ed73707b91db9f577b23b9dece7d6fb43b73cd3b51ecefd5fb23b9cf9bf55fe9bd57fc9ed27ae78f7ebbf9fdd0edb7717b (by decide +kernel)))
    (s 143 (k 8 13 0x65ecefec3ecbd9dd3bd65fd56d13769faaecaf6c3709b48ec6f5ffb2bbaadc27db7b07d65dae6e83779d5fea26dcfa7dab7ab3a8b6c7a1fa89f5fdd4ee87ad3a57729b49ed0fd8f48e63ed0e6dda8f62baa3f3fce19276b1a87f43d5cdc4ee8bb3bda0fd2ee0fea3dabfca751bf4bb89dc5751bf11d94c93b7bdb2ed6fb45d97dc274f31e756f6e7ba2eb9fe5fa9fb45ecbf5634eed7f713b69dd26d6fab9f9feace84dac7537acbd69da66d67ab7b1cdda76af2cf67f46eed3a99fa0ec26e7f48ea1dacf56facbb83ddb6e13b07d44daffd17a97933b07b65dc8f52fb07f65dae6dc373db (by decide +kernel))
    (s 149 (k 8 12 0x51761facbd8ddd06d73b57d4cc99dacdc46e8b5175cff17f65ec6ee2facbd83dc46e736cbd3cfc2673ec3fd97b1bb5cdd06e27ad3f59ecbf62b743b94dd56e7fb15aafacba8b70fd8deae6e836e7d8bd39bb0dc27683b27b84ea6ed97abfd65cc38ff49ed87acb937759d89fb4ec73741dabeb2e84ddbf61fa7bf73ec1eeaf77bd73fcfeeb376db9de9ef6b3f0997f286eb3b079976e1b9edc1f62bb07fabec46edb6b1d84d0fd83ccb8f3723d5df9e7e0ff0fabf69bb50eaefe0f24f673ebbf7bdc469fe9f76134f6e27741d44eb0fe2370fb70db6f5eff15f5debdfe4774dd91d6fa77a7ff8adb0fe1f743b9fed1697fc4fda7749b (by decide +kernel))
    (k 8 14 0x8aea4f64f6cbd5ced0fd974f7e7371bba2ecefd8fac7d3cccbb5ced0f4f36bbb9cdd27e93a93957e9bd55fb1ed37abbba9ea7ec1d4bd93c7bb65dcf6e47743da4fb4f69bf3fa934bed23ab5a874fe69ecfe97da276d3f27a7fa91dc0d59a4f74dbaadcdf51bab18f32efe7f67bdabfd5f577b23f69dd16d87b3b9a7e87d5ddcfee5f749b88dd6764ff55f97ed86ea31e75732e77136b9d3ce9ffe7febbb58dd0fe93715b50ecff693ebbd50dc6f59768bd8ded16b4da27d2f4fe9fed36a4db4ee5f659d70eb4e44dae6b4fcbf5a7f49b91dcff6a3427cffae7fbdfcfe65ea5ee0f566e4f73dbc8eb0f687e89bc8ea26b3db4fc83b27d59e9bfd87f43b44d9fed13acbaa71c6ee3a89f9edb4f6ebb4b94bf45a87745da2eb4ed47ac3f5dd43b3cdd26e53713b (by decide +kernel)))))
    (s 132 (s 137 (s 158 (k 7 12 0x45ea7f597763f9bcb1d62edf6c6baa998b57ed0f75fd93cbb9a7266d97a97dadeaee3dda86cf7b57a7facbb8fda1b70daa7513e7b987a89f69ea8f543ee1b3ddd263dea1f5976c3a7f635b5deb8769364fb70ed4ee9b67dd83c99d97db8765fe97f59d2fd83dd66e4fb3fa9b747b70ec6fd3fa97f62ecc6e5f72bac7ac5f70d5fd70d4391770faa7729b (by decide +kernel))
    (s 162 (k 7 11 0x48f687ebbd91fa7f60ff33b88dda76674aea1ed4f63ff5bf88fa5eea3b43967729baadd1f63ff2b9a7ad3d4cfa86e9be35d9fdcbeec368dd48f9e74736cbd49cbbf61c81b65eb9f587729b3ce8e7cf7b51f51fabe65eb4ed03631b38eaee46fa7f4ffe8d9a7206d43731babedf7e7ff3fdbefac6d77b43d9fddc6e47e9fd49ccbfaceac662fa1ee5f749b (by decide +kernel))
    (s 166 (k 7 12 0x4ff6934cfe93b27bacecbee87ab1fa4fc8ed13ac3f45fa8655ed1e9fdcff693727f3dea2fd87ec3da8ccbb93fdc767f27f6dfb3f987761b8ddcdee2fa89f44ed26e67711ba9ecdfd97f53dc4ddd7687b69b44dca6d27a39923e9fd1cf9e6f13ebfd2efb2f68734e48dd9f64ff43997e79b94db2f597b438e36bbd61ec8e65d9fed97aab98734ed03731b (by decide +kernel))
    (k 7 11 0x25faa3f4ce8d6e5fb47afb4ff65ff59babe9feabea8e97dc8f67fac3b3ffd7f65f28ee57711ba4dca643ec8e8bc8dd69da1b40fc6f697f29b98db9f667f27957ad5a636e7dc4fc1fe63f17b65ea7febfac3d70daae93da2750f30fd6baabb95dc46e23b47fa9edc6c9d63d8fc8bba1da1f6374de4bdc475c3f11da8da276a750ed67689d9bea8e61fb56abdc6e98dca6eab6c3d43fa775172c76a3685a93b319cf6a195775dda3d5190ff2fb40ec67ee3b49b91dd776a346f687556e53715b (by decide +kernel)))))
    (s 131 (k 7 13 0x79dacfd27e4fae1d8fdd06e7bb2fb4aeaa6a3ecbe8cdb9f5972876b3ab1a8f749b8adac765f527e2376dd5bfaaf687715f8cc5fba6ea1e8ccb3b5ddccfe2faabaabeabda4dc47e7fae1d97db2edffb4796772bba4ecc69ceb87693f41b5dea1fecf6a3b98ed8fd77f2fb70ed27e83ebbd55d31ba5dae76dbf49a93ab1babeb17d77aaba636e1dcad6dd99fdc6e9374bba4ecbee8b743d51fac6a5ecbe98dd9f577ab1b97d49ba6dc8ed0fb0f947eb9f3fecfe5ddb9feb7aa1b51ec7ed57b53f4fec8ed9771bb (by decide +kernel))
    (k 8 14 0x4f7533b2fb8bc81daefa6697fc8ee4fb4dda1dca7e4fb4ba83727db3eca7e2f34ee5f71bf94ec5f65328ed3fb4dba6ea1ea5dd9f69bf2fb91dcc6eabb29fa5fca767b719d5bd2fb65f9f767bb29f49dcbf67b266e37b29f8ad4bd59dadeda771fb59eadf697e9b967a8bb91ea2f57ff5bb9cdd6f65f715d5bfc6eda7743d5dee468aed2ee7b4cee9bb41db3ed9f5776b79a76a3da6fd0edcf729d8fda868ddd0f4bfea1a97ed3d5dc93f8decbeabed2ee9b767b91dcc6eb7b3df63eacfe3f72fd70ece6e5faa1b91fd26e576ffb8dec67d57b11d42ea4e3ddb0fe7f749da4eb0ee47711d63fddf6abf11f61dacee5770fb (by decide +kernel))))
    (s 136 (s 131 (k 8 12 0x21fa9f9efe89d62da8f4ffab1b55ebded2fa95da4c89b54cabd63dcaed676afd7bfd1765f719d92d6dfa2ee46d7fe79d54d49fa4ec66eb36b1d43fd27e4b4bee6776fdb6f9ffd53b3b97f739d92d3ba5f739daaf8d7667b6db3cfaa6a4dd66e576bbb93ec9651cf7a4fa79fa4fd27633759b43ed27d17a99f73dcbee4baa3a4bb3f917b1fb49fbdee7fa93d93dd66e67aa3917aa3947b5fb37ca3d4bda4ee5f73bb51eb1f667f27a5f723b51ece76bff3fab373fd97dcaed9767dd54d25f99ecaee67aabb21ec9750b733f51da27553b45d44da8ed8b733d4ffa275276e7d99fddeeb3a7fd45dc9f67f25ed5f166e67a6fb65dccf553a9990fea9d49d90ee7fa7f927a8dd55dcced57b49fa2d966e87b49d46dac6d77713b (by decide +kernel))
    (s 135 (k 8 11 0x113ac3d8ddaff63725ee93b3796773bd61fa97edbb49f99fcde59dddee37adba37b49d99dd76e7f71bd49ea27d6754fe8bb49a676bff9fea6f6476c7b6ddc7ed33aaffaded36d27ac792f73fda2facee7fb4dfa4cc3f3eea4661facee67699d4bea6ed6759f68baf7b55db1fd47af7d48dca7e87a79b54cc3b91dc96e9bb49d91ddb7cf3a99ab3741db6fccf66f691b6dfc8f5572ced63aabf62da3f667e939b7aa9d8ccdb953b59b9ddaced7f74dd8ced662fdca747f45643e9ffeb3b6df43fccee9b737b8aed6769b6a7bbbedb769fae1b91eb87f236dbb54e9f762bea58f3759b43ed77e5f749b2feaa7cbfa7f92748ed674bf6c7f29f3ddc96d8772bb (by decide +kernel))
    (k 8 12 0x113b61abbb53a9ba6fbbbd29faadaa766fb45b3eed169de93ee7f75bd65cb5d55dc9eebbb45967f33da6dca6e93761d65ecefeab699ad3ea5d59d29ba1ecfeaafce6e67b459b7eb3d89da3750f24e65dd26e3f739d52fd276735a6ecfaa5fa8d49a47733d97d3fda8d33db6d956d03a899774cf57f6e1b99eaef6374ceb6f9c6d4f4a76276a5baedc6f65f4e65deb2e8dfd4f68772fa735a6db7b43f89d3fbaadc66d87b15d59cdbb51ed2753324ed97f27d8afb0ee776abd9ffaaf68ff3fd9dda5ee87b57da3fc7e9fdacee276cbd48eaa661dcceedba9bda2dcff533e7bf59da7f67f2aee9ba91f4fd2f987719d54cc5b40eca7e335174f367bda2fdb6a1fb1ed472eee47725b (by decide +kernel))))
    (s 138 (s 131 (k 8 11 0x177a8df46eb1f52be41ab36b1b50eadf59767fd5dfaaf67732ee63725d95cb7d99daefe4fb33d5bdb2ee93679ba1ede698fc4f64f31e65d49b44da7f57fe93d99ed27d1b679d95ed26eb367d9776a9b49edc7567687fa4ed97e4ba93f7ddafed8fabb99728eef7b31ae3b49f99ddef663f65f5ddb2e89db2f67facbf48d9e693cbfd89faef543526cb7ea9a67759b51eaae99ec967ddaffe4bb33957e59f57ed2ed77679daaea46e97b3fa6368bd99fd66d97747b5deccf67732ee5f719ba3e9efe4f4cf597eb7b65eaee97f9c753bf19d43d95ed77a7bb49d9df557ecbd99fcbf597f13b4fd8e6cc7abbf51d49a3f5076272ee49da96d77b59da8d25a9324ed636b9b (by decide +kernel))
    (s 135 (k 7 11 0x99ebee94ed0f62f743da1ec66e776fbfa1ecefe5f44ee9bb41d92dc9766fb3bf8cdcbedb76bfb94ecbf6774bf523719b55ed27d1bf27a33226d8f761d95d2bd9dfa9e8cdcbfd3ba7dfa4f9e7e53b19923725b95ecbfd13466a0ed3654fc6673d25b91ec6695d43f3eec96e93685b94ec67d23f29d48fc67d03729d8cfa3644d9476b344f64b2ce94e947d13691b54da4ed876c3d57ebefe47506e47b1ff1cdd27527f1f963725f55eac7d5fb23a8374dd9dcc3ba1daa756f567633f3bb5beabee5f6b9b (by decide +kernel))
    (s 127 (k 7 12 0x537667f61f94eca7527755ba1ed57d73b65f73d33f61eb9fd432a7e5f761b94d33d5cea4f6536c3d94caba67743ba4dc4ed73b13d51eb1ea0d3bfa1dd26e3f6c3db6ed67e972dee27a7ff51cd3b8dfb0f58f2de97da2f55744fd8fab996f4eeeb3ac3d3cfd26d0b689d5cc93bacea86e87731babeb0f4fb743dc4fd0698d9e7e93e9bd5bfadf693731d69fccf6bf6e7b48ea4ee53685d61f9f7d232a6d87aab96faa996324ed73725b (by decide +kernel))
    (s 123 (k 8 12 0x127d61d27d4ff8fee9bec3da4d31f65ecdee5721ee57b31d95c8db93cabba6eb0f6afb43a336afd5cdd46d57b4d987ab98ff31e9ffc96edbab1d5cdd37e87749b91dc8f553b25fa6daef527ec3d8ddc8e61ec67d1b693d61faa6d0f72fbacecaf6a36a9d5cfd67d53b51baada0769bea9f92db0f687e89987a7ff5cdcc6e3fb27da6ddaf547657ebff27a4b6c3d49cb1a9b566a1dd26e77755d89fd0f64b743d51eafe63cd5b51e9e7d1330ee93749d3ffe1fd53a9db3eea07d7767dd44cbfb49daff5772bee87b57f51c7dda4ecc6e87f27913693d4efc9e61ea768cda46d97729b (by decide +kernel))
    (k 8 11 0x44e9ef57f719d91fc97d876b7a9bb4dd9fca3d44d31f8bdd0ed73b27f8cec4fe7ff23babda4ee4bb17f46eac65ddb4f4fff31d99dd5ea3faded43757d92fc8f69bf3fd94dcc76cbf17ba1dabee7fac3f9becfe6ddc9f4fbb31a63b59b3cdadf66fb279b7e39b5cdd06cefac3f3ff96f4ffb13f3dd9f751369fba3dd47687b25b5ced47e33723b65d9ff64fa8dd9fd19b65fd5ee4fab9d5bdd57e9b6c7d63ecc750bec79476bfb63e9ef633b6fb69daff64f67fb91ed77e63b17b57dd0ecffb31d49cbfb57d23acfaafa7f32ee4b73bb (by decide +kernel))))))
    (s 148 (s 135 (k 7 12 0x12bd57d1fa57b57b93ed36e27b3bf8cdc9f63356764f536e7b6d5f21ed4f513ebff5bc93f44eb17d5f6fbbb4e96649ed2ed7fec79b7691d9fc89f62ec9e9fd53f44fa9649db0ee5f713d8cce7f8fcc5f8dda8f55731e95ed2673cc3b8ced275cf30ed7f24767f2decf768dd49cab927abfb8feb1ed2f68dda2f9f64cce7d61fa46d67725b (by decide +kernel))
    (k 8 14 0x287b31f49faae49e9de47c7bd54ea4ed5f6bbb3feb864fcab97f6b3d3ffa1f6bff3bfb7ed5f6bf749b3bd9df5172975671fee97a9fb3dea2fd3b2fed276c3b45ea27d87b5f8ff66fd9ec7ba6349f52f72fb69e9efd2f27eed3b2ff99d1ba97b3db49ed2fe5ff5db98fd3f64f48ed8fb7df9efc969fdc66d8baa7f97ed7753bf2ff65dcff64b719b49e96693ee07cdf74ba276afb9eeb2fe4b51766752e89dceedf76d3da4ecced87ac59cfa779a7749d59fccee4b71fd69fbdea4ed9e45d4bb49ed17513eabba4fccee876c5d9df9dfe63b67f5bc7fd4bcc5b55eb17cf3b67d51db0ee876e7b8ddb4f62f6ffb (by decide +kernel)))
    (s 140 (s 135 (k 7 11 0x6debeea4ed76b1ebef50f755b89eda7e93f77b52dc975733efe0f73dd49ce7987e91daffb866ddcfee6fb07a0fb33fbbea97e6f77bbb4ed0e83d49b8decbe59cb9dbfed0f57377bba4d69b89edeea4d07b89ed5e83d1b927b2fb9fdd56e0fb37d89facfe0f5eee5fb49b9edceee5fafb927b77b5cecbfe4b36fe7f717b (by decide +kernel))
    (s 131 (s 145 (k 8 11 0x7bebdf667727a97b4bd5dddb7ea7acbba5ed5e3dcb9b9cdb2f47329650d91d52c99b1cebdf533671f5cdd46d8faa5f3cedb7e4fb4b91f1eed73749b4ceb2f55353fe676e1d99fd26ea3b4fd43ed2ef2b74bd70dcc6e87a93903b6394bf319c328ed33a93f97dce6ebb733d9ded2fd73b57a67749ba5e9e75c31ef5736a3b9cdc96d27b1fdbcda4f597eb3ba9fa675cf6c7d3efa7ecf3acbd4cda2750fa5ff4cddb6ea7acbf28d31b28e9e64ccb9ba9eb2f533693923765b3eeb865ce8e6d77a7dd63d9e7597eb9bb6ddef4ffeb9d51dc9f58f67bbbedccf6a32af6a7ed593f52eecfb51d5ded9eea75b6c9f733d5ce9f7573266ea3699d4cea7ee97699db6fd4eccb71fdbdfd2fe37b4bdbcdbdea9d9eef4373db (by decide +kernel))
    (s 151 (k 6 7 0x1ef57ff25927ab9b7dfa4f527b33ba5fb1e5dda8f697e91d48ea4fd336f7b99ed67eb3b33f43d96eeabb59d9edd7632fc9f67f246ebf6cbb (by decide +kernel))
    (k 8 14 0x14fd2decceedbb7fa9f4cfe4f546ecfb1fda5dae75f7ebfb9cddb76bf32fe27526eefaa3f43ea8e5fcbbd2fddb6d0fb4bf51ccbba5ed6665fd26e7fb33f89dd56dcfb4bd89c3fbbbcafd51fbef57f739b54eb8772b2ff5475c6f07749b92daef63f54f527b53f98dc7ea5da4f64f749dabc87fa4ed9e8fd4f8b76d5d73ca9b99dcf6d47ae7f51eb2ed47ad5d65dc7edf7b4bd9fd13baafcf698daaf5c3ab3b48d3bd55fa8ed67b3dd48daff557ea3b28dc96d7fb51f73fa1f577aabba4dae7577b49b73e9fea7cf79cfa8fbb6ddb76e3f53aaf691acb69fd65fafe50eaafd673df59766fb65ea7fe97755b5beaae5feaafcbf6b3a93ae78a3725b99dd1ee7fb39d92da975734cfd77725d42ea8fd7fb3bf5ddccee27717b (by decide +kernel))))
    (k 8 12 0x8bd70d3fd43da7e92eb2e55dd5f67b27767ff49ba5eb875332eee87723b4fead7d3bea1d8dfa1ee5ff3bd99fce697edded4b6cbd43fa976bf733dd0ecf6dc373dd92ea86d0fa97d4fdd675871fed97747b97ec5ee27b57f6afce649ea5fe674bed97b47daadce6b7ed1e4bdc96e7773fb65ed57e87b39acb6a1d65ea26e7b755db2c9dabf751dacfb2f6ab73daafb7bacb687b55ed4fe7f32fd97b53a7fb59f65fcf6d43747baaeabf56bac7a4f765b8bdcbf66754fe2fa81da3d33a7f755b9ed3bb98db2f67732f533e7bd40fcc6d97a71f5cdd46d3fb6df65cc7d5cdce6e5fb13997287edbaaf9974e6d03b51baeddb76afea3d9ddcff50fab9997775d7becffedbfa1babdd46e4b6afd9ffcbff1fb43b92c79d4cc79db6d9bf5c3731aa7ac3a5fb3ff99ed4eefb691b65dcf6e476fbb (by decide +kernel))))
    (s 131 (s 164 (k 6 9 0x4beae7d8fb2bf59dbff6af57fcf7b89fb8d51b9ced7fe8bb51b95dcbf6a3eb3a676bbb30e947d6fa67d93d976d2bea3d70fc9e3edae7e8ba8df93cb78f36cbb3ceb2fd53abbb58ea8f4e324f547e7db70da4f553727973713b (by decide +kernel))
    (s 156 (k 7 11 0x49d46faff577ab9b38db9f5973868be9ff66724ed73699b99eae6aaecc6cf36c5d91ea4fd47abfd49dceedf7699d63faced47b339ffaafa8f506abdbff6bf26fd8b2de9ddaeed77b1fd73dd7f4f3741833a7dfa3db9f50f1f7e7fb1f92773bb65d8c6d03b45f58fd065dea37ce324f4b7a93f21da06c9371fd5deb9ed97517eabb4bd73fe26e63679b26db9f557eb3967a3fb24fcc74f3685b (by decide +kernel))
    (k 8 12 0x31f70344f68bee7b59ec5e95fdc767bf23bbcdaef59739f577f2fd65dd47d1b6b3d5dfd7f677ecbb4ddaef56f769b4cfa7f58be9fd5fdd5f51bb3bb5ddc8f577b23fabdd46d3fabf96f3efd675a7677ebbba0daa6d97a91da6daa6abea574ff2bedf7e7fd93ea47d276cbb5dd41bb6eaef5231e6bcda576d3731b54e967d2bee7d38dd46e97afbf65ce1d51da4f6d7f63b38eb87e4769fdb1eadeed37318f7a3d933e7fd4ed8e764fa51b3ed9c6a8de06d97a7fd73dbef67bb23bbcdb87577afb8f3acbbc4dcc6d53acbd5bdda6c636b9b (by decide +kernel))))
    (s 135 (k 7 12 0x157aa3d55cb9b55eb1ed47aa9f54eb87e936a9d35fcae49db9e61dabf5c3ea9da8daa74b7a93f5cdda6d8fa87d49cb9b51fae75576e7d95ea4ed87749b28dd174f3e73d70c91d57c7fd57d7bf73db6f53bb13b3cd49ba6d9ff5c348ed736dbd57faae63c99b3dd9e75532fe91ec7e63dd5f527ea3a93b279576b9b4bda17523537d27b49f91dd27527ec3f5fd41b54fb1f5336b3b (by decide +kernel))
    (k 8 12 0x153abbd4cfacf5536a1b69eade4cfccf5474e6d47b43f5cdb9eda7a99d54ca1b69eacfd6f6c5a87b43d51f9ded7373bb62ea5fd6747ed27ab9f9fece6cf7ea3d69edd62fdce767fe7bb9cec7edff717b57ea67677acb8ffaafb5cd9eed33b2fd5cdabe57ea4e97fae7ed355ee7fb3bb4bde276bfac3f55d49b98eae7e7faa9f54eae6ed369dd9ffabe5dfa775876b9a93723b46ea67d535a7d63a97f3fe9e63ddd26e776f7bafea5e54fcff52feb9ba1ecc6d43b4ddbffacfd2f2a6d53ab9bb4dac7587abba47e87dc4fcc6cf36a9967b33b5dea87d0b13fcffa9db9fdd26dff713b (by decide +kernel))))))))))
    (s 139 (s 74 (s 146 (s 92 (k 7 12 0x149d87fbafd27b51f9cfc6e83d9cf5274e7dd7ba5b63ebcf52736e89cebbb8db1f5b7a65d49dabee47743d9bfc47687a7bb3fea4fd4b68db49eaa6d77655b49ed8fd0f41fc8ba79947ee7d4cfaeed4b693da5ec7ed47ae7b49ec7e51eb9ec63651da4dbaedfb723d7eebcfcbf6b7d28c7fd32fac6cf769fd5bc918a3a7bb4fe997527767b75da76dd7ad9a97b07f4fd23a936d9dd0d9ff4abe6590fb238a3691d49cd9963765b91ed8fea3afbf9bd99f51721ee23715b (by decide +kernel))
    (k 8 12 0x27fb31933ab1b48eacf53b6d5b48eacf5531e64edaaf567a7ba97f31933761d94ed2ed4b6d9b6ce9ffdb3a7bba8ec5632f9ffdb3ea5b58daeed4bb29f52ea66e97ed3d52fcbedb3f11d46faef5b3ab3b3fda175ffefb9a76b1b63ddc755feb3d54db87d33ab1b87eacfcf7a99d98daeee97b6dd3dea2ee7f713f43db66d7f6d3d63d23d8dd1594773bd98fa8e4ed05b87ce1d51fc1eda7ac79474c7693715d51fc7edcf146e73b07f87ce7d6ac87a77afbba4ec16e6371d9d76c7d7fd0fa37b1590baffb82d31b70d1d9676c9b (by decide +kernel)))
    (s 152 (k 8 11 0x47762ba8bd8afb66e7718eeb3b15f6cfcee24dae763f4ff6374a6e7fa879b3a87a87743daceceee37715b7fdd8f57fb51b8dd59d97d3fb73eb9f637755b57eb275cf743d6cda775d7f1ba7fabfb8deae6d0f743d6cfa375736bbb8adc1ee77b2b90ba85d89dcfed77ad39b7a87f5dd3fb73ec8e93dd0ed0fab5d8acbbb97dc8f6a7b2fa7773fd57d23d42da76a4dae750b52750b48f55f6b5bb2dd569cdc16daba81f59ea66e9fb33a37457e2ba99d5dfb56ebb733d4dd07f69ec6eeab6e7b6aec4f5e7b67baadc16a4dd775374bf5a76b7a3f709b (by decide +kernel))
    (s 164 (s 148 (k 6 10 0xbbd83fb6e89cd9d64cfddbadd77dbbb55ba1ecafe2b6ddd83c87daedc1f62b62dbacdcff5a7b75b5feb26c2fdd6aedb7756721eaadb86dbba61f2ac89f79eb4eaefb563cda3753f48e7eeaeee47b07d5dd9e6db36a5b (by decide +kernel))
    (k 8 14 0x12bd70ea27563755b5ceb86c4cfdbb2ec8fdc3b87f69c9ddaadcaee0b6bbdaed33f91d07f5febcfe3f6bbd89dccf57fabba276bbd42d5da67f07f75ec7ee2713eedb723d83faef67febbd9ffcbed6bb27b89dbaf5472c758f71fb3ddc4f58fb1fb53dbf76dbebbd5deac6d73afdb5cead6eab6b3d63fc3f6132efcc770fd63cb1ba8ecceebb72bb88d947573ebbd5cd0fd5fd33b58d11baceac7e1ff43b88eae7563426de772bf99eb4fdffedbd84d11b75ebf6e57adbdaaed66e676f3b8fda6f6dbe8bd43fd0ed37ab79fb3aed63abff49ebfeeb3b55a7f6bbb99fb1f613f33da8eceeacd0998f6b3b63eae675da3f573abfb5ddcaee0f715b (by decide +kernel)))
    (s 148 (k 6 10 0x1075b3f15f8aeb5663ec47db31c6e23a89b9fecde9feadf5c351ee236d3d8fdb66c2db1f623f37a13ad5a3f779baeddc7637b07ba3ec4ee1fb1bda1fc1edcf739d69fd2f687f13b84fc7ed13aa3d3cda46a3cc7d2adc5654ea6684f9c7d132d6e23755b (by decide +kernel))
    (k 8 14 0x127b37d88dc1e88ecaee4fab9f83d07d64fa9684d37d88fae6e57755b9beae7e23f61b75ea1fe3ff0f95fa87d7efb569ddbeedc3aa997324f5ff70fac3733d69fd0fe3ff09b9bebefe67b13b84ed969bfabedcf4cf5bbb33f79db9f5a7f2fa1373fd89cb9f7edc7eeb373bd9debaeeabefbf9debf7e27751b8edbf753fafdf8ecb5b88ed96cf3aa5f48cd5fb6ed96dd7a99f8ffc4763f356e136afda1fc3f6cb2bfe6f733d7ffc7ee3b6ddb57ec77dfbb3bf95d98f67f427eb3ab5f75fbf6e3f761b5bec7fe0b4ef50fb1fb7eda2754baddf87faefce728e3cdadf4f3e89973246d5fa79d5cc63f58cbbb2adbaf573efdb44eaffd7341f63f0bed73b67b5adc46eab739b (by decide +kernel))))))
    (s 84 (s 146 (s 89 (k 6 8 0x40eb87d33a93a27e8bd5bc9388b753b87ea467feb86e3faa3a8bb49f89db26d1b761db0ea16d7fad9f87dbfe8edcef63f19f51721f5334ef63f236cab745b8ecd5b (by decide +kernel))
    (s 110 (k 6 9 0x1b7b1d9ffad3bb2eb876cbe87da2fd26e1f72bd48d07b5dda1f65f36e63da4f53f58745fb49b46d957ce7a938e3116d736ffd87cbfb (by decide +kernel))
    (k 8 13 0x2df5f7b3ff8fd0f90f6fdd79fb4e57eade46eb4e2eda1e49dcbee8bb1d993e939476c9d62ec475b32eed0f6b9d62cc992773fda5fadee2770fd46eae6db768fd69d23927a93d5dc87ba5dae75b773ff7ded2fe77687d6dd37bb0ed468efae64ceade64eade1cde0ee97a7d973456d1bab7d2dda46da74bec4f687d5bd2ff51ec4e47d9af527eafb7dfd8763be93d62dae67ed9cf523adb90f24ed4743ed23ab9a5fedbd49c8dba4ed17ed3adbfa1fa8e63dd0f56f6d5b8adbff547ea3d6ada4f5ab316e97b4dda2fb6ed8f693d49ea36d73723b51ea4e49e95ee27ad5b63ea4f57368db63ec7ea2ed26de7f3fd89da4f68befbb97dc1eca373bd83fcef63773bd8dcd3b91eb6ee6fab9da4f9e7d73a9dba5da1f527ea3a97f07b49eb17d7343edd765fb (by decide +kernel))))
    (s 140 (k 7 10 0x2bbaafd4ff9e7dd7751d40eb66a6da4761fa919bb765b42dc3f63b247503691d88fa1646dbef517f07d6ecbbb5bda47623ebfd8fda66cbfadda5fa8dd5cdbaed3f6b5ba5ec474e7a79b4cc8d977679d57fb9e95ed56e1373bd75fc4f567755f53eacea8dc76dab685daaec26e47b37a47a89a27691b49fc27627e89f69e97ed3f6c5b (by decide +kernel))
    (s 142 (k 7 12 0x93d2fd2bda8dc57e5fb09a6ff1fa8be71d42c8dd4cead6d27a85ba1dc7f57fb2ff42dde6eb36ddb89ebaf627566e87b1ff84dc3eb2eabfdabb4bdc1fb4e97dd469ddbeeeab6fdd8aed0fdffad3a13516e3f6ddd75d1fa274bee27ad3da2fb77df773bb59ead75d76b9d49ebeee2b6d3d69ea4ee87b0ff7ecafb73cddd69d3bb59ebae8fdd16e5fa85f8dead7dd76ddd7fead6d67759b9bdae7517b45b7efc7fd73b459cf73ba57761b (by decide +kernel))
    (s 148 (k 7 12 0x1c74bf44f4e341ee3fa9ff38fa8fda7aa393fe93a27689baeec1f69b6e7af36e7d88d1f947b09f89dc3f637447df770fd84ec4ee9b711d7dd15b73eb5762371f9abb09f89daced47afba3717e59eb9e5dfcce73ec6ece36bbd73eccee27707baadc3f4a3effda5f97e91db6f5a7226e2bae7d46cb5b6acb3b9febf6a2ebfee3f723da2fbffe2768bd4dd2b913a71b63ecafd676a3d99fc4edabab3a8bb13b5ddc1ee9376dd38fb67e0fb49b83ea7fe8bad9f97dc56e5fa9f96b6a1da4d1f9ab6ddb (by decide +kernel))
    (s 136 (k 7 13 0x4fed4751b715f91ec4f667f07b89ed66a6db16edbb2bf5cecbeb6eb4e75fbf669ebafe5f6b9d5ce9f6e47713badec4fdd73f689ea37d3f3cee3f745b73ebce84ead7e2774dbb0dae75b7b3ba27aebf83d2fb79ec9ee8b727d95d4dbaada2f513f33d59dccf65f3aedd7b27f79dcff5d72ce7edae75d7f5bd89fcbf5d7709b6decffe6ff59d99dbcee3f689d62fb56a6eb5756769fd5afb5675dd56d7fab9dacdc56e5774dda2cd597fb15b99fc8eaaeaef49f72fbaaeb576676bfd8adcaee0f749b (by decide +kernel))
    (k 8 12 0x4bf577afff99fcbe83da7f6e3f339d7b59f97dc4ed13b07a5f27fdab2864fea16ea7b2f92772bb97ebafd672ff5734cfd2341edcf713d51d13d91ed2fe572cee8772bd95ebaee0f737d45fa86b0fd676936ebf97dc7ed1bb69fb4ecaf527b3bf83de46e4fb37a0f3cf5fff07a3f779b6edc7f60fb1ffacdc1f5e727ee5fb079cf755b7fed97df74ae7eebfe8fdd86ec3b33d4fd59d97dd57e0f74db57ea4e87ebee97ec1eeab6e7d95fd86ea3743d69ed0fde73ffd3faebf7edc7ee97ad5f87d45da2eae6c4dbf6e5768bda5fd2f5d76d5d73cbbb99faef4f352fd7f3af53fea3b95dc1ee93715b (by decide +kernel)))))))
    (s 64 (s 164 (s 100 (k 7 12 0x12fd95cfdf7eecae8ad9e75a747e89d29b59ec575d76ebd87dbfe92dc1755fa35b6ac51d8aceb8f36b5883679d63d33d51dc3e69ebfee0b066e8bf2bd82fb17547ab396b729b59ea8fe4b6e1b91ec17d5fe93d45fb4f55f661b94ec964ed9f6e4babfd8adb4f4efe859ff6ebd22d45a4bb0793f72fa0b731b (by decide +kernel))
    (s 98 (k 6 9 0x113b11f92cd3d5ad29b88ec4f647f29b5dec96c336f3d5dce1b2deabfe27aeb9176ebd5dfabe30d9f6d5fafdd1cdc174d722fd5f226d3faaf9774674d741645d926da7b05abba47d7edc66e5343f673b05b46db9f4eb679b52db4f5fff31b (by decide +kernel))
    (s 93 (k 8 12 0x58ed17d6b3f675ea9692dcbf5c3eb594ba6f96b41f5bb649b94dbff53bed5f9becce14ed3ee4718624ca5b9febfe70dc66d27a8bf69cd5d82cffa63625d6acddd24dad683ebfe98d906e2ba4593baff9ab67db30e9efdbb127567e61d3ddc16ceb2d670d966e57a7bf91ed0f567eeba576b1b3acb1d8ada37627a7ff47fccf65feb193763db38ea76dab713da8ea3fcb76a191ba73a5fa87b3bda3751bb31b73dad6e13725d91d0ff52fa6f4f745629e9de3bea6ed0f296d63619d4dfd17cc7aa5b7fc7fd46cddd95ec5629cebb4ddc26dab679b (by decide +kernel))
    (k 7 10 0x3fec263feb6e45dad761f1c7d27a7fb4edc3f4ffb13b49e9fea5fbced5f70fd3fed2fe33ae1a6767bd93dc4ee13b29a5f52fe673ced47705d58fc275e76f3d9cca3a673feda76bff97ec96a2f987513eebd2dc79b52dac7657f07a136ebd6dca5d84ea6f4f36d5b52ea37d6364db91eac75d76db8b771fb97ec1fdb7aa7f5adabee1fb19fa2e906e634c756b629d8cfb4f4a70a7dffb05a8f6a5f3cdac6d0b6c7b (by decide +kernel)))))
    (s 174 (k 8 14 0x5c7687f1ff64ec269dea27d33b13b7eec7eed371db7dec7664fd4695ec26e2b709d9cdccf543f07d73dc7e94da676d3f2ffa2fddf67f29fe736b5d94dc46e13b15f88d1fd8fed56edbaa5a23f1f8f3729b6ed9d765fb11f57d37d3ccaf9bbb2ff58d11b73cbbb30ea7f5bb1e6d5f2fed4b6afd8fcafd5dce1b57eaee48dad6e33713d57fce7633596e2bb3bb49ec7e8feaffedb671f5dec4ee0f71fd49cffb8aea9f627356d5fec9d75fcbfe2747ed7fad3d64db9ee13731bb2ed47d233fe49ebafe1f6fbd8fed2ed23ab1b53db4f6e7e93923b3195f6e7a27719f45ead7d4fb37a5fefbd5fdc4e57dd1766324673dabf5e7f4bd7ffb4ee2747ee536c5b (by decide +kernel))
    (s 194 (k 8 13 0xb3d44d71f83d1ff8feabf63f44eb4dc76d13ae7d8ecc9b83ec7e84dc56d8fab5913f69f84d45fa6d11b8fe9865dd09d70c899c3abb9436b5b8aeb9f62be4db64dca6cf3b45f88ed17e2776df87ea4689ec1fe8b6b5aab729f62dc7f62bf2fd69fc27e8b779d88fd36d6bb55f88fb1f68bf1fb94db76dcfb1195fabbd3fdafed8f267d7fae1f94dbf761fb51b73fb26e4b6b5d69d09d38daffd8b41766f4bf613f0594f709d89dabed6baffa0b5e644fa7756b28649c99bb2dd1765fed3d89cffb69ed17e5ff09b9fec16e3f699d89eabfd47326e37b51f97eaef687745b8ded56e13709d5afc16dcf731b (by decide +kernel))
    (s 184 (k 8 12 0x4e755fad3a0f44fe53711d94d79b5fead7e97eebd7fd37b7febee8efb175fb6a7b9cfbf754f44e8efbf754bf65ba8dad75abac5a276afd88ca7ba5ecfe7ffc269bdd36e33729d94ede6e3ff3ba8bf3bd8cfc46a6db76ea3a93d9cdc1f673f3bb83eac7dcf715d88dc7f563f11d6ddc1663dbcf63351755fee1fb1dc4f687466a2eb86e7f73bd7dfc9ed7f751d91ebae91ec7f4c76a5b9cd9e768bebff94db16e73aebd20fce7e77707d73db26e4b711d94fc274634564ed79ba2ede684fc5759371fd73d11a53641b92ead7623699f83ed17d8bf1dd5adca6d43713d62d3ba8bf15947ac5d57dd17e2b186d93a9db22ec9e62cb5b44dd475b72d76976fdd4ed13b58eb1e9ffc96e9bb27d9fda9ee33755b (by decide +kernel))
    (s 152 (k 6 9 0xc5d5ad55f6aeb1fd7f31657dd8f68ff5398fb69b69eaffdb7ac7b62d55b8fdc574e3f25a274ff57fec79f7725da9fd375ab6ffb44ecffe73416e776bbd62d07f84ce7b (by decide +kernel))
    (k 8 13 0x23bab5f6ad09d7fd4bf9ded4eeeb707d83e9c6e6f29ea5fd1eb2dc7f66f597edb316dcfabf9b753fd67b63a9774fd93d53f75ed4fea7b07b7fd3bb8fd75b62ea4fd672cf6cf707d8cdacf68f6fbd75d79fa9dd96e4b739f94ebf76cbed5d38ec4e57cb5b8edc66dfbb1df82e9e688da67633a79b8ece1acb725ba8dc9747ba85a33693d8cfa46d4babfd42fb76d6b2d758b711b89ec966aec67d3b685d8cfa96d77aa5f89eb16d6b467d2373bba6d9e7523b0987b67dd8ed09863765aa3b39a77ec9d73de46d93afdd9cdc7f653739d73d09b38dbf7613477d3bb9df94dc1f673689b92ea9697ed2fdff43e9dfd36df7b79f9dea3ed8fb2fb9fdad757fe71f5de9c7eff6a3d9dfbce92dabf58b4ef577713b83dc66e4bab5d9fe9c7edb707d3eca5a1344ee4b466d8bb1f9cf4a6d43755b (by decide +kernel)))))))
    (s 164 (s 34 (s 109 (k 5 7 0xafd51cbfa57b29917abbf8cdc8f57f28f4f7b23b5cdc96e1f689d7eda2757fe9dd9cfc47673516d73705b (by decide +kernel))
    (s 89 (k 7 11 0x4175b3ab1a276d3f5bf9ef55feafda5fb674f7eafa7f6a3d99dc4ed3fb07d52ea8ecff4ced47a7ba1f72bb9dea7f56344eda76bfb43e9ff52767df51e96629e9de24da36d63e7fd49f9f7e8bb25f46da86d0fa8d8dfb25927671b5ddcaf60beb5d44fa1698da37547eb5f94d9f753fb3190b731d51fa36e4b6c9b (by decide +kernel))
    (k 8 13 0xfdd6cfc9f4f7a4ba7f6b5badebff557ee7927abfb99dd6f613f27b52ec97573f07ba5da8edbbaa5a87b07b28eb7652d33ba6eaff5572e7d4341ed73ae18fb296e276bbb64ecbf5136b7d3dda9662eb2673dc4f5772fe51ecc7d936ffb69dcff56bf4bd57dcbe9fead643dcc7513ec5f93eaafd736c99476f3b6aea27d6ff71d44fb16eb3b1fd89dc1655fae6e73afdf87ea8fd27b2fb82db26dd765bd44fa2fd7fee7a67ebfd95fc9ed4bb23a67b07ba5da2f60fb33f93ca3b5cec27d47f23b55dae7517eb5f44eae693e9ee42ea26e136a3b27ea2fd73a7bb57dbced13aa5a27f13d3ddaff58b1efe97705d3bea8edfba89f64daaecffaa3913f23d64dbcf57f72bb69dc27627ad3b5bfa3f56be8bd55dae6d73a7da4befdf92ecc682db26dd769fb (by decide +kernel))))
    (s 44 (s 109 (k 5 10 0x58eb1fdc3b15d95dad7633693d57ea765cfb87577723b59d25b87da3756befdb5aeadf61fac796b236d73705b (by decide +kernel))
    (s 89 (k 6 9 0x55d8afb565ac8597fac7927abbb43da3750f497d13a9df6adb2750b729d7ed0996b713b5aeb87d3fac9b82dc175a7e7ff69e98692e956cabb25f1dc55d49d9f6d77693d5df9f7d3b6b1b (by decide +kernel))
    (k 8 13 0x153da1cbfd3ae946dbb24ee97afdd8af946dbb4ced93ac9d82fafe7fdb4ed6fb3392734e97f9cf52734e82dbaedb3aaf90f3af61341e97dbcee0bac9f5fcabd55ec175ab2d628daeee0f6b5d55fc1f4bbae18ff6fd9b3aa196b6bbb50ecc7da767bb57ebcfd3bad9993ab5b55da26d27aaff8fea3e55dabf5abed3d97dadedd7713b82eac760b1eed0f34f563af3b3cec1645dac75136a7b83eac7db3b5b9173cecf3ab1f75da3ee5fad5f69ea1f5d76c9b4ddb1ee0fac7f45ec4ecffb13d45dad7d0fb2f8f3ab1b3ded67e2368598f72fd44ea2fcf744ed5f6f3b91ecaf663773d79ecaede7aa7b5becbe89da26dffaddb73ec8e5febcecffb13b3ddb4ee63b099a72dfd13ab198f6b1d3cfadf6c7679d93d4db38c73d49c9db5cd9c7537f25a4bafdb42ea4e82db26dd769fb (by decide +kernel))))
    (s 24 (s 109 (k 6 8 0x2bf5472fe46eb1ed6bafdbaaea2756b711f95fd9750beb3d51cb5b8cdac76335175472ef647679b49ea8e91cb9b92dc3ed6fb45da2ed0e5ada36d73f05b (by decide +kernel))
    (s 99 (k 7 11 0x20ba71d45ea26d6768bd4dd05d46db4ed37aa79d76fdd75ec8e83d96ecaba8dd5cdc9750f14f54be3db7ed25db6ec1ee8b679b69ee0e5ffcbe44dc46e33ab1d43d15b52ed2f61f21ee4b6d9b51eb4e45ecbf5136ebb3de9d644fa2e79dabee7fa29a33ebfd4ffc67557b45d3df936e236b1b44db7768bb11d92c7bf52dc974fb6b1b3cdc1755756658ec962adbff60b4c6d93685b (by decide +kernel))
    (s 89 (k 7 10 0x44f60ba85d44c8d963f13b69dc6753beb1f8ce9f7e33a85b50dad75c3f07d87cd9b38dac74fbe718ffafd9a74afc9b67dd84d19f88d31a27689b5fd9df493f09d1ccd98fb715d92c7df50dad761336630dbff5c3ed98e36bbb51ea1fd27357517715da2fcc644d9874ab27fd0b715d58ec96d1b6c9b (by decide +kernel))
    (k 8 12 0x21fa73aa7f33a5feafd49fc16d57aa5957a79d43fdc6d8b6fdd82cc9b51d97f63f2d7e33a9db62ea9fd93aafb57eadedd76abd55e96e62dc97593689d83d27db1c7bb5fda8ee27713d2afa8f54b6abd38fa365adae7e13a79f44cc5b64cf3b89e9e751b72fa8bb25a2b3fe82cc9b8fea4e64cebf3cea96cafa79d73c5ff55da26d8b6bf9a76ffd83eaffe0fa7fb49ebfed4ba7bda1dc3ee57663d28ca59bb4ced4bb25fa5fad74f7f09b89daeed47b15d55ecfed17ab5b8cec9645ea27613733b5aeae7e4f6a3b51ecbe57dbced17a7b95fe9dd45faaed4bb25fa5f97f60ff09d62fa26d4b4cedfbb09a4f6a3b89da276132af4bba8bd52d9e6d73725d9cec967eda4f697e859fbeb7a0b6c9b75dc4f4f7f4bf98ec9689cebb3dec7f4f7f4bb79ecaed7f6a5db8ecaf557446d63226d8b6ebd92d158bfaffb44e9e642ea17513671b82db26da769fb (by decide +kernel)))))
    (s 109 (k 6 9 0x28f51bab5b5fcb9d46fb1ed6bb11f95fa4f577aa3b52fa3756b719b5ded8e46eaefe47725b87dad75fb689d5ac7bd70fade37ecdf55f70f98f57f67350e5ada36d73705b (by decide +kernel))
    (s 99 (k 6 8 0x1e75132275636b1d3cfcbf51365bb58ea3f51b1e6e5faebf44d8fed13a4df64eac669dccf65ff07d58dbaee3f689d52fb4f53f6ebf64ecbf5136c9d3cdbced5f68dd98ea8fd176d3f47ea9762b236d776a3d97d31d7fdc6751741ede76d9b (by decide +kernel))
    (s 79 (k 7 12 0x147ab5d5cec8f57f1e6d13a77f84da8ee5fab9d51dabede768bd5ce9eee9b2bfd17aabb4eea4fe97f19d84d33ba6ec27e4f6a3b89dc4f4f7f4bf3ded2e49ebcfe576bfbb9e97fe5fb13b44fb16dffafdd89ec16d136c9b69dc2754bb31a4b44e69dadfd1fb1f8ff1ce57e9eed171e7d5722f56b6b9b99ec968aec967ed9e765fa7db4de9ded27416d936ebb (by decide +kernel))
    (k 7 11 0x87eb9e39d53fa1c7bd5ffae760b693b5fecbe99dc1758bec9993abfd3ddb2751b6ffb69daaf6b31ee5cfd3758b70fd64da4f527ac9b84eadee5f6abd53ec96b0dc264dd05b75dc1f51bed9f57c5bda6cc5f3deae6dffac9b51db2758bf07a134bede7725d6cf9c751b2e6d6fb07f49e956f4fe5db83ea8f4f76a59c36bfd3deaeedfbaeb8f7eb9b39da375cfa51f83fae74f76b7d75d9c6d6b6c9d49cabd62cc98af745d88f8e684cb9f17e97e62d9eee0fae7bbaeaaf53b709d51db56d13713b (by decide +kernel))))))))
    (s 174 (s 24 (s 109 (k 5 8 0x2ff547a8dd5fcafb7ddae7527f1df7dfcef51babbf88dcaed73b55f99ec47d6b719b87d9ef533eb5f5dcfdb (by decide +kernel))
    (s 89 (k 7 11 0x117b45f52d13f69f9ff657f199473674e3e87b49ea1f5271c6d1b24f55f6ffa276bbb38ea2698cc9b45e9fe4ef9df577b19d57d9eed336bbd49fa1e49e8dfe23b09a3344fe7f67bd95fc3ed17687d4eeaee49d9fece367fd99fc4767743eda7467613b11db0dd16e6344ed136bfb (by decide +kernel))
    (s 79 (k 7 11 0x98ebf65ad15d5cfc4e83d39d7edabee33afd96b467633b07b7ecafb70eae7d134c7e3324eecb671d5fcb5f8cfb4f5fff1db6eed8697ecc6e2b6d9b45ea8e9ceb4ed73b31f8cd07b97eabe75ec4e51dc26e33b15d52cf3f89ceba3b7399fb71fb8ceaff6136bfd51cfdb73dccf5a7b2fb5bfabf517ab5b5aea263cca3b5cda8f667f13d45fb4ed7f711b (by decide +kernel))
    (k 8 14 0x151da2ec26eabb1db62ec66e33ac98b3b1fa37aabd9fdbced7367bd46cb9f84d3fd79c7bf52d1db83ec66e97687b4ce93fd6feaf9d7eafd44d97e7decdf5376a78e7b0f977687b27e97e98ed6ed5fa7b8bf4decbb6afd79fadf5a7719d6cfc3e5dd9e6e5f71fd84fc6662fc7f4bfe71f75fa2664d9174bfe7b93b24fcf7a71f55ea26d6b679d52dae6d4772fd73d45f84fd87573f2bda6dc46e23aafa23abbb5afb168cdbaf54b3565bfa2754b2e6ecbb4bf52faeee3b713b49e9efd27addb99cddd8eead763367bb5dfc1f667eabf44e9ee49da8ee27645d49fa27cffb0fd6cecfed2767bb7ddbff527e999a76bfb (by decide +kernel)))))
    (s 34 (s 109 (k 6 8 0x94ecaf6672e6d47b1dd5cfabed23a7bf44caf98f6fbb8eeca69bc89d94d2bb50eb9e5cead7eab446e3370fb48eb1f5136fdb (by decide +kernel))
    (s 89 (k 6 8 0x8bd4ec93d38d9c766f34e44db1f577a77fa5da2f4e3e8997f687b48e9df54347f6ff671b88ed568fd31ab76a3b9cec7f6236ffd49ecdfe1f6a5f8cdac6d4bad596ff09d3fea76d47a93917e71b94ec276c3729d98dad7633689b5fdb67623467d77713b (by decide +kernel))
    (s 99 (k 6 9 0x2275172d683ec2648dbf7513b07b2ddb575632474cb67f89b37754f227cb7711b3aeac74c3e65d48da2652db66de7aa5d5fdae754f3efd476afb (by decide +kernel))
    (k 8 13 0x193aebd52cb9b38cfbd69caf9136bbd5beaeeaddb1761f4a75f7737b2edb675ab2dfe33b2998b659d3dfa47e13aa1b8ceb766cdaeeeabb31a67ad9f57d91b98ed66cdfaebd52c65b35dd8769b447e3b106d73713b53ea47d8bed9d49ca7f6cead7e372aed736d9d88cb9fa1ec4e3dfa46d77687ba5ec7e94fc6650ec7e84d9876271c644db17db3a71f75fca763baebb98c89b64da1f4e3eb5f2fe9ee64ca58cb6b9b51daaf4f7a899276a3f6ee9c75431c75434aecf76bbb94ecc625c7f913e7fd30e9d7d2767bb7ddbff527ed3b5fda274e3a5ff58d07d84c89b8fda275cf67fd57d19d45fad6d436b5d8efa8f4ffaa398b6a1d5adc66ecb671d57ea36d6ba75b52cd9b58ecbe5bfcbf55fe87d89c8bb5aea8ed7368bd69fafee2369fb (by decide +kernel)))))
    (k 8 14 0x2dbadd98bb19b4eeb774f72eedf7a9d927abbba5da1edcfb29f8aeb565cec1edb3b1d9f7731b69eb9e8fd09f47ebeee8bb11bb0da9f58bf19b97d9cf48fa93b3dfd6f4ff24e3dfbeeda72fedd7ab9d3ddb7639eae7cab761d3add17d77a91d57fadedab731d8efaef6336bbd94dad6e0fb29f49ea4f55f6e7a336c5b89dae74ebe8bf75eb9e8dca1d5fca1d73d13b45dad6dd7b1fd49cb7b8cc9db2aeac74ff679a8be8bd5ffc56cffac5b69dca766f3775d7af397372fb5aec4763b4c65cda2758b713b57da7edfbaebf9ced0fdffed3b7eec1e2dd9e757ff2bd75cd3a5f6b9d53cb1b8ae936d13ab18b7711b32ea2fd1bad3b8afd0f5a75163adb66e33abf9a7aebf79d2fb57db1ed27a71f45ea4f4ff69db57eabf4ab67bf2aead66ac8bb4cda26a5e957cffb59a63edda2b6d590f71dd88d199636ddd2ad09da1fade6ada675772d6e276b3b (by decide +kernel))))
    (s 44 (s 194 (s 152 (k 7 10 0x8aea8649eae7e3b2e76b3f15bb2dd1757f366e27ab5f5feb67627745b5fedb7ce3e93d5cdc56df7ad9d9ffc4ee4b707b69ecce9fd13f4eeb4e99fafedff6e7da2fd3669ecbfe3fee7da6dc4ee3fb45f73ed36d7f709b93ecfe5cfad7543715d9fd1fb5dead7dcf705b (by decide +kernel))
    (k 8 14 0x26fb11fa8fd3683ec47e8b713da6d11f49ea2fd3f2ffe9ba9fa27745dbcdca6d8b711d5cf8f750b536da7ad5d89ecbee3f6ffd7ed1ff8adbf764734f5d7f2fb89fb67627b09b8fdc46e8b6fdd89cafd73dd17e3b761b3cec57d7fac78f3e85b8eec5758fb13d59dd0fdd7b2fb84dc7ee8b74d943b15f84ead7e9b713d83ee3edffb07a3f745b94db76e4fb79fa6f9d75ab27f50bee79936b9967b13f58cd9bb4dcff68b4ff5ab5a6e97a9dd9fdbf755f63dd88db9e5cdc4f60b4ffdcf326dc3b3ff59ecffe2767bd59cb1b6cdd86ec7b278ebb99b3cfae7cf3aaff4eea4ed73f65b64ea7f5736e7b64ec1f5e7eb3adbeb3da7dcde70ed97e87687bb2eb869ffa77567713b59e997d636d9ba8db4f58f39e5deb1e5deb86e236b3d91d13f6cdacf627ed9fa8db9f5b3536e53725b (by decide +kernel)))
    (s 109 (k 5 7 0x18fab9d63c7bb63ea36d6ba8bf92eafe57d96f51bef3d46fabed8f6fbb8cead7dfb745d9cd61f92d05b (by decide +kernel))
    (s 99 (k 6 9 0x223aebd8fdc77653357633729d7dfbf643dd2ecf3a899a7ef3977af391f6fbd57fa66d7f6b3d92eb4ee4bb07b8ffac6e3fb05b (by decide +kernel))
    (k 8 13 0x253ac5db6db765dea9f5bb2dee336bbd4eebff5272eee97687b94ed3684eca6a2daef653ac5bb6dbaf573ee7d84dd17e3b586d77ac5a33707d6eceba8beebd93dcef633e93d57faae5cdb269fdc96e27709d4efc1f5bbb2bb95eca63dfc4ed77689d89fae67ddc77533a7bb69dafee8bb6dfa6ece6b0d9ef573b3ff75dc96e0b6b1d5fd05d5adbaf5e722fd573775d724ed3b6f3d93eae767f725d7ecc58f7efbb75d13b57dc4f4f7eeb963b139bb6c9913ac5b89ea268ad39d88cddb5fdb4ed3f705dadcbfd64d5ba5775fd70cd38bf4ef697a5fba2fce68fdcdedb3b09a8bf1da276d5d84ebfe9bdb57627719b48ec27d17a7f9a73fedbb729d57eb26e8bf3bd8cfabf59373fb8feb4fd43b3bf5ddcef4fff07b58db9f593416e4b6b3b (by decide +kernel)))))
    (s 99 (k 6 9 0x2c7633efff7eca5d7dfc1e64eafee0b2bed63b4ba0b56f5bb48e59da175a7709d58fbaee3f68dd48d45d44dc46d0fb2bda2ec46ec374bd58ec7648c85b42edd6e336d9b (by decide +kernel))
    (s 89 (k 6 9 0x417613b19a276d596fe85d8cfa87d0bad3f58d93766ff29daafd2f6674fe8cdc4ed136bfb84ea37d63f19d50dc97563a87da1d9ee89d9ffd236bbb8fecdf673729aa3affda2da17e4b6c9b (by decide +kernel))
    (k 8 14 0x22758bec9a23b1dd6cdabe5bdc1f633e91f52eae6dc3aa1b5ddb2751baa59d72e6ce7aaf91366bb44e9bf527e8dd48d11f46ec96d5f6b9b64c41b49ea27d232ef593516d13ab7f5dc9db2eda2758bf45d92fbafd93647d31c93f64cffd8fcabb5cda8ecdfa778efb07b3dcbbf62ca1923a9dd24c7db3acd9d2fd3ff8fc8db5cda1ed73aa1a9b1f7573f19d50dc1ed73addb6ced3760f28ed6fad3b94ec4fd733eed136bfb88ed17d3bab9f92dd8764b4e6e0b6b5d46f9574eb68bd46f9d624d97f50bed98f7aeb8eb2e6cc3725d4efc97633216d636b5d94cd9943709d4eec66e7fb11a9b729947aa3d58dc169cdc1f67347fe3bb65b5beafe88dd16d1369fb (by decide +kernel))))))))))
    (s 109 (s 130 (s 92 (k 8 11 0x9eec3f51baebba0fad767b72bb46eb1e4ed25b65ec9fd97a9df93fa7767f713b91d31ba2ead69ffc6f51be93d88d27b75dd1756b237e47771b89ecc7d5fb1fb89ec7e57fcaf623715b33ea2e4fcb5b57ead646fc8fe73b1fa9fb25b87dc3f6276e1b44ec4e45ead7d471c6d1fa6f977f13d91fc4f66ff1fb57da36e87725d89fc7e87ec7e4edadee9371fd55f9ef5c3673d95f9ee2bf9674a31aed13236cf7a1df89f9474f7e899c369db3dec7f5e7eafd89dadeecba79db2d1fb3cedb7e576f3d89eabfe87731b2cec6f4e7126d77a79ba0da36e2b695b (by decide +kernel))
    (k 7 11 0xa2ea476a7a49b40fce6d03a99b61d49d5dfc7e9cea6692dc3ee8fb57a63efdf4bc5bd93fcc7e4fabf92f689b7eea064ac99b89da2767ff3dfa2ea37dc34a6a4dc3f52bf39facea67e5339f67fee1d8ddce6e7b759da2d0fd2cfb86e9372bba0eacf647267ee3b45f48c89b9edd0f503ea1a532df68be89ba4dc7ee4fb239efb1fb4ceca644eca640da3764f32fe4fb29b44f9cf6afe7ba57266d2b6ebda1ecfecb3eb7d46caff9fc89ba4dc4ee636b5b (by decide +kernel)))
    (s 135 (s 164 (s 92 (k 7 11 0x5aece7d53b4ddaaca5b5ad2fb8cfad7633f15d99fc8e35fd576f3f55d38dd6ee3f689d46cb5f8ad33d4adcaee236a3d57ce1f57eaa689ea3ed17157d6fa7bd93da76e9b75fd49ed36e67a87b73c8fd4ad45a9f711b57ed7fd1fa77f51caf9c3687d88fc5755f6a9b91dd3754bb5fb73ca3d91d5bf91ea8e8fdd3ee83725b (by decide +kernel))
    (k 8 12 0x22bb53d97d29ba8eb8767f711f8aea767edcaee53b13bafeade94ed17d536abd5bcb1b49e967d532a7627697da9e9663edaa6a7db86e4b781d40edb752f74dda9fcff62767bb70dc975631f6e7fb4bf40eb76cf3ab1b52dc66e7faa5aa7a9395f711d54d9ef64b497627697b99e94f56f15ea9dd376a7f53d94d9eee67b2fb6ed8c74f72bf517206cafb41f3dc87b5ad9f74abe8ff8cfcef633ee192f69d9636bfba6ec475136bbd5dea8ee9f497e47681d3cca5d8cfa175431e692da8ed3b376e33a93f47d4dd8cf9e764b6a3b92ea76d636e1d50fca7dcfb29f8ad59d88dcaed17a85f45ea8694dc4eeb3aa1a9bae1f42dc66d6b6c3b88e9ef64b719d88c31b88ec9fd4bb19b44dd17633b29a4bea5b40da3765f2a6d0faa9f7eec4618d9ef69f6b5bafeccf64be97f92e9e7d47727b97e9f7e5fb3bf52dc66d636c7b (by decide +kernel)))
    (s 74 (k 8 13 0x125d44eca6e27eb3a53a9da7f71fd57ecef55371db9ce9e7d532a7517226e5375db54ea4fe2ba93d8ad61d88daa6cefafdb95daa7553b15b5beca6e2769dd58d25b5dda6f657abbda9dcff52ff159bb4ceea7aafb92ed7f4cff33b8fd9ced77b11f8fd25a47711d3cec47e576a9d8fdb77d476c7b59ea27517eb5b7ed53d97fade93d98f4e715fdfbb1db43fa6654da074e7e89f4cead6d2f1d74afa73b54db86d7f6a9da0fcafe3f2df67fb41baadad75532a763f73db88ea969fece7e3f71bd89dc76e57b3ba7fb1ff46ecaee23715b54ebaf683b81b57dc8f5c3aa9a47f53b8fda3756f39ed53b51f91fa3756f2a68adc46e4b6b9b (by decide +kernel))
    (s 84 (s 92 (k 6 9 0x24f67ff1ffa2fc8f50feb5b88ea27e8beb5a3b72bd9fea1fd13f11f5adc66e27b13d46dc6746324ee5ff33d9fec7ed1bb51f95dc46e2b6ebda0e9d751be75d49dd5ed5f687d46f9d646ec8ecbf5375d7711b45eb7750f673f49d53a3f725b (by decide +kernel))
    (k 8 14 0x22ba55d48d33a23729d49d13b4cea3637ea4edd7a55f8ed11b92dd2f4abeb3a53b59a2b719b92ec57d6721fcafa7394722e44face50dc5751bb3fb44f9bf4cfeb3b49db0ee5fb1d943a89f94dc4fd13a8bfa9da3f6c34cfca7a8bf47c57b44eace43fc7ee7f6b7b95ec968afa8e91ea2647d9d74d725ecf3b1fb91eabed8f68fd46d29d8eca1b43ec7ed5fb25d8fdb1ecc7a8df50c71d8ed29a8ba8dd8adcbeebfb57f94fc96d276bbb8eec97e5f2fedbb745d4bed57e3fb45b8edd1765372fd46fafe2fe97f577723b4bd25b70da27657f3d923b37a33697d44d4dd48fd37523f37b8cd8fee33b11f8dc4df8fdc7f587b13b73d95f587a89b37f95f4e3657d43fa27517681b39e9d6d4373dd46e90751773ff43ecaedbb456ea7adda7b476d23b6dd8edc66d0b6b5b (by decide +kernel)))
    (s 64 (k 8 14 0x129d95c93d8cdcaf5bbb19b38da9751ff53a23b2bb92dc6750be8bd8cc899436b5b94ea87dbb4964eda4f5bbf37943b13b94fa4f6aff119334e692db8764bf39f46dce75333f6eaba91f49c71a9bae1f48c59b57ed47e734ef69b65bd30c9184b6b187368dd3cd9f754b387677a8dba5db876ab6e1d9eecefd1b753bd6dd3767faaf9d7693abb719b5ddd17537a87f55d1db8aecdfdbb246e6fb55daecddba9ec6651ecaecef685a776b5d57dcdf517addb88fd6f67f48e9cdca76a7f25b8fdb1ec73b67f42ead69fdd765deabe52daef5172be3eda4f517a938e3b53b97dc9ed17ab58e7a7bd49dabedc36bfb (by decide +kernel))
    (k 8 10 0x11dd9eecdfdbb17f5bb5a6d13715d46ea4e57fb9e92da3756fa8ff3cdc57523711b5cdd175c3f11a3f1e7587abb943725b44ea46b6fa475377279fb4f6e53755d8fed16e3b2df5c353767b5e6e23e89b48e9c644d1fd8eda275fb739b52ed1645e9c7d1356eaadbf694dc7f69bae1a5ff65b52fbaf623b3fbaadb7757322643eae7d23691d8fda1f52312644ca1b5adc66d73b3d9abab9d5adcaed6fb1fb88faaf56fe89f55eadfd13f55b5aea965cdc76e8baafd5bfde644da7751b2e6e2b73dd9eecced6bebfdacfae63de9d670dcbee7fab5f8edc66c6375db (by decide +kernel))))))
    (s 126 (k 8 12 0x9fea27d7fa97b7dfc6e93ea2fd7fb3fb50c97f98ed27e63b49f5fda5fd13731d49d11977e99b45eace50ea5ed53713ba1ecffe87b3397f6c7d5fd3ff8eea469ffa768ada2f55f49fd7fb2fb8cdbcee53b3ff54fa5feb7b3f91373fdaeea4767f689b9feaa7d2f719b5fea7e40ed0f66f6afb8adbeee53b19923a818b3e899333ae98dc6ed03b19fabecc7e77b37b79ec9ed136aff8ee97f6c34c6e93227e3ba4ffb0d4990ba81b8cdcfed0fb49d88c97b97eabed53a8bf4cd5bb9fed2642fcc75436afa8f71dd50fd77633f11b70ed26e676bfb54ec57d17ec3b5fe9df52faa1b97daeee276b5b (by decide +kernel))
    (s 125 (s 138 (k 7 12 0x113a8bd4edaff52f689d5ccafb46ec97537655d3eccbd48dc66d6ba93d28fbcf67f6afb5cfa37c9ba9bbc2d966e53a79f8eeca7d97b27f5bd55b98c89b58eabf68366395fab7b5aeabe46dae6d2b68dd57eca6e7faafa33729d8ccc3b38ec9fd5fb19b5fda06e7fb3bf8eea364fcb9f57dcaf55fb43b8efd064feb0ed276c7d5ac93d57fa7e95cb9b9bfd0f647f2baab10f573e4ff92dcfee236a9b (by decide +kernel))
    (s 140 (k 7 11 0x3dea5e92fa275ab723d57fa9e5adccf543297e5fb23d48ea5e44d3fb88da275436b5b4bed57ce3aa192f0b76c34ffc73b4bb44dad6c6375db4feb2e92eafe57da2754b2c7d8f71dd45ca1a27aa7a7bf31f44dad6d036a7d9efc476ab6c7d63ecfed2f6c3d5acb9a476a9b (by decide +kernel))
    (k 8 11 0x57ecbe3dd23f4bd1dd97c79d5cfabfd8f30f5733dee47745b63eb77d5fac7a536afd7bd2fb5aed37e57745da1eabfdbb6f7d19fcf6e47739b63eae7547e79d47ea7e9bdb1edbb6c7da7fd8fd1fb61b5becf6d136e1db7e9c769f6c7b54eafed2f733b45eb1e97ea2fe5fb2395f733da2c91a5fabfb4bdb86d5fb61a73b3db61ecf7e5f697d63ecf6e57745d57fa6692da36d73b25f9ed45daad3d9136f3d4ffb1e4bdaa6e7f74dd8eecded7fa9fd9bda9765f747daeeb87e5f72fd5fda5ee6778fd38c97d91da6768baaff5cdb7752f2a6e4b73fb4ceabf573697d54da7f55f5c665fca6e4f713b (by decide +kernel))))
    (s 123 (s 138 (k 7 12 0x13bd8ffc7f5ab711d9ff9eed17a93a7feb9daedcbed73a97da2dd27d73a95ba4ed27573671b93daaf6233cf5574eee6325f56372bd98ca3d95eaeed87526cf373bd9deb1ee3ff2ba93ec7d5ad31b44dc976634ae57ed76e57abbfa3eabee87af3f8ffad6e9365bd57fad633e9ced27256d7368db4aea0694fa8f5871e6d37759da6ea46d13ab5abb6c7d2afb1f4fb72bda3f9df6476b9ba4dcc7577e81b8cdcaf527ec3a47aaff43eb77d0b723da1ecee51dc7ed8f68dda4ec9688dabe8fea4637f947d1b24ed736a9b (by decide +kernel))
    (k 7 11 0x18fb5dd40c75aab733d59fcdf687b27ba6dcbf6534bf577723b99ec8eaaed86d0b20767b47691d5586b751d55ecf6e9b556a9dcfed6b68dd9fd43d5aea36d67743da9ed7e2ffd174eb749d51fceee476c7b9ced57e8b2d767f73fd5afcf7693386a2dc8ed7371fba8ed16b3d6df9fed1653da3768ba81b61cc7d2afa3768b6b9b28dcff547abbf58eb1ee4767bb5deacecf3abb92f725b (by decide +kernel)))
    (k 8 13 0x24fb3f917f33d93fa7f51be9fdb7fa4e93dcfed2f71fd9ffa4754fb1f96b727b57da7f513a9ff3cea3ed272a6d6faab923671d2dfa7fd57ab792368fd46ec8fcb7eebf4fdaa6ce765bd8ffa9e38ea7ed6bf27d2dea7fe3f69fd44d9bf53fa5bb2dec9fe4b715b54da2ed6bb4df8ad27f37fc5763fe91d8fea27cb7727bafd9ef54ff57d9fd1fb91dabee4bb1bd95dd776774ce45ec6e54dc7ec77aabd95dc9ed476b9b9fed4753fb1ff4fecaee7f6a9b95eaa7e7fe97b2bea4fd534ffe3feafb5fdaa754f54769ff19baaed376a322e57cb5b99ea9e58d25b93dd3769bb1593ff27fa8d9af553ab9f1ada7f4d7a8fb75dcfee576c7b (by decide +kernel)))))))
    (s 99 (s 164 (s 135 (k 8 12 0x58ec7fd13b77d4ddd0eafd63dadc6bfa1ec7ee776abba1ebdf4f7e85b7fda8f65f3fe3bea1fdffb3ba336b1b9ded0fd5773bd7fc77d6cc87a9b2aee676bbb5aea96b6d1590fabbfa9eaaec7f759d97d3fdb7ed4ee5f08eee721f463ebbf9eeccec7f72bba2ecf647ecbfd77737a334ff577f2bb47e9e7577f339ef236e7baf791363fb97ec9e83fc662ddceee7bb27f8cc79da7d07d47d3bfb5c67d1dc7195766bbb9ea9ee5772bd8ad15d9dfc66e9bb25b99da16d8769bd92fcae99ea6f65729ed0b69bd82ea36d4b2c643e9e7d631ded37aa5f6cdaeee23aa7da1dc27673f09da5d43b8fdb67537ec5ac7b6bd4dfd46d8b53ee4b729d92cc9f58d07b55da6f563a87f3dca3b3eed7e4dca9a0f74dd7bfac75776abd8fdd0ed67723b (by decide +kernel))
    (s 131 (s 145 (k 8 13 0xb3ee37e8b26f6334674fb743a7375fd8cd058e3ec9a97705dbdfd0f673719da5dc9e55ec67e97e67bbadc6752b30f633aa38f7a97b21ea7fd376cbb7feaeecf369bd7fea37d1f26eafdb2f6674ef697719b33dd8eeb7b39d5dec17eaf72babf763dadec9ee0bb19d9ddcc6a5dacf4dfe9faaf28f5634a69eec46edb733ba7daef6b7abb8f772ba5f751b3deb0f537623db6fa6f53ff57bafd9ef537b31b97dc67557f1fb7bd9ef4f3ad5f65dbdf5676afbbdecbfd53ad5f88fd064adbdf56323f5efeb5ba6dac74ebaf7bafecbee8b709b (by decide +kernel))
    (s 121 (k 7 14 0x1c756bb3db65ed36cefa8df7bfd47e77ef7d4ad43ba5ea37d1bb3bb7bed0ee6367fd9feca7e77236e9bb3fd9ddaa6e57685d55fa2ea1fccee13aaf8e3ac992b6b1a4f715ba6eca651ed37563727ba6eccfd73e7fd59fac6e57711b95ed168ad3fa5fa7bf95d2bd3fdd46d3fac3873f45d6adaa6d97a97fa5d3bda5d4dd65dcaea9dcbf55752e75dc9ee4b727d3ffcefe53b43b93ed37defa71b97db674d7f439974ef59758ee67719b (by decide +kernel))
    (k 7 11 0x39ed2f6876ebf8fecbe94ed3765f733b42e9cfe4fb4dd38d2fb31dd4fdd769fb92eaee59ec9695fb2edff74dd8feacfe3faff947741da6eace9ddcced97733d51cbba77afdd5fdbf74df6ff96772bb93ecce88fd4fcc7ab3a776ebb55da2f517a6fb55d4fd47d3fa5fb3f9774ce8cdd7f557496e77705d8afd7f567aabb92dcaecdfb6bd55da3f69ff3fa5f4eee5fb2bb88dcbf4bfb5fb55c6bd7bca98df69fd45eaae54c6fb99da7f4df4aed0b6c3b (by decide +kernel))))
    (s 127 (k 8 12 0xa2eb17657f31da2d9dee4ba7dd64da16da7b31f91d4bf97eac6a2dc7ed63ad3f99cf7d91db2e69eb4f677ef7b27dc975a7ef3d4dcaba7f50ee4bb6fd5fcf7a876c9d43cbba836cbd6adceee63743da1ebde91dbf764b1ef677f59d46e9ee51dac655dd0eda771fb8adcbf67ff31a47f41dbdee0f67f72bb91f9ded67ad3d6aeacecef763d3cfc8fd63aaba876cbb8fdc26da7a5fd40eb76d4ba79f8ae947d1369bd40dd36e5fabf9abe71b9fe9ef5632afe476f7d79da1ecef723d97ed37d4b6d9b44ec27e77b15b92c79dc0c55f37e9e684db56d9773bd91d2bb03157ccfa7db97ecffd63296d0b719b (by decide +kernel))
    (s 123 (k 7 13 0x12fd5afac768bb3fb95fcbf6636afa47687d55ec8ee3f6a9d6af9dfe9fb55d9fdd36d63b4ffb6edcfe7f6d3d55da3767fab1b79fa16d9751eda7ad5d58cf3b9ddc975a7a8ff8cd19d1adcfee8ba4dfaffd0f68be7dd54d4dd95fd0eedb73fb42dacf55f723b6aec9655eceee3f715b9deac7da7f15f58ecbe98d25a63a7d90b6afa4773bd55fcef67fb23b92db4f6474bee3f705baceae6c3eac62cf9e691eae6e4b687d55cabd4fcd3b38ecce84c79d92dcee55fc8ee3f711b (by decide +kernel))
    (k 8 13 0x1e7557f3bd3dda7ea1ecbed57b19f9feaafe87727ba0ece75a7f43d55dd1ee67a9ffa2ecce43dcbed2bb33dbee9e7ebff1fba2dd364ffcbfd0facbf55ea5750f71fb58dc8ee136c5d43ca7d2dfa6e4fd9e754beb990b496e5fa7bf55c9fa63705b98ea1757ff3b8efb4ffa5fca6e57679d51d4bd5fd2bb38ea0627fa976d36a5d75dcbee336b9d42cfdf9ffac75a7747d9ffcbf593f45b69fa1754fb2fba3ea169fdc96da7b45f98dc8ee0b6d3da6fac7d63b25b58ecce52ec17573725b91dac76a3f3d9a7b05d9fdd66d13a5fd2ac618f36b1f52dc9f6dfe8bf9eed46d53b59f9ed3bd7efc16e7f6b9b95dc46cf3b3fa47f279abab1a8fed5d43eace58dc8ee4f1ded13ab5f4ae9ff52f65bf65c9fb61d93d2ffd4658dc46d63b47d95fcbe6adb1691ea5f53f4bed9772fd57dc66e5fb23f8ac3dd40dcc6e136f3b (by decide +kernel))))))
    (s 174 (s 84 (k 7 11 0x25fb0ffaaecce97d07f61ecaee2b6fbd8edc3f4eb34f53ff15b6cdbcf65fb2393f6afb99ed8767b48ee5fb55f91ecf6e0f695d4feafee5f587d2ba9fd5fdcbeaadad752baa79ab73db95da4750fa9f9736a7a33711b25ec8e97eb4ee1fb3bf88ec8ecebb09f75da1eceba5b95f3afd3f71fb (by decide +kernel))
    (s 64 (k 8 14 0x33eca7e1ff31dbcfad752b4c7d936fdd33fca6e2b689d4afbefe63476dd7b07a63427d13b43d5afcc6e3b667d4fc9198bef7d45ed0fe0f266d6b719b65d9c752b50fe1fa5fab737638eb7691dacedfbaabda1dbffda76fdd97ec26dd775fda3d43d4aec1fe1f2cee47723d8acd3b97ea5747b606e0f21f52b3f6dd765bb7feb4fdbbb23967e99d3dfaae7ffb4ee8768bd7ffb4fd7f687d97fc1e7ecebb26dcbf65faebb84fd076ab4f6a1fb77647247e87f19b7bead7e3b6ffb62ea37ccfeeb9ab41ed9771fb75ebef4f3ea39ef32f5f71bee476d5d8acfba63b15f83dcbf6336f3b98ebcfdabef3d98fa57dd769fb57dcbf60fe99d6acd3d58dcaee87ad39eff1fb4aea1f673ed5b48ead6e7b6a5d53ea9f5236b5b8cdc7f513a3d8f3427e7fa3df3cca5bb1ed3648dc1ee53b3d9f772fd5dec8ee5fa5bf61dc3edbb711b (by decide +kernel))
    (s 74 (s 136 (k 7 10 0x273b09d84ed3edfbb43a7f6f3b53ed0f647e71d55dcbf66750f647687b5ddd4f667eabf91cb3b87dca74e3aabf51d3fd79dcaedbbb3da676a3d94fd3fe73b43b6efa4767b723b7dd8ff557f2fdaadc8f6871fece7aa39bbf09d5cd3db46dc8f65feaba47a73d38da7ed37707b4feacf67be8df4dcabb55ec8e7bdaaf4f7aaba7ba9bb91dc3eeabb55d9cda2f51be9b9fb4f6dd771fb (by decide +kernel))
    (k 8 11 0x273aa3d7eeaafd6772bf94dcef6bf2bf5eff31fa8dc8ee53b41a6f41e97ecc6d33a9f95f68dd69e97ee63b23f9eed0ecf3ad3b3adb4f5ffe77d55da2ee3f709b8fec7f6136d5d3bcaba7bf5190faabaa3a7bb55ec1ee5f26edfb4a6e1f731d44ecaee47ac9d69f9dee63b23917ab3b65dc7edefb57faaeacfe473ffdd747ee13743d4dd1ff87dc76e77b51f94ebcf6874cee53ad99efacbb95db6759341ee13ad3da0dc7eeab689d46fb76db3b2bf87ed07e3f761b6cecff5b3eabbb0ea2755768db48ea2679eae6d4b687d7dea1fdb372fd8fdb26e63715b (by decide +kernel)))
    (s 34 (k 8 14 0xf3d2fcf7ab3aabd33d9aed4be59d57ec7e5adb26e23a6bf2afad624c73d7bec47cab641b5cdc7f613ec5d8cdac6cbfa9ff30eb26d6bab9b3adb2f63fe8bd2afc46d2fa8d89b47fd93729d88c75f6cd9c6e33ab9f88e9c6df7efbd8cebfeda76afd45ccb9a7477473ab1a336cbd84daaed4bab5a23ec3b62e9d662e9274eb673b5acafa9f6a5d59d98f51fb3bb43c7fba1dbef60f447cfff0fd91eb2fe136c5b6ad9d753fe879f7f11f9eed1fd57e9fd97da1f56348ee136abd9de9efe5f707b75da26d47a87d62fc3ed63aaf957ad5f58c4da3f709b97eac74ff6b5d52c8dba1fac75a7711b51ead755729643dcdf54becbd62dac6e33691b (by decide +kernel))
    (k 8 14 0x9bd7ecc5adbedda53f0ff69eb77d13a71d64db0f573731b8ad97f573476d33b09f43ed0fd23e89963456ec3a89d4cd31b8edac7687b3ff83cf7f4cfad6d63ac5b8cdb2eceba9fd5ffbcf53ff2fb46eac6e2b6d9b75eb574f3ef7933a6fb91d9d751fec9f91ebdfd93b2fb46dc1f5336f3b9beae75e7f2fb75ec8ed3f6afb3beb57cf3b3da1fab1ba1dad76833567fe97eeb73ff5bb6d5db5ec3f67f743b91daceccfa8b8f352fe47b2fb58cd5d97fc1ece7b4bf7ffa6750f733d9dcabb7bdb2ee2bac5d7eec56dff6d3b9eeafea1ed0f6d772fb97ec1ed0fa9f9fb6ebb8fdc7f5efb1ffb0dc7f573f3dba2fa375efb33a9bb2bb7becbe8fdd86d0fabf9bb715b59ecf7d374e754fa89fb0db776b3f2bd91d39b9edd0edab711b (by decide +kernel))))))
    (s 149 (s 84 (k 6 11 0x3ef5ef457e0f43f50fe99a4bb0fa2b47664dc575f7f0798770fd4dfa8e61fa16e776ffd46c6fa4bb0fa3b266defa9b9a727edb3687d5aea66eb3a87d87fcf6e0fb2fb61daff64bb07f9edcbe7ec9fb88d92f5ffadd9fbaebb43db4f53f71fb (by decide +kernel))
    (s 74 (s 136 (k 7 10 0x123d91ea1ece7b51d4dd23b4fdaff4e3eabf39fa8e9cecf767f723b7dda8f64716fd3faab8e7f55f92c71b55eacee0f687d97f9c7687a87b59d23b43e9c757771fd37ed4ee0fb5fb59da3753748ed5770fb8aec9eb7fa2fe7bb33dabd43baaec9ee13741d9ed3dd46f9fea1dc776abf3d9fb705daafc9ee7f6f3b (by decide +kernel))
    (k 8 12 0x107da8ecc7d93f15b4de8ce3de9c75576a3b9fec9fde768dd58d15f69dac7663b1d993685b9ddbcf64729f687e8df7ed3fb82d51daaeac7cab69bd5adc77e7fb27b84da7f563af3b7bd15b4fece7573496e5fb15bb6ea6fea348ee0f6cbb91ebce4fd25f91ec8f557725f59e9ef4ab69bf7ed29b87da474e31c76b3729f3dea7e7dfc1e98dc56db3723d82d31d8adcbf4ebe9ff43d09f75dd0f65f57f5174ee59fc8e55dc8f53f707ba1ec8fd0ff5fd9eec8ed5770fbb1ed0e39fa2f54774bf45ec27e736cbfa1ec27e73f1dd99dacedff71fb (by decide +kernel)))
    (s 64 (k 8 13 0x15bd98fc1f673719933addda8fc976ab719b62eb7694d9c76b735764b739b3feb4e38cb3d8ad5bb9cebff633725bccdc575ffb5b8bf791d2cd3fdbad19b92db76b8dd6f60ff25f9cfbff5ffb71b8cda16e77689dc1cb1f9becfe9edafe91ec8f50f67bd91fa7edd7685d53cc5a33b099636f3b38ec968aec27dbb707b44ec6652fce74b3f4dd8cda46f1bab5a1370fb88dbff567ed393faebb75eb4e5ffbff60f416ce36f7d98fa37557eebd4fd9cf5471ded0b1c6e73aabf26dd6ed67a99f43d43d55dc27d67b43f69d29b8ccddb69ea7f5d76a7b8fdc8f533b23f43dc17647e9fb82ea47623699d6ac7fd8ccb1b84dbcee3baf3f9eecbee0b3dee5fb23f3dfa67517ef3b39ec7fcbfe6f9576d5d51e9f6d3f707b7bed8e94fd0f613745f4ceca6aaed36aaed3645dc66e97719d58fc776330d6d0fab1adb73fb8cec676776b5d8fdce6dff6cbb (by decide +kernel))
    (s 44 (k 8 13 0x1fbb05a4bb07b7eecff5ff719f58ebde92fc1edbbb15b7feaafd93216e77705d91f9e760bef3b43eaae3fd4ff84ecfedef725daffbcf53ff3fb83dd37633f1dae74ee7fdb2ee3bb45a2b366dfbb3df5fd23d4ffbaed73ac59e773fd42d0597f41ee236fdd4fecf7557707b4fed0f64773b9ef743da2ed8fd0f32edfbab3b7fdc7ee0bb23f8ed15a0bb05d79fc775ef709b91ec1eeaf723d58ecffe5f456ee76cbf62e9ff573f25b92ec9769b63dba8ec56d73afdb42d11ba2ea7f61f2c7623725b58ec56db3743d65ceba5f3af59748fd0f707d97ec8e75da7ed67b45d91dc1fe1f2aee97b29d7ed45b65fc2765350fdfb517e87b33b59dbfee3f785b (by decide +kernel))
    (k 7 10 0x46760ba51f64da2f493f05d1cda3f4fb156d97a75f2acc3d28da1f60b126d1b6b9b65ec6684d0591bf05d8cc85b58dca760b2e762364dd8ffc4684dbff677f39fa5ebff5ef4fedd7556e8fafbf9ffcef5ff74db8cda46e7ba8df62d1ff8ed4dd9fd399fff19bbaebde58eb2ee1369fd5ad55fa6cbff9cecf6e23689b (by decide +kernel))))))
    (s 159 (s 84 (k 6 10 0x23fb33d35fd0653c9ff88dccf623efbf4ffa7f5ff6d3b7bec97e0feff9d7a87b59db67533eff9776fbd8cea1fe77725d9dfbdf67b3eee236c3b (by decide +kernel))
    (s 74 (k 8 13 0x27f5d7afba476ffd5dfa7f64baabb57ccb8e76cbd83cb3b98ec1f60fb41d88d956e2b496de76fbd7deaaf5974cee4bafb95f48ece7723d59dd46d1b72fd43fbfe8feaaece7eabd7fc73f91e9eed6773dd92c8bd8afcc6de76fbd43cffa4bafba0f3cecff729db6fc7e8afb6761f44692d9c6e87725d88fc1675fbee91cc9d8aec1ee23426a3e95fca3aeb8d768db2fe9af53f671ba5e9ae4ffb2fe8fa97fa5ec97d3f67bb3deb274af68bb3fdbcee4f6fbda1ebaedd7ab3b43ea2fdf74968afbcedfb725d65d05a53af7f92ebfee4bb71f45ebfeedbb71f4fdbeee2b6d3b (by decide +kernel))
    (s 64 (s 184 (k 7 13 0x105d9ecdda53ec9aabb09b7dec1e93c91d2eea67d6b685a8767ff69d11d62dca759342620dde6edbb29f88ebaf63f73db61ed0fe7baf791b715d69db76e3fb11a77b75f83fc5658dce75ef705a4b659b46eb167bfc4757f745f8ac61f53e917e4f3169eebdfd1b6b5b44dd7f557ec3987b3bb83fa9f5973eed6bb11f65d1f9ef691dbafc8fd97f55d58fceedff719b (by decide +kernel))
    (k 8 14 0x115d83fbff60f1c66ed19b8aecc6e53b39aabb19b92dc77593f23d8ed39b9dc85b9dece7e5341fdfbb31a0fb39d7fda46e33745d7becbe8cfad6e136cbb7dec8fdd7afb93f75bd65c7fd8ad05a4b6f3b57dac7613b79f94ee06e7b707d97dcf76ab4667bdc6767beebbb2ead7dab4f7df7ab5faadce6e4bb05b88da7f68f34f68f32f50f73bb55ebdfd57b0fb91dc7ed57a91d8cdbff6b74c6cbfe71a3bac9f62d25b3ee967e632d756baabf48dc66e3b42665d96767bf25a9bb1d96befda33711b4fec1f59749679dabee8fa91da3ccbd43dceee3f679d99eccf60f6ff923aa59f775fd55fcee83ecbedd7719b64c85bccdc575ffb1db64fa6765341fe4fb09b65dc8f67bb29b7dfb2f65faddb83dc9688dc8f64ba79f82cf3b35ecc760b69fb57da7f68f34f5573dfe1f48ee3f785b (by decide +kernel)))
    (s 184 (k 8 10 0x20bb27f91d05d79dc97633467633b09b99dcef567a67d55dc8ee3f6f7b65ecee6ceb2e92eac7e77719b7fdb7766f49694ec57667745d5cebdee47711bacea463eeb2f563e91b92dd1f5efb23b53dc66df7711d94fdb767b49ee3f30f5bb3ff597719b8fec4648eb2635ddd76ebacbb8fcb1b99ebce9dcf7b75ec16e4b707b82ec9fe0bb23b5cec47de7723d91ea7e8fdc7f61371fd82dbdee53af7d91db6767751f67721fe67775d58fbde91dc66df76a7d6cfac7597725d58fceee33effb93ecef66732f67bf29b8cdcef63f6c3d9dfce7d63eb1d3efa17edbec9b79eb0e8ccfd9e7a8db5cdc96e0f645b (by decide +kernel))
    (k 7 13 0x64ec77e2b4a766322f5e7e9ff5cfa47653715b98ec26e2baf7d4ceac6e4b707b65dae7647f299f7f3dd83dca7573496e23723d46e9e7de7709d83c6b93f6afb7becf7557517df7711f91ec3ed63affa4baf3f4fdc1ed7fab1a2b6d9b4fed1e55e9ef567eab9ef6eba4771fb (by decide +kernel))))))
    (s 84 (k 6 8 0x267577f09d64f9cf567266de771fd8eecef63f496d93725d8fcd99336ffb83ec6764bb19a77685b94ec8fe0f446d8766bd83ea6ee67afbb4deb66da7aebd4ddabee0fafbf3cebaed0b69fb (by decide +kernel))
    (s 74 (k 8 15 0x2e74f31de57d25f57eca7e1f6afd93fccf63f709b8feae765341ed5fb29d55fc7ee47f0fb65ec1e65ec8e8fdc26d4ba9ba4f47f647eabf87dc3f653727d57d3dd8fdc26c1b775bb0eabf5e748e8efc8f65341ee47b1fb9edc7f4e7f23d8fcb3b98dd57517b1fd55db2ece7aabf3bd9c6de7ac993f1fee63a59d38d09b9beace8eda67d9326ed6b751d98eb27d37f51a976f3d93dc97e0fec9da1fc8f533f23d8fcabb92db6764bf23f94dc3ee87aeb86748fdd7a99f38eaaece7725db3fc9fde7711baaec47ccfa99d3dfaaea1dc7ee13655b55ebcf60b326d3fa9bf1bdb4f563f1fd98fcc764b69bd7fd1db64d936e1fb05a3b327cf3685b87e947517e89f7debce4cdad6d47af39736fdb (by decide +kernel))
    (s 64 (s 184 (k 7 12 0x88eca764741ee67b07f99ec1fe77711a4b6c5d32c4da13a91ba2fa7f5232d6d93a85bbcddd7653f55d84dc2755fec9b88ecde3cfb26c8dc7f597427523745f84ead6d0b5e6c83707d94fc47623b23f8fdcf6e23b09a53376e77b1fa0ff11a0fab1b3eec16e4b659b62eb2fdbb517d1bb29f7bfad6d136a5d22c91f9cebfee1347f44b737d33fd0e7bfa7f57f6b5b7bed375bbeafd7bc91b83dce75ff685b7ed19b (by decide +kernel))
    (s 194 (k 7 9 0x8ee9e7647f07f8ed1ddaaec1fe4f709b65dc9764fef3f8eec964fdca761f4264febafe63f05b91dabedefb23f94cfbf9eeca75bb6ddd2cda676531c6e0f725a236ffd55ecced57a9fa0bb099ff6d3badebfe69fb4f5376c5d84ebfed976f7dc7ed7e87daaee4771fb (by decide +kernel))
    (k 8 13 0x46764b5d7d47a45b59d19d38dce76531e7647707f8ed2fd7ffbf68ef9ff65f3ee7fc91b8cdc9f60ff31aabb75f9eead6e33709b65dd0f49befff94eb4f537743d87fd7f49b41ed57723ba2ec2698ed2ee47a7ddbadc2683dd2f5ffeab9ef6cbb8fdc975bbb55f92c3db65ec1feabea7dc8eb2ed134f6e4b516dfb547523af7baaec26e3fb2f997699d48c77b5adc46dd7ab5d94f9be91dc9768749765f731d93dbcede7ad5f79ebee3edbae4fdabee73aabd8efb26d0b691d8cf97fce31e764b775d3ed31a132af523eb5d84dc66d6bb1db65dc9f60fb33b3aecbfdfb3ffda771fb1eea7f523467d6b6fda236ebd4ffa9f64b4bfd97b27b79dabed93acbd38cc5d45dc964dee0752374dd58fa96c53691d2cdbcf6f3ea5da6dcde3cdc66d0b799b (by decide +kernel))))
    (s 184 (k 8 12 0x4676473ce91ec67d67b11d55db4f53f71fb7bdd376474de7bec8fe336fbb6ceac7597723f6eed8e64cddd91d639976c9d4ccb196771fb7fd98f53fecbf4fea2ee4bb23a3f2aed8732f53fe97adfb1f917697d2af9ef517236d37066ec76cbd8cfc9fe67b4ff91dc1764b74db82ecf692fb26e0bb1fdb5cb1b92facee0f6a5d6efd8fe6f49750bb23f8fd05b84cc9b2ae9274ab1d645dc676473dfe4fb1fa47416d1b6b9b65ec1684d25d2afc66e3f237e73b05a77b25f7fd19b42dac6e3fb1d997af7f99e9ee45dce75ff6b9d65fbeee336d5d51c9fd5fdc8f63f29753f4cee733dee23775d7bd45d8ffac6e13689b33ec1fe73affb8cfc2642ec67dffe7bd55d07b51dc7f6abb29b83ec8ea6d19b7bdc1f63f416d23645b (by decide +kernel))
    (k 7 10 0x8eecbf4f3b23b83fc9f613709d8edb2ee47b2fa4bf23d84dc3e57dac764bf07f55ec9764770fb6cdca7563aa7d5ccf7b91dbefe8baddda1dc8f65f4f6e0f679d83ecbed73b23d79d0fa8b6b1b5cec16e4b711b99ec47557e9f8c7afd9ff6d3b69ea67d67f0fd59fc17d3775fd62cff997741d3cfc3fdef2aee4771fb (by decide +kernel))))))))))
    (s 149 (s 84 (s 100 (k 8 13 0x97ecbf627b2390b745bb0ed567fed0fd4f4f6eb7aa7a8b71fb8dea6fd87107487b558e374994771bd38ea8fda744ed2f73bda5d79f87ed26e0fb3db91d96751bad5b83ec6eaefad62cfa56ce3a95f83fc4eaadbff627eb5da2d0fba4dacee53713d38fcff5fff09d59ed0fdff659b9edc4f65fb1ff84fbf675db9f5fff13967713d7fd23bb0dc76e5fb4dfb0cb3d4ed29b87fca760f65fd89eacee1ff23d83dc4f61f586d0b713d87d23d4fd2f927b2f93f4a6edbb41b83db66e67a77f7ffb0f5c34a768b70fb3bea7f50b751dc3ecfedc3707ba4dcff60fe97d69d3ff89dceee4b675d40d59d20dc7f4f3efbda2d0996b206eb3b098eb779b8eecefea3f07d84c77f7dd29b8fecee73d59b38dc4f647b47aa370fd42fd47e8b725b99ea5fdd752f61f6f7a77a87f9dea4ee0fae7b4fcebd51d3bf7bd3bd87d906eb373bd87fd16e93715b (by decide +kernel))
    (s 97 (s 89 (k 5 8 0x107d43ebcecdfa8797ff07f7fe9fee67685d3ffbf750be6bb35eb56e1f687d42fc4f62371bb (by decide +kernel))
    (s 68 (k 7 13 0x317653f13daddcef62b6c5d87fb9f637729f8ad07b42ea1f62371bd2fc5fd3bc77d97d976e8bb0f8ff1e6e1faa3b7fec3e88e8c7dcf41ed7f68bb97ed27ee3ae1a5355ee2328f5e7709fa4eb9e7fd92ed0fab9a23aa7b7dd8b6e0fb47d99d07f45fc9f60fe8bfaddc3f4bf711d5ac71b5fdbef5a739f637753d49fa9e87dcbee37b0fa3b52762368bd5ae97ee0ff09b9ed91ee6fb138bf4a764744fdf724f61f757b8cebffe5fb0fba4dc3f5cf74bb (by decide +kernel))
    (s 131 (k 8 12 0x37eafe45faee7feafe51dd5f517b49b91eb9fe374a6e5fabfa23749d5cd15b16da4f43321f52739e40ea1e26dd26e53b118e369fd37d3df97cbfa4b647b9feae68ad41a37b29b7eda4f637b3d917e9b96bee7ba4ed2750b66fd49dc96e8bb49f5afae68ad9c761fe55da4f9c623dcf74e3b29b49ed26c5b711b28da2f57fb63ba6c8bd50fd57e9bb29d84c87b9edc4ecefb0fd42db9e46e9de5aec3fd0f64db3bea8e87ea1ed3f44ee93711d5cd8d6d27ab5d88dc8f68bf49f87ecf6e7bab5f88dae762b647d91cbf943a59b42d25b18da2f5cf70fd45eb9ee3765fb (by decide +kernel))
    (k 7 10 0x237b29a5f2d753b3f6e27ea1d4ec9dd7edaff50ff11b79dd1f6aff4bf51cbf9f7691d46c87d3bda4e5cfa2f61ff4df9bd13d5ccf3d87d49b43dad6ca3729d8cecbedfb44fc63ab9947a67f46ea1645dad6e1f65fba5ebfe43eaef5276e78d7a7fb87d97fd47b4bd51fbfee23b4bda4fc56e5343eca3723b (by decide +kernel)))))
    (s 98 (k 7 10 0x137b07f8fec6692cebb48ea06e7fabbd2afc3ed77aa3a27a71d88da8f64b651b83dc4f647b0fb97ea47e3368fd69d2ff84dbaedd7a6bd69dc274ef3f651db4f65fa87f51d9c6d2325ed1fb13f51fa26d27725d1ac93d8fec6f6537118e3711d45fbf74b7ea3b91ec27da7713b44da4f513a7da13a71b51dc2748f34ed2f69fb (by decide +kernel))
    (s 92 (k 7 11 0x8fecbf623651d31fb9fd77e8db7ee98f5f7ef7d79db67d1771fd8ed1fd6cd15b45eb67e37b1fba5dbf651da7ede7afb9d742768b675f46ebff65f1c6cab147683a91b37e9d6e27b19aaf723d87fa8f53f41ee9374bb35ea37ce33f6e4b6bbd2afc76a5e957d1b66fd28ec8fc97b2fba5d9d6e2b65fd2df9df4a36a392b693b (by decide +kernel))
    (k 8 13 0x46eb675336a1d7fd98f64757f60ff29dacec66e1f73bb75ed0f60f663f51eace87fceedabee1a23687b8eecf76236b5f4aea1e5afa36e97b2f917b19d99cb390f70fb7fcd5b73dc3f51f1d74e74f7d4717ed1b17f5671bee2bb4bda9e906e27667d51dc574831cf4ef156d2b6d9b92ec974eb6e1b3fecffcb7ab3aa735687dc5763343fe7770fd0df94e3bf8ffc5ba6fbc1f97f4ef0c6e5f6ddb49daefe3fb1da5f4276a7b07f97cf3a976fdaa7ad9d31da3ea9ec4e97dc975f768bb7decbfde734ed6ba75d44e97f4af749b42db7763f6e1d7ed11b45ebafdf7366d4769fb4aecbf49b71ff97e9de5afc46d3fad9b5debaf60fa8bb59db9ed336bfb (by decide +kernel))))))
    (s 74 (s 92 (s 112 (k 6 8 0x92e957cc32afd3facb8ff6f3d98e9efcc3b07b87ec8ed576b5b30ea4fcffa9f99769db2ee9d74a36898b7a9ff3bfc6f59724ea5d96f53b3cecc36a3b (by decide +kernel))
    (s 126 (k 7 11 0x5dec97eabb57f22fcc6e27b15977b25ba4d9675d7a9788be8791b749d92fce652db9f637f25f8ed07d92fd26c43771b2aea2753f715da4fcff4b7aebb9eda36d13a55fa4e9e6d4b711b51eaee3be917ea7ee7a37a5b8c76abb51e9ef4ab276d2768bd55fce74d7a79957e89b4bd9574f7e7797768db28da2f53f2ae97ecee73d11977699b (by decide +kernel))
    (s 147 (k 7 12 0x83ec2683ec97f1b6f3d51fc77d2fb1193f709d48cb1b3ceb26e6f456e27afb957e9f96b715d79ec26e2bb3bb79ec1f64b741ba0edf692fd9f5e7b13baadc46cab6ebd65ca3d75ed4ed3f6e78ff6abd89f99f557e73b28ebae79dd2762bed9b44ecf7e0bf1d88bf13d79c738b76abf55ea7ed6b68db (by decide +kernel))
    (k 8 13 0x65ec3f5cf29691ecffe1324ee13a5bf2fe996d232d643daeeccba93d3dcc9b51db2f54741f6a769ffa0ec4687ce7b58ecde64cb1d75eb26ebf6a5d4bc49f4ee966d0f69dd92fc4664c75b5aea66e47755d5ad11f4beaee58fc56e77751b9eec5655ead6de7b0fa672afd9725ed0fa7fa2bb07f7fc49f33fc9762b156d63633d89fa5f4ffe63b3fea4ecb3711d84daeee4ba45f2afac7d57ecb9b315f4a3a6bb55fad6d6bb0fd55f867533655f92dc76a5ebaf563715b88ec26d77751b44ec3f4af6b5f55fa3f4f7e87d3ff98ed1fb6391fa5bb49daeee8768db (by decide +kernel)))))
    (s 93 (k 8 12 0x175d8ee9ef4f3f11baedc2753b699d3cc8db83e93e48ebfed3765fd87d43f38f9cf51b681f55f99f623a8bb59fa6f4c76e7f7fe9fe65da66d6b731d24d29f55e8a76bbe9d927709b84ea46cffa71da1db2e3cdb76e0fb05a77b05a23157693659b9eec3f537f11b87ec575971de24dd26e1367bd88e9cecb3aebd9bd9fed336b1b8dec4e49ea2f537f5fb52ed57ea370fb94ee17ec324770bf3db94ea4f5cfe7fb87e95752769bbaadc46d37b0ff83cb1d48f896e47b43927a9bb87fc8f527a9bb83d956e4b743d46c71f49f9c74eff29d46dc3edf7456cebaab91b1df5cfa9bf3fda4652dc1f54b4a765f44e98da66dfb6d9b (by decide +kernel))
    (s 95 (k 7 13 0x267b0f9abe99d55d11d8ad8bbabcd9b45ead6d4bb57d49daae51dc475b3ea3967a87b9dfb9e7dea1e9dfb9e49ead679dd0ecff67fd87ec46d27b07f59d25b4cebce7beaced6b70fd88d67d87d11f84d987ebbeb5a3bb2590b6a3b70dacf4ffa8bb4cfa6750baa3b70daaf5c3eabd89fcc6ceb4c74ab1fe4cdb66dfb749d88d25d88d53b4ffc974e3a4b947741d2afa76d576d9da3fc57527f3bb7ddd4f4f7ea393feebb93dc4f64b54ea4ebee6cd1fa5f715d9dfbee49dac762bf099e76d3b (by decide +kernel))
    (s 100 (s 146 (k 5 10 0xffa7fd75d418b3e9db75ea5ee0ff23d73cd9a1f6d3d45d0fd91fa8f60f685b70db9f5fff1db (by decide +kernel))
    (s 138 (k 7 11 0x25fad3f97ed0ee53f2fdbcfcef5f7477e131c6ea373fda3ed5fe876d39cfb43aaf51fedfae7abf4beea36a3d97f9fea8fc275a7747d93dd56e77ae7da8fd1fd1bb3bb83dbaf68ff3b91bef3b9fecef51b71da8776db9ded7fe873df5f721eeafb5fd79d29a5f709baedcc6e4fb0f8ffb0f9ef67fd87d3bd94d07bb6dcef563f27d46c41bacdbdf653f05937ab5d46da1ee63749b (by decide +kernel))
    (k 8 11 0x11fda0fbaf5475076376cbf75ed7fda747ee63731da9ec6fec34c68fd41baadbff65f44e93ccbf46e9e67fea16e1fb59f59e967e836b5b8fdcf6ea3b1bf83fc7f5ab28fe136b3d97d0ffa4dbdf613f43d8dda2f54734e89dd56edbb31d84d5ff87ec263cfdb6dc3576e87b1ff84fdb7e3fa818a3386d6b73db94db2f65fb2390feb5d4cdbaed97b13b99ea6fcffb3fd8fc8bb5afc7f547743b7fdc76e87a7ff70ecf7cb76ebd84fc6e39e9be59e9ee3fdd0ee4f32ee87b29afb4275c34f6cef739d8fea1e98dce7527b1ff84d31baada76e7fb819e7a7bda1dc26e3fa87afb731f4fed66b6fa2f597f53d58d43b84dcf6d0b705b (by decide +kernel))))
    (k 8 15 0x55ebdfd4f3df557f77b43ce7963b05f7eec164bec1ec6768b933af7d73cabb43c75b55eaaf52f6fdd43dceee3f6ebd7bc9bfa1fb4e43eb86e5f671d7bfb4e6aea5ed57a97f4bebcedcf5f74eb3cfe2bb3bb7bdc7ed23aa3a5f63fb75ea1e91fbaf53729e58fa9f5336f3b79eb77d03ad3d58dca7627e55d9ffc46e2b366ccb659d9beb66d1b693b31eac673d9fed57b1bd94ebcfe273ded336f3d8dd13d7bdb66dfbaabf6ac97b79ec7760b4567bdcbf6276d3b37dbf74e3ab3a0f67ff49ec1fe27af3a4fe778b7665897a79b3ffa76e27b05a47b139e7547627e85b3cd09b69dc1f5b3e97b38e98fcf3a71a27709d6cc71d70dc1ecc7b13a53ae18ffe71d3cc63b83d906d4769fb89ec7684ec4f4e3b1db6edc7f60f667d70e9fed2326e91da8ee97b1ffa1fbdecc7aa39abb3fa83aa3d8edd576536ddb55eacee87729d9ed05a4b386e0bb3da83eabd5afca6d13ad9b7edc6edff6cbf (by decide +kernel))))))
    (s 89 (s 64 (k 8 14 0x125d9eea1fccfa7ff89da6750fb1bf37fa26cc31fe65db575d727fce7a99b64d9ff53f19f517266d7f6b5babec8fcffeff8efa7f93f709d4dfc3f50f723d7fd43f8febcfdd767fb32eb5675c9fb64dc27613a579ff711d84ec66d3f6bfb51dc175ffaf7d51c71b8cdbf670c7bd3bea4ed3f1fecdfb0fd33d9fe3feac6d8770fd3bca3a1fa779473ff61f11ee33693d3fdafed3b713d55fd1f4fb2fe7bd05da9cebb4fdb9e69dc1f4efb0fb83eca74bbf49d58fce6e1f693b9febde83c7fd37c8df4dd39d4cd09a8770fb91dc1f563f05d58c5fb45e9bed0f43fdcf737d9fec8ecdf1bf4dfa7db5fca1b6aea2fdcf687d9fe9fecbfa7f8f768dd83da4edff6bbb (by decide +kernel))
    (s 164 (s 44 (k 7 14 0xb1d5deb4f62be41f2ac7ff5dfa5e58dad752f326d1b6d3d4deaeed37ad3a4beabd6ad15b4edac7da7a8bf89ec97e0b25ed9367db22ec27543707da6d75fa2d25a6321f64be7db64da16d3faffd45fa77dab661d3efbdf4ab697f82eb4ed93707d87d29d89dd176a7e9fa53ef7b6cdaef627ef7a4bf0591bab5b70d9c6cfbb099c33f68aebf7d936c39a71ff53ba9fb4fe9fe9fdbfe89fb4f60b6b1963b19da9dbded976d9d4bcd389b689b (by decide +kernel))
    (s 34 (k 8 14 0xd3d4bfa1649ea7692eb2f6876f7d92eaafe276d3b8cc85b84e927d93236d636bbd92fb6683eb67e8b709d24f94e14c3db92ea76cfbed3d37e9de58f926e13f1990b6a1b24eca756bf0fd70d25b64da864ed09d24f97f493ea1b7eeb66dfbb0fa4bec9b42d986dababbd51cbbd46da87493e8bb70dca761fae1a4b693d3bca38a36b5d91ec16e636c9ba9ebf689fc97527e9fa0f759d87db66ce3711d51ebce4eea7f547711867ab58ef629b88ebf7c83713b82ec17453649f45d3fd9ddc3e38dc475ffad5da3dc26c9b6bff89e957d6b4a7d6ba85a0b6c9b4eeb0ecc3a97f51c9da0ba9fd89dc6682eb565ad7db24d9874ffe7b8df286e0ba6ff45dbaf673f13d9fdceed97689b (by decide +kernel))
    (k 7 11 0x20ba85963e85d8ae9463ed9f751b49750b639b58fb575c31f624ca1b8cdad751bab5f45d8a74fbe97d82eaae69da16d63663d24fa17d63ea1b84db874abeb5d55da7e38fac764beb1d8ada963edb66cf7a61f4be957cef715f70ec96d6bb05b5ae9c7e2ba61b46dc574c3e51a8bf3191bb259a7156d0b6c9b5aecffd97a8da0bb41f82eb26e231c6e876c9d7eddd756360661e9f6e13466d43a9ff82eb9eda7689b (by decide +kernel))))
    (s 174 (s 44 (k 6 10 0x20fb29d87da7f5ffb07a1f266d7f6e1dbad29f8ecf7b46eb8694fa67587a9f943f57b6cd19b89dca75bbf09d69fa5fc636cbd6ec65b8eead6e8b6b1da6d29a33f59db5d5fa3b44f677731b61eac648ea36dbb715b45ec47517e878e3f43b4dcd5b (by decide +kernel))
    (k 8 14 0x163a7ff49fc5756b466e13457563eb1d30da76d17ab5d4ed19d2ffaeec67eb1d2feaefd7f63db3ddb875371dfd6be5db4cdc67563f09d98cc9b3de9de5afa66d1b6b5d52ce1f6aebff597f19fb0ebff66371db88cb5b4cd997557a9f96b6d9b84ebff63b751d8adb2f61345698db26ce36c9d7bfac665fc676276f7d65fc4756ba99b89d986c7bac9d2adce763332684ed06eeb711d8aecc7d93641b38da97663ab5b26da26d7fb43d69d09f8ccb1b64d1dd69d0fd64fbf6d2fb29dc0d956e8b665d50fb87633287c73ea1d24db6683ecc7d93671b24eca7cefb19b70eb2f623466e27691b43ebde65fd0fd136b5b61eb77653f13daafc66cffa91d32db66d776a5b6ac45b (by decide +kernel)))
    (s 44 (s 194 (k 8 12 0x89ec8fe13b05fa0dc46b8ed1ea8d15b55ed7f4bf685f4ed1db88eb9e55ead66cdad7613a85b6ad57d73cd9a27729d84cb5f6ad09d42dd6ec9b691d46cb5f6acd9d84eb26d0b65fb9edd6763bb29d8adafee13ab5f8acf7b73ec7e82dd0f56bed5a13efdd7bd15b5aeb9e8fd05b2fdd6762bb1fd3bc8da97705b3feb4e5aea36def6cbb48ea667eee3ed93b09aaf6e7927aab9b3713b98db6750fa7fa87ed39c3426e2ba7fd5adca6dbb711d83ec4682ccbb4cea4673d11a536f7d3ffac7d63abbb6cdc8f6a3f57f73d05d69dc4f563366d93725b (by decide +kernel))
    (k 7 13 0x139da9d11977a87f84ed07cefa8da8b723d9cdc16def32ee0bb05db6da36a1fbdf60bee1b69cfd8bf74dd9febf6a2dc4edffaf79efb15b5feac66add3762b2d76b3f4da2b17ee6f6abd5afc567bfb2ed63b15f6ad13b8cdd175ab41682ec466aec4760b75bb6aec1689d936dffafda2332760b65fb9edc6768b4567bfc4f68be91f84da4769bf19f7fdb76e53b05a3baf7b3fea77d636c3abfb07f58fa475ffeb1f8cdca69debffe33b4db4cdaeee27b058fbed3993725b (by decide +kernel)))
    (k 7 11 0x119d70ec17e135576132ef5473fee336b1b46e987d6b12688ecff5ff71bd7ff926e336bfd83cd9b50db6750fae1b7fec67e132c6d97ee7d43d05d84c5fb9dec8e3fdbfe5ddbff56be7ff61da46d2fa8da4ba51fbcfc17687f3fd89fd167edd86d0b6c9b69ecff51b38637eb8669d55b8eeca7647517e0b711a7b6b5daafc66d97709d88d37b94ec469ecd3faaec66e27689b (by decide +kernel))))))
    (s 64 (s 90 (k 5 8 0x11fd55fd2750bf1f94768dd75dc1f62315f547e3bf42da8661d9ef58b71dd98c47a33e6bd45f9ef623ea3b70d9ef58b6bfb (by decide +kernel))
    (k 8 12 0xbfd8aec175d76c9b50ea4e73cebd82fb2ec936bfd2df93f5fb6eb8c36c9d65c3bf49ceba0bb05d8acc9b61c3db44ebae30d9fed97b09f20cebd64fc16eafa5ff62cf7b62e97f5936b1b39ea2e24f9974b76eb97f685b6eeb2fcbfac9b61eb26b7dd3768bb058b76cbd82fb26dd7711d3afac65fd9e6e0bae1f8aebf75d7416da7725d75f9fede7a5bf75d19f8aec1669dafee0fb49f83ed5e49db0ee0fb33f2dfa1f517efdb84eb77cf75be1dfc1752767fb92ecc760b6ebb65da76cd7aab90b41f6afe93b7ee98649c85a23707d92ce1d89dcc74e349642dac748bf05fa8ec963bdc57517f2590b749b8fcc9b39ebef63fb118e3719b69d25d30fc274efe85a9368bd84d11b70dafee0bad59bb1ff6373767fda1f4cb4a74e3677d3fc93b3ed07b3be9e7dfb3aed976a3b (by decide +kernel)))
    (s 164 (s 44 (k 7 11 0x8bd65fc97e0ff07d8ada17587a7fb97ec1679f90757f217e2768bb6cea8642cf3f7bdae765fb079e71c7d176c9d42dbaed6b73fd75d07f93d23d8afc27e33705d45fc4f517b07b61dc97663417dd76fdb4edd675ef48e49ec1fcffb5fda3d27b25eaae9ffd1fe67713b65db7769bb27f88ec9fc636b9b8ceafede7741d88d27f84ec66d93b11d45ea7682dae6dfb6ebb4bdaff623f09963b05b82eb9ed63b05a0babfb64cebb62ed1f597e85d9ffd1697dc16d1fae1da3dcbe7edc4ee8bac9f44eb16def6d3b (by decide +kernel))
    (s 34 (k 8 12 0x1e7b3f9d737764752fd87b3fb7fda5f697a9d947729d4eec96def6a5d5cfa775d72e754b725b62ee4644fcc6dfb713b9cec7fe67b1fa474a6d97a85f45cc9d38ea365cda5ed73a8bf7bca3b4ed25b83dbf7573ee19a7b07d4ecd3a976d3da2db174efac9b3beae6e7f713b51ecff5e772fd7bfb9e44fb4ee3f6b1d44fa8f4e3e7da4b326da7f23b82d9ef683ab9b93eb4e3fea8e62dd07d47abff70da26d2fab596bae1b50db4f68becbf42fc4f4ff11f52f6a39136b1b84dbaf5fb227d7fa85b82eac63fda274e330f50b689d30da8ed63b09d44dae64bdb875d7ac3a136a1f38eae6d6b711b (by decide +kernel))
    (s 24 (k 8 15 0xeba79f65fae7597497e3345645db2760be859fbe5fd61cbf8eb719d42fa3692dc9f4bf1e74f3ac3b62c75b84db1760b3174eb7259ef711d88ebf6e9bb19b42ec4fe27aa598b74dd8cdc1f6a7b07f99dbae7edddee13b13f8ccd5d88dd76d1b22edefb13f91ecbe92fc1ee9fb23fb8fc26e5fac5d52d13b88dd46d47709d88ccbf64d11da8fb2fd93236d93b13f8ad09973abfa23727b92ec27597715d79fafee336cbd88eaae50ec27d97713b62da5ee4bb13f51ec67dff727d92fc1ed7fa85a4b44f62b6fdb89eb87e0b69db42e9775176a3d89fbce3ddaaf5e725ed17ab9f82eb26dd7671fa8e9d630d9ef5e731661ca1b5ad9e76b3f11f44e96fe6f426cb7ab1f82da8f613a79f82c75b84ec1658dbcf57f6c99d76e798bac9a8ff2fa23b2fa136fdd8ad85f29ed1f59772f867705b89dc17513ac5b8aeb26def6d3b (by decide +kernel))
    (k 8 12 0x92ec668acf3d58ccbf3fdb2f5b33df65fe4bb73d05d65fb6675ed3edcf1e6d13ac39934df613eb1f44ebae82dc4e65d9feda768dd82f9c7c7be8dda6eae63eda974e3649b6cea4f51b2262ddb674b7ab9b3af9c6d1bac9b30db67517acbb6ce9de65d83b47eaffd1faebb7fd4fb38eb263fd9e6d47671d62ea3650eae75434decfb6cbd52eae6ce3649b73e97fc73ecbd9bf926e4fb198bb679b3aeb1764f176d63227d93ab18f3741d5cfc1f527b13b64d9c6cab705d73ec8eb1f96ed7fab98e36b9d79fbcf597737ba7eaafe47157653715f3eebf7e0b6c9b30da5edb3a61f61ea86d1b25f4ffef7d46da5f547af38f7675d75da2ece36b5b20e9f7c5ba55f44dae75b3a41b3afb6764b48f62b6d59cfad996b639b38dc9760b1d63cdb9f627b0592fe75d45db2ed97aa39d753e75eb4e73d9decb7ab9f3afa4ecc369db (by decide +kernel)))))
    (s 44 (s 174 (k 7 11 0xebd97fafe45fc57cf3acbd8fdc4e6eea3e44cbfd6ecc99176b1d61cc98ff715b62cd3b8fec4e7ec87d6efb4f5a7b2fb79cbfb97eb26cffa9391beb9b8adc674abf1fd50ec4feaf709b62da5ee33b51d45c75a13a77b3b67fb8afa76defb29f8ccebd8dcf7aaf6c9d5fcd9b5ceafe7beaaed7fafdf75dc7ed7fb139cf6b5b (by decide +kernel))
    (s 194 (k 8 12 0x3aed174fb689f65eb76d93aebb75eb176276f7993ab1b3fdbdf57f427d13ec990b73dd84fc576b3675f58c85d82d2fd8dd31babeb9e92db26cf36b9d79fb175436c9d38fb768fd9ff467417ca7a7ff43db2ee13ac5f82ec5618cc9b38ec9fd73661b5fe9d7597705d1afb26cf36cbd84fc2758b6bfd31fa1e55cc9b42da5ee13ab9a67eb9d75dcc75d7f05f69dcc76a3457dffa93dabdb275cf725ba8ec57f3b6858ff751d98cfdb4edb27653b09dabda86de7aeba3f705d75faae73dad6cffa75f5cfb2664e9e7e7b6f796334f57f6d9b (by decide +kernel))
    (k 7 12 0x64ea1768bf23f2fdc17593eebb75e9d637d3dd3cdcdf50b6cbd91fc5675c7fb44db0f5e7abfb6ed9ef627f27d8ccd3d6edafee27ae7f88d25f3febf646d05b5cdc1762b53760ff57f73d25b64d9574fb497da7b13b64ec97edb44fd976c5b4bdc1f68bf4dd5ffc56db36c3d8aeafed7fa47b8cfbef60b34ed93b15f82eb9fe4b67fb75ec567eda76e47af39efef3d73cb9f50d05b39ebafd0baf3b50eb0ed7f6b5b (by decide +kernel))))
    (s 174 (s 34 (k 7 11 0x23fa57f5afc67633ad9b3ad90673e97fcebed9f30dc675636b5d24fa5f58beb5a33697d84d997dd7ac396be75b50da7752f1d75476d3d3aea8ecabac5f62e957ceb697b49da9752fab9d45d9d6dd76cbd51cd5b44dbf75d71fe8feb2e88c77d8ffa8643eb2ec936b9d8ffb2e50d118c3697b7eeae7d933168ffb17493f09f69ebce8fdc4649d9975a7b09a8b6c59976a3b75ec7fd17b199436b5b4bea2e5ffae67bebaf57f467e0f44645dad6db3671b (by decide +kernel))
    (k 7 13 0x8dec6f6274bee834e64be9975476c5dc0dcbf65fb31a37675d4bcd3a8bb4fa63739a47757b62eb2f58bea3baaebde69dc7ee1376fd75c87d98fbf7dff759d73eae6e27697d69d57f8fd09b8edb2f5cf4bf663eb5da8da36d93ab5f4ddad75fb6c3d79ecbfd7f6c99a7715b7feb865fcebd5cf996d63b59a5ff23973b4db8adaff57fb1fb45eb0e50dad6d63a8998b719b3ceb8761336767febfb3adb0f5fbab9b52dd57573b51ba6d15b6acd9d1ee97646cb9b5fea66d6b711b (by decide +kernel)))
    (k 7 10 0xfdd4bfa8e2eead7d1b6758abae18ebee7d46d906cbfa559fbe85f8ceb66cf7a778eb2e6cc3725d30c9dd3ed97f633abfb92eb26d0b6b1b8cea8fdb3187da7a2da0ba61b6cd45b88ec666cfbaf4ff727da2fb5665eb16d2f655b84ec1664cc3a0fb1197f685b23ec67dabee1d82da76d13697d5ad29f42ecdf56b719b6cca1b (by decide +kernel)))))))))
    (s 89 (s 164 (s 145 (k 8 13 0x51ec67e8bb638ffaa395f52ed5fb43d70d1fb9fd09b89d9f753ff3fd4bdbceeafa5fda1cb1d3ed9fecffb87f84ed5ed476ffb9cec4f68b6a3fabfabf697697d73d25da8fca6e67707b65fd2f68b44fd2bb0fb3fe99fe97aafb83fa075534f7753729d55d43abf516e1f725b8fed0f61f44fedb6f7d87ec96e87af7f87d13ba2dc56ea7a93f4fc81f44caff70e9ff4e3713d87c89b51db4f627f319a7a598fb685bc2e9ef4cf6e1d3dfd0ed6b705b64da8767fe9f9efe9bd89d0fb42ecff5436f7f94ea6fe27a7fb87da76e7bb3bd89dc3fd37af7b54db0ee63b37d57c7fd49fcfed0fa7bd43d43b9ffc26e2767bda7fb6755f707b3be97f563e7bb2dea4ed5f3ded4ba93a0ba81d92db2ed27aa9f6ad9f75c3497cb3f099efaa3f8cdac6dff709d58fa1f51bb05b84d43f89d9c75b3ab1f3edac76bff45b46e927cfb50e52dc96e1f6bbb (by decide +kernel))
    (s 143 (s 101 (s 64 (k 5 6 0x95d38e96f4ff69db7fea7e33eb9ed47745d2df9be79fabed2bb11da1d45fa1ed2ee0b6d3b (by decide +kernel))
    (k 8 13 0x58eca74bfe61f64da37d43b09d58d9875936a1d58c53b58e9aed0b693d6cea86c73ac99b32c6cfb729d51ea766ada374a3ef7d55f986d6b741d84fc6642db4f5ef517ea7b319cf3de83d4bb82da26d17b09a974476276b5d7bda8e7bed17d47b4bb82d9c6d93ac9d35da37e33aa3d84dac7cc3a6b83fa5fb64da16d3fb25f8acd9f3edb4f683f47a7fb47f50da2e28ec4fe0b34fd6f75dd46cd3d31dc4f547186dfbb07f82c67b9dda26d2fb4b91bb15f84cb5d88dc4ed473de44eb2682d9c6c6374bd70ec97e634467efbfe88ec26e27729d79cff9ef6c9d69fbde82db6753b2c6cb368dd6cc9dd6adbf7653b098ab6ffd4fec4ed3b6e1b44fcef62be55f8aec162cdc174a36c9b84ec274ff6d993b2c6d2fa8df88c49d5bd57b6ac8bd70fc26ce3695b (by decide +kernel)))
    (k 7 12 0x12f677e95d5aca395f1eed27ad9d5bda2edefafdd45dbf753b6abbade9efd5ff45d7bda5f4f7aafb9fdbcee33ab1f4fcebb5ffc9767fb05b82eabfe0bb3fb7bd15b9ded0fe8bb29b51ed0fe0b70fd92da3764b4efd47b3bd57dc16dfb713b92ecef61f681d7edbaed936a5da5ebae4fdbf764beffd92faaf687715b9deac7687725963a9f8fb216e0b6c9b45ec17517eaba87f3b9ff67fd94d05a131ff60b496e2357f52bb3bb7edc4ed6f6d3b (by decide +kernel)))
    (s 146 (k 8 14 0x4ff547abf8b3b45f58db4fe2b6a9d5ffb0f623ef7b99dbf7697e97d55cc3d5bc8bb75d5fdb1db87683f4bb79dbcf55fe85d58cc3aebae1fafcf3b9fd9ef5272bf59774bb54ebf63eea968cdbaee7766fd94ea7edd7abb97f6a9d65c87d5ddb0e54ea7f5b36a9d64db86ccd93ed87ae1d88dc6768f757b9fecefe8f59fe8fb3b97f74ba2b6ffa67707b58eaa658eac75b36d3d6ccbbd4ecb1b2cdc575abed5d46da06d93aa9b6ceac6c0d9f6d53b11f6aeca6dffb0796fb3fb9feadfebf50e2edac75a7efff46e93e5bd3fb65dceee8b681da0eaff557741d42fadedb36a3d57cb7a0b2176af34fdff6c9b98db6746327e52dbdf5ff4cfe972567bed2fdffb33b52c3dba3ed2e6ced1f6af73fbbadaff517ea9a67a97b7fc4fd7bd956e67affab7a8da83e77d54ea36e7773fb7edb86e276ffd61ca5da0fac7e53b45f64dc4ed6fae79d770fb (by decide +kernel))
    (s 148 (k 7 12 0x193b31f8ccfffa8edafd5fb51d79fcfee776afd79fd0ed77aa3947a95ab36bfa67681d7beaee99fbce38dcef66732ee336a9d40ea269eeaa6d17ac3f70dad6e23707b83ec1f60fabbb99dc3ed97b439775af57750eabdaef687f45b70ec46b7d33b83fd2f56bf05b61e9ef4f7ab5f61dafed5f4cf557eb5da5da7edef743da2f9df6676c9f7fdd776eff5fa77f4da1f713b (by decide +kernel))
    (s 152 (k 7 11 0x143d99ed7f5e750ee83733d75ebcea1dd1ed6ba81f40ea26ce3ae7a83366ce3a81877eab99373bb83fa07547ad5b79ea5fd47326dff681daacebd5dd5fb5fed0fd6f506ef7b9da7ff3bbadeb27def6a3d64fbfedc3a8dd5afa26d47a87f64dc16efbb05f5ad55da5ec16d6b226d13b55fa0fb66dfb6d5da3fd365feb4e51ead644dd06e13713b (by decide +kernel))
    (k 8 12 0x51f57feebf7feaeee83affa87ab7a8f687b4eeaaed6fb9197fec3da1fade88ea8e54dd66e9b6d5d61ca9f61eade6aeb0e54ddb6e97a959473f6e77707f73ea1f557327517e87f64eaaeeb368bd64fd36dff6b7da1cb7d69d6fda1dc26e87affba3ddef56f3ff6d76b7d69d4db87ec3f727f3fb7edceee276ebd5dec27e8f73ba7fb11b8aebdfe9bb43a7f67ff7ecffba1ec4fe87abbb61d3bf87db0f60f387d6bed5abbaa5b9feb0fd0fee1d65daee4beaaee0ff13d43eaae5adbdee8f755d2ce9c64bed1eecbb77b61ed2e9ec9da9f6b1d8afd569fdc1ed4bab5db6dd6760ff15b87dceee67719b (by decide +kernel)))))))
    (s 84 (k 8 14 0x7feca65fed5fe1371590fb3ba77ac39e7b37b8ddbcf667567e835676834cec2daff5e7f339fbab7d3bfc3ee77755babebffe23b37b9edc76eafa67d46ea1ee87743d79d4bb9dd23b89dc5765341ede7b1dd73da67d7ff09d49e9c7d03456e8bb61b73ec8e9edb26d7fa8bf89fb4e8aec4688ecf6e5346ed6f71fb8ae9c74c7a6bd43dc4ed43b11a6f6c3f5ad9df4bf3767fecdeeb3b3bf88d4b95f44edab719b46eb7768743fe47e93b7fd3bd43fafee37b07d9ddc8f527713d70e9f683dbcee37b3b9ff6c9b46eb569dec7e4add2fdabb1bf69d3db83ed2fd0fb41da2d5fd8edb26e1f677d69dc4ecabb1d8e3e63d8efa16d7f6b7b88e95687ed5e89ec1e9ddb26e1fa87d87e976ecb48e89db56d87725b (by decide +kernel))
    (s 74 (k 8 14 0x79ebde87d1dd65fbfedffb3ba6f46fdfbab7a7b2bf597ab5b4cdcf759371dbb0ed07e7b48ee27739d8dfbcf653f3db83dadf613ebfd5bd09f38dc27683f0fd94de16e53ae196f567e23f09a1f5e6ce3ac9a133f756bb11b84c89b82eb87da7506e73556e13b39ac3723d57ea36e0fb13d2fdbcf5176e1b5febf6e0bad3b5bd3db8fdc2760b3cf667476e3fb079b3aa5903186d2fab5993e8db8ada5f53b3565acb5d57c99b65ea162dea26d2ff43d44fad6d936a5da0fbf7db3741d5bed1ee13713b9deb2fe134a76a7e87d5bd3bb83da7f5a7eab993a85b7fdc6ee636cbd6ad07d65fac6e77abbf69cb1f24da47597ee1f94d957577eaf9336b1d42f9974b72c7cff691d4cc7bb30e9ef50f1c6d7f723da1fc3fd776d9b3fec3e46e967d0b1ffe0b34ed1bb05d69fa3698dc763feb6670da5ed93725b (by decide +kernel))
    (s 64 (k 8 14 0x2175bbb0fda5da1feb7aa1d9bdbded43b23d88dc27d57b11f3feceee33713b9be97fd1bb69f8ffc4ee3fb55b8fed7698db26defa87d44d97f4d7709d9dec66d431fed97713d44f99f517266d3f2fed6b719d44ec2692e97658d19b89d9ff627efff8cfbded13a7fd2edc67e132c62de9ffdc33ded87753d3bc77d38fc66de7a7fb5fda76e47a93d4fd05b98e907d1bf13b4fe9775e7e9fa276cbb89eb8679fafed5f6f7d87d23f91ea4fe871fee4ba59f94d05d84da36d7fb09a27f13dbbfc267fdb86e27abf9ffb23f7bdc3f677eff9abee790f645d43fa363dea4630c63b58dc66d77713d4feb27e27f05b55ea7e7bda174ffabbb98eb26dff6d3b (by decide +kernel))
    (s 174 (s 44 (k 6 9 0x48f613f1da53367627edd8cb70fd7ed07d87cbfb8eec667bdbff533f47dbad57b6cd19f89dad6d63a8d9b3b1fac365dd44eb26d93ab591b731b3be977d1b2c68cdc56e53a8ddafdc8f69bb15b88d1da876d5b (by decide +kernel))
    (k 8 13 0x77d5afa2f663b198abe33f98ec665ffac61ed9eed63ab5a33e9db30dc67563ecbd58fc4fe63477d6bb1df8cdc2650d996e33ab1f64c6bd3bcb5f6ac99b46dc67517b07d87cb5b5dd4bb79ecef61f71fdbfd07b5fdbff687ef3987ab5f8cfccee33b23b7bdad7663f1df88d09a3ba99f65fc8f6236b5f8cd97756fe65f4ce9efd6b6d9b89d9c6d0fab1d31da1f5ef2c665da67633eb5f58d13b7beb2fd1baa5d88dcf7533713b30dac760f2c762773da7bb31b26dd87633557623f31d64d906ce3689b8cea4f563366d9342767bb29b58ec4f527ed9f38da8698ec4fdb3e91b32dd16ec3a8df32ea86d43a8b90fa97b46c71b98eca7d87b19b65ec4689da46e87abf9136b5b8cec4fd872fe94ed576336bbb52d9c7687eb79ab645b (by decide +kernel)))
    (s 44 (s 194 (k 8 14 0x8aeccfe8bb11f8ad23b82ebdf5b3f59a1356762b745b8fdc17593eb7ad3a4fd69c43b48ce1d5bcd38bf737b8ffcdf6b3b53fa3d1fb91cd9da2fd675b3216e3b713b9edc4762b47763748e84dc57653671d8efb67e67b51d91dc26e27711d70eade84dc3f65371fb6edc475ab2775ffaddb32fb56b4dc4f5633ffe0b47f4e3a45f30da1f68bb13fa0d1db42da5ec9fb13f57db26d93b4190be9d92313e89fd07627ebb8cbafdd32c7db64da1edef5174ffe91f4ee9f6c8bf11d83d1593b196d636d9b48ea475b343f697687b8feb667bdc1694dc96defb43f7beccedffecbd7bec1692dc1ee67b15d82cf3b75d1fb83edafde73fe43fc6edefb59f4cfc268ae8f642cb59936f7da0cf7da3db66e27731b (by decide +kernel))
    (k 7 11 0x2c75ef32fe834e68feb0f647715da6dc27683713ba9ebffe23b09a3f6f7d84fbfe84ec7ee13b13bb6db76e0bb05d9bdc7fdbb3676b3ad9a3b697d64fc7fe0b713b9edc1f5ff2ff597af7b5adc1f56baffb6add4769b456e3373dd70ea86d23b3daafaf7b83cb1b50eca6defadd997b1bf3ec9da0b46f60f6b1b9cdbff69b25f5fff07963745d4eccbf7fec1e5dd996dab266e0ba93d46fa1649ec4fe0b1f6d2f6fdd89fabed93725b (by decide +kernel)))
    (k 7 11 0x119d84ea17cfba51b64db2760b42646eccf5ab4964ed8e764be85b8cdac6e53b11d9efc7ee4b5e7e23ad9f84d61ba6ed3750bf37a275d6d97b47d99dd56ec3a85d58dc96e33691b92ec4665ec9683dd8750b2174736ffb8cfbff60f41694da86e13b29d83dcf756bf19b65fbdf6134167fec66e6f711daaec26e9bb33daadc66e27689b (by decide +kernel))))))))
    (s 93 (s 131 (k 6 10 0x22bb198e3b4997f3deacea56e53673d89fbde92dcef6834be46cb7fa4ecbfdef24edbb6b7da3cffa33ae7ba1ea1f587f13ba4ea669eee0ee9b4cee5f733d94dc26e77b13f9dea4ee4bf4bb (by decide +kernel))
    (k 8 14 0x13dd88fd376c3f1da27775d9ecc5f8cdbdf6971aea5ed0ee1feff9efb3ddb9f91ea5cffb8cdb674ef21fceba9dd2dda4ee2765fb97ed2eaafd2697ec8eb0da4f5ef6ffa23a93f7ddb576c3ed9d48d4bb8cda1f627ed9d5ccffb5aea1f527246def6d5d61cfbb21db0f693b7f8976f7d43ec26cef6b5d61fd67613356e336b9d61fbfe7bd25b2fdc56e5fb2fd49d23d88fa1ee27723d8ed37d39ead697dc66ca7b2ff49fcbf4b3e9dda5dadee4b70fbafed1764b266e5ff11f43ec47e3349767b447e3348ed276fbb75dc8f5b318f6874bf6676d9da9c8bd29d3bb89dc3fd6f725d8ac5df89fa074e321ee2ba95b87fc4f6534567dda2f4e3e739233ded276ddb (by decide +kernel)))
    (s 97 (s 131 (k 6 10 0xf7d42ebdfdf773bd73d1bb7debdfd3f6f7d9dfbdf50fa85b7dda4ee2ba91d8cfcef623715a5f713d4fd3bd5fdc9ee7bb5bfa4d29b50ea1f50b711d89dcee50ec27ef7b13a37457677685b87db9ebfdc4f6b724e92ea16dfb68bb (by decide +kernel))
    (k 8 13 0x93d50d55f97ed86d17ab7f79ec9ee9369fd88ebcee5faffbb6ebdee4b74bd9dd3bd73d1bb8cd9ff637e87f49cfbb87e9af5ef711d53da1f4d73f769b4cea4fadf5efb3bb88d25b8cc77b45da3759324eca373bd8dcf7d92dc976934ef5ab749d42fa8646eceed6b713b2fdcef6373df5f76f7d27fc4762743ed0ff0fd87ebee1fda4eca3693d49ec4e2dda7f50f46ed27b3bb2fdc8ee7bb41aafb61f87ec8e93d49b8adc6f6aff27d97d4ba93709b97ebceadc8bf9dd37d84fc6ee23679d89e8aee37e23da4ed0ee77b13b45dc3f6274bf517f3bb87ec6eeff749d45eceee97719ba0ecf6aaec56d23aa7a7bf19b9eeca6df7689b (by decide +kernel)))
    (s 105 (k 6 11 0x73d38c8bd9bdc77e3322699ea2f627ed9b8adbffcb3a859fff25f89fd0f65f517e4bafba67715b64dbdf513b11f7dda7fd7f713d94cfbd8cda2f667e5ba2369ff88ebff6231aed276c5b (by decide +kernel))
    (s 73 (k 7 11 0x297a6bfa5e9afd1765dd3afabed932274bbaafb62da3750f25645fa3762bec9b5bdd2f64bf41f48d07f89ecbfdbbb25b87d9c764be75d92ea4697d976e13a91d2aea36e4b725d89ea9e2dd9d6cd7711d92d57f4adae6e47b0ffa2fc3f63b73ddabfc7f6ab506e136c9b97ecf653cc5b75dc974eba8df89d9d765f713d91fcbe53d9c764bf158b7a75b4fdbaf61f41ea0ec1fe53651d8adb26e83b13f97ca79ffa6b91327ed8b6fbb (by decide +kernel))
    (k 8 13 0x14fa8fd8eec9664fa3f65ff49b42db5754368fd3aea365cdccf50fed5b88dadee23b23d8ffa376236b9b42eb26e27b1fa4b3cfe3fb25a83e87b42e9d6d7f69fb97ed0653d07d99fb9ee67afdf93c57d3fd438c7f25d88f9cee1f719d44d43d93eaffce3226cc76bfda9fc47ce7707b9bec4750fa77a8f677d31d33b3fcbfb92e95f4ff2beea7ed9d57c63b87dc4ed6f71fda9ec1ed73abfa0febfd92eaffd73707f99d98ece741f4b7f5ff42e9d7d7f713b4fdcef5ff44f497f11d39fc6f55fb2fb89dd4edffab9d97dc6763754ed8baa1b4beb17573166d0b446cc769fb7ddc9762bb13b64fbdf4eba87b43ec4f62366bd89fc7ecb7675d20c7995f711d89fc4f64b41ed8b69fb2ded664afc4e8eec96a5dd2f627f15f64dadede768bb (by decide +kernel)))))))))))))))

end Second

private theorem paired : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H2 := by
  constructor
  · intro c h102 h113 h104 h111 h107 h120 h118 h106 h98 h121 h97 h124 noRed noBlue
    exact not_goal216 noRed noBlue (First.force First.closed_root h102 h113 h104 h111 h107 h120 h118 h106 h98 h121 h97 h124)
  · intro c h102 h113 h104 h111 h107 h120 h118 h86 noRed noBlue
    exact not_goal216 noRed noBlue (Second.force Second.closed_root h102 h113 h104 h111 h107 h120 h118 h86)

end Colour216

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H3_R1_H4_R9_H4_R9.H2 :=
  Colour216.paired
