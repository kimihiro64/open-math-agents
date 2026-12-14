import OMAReductions.R_oeis_a376478_R1_H2_R2

/-!
# Exact division for the removed prime power

Write X = A + B. The geometric sum S gives B Q = A S + 1.
Substituting Q = (p-1) S + 1 shows that (X-pB) S = B-1.
In particular the difference is the remainder. It is even, so
in the nonzero case it is at least two.

Credit: @kimihiro64
-/

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R2.H2 := by
  intro X A p Q S hx ha ho hp hs hgap hq he
  let B := X - A
  have hax : A < X := by
    by_contra! h
    nlinarith only [he, Nat.mul_le_mul_right Q h, Nat.zero_le (A*S)]
  have hb : 0 < B := by dsimp only [B]; omega
  have hsum : X = A + B := by dsimp only [B]; omega
  have hbq : B*Q = A*S+1 := by
    rw [hsum] at he
    nlinarith only [he]
  have hpq : Q + S = p*S + 1 := by
    rw [hq, Nat.sub_mul, one_mul]
    have h := Nat.mul_le_mul_right S hp.le
    rw [one_mul] at h
    omega
  have eq : (p*B)*S + B = X*S + 1 := by
    rw [hsum]
    nlinarith only [hbq, congrArg (fun z : ℕ => z * B) hpq]
  have hle : p*B ≤ X := by
    by_contra! h
    nlinarith only [eq, Nat.mul_le_mul_right S (show X+1 ≤ p*B from h), hs, hb]
  let r := X - p*B
  have hx' : X = p*B + r := by dsimp only [r]; omega
  have hr : r*S + 1 = B := by
    rw [hx'] at eq
    nlinarith only [eq]
  have hlt : r < B := by
    have h := Nat.mul_le_mul_left r (show 1 ≤ S from hs)
    omega
  have hdiv : X / B = p := Nat.div_eq_of_lt_le hle (by rw [add_mul, one_mul]; omega)
  have hmod : X % B = r := by
    rw [Nat.mod_eq_sub_mul_div, hdiv, mul_comm]
  change X / B = p ∧ _
  refine ⟨hdiv, ?_⟩
  by_cases hr0 : r = 0
  · left
    rw [hr0, zero_mul, zero_add] at hr
    rw [← hr, mul_one, hr0, add_zero] at hx'
    exact hx'.symm
  right
  change 3 ≤ B ∧ 2 ≤ X % B ∧ X % B ∣ B-1 ∧
    (X % B+1 = B ∨ X % B*(p+1) < B) ∧
    Q = (p-1)*((B-1)/(X % B)) + 1 ∧ 2*Q + p + B ≤ X + 1
  rw [hmod]
  have hbo : Odd B := by
    rw [Nat.odd_iff]
    rw [Nat.odd_iff] at hx
    obtain ⟨a, h⟩ := ha
    omega
  have hpb := Nat.odd_iff.mp (Nat.odd_mul.mpr ⟨ho, hbo⟩)
  have hxo := Nat.odd_iff.mp hx
  have hr2 : 2 ≤ r := by omega
  have hrs : B-1 = r*S := by omega
  refine ⟨by omega, hr2, ⟨S, hrs⟩, ?_, ?_, ?_⟩
  · rcases hgap with h | h
    · left
      rwa [h, mul_one] at hr
    · right
      exact lt_of_le_of_lt (Nat.mul_le_mul_left r h) (by omega)
  · rw [hrs, Nat.mul_div_cancel_left S (by omega : 0 < r)]
    exact hq
  · have hmass : r*Q + p + B = X + 1 := by
      nlinarith only [hx', congrArg (fun z : ℕ => r*z) hpq, hr,
        congrArg (fun z : ℕ => p*z) hr]
    have hlow := Nat.mul_le_mul_right Q hr2
    omega
