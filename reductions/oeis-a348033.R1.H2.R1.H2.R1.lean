import OMAReductions.R_oeis_a348033_R1_H2_R1

-- Credit: @kimihiro64

namespace OMA.R_oeis_a348033_R1_H2_R1_H2_R1

open ArithmeticFunction

private def Budget (u v : ℕ) : Prop :=
  ∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
    sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2

private theorem excludes_factor {u v a D Q q : ℕ}
    (B : Budget u v) (ha : a ∣ u ^ 2) (hD : D ∣ v) (hqv : q ∣ v)
    (hprime : q.Prime) (hcop : D.Coprime q) (hQ : q ≤ Q)
    (hcost : 2 * a * D ^ 4 * Q ^ 4 <
      (sigma 1 a * (sigma 1 (D ^ 2)) ^ 2) * (Q ^ 2 + Q + 1) ^ 2) :
    False := by
  have hs : sigma 1 (q ^ 2) = q ^ 2 + q + 1 := by
    rw [sigma_one_apply_prime_pow hprime]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]; omega
  have hdv : D * q ∣ v := hcop.mul_dvd_of_dvd_of_dvd hD hqv
  have hp : (D ^ 2).Coprime (q ^ 2) :=
    (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).2
      ((Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).2 hcop)
  have hb := B a ((D * q) ^ 2) ha (pow_dvd_pow_of_dvd hdv 2)
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime hp, hs] at hb
  let C := 2 * a * D ^ 4
  let A := sigma 1 a * (sigma 1 (D ^ 2)) ^ 2
  have hbudget : A * (q ^ 2 + q + 1) ^ 2 ≤ C * q ^ 4 := by
    calc
      A * (q ^ 2 + q + 1) ^ 2 =
          sigma 1 a * (sigma 1 (D ^ 2) * (q ^ 2 + q + 1)) ^ 2 := by dsimp [A]; ring
      _ ≤ 2 * a * (D ^ 2 * q ^ 2) ^ 2 := hb
      _ = C * q ^ 4 := by dsimp [C]; ring
  have h1 : Q * q ^ 2 ≤ Q ^ 2 * q := by
    simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using
      Nat.mul_le_mul_left (Q * q) hQ
  have h2 : q ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hQ 2
  have hc : (Q ^ 2 + Q + 1) * q ^ 2 ≤ Q ^ 2 * (q ^ 2 + q + 1) := by
    simp only [add_mul, mul_add, one_mul, mul_one]
    omega
  have hsquare := Nat.pow_le_pow_left hc 2
  have hi : C * q ^ 4 * Q ^ 4 < A * (q ^ 2 + q + 1) ^ 2 * Q ^ 4 := by
    calc
      C * q ^ 4 * Q ^ 4 = C * Q ^ 4 * q ^ 4 := by ring
      _ < A * (Q ^ 2 + Q + 1) ^ 2 * q ^ 4 :=
        Nat.mul_lt_mul_of_pos_right hcost (pow_pos hprime.pos 4)
      _ = A * ((Q ^ 2 + Q + 1) * q ^ 2) ^ 2 := by ring
      _ ≤ A * (Q ^ 2 * (q ^ 2 + q + 1)) ^ 2 := Nat.mul_le_mul_left A hsquare
      _ = A * (q ^ 2 + q + 1) ^ 2 * Q ^ 4 := by ring
  exact (not_le_of_gt hi) (Nat.mul_le_mul_right _ hbudget)

private theorem sigma_7sq : sigma 1 (7 ^ 2) = 57 := by decide

private theorem sigma_1001sq : sigma 1 (1001 ^ 2) = 1387323 := by
  change sigma 1 ((49 * 121) * 169) = _
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (49 * 121).Coprime 169)]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (49 : ℕ).Coprime 121)]
  decide

def H1 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) → ¬ 5 ∣ v → ¬ 3 ∣ v →
    (∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2) →
    3 ∣ u →
    (7 ∣ v → ∀ q : ℕ, q.Prime → (7 : ℕ).Coprime q → q ∣ v → 83 < q) →
    (1001 ∣ v → ∀ q : ℕ, q.Prime → (1001 : ℕ).Coprime q → q ∣ v → 47 < q) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2

def H2 : Prop :=
  ∀ u v : ℕ, 1 < u → Odd u → Odd v → Nat.Coprime u v →
    sigma 1 (u ^ 2) = v ^ 2 →
    ¬ Nat.Coprime (v ^ 2) (sigma 1 (v ^ 2)) → ¬ 5 ∣ v → ¬ 3 ∣ v →
    (∀ a b : ℕ, a ∣ u ^ 2 → b ∣ v ^ 2 →
      sigma 1 a * (sigma 1 b) ^ 2 ≤ 2 * a * b ^ 2) →
    ¬ 3 ∣ u →
    (1001 ∣ v → ∀ q : ℕ, q.Prime → (1001 : ℕ).Coprime q → q ∣ v → 47 < q) →
    sigma 1 (v ^ 2 * sigma 1 (v ^ 2)) ≠ 2 * u ^ 2 * v ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a348033_R1_H2_R1.H2 := by
  intro h₁ h₂ u v hu huo hvo huv hs hshared h5 h3 B
  have hfour : 1001 ∣ v → ∀ q : ℕ, q.Prime → (1001 : ℕ).Coprime q → q ∣ v → 47 < q := by
    intro hv q hp hc hq
    by_contra! hle
    exact excludes_factor (a := 1) (D := 1001) (Q := 47) B (one_dvd _) hv hq hp hc hle (by
      rw [sigma_1001sq, show sigma 1 1 = 1 by simp]
      norm_num)
  by_cases hd : 3 ∣ u
  · have hseven : 7 ∣ v → ∀ q : ℕ, q.Prime → (7 : ℕ).Coprime q → q ∣ v → 83 < q := by
      intro hv q hp hc hq
      by_contra! hle
      have h9 : 9 ∣ u ^ 2 := pow_dvd_pow_of_dvd hd 2
      have hv9 : sigma 1 9 = 13 := by decide
      exact excludes_factor (a := 9) (D := 7) (Q := 83) B h9 hv hq hp hc hle (by
        rw [hv9, sigma_7sq]
        norm_num)
    exact h₁ u v hu huo hvo huv hs hshared h5 h3 B hd hseven hfour
  · exact h₂ u v hu huo hvo huv hs hshared h5 h3 B hd hfour

end OMA.R_oeis_a348033_R1_H2_R1_H2_R1

