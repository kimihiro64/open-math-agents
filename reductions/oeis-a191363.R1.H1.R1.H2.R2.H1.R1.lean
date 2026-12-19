import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R2

-- Reduction oeis-a191363.R1.H1.R1.H2.R2.H1.R1
-- Credit: @kimihiro64
-- Source: https://oeis.org/A191363

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R2_H1_R1

open ArithmeticFunction

private lemma geo_bound (r j : ℕ) (hr : 3 ≤ r) :
    2 * (∑ i ∈ Finset.range (j+1), r^i) + 1 ≤ 3*r^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have h : 3*r^j ≤ r^(j+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hr
    omega

private lemma geo_strict (r j : ℕ) (hr : 3 < r) (hj : 0 < j) :
    2 * (∑ i ∈ Finset.range (j+1), r^i) + 1 < 3*r^j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [Finset.sum_range_succ]
    have b := geo_bound r j (by omega)
    have h : 3*r^j < r^(j+1) := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_right hr (by positivity)
    omega

private lemma prime_power_excluded {p w : ℕ} (hw : Odd w)
    (hp8 : p % 8 = 3) (hc : Nat.Coprime p w)
    (eq : (p : ℤ) * (2 * (w : ℤ)^2 - (sigma 1 (w^2) : ℤ)) =
      (sigma 1 (w^2) : ℤ) + 2) :
    ¬ ∃ r f : ℕ, r.Prime ∧ 0 < f ∧ w = r^f := by
  rintro ⟨r,f,hr,hf,hwf⟩
  have hrd : r ∣ w := by rw [hwf]; exact dvd_pow_self _ (by omega)
  have r3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! h
    have re : r = 2 := by omega
    rw [re] at hrd
    have hd := Nat.mod_eq_zero_of_dvd hrd
    have ho := Nat.odd_iff.mp hw
    omega
  have hs : 2 * sigma 1 (w^2) + 1 ≤ 3*w^2 := by
    rw [hwf, ← pow_mul, sigma_one_apply_prime_pow hr]
    exact geo_bound r (f*2) r3
  have S : (0 : ℤ) ≤ (sigma 1 (w^2) : ℤ) := by positivity
  have hz : 2 * (sigma 1 (w^2) : ℤ) + 1 ≤ 3*(w : ℤ)^2 := by exact_mod_cast hs
  have A : (0 : ℤ) < 2*(w : ℤ)^2 - (sigma 1 (w^2) : ℤ) := by
    nlinarith [sq_nonneg (w : ℤ)]
  have p3 : p = 3 := by
    by_contra h
    have p11 : (11 : ℤ) ≤ (p : ℤ) := by omega
    have m := mul_le_mul_of_nonneg_right p11 A.le
    nlinarith
  have r_eq : r = 3 := by
    by_contra h
    have hs' : 2 * sigma 1 (w^2) + 1 < 3*w^2 := by
      rw [hwf, ← pow_mul, sigma_one_apply_prime_pow hr]
      exact geo_strict r (f*2) (by omega) (by omega)
    have hz' : 2 * (sigma 1 (w^2) : ℤ) + 1 < 3*(w : ℤ)^2 := by exact_mod_cast hs'
    rw [p3] at eq
    norm_num at eq
    linarith
  rw [p3] at hc
  rw [r_eq] at hrd
  have hd := Nat.dvd_gcd (dvd_refl 3) hrd
  change Nat.gcd 3 w = 1 at hc
  rw [hc] at hd
  norm_num at hd

/-- The special prime is three; the square part is no longer a prime power. -/
def H1 : Prop := ∀ w : ℕ, 1 < w → Odd w → Nat.Coprime 3 w →
  (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ 3 * w^2 = q^f) →
  (¬ ∃ r f : ℕ, r.Prime ∧ 0 < f ∧ w = r^f) →
  2 * sigma 1 (w^2) + 1 ≠ 3*w^2

/-- A larger special prime forces this stronger abundance bound. -/
def H2 : Prop := ∀ p w : ℕ, 11 ≤ p → 1 < w → Odd w →
  (¬ ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ p * w^2 = q^f) →
  p.Prime → p % 8 = 3 → Nat.Coprime p w →
  (¬ ∃ r f : ℕ, r.Prime ∧ 0 < f ∧ w = r^f) →
  11*w^2 ≤ 6*sigma 1 (w^2) + 1 →
  (p : ℤ) * (2*(w : ℤ)^2 - (sigma 1 (w^2) : ℤ)) ≠ (sigma 1 (w^2) : ℤ) + 2

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 p w ho hn hp hp8 hc eq
  have hw : Odd w := by
    rw [Nat.odd_iff] at ho ⊢
    rw [Nat.mul_mod, Nat.pow_mod] at ho
    by_contra h
    have hz : w % 2 = 0 := by omega
    simp [hz] at ho
  have hw1 : 1 < w := by
    by_contra! hw'
    have h := Nat.odd_iff.mp hw
    have we : w = 1 := by omega
    subst w
    exact hn ⟨p,1,hp,by decide,by simp⟩
  have hpow := prime_power_excluded hw hp8 hc eq
  by_cases p3 : p = 3
  · subst p
    apply h1 w hw1 hw hc hn hpow
    norm_num at eq
    have hz : 2 * (sigma 1 (w^2) : ℤ) + 1 = 3*(w : ℤ)^2 := by linarith
    exact_mod_cast hz
  · have p11 : 11 ≤ p := by omega
    have p11z : (11 : ℤ) ≤ p := by exact_mod_cast p11
    have S : (0 : ℤ) ≤ (sigma 1 (w^2) : ℤ) := by positivity
    have hpz : (0 : ℤ) ≤ p := by positivity
    have A : (0 : ℤ) < 2*(w : ℤ)^2 - (sigma 1 (w^2) : ℤ) := by
      by_contra! h
      have m := mul_nonpos_of_nonneg_of_nonpos hpz h
      linarith
    have m := mul_le_mul_of_nonneg_right p11z A.le
    have bound : (11 : ℤ)*(w : ℤ)^2 ≤ 6 * (sigma 1 (w^2) : ℤ) + 1 := by nlinarith
    exact h2 p w p11 hw1 hw hn hp hp8 hc hpow (by exact_mod_cast bound) eq

end OMA.R_oeis_a191363_R1_H1_R1_H2_R2_H1_R1

