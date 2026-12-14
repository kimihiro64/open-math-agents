import FormalConjectures.Wikipedia.ColossallyAbundantNumber

-- Credit: @kimihiro64
-- Consecutive two-sided maximizers. The arithmetic step gives a common
-- parameter and records every changing prime as an explicit local tie.
-- The remaining step only rules out two simultaneous ties.
namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2

open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ (p q a b : ℕ) (e : ℝ), p.Prime → q.Prime → p ≠ q → 0 < e → e < 1 →
    (p : ℝ) ^ (1 + e) = p + 1 / (σ 1 (p ^ a) : ℝ) →
    (q : ℝ) ^ (1 + e) = q + 1 / (σ 1 (q ^ b) : ℝ) → False

def H2 : Prop :=
  ∀ m n : ℕ, ColossallyAbundantNumber.AreConsecutiveColossallyAbundant m n →
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      (∃ p : ℕ, p.Prime ∧ n.factorization p = m.factorization p + 1) ∧
      ∀ p : ℕ, p.Prime → n.factorization p ≠ m.factorization p →
        ∃ a : ℕ, (p : ℝ) ^ (1 + e) = p + 1 / (σ 1 (p ^ a) : ℝ)

theorem main : H1 → H2 → type_of% @ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture := by
  intro no_ties arithmetic m n h
  have hmn := h.1
  have hm := h.2.1.1
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, he, he1, ⟨p, hp, hsucc⟩, ties⟩ := arithmetic m n h
  obtain ⟨a, ha⟩ := ties p hp (by omega)
  have other (q : ℕ) (hq : q.Prime) (ne : p ≠ q) : n.factorization q = m.factorization q := by
    by_contra hq'
    obtain ⟨b, hb⟩ := ties q hq hq'
    exact no_ties p q a b e hp hq ne he he1 ha hb
  refine ⟨p, hp, Nat.factorization_inj hn0 (mul_ne_zero hp.ne_zero hm0) ?_⟩
  rw [Nat.factorization_mul hp.ne_zero hm0]
  ext q
  rw [Finsupp.add_apply]
  by_cases hq : q.Prime
  · by_cases ne : p = q
    · subst q
      rw [hp.factorization_self, hsucc, add_comm]
    · have hnd : ¬ q ∣ p := fun hdiv => ne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv).symm
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, zero_add, other q hq ne]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2
