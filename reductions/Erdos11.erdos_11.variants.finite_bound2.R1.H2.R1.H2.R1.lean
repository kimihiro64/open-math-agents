import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1

/-!
# A dyadic interval for the finite squarefree problem

Credit: @kimihiro64. H1 through H3 cover every odd integer from
2^24 up to 2^31, without restricting the residue modulo three.
H4 retains the higher range of the original hypothesis.
The last implication uses the squarefree bridge of @EN1AK in #45516.
Reference: Hercher, arXiv:2411.01964, Theorem 5.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 4 * 2 ^ 22 ≤ n → n < 172 * 2 ^ 22 →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 172 * 2 ^ 22 ≤ n → n < 342 * 2 ^ 22 →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H3 : Prop :=
  ∀ n : ℕ, Odd n → 342 * 2 ^ 22 ≤ n → n < 512 * 2 ^ 22 →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H4 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 31 ≤ n → n < 2 ^ 50 → ¬ 3 ∣ n →
    ∀ p : Fin 13 → ℕ,
      Set.InjOn p {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} →
      (∀ i, ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) →
        (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1.H2 := by
  intro a b c d n odd lo hi three p inj hp
  by_cases h : n < 2 ^ 31
  · have witness : ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1)) := by
      by_cases left : n < 172 * 2 ^ 22
      · exact a n odd (by omega) left
      by_cases mid : n < 342 * 2 ^ 22
      · exact b n odd (by omega) mid
      exact c n odd (by omega) (by omega)
    obtain ⟨i, hs⟩ := witness
    have h9 : ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
      intro hdiv
      exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide))
        (by simpa only [pow_two] using hdiv)
    obtain ⟨hprime, -, -, hdiv⟩ := hp i h9
    exact (Nat.squarefree_iff_prime_squarefree.mp hs (p i) hprime)
      (by simpa only [pow_two] using hdiv)
  exact d n odd (by omega) hi three p inj hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1_H2_R1
