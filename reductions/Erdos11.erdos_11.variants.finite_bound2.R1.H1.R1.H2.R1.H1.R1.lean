import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1

/-!
# The interval through 2^31 in the finite squarefree problem

Credit: @kimihiro64. The first three steps give actual squarefree
differences in consecutive intervals. They cover the rest of the
dyadic interval begun in #56640. H4 keeps the higher range separate.
Reference: Hercher, arXiv:2411.01964, Theorem 5.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 1025 * 2 ^ 20 ≤ n → n < 1366 * 2 ^ 20 → 3 ∣ n →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1366 * 2 ^ 20 ≤ n → n < 1707 * 2 ^ 20 → 3 ∣ n →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H3 : Prop :=
  ∀ n : ℕ, Odd n → 1707 * 2 ^ 20 ≤ n → n < 2048 * 2 ^ 20 → 3 ∣ n →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

def H4 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 31 ≤ n → n < 2 ^ 40 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1.H1 := by
  intro a b c d n odd lo hi three p inj hp
  by_cases h : n < 2 ^ 31
  · have witness : ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1)) := by
      by_cases left : n < 1366 * 2 ^ 20
      · exact a n odd (by omega) left three
      by_cases mid : n < 1707 * 2 ^ 20
      · exact b n odd (by omega) mid three
      exact c n odd (by omega) (by omega) three
    obtain ⟨i, hs⟩ := witness
    exact (Nat.squarefree_iff_prime_squarefree.mp hs (p i) (hp i).1)
      (by simpa only [pow_two] using (hp i).2.2.2)
  exact d n odd (by omega) hi three p inj hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1
