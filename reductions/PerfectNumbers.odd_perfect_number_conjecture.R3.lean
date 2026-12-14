import FormalConjectures.Wikipedia.PerfectNumbers
import Mathlib.RingTheory.Radical.NatInt

-- Credit: @kimihiro64
-- Robin1984, Odd perfect numbers, radical bound and equation (94).
-- Split an odd exponent 2a+1 into a and a+1. The smaller factor m
-- is an odd square. Its deficiency g divides m and fixes the missing
-- prime power. The last step only concerns squares passing the bound.

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3

def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    (UniqueFactorizationMonoid.radical n : ℕ) ^ 18 ≤ 2 ^ 51 * n ^ 11

def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n →
    ∃ m p g : ℕ, 0 < m ∧ Odd m ∧ IsSquare m ∧ p.Prime ∧ Odd p ∧
      0 < g ∧ g ∣ m ∧ n = p ^ (m.factorization p + 1) * m ∧
      2 * m = (p ^ (m.factorization p + 1) + 1) * g ∧
      ArithmeticFunction.sigma 1 m = p ^ (m.factorization p + 1) * g

def H3 : Prop :=
  ∀ m p g : ℕ, 0 < m → Odd m → IsSquare m → p.Prime → Odd p →
    0 < g → g ∣ m → 2 * m = (p ^ (m.factorization p + 1) + 1) * g →
    (UniqueFactorizationMonoid.radical (p ^ (m.factorization p + 1) * m) : ℕ) ^ 18 ≤
      2 ^ 51 * (p ^ (m.factorization p + 1) * m) ^ 11 →
    ArithmeticFunction.sigma 1 m ≠ p ^ (m.factorization p + 1) * g

theorem main : H1 → H2 → H3 → type_of% @PerfectNumbers.odd_perfect_number_conjecture := by
  intro bound splitSquare excludeGap n hn
  by_contra h
  have ho : Odd n := Nat.not_even_iff_odd.mp h
  obtain ⟨m, p, g, hm, hom, hs, hp, hop, hg, hd, he, hgap, hsum⟩ := splitSquare n hn ho
  have hr := bound n hn ho
  rw [he] at hr
  exact excludeGap m p g hm hom hs hp hop hg hd hgap hr hsum

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3
