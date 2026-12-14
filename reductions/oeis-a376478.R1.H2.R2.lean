import OMAReductions.R_oeis_a376478_R1

/-!
# Recover the largest prime power by one division

For an odd solution k > 1, remove its entire largest prime power p^e,
leaving the cofactor n. Put X = 3n and B = X - 2 sigma(n). We show
that the quotient of X by B is p and, writing r for the remainder,
that r times the geometric sum through p^(e-1) is B - 1.

If r = 0 then p = 3 and n = 1. Otherwise both p and the entire
prime power can be reconstructed from n alone. The last hypothesis
excludes the resulting explicit candidate on odd cofactors n > 1.
There is no free exponent or missing prime to search for in that test.

Credit: @kimihiro64
-/

open Finset ArithmeticFunction

namespace OMA.R_oeis_a376478_R1_H2_R2

/-- Split at the largest prime, keeping the exact divisor sum equation. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k → Odd k → 2 * sigma 1 k + 1 = 3 * k →
    ∃ p e n S : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ 0 < n ∧ Odd n ∧
      (∀ q ∈ n.primeFactors, q < p) ∧ k = p^e * n ∧
      0 < S ∧ (S = 1 ∨ p + 1 ≤ S) ∧ p^e = (p-1)*S + 1 ∧
      (3*n) * p^e = (2 * sigma 1 n) * (S + p^e) + 1

/-- Exact Euclidean division and the gap between the two possible remainder ranges. -/
def H2 : Prop :=
  ∀ X A p Q S : ℕ, Odd X → Even A → Odd p → 1 < p →
    0 < S → (S = 1 ∨ p + 1 ≤ S) → Q = (p-1)*S + 1 →
    X * Q = A * (S + Q) + 1 →
    let B := X - A
    let r := X % B
    X / B = p ∧
      (p = X ∨
        (3 ≤ B ∧ 2 ≤ r ∧ r ∣ B-1 ∧
          (r+1 = B ∨ r*(p+1) < B) ∧
          Q = (p-1)*((B-1)/r) + 1 ∧ 2*Q + p + B ≤ X + 1))

/-- A single cofactor test. Only one prime power needs to be checked per n. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n →
    let B := 3*n - 2 * sigma 1 n
    let p := 3*n / B
    let r := 3*n % B
    let Q := (p-1)*((B-1)/r) + 1
    3 ≤ B → p.Prime → Odd p → (∀ q ∈ n.primeFactors, q < p) →
    2 ≤ r → r ∣ B-1 → (r+1 = B ∨ r*(p+1) < B) →
    2*Q + p + B ≤ 3*n + 1 → p ∣ Q → ¬ IsPrimePow Q

theorem main : H1 → H2 → H3 → OMA.R_oeis_a376478_R1.H2 := by
  intro h₁ h₂ h₃ k hk ho he
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  have he' : 2 * sigma 1 k + 1 = 3 * k := by
    have := Nat.odd_iff.mp ho
    omega
  obtain ⟨p, e, n, S, hp, hpo, hE, hn, hno, hmax, hprod, hS, hgap, hpow, heq⟩ :=
    h₁ k (by omega) ho he'
  obtain ⟨hdiv, cases⟩ := h₂ (3*n) (2 * sigma 1 n) p (p^e) S
    (Nat.odd_mul.mpr ⟨by decide, hno⟩) (even_two_mul _) hpo hp.one_lt hS hgap hpow heq
  rcases cases with h | ⟨hb, hr, hd, hg, hq, hlim⟩
  · have h3 : 3 ∣ p := ⟨n, h⟩
    have hp3 : p = 3 := ((hp.eq_one_or_self_of_dvd 3 h3).resolve_left (by decide)).symm
    have hn1 : n = 1 := by omega
    exact Or.inr ⟨e, hE, by rw [hprod, hp3, hn1, mul_one]⟩
  · have hn' : 1 < n := by
      by_contra! h
      have : n = 1 := by omega
      subst n
      simp at hb
    have test := h₃ n hn' hno
    dsimp only at test
    rw [hdiv, ← hq] at test
    exact (test hb hp hpo hmax hr hd hg hlim (dvd_pow_self p hE.ne')
      ⟨p, e, hp.prime, hE, rfl⟩).elim

end OMA.R_oeis_a376478_R1_H2_R2
