import FormalConjectures.Wikipedia.ColossallyAbundantNumber

-- Reduction ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R2
-- Credit: @kimihiro64

/-!
# Separating the two rational logarithm obstructions

H1 and H2 exclude quadratic relations among three and four independent
logarithms respectively. H3 handles dependent triples by Gelfond-Schneider.
A rational relation on the original four logs gives a nontrivial geometric
progression by multiplying powers. This avoids any hypothesis about complex
exponentials, algebraic values, or arbitrary independent real arguments.
-/

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2

def H1 : Prop :=
  ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
    (∀ a b c : ℤ, (a : ℝ) * Real.log (A : ℝ) + (b : ℝ) * Real.log (B : ℝ) =
      (c : ℝ) * Real.log (C : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    Real.log (B : ℝ) ^ 2 ≠ Real.log (A : ℝ) * Real.log (C : ℝ)

def H2 : Prop :=
  ∀ u v r s : ℚ, 0 < u → 0 < v → 0 < r → 0 < s →
    (∀ a b c d : ℤ, (a : ℝ) * Real.log (u : ℝ) + (b : ℝ) * Real.log (v : ℝ) =
      (c : ℝ) * Real.log (r : ℝ) + (d : ℝ) * Real.log (s : ℝ) →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) →
    Real.log (u : ℝ) * Real.log (s : ℝ) ≠ Real.log (v : ℝ) * Real.log (r : ℝ)

def H3 : Prop :=
  ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
    ¬ (∀ a b c : ℤ, (a : ℝ) * Real.log (A : ℝ) + (b : ℝ) * Real.log (B : ℝ) =
      (c : ℝ) * Real.log (C : ℝ) → a = 0 ∧ b = 0 ∧ c = 0) →
    Real.log (B : ℝ) ^ 2 = Real.log (A : ℝ) * Real.log (C : ℝ) →
    ∃ t : ℚ, Real.log (B : ℝ) = (t : ℝ) * Real.log (A : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H2.lean (via LTS Wiki)
theorem rational_exponent :
  ∀ (p : ℕ) (t : ℚ), p.Prime → (∃ r : ℚ, (p : ℝ) ^ (t : ℝ) = r) → ∃ k : ℤ, t = k := by
  intro p t hp ⟨r, hr⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have ht : (t : ℝ) * (t.den : ℝ) = (t.num : ℝ) := by
    exact_mod_cast Rat.mul_den_eq_num t
  have heq : (r : ℝ) ^ t.den = (p : ℝ) ^ t.num := by
    rw [← hr, ← Real.rpow_mul_natCast hp0, ht, Real.rpow_intCast]
  have hrat : r ^ t.den = (p : ℚ) ^ t.num := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact heq
  have hv := congrArg (padicValRat p) hrat
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one] at hv
  refine ⟨padicValRat p r, ?_⟩
  apply (mul_left_inj' (show (t.den : ℚ) ≠ 0 by positivity)).mp
  calc
    t * t.den = (t.num : ℚ) := Rat.mul_den_eq_num t
    _ = (padicValRat p r : ℚ) * t.den := by
      exact_mod_cast hv.symm.trans (mul_comm _ _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/reductions/ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.lean (via LTS Wiki)
-- Logarithm argument by @LordMike.
/-- The logarithms of two distinct primes are linearly independent over `ℚ`. -/
lemma log_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (s t : ℚ)
    (h : (s : ℝ) * Real.log p + (t : ℝ) * Real.log q = 0) : s = 0 ∧ t = 0 := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  by_cases ht : t = 0
  · subst ht
    simp only [Rat.cast_zero, zero_mul, add_zero, mul_eq_zero] at h
    rcases h with h | h
    · exact ⟨by exact_mod_cast h, rfl⟩
    · exact absurd h hlp.ne'
  exfalso
  -- log q = c * log p with c = -s / t a positive rational
  set c : ℚ := -s / t with hc
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  have hcq : Real.log q = (c : ℝ) * Real.log p := by
    rw [hc]
    push_cast
    field_simp
    linarith
  have hcpos : 0 < c := by
    have : 0 < (c : ℝ) := by
      by_contra hneg
      have : (c : ℝ) * Real.log p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hlp.le
      linarith
    exact_mod_cast this
  have hnum : 0 < c.num := Rat.num_pos.mpr hcpos
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hm0 : 0 < m := by omega
  have hcm : (c : ℝ) = (m : ℝ) / (c.den : ℝ) := by
    have h1 : (c : ℝ) = ((c.num : ℚ) / (c.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [h1, hm]
    push_cast
    rfl
  have hden : (0 : ℝ) < c.den := by exact_mod_cast c.den_pos
  have hlog : Real.log ((q : ℝ) ^ c.den) = Real.log ((p : ℝ) ^ m) := by
    rw [Real.log_pow, Real.log_pow, hcq, hcm]
    field_simp
  have hpow : (q : ℝ) ^ c.den = (p : ℝ) ^ m :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by have := hq.pos; positivity))
      (Set.mem_Ioi.mpr (by have := hp.pos; positivity)) hlog
  have hnat : q ^ c.den = p ^ m := by exact_mod_cast hpow
  have hdvd : q ∣ p ^ m := by
    rw [← hnat]
    exact dvd_pow_self q c.den_pos.ne'
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
  exact hpq this.symm

lemma log_pair {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (a b : ℤ) :
    Real.log ((u ^ a * v ^ b : ℚ) : ℝ) =
      (a : ℝ) * Real.log (u : ℝ) + (b : ℝ) * Real.log (v : ℝ) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  push_cast
  rw [Real.log_mul (zpow_pos hu' a).ne' (zpow_pos hv' b).ne', Real.log_zpow, Real.log_zpow]

theorem main : H1 → H2 → H3 → type_of% @ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture := by
  intro no_gp det dependent p q x hp hq hpq hr₁ hr₂
  have gp :
    ∀ A B C : ℚ, 0 < A → 0 < B → 0 < C → A ≠ 1 →
      Real.log (B : ℝ) ^ 2 = Real.log (A : ℝ) * Real.log (C : ℝ) →
      ∃ t : ℚ, Real.log (B : ℝ) = (t : ℝ) * Real.log (A : ℝ) := by
    intro U V W hu hv hw ne eq
    by_cases hi : (∀ a b c : ℤ, (a : ℝ) * Real.log (U : ℝ) + (b : ℝ) * Real.log (V : ℝ) =
      (c : ℝ) * Real.log (W : ℝ) → a = 0 ∧ b = 0 ∧ c = 0)
    · exact False.elim (no_gp U V W hu hv hw ne hi eq)
    · exact dependent U V W hu hv hw ne hi eq
  obtain ⟨r, hr⟩ := hr₁
  obtain ⟨s, hs⟩ := hr₂
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have pp : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have qp : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have rp : 0 < r := by
    have : (0 : ℝ) < r := hr ▸ Real.rpow_pos_of_pos hp0 x
    exact_mod_cast this
  have sp : 0 < s := by
    have : (0 : ℝ) < s := hs ▸ Real.rpow_pos_of_pos hq0 x
    exact_mod_cast this
  have lr : Real.log (r : ℝ) = x * Real.log p := by rw [← hr, Real.log_rpow hp0]
  have ls : Real.log (s : ℝ) = x * Real.log q := by rw [← hs, Real.log_rpow hq0]
  have dep : ∃ a b c d : ℤ, (a : ℝ) * Real.log p + (b : ℝ) * Real.log q =
      (c : ℝ) * Real.log (r : ℝ) + (d : ℝ) * Real.log (s : ℝ) ∧ ¬ (c = 0 ∧ d = 0) := by
    by_contra none
    have hh := det p q r s pp qp rp sp
    push_cast at hh
    apply hh
    · intro a b c d h
      have z : c = 0 ∧ d = 0 := by
        by_contra hz
        exact none ⟨a,b,c,d,h,hz⟩
      obtain ⟨rfl, rfl⟩ := z
      have h' := log_indep hp hq hpq (a : ℚ) (b : ℚ) (by simpa using h)
      exact ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2, rfl, rfl⟩
    · rw [lr, ls]
      ring
  obtain ⟨a,b,c,d,hrel,hcd⟩ := dep
  let A := (p : ℚ) ^ c * (q : ℚ) ^ d
  let B := (p : ℚ) ^ a * (q : ℚ) ^ b
  let C := r ^ a * s ^ b
  have la : Real.log (A : ℝ) = (c : ℝ) * Real.log p + (d : ℝ) * Real.log q := by
    simpa [A] using log_pair pp qp c d
  have nz : Real.log (A : ℝ) ≠ 0 := by
    intro h
    rw [la] at h
    have z := log_indep hp hq hpq (c : ℚ) (d : ℚ) (by simpa using h)
    exact hcd ⟨by exact_mod_cast z.1, by exact_mod_cast z.2⟩
  have lb : Real.log (B : ℝ) = (a : ℝ) * Real.log p + (b : ℝ) * Real.log q := by
    simpa [B] using log_pair pp qp a b
  have bx : Real.log (B : ℝ) = x * Real.log (A : ℝ) := by
    rw [lb, hrel, lr, ls, la]
    ring
  have cx : Real.log (C : ℝ) = x * Real.log (B : ℝ) := by
    unfold C
    rw [log_pair rp sp, lr, ls, lb]
    ring
  have na : A ≠ 1 := fun h => nz (by simp [h])
  obtain ⟨t, ht⟩ := gp A B C (mul_pos (zpow_pos pp c) (zpow_pos qp d))
    (mul_pos (zpow_pos pp a) (zpow_pos qp b)) (mul_pos (zpow_pos rp a) (zpow_pos sp b)) na
    (by rw [cx, bx]; ring)
  have xt := mul_right_cancel₀ nz (bx.symm.trans ht)
  obtain ⟨k, hk⟩ := rational_exponent p t hp ⟨r, by rw [← xt, hr]⟩
  exact ⟨k, by rw [xt, hk]; push_cast; rfl⟩

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R2
