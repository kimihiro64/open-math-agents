import OMAReductions.R_oeis_a376478_R1_H2_R2

/-!
# Removing the entire largest prime power

Maximality is taken before the factorization. The remaining prime
divisors are strictly smaller because the cofactor is coprime to p.

Credit: @kimihiro64
-/

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_oeis_a376478_R1_H2_R2.H1 := by
  intro k hk ho he
  have hs : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hk
  let p := k.primeFactors.max' hs
  have hmem : p ∈ k.primeFactors := Finset.max'_mem _ hs
  obtain ⟨hp, hd, hk0⟩ := Nat.mem_primeFactors.mp hmem
  obtain ⟨e, n, hn, hprod⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp.ne_one
  have hE : 0 < e := by
    by_contra! h
    have : e = 0 := by omega
    rw [this, pow_zero, one_mul] at hprod
    exact hn (hprod ▸ hd)
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun hz => hk0 (by rw [hprod, hz, mul_zero]))
  rw [hprod, Nat.odd_mul, Nat.odd_pow_iff hE.ne'] at ho
  have hm (q : ℕ) (hq : q ∈ n.primeFactors) : q < p := by
    obtain ⟨hprime, hqn, _⟩ := Nat.mem_primeFactors.mp hq
    have hnk : n ∣ k := by rw [hprod]; exact dvd_mul_left _ _
    have hqk := Nat.mem_primeFactors.mpr ⟨hprime, dvd_trans hqn hnk, hk0⟩
    exact lt_of_le_of_ne (Finset.le_max' _ _ hqk) (fun eq => hn (eq ▸ hqn))
  let S := ∑ i ∈ range e, p^i
  have hsmall : S = 1 ∨ p + 1 ≤ S := by
    by_cases he1 : e = 1
    · left
      simp [S, he1]
    right
    have hsub : range 2 ⊆ range e := range_mono (by omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub
      (fun _ _ _ => Nat.zero_le _)
    simpa [sum_range_succ, S, Nat.add_comm] using hle
  have hgeo : p^e = (p-1)*S + 1 := by
    have h := geom_sum_mul_add (p-1) e
    rw [Nat.sub_add_cancel hp.one_le, mul_comm] at h
    exact h.symm
  refine ⟨p, e, n, S, hp, ho.1, hE, hn0, ho.2, hm, hprod, by omega, hsmall, hgeo, ?_⟩
  rw [hprod, isMultiplicative_sigma.map_mul_of_coprime
    ((hp.coprime_iff_not_dvd.mpr hn).pow_left e), sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ] at he
  dsimp only [S]
  nlinarith only [he]
