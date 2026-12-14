import OMAStatements.S_mse_1402023

/-! Separate the divisor identity by the two-part of the divisor count.
    The normalization and oddness argument are adapted from the first
    reduction by perturbedmuffin, PR 137936.

    Splitting p^(2a+1) into two pieces also splits its divisor sum
    into two equal-length geometric sums. Thus the smaller input m
    has exactly half the original divisor count. It is a square
    precisely in the second branch. No gap condition is used to
    infer the shape of m. -/

-- Credit: @kimihiro64
-- Uses: #593690

namespace OMA.R_mse_1402023_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem prod_divisors_sq (n : ℕ) :
    (∏ d ∈ n.divisors, d ^ 2) = n ^ σ 0 n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  calc
    (∏ d ∈ n.divisors, d ^ 2) =
        (∏ d ∈ n.divisors, d) * (∏ d ∈ n.divisors, n / d) := by
      rw [Nat.prod_div_divisors n (fun d => d), ← Finset.prod_mul_distrib]
      simp only [pow_two]
    _ = n ^ n.divisors.card := by
      rw [← Finset.prod_mul_distrib]
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1

private theorem sigma_two_pow (b : ℕ) : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (b + 1)
  simp only [Nat.reduceAdd, mul_one] at h
  omega

private theorem strict_product {x y : ℕ} (hx : 1 < x) (hy : 1 < y) :
    2 * (x * y) - 1 < (2 * y - 1) * (2 * x - 1) := by
  have hx' : 1 ≤ 2 * x := by omega
  have hy' : 1 ≤ 2 * y := by omega
  have hxy' : 1 ≤ 2 * (x * y) := Nat.succ_le_iff.mpr (by positivity)
  zify [hx', hy', hxy']
  have hp : (0 : ℤ) < ((x : ℤ) - 1) * ((y : ℤ) - 1) :=
    mul_pos (by omega) (by omega)
  nlinarith

theorem odd_of_perfect_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : σ 1 ((2 * n) ^ k) = (2 ^ (k + 1) - 1) * σ 1 (n ^ k)) : Odd n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases ha : a = 0
  · simpa [ha] using hm
  have hcop : (2 : ℕ).Coprime m := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  have hs : 0 < σ 1 (m ^ k) := ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ hmpos.ne')
  have htwon : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
  have hleft : σ 1 ((2 * (2 ^ a * m)) ^ k) =
      (2 ^ ((a + 1) * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [htwon, mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left ((a + 1) * k)).pow_right k), sigma_two_pow]
  have hright : σ 1 ((2 ^ a * m) ^ k) =
      (2 ^ (a * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left (a * k)).pow_right k), sigma_two_pow]
  rw [hleft, hright, ← mul_assoc] at h
  have hh := (Nat.mul_right_cancel hs h)
  have hX : 1 < (2 : ℕ) ^ (a * k) := one_lt_pow₀ (by decide) (Nat.mul_ne_zero ha hk.ne')
  have hY : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hgap := strict_product hX hY
  rw [← pow_add, ← Nat.add_one_mul, ← pow_succ', ← pow_succ', ← pow_succ'] at hgap
  exact (hgap.ne hh).elim

theorem oddSigmaOddBase {x : ℕ} (hx : Odd x) :
    Odd (σ 1 x) ↔ Odd (σ 0 x) := by
  rw [sigma_one_apply, sigma_zero_apply, Nat.odd_iff, Nat.odd_iff, Finset.sum_nat_mod]
  have h : ∀ d ∈ x.divisors, d % 2 = 1 :=
    fun d hd => Nat.odd_iff.mp (hx.of_dvd_nat (Nat.mem_divisors.mp hd).1)
  rw [Finset.sum_congr rfl h]
  simp

theorem squareOfOddTau {x : ℕ} (h : Odd (σ 0 x)) : IsSquare x := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by simp⟩
  | prime_pow p i hp =>
    rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff] at h
    exact ⟨p ^ (i / 2), by rw [← pow_add, show i / 2 + i / 2 = i by omega]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    exact (ia h.1).mul (ib h.2)

theorem oddSigmaSquare {x : ℕ} (hx : x ≠ 0) :
    Odd (σ 0 (x ^ 2)) ∧ Odd (σ 1 (x ^ 2)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p i hp =>
    rw [← pow_mul]
    have ht : Odd (σ 0 (p ^ (i * 2))) := by
      rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff]; omega
    refine ⟨ht, ?_⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · rw [sigma_one_apply_prime_pow hp, Nat.odd_iff]
      have h := geom_sum_mul_add (1 : ℕ) (i * 2 + 1)
      simp only [Nat.reduceAdd, mul_one, pow_succ] at h
      omega
    · exact (oddSigmaOddBase (Nat.odd_iff.mpr ho).pow).mpr ht
  | coprime a b ha hb hab ia ib =>
    have h₁ := ia (by omega)
    have h₂ := ib (by omega)
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2),
      isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2)]
    exact ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩

theorem squareBase {n : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n)) :
    IsSquare (σ 1 n) ∧ ¬n.Perfect := by
  obtain ⟨x, rfl⟩ := hs
  rw [← pow_two] at hn he ⊢
  have hx : x ≠ 0 := by intro h; simp [h] at hn
  obtain ⟨ht, hσ⟩ := oddSigmaSquare hx
  have hright : Odd (σ 1 ((x ^ 2) ^ σ 0 (x ^ 2))) := by
    rw [pow_right_comm]
    exact (oddSigmaSquare (pow_ne_zero _ hx)).2
  have hM : Odd (2 ^ (σ 0 (x ^ 2) + 1) - 1 : ℕ) := by
    rw [pow_succ, Nat.odd_iff]
    have : 0 < (2 : ℕ) ^ σ 0 (x ^ 2) := by positivity
    omega
  have hleft := he.symm ▸ hM.mul hright
  constructor
  · have hh := (oddSigmaOddBase hσ.pow).mp hleft
    obtain ⟨y, hy⟩ := squareOfOddTau hh
    have hne : σ 1 (x ^ 2) ≠ 0 := (sigma_pos _ _ hn.ne').ne'
    have hy0 : y ≠ 0 := by
      intro h; rw [h, mul_zero] at hy
      exact pow_ne_zero _ hne hy
    have hfac (p : ℕ) : (σ 1 (x ^ 2)).factorization p % 2 = 0 := by
      have h := congrArg (fun z : ℕ => z.factorization p) hy
      simp only [Nat.factorization_pow, Nat.factorization_mul hy0 hy0, Finsupp.add_apply,
        Finsupp.smul_apply, smul_eq_mul] at h
      have hm := congrArg (· % 2) h
      rw [Nat.mul_mod, Nat.odd_iff.mp ht, one_mul, Nat.mod_mod] at hm
      omega
    generalize hname : σ 1 (x ^ 2) = u at *
    refine ⟨∏ p ∈ u.primeFactors, p ^ (u.factorization p / 2), ?_⟩
    rw [← Finset.prod_mul_distrib]
    have hp := Nat.prod_factorization_pow_eq_self hne
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hp
    refine hp.symm.trans ?_
    exact Finset.prod_congr rfl fun p _ => by
      rw [← pow_add, show u.factorization p / 2 + u.factorization p / 2 = u.factorization p by
        have := hfac p; omega]
  · intro hp
    have heq := (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
    rw [sigma_one_apply, heq, Nat.odd_iff] at hσ
    omega


theorem modThreeBlock (p k : ℕ) :
    (∑ i ∈ Finset.range (6 * k + 1), p ^ i) % 3 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : (p * (∑ i ∈ Finset.range 6, p ^ i)) % 3 = 0 := by
      have : p % 3 < 3 := Nat.mod_lt _ (by decide)
      rw [Nat.mul_mod, Finset.sum_nat_mod]
      have ht (i : ℕ) : p ^ i % 3 = (p % 3) ^ i % 3 := Nat.pow_mod _ _ _
      rw [Finset.sum_congr rfl (fun i _ => ht i)]
      interval_cases h : p % 3 <;> norm_num [Finset.sum_range_succ]
    rw [show 6 * (k + 1) + 1 = 6 * k + 1 + 6 by omega, Finset.sum_range_add]
    simp_rw [pow_add p (6 * k + 1)]
    rw [← Finset.mul_sum, pow_succ, mul_assoc, Nat.add_mod, ih, Nat.mul_mod, hb]
    simp

theorem sigmaSixModThree {x : ℕ} (hx : x ≠ 0) (k : ℕ) :
    σ 1 (x ^ (6 * k)) % 3 = 1 := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p a hp =>
    rw [← pow_mul, sigma_one_apply_prime_pow hp, show a * (6*k) = 6*(a*k) by ring]
    exact modThreeBlock p _
  | coprime a b ha hb hab ia ib =>
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow _ _),
      Nat.mul_mod, ia (by omega), ib (by omega)]

theorem forbidSquareThird {n : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n)) :
    ¬ 3 ∣ σ 0 n := by
  obtain ⟨y, hy⟩ := (squareBase hn hs he).1
  have hy0 : y ≠ 0 := by
    intro h
    have hpos := sigma_pos 1 n hn.ne'
    rw [hy, h, zero_mul] at hpos
    omega
  have ht : Odd (σ 0 n) := by
    obtain ⟨x, rfl⟩ := hs
    rw [← pow_two]
    exact (oddSigmaSquare (show x ≠ 0 by intro h; simp [h] at hn)).1
  rintro ⟨k, hk⟩
  have hM : 2 ^ (σ 0 n + 1) % 3 = 1 := by
    obtain ⟨t, ht⟩ := ht
    rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul, Nat.pow_mod]
    norm_num
  have hd : (2 ^ (σ 0 n + 1) - 1) % 3 = 0 := by omega
  have hl := congrArg (· % 3) he
  rw [Nat.mul_mod (2 ^ (σ 0 n + 1) - 1), hd, zero_mul, hy, ← pow_two, ← pow_mul,
    show 2 * σ 0 n = 6 * k by omega, sigmaSixModThree hy0] at hl
  contradiction

theorem splitOff {p u : ℕ} (a : ℕ) (hp : p.Prime) (hu : p.Coprime u) :
    p ^ (2 * a + 1) * u = p ^ (a + 1) * (p ^ a * u) ∧
    σ 0 (p ^ (2 * a + 1) * u) = 2 * σ 0 (p ^ a * u) ∧
    σ 1 (p ^ (2 * a + 1) * u) = (p ^ (a + 1) + 1) * σ 1 (p ^ a * u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, ← pow_add, show a + 1 + a = 2*a+1 by omega]
  · rw [isMultiplicative_sigma.map_mul_of_coprime (hu.pow_left _),
      isMultiplicative_sigma.map_mul_of_coprime (hu.pow_left _),
      sigma_zero_apply_prime_pow hp, sigma_zero_apply_prime_pow hp]
    ring
  · rw [isMultiplicative_sigma.map_mul_of_coprime (hu.pow_left _),
      isMultiplicative_sigma.map_mul_of_coprime (hu.pow_left _),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      show 2 * a + 1 + 1 = a + 1 + (a + 1) by omega, Finset.sum_range_add]
    simp_rw [pow_add p (a+1)]
    rw [← Finset.mul_sum]
    ring

theorem hasSplit {n : ℕ} (hn : 0 < n) (he : Even (σ 0 n)) :
    ∃ p a u : ℕ, p.Prime ∧ p.Coprime u ∧ n = p ^ (2 * a + 1) * u := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p i hp =>
    rw [sigma_zero_apply_prime_pow hp, Nat.even_iff] at he
    refine ⟨p, i/2, 1, hp, by simp, ?_⟩
    rw [mul_one, show 2 * (i/2)+1 = i by omega]
  | coprime x y hx hy hc ix iy =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, Nat.even_mul] at he
    rcases he with h | h
    · obtain ⟨p,a,u,hp,hu,rfl⟩ := ix (by omega) h
      have hd : p ∣ p ^ (2*a+1) * u := dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega)) _
      exact ⟨p,a,u*y,hp,hu.mul_right (hc.of_dvd_left hd), mul_assoc _ _ _⟩
    · obtain ⟨p,a,u,hp,hu,rfl⟩ := iy (by omega) h
      have hd : p ∣ p ^ (2*a+1) * u := dvd_mul_of_dvd_left
        (dvd_pow_self _ (by omega)) _
      exact ⟨p,a,u*x,hp,hu.mul_right (hc.symm.of_dvd_left hd), by rw [mul_comm x, mul_assoc]⟩

theorem gapEquiv {A m : ℕ} (hm : 0 < m) :
    (A + 1) * σ 1 m = 2 * (A * m) ↔
    ∃ g : ℕ, 0 < g ∧ 2*m = (A+1)*g ∧ σ 1 m = A*g := by
  constructor
  · intro h
    have hs : 0 < σ 1 m := sigma_pos _ _ hm.ne'
    have hlt : σ 1 m < 2 * m := by
      by_contra! hh
      have := Nat.mul_le_mul_left A hh
      nlinarith
    refine ⟨2 * m - σ 1 m, by omega, ?_, ?_⟩
    · rw [Nat.mul_sub]
      have htmp : (A+1)*(2*m) = (A+1)*σ 1 m + 2*m := by rw [h]; ring
      omega
    · rw [Nat.mul_sub]
      have htmp : A*(2*m) = A*σ 1 m + σ 1 m := by
        rw [← add_one_mul, h]; ring
      omega
  · rintro ⟨g, _, hg, hs⟩
    rw [hs, show 2 * (A*m) = A*(2*m) by ring, hg]
    ring

theorem modFourBlock {p : ℕ} (hp : Odd p) (k : ℕ) :
    (∑ i ∈ Finset.range (4 * k + 1), p ^ i) % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb : (∑ i ∈ Finset.range 4, p ^ i) % 4 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun i _ => Nat.pow_mod p i 4)]
      rw [Nat.odd_iff] at hp
      rcases show p % 4 = 1 ∨ p % 4 = 3 by omega with h | h <;>
        norm_num [h, Finset.sum_range_succ]
    rw [show 4 * (k + 1) + 1 = 4 * k + 1 + 4 by omega, Finset.sum_range_add]
    simp_rw [pow_add p (4 * k + 1)]
    rw [← Finset.mul_sum, Nat.add_mod, ih, Nat.mul_mod, hb]
    simp

theorem oddBaseFour {x : ℕ} (hx : Odd x) (k : ℕ) :
    σ 1 (x ^ (4 * k)) % 4 = 1 := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => simp at hx
  | prime_pow p a hp =>
    by_cases ha : a = 0
    · simp [ha]
    rw [← pow_mul, sigma_one_apply_prime_pow hp, show a * (4*k) = 4*(a*k) by ring]
    exact modFourBlock ((Nat.odd_pow_iff ha).mp hx) _
  | coprime a b ha hb hab ia ib =>
    rw [Nat.odd_mul] at hx
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow _ _),
      Nat.mul_mod, ia hx.1, ib hx.2]

theorem mersenneFour {d : ℕ} (hd : 0 < d) : (2 ^ (d + 1) - 1 : ℕ) % 4 = 3 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [pow_succ, pow_succ]
  have : 0 < (2 : ℕ) ^ j := by positivity
  omega

theorem evenBaseFour {x k : ℕ} (hx : 0 < x) (he : Even x) (hk : 0 < k) :
    σ 1 (x ^ (4 * k)) % 4 = 3 := by
  obtain ⟨b, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  have hb : b ≠ 0 := by
    intro h
    simp [h] at he
    exact (Nat.not_even_iff_odd.mpr hu) he
  have hcop : (2 : ℕ).Coprime u := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hu
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hcop.pow_left b).pow _ _),
    Nat.mul_mod, oddBaseFour hu, ← pow_mul, sigma_one_apply_prime_pow Nat.prime_two]
  have hg := geom_sum_mul_add (1 : ℕ) (b * (4 * k) + 1)
  simp only [Nat.reduceAdd, mul_one] at hg
  have hh := mersenneFour (d := b * (4 * k)) (by positivity)
  omega

theorem oppositeFour {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n))
    (h4 : 4 ∣ σ 0 n) :
    (Odd n ∧ Even (σ 1 n)) ∨ (Even n ∧ Odd (σ 1 n)) := by
  have hd := sigma_pos 0 n hn.ne'
  have hs := sigma_pos 1 n hn.ne'
  have hM := mersenneFour hd
  obtain ⟨k, hk⟩ := h4
  have hk0 : 0 < k := by omega
  have hh := congrArg (· % 4) he
  rw [Nat.mul_mod (2 ^ (σ 0 n + 1) - 1), hM, hk] at hh
  rcases Nat.even_or_odd n with hn' | hn' <;>
    rcases Nat.even_or_odd (σ 1 n) with hs' | hs'
  · rw [evenBaseFour hs hs' hk0, evenBaseFour hn hn' hk0] at hh
    contradiction
  · exact .inr ⟨hn', hs'⟩
  · exact .inl ⟨hn', hs'⟩
  · rw [oddBaseFour hs', oddBaseFour hn'] at hh
    contradiction

theorem oddMultFour {n : ℕ} (hn : 0 < n) (ho : Odd n) (ht : 4 ∣ σ 0 n) :
    4 ∣ σ 1 n := by
  have he : Even (σ 0 n) := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) ht)
  obtain ⟨p,a,u,hp,hu,rfl⟩ := hasSplit hn he
  obtain ⟨hn', ht', hs'⟩ := splitOff a hp hu
  rw [hn', Nat.odd_mul] at ho
  rw [ht'] at ht
  rw [hs']
  have hA : 2 ∣ p ^ (a+1) + 1 := by
    have h := Nat.odd_iff.mp ho.1; omega
  have hB : 2 ∣ σ 1 (p ^ a * u) := by
    rw [← even_iff_two_dvd, ← Nat.not_odd_iff_even, oddSigmaOddBase ho.2, Nat.odd_iff]
    omega
  exact Nat.mul_dvd_mul hA hB

theorem evenMultFour {n : ℕ} (hn : 0 < n) (ho : Odd (σ 1 n)) (ht : 4 ∣ σ 0 n) :
    ∃ a u : ℕ, Odd u ∧ IsSquare u ∧ n = 2 ^ (4*a + 3) * u := by
  obtain ⟨b,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc : (2 : ℕ).Coprime u := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hu
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), Nat.odd_mul,
    oddSigmaOddBase hu] at ho
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
    sigma_zero_apply_prime_pow Nat.prime_two] at ht
  have hodd := Nat.odd_iff.mp ho.2
  have he : (b+1) * σ 0 u % 4 = 0 := Nat.mod_eq_zero_of_dvd ht
  rw [Nat.mul_mod] at he
  have hb : b = 4*(b/4)+3 := by
    rcases show σ 0 u % 4 = 1 ∨ σ 0 u % 4 = 3 by omega with h | h <;>
      rw [h] at he <;> omega
  exact ⟨b/4, u, hu, squareOfOddTau ho.2, by rw [← hb]⟩

theorem powTwoOdd {u b k : ℕ} (hu : Odd u) :
    σ 1 ((2 ^ b * u) ^ k) = (2 ^ (b*k+1)-1) * σ 1 (u ^ k) := by
  have hc : (2 : ℕ).Coprime u := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hu
  rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow_left b).pow _ _),
    ← pow_mul, sigma_two_pow]

/-- With odd divisor count, both bases must be squares and the count avoids 3. -/
def H1 : Prop :=
  ∀ x y k : ℕ, 0 < x → Odd y → σ 1 (x^2) = y^2 → σ 0 (x^2) = k → ¬ 3 ∣ k →
    σ 1 (y^(2*k)) ≠ (2^(k+1)-1) * σ 1 (x^(2*k))

/-- When halving the divisor count leaves an odd count, the reduced
base is square. Recover its two gap equations without assuming perfection. -/
def H2 : Prop :=
  ∀ p a u : ℕ, p.Prime → p.Coprime u → 0 < u → IsSquare (p^a*u) →
    let A := p^(a+1)
    let m := p^a*u
    let k := 2 * σ 0 m
    σ 1 (((A+1) * σ 1 m)^k) = (2^(k+1)-1) * σ 1 ((A*m)^k) →
    ∃ g : ℕ, 0 < g ∧ 2*m = (A+1)*g ∧ σ 1 m = A*g

/-- Odd input with divisor count divisible by four. Its divisor sum has
at least two factors of two. Compare the odd parts after removing them. -/
def H3 : Prop :=
  ∀ n w b k : ℕ, Odd n → Odd w → 2 ≤ b → σ 0 n = k → 4 ∣ k → σ 1 n = 2^b*w →
    (2^(b*k+1)-1) * σ 1 (w^k) ≠ (2^(k+1)-1) * σ 1 (n^k)

/-- The remaining even input has an odd square part and two-adic order
three modulo four. Both Mersenne factors occur on the same side. -/
def H4 : Prop :=
  ∀ a u : ℕ, Odd u → IsSquare u →
    let b := 4*a+3
    let k := (b+1) * σ 0 u
    σ 1 (((2^(b+1)-1)*σ 1 u)^k) ≠
      (2^(k+1)-1) * ((2^(b*k+1)-1) * σ 1 (u^k))

theorem fourCase (h₃ : H3) (h₄ : H4) {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n))
    (ht : 4 ∣ σ 0 n) : False := by
  rcases oppositeFour hn he ht with h | h
  · have hd := oddMultFour hn h.1 ht
    obtain ⟨b,w,hw,hb⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 n hn.ne').ne'
    have hb2 : 2 ≤ b := by
      rw [hb] at hd
      rw [Nat.odd_iff] at hw
      by_contra! hlt
      interval_cases b <;> norm_num at hd <;> omega
    rw [hb, powTwoOdd hw] at he
    exact h₃ n w b _ h.1 hw hb2 rfl ht hb he
  · obtain ⟨a,u,hu,hus,rfl⟩ := evenMultFour hn h.2 ht
    have hc : (2 : ℕ).Coprime u := by
      rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hu
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hc.pow_left _),
      sigma_two_pow, (isMultiplicative_sigma (k := 0)).map_mul_of_coprime (hc.pow_left _),
      sigma_zero_apply_prime_pow Nat.prime_two, powTwoOdd hu] at he
    exact h₄ a u hu hus he

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_1402023.main := by
  intro h₁ h₂ h₃ h₄ n hn he
  have hn' : 0 < n := hn
  rw [prod_divisors_sq] at he
  rcases Nat.even_or_odd (σ 0 n) with ht | ht
  · by_cases h4 : 4 ∣ σ 0 n
    · exact (fourCase h₃ h₄ hn' he h4).elim
    obtain ⟨p,a,u,hp,hu,rfl⟩ := hasSplit hn' ht
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
    obtain ⟨hN, hT, hS⟩ := splitOff a hp hu
    have hm : IsSquare (p ^ a * u) := by
      apply squareOfOddTau
      rw [hT] at h4
      rw [Nat.odd_iff]
      omega
    have hx := he
    rw [hS, hT, hN] at hx
    have hgap := h₂ p a u hp hu hu0 hm hx
    have hperf : σ 1 (p^(2*a+1)*u) = 2 * (p^(2*a+1)*u) := by
      rw [hS, hN]
      exact (gapEquiv (A := p^(a+1)) (m := p^a*u) (by have := hp.pos; positivity)).mpr hgap
    rw [hperf] at he
    exact ⟨odd_of_perfect_identity hn' (sigma_pos _ _ hn'.ne') he,
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn').mpr (by rwa [← sigma_one_apply])⟩
  · have hs := squareOfOddTau ht
    have h3 := forbidSquareThird hn' hs he
    obtain ⟨y, hy⟩ := (squareBase hn' hs he).1
    obtain ⟨x, rfl⟩ := hs
    rw [← pow_two x] at hn' he hy h3
    rw [← pow_two y] at hy
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; simp [h] at hn')
    have hyo := (oddSigmaSquare hx.ne').2
    rw [hy, Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)] at hyo
    rw [hy, ← pow_mul, ← pow_mul] at he
    exact (h₁ x y _ hx hyo hy rfl h3 he).elim

end OMA.R_mse_1402023_R2
