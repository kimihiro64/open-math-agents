import OMAStatements.S_mse_1402023
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Separate the divisor identity by the two-part of the divisor count.
    The normalization and oddness argument are adapted from the first
    reduction by perturbedmuffin, PR 137936.

    Splitting p^(2a+1) into two pieces also splits its divisor sum
    into two equal-length geometric sums. Thus the smaller input m
    has exactly half the original divisor count. It is a square
    precisely in the second branch. No gap condition is used to
    infer the shape of m.

    The four cases also use obstructions from the prime factors of the
    divisor count, a comparison of divisor sums on coprime factors, and
    an integer interval for the totient of a Mersenne number.

    The general lemma TwoPower.oddPartCriterion applies before this
    case split. Under the equation it suffices to match the odd prime
    divisors and a single congruence between the odd parts.
    For odd primes q with q*(q-1) dividing the divisor count, supportLift
    detects a change of exponent at a larger prime whenever the prime q
    divides just one of the two inputs.

    OrderGap.pairedOrders applies across all four cases for k at least 48.
    Removing the common parts of geometric sums gives a large divisor R.
    Each prime dividing R forces nontrivial orders at a base that gains
    exponent and a separate base that loses exponent. H1 includes this
    restriction since its surviving divisor counts already meet the bound. -/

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

/- Divisor sums modulo prime squares and the abundance margin. -/

theorem geomDvd (p k m : ℕ) (hd : k ∣ m) :
    (∑ j ∈ Finset.range k, p^j) ∣ ∑ j ∈ Finset.range m, p^j := by
  obtain ⟨a,rfl⟩ := hd
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    simp_rw [pow_add p (k*a)]
    rw [← Finset.mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

theorem blockSum (p t m : ℕ) :
    (∑ i ∈ Finset.range (t*m), p^i) =
      (∑ i ∈ Finset.range m, (p^t)^i) * (∑ i ∈ Finset.range t, p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => (p^t)^i)]
    simp_rw [pow_add p (t*m)]
    rw [← Finset.mul_sum, add_mul, pow_mul]

theorem shortBlock {p q : ℕ} [Fact q.Prime] (hp : ¬ q ∣ p) :
    q ∣ ∑ i ∈ Finset.range q, (p^(q-1))^i := by
  have hn : (p : ZMod q) ≠ 0 := fun h => hp ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  simp [ZMod.pow_card_sub_one_eq_one hn]

theorem longBlock {p q k : ℕ} [Fact q.Prime] (hp : ¬ q ∣ p) (hk : q^2*(q-1) ∣ k) :
    q^2 ∣ ∑ i ∈ Finset.range k, p^i := by
  apply dvd_trans _ (geomDvd p _ _ hk)
  rw [mul_comm,blockSum, pow_two q,blockSum]
  have hn : ¬q ∣ p^q := by
    intro h
    exact hp ((Fact.out : q.Prime).dvd_of_dvd_pow h)
  have hu := shortBlock hp
  have hv := shortBlock hn
  rw [← pow_mul,mul_comm q (q-1),pow_mul] at hv
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hv hu) _

theorem primeOff {p q k : ℕ} [Fact q.Prime] (hp : p.Prime) (hd : ¬ q ∣ p)
    (hk : q^2*(q-1) ∣ k) :
    (σ 1 (p^k) : ZMod (q^2)) = 1 := by
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (longBlock hd hk)
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul, Nat.cast_add, Nat.cast_mul, h, zero_mul,Nat.cast_one,zero_add]

theorem primeOn {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    (σ 1 (q^k) : ZMod (q^2)) = 1+q := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  rw [sigma_one_apply_prime_pow hq,show k+1 = 2+m by omega,Finset.sum_range_add]
  simp_rw [pow_add q 2]
  rw [← Finset.mul_sum,Nat.cast_add,Nat.cast_mul,
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (q^2))]
  norm_num [Finset.sum_range_succ]

theorem mark {q k n : ℕ} [hq : Fact q.Prime] (hn : 0 < n)
    (hk0 : 0 < k) (hk : q^2*(q-1) ∣ k) :
    (σ 1 (n^k) : ZMod (q^2)) = if q ∣ n then 1+(q:ZMod (q^2)) else 1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a = 0
    · have h := hq.out.not_dvd_one
      simp [ha,h]
    rw [← pow_mul]
    by_cases hd : q ∣ p
    · have he := (Nat.prime_dvd_prime_iff_eq hq.out hp).mp hd
      subst p
      rw [if_pos (dvd_pow_self q ha)]
      exact primeOn (k:=a*k) hq.out (Nat.succ_le_of_lt (by positivity))
    rw [if_neg (show ¬q ∣ p^a from fun h => hd (hq.out.dvd_of_dvd_pow h))]
    exact primeOff hp hd (dvd_mul_of_dvd_right hk a)
  | coprime a b ha hb hc ia ib =>
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      Nat.cast_mul,ia (by omega),ib (by omega)]
    simp only [hq.out.dvd_mul]
    by_cases h : q ∣ a
    · have h' := hq.out.coprime_iff_not_dvd.mp (hc.of_dvd_left h)
      simp [h,h']
    simp [h]

theorem supportTest {n q k : ℕ} (hq : q.Prime) (ho : Odd q) (hn : 0 < n)
    (hk : q^2*(q-1) ∣ k) (hk0 : 0 < k)
    (he : σ 1 (σ 1 n ^ k) = (2^(k+1)-1)*σ 1 (n^k)) :
    q ∣ σ 1 n ↔ q ∣ n := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h2 : ¬ q ∣ 2 := by
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    rw [h,Nat.odd_iff] at ho
    contradiction
  have hM : σ 1 (2 ^ k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom_sum_mul_add (1 : ℕ) (k+1)
    simp only [Nat.reduceAdd,mul_one] at h
    omega
  rw [← hM] at he
  have hh := congrArg (fun v : ℕ => (v : ZMod (q^2))) he
  change (σ 1 (σ 1 n ^ k) : ZMod (q^2)) = ↑(σ 1 (2^k)*σ 1 (n^k)) at hh
  rw [Nat.cast_mul, mark (sigma_pos 1 n hn.ne') hk0 hk,
    primeOff Nat.prime_two h2 hk, mark hn hk0 hk,one_mul] at hh
  have hne : (q : ZMod (q^2)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have hle := Nat.le_of_dvd hq.pos h
    rw [pow_two] at hle
    exact (lt_of_eq_of_lt (mul_one q).symm (Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos)).not_ge hle
  by_cases h : q ∣ σ 1 n <;> by_cases h' : q ∣ n <;> simp [h,h',hne] at hh ⊢

theorem geoUpper {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e)*(p-1) ≤ p^e*p := by
  have hh := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, pow_succ] at hh
  rw [sigma_one_apply_prime_pow hp]
  omega

theorem geoLower {p : ℕ} (hp : p.Prime) {e : ℕ} (he : e ≠ 0) :
    p^e*(p+1) ≤ σ 1 (p^e)*p := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    pow_succ p a, add_mul, add_mul, mul_add, mul_one]
  omega

theorem factorBound (n k : ℕ) (hn : 0 < n) :
    σ 1 (n^k)*n*(∏ p ∈ n.primeFactors, (p-1)*(p+1)) ≤
      σ 1 n*n^k*(∏ p ∈ n.primeFactors, p^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · simp [he]
    rw [Nat.primeFactors_prime_pow he hp, Finset.prod_singleton, Finset.prod_singleton,
      ← pow_mul]
    calc
      _ = (σ 1 (p^(e*k))*(p-1))*(p^e*(p+1)) := by ring
      _ ≤ _ := (Nat.mul_le_mul (geoUpper hp _) (geoLower hp he)).trans (le_of_eq (by ring))
  | coprime a b ha hb hc ia ib =>
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      Finset.prod_union hc.disjoint_primeFactors, Finset.prod_union hc.disjoint_primeFactors,
      mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      isMultiplicative_sigma.map_mul_of_coprime hc]
    have h := Nat.mul_le_mul (ia (by omega)) (ib (by omega))
    ring_nf at h ⊢
    exact h

private theorem sigma_mul_ge (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    m * σ 1 n ≤ σ 1 (n * m) := by
  let e : ℕ ↪ ℕ := ⟨(m * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h⟩
  have hsubset : n.divisors.map e ⊆ (n * m).divisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ha
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hn hm⟩
    rw [mul_comm n m]
    exact Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd)
  calc
    m * σ 1 n = ∑ d ∈ n.divisors.map e, d := by
      simp only [sigma_one_apply, Finset.mul_sum, Finset.sum_map]
      rfl
    _ ≤ σ 1 (n * m) := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsubset

theorem secondOrder (n t d : ℕ) (hd : 2 ≤ d) :
    (2*n+d*t)^2*n^d ≤ 4*n^2*(n+t)^d := by
  induction d, hd using Nat.le_induction with
  | base => exact le_of_eq (by ring)
  | succ d hd ih =>
    have h : n ≤ (2*n+d*t)*d := by
      exact (show n ≤ 2*n+d*t by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hinc : (2*n+(d+1)*t)^2*n ≤ (2*n+d*t)^2*(n+t) := by
      have hh := Nat.mul_le_mul_right (t^2) h
      nlinarith only [hh]
    calc
      _ = (2*n+(d+1)*t)^2*n*n^d := by ring
      _ ≤ (2*n+d*t)^2*(n+t)*n^d := Nat.mul_le_mul_right _ hinc
      _ = (2*n+d*t)^2*n^d*(n+t) := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ ih).trans (le_of_eq (by ring))

theorem stepFactor {b p : ℕ} (hb : 3 ≤ b) (hp : b ≤ p) :
    (4*b-5)*p^2*(4*(p+2)-3) ≤ (4*b-3)*((p-1)*(p+1))*(4*(p+2)-5) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [show 4*(3+a)-5 = 7+4*a by omega, show 4*(3+a)-3 = 9+4*a by omega,
      show 3+a+c-1 = 2+a+c by omega,
      show 4*(3+a+c+2)-3 = 17+4*a+4*c by omega,
      show 4*(3+a+c+2)-5 = 15+4*a+4*c by omega]
  ring_nf
  omega

theorem oddTail (s : Finset ℕ) (b : ℕ) (hb : 3 ≤ b)
    (hs : ∀ p ∈ s, b ≤ p ∧ Odd p) :
    (4*b-5)*(∏ p ∈ s, p^2) ≤ (4*b-3)*(∏ p ∈ s, (p-1)*(p+1)) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let p := s.min' ne
      have hp : p ∈ s := s.min'_mem ne
      obtain ⟨hbp,hop⟩ := hs p hp
      have hm : ∀ q ∈ s.erase p, p+2 ≤ q ∧ Odd q := by
        intro q hq
        obtain ⟨hn,hmem⟩ := Finset.mem_erase.mp hq
        have hle : p ≤ q := s.min'_le q hmem
        have hodd := (hs q hmem).2
        refine ⟨?_,hodd⟩
        rw [Nat.odd_iff] at hodd hop
        omega
      have h := ih _ (Finset.erase_ssubset hp) (p+2) (by omega) hm
      rw [← Finset.mul_prod_erase s (fun p => p^2) hp,
        ← Finset.mul_prod_erase s (fun p => (p-1)*(p+1)) hp]
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*(p+2)-5)
      calc
        _ = (4*b-5)*p^2*((4*(p+2)-5)*∏ q ∈ s.erase p, q^2) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ h).trans (le_trans (le_of_eq (by
          rw [← mul_assoc])) ((Nat.mul_le_mul_right _ (stepFactor hb hbp)).trans
            (le_of_eq (by ring))))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp
      omega

theorem allTail (n : ℕ) :
    7*(∏ p ∈ n.primeFactors, p^2) ≤ 12*(∏ p ∈ n.primeFactors, (p-1)*(p+1)) := by
  have hs : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ∧ Odd p := by
    intro p h
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp h
    have hp := Nat.prime_of_mem_primeFactors hm
    have := hp.two_le
    exact ⟨by omega, Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hne)⟩
  have ht := oddTail _ 3 le_rfl hs
  norm_num at ht
  by_cases h : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ (fun p => p^2) h,
        ← Finset.mul_prod_erase _ (fun p => (p-1)*(p+1)) h]
    norm_num
    omega
  · rw [Finset.erase_eq_of_notMem h] at ht
    omega

theorem allBound (n k : ℕ) (hn : 0 < n) :
    7*σ 1 (n^k)*n ≤ 12*σ 1 n*n^k := by
  have h := factorBound n k hn
  have ht := allTail n
  have hpos : 0 < ∏ p ∈ n.primeFactors, p^2 :=
    Finset.prod_pos fun p h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (σ 1 (n^k)*n)*(7*∏ p ∈ n.primeFactors, p^2) := by ring
    _ ≤ (σ 1 (n^k)*n)*(12*∏ p ∈ n.primeFactors, (p-1)*(p+1)) :=
      Nat.mul_le_mul_left _ ht
    _ = 12*(σ 1 (n^k)*n*∏ p ∈ n.primeFactors, (p-1)*(p+1)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 12 h).trans (le_of_eq (by ring))

theorem allMargin {n t d : ℕ} (hn : 0 < n)
    (hd : 2 ≤ d) (hk : σ 0 n = d+1) (hs : σ 1 n = 2*n+t)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    d*t < 7*n := by
  have hp := sigma_pos 1 n hn.ne'
  have hb := allBound n (d+1) hn
  have hh := sigma_mul_ge 1 ((σ 1 n)^(d+1)) (by decide) (by positivity)
  simp at hh
  rw [hk] at he
  rw [he] at hh
  have hle : (σ 1 n)^d ≤ 7*(2*n)^d := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 7*σ 1 n*n)
    calc
      _ = 7*(σ 1 n)^(d+1)*n := by rw [pow_succ];ring
      _ ≤ 7*(2^(d+1+1)*σ 1 (n^(d+1)))*n := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))
      _ = 2^(d+1+1)*(7*σ 1 (n^(d+1))*n) := by ring
      _ ≤ 2^(d+1+1)*(12*σ 1 n*n^(d+1)) := Nat.mul_le_mul_left _ hb
      _ = 48*(2*n)^d*σ 1 n*n := by rw [pow_succ 2,pow_succ 2,pow_succ n,mul_pow];ring
      _ ≤ _ := by nlinarith only [show 0 ≤ (2*n)^d*σ 1 n*n by positivity]
  rw [hs] at hle
  have h := (secondOrder (2*n) t d hd).trans (Nat.mul_le_mul_left _ hle)
  have hl : (2*(2*n)+d*t)^2 ≤ 112*n^2 :=
    Nat.le_of_mul_le_mul_right (h.trans (le_of_eq (by ring))) (by positivity : 0 < (2*n)^d)
  by_contra! hge
  have hl' := Nat.pow_le_pow_left (by omega : 11*n ≤ 2*(2*n)+d*t) 2
  nlinarith only [hl,hl',show 0 < n^2 by positivity]

theorem forceLarge {a n q : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (ha : 2^a ∣ n) (hd : q ∣ n) (hbig : q+1 ≤ 2^a)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    σ 0 n ≤ 7*q := by
  have hc : Nat.Coprime 2 q := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact ho
  have hdiv := (hc.pow_left a).mul_dvd_of_dvd_of_dvd ha hd
  obtain ⟨m,hm⟩ := hdiv
  have hp := hq.pos
  have hm0 : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm;omega
  have hprime : σ 1 q = q+1 := by
    have hg : σ 1 (q^1) = ∑ i ∈ Finset.range (1+1), q^i := sigma_one_apply_prime_pow hq
    simpa [Finset.sum_range_succ,add_comm] using hg
  have hh := sigma_mul_ge ((2:ℕ)^a*q) m (by positivity) hm0.ne'
  rw [← hm,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left a),
    sigma_two_pow,hprime] at hh
  have hpow : 2^(a+1)-1+1 = 2*2^a := by rw [pow_succ];omega
  have hq1 : (2*q+1)*2^a ≤ (2^(a+1)-1)*(q+1) := by
    nlinarith only [congrArg (fun z : ℕ => z*(q+1)) hpow,hbig]
  have hlow : 2*n+2^a*m ≤ σ 1 n := by
    apply le_trans _ hh
    rw [hm]
    exact (le_of_eq (by ring : 2*(2^a*q*m)+2^a*m=m*((2*q+1)*2^a))).trans (Nat.mul_le_mul_left _ hq1)
  by_contra! h
  have hq2 := hq.two_le
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : 2*n ≤ σ 1 n)
  have hx := allMargin hn (d:=σ 0 n-1) (by omega) (by omega) ht he
  have hj := Nat.mul_le_mul (by omega : 7*q ≤ σ 0 n-1) (by omega : 2^a*m ≤ t)
  exact hx.not_ge (le_trans (le_of_eq (by rw [hm];ring)) hj)

theorem evenMarks {n : ℕ} (hn : 0 < n) (hev : Even n) (h4 : 4 ∣ σ 0 n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    2^3 ∣ n ∧ 15 ∣ σ 1 n := by
  have ho := ((oppositeFour hn he h4).resolve_left
    (fun h => Nat.not_even_iff_odd.mpr h.1 hev)).2
  obtain ⟨a,u,hu,_,hx⟩ := evenMultFour hn ho h4
  have hc : (2 : ℕ).Coprime u := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hu
  rw [hx,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)]
  constructor
  · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  apply dvd_mul_of_dvd_left
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  have h : 4 ∣ 4*a+3+1 := by omega
  exact (show 15 ∣ (∑ i ∈ Finset.range 4, (2:ℕ)^i) by
    norm_num [Finset.sum_range_succ]).trans (geomDvd 2 4 _ h)

theorem evenRestriction {n : ℕ} (hn : 0 < n) (hev : Even n) (h4 : 4 ∣ σ 0 n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    ¬9 ∣ σ 0 n ∧ ¬25 ∣ σ 0 n := by
  obtain ⟨h8,h15⟩ := evenMarks hn hev h4 he
  have hk := sigma_pos 0 n hn.ne'
  constructor
  · intro h9
    have h := supportTest (q:=3) (by decide) (by decide) hn (by norm_num;omega) hk he
    have hd := h.mp (show 3 ∣ σ 1 n by omega)
    have hq := forceLarge hn (by decide : Nat.Prime 3) (by decide) h8 hd (by decide) he
    omega
  · intro h25
    have h := supportTest (q:=5) (by decide) (by decide) hn (by norm_num;omega) hk he
    have hd := h.mp (show 5 ∣ σ 1 n by omega)
    have hq := forceLarge hn (by decide : Nat.Prime 5) (by decide) h8 hd (by decide) he
    omega

/- Odd divisor counts and the Frobenius obstruction. -/

theorem avoidRow {p q t : ℕ} (hq : q.Prime) (ht : 0 < t)
    (hcop : t.Coprime (q * (q-1))) : ¬ q ∣ ∑ j ∈ Finset.range t, p ^ j := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro hd
  have hz : (∑ j ∈ Finset.range t, (p : ZMod q) ^ j) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range t, p ^ j) q).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hp : (p : ZMod q) ^ t = 1 := by
    have hh := geom_sum_mul (p : ZMod q) t
    rw [hz, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hu : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow ht.ne'] at hp
    exact zero_ne_one hp
  have hf := ZMod.pow_card_sub_one_eq_one hu
  have hord : orderOf (p : ZMod q) ∣ Nat.gcd t (q-1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hf)
  rw [(Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcop).gcd_eq_one] at hord
  have hp1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord)
  rw [hp1] at hz
  have htq : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp (by simpa using hz)
  exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcop).symm) htq

theorem avoidSigma {m q : ℕ} (hq : q.Prime) (hm : 0 < m)
    (ht : (σ 0 m).Coprime (q * (q-1))) : ¬ q ∣ σ 1 m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    rw [sigma_zero_apply_prime_pow hp] at ht
    rw [sigma_one_apply_prime_pow hp]
    exact avoidRow hq (by omega) ht
  | coprime a b ha hb h ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h] at ht ⊢
    rw [Nat.coprime_mul_iff_left] at ht
    intro hdiv
    exact (hq.dvd_mul.mp hdiv).elim (ia (by omega) ht.1) (ib (by omega) ht.2)

theorem frob {q : ℕ} [Fact q.Prime] (z : ZMod q) (r : ℕ) :
    z^(q^r) = z := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem rowOne {p q e k : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hk : q ∣ k) (h : (p : ZMod q)^(e*k+1) = p) :
    (σ 1 ((p^e)^k) : ZMod q) = 1 := by
  rw [← pow_mul, sigma_one_apply_prime_pow hp, Nat.cast_sum]
  simp_rw [Nat.cast_pow]
  by_cases hp1 : (p : ZMod q) = 1
  · have hz := (ZMod.natCast_eq_zero_iff k q).mpr hk
    simp [hp1,hz]
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hp1)
    rw [geom_sum_mul, h, one_mul]

theorem sourceOne {n q r : ℕ} [hq : Fact q.Prime] (hn : 0 < n) (hr : 0 < r)
    (ht : σ 0 n ∣ q^r) :
    (σ 1 (n^(q^r)) : ZMod q) = 1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    rw [sigma_zero_apply_prime_pow hp] at ht
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq.out).mp ht
    apply rowOne hp (dvd_pow_self _ hr.ne')
    rw [pow_succ, mul_comm e, pow_mul, frob, ← pow_succ, hb, frob]
  | coprime a b ha hb hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at ht
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      Nat.cast_mul, ia (by omega) (dvd_trans (dvd_mul_right _ _) ht),
      ib (by omega) (dvd_trans (dvd_mul_left _ _) ht), one_mul]

theorem supportZeroOne {n q r p : ℕ} [hq : Fact q.Prime] (hn : 0 < n)
    (ht : σ 0 n = q^r) (hp : p.Prime) (hd : p ∣ σ 1 n) :
    (p : ZMod q) = 0 ∨ (p : ZMod q) = 1 := by
  have hf : q ∣ p*(p-1) := by
    by_contra h
    apply avoidSigma hp hn _ hd
    rw [ht]
    exact (hq.out.coprime_iff_not_dvd.mpr h).pow_left _
  rcases hq.out.dvd_mul.mp hf with h | h
  · exact Or.inl ((ZMod.natCast_eq_zero_iff p q).mpr h)
  · have h' := (ZMod.natCast_eq_zero_iff (p-1) q).mpr h
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one] at h'
    exact Or.inr (sub_eq_zero.mp h')

theorem imageOne {m q r : ℕ} [Fact q.Prime] (hm : 0 < m) (hr : 0 < r)
    (ht : ∀ p : ℕ, p.Prime → p ∣ m → (p : ZMod q) = 0 ∨ (p : ZMod q) = 1) :
    (σ 1 (m^(q^r)) : ZMod q) = 1 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · simp [he]
    apply rowOne hp (dvd_pow_self _ hr.ne')
    rcases ht p hp (dvd_pow_self _ he) with h | h <;> simp [h]
  | coprime a b ha hb hc ia ib =>
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _), Nat.cast_mul,
      ia (by omega) (fun p hp hd => ht p hp (dvd_mul_of_dvd_left hd _)),
      ib (by omega) (fun p hp hd => ht p hp (dvd_mul_of_dvd_right hd _)), one_mul]

theorem noOddPrimePower {n q r : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hr : 0 < r) (ht : σ 0 n = q^r)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    False := by
  let _ : Fact q.Prime := ⟨hq⟩
  have ha := sourceOne hn hr (dvd_of_eq ht)
  have hb := imageOne (sigma_pos 1 n hn.ne') hr (fun _ => supportZeroOne hn ht)
  rw [prod_divisors_sq, ht] at he
  have hh := congrArg (fun z : ℕ => (z : ZMod q)) he
  change (σ 1 (σ 1 n ^ (q^r)) : ZMod q) = _ at hh
  have hpos : 1 ≤ (2:ℕ) ^ (q^r+1) := Nat.succ_le_iff.mpr (by positivity)
  rw [hb, Nat.cast_mul, ha, mul_one, Nat.cast_sub hpos, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ, frob] at hh
  have hz : (2 : ZMod q) = 0 := by
    calc
      (2 : ZMod q) = (2*2-1)-1 := by ring
      _ = 0 := sub_eq_zero.mpr hh.symm
  have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
  have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  rw [h2, Nat.odd_iff] at ho
  contradiction

theorem zeroPeriod {x t k q : ℕ} [Fact q.Prime] (hx : 0 < x)
    (hd : q - 1 ∣ t*k) (hk : q ∣ k) :
    (σ 1 ((x^t)^k) : ZMod q) = 1 := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    rw [← pow_mul p e t]
    apply rowOne hp hk
    by_cases h : (p : ZMod q) = 0
    · simp [h]
    obtain ⟨b,hb⟩ := hd
    rw [pow_succ, mul_assoc, hb, mul_comm e, pow_mul, pow_mul, ZMod.pow_card_sub_one_eq_one h]
    simp
  | coprime a b ha hb hc ia ib =>
    rw [mul_pow, mul_pow, isMultiplicative_sigma.map_mul_of_coprime ((hc.pow _ _).pow _ _),
      Nat.cast_mul, ia (by omega), ib (by omega), one_mul]

theorem commonPowerTest {n x y t q : ℕ} (_hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hx : 0 < x) (hy : 0 < y) (hxn : n = x ^ t) (hys : σ 1 n = y ^ t)
    (hd : q - 1 ∣ t * σ 0 n) (hk : q ∣ σ 0 n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    q ∣ 2^(σ 0 n) - 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hx1 : (σ 1 (n^σ 0 n) : ZMod q) = 1 := by
    have hh := zeroPeriod hx hd hk
    rwa [← hxn] at hh
  have hy1 := zeroPeriod hy hd hk
  rw [prod_divisors_sq, hys] at he
  have hh := congrArg (fun z : ℕ => (z : ZMod q)) he
  have hpos : 1 ≤ (2:ℕ) ^ (σ 0 n+1) := Nat.succ_le_iff.mpr (by positivity)
  have hpos' : 1 ≤ (2:ℕ) ^ σ 0 n := Nat.succ_le_iff.mpr (by positivity)
  change (σ 1 ((y^t)^σ 0 n) : ZMod q) = _ at hh
  rw [hy1, Nat.cast_mul, hx1, mul_one, Nat.cast_sub hpos, Nat.cast_one,
    Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hh
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
    rw [heq, Nat.odd_iff] at ho
    contradiction
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos', Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_right_cancel₀ h2
  calc
    _ = ((2 : ZMod q) ^ σ 0 n * 2 - 1) - 1 := by ring
    _ = 0 * (2 : ZMod q) := by rw [← hh, sub_self, zero_mul]

theorem squareCountTest {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hs : IsSquare n) (hd : q - 1 ∣ 2 * σ 0 n) (hk : q ∣ σ 0 n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    q ∣ 2^(σ 0 n) - 1 := by
  have hf := he
  rw [prod_divisors_sq] at hf
  obtain ⟨y, hy⟩ := (squareBase hn hs hf).1
  obtain ⟨x, hx⟩ := hs
  have hx0 : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [hx,h,zero_mul] at hn; omega)
  have hy0 : 0 < y := by
    have hpos := sigma_pos 1 n hn.ne'
    exact Nat.pos_of_ne_zero (by intro h; rw [hy,h,zero_mul] at hpos; omega)
  exact commonPowerTest hn hq ho hx0 hy0 (by rwa [pow_two]) (by rwa [pow_two]) hd hk he

/- The divisor sum cannot have singleton prime support. -/

theorem doubleSum {R : Type} [CommRing R] (z : R) (hz : z^2 = 0) (k : ℕ) :
    (1+z)^k = 1 + k*z ∧
    2*(∑ j ∈ Finset.range k, (1+z)^j) = 2*k + k*(k-1)*z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Finset.sum_range_succ, mul_add (2 : R), ih.2, ih.1, Nat.cast_succ]
    constructor
    · calc
        _ = 1 + ((k : R)+1)*z + k*z^2 := by ring
        _ = _ := by rw [hz]; ring
    · ring

theorem rowNotSquared {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q) :
    ¬ q^2 ∣ ∑ j ∈ Finset.range q, p^j := by
  intro h
  let _ : Fact q.Prime := ⟨hq⟩
  have hh := (ZMod.natCast_eq_zero_iff _ q).mpr (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) h)
  simp only [Nat.cast_sum,Nat.cast_pow] at hh
  have hg := geom_sum_mul (p : ZMod q) q
  rw [hh,zero_mul,ZMod.pow_card] at hg
  have hd : q ∣ p-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    exact hg.symm
  let z := ((p-1:ℕ) : ZMod (q^2))
  have hz : z^2 = 0 := by
    unfold z
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hd _
  have h1 : 1+z = (p : ZMod (q^2)) := by
    unfold z
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    ring
  have hm : (q : ZMod (q^2))*z = 0 := by
    unfold z
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_two]
    exact Nat.mul_dvd_mul_left q hd
  have hS := (doubleSum z hz q).2
  have hsum := (ZMod.natCast_eq_zero_iff _ (q^2)).mpr h
  simp only [Nat.cast_sum,Nat.cast_pow] at hsum
  rw [h1,hsum,mul_zero,mul_right_comm (q : ZMod (q^2)) _ z,hm,zero_mul,add_zero] at hS
  have h2 : q^2 ∣ 2*q := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat]
    exact hS.symm
  rw [pow_two, Nat.mul_dvd_mul_iff_right hq.pos] at h2
  have heq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
  rw [heq, Nat.odd_iff] at ho
  contradiction

theorem rowSupply {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q) :
    ∃ r : ℕ, r.Prime ∧ q ∣ r-1 ∧ r ∣ ∑ j ∈ Finset.range q, p ^ j := by
  let S := ∑ j ∈ Finset.range q, p^j
  have hS : q < S := by
    calc
      q = ∑ _j ∈ Finset.range q, (1:ℕ) := by simp
      _ < S := by
        apply Finset.sum_lt_sum
        · intro j _
          exact Nat.succ_le_of_lt (pow_pos hp.pos _)
        · exact ⟨1, Finset.mem_range.mpr hq.one_lt, by simpa using hp.one_lt⟩
  have hex : ∃ r : ℕ, r.Prime ∧ r ≠ q ∧ r ∣ S := by
    by_cases hd : q ∣ S
    · obtain ⟨a, ha⟩ := hd
      have hne : a ≠ 1 := by intro h; rw [ha,h,mul_one] at hS; omega
      obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd hne
      refine ⟨r,hr,?_,by rw [ha]; exact dvd_mul_of_dvd_right hrd q⟩
      intro heq
      subst r
      apply rowNotSquared hp hq ho
      change q^2 ∣ S
      rw [pow_two, ha]
      exact Nat.mul_dvd_mul_left _ hrd
    · obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd (show S ≠ 1 by have := hq.one_lt; omega)
      exact ⟨r,hr,fun h => hd (h ▸ hrd),hrd⟩
  obtain ⟨r,hr,hne,hrd⟩ := hex
  refine ⟨r,hr,?_,hrd⟩
  have hmul : q ∣ r*(r-1) := by
    by_contra h
    exact avoidRow hr hq.pos (hq.coprime_iff_not_dvd.mpr h) hrd
  exact (hq.dvd_mul.mp hmul).resolve_left
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm)

theorem countSupply {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ σ 0 n) :
    ∃ r : ℕ, r.Prime ∧ q ∣ r-1 ∧ r ∣ σ 1 n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    rw [sigma_zero_apply_prime_pow hp] at hd
    obtain ⟨r,hr,hq',h⟩ := rowSupply hp hq ho
    rw [sigma_one_apply_prime_pow hp]
    exact ⟨r,hr,hq',dvd_trans h (geomDvd p _ _ hd)⟩
  | coprime a b ha hb hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at hd ⊢
    rcases hq.dvd_mul.mp hd with h | h
    · obtain ⟨r,hr,hq',h⟩ := ia (by omega) h
      exact ⟨r,hr,hq',dvd_mul_of_dvd_left h _⟩
    · obtain ⟨r,hr,hq',h⟩ := ib (by omega) h
      exact ⟨r,hr,hq',dvd_mul_of_dvd_right h _⟩

theorem deficientSide {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2))
    (hs : σ 1 n ≤ 2*n) :
    49*σ 1 n ≤ 24*σ 1 (σ 1 n) ∧ 2*σ 1 n < σ 1 (σ 1 n) := by
  rw [prod_divisors_sq] at he
  have hk : 2 ≤ σ 0 n := by
    have hn1 : n ≠ 1 := by intro h; rw [h] at he; norm_num at he
    have hpos := sigma_pos 0 n hn.ne'
    have hne : σ 0 n ≠ 1 := fun h => hn1 ((sigma_eq_one_iff 0 n).mp h)
    omega
  obtain ⟨d,hd⟩ : ∃ d : ℕ, σ 0 n = d+1 := ⟨σ 0 n-1, by omega⟩
  have hd0 : 1 ≤ d := by omega
  let s := σ 1 n
  have hsp : 0 < s := sigma_pos 1 n hn.ne'
  have hM : 7*2^d ≤ 2*(2^(d+1+1)-1) := by
    have h2 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hd0
    rw [pow_succ, pow_succ]
    omega
  have ho : n^d*s ≤ σ 1 (n^(d+1)) := by
    rw [pow_succ']
    exact sigma_mul_ge n (n^d) hn.ne' (pow_ne_zero _ hn.ne')
  have hu := allBound s (d+1) hsp
  rw [hd] at he
  change σ 1 (s^(d+1)) = _ at he
  have hh : 49*s ≤ 24*σ 1 s := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < s^d*s)
    calc
      _ ≤ 49*s*((2*n)^d*s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs d))
      _ = 7*(7*2^d)*(n^d*s)*s := by rw [mul_pow]; ring
      _ ≤ 7*(2*(2^(d+1+1)-1))*σ 1 (n^(d+1))*s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) ho)
      _ = 2*(7*σ 1 (s^(d+1))*s) := by rw [he]; ring
      _ ≤ _ := (Nat.mul_le_mul_left 2 hu).trans (le_of_eq (by ring))
  exact ⟨hh, show 2*s < σ 1 s by omega⟩

theorem oddPowerNecessary {n q b : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hs : σ 1 n = q^b)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    2*n < σ 1 n := by
  by_contra! hl
  have h := (deficientSide hn he hl).2
  rw [hs] at h
  have hle := geoUpper hq b
  have hp := hq.two_le
  have hh : 2*q^b*(q-1) < σ 1 (q^b)*(q-1) :=
    Nat.mul_lt_mul_of_pos_right h (by omega)
  have hm : q^b*q ≤ 2*q^b*(q-1) := by
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (not_lt.mpr (hle.trans hm)) hh

theorem noEvenCount {n q b : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hs : σ 1 n = q^b)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    Odd (σ 0 n) := by
  have hab := oddPowerNecessary hn hq hs he
  obtain ⟨a,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hc : (2 : ℕ).Coprime u := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hu
  have hso : Odd (σ 1 (2^a*u)) := hs.symm ▸ ho.pow
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), Nat.odd_mul,
      oddSigmaOddBase hu] at hso
  rw [← Nat.not_even_iff_odd]
  intro ht
  have hu1 : σ 0 u ≠ 1 := by
    intro h
    have hh := (sigma_eq_one_iff _ _).mp h
    rw [hh, mul_one, sigma_two_pow, pow_succ] at hab
    omega
  obtain ⟨l,hl,hld⟩ := Nat.exists_prime_and_dvd hu1
  have hol := hso.2.of_dvd_nat hld
  have h₃ : 3 ∣ σ 1 (2^a*u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _), sigma_zero_apply_prime_pow
      Nat.prime_two, Nat.even_mul] at ht
    have hd := even_iff_two_dvd.mp (ht.resolve_right (Nat.not_even_iff_odd.mpr hso.2))
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),sigma_one_apply_prime_pow
      Nat.prime_two]
    apply dvd_mul_of_dvd_left
    have h := geomDvd 2 2 _ hd
    rw [show (∑ i ∈ Finset.range 2, (2:ℕ)^i) = 3 by norm_num [Finset.sum_range_succ]] at h
    exact h
  rw [hs] at h₃
  have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
    (Nat.prime_three.dvd_of_dvd_pow h₃)
  have hd : l ∣ σ 0 (2 ^ a * u) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)]
    exact dvd_mul_of_dvd_right hld _
  obtain ⟨r,hr,hrr,hrd⟩ := countSupply hn hl hol hd
  rw [hs] at hrd
  have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)
  rw [hrq, ← heq] at hrr
  have h2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hrr
  rw [h2,Nat.odd_iff] at hol
  contradiction

theorem fixedRowPower {n k l : ℕ} [Fact l.Prime] (hn : 0 < n)
    (hk : l ∣ k) (hs : ∀ d : ℕ, d ∣ σ 1 n → (d : ZMod l) = 1) :
    (σ 1 (n^k) : ZMod l) = 1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    have h := hs _ (dvd_refl _)
    rw [sigma_one_apply_prime_pow hp, Nat.cast_sum] at h
    simp_rw [Nat.cast_pow] at h
    have hh := geom_sum_mul (p : ZMod l) (e+1)
    rw [h, one_mul, pow_succ] at hh
    have hfix : (p : ZMod l)^e * p = p := sub_left_inj.mp hh.symm
    apply rowOne hp hk
    rw [pow_succ, pow_mul]
    have hx : ∀ j : ℕ, ((p : ZMod l)^e)^j * p = p := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,mul_assoc,hfix,ih]
    exact hx k
  | coprime a b ha hb hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at hs
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),Nat.cast_mul,
      ia (by omega) (fun d hd => hs d (dvd_mul_of_dvd_left hd _)),
      ib (by omega) (fun d hd => hs d (dvd_mul_of_dvd_right hd _)),one_mul]

theorem leastNotFixed {k l : ℕ} [hl : Fact l.Prime] (ho : Odd k)
    (hd : l ∣ k) (hm : ∀ r : ℕ, r.Prime → r ∣ k → l ≤ r) :
    (2 : ZMod l)^k ≠ 1 := by
  have hcop : k.Coprime (l-1) := by
    by_contra h
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd h
    have hrk := dvd_trans hrd (Nat.gcd_dvd_left _ _)
    have hrl := dvd_trans hrd (Nat.gcd_dvd_right _ _)
    have hlo := hl.out.one_lt
    have hle := Nat.le_of_dvd (by omega : 0 < l-1) hrl
    exact (not_lt.mpr (hm r hr hrk)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have h2d : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h)
    have hl2 := (Nat.prime_dvd_prime_iff_eq hl.out Nat.prime_two).mp h2d
    rw [hl2] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  intro he
  have ha := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one he)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2))
  rw [hcop.gcd_eq_one] at ha
  have hi := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one ha)
  exact one_ne_zero (show (1 : ZMod l) = 0 by
    calc
      (1 : ZMod l) = 2-1 := by ring
      _ = 0 := sub_eq_zero.mpr hi)

theorem someNontrivialDivisor {n l : ℕ} (hn : 0 < n) (hl : l.Prime)
    (ho : Odd (σ 0 n)) (hd : l ∣ σ 0 n)
    (hm : ∀ r : ℕ, r.Prime → r ∣ σ 0 n → l ≤ r)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    ¬ ∀ d : ℕ, d ∣ σ 1 n → (d : ZMod l) = 1 := by
  let _ : Fact l.Prime := ⟨hl⟩
  intro hs
  have ha := fixedRowPower hn hd hs
  have hi : ∀ m : ℕ, 0 < m → (∀ d : ℕ, d ∣ m → (d : ZMod l) = 1) →
      (σ 1 (m ^ σ 0 n) : ZMod l) = 1 := by
    intro m hs0 hs
    induction m using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e hp =>
      by_cases hh : e=0
      · simp [hh]
      apply rowOne hp hd
      simp [hs p (dvd_pow_self p hh)]
    | coprime a b had hbd hc ia ib =>
      rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),Nat.cast_mul,
        ia (by omega) (fun d hd => hs d (dvd_mul_of_dvd_left hd _)),
        ib (by omega) (fun d hd => hs d (dvd_mul_of_dvd_right hd _)),one_mul]
  have hb := hi (σ 1 n) (sigma_pos 1 n hn.ne') hs
  rw [prod_divisors_sq] at he
  have h := congrArg (fun z : ℕ => (z : ZMod l)) he
  change (σ 1 (σ 1 n ^ σ 0 n) : ZMod l) = _ at h
  have hpos : 1 ≤ (2:ℕ) ^ (σ 0 n+1) := Nat.succ_le_iff.mpr (by positivity)
  rw [hb,Nat.cast_mul,ha,mul_one,Nat.cast_sub hpos,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_succ] at h
  have h2 : (2:ZMod l) ≠ 0 := by
    intro hz
    have hl2 := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using hz))
    rw [hl2] at hd
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
  apply leastNotFixed ho hd hm
  apply mul_right_cancel₀ h2
  calc
    _ = ((2:ZMod l)^σ 0 n * 2 - 1) + 1 := by ring
    _ = 1*2 := by rw [← h]; ring

theorem noOddSigmaPower {n q b : ℕ} (hn : 0 < n) (hq : q.Prime) (ho : Odd q)
    (hs : σ 1 n = q^b)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    False := by
  have ht := noEvenCount hn hq ho hs he
  have hne : σ 0 n ≠ 1 := by
    intro h
    have h1 := (sigma_eq_one_iff _ _).mp h
    rw [prod_divisors_sq,h1] at he
    norm_num at he
  let l := (σ 0 n).minFac
  have hl : l.Prime := Nat.minFac_prime hne
  have hd : l ∣ σ 0 n := Nat.minFac_dvd _
  obtain ⟨r,hr,hlr,hrd⟩ := countSupply hn hl (ht.of_dvd_nat hd) hd
  rw [hs] at hrd
  have hrq := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrd)
  subst r
  have hq1 := (ZMod.natCast_eq_zero_iff _ l).mpr hlr
  rw [Nat.cast_sub hq.one_lt.le, Nat.cast_one] at hq1
  apply someNontrivialDivisor hn hl ht hd (fun _ hp hd => Nat.minFac_le_of_dvd hp.two_le hd) he
  intro d h
  rw [hs] at h
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp h
  rw [Nat.cast_pow,sub_eq_zero.mp hq1,one_pow]

theorem pairRows (p k : ℕ) :
    ∑ j ∈ Finset.range (2 * k), p ^ j =
    (p + 1) * ∑ j ∈ Finset.range k, (p ^ 2) ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, pow_succ p (2*k), ← pow_mul]
    ring

theorem mersenneSupport {n b : ℕ} (hn : 0 < n) (hs : σ 1 n ∣ 2^b) :
    ∀ p ∈ n.primeFactors, 3 ≤ p ∧ ∃ j : ℕ, p+1 = 2^j := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    intro q hq
    by_cases ha : a = 0
    · simp [ha] at hq
    rw [Nat.primeFactors_prime_pow ha hp, Finset.mem_singleton] at hq
    subst q
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hs
    have hi0 : i ≠ 0 := by
      intro hz
      rw [hz, pow_zero] at hi
      exact (one_lt_pow₀ hp.one_lt ha).ne' ((sigma_eq_one_iff _ _).mp hi)
    have he : Even (σ 1 (p^a)) := by
      rw [hi, even_iff_two_dvd]
      exact dvd_pow_self _ hi0
    have hao : Odd a := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨j,hj⟩
      rw [hj, pow_add, ← pow_two] at he
      exact Nat.not_even_iff_odd.mpr (oddSigmaSquare (pow_ne_zero _ hp.ne_zero)).2 he
    obtain ⟨j,hj⟩ := hao
    rw [hj, sigma_one_apply_prime_pow hp, show 2*j+1+1=2*(j+1) by omega, pairRows] at hs
    have hd : p+1 ∣ 2^b := dvd_trans (dvd_mul_right _ _) hs
    have h3 : 3 ≤ p := by
      have h2 := hp.two_le
      by_contra! h
      have heq : p = 2 := by omega
      rw [heq] at hd
      exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨h3,e,he⟩
  | coprime a c ha hc h ia ic =>
    rw [isMultiplicative_sigma.map_mul_of_coprime h] at hs
    intro p hp
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : c ≠ 0), Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact ia (by omega) (dvd_trans (dvd_mul_right _ _) hs) p hp
    · exact ic (by omega) (dvd_trans (dvd_mul_left _ _) hs) p hp

theorem eulerUpper (n : ℕ) (hn : 0 < n) :
    σ 1 n*(∏ p ∈ n.primeFactors, (p-1)) ≤ n*(∏ p ∈ n.primeFactors, p) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a=0
    · simp [ha]
    rw [Nat.primeFactors_prime_pow ha hp, Finset.prod_singleton, Finset.prod_singleton]
    exact geoUpper hp _
  | coprime a b ha hb hc ia ib =>
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      Finset.prod_union hc.disjoint_primeFactors, Finset.prod_union hc.disjoint_primeFactors,
      isMultiplicative_sigma.map_mul_of_coprime hc]
    have h := Nat.mul_le_mul (ia (by omega)) (ib (by omega))
    ring_nf at h ⊢
    exact h

theorem mersenneTail (s : Finset ℕ) (b : ℕ) (hb : 3 ≤ b)
    (hs : ∀ p ∈ s, b ≤ p ∧ ∃ j : ℕ, p+1=2^j) :
    (b-1)*(∏ p ∈ s, p) ≤ (b+1)*(∏ p ∈ s, (p-1)) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let p := s.min' ne
      have hp : p ∈ s := s.min'_mem ne
      obtain ⟨hbp,i,hi⟩ := hs p hp
      have hm : ∀ q ∈ s.erase p, 2*p+1 ≤ q ∧ ∃ j : ℕ, q+1=2^j := by
        intro q hq
        obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hq
        have hle : p ≤ q := s.min'_le q hmem
        obtain ⟨_,j,hj⟩ := hs q hmem
        refine ⟨?_,j,hj⟩
        have hij : i < j := by
          by_contra! h
          have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
          omega
        have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show i+1 ≤ j from hij)
        rw [pow_succ] at h
        omega
      have h := ih _ (Finset.erase_ssubset hp) (2*p+1) (by omega) hm
      rw [Nat.add_sub_cancel] at h
      have hl : 2*(p*(∏ q ∈ s.erase p, q)) ≤ 2*((p+1)*(∏ q ∈ s.erase p, (q-1))) := by
        rw [← mul_assoc, ← mul_assoc 2 (p+1), show 2*(p+1)=2*p+1+1 by omega]
        exact h
      have hsmall : (b-1)*(p+1) ≤ (b+1)*(p-1) := by
        rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one, mul_add b, add_mul, mul_one, one_mul]
        omega
      rw [← Finset.mul_prod_erase s (fun p => p) hp,
        ← Finset.mul_prod_erase s (fun p => p-1) hp]
      calc
        _ ≤ (b-1)*((p+1)*(∏ q ∈ s.erase p, (q-1))) :=
          Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left hl (by decide))
        _ ≤ _ := by rw [← mul_assoc, ← mul_assoc]; exact Nat.mul_le_mul_right _ hsmall
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
      simp
      omega

theorem noSigmaPowerTwo {n b : ℕ} (hn : 0 < n) (hs : σ 1 n = 2^b)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    False := by
  have ht := mersenneTail _ 3 le_rfl (mersenneSupport hn (dvd_of_eq hs))
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p-1) :=
    Finset.prod_pos fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have hle : σ 1 n ≤ 2*n := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    have h := eulerUpper n hn
    have hi := Nat.mul_le_mul_left n ht
    norm_num at hi
    nlinarith only [h,hi]
  have h := (deficientSide hn he hle).2
  rw [hs,sigma_two_pow,pow_succ] at h
  omega

theorem noPrimePowerSum {n q b : ℕ} (hn : 0 < n) (hq : q.Prime)
    (hs : σ 1 n = q^b)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ i ∈ n.divisors, i^2)) :
    False := by
  rcases hq.eq_two_or_odd with h | h
  · subst q
    exact noSigmaPowerTwo hn hs he
  · exact noOddSigmaPower hn hq (Nat.odd_iff.mpr h) hs he

/- Eliminate all multiples of six by bounding the two selected exponents. -/

theorem sigmaSub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    σ 1 (a*b) ≤ σ 1 a * σ 1 b := by
  let f (d : ℕ) := (d.gcd a, d / d.gcd a)
  let val (x : ℕ × ℕ) := x.1*x.2
  have hv (d : ℕ) : val (f d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : Set.InjOn f (↑(a*b).divisors) := by
    intro x _ y _ h
    rw [← hv x, ← hv y, h]
  have hsub : (a*b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have hd0 := Nat.pos_of_mem_divisors hd
    have hg := Nat.gcd_pos_of_pos_left a hd0
    have ham := Nat.gcd_dvd_right d a
    have hdm := Nat.gcd_dvd_left d a
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ham, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨?_, hb.ne'⟩⟩
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hdm hg, ← mul_assoc, Nat.mul_div_cancel' ham]
    exact (Nat.mem_divisors.mp hd).1
  calc
    σ 1 (a*b) = ∑ z ∈ (a*b).divisors.image f, val z := by
      rw [Finset.sum_image hf, sigma_one_apply]
      exact Finset.sum_congr rfl fun d _ => (hv d).symm
    _ ≤ ∑ z ∈ a.divisors ×ˢ b.divisors, val z := Finset.sum_le_sum_of_subset hsub
    _ = σ 1 a * σ 1 b := by
      rw [Finset.sum_product, sigma_one_apply, sigma_one_apply, Finset.sum_mul_sum]

theorem strictSigmaSub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hb1 : 1 < b) (hdv : b ∣ a) :
    σ 1 (a*b) < σ 1 a * σ 1 b := by
  let f (d : ℕ) := (d.gcd a, d / d.gcd a)
  let val (x : ℕ × ℕ) := x.1*x.2
  have hv (d : ℕ) : val (f d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : Set.InjOn f (↑(a*b).divisors) := by
    intro x _ y _ h
    rw [← hv x, ← hv y, h]
  have hsub : (a*b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have hd0 := Nat.pos_of_mem_divisors hd
    have hg := Nat.gcd_pos_of_pos_left a hd0
    have ham := Nat.gcd_dvd_right d a
    have hdm := Nat.gcd_dvd_left d a
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ham, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨?_, hb.ne'⟩⟩
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hdm hg, ← mul_assoc, Nat.mul_div_cancel' ham]
    exact (Nat.mem_divisors.mp hd).1
  have hnot : (1,b) ∉ (a*b).divisors.image f := by
    intro hh
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hh
    have heq : b = d := by
      calc
        b = val (1,b) := by simp [val]
        _ = d := by rw [← he, hv]
    subst d
    have hh := congrArg Prod.fst he
    change b.gcd a = 1 at hh
    rw [Nat.gcd_eq_left hdv] at hh
    omega
  have hhit : (1,b) ∈ a.divisors ×ˢ b.divisors :=
    Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_refl _,hb.ne'⟩⟩
  calc
    σ 1 (a*b) = ∑ z ∈ (a*b).divisors.image f, val z := by
      rw [Finset.sum_image hf, sigma_one_apply]
      exact Finset.sum_congr rfl fun d _ => (hv d).symm
    _ < ∑ z ∈ insert (1,b) ((a*b).divisors.image f), val z := by
      rw [Finset.sum_insert hnot]
      exact Nat.lt_add_of_pos_left (by simpa [val] using hb)
    _ ≤ ∑ z ∈ a.divisors ×ˢ b.divisors, val z :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hhit hsub)
    _ = σ 1 a * σ 1 b := by
      rw [Finset.sum_product, sigma_one_apply, sigma_one_apply, Finset.sum_mul_sum]

theorem strictPower {y k : ℕ} (hy : 1 < y) (hk : 2 ≤ k) :
    σ 1 (y^k) < (σ 1 y)^k := by
  have hy0 : 0 < y := by omega
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_two,pow_two]
    exact strictSigmaSub y y hy0 hy0 hy (dvd_refl _)
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    exact (sigmaSub _ _ (by positivity) hy0).trans_lt
      (Nat.mul_lt_mul_of_pos_right ih (sigma_pos _ _ hy0.ne'))

theorem scale {u x : ℕ} (hu : 0 < u) (hx : 0 < x) (hd : u ∣ x) :
    x*σ 1 u ≤ u*σ 1 x := by
  obtain ⟨v,rfl⟩ := hd
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (sigma_mul_ge _ _ hu.ne'
    (by intro h; simp [h] at hx))

theorem twoThreeMax (a b k : ℕ) :
    σ 1 (((2:ℕ)^a*3^b)^k) ≤ 3*(2^a*3^b)^k := by
  rw [mul_pow,← pow_mul,← pow_mul]
  have h2 := geoUpper Nat.prime_two (a*k)
  have h3 := geoUpper (by decide : Nat.Prime 3) (b*k)
  have h := Nat.mul_le_mul h2 h3
  have h' := sigmaSub (2^(a*k)) (3^(b*k)) (by positivity) (by positivity)
  norm_num at h
  nlinarith only [h,h']

theorem twoThreeCompare {n x u k : ℕ} (hx : 0 < x) (hu : 0 < u)
    (hc : x.Coprime u) (hn : n = x*u) (hk : 2 ≤ k)
    (he : σ 1 (σ 1 n ^ k) = (2 ^ (k + 1) - 1) * σ 1 (n^k))
    (hs : σ 1 (x^k) ≤ 3*x^k)
    {a b c d : ℕ} (h : a*x ≤ b*σ 1 x)
    (ht : c*(σ 1 n)^k ≤ d*σ 1 (σ 1 n^k)) :
    c*a^k ≤ (6*d)*(2*b)^k := by
  have hv : σ 1 (u^k) ≤ (σ 1 u)^k := by
    by_cases hh : u = 1
    · simp [hh]
    exact (strictPower (by omega) hk).le
  have h0 : 0 < σ 1 u := sigma_pos _ _ hu.ne'
  rw [he, hn, isMultiplicative_sigma.map_mul_of_coprime hc, mul_pow x,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow k k)] at ht
  have h2 : 2^(k+1)-1 ≤ (2:ℕ)^k*2 := by rw [pow_succ]; omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < x^k*(σ 1 u)^k)
  calc
    _ = (c*(a*x)^k)*(σ 1 u)^k := by rw [mul_pow]; ring
    _ ≤ (c*(b*σ 1 x)^k)*(σ 1 u)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k))
    _ = b^k*(c*(σ 1 x * σ 1 u)^k) := by rw [mul_pow,mul_pow]; ring
    _ ≤ b^k*(d*(2^k*2*(3*x^k*(σ 1 u)^k))) :=
      Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _
        (Nat.mul_le_mul h2 (Nat.mul_le_mul hs hv))))
    _ = _ := by rw [mul_pow]; ring

theorem boundedExp {a b c d k l : ℕ} (hb : 0 < b) (hab : b ≤ a)
    (h : c*a^k ≤ d*b^k) (h0 : d*b^l < c*a^l) : k < l := by
  by_contra! hle
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc] at h
  exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0 (pow_pos hb e))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab e))).not_ge h

theorem peelThree (m : ℕ) (hm : 0 < m) :
    ∃ b u : ℕ, 0 < u ∧ Nat.Coprime 3 u ∧ m = 3^b*u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 3 ∣ m
    · obtain ⟨j,hj⟩ := h
      obtain ⟨b,u,hu,hc,he⟩ := ih j (by omega) (by omega)
      refine ⟨b+1,u,hu,hc,?_⟩
      rw [hj,he,pow_succ]; ring
    exact ⟨0,m,hm,(show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr h,by simp⟩

theorem sixSplit {n : ℕ} (hn : 0 < n) (h : 6 ∣ n) :
    ∃ a b u : ℕ, 0 < a ∧ 0 < b ∧ 0 < u ∧ (2^a*3^b).Coprime u ∧
      n = 2^a*3^b*u := by
  obtain ⟨a,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have ha : 0 < a := by
    by_contra! h0
    rw [show a=0 by omega,pow_zero,one_mul] at he
    rw [Nat.odd_iff] at hm
    omega
  have h2 : Nat.Coprime 2 m := by
    rw [Nat.prime_two.coprime_iff_not_dvd,← even_iff_two_dvd,Nat.not_even_iff_odd]
    exact hm
  have hm0 : 0 < m := by rw [Nat.odd_iff] at hm;omega
  obtain ⟨b,u,hu,h3,hmu⟩ := peelThree m hm0
  have hd : 3 ∣ m := by
    apply ((show Nat.Coprime 3 2 by decide).pow_right a).dvd_of_dvd_mul_left
    rw [← he];omega
  have hb : 0 < b := by
    by_contra! h0
    rw [show b=0 by omega,pow_zero,one_mul] at hmu
    rw [hmu] at hd
    exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp h3 hd
  have hu2 := h2.of_dvd_right (show u ∣ m by rw [hmu]; exact dvd_mul_left _ _)
  exact ⟨a,b,u,ha,hb,hu,(hu2.pow_left a).mul_left (h3.pow_left b),by rw [he,hmu,mul_assoc]⟩

theorem rowEq {p : ℕ} (hp : p.Prime) (i : ℕ) : σ 1 (p^i) = ((p^(i+1)-1)/(p-1)) := by
  have hh := geom_sum_mul_add (p-1) (i+1)
  rw [Nat.sub_add_cancel hp.one_lt.le] at hh
  rw [sigma_one_apply_prime_pow hp,← hh,Nat.add_sub_cancel]
  exact (Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)).symm

theorem pairEq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (a b k : ℕ) : σ 1 ((p^a*q^b)^k) = ((p^((a*k)+1)-1)/(p-1))*((q^((b*k)+1)-1)/(q-1)) := by
  rw [mul_pow,← pow_mul,← pow_mul,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
    rowEq hp,rowEq hq]

theorem baseEq (a b : ℕ) : σ 1 (2^a*3^b) = ((2^(a+1)-1)/(2-1))*((3^(b+1)-1)/(3-1)) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((show Nat.Coprime 2 3 by decide).pow a b),
      rowEq Nat.prime_two,rowEq (show Nat.Prime 3 by decide)]

theorem smallPair {a b k p q c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hc : p.Coprime q)
    (hs : ((2^(a+1)-1)/(2-1))*((3^(b+1)-1)/(3-1)) = p^c*q^d)
    (hx : ((p^((c*k)+1)-1)/(p-1))*((q^((d*k)+1)-1)/(q-1)) ≠ (2^(k+1)-1)*(((2^((a*k)+1)-1)/(2-1))*((3^((b*k)+1)-1)/(3-1))))
    (he : σ 1 (σ 1 (2^a*3^b)^k) = (2^(k+1)-1)*σ 1 ((2^a*3^b)^k)) : False := by
  rw [baseEq,hs,pairEq hp hq hc, pairEq Nat.prime_two (by decide : Nat.Prime 3)
    (by decide : Nat.Coprime 2 3)] at he
  exact hx he

theorem threeBound {n a b u : ℕ} (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hc : (2^a*3^b).Coprime u)
    (hnx : n = 2^a*3^b*u)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    u = 1 ∧ ((a=1 ∧ (b=2 ∨ b=4 ∨ b=6)) ∨
      (a=2 ∧ (b=1 ∨ b=2)) ∨ (a=4 ∧ b=1)) := by
  have hu0 := sigma_pos 0 u hu.ne'
  have ht : σ 0 n = (a+1)*(b+1)*σ 0 u := by
    rw [hnx,isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime ((show Nat.Coprime 2 3 by decide).pow a b),
      sigma_zero_apply_prime_pow Nat.prime_two,sigma_zero_apply_prime_pow
        (show Nat.Prime 3 by decide)]
  have htwo : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have hen : Even n := even_iff_two_dvd.mpr (by
    rw [hnx]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left htwo _) _)
  have hopen : Odd a → Odd (b+1) ∧ Odd (σ 0 u) := by
    intro ho
    rw [← Nat.odd_mul]
    by_contra hno
    have hv := Nat.not_odd_iff_even.mp hno
    have h4 : 4 ∣ σ 0 n := by
      rw [ht,mul_assoc]
      exact Nat.mul_dvd_mul (show 2 ∣ a+1 by rw [Nat.odd_iff] at ho;omega)
        (even_iff_two_dvd.mp hv)
    have hs := ((oppositeFour hn he h4).resolve_left
      (fun h => Nat.not_even_iff_odd.mpr h.1 hen)).2
    rw [hnx,isMultiplicative_sigma.map_mul_of_coprime hc,
      isMultiplicative_sigma.map_mul_of_coprime ((show Nat.Coprime 2 3 by decide).pow a b),
      Nat.odd_mul,Nat.odd_mul] at hs
    have hu2 : (2:ℕ).Coprime u := hc.of_dvd_left (dvd_mul_of_dvd_left htwo _)
    rw [Nat.prime_two.coprime_iff_not_dvd,← even_iff_two_dvd,Nat.not_even_iff_odd] at hu2
    have hb2 := (oddSigmaOddBase (show Odd ((3:ℕ)^b) from (by decide : Odd (3:ℕ)).pow)).mp hs.1.2
    rw [sigma_zero_apply_prime_pow (show Nat.Prime 3 by decide)] at hb2
    exact hno (Nat.odd_mul.mpr ⟨hb2,(oddSigmaOddBase hu2).mp hs.2⟩)
  have hk : 2 ≤ σ 0 n := by
    rw [ht]
    exact le_trans (by omega : 2 ≤ a+1)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans (Nat.le_mul_of_pos_right _ hu0))
  have hpos := sigma_pos 1 n hn.ne'
  have hcmp := @twoThreeCompare n (2^a*3^b) u (σ 0 n) (by positivity) hu hc hnx hk he
    (twoThreeMax a b _)
  have ht' : (a+1)*(b+1) ≤ σ 0 n := by rw [ht]; exact Nat.le_mul_of_pos_right _ hu0
  by_cases h1 : a = 1
  · have hp := hopen (by rw [h1]; decide)
    rw [Nat.odd_iff,Nat.odd_iff] at hp
    have hb2 : 2 ≤ b := by omega
    have hd : 2^1*3^2 ∣ 2^a*3^b :=
      Nat.mul_dvd_mul (pow_dvd_pow 2 ha) (pow_dvd_pow 3 hb2)
    have hh := scale (by decide) (by positivity) hd
    rw [baseEq 1 2,show ((2^(1+1)-1)/(2-1)) * ((3^(2+1)-1)/(3-1)) = 39 by decide] at hh
    have h3 : 3 ∣ σ 1 n := by
      rw [hnx,isMultiplicative_sigma.map_mul_of_coprime hc,baseEq,h1]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (show 3 ∣ ((2^(1+1)-1)/(2-1)) by decide) _) _
    have hj := scale (by decide) (by positivity) ((pow_dvd_pow_of_dvd h3 2).trans (pow_dvd_pow _ hk) :
      3^2 ∣ (σ 1 n)^(σ 0 n))
    rw [rowEq (show Nat.Prime 3 by decide),show ((3^(2+1)-1)/(3-1)) = 13 by decide] at hj
    have hm := hcmp (a:=13) (b:=6) (c:=13) (d:=9) (by norm_num at hh;omega)
      (by rw [mul_comm 13];exact hj)
    have hh' := boundedExp (l:=18) (by decide) (by decide) hm (by decide)
    rw [h1] at ht ht'
    have htau : σ 0 u = 1 := by
      by_contra h
      have hl := Nat.mul_le_mul (by omega : 6 ≤ (1+1)*(b+1)) (by omega : 3 ≤ σ 0 u)
      omega
    exact ⟨(sigma_eq_one_iff 0 u).mp htau,Or.inl ⟨h1,by omega⟩⟩
  have h2 : 2 ≤ a := by omega
  have hd : 2^2*3^1 ∣ 2^a*3^b := Nat.mul_dvd_mul (pow_dvd_pow 2 h2) (pow_dvd_pow 3 hb)
  have hh := scale (by decide) (by positivity) hd
  rw [baseEq 2 1,show ((2^(2+1)-1)/(2-1)) * ((3^(1+1)-1)/(3-1)) = 28 by decide] at hh
  have hj := scale (by decide : 0 < 1) (by positivity) (one_dvd (σ 1 n ^ σ 0 n))
  simp at hj
  have hm := hcmp (a:=7) (b:=3) (c:=1) (d:=1) (by norm_num at hh;omega) (by simpa using hj)
  have hh' := boundedExp (l:=12) (by decide) (by decide) hm (by decide)
  have htau : σ 0 u = 1 := by
    by_contra h
    have hl := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 3 ≤ a+1) (by omega : 2 ≤ b+1))
      (by omega : 2 ≤ σ 0 u)
    omega
  have hba : 2*(a+1) ≤ (a+1)*(b+1) := by
    rw [mul_comm 2];exact Nat.mul_le_mul_left _ (by omega)
  have hbb := Nat.mul_le_mul_right (b+1) (by omega : 3 ≤ a+1)
  refine ⟨(sigma_eq_one_iff 0 u).mp htau,?_⟩
  by_cases h3 : a=3
  · have heven := (hopen (by rw [h3];decide)).1
    rw [Nat.odd_iff] at heven
    rw [h3] at ht'
    omega
  by_cases h4 : a=4
  · rw [h4] at ht'
    omega
  omega

set_option maxRecDepth 4096 in
theorem noSix {n : ℕ} (hn : 0 < n) (h : 6 ∣ n)
    (he : σ 1 (σ 1 n ^ σ 0 n) =
      (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) : False := by
  rw [prod_divisors_sq] at he
  obtain ⟨a,b,u,ha,hb,hu,hc,hnx⟩ := sixSplit hn h
  obtain ⟨rfl,hcases⟩ := threeBound hn ha hb hu hc hnx he
  rw [mul_one] at hnx
  have hk : σ 0 n = (a+1)*(b+1) := by
    rw [hnx,isMultiplicative_sigma.map_mul_of_coprime
      ((by decide : Nat.Coprime 2 3).pow a b),sigma_zero_apply_prime_pow
      Nat.prime_two,sigma_zero_apply_prime_pow (by decide : Nat.Prime 3)]
  rw [hk,hnx] at he
  rcases hcases with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact smallPair (a:=1) (b:=2) (k:=((1+1)*(2+1))) (p:=3) (q:=13) (c:=1) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) he
  · exact smallPair (a:=1) (b:=4) (k:=((1+1)*(4+1))) (p:=3) (q:=11) (c:=1) (d:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) he
  · exact smallPair (a:=1) (b:=6) (k:=((1+1)*(6+1))) (p:=3) (q:=1093) (c:=1) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) he
  · exact smallPair (a:=2) (b:=1) (k:=((2+1)*(1+1))) (p:=2) (q:=7) (c:=2) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) he
  · exact smallPair (a:=2) (b:=2) (k:=((2+1)*(2+1))) (p:=7) (q:=13) (c:=1) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) he
  · exact smallPair (a:=4) (b:=1) (k:=((4+1)*(1+1))) (p:=2) (q:=31) (c:=2) (d:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) he

/- At a pure power of two, the totient lies strictly between consecutive integers. -/

theorem taylorTwo {t : ℚ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    1-((k:ℚ)+1)*t ≤ (1-t)^(k+1) ∧
    (1-t)^(k+1) ≤ 1-((k:ℚ)+1)*t+((k:ℚ)+1)*k*t^2/2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hs : 0 ≤ 1-t := sub_nonneg.mpr ht1
    rw [pow_succ,Nat.cast_succ]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_right ih.1 hs,
        show 0 ≤ ((k:ℚ)+1)*t^2 by positivity]
    · nlinarith only [mul_le_mul_of_nonneg_right ih.2 hs,
        show 0 ≤ ((k:ℚ)+1)*k*t^3 by positivity]

theorem powerSquare {k : ℕ} (hk : 5 ≤ k) : k^2+1 < (2:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 2 k]
    nlinarith [show 2*k ≤ k^2 by nlinarith]

theorem powerThree {k : ℕ} (hk : 2 ≤ k) : 2*2^k < (3:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ,pow_succ]
    omega

theorem exactInterval {D E F : ℚ} {k : ℕ}
    (hD : (k:ℚ)^2+1 < D) (hE : D^2 ≤ E)
    (hlo : D*E*(D-1/2)*(1-1/D)^(k+1) <
      (2*D-1)*(2*E-1)*F)
    (hhi : (2*D-1)*(2*E-1)*F ≤ D^2*E*(1-1/D)^(k+1)) :
    D-k-1 < 4*F ∧ 4*F < D-k := by
  have hd : 1 < D := by nlinarith [sq_nonneg (k:ℚ)]
  have he : 1 < E := by nlinarith
  have hd0 : 0 < D := by linarith
  have he0 : 0 < E := by linarith
  have hdk : 0 < D-k-1 := by
    have hh : k ≤ k^2 := by nlinarith [Nat.le_mul_self k]
    have h : (k:ℚ) ≤ (k:ℚ)^2 := by exact_mod_cast hh
    linarith
  have ht := taylorTwo (by positivity : 0 ≤ 1/D)
    (by rw [div_le_iff₀ hd0];linarith) k
  have h1 : 0 < 2*D-1 := by linarith
  have h2 : 0 < 2*E-1 := by linarith
  constructor
  · have ha := (mul_le_mul_of_nonneg_left ht.1
      (show 0 ≤ D*E*(D-1/2) by
        have : 0 < D-1/2 := by linarith
        positivity)).trans_lt hlo
    have hb : D*E*(D-1/2)*(1-((k:ℚ)+1)*(1/D)) =
        (2*D-1)*E*(D-k-1)/2 := by field_simp; ring
    rw [hb] at ha
    apply lt_of_mul_lt_mul_left _ (mul_pos h1 h2).le
    nlinarith only [ha,mul_pos h1 hdk]
  · have ha := hhi.trans (mul_le_mul_of_nonneg_left ht.2
      (show 0 ≤ D^2*E by positivity))
    have hb : D^2*E*(1-((k:ℚ)+1)*(1/D)+((k:ℚ)+1)*k*(1/D)^2/2) =
        E*(D^2-((k:ℚ)+1)*D+((k:ℚ)+1)*k/2) := by field_simp
    rw [hb] at ha
    have hh : (2*D-1)*(D-k) ≤ 2*E := by
      nlinarith only [hE,mul_nonneg h1.le (Nat.cast_nonneg (α:=ℚ) k),hd0]
    apply lt_of_mul_lt_mul_left _ (mul_pos h1 h2).le
    nlinarith only [ha,hh,mul_lt_mul_of_pos_left hD he0]

theorem ratioPos (n : ℕ) : 0 ≤ (∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))) := by
  apply Finset.prod_nonneg
  intro p hp
  have h : (1:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  exact sub_nonneg.mpr (by rw [div_le_iff₀ (by linarith),one_mul]; exact h.le)

theorem ratioEuler {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (σ 1 (n^k) : ℚ)*(∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))) ≤ (n:ℚ)^k := by
  have hh := eulerUpper _ (pow_pos hn k)
  rw [Nat.primeFactors_pow _ hk.ne'] at hh
  have ht : (σ 1 (n^k) : ℚ) * (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ)) ≤
      (n:ℚ)^k * (∏ p ∈ n.primeFactors, (p:ℚ)) := by
    have hhh := (Nat.cast_le (α := ℚ)).mpr hh
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using hhh
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hrat : (∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))) =
      (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ)) / (∏ p ∈ n.primeFactors, (p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [Nat.cast_sub hh.le,Nat.cast_one]
    field_simp
  rw [hrat, ← mul_div_assoc, div_le_iff₀ hpos]
  exact ht

theorem primeGap {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
    σ 1 (p^k) < (p+1)^k := by
  rw [sigma_one_apply_prime_pow hp]
  induction k, hk using Nat.le_induction with
  | base =>
    have := hp.pos
    simp [Finset.sum_range_succ]
    nlinarith
  | succ k _ ih =>
    rw [Finset.sum_range_succ, pow_succ, pow_succ, mul_add, mul_one]
    have h : p^k*p ≤ (p+1)^k*p := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (Nat.le_succ p) k)
    omega

theorem geometricEq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (σ 1 (p^k) : ℚ) * ((p:ℚ)-1) + 1 = (p:ℚ)^(k+1) := by
  have hh := geom_sum_mul_add (p-1) (k+1)
  rw [Nat.sub_add_cancel hp.one_lt.le,← sigma_one_apply_prime_pow hp] at hh
  have hq := congrArg (fun x : ℕ => (x:ℚ)) hh
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_pow,Nat.cast_one] using hq

theorem singleStep {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    (1:ℚ)-1/(p:ℚ)^k < (1-1/(p:ℚ)^(k+1)) * (1-1/((p:ℚ)+1)^k) := by
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℚ) < p := by linarith
  have hs : (σ 1 (p^k) : ℚ) < ((p:ℚ)+1)^k := by exact_mod_cast primeGap hp k hk
  have hu := mul_lt_mul_of_pos_right hs (sub_pos.mpr hp1)
  have hgeo := geometricEq hp k
  rw [pow_succ] at hgeo ⊢
  field_simp
  linarith only [hu,hgeo]

theorem lossPos (k : ℕ) {p : ℕ} (hp : p.Prime) : 0 < (1-1/(p:ℚ)^(k+1)) := by
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have h : (1:ℚ) < (p:ℚ)^(k+1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero k)
  exact sub_pos.mpr (by rw [div_lt_iff₀ (by linarith),one_mul]; exact h)

theorem prodLower {k : ℕ} (hk : 2 ≤ k) (s : Finset ℕ) (b : ℕ) (hb : 0 < b)
    (hs : ∀ p ∈ s, p.Prime ∧ b ≤ p) :
    (1:ℚ)-1/(b:ℚ)^k < ∏ p ∈ s, (1-1/(p:ℚ)^(k+1)) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · let p := s.min' ne
      have hp : p ∈ s := s.min'_mem ne
      obtain ⟨hpr,hpb⟩ := hs p hp
      have ht : ∀ q ∈ s.erase p, q.Prime ∧ p+1 ≤ q := by
        intro q hq
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
        exact ⟨(hs q hm).1,lt_of_le_of_ne (s.min'_le q hm) (Ne.symm hne)⟩
      have hh := ih _ (Finset.erase_ssubset hp) _ (Nat.succ_pos p) ht
      rw [Nat.cast_succ] at hh
      rw [← Finset.mul_prod_erase _ _ hp]
      calc
        _ ≤ 1-1/(p:ℚ)^k := by
          apply sub_le_sub_left
          exact one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpb) k)
        _ < _ := (singleStep hpr hk).trans (mul_lt_mul_of_pos_left hh (lossPos _ hpr))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.prod_empty]
      exact sub_lt_self _ (by positivity)

theorem sharpLower (k n : ℕ) (hn : 0 < n) :
    (n:ℚ)^k * (∏ p ∈ n.primeFactors, (1-1/(p:ℚ)^(k+1))) ≤ (σ 1 (n^k):ℚ)*(∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    by_cases he : e = 0
    · simp [he]
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [Nat.primeFactors_prime_pow he hp,Finset.prod_singleton,Finset.prod_singleton,
      Nat.cast_pow,← pow_mul,← pow_mul]
    have hg := geometricEq hp (e*k)
    rw [pow_succ] at hg
    have hle : (p:ℚ)^k ≤ (p:ℚ)^(e*k) :=
      pow_le_pow_right₀ hp1 (Nat.le_mul_of_pos_left _ (by omega))

    rw [pow_succ]
    field_simp
    nlinarith only [hle,congrArg (fun a : ℚ => a * (p:ℚ)^k) hg]
  | coprime a b ha hb hc ia ib =>
    have h := mul_le_mul (ia (by omega)) (ib (by omega))
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun q hq =>
        (lossPos _ (Nat.prime_of_mem_primeFactors hq)).le))
      (mul_nonneg (by positivity) (ratioPos _))
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      Finset.prod_union hc.disjoint_primeFactors, Nat.cast_mul,mul_pow,
      mul_pow a b,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _), Nat.cast_mul,
      Finset.prod_union hc.disjoint_primeFactors]
    calc
      _ = ((a:ℚ)^k * ∏ p ∈ a.primeFactors, (1-1/(p:ℚ)^(k+1))) *
          ((b:ℚ)^k * ∏ p ∈ b.primeFactors, (1-1/(p:ℚ)^(k+1))) := by ring
      _ ≤ _ := h.trans (le_of_eq (mul_mul_mul_comm _ _ _ _))

theorem integralRatio (n : ℕ) (hn : 0 < n) :
    ∃ F : ℕ, (F:ℚ) = (n:ℚ)*(∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    cases e with
    | zero => exact ⟨1, by simp⟩
    | succ e =>
      refine ⟨p^e*(p-1),?_⟩
      have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
      rw [ Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, Finset.prod_singleton,
        Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, Nat.cast_pow, Nat.cast_pow, pow_succ]
      field_simp
  | coprime a b ha hb hc ia ib =>
    obtain ⟨x,hx⟩ := ia (by omega)
    obtain ⟨y,hy⟩ := ib (by omega)
    refine ⟨x*y,?_⟩
    rw [Nat.cast_mul,hx,hy,Nat.cast_mul]

    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      Finset.prod_union hc.disjoint_primeFactors]
    ring

theorem oddEstimate {s k : ℕ} (hs : 0 < s) (ho : Odd s) (hk : 2 ≤ k) :
    ∃ F : ℕ, (s:ℚ)^(k+1)*(1-1/(3:ℚ)^k) < (σ 1 (s^k):ℚ)*F ∧
      (σ 1 (s^k):ℚ)*F ≤ (s:ℚ)^(k+1) := by
  have ht := prodLower hk s.primeFactors 3 (by decide) (by
    intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := by
      intro he
      rw [he] at hd
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    exact ⟨hp',by have := hp'.two_le;omega⟩)
  rw [Nat.cast_ofNat] at ht
  obtain ⟨F,hF⟩ := integralRatio s hs
  refine ⟨F,?_⟩
  rw [hF,pow_succ]
  have hpos : 0 < (s:ℚ) := by exact_mod_cast hs
  have hh := (mul_lt_mul_of_pos_left ht (pow_pos hpos k)).trans_le (sharpLower k s hs)
  constructor
  · simpa only [mul_left_comm,mul_comm,mul_assoc] using mul_lt_mul_of_pos_right hh hpos
  · simpa only [mul_left_comm,mul_comm,mul_assoc] using
      mul_le_mul_of_nonneg_right (ratioEuler hs (by omega : 0 < k)) hpos.le

theorem largeCase {s j k : ℕ} (hj : k = j+1) (hk : 5 ≤ k) (hs : s = 2^k-1)
    (he : σ 1 (s^k) = (2*2^k-1)*(2*(2^k)^j-1)) : False := by
  have hD := powerSquare hk
  have hs0 : 0 < s := by omega
  have ho : Odd s := by
    rw [Nat.odd_iff,hs]
    have hh : Even ((2:ℕ)^k) := even_two.pow_of_ne_zero (by omega)
    rw [Nat.even_iff] at hh
    omega
  obtain ⟨F,hl,hu⟩ := oddEstimate hs0 ho (by omega : 2 ≤ k)
  let D := (2:ℚ)^k
  have hd : (k:ℚ)^2+1 < D := by unfold D; exact_mod_cast hD
  have hd1 : 1 < D := by nlinarith [sq_nonneg (k:ℚ)]
  have hd0 : 0 < D := by linarith
  have hE : D^2 ≤ D^j := pow_le_pow_right₀ hd1.le (by omega)
  have hsp : (s:ℚ)^(k+1) = D^2*D^j*(1-1/D)^(k+1) := by
    have hss : (s:ℚ) = D*(1-1/D) := by
      rw [hs,Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^k),Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
      change D-1 = _
      field_simp
    rw [hss, mul_pow, ← pow_add, show 2+j = k+1 by omega]
  have hse : (σ 1 (s^k):ℚ) = (2*D-1)*(2*D^j-1) := by
    rw [he, Nat.cast_mul, Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)*2^k)),
      Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)*(2^k)^j))]
    simp only [D,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hse] at hl hu
  rw [hsp] at hu
  have ht : 2*D < (3:ℚ)^k := by
    unfold D
    exact_mod_cast powerThree (by omega : 2 ≤ k)
  have hlo := mul_lt_mul_of_pos_left
    (show 1-1/(2*D) < 1-1/(3:ℚ)^k from sub_lt_sub_left
      (one_div_lt_one_div_of_lt (by positivity) ht) _)
    (show 0 < (s:ℚ)^(k+1) by positivity)
  rw [hsp] at hlo
  rw [hsp] at hl
  have hlow : D*D^j*(D-1/2)*(1-1/D)^(k+1) <
      (2*D-1)*(2*D^j-1)*(F:ℚ) := by
    apply lt_of_eq_of_lt _ (hlo.trans hl)
    field_simp
  obtain ⟨ha,hb⟩ := exactInterval hd hE hlow hu
  have hm : (2:ℕ)^k < 4*F+k+1 := by
    have h : D < 4*(F:ℚ)+k+1 := by linarith
    unfold D at h
    exact_mod_cast h
  have hn : 4*F+k < (2:ℕ)^k := by
    have h : 4*(F:ℚ)+k < D := by linarith
    unfold D at h
    exact_mod_cast h
  omega

theorem splitFour {u v : ℕ} (hc : u.Coprime v) :
    σ 1 ((u*v)^4) = σ 1 (u^4) * σ 1 (v^4) := by
  rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow 4 4)]

theorem noTwoPower {n : ℕ} (j : ℕ) (hn : n = 2^j)
    (he : σ 1 (σ 1 n ^ σ 0 n) =
      (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) : False := by
  rw [prod_divisors_sq,hn,sigma_zero_apply_prime_pow Nat.prime_two,sigma_two_pow,
    ← pow_mul 2 j (j+1),sigma_two_pow, Nat.mul_comm j (j+1),pow_succ 2 (j+1),
    pow_succ 2 ((j+1)*j), pow_mul 2 (j+1) j, mul_comm _ 2,mul_comm ((2^(j+1))^j) 2] at he
  by_cases hk : 5 ≤ j+1
  · exact largeCase rfl hk rfl he
  have hj : j ≤ 3 := by omega
  interval_cases j
  · norm_num at he
  · change σ 1 (3^2) = _ at he
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at he
    norm_num [Finset.sum_range_succ] at he
  · change σ 1 (7^3) = _ at he
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)] at he
    norm_num [Finset.sum_range_succ] at he
  · change σ 1 ((3*5)^4) = _ at he
    have h3 : σ 1 (3^4) = 121 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
      norm_num [Finset.sum_range_succ]
    have h5 : σ 1 (5^4) = 781 := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      norm_num [Finset.sum_range_succ]
    have hm := (splitFour (by decide : Nat.Coprime 3 5)).trans (congrArg₂ (· * ·) h3 h5)
    have hg := hm.symm.trans he
    norm_num at hg

/- The count of divisors of the left input is coprime to twice the
   original divisor count. This forbids a family of Mersenne factors.
   For counts divisible by five we also compare squared geometric sums
   modulo five. A calculation modulo 25 strips each factor of five. -/
theorem coprimeCountPower {s k : ℕ} (hs : 0 < s) :
    (σ 0 (s^k)).Coprime k := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    rw [← pow_mul,sigma_zero_apply_prime_pow hp]
    have ht : (a*k+1).gcd k ∣ a*k :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hg : (a*k+1).gcd k ∣ 1 :=
      (Nat.dvd_add_right ht).mp (Nat.gcd_dvd_left _ _)
    exact Nat.eq_one_of_dvd_one hg
  | coprime a b ha hb hc ia ib =>
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow k k)]
    exact (ia (by omega)).mul_left (ib (by omega))

theorem imageTau {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    (σ 0 (σ 1 n ^ σ 0 n)).Coprime (2*σ 0 n) := by
  have hs := sigma_pos 1 n hn.ne'
  have hodd : Odd (σ 0 (σ 1 n ^ σ 0 n)) := by
    rcases Nat.even_or_odd (σ 0 n) with h|h
    · obtain ⟨b,hb⟩ := h
      rw [hb,← mul_two, pow_mul]
      exact (oddSigmaSquare (pow_ne_zero _ hs.ne')).1
    rw [prod_divisors_sq] at he
    obtain ⟨t,ht⟩ := (squareBase hn (squareOfOddTau h) he).1
    have hne : t ≠ 0 := by intro hh; rw [ht,hh] at hs; simp at hs
    rw [ht,← pow_two,pow_right_comm]
    exact (oddSigmaSquare (pow_ne_zero _ hne)).1
  apply Nat.Coprime.mul_right _ (coprimeCountPower hs)
  apply Nat.Coprime.symm
  rwa [Nat.prime_two.coprime_iff_not_dvd,← even_iff_two_dvd,Nat.not_even_iff_odd]

theorem forbidPrime {n q e : ℕ} (hn : 0 < n) (hq : q.Prime)
    (ht : q*(q-1) ∣ (2*σ 0 n)^e)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    ¬ q ∣ 2^(σ 0 n+1)-1 := by
  have hh := ((imageTau hn he).pow_right e).of_dvd_right ht
  have hpos := pow_pos (sigma_pos 1 n hn.ne') (σ 0 n)
  intro hd
  exact avoidSigma hq hpos hh (by rw [he];exact dvd_mul_of_dvd_left hd _)

theorem fiveTest {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
    (h5 : 5 ∣ σ 0 n) :
    ¬4 ∣ σ 0 n+1 := by
  intro hd
  have h20 : 5*(5-1) ∣ (2*σ 0 n)^2 := by
    rw [mul_pow]
    rw [mul_comm (5:ℕ) (5-1)]
    exact Nat.mul_dvd_mul (dvd_refl (2^2)) (h5.trans (dvd_pow_self _ (by decide : 2≠0)))
  apply forbidPrime hn (by decide : Nat.Prime 5) h20 he
  obtain ⟨r,hr⟩ := hd
  rw [hr,pow_mul]
  have hp : (2^4)^r % 5 = 1 := by rw [Nat.pow_mod];norm_num
  omega

theorem squareFive {x k : ℕ} (hx : ¬5 ∣ x) (hk : 5 ∣ k) (ho : Odd k) :
    (σ 1 ((x^2)^k) : ZMod 5)^2 = (x:ZMod 5)^2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction x using Nat.recOnPrimeCoprime with
  | zero => simp at hx
  | prime_pow p a hp =>
    rw [← pow_mul p a 2,Nat.cast_pow,← pow_mul (p:ZMod 5) a 2]
    by_cases ha : a=0
    · simp [ha]
    have hz : (p:ZMod 5) ≠ 0 := by
      intro h
      exact hx (((ZMod.natCast_eq_zero_iff p 5).mp h).trans (dvd_pow_self p ha))
    have h4 : (p:ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one hz
    have he : (p:ZMod 5)^(a*2*k) = (p:ZMod 5)^(a*2) := by
      obtain ⟨b,hb⟩ := ho
      rw [hb,show a*2*(2*b+1) = 4*(a*b) + a*2 by ring,pow_add,pow_mul,h4,one_pow,one_mul]
    by_cases h1 : (p:ZMod 5)=1
    · rw [rowOne (e:=a*2) hp hk (by simp [h1]),h1,one_pow,one_pow]
    rw [← pow_mul,sigma_one_apply_prime_pow hp,Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    apply mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr h1))
    rw [← mul_pow,geom_sum_mul,pow_succ (p:ZMod 5) (a*2*k),he]
    have hprod : ((p:ZMod 5)^(a*2)-1)*((p:ZMod 5)^(a*2)*(p:ZMod 5)^2-1) = 0 := by
      rw [← pow_add]
      rcases Nat.even_or_odd a with ⟨b,hb⟩|⟨b,hb⟩
      · rw [hb,show (b+b)*2=4*b by omega,pow_mul (p:ZMod 5) 4,h4,one_pow,sub_self,zero_mul]
      rw [hb,show (2*b+1)*2+2=4*(b+1) by omega,pow_mul (p:ZMod 5) 4,h4,one_pow,sub_self,mul_zero]
    calc
      _ = (p:ZMod 5)^(a*2)*((p:ZMod 5)-1)^2 +
          ((p:ZMod 5)^(a*2)-1)*((p:ZMod 5)^(a*2)*(p:ZMod 5)^2-1) := by ring
      _ = _ := by rw [hprod,add_zero]
  | coprime a b _ _ hc ia ib =>
    rw [mul_pow,mul_pow,isMultiplicative_sigma.map_mul_of_coprime ((hc.pow _ _).pow _ _),
      Nat.cast_mul,mul_pow,ia (fun h => hx (dvd_mul_of_dvd_left h _)),
      ib (fun h => hx (dvd_mul_of_dvd_right h _)),Nat.cast_mul,mul_pow]

theorem liftRow (b : ZMod 25) (t : ℕ) :
    (∑ i ∈ Finset.range t, (1+5*b)^i) =
       (t:ZMod 25)*(1+15*b*((t:ZMod 25)-1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,ih,pow_zero,Nat.cast_succ]
    calc
      _ = ((t:ZMod 25)+1)*(1+15*b*(((t:ZMod 25)+1)-1)) +
        25*(3*t*b^2*((t:ZMod 25)-1)-b*t) := by ring
      _ = _ := by rw [show (25:ZMod 25) = 0 by decide,zero_mul,add_zero]

theorem unitLift {x : ℕ} (h : (x:ZMod 5) = 1) : ∃ b : ZMod 25, (x:ZMod 25) = 1+5*b := by
  have hx := congrArg ZMod.val h
  rw [ZMod.val_natCast,show (1:ZMod 5).val = 1 by decide] at hx
  refine ⟨((x/5:ℕ):ZMod 25),?_⟩
  have h' : x = 1+5*(x/5) := by rw [← hx,Nat.mod_add_div]
  exact (congrArg (fun z : ℕ => (z:ZMod 25)) h').trans (by simp)

theorem splitFive {p : ℕ} (hp : (p:ZMod 5) = 1) :
    ∃ y : ℕ, (∑ i ∈ Finset.range 5, p^i) = 5*y ∧ (y:ZMod 5) = 1 := by
  obtain ⟨b,hb⟩ := unitLift hp
  have he : ((∑ i ∈ Finset.range 5, p^i : ℕ):ZMod 25) = 5 := by
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_pow,hb]
    rw [liftRow,Nat.cast_ofNat]
    calc
      _ = 5+25*(12*b) := by ring
      _ = 5 := by rw [show (25:ZMod 25) = 0 by decide,zero_mul,add_zero]
  have h := congrArg ZMod.val he
  rw [ZMod.val_natCast,show (5:ZMod 25).val = 5 by decide] at h
  let z := ∑ i ∈ Finset.range 5, p^i
  change z % 25 = 5 at h
  refine ⟨1+5*(z/25),?_,?_⟩
  · change z = _
    omega
  simp [show (5:ZMod 5) = 0 by decide]

theorem stripRow {p t : ℕ} (hp : (p:ZMod 5)=1) (ht : 0 < t) :
    ∃ b d y : ℕ, d ∣ t ∧ ¬5 ∣ d ∧
      (∑ i ∈ Finset.range t, p^i) = 5^b*y ∧ (y:ZMod 5) = d := by
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases h : 5 ∣ t
    · obtain ⟨j,hj⟩ := h
      have hz : ((p^5:ℕ):ZMod 5)=1 := by rw [Nat.cast_pow,hp,one_pow]
      obtain ⟨b,d,y,hd,h5,hy,hc⟩ := ih j (by omega) hz (by omega)
      obtain ⟨z,he,hm⟩ := splitFive hp
      refine ⟨b+1,d,y*z,hd.trans (by rw [hj];exact dvd_mul_left _ _),h5,?_,?_⟩
      · rw [hj,blockSum,he,hy,pow_succ];ring
      rw [Nat.cast_mul,hc,hm,mul_one]
    refine ⟨0,t,_,dvd_refl _,h,by rw [pow_zero,one_mul],?_⟩
    rw [Nat.cast_sum]
    simp [hp]

theorem stripFourth {n : ℕ} (hn : 0 < n) :
    ∃ b d y : ℕ, d ∣ σ 0 (n^4) ∧ ¬5 ∣ d ∧
      σ 1 (n^4) = 5^b*y ∧ (y:ZMod 5) = d := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    rw [← pow_mul,sigma_zero_apply_prime_pow hp,sigma_one_apply_prime_pow hp]
    by_cases h : (p:ZMod 5)=1
    · exact stripRow h (by omega)
    refine ⟨0,1,_,one_dvd _,by decide,by rw [pow_zero,one_mul],?_⟩
    rw [Nat.cast_sum,Nat.cast_one]
    simp_rw [Nat.cast_pow]
    apply mul_right_cancel₀ (sub_ne_zero.mpr h)
    rw [geom_sum_mul,one_mul]
    by_cases h0 : (p:ZMod 5)=0
    · simp [h0]
    have h4 : (p:ZMod 5)^4 = 1 := ZMod.pow_card_sub_one_eq_one h0
    rw [pow_succ,mul_comm e 4,pow_mul,h4,one_pow,one_mul]
  | coprime a b ha hb hc ia ib =>
    obtain ⟨e,d,y,hd,h5,hy,hm⟩ := ia (by omega)
    obtain ⟨f,c,z,hc',h5',hz,hz'⟩ := ib (by omega)
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _)]
    refine ⟨e+f,d*c,y*z,Nat.mul_dvd_mul hd hc',?_,?_,?_⟩
    · intro h
      exact ((by decide : Nat.Prime 5).dvd_mul.mp h).elim h5 h5'
    · rw [hy,hz,pow_add];ring
    rw [Nat.cast_mul,hm,hz',Nat.cast_mul]

theorem stripSquareFive {s b y k : ℕ} (hs : 0 < s) (hsq : IsSquare s)
    (he : s=5^b*y) (hy : ¬5 ∣ y) (hk : 5 ∣ k) (ho : Odd k) :
    (σ 1 (s^k) : ZMod 5)^2 = y := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hy).pow_left b
  have ht : Odd (σ 0 s) := by
    obtain ⟨x,hx⟩ := hsq
    rw [hx,← pow_two]
    exact (oddSigmaSquare (show x ≠ 0 by intro h;rw [hx,h,zero_mul] at hs;omega)).1
  rw [he,isMultiplicative_sigma.map_mul_of_coprime hc,Nat.odd_mul] at ht
  have h1 : (σ 1 ((5^b)^k) : ZMod 5) = 1 :=
    rowOne (by decide : Nat.Prime 5) hk (by simp [show (5:ZMod 5)=0 by decide])
  rw [he,mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),Nat.cast_mul,h1,one_mul]
  obtain ⟨x,hx⟩ := squareOfOddTau ht.2
  rw [← pow_two] at hx
  rw [hx,Nat.cast_pow]
  rw [hx] at hy
  exact squareFive (fun h => hy (h.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))) hk ho

theorem fourthFive {n : ℕ} (hn : 0 < n) (hk : 5 ∣ σ 0 n)
    (hf : ∃ x : ℕ, n=x^4)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    ∃ d : ℕ, d ∣ σ 0 n ∧ d % 5 = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := hf
  have hx0 : 0 < x := by by_contra! h;rw [hx,show x=0 by omega] at hn;norm_num at hn
  have h4 : σ 0 n % 4 = 1 := by
    rw [hx]
    clear he hn hk hx
    induction x using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e hp => rw [← pow_mul,sigma_zero_apply_prime_pow hp];omega
    | coprime a b ha hb hc ia ib =>
      rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
        Nat.mul_mod,ia (by omega),ib (by omega)]
  have ho : Odd (σ 0 n) := by rw [Nat.odd_iff];omega
  rw [prod_divisors_sq] at he
  have hs := (squareBase hn (squareOfOddTau ho) he).1
  obtain ⟨b,d,y,hd,h5,hsy,hy⟩ := stripFourth hx0
  rw [← hx] at hd hsy
  have hy5 : ¬5 ∣ y := by
    rw [← ZMod.natCast_eq_zero_iff,hy,ZMod.natCast_eq_zero_iff]
    exact h5
  have hu := zeroPeriod (t:=4) hx0 (by norm_num) hk
  rw [← hx] at hu
  have hL := stripSquareFive (sigma_pos _ _ hn.ne') hs hsy hy5 hk ho
  rw [hy] at hL
  have hpos : 1 ≤ (2:ℕ) ^ (σ 0 n+1) := Nat.succ_le_iff.mpr (by positivity)
  have hM : (2:ZMod 5)^(σ 0 n+1) = 4 := by
    rw [show σ 0 n + 1 = 4*(σ 0 n /4) + 2 by omega,pow_add,pow_mul,
      show (2:ZMod 5)^4 = 1 by decide,one_pow,one_mul]
    decide
  rw [he,Nat.cast_mul,hu,mul_one,Nat.cast_sub hpos,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hM] at hL
  have hval := congrArg ZMod.val hL.symm
  rw [ZMod.val_natCast] at hval
  exact ⟨d,hd,hval.trans (by decide)⟩

theorem fourthOfCount {n : ℕ} (ht : ∀ d : ℕ, d ∣ σ 0 n → d % 4 = 1) :
    ∃ x : ℕ, n=x^4 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0,by decide⟩
  | prime_pow p a hp =>
    rw [sigma_zero_apply_prime_pow hp] at ht
    have h := ht _ (dvd_refl _)
    exact ⟨p^(a/4),by rw [← pow_mul,show a/4*4=a by omega]⟩
  | coprime a b _ _ hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at ht
    obtain ⟨x,hx⟩ := ia (fun d hd => ht d (dvd_mul_of_dvd_left hd _))
    obtain ⟨y,hy⟩ := ib (fun d hd => ht d (dvd_mul_of_dvd_right hd _))
    exact ⟨x*y,by rw [mul_pow,hx,hy]⟩

theorem no65 {n : ℕ} (hn : 0 < n) (hk : σ 0 n = 65)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    False := by
  have ht : ∀ d : ℕ, d ∣ σ 0 n → d % 4 = 1 ∧ d % 5 ≠ 4 := by
    intro d hd
    rw [hk] at hd
    have h := Nat.le_of_dvd (by decide) hd
    interval_cases d <;> omega
  obtain ⟨d,hd,hm⟩ := fourthFive hn (by omega) (fourthOfCount (fun d hd => (ht d hd).1)) he
  exact (ht d hd).2 hm

theorem smallCounts (k : ℕ) (h : k < 77) :
    k = 1 ∨ 2 ∣ k ∨ 3 ∣ k ∨ (5 ∣ k ∧ 4 ∣ k+1) ∨ k.Prime ∨ k = 25 ∨ k = 49 ∨ k = 65 := by
  interval_cases k <;> decide

theorem squareMinimum {n : ℕ} (hn : 0 < n) (hs : IsSquare n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    77 ≤ σ 0 n := by
  have ho : Odd (σ 0 n) := by
    obtain ⟨x,rfl⟩ := hs
    rw [← pow_two]
    exact (oddSigmaSquare (show x ≠ 0 by intro h;simp [h] at hn)).1
  by_contra! h
  rcases smallCounts _ h with h1|h2|h3|h5|hp|h25|h49|h65
  · have hn1 := (sigma_eq_one_iff _ _).mp h1
    rw [prod_divisors_sq,hn1] at he
    norm_num at he
  · exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2)
  · have h6 : 3*(3-1) ∣ (2*σ 0 n)^1 := by rw [pow_one];omega
    apply forbidPrime hn (by decide : Nat.Prime 3) h6 he
    obtain ⟨v,hv⟩ := ho
    have hh : 2^(σ 0 n+1) % 3 = 1 := by
      rw [hv,show 2*v+1+1 = 2*(v+1) by omega,pow_mul,Nat.pow_mod]
      norm_num
    omega
  · exact fiveTest hn he h5.1 h5.2
  · exact noOddPrimePower hn hp ho (by decide : 0 < 1) (by rw [pow_one]) he
  · exact noOddPrimePower hn (q:=5) (r:=2) (by decide) (by decide) (by decide) h25 he
  · exact noOddPrimePower hn (q:=7) (r:=2) (by decide) (by decide) (by decide) h49 he

  · exact no65 hn h65 he

theorem evenNonsquare {e : ℕ} (he : 0 < e) : ¬IsSquare (σ 1 (2^e)) := by
  have hg := geom_sum_mul_add (1:ℕ) (e+1)
  simp only [Nat.reduceAdd,mul_one] at hg
  rw [← sigma_one_apply_prime_pow Nat.prime_two] at hg
  have h4 : 4 ∣ (2:ℕ)^(e+1) := pow_dvd_pow 2 (show 2 ≤ e+1 by omega)
  rintro ⟨y,hy⟩
  rw [hy] at hg
  have hm : y*y % 4 = 0 ∨ y*y % 4 = 1 := by
    rw [Nat.mul_mod]
    have ht : y % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases y % 4 <;> decide
  omega

theorem mersenneObstruction {u a q : ℕ} (hu : 0 < u)
    (hs : IsSquare ((2^(a+1)-1) * σ 1 u)) (hq : q.Prime)
    (hd : q ∣ 2^(a+1)-1) (h2 : ¬q^2 ∣ 2^(a+1)-1) :
    ¬ (σ 0 u).Coprime (q*(q-1)) := by
  obtain ⟨x,hx⟩ := hs
  have hqx : q ∣ x := by
    have h := dvd_mul_of_dvd_left hd (σ 1 u)
    rw [hx] at h
    exact (hq.dvd_mul.mp h).elim id id
  obtain ⟨y,hy⟩ := hd
  have ht := Nat.mul_dvd_mul hqx hqx
  rw [← hx,hy,mul_assoc] at ht
  have h' := Nat.dvd_of_mul_dvd_mul_left hq.pos ht
  intro hc
  rcases hq.dvd_mul.mp h' with h|h
  · exact h2 (by rw [hy,pow_two];exact Nat.mul_dvd_mul (dvd_refl _) h)
  exact avoidSigma hq hu hc h

theorem odd77 {n : ℕ} (hn : 0 < n) (hk : σ 0 n = 77)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    Odd n := by
  have hs := squareOfOddTau (show Odd (σ 0 n) by rw [hk];decide)
  rw [prod_divisors_sq] at he
  have hh := (squareBase hn hs he).1
  obtain ⟨a,u,hu,hx⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases ha : a = 0
  · simpa [hx,ha] using hu
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h] at hu;simp at hu)
  have hc : (2^a).Coprime u := (Nat.coprime_two_left.mpr hu).pow_left _
  rw [hx,isMultiplicative_sigma.map_mul_of_coprime hc] at hk hh
  rw [sigma_zero_apply_prime_pow Nat.prime_two] at hk
  have hu1 : 1 < σ 0 u := by
    have hpos := sigma_pos 0 u hu0.ne'
    by_contra! h
    rw [(sigma_eq_one_iff _ _).mp (show σ 0 u=1 by omega)] at hh
    exact evenNonsquare (Nat.pos_of_ne_zero ha) (by simpa using hh)
  have hpair : (a=6 ∧ σ 0 u=11) ∨ (a=10 ∧ σ 0 u=7) := by
    have hl := Nat.mul_le_mul_left (a+1) (show 2 ≤ σ 0 u from hu1)
    have hbound : a ≤ 37 := by omega
    interval_cases a <;> omega
  rw [sigma_two_pow] at hh
  rcases hpair with ⟨rfl,ht⟩|⟨rfl,ht⟩
  · exact (mersenneObstruction hu0 hh (by decide : Nat.Prime 127) (by decide)
      (by decide) (by rw [ht];decide)).elim
  exact (mersenneObstruction hu0 hh (by decide : Nat.Prime 23) (by decide)
    (by decide) (by rw [ht];decide)).elim

theorem evenMinimum {n : ℕ} (hn : 0 < n) (hs : IsSquare n) (hev : Even n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    91 ≤ σ 0 n := by
  have h77 := squareMinimum hn hs he
  have ho : Odd (σ 0 n) := by
    obtain ⟨x,rfl⟩ := hs
    rw [← pow_two]
    exact (oddSigmaSquare (show x ≠ 0 by intro h;simp [h] at hn)).1
  by_contra! h
  have hcases : σ 0 n = 77 ∨ σ 0 n = 85 ∨ (σ 0 n).Prime ∨ 3 ∣ σ 0 n ∨ 2 ∣ σ 0 n := by
    interval_cases σ 0 n <;> decide
  rcases hcases with h|h|hp|h3|h2
  · exact Nat.not_even_iff_odd.mpr (odd77 hn h he) hev
  · have ht : ∀ d : ℕ, d ∣ σ 0 n → d % 4 = 1 ∧ d % 5 ≠ 4 := by
      intro d hd
      rw [h] at hd
      have h' := Nat.le_of_dvd (by decide) hd
      interval_cases d <;> omega
    obtain ⟨d,hd,hm⟩ := fourthFive hn (by omega) (fourthOfCount (fun d hd => (ht d hd).1)) he
    exact (ht d hd).2 hm
  · exact noOddPrimePower hn hp ho (by decide : 0 < 1) (by rw [pow_one]) he
  · have h6 : 3*(3-1) ∣ (2*σ 0 n)^1 := by rw [pow_one];omega
    apply forbidPrime hn (by decide : Nat.Prime 3) h6 he
    obtain ⟨v,hv⟩ := ho
    have hh : 2^(σ 0 n+1) % 3 = 1 := by
      rw [hv,show 2*v+1+1 = 2*(v+1) by omega,pow_mul,Nat.pow_mod]
      norm_num
    omega
  exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr h2)

theorem doubleRow (q b j : ℕ) :
    ∃ c : ℕ, 2*(∑ i ∈ Finset.range (j+1), (1+q*b)^i) =
      (j+1)*(2+j*q*b)+q^2*c := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(1+q*b)+(j+1)*j*b^2,?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,pow_zero,mul_add,← mul_assoc,hc]
    ring


theorem awayRow {p q k : ℕ} [Fact q.Prime] (hp : p.Prime)
    (hd : ¬q ∣ p) (hne : (p:ZMod q) ≠ 1) (hk : q*(q-1) ∣ k) :
    (σ 1 (p^k):ZMod (q^2)) = 1 := by
  have hpz : (p:ZMod q) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff p q).mp h)
  have hq : q ∣ ∑ i ∈ Finset.range (q-1), p^i := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum_mul,ZMod.pow_card_sub_one_eq_one hpz,sub_self,zero_mul]
  have hq2 : q^2 ∣ ∑ i ∈ Finset.range k, p^i := by
    apply dvd_trans _ (geomDvd p _ _ hk)
    rw [mul_comm,blockSum,pow_two q]
    exact Nat.mul_dvd_mul (shortBlock hd) hq
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hq2
  rw [sigma_one_apply_prime_pow hp,Finset.sum_range_succ',pow_zero]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul,Nat.cast_add,Nat.cast_mul,h,zero_mul,Nat.cast_one,zero_add]

theorem nearRow {p q k : ℕ} [Fact q.Prime] (hp : p.Prime)
    (ho : Odd q) (h : (p:ZMod q)=1) (hk : q ∣ k) :
    (σ 1 (p^k):ZMod (q^2)) = 1+k := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_one] at hv
  have hpb : p=1+q*(p/q) := by rw [← hv,Nat.mod_add_div]
  obtain ⟨c,hc⟩ := doubleRow q (p/q) k
  rw [← hpb,← sigma_one_apply_prime_pow hp] at hc
  have hd : q^2 ∣ (k+1)*(k*q*(p/q))+q^2*c :=
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (by rw [pow_two];exact Nat.mul_dvd_mul hk (dvd_refl q)) _) _) (dvd_mul_right _ _)
  have hcong : 2*σ 1 (p^k) ≡ 2*(1+k) [MOD q^2] := by
    rw [hc,show (k+1)*(2+k*q*(p/q))+q^2*c =
        2*(1+k)+((k+1)*(k*q*(p/q))+q^2*c) by ring]
    exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hd) |>.trans (by rw [add_zero])
  have hco : (2:ℕ).Coprime (q^2) := (Nat.coprime_two_left.mpr ho).pow_right _
  have h' : σ 1 (p^k) ≡ 1+k [MOD q^2] := Nat.ModEq.cancel_left_of_coprime hco.symm.gcd_eq_one hcong
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h'

theorem addMark {q x y : ℕ} :
    (1+(q:ZMod (q^2))*x)*(1+(q:ZMod (q^2))*y) = 1+(q:ZMod (q^2))*(↑(x+y:ℕ)) := by
  have hz : (q:ZMod (q^2))^2 = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  rw [Nat.cast_add]
  calc
    _ = 1+(q:ZMod (q^2))*(x+y)+(q:ZMod (q^2))^2*x*y := by ring
    _ = _ := by rw [hz];ring

theorem weightedMark {q k m n : ℕ} [hq : Fact q.Prime] (ho : Odd q)
    (hk : k=q*m) (hm : q-1 ∣ m) (hk0 : 0 < k) (hn : 0 < n)
    (U : Finset ℕ) (hU : n.primeFactors ⊆ U) :
    (σ 1 (n^k):ZMod (q^2)) = 1+(q:ZMod (q^2))*
      (↑((if q ∣ n then 1 else 0) + m*(∑ p ∈ U, if (p:ZMod q)=1 then n.factorization p else 0) : ℕ)) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a = 0
    · simp [ha,hq.out.not_dvd_one]
    have hpU := hU (Nat.mem_primeFactors.mpr ⟨hp,dvd_pow_self _ ha,pow_ne_zero _ hp.ne_zero⟩)
    rw [Finset.sum_eq_single_of_mem p hpU]
    · rw [← pow_mul,Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,
        Finsupp.single_eq_same,smul_eq_mul,mul_one]
      by_cases hd : q ∣ p
      · have he := (Nat.prime_dvd_prime_iff_eq hq.out hp).mp hd
        subst p
        rw [if_pos (dvd_pow_self q ha),primeOn hq.out (Nat.succ_le_of_lt (by positivity))]
        simp
      rw [if_neg (show ¬q ∣ p^a from fun h => hd (hq.out.dvd_of_dvd_pow h))]
      by_cases hp1 : (p:ZMod q)=1
      · rw [if_pos hp1,nearRow hp ho hp1 (dvd_mul_of_dvd_right (by rw [hk];exact dvd_mul_right _ _) _)]
        rw [hk,zero_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
        ring
      rw [if_neg hp1,awayRow hp hd hp1 (dvd_mul_of_dvd_right (by
        rw [hk]
        exact Nat.mul_dvd_mul (dvd_refl _) hm) _)]
      simp
    intro r _ hr
    rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,
      Finsupp.single_eq_of_ne hr]
    simp
  | coprime a b ha hb hc ia ib =>
    have hU' := hU
    rw [Nat.primeFactors_mul (by omega) (by omega)] at hU'
    have hA : a.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_left hU'
    have hB : b.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_right hU'
    have hd : (if q ∣ a*b then 1 else 0 : ℕ) =
        (if q ∣ a then 1 else 0)+(if q ∣ b then 1 else 0) := by
      by_cases h : q ∣ a
      · have h' := hq.out.coprime_iff_not_dvd.mp (hc.of_dvd_left h)
        simp [hq.out.dvd_mul,h,h']
      simp [hq.out.dvd_mul,h]
    have hs : (∑ p ∈ U, if (p:ZMod q)=1 then (a*b).factorization p else 0) =
        (∑ p ∈ U, if (p:ZMod q)=1 then a.factorization p else 0)+
        (∑ p ∈ U, if (p:ZMod q)=1 then b.factorization p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro p _
      rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
      split <;> simp
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),Nat.cast_mul,
      ia (by omega) hA,ib (by omega) hB,addMark,hd,hs,mul_add m,add_add_add_comm]

theorem supportLift {n s q k : ℕ} (hq : q.Prime) (ho : Odd q)
    (hn : 0 < n) (hs : 0 < s) (hk0 : 0 < k) (hk : q*(q-1) ∣ k)
    (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k))
    (hd : ¬ (q ∣ s ↔ q ∣ n)) :
    ∃ p : ℕ, p.Prime ∧ q < p ∧ q ∣ p-1 ∧ n.factorization p ≠ s.factorization p := by
  let _ : Fact q.Prime := ⟨hq⟩
  have h2 : ¬ q ∣ 2 := by
    intro hd
    have h := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    rw [h,Nat.odd_iff] at ho
    contradiction
  have hM : σ 1 (2 ^ k) = 2^(k+1)-1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have h := geom_sum_mul_add (1 : ℕ) (k+1)
    simp only [Nat.reduceAdd,mul_one] at h
    omega
  rw [← hM] at he
  have htwo : (↑(2:ℕ):ZMod q) ≠ 1 := by
    intro h
    rw [Nat.cast_ofNat,← one_add_one_eq_two] at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero 1).symm))
  have hM' := awayRow Nat.prime_two h2 htwo hk
  obtain ⟨j,hj⟩ := hk
  let m := (q-1)*j
  have hkm : k=q*m := by rw [hj,mul_assoc]
  have hm : q-1 ∣ m := dvd_mul_right _ _
  let U := n.primeFactors ∪ s.primeFactors
  have hleft := weightedMark ho hkm hm hk0 hs U Finset.subset_union_right
  have hright := weightedMark ho hkm hm hk0 hn U Finset.subset_union_left
  have hh := congrArg (fun v : ℕ => (v:ZMod (q^2))) he
  change (σ 1 (s^k) : ZMod (q^2)) = ↑(σ 1 (2^k)*σ 1 (n^k)) at hh
  rw [Nat.cast_mul,hM',one_mul,hleft,hright] at hh
  have hne : (q:ZMod (q^2)) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro h
    have hle := Nat.le_of_dvd hq.pos h
    rw [pow_two] at hle
    exact (lt_of_eq_of_lt (mul_one q).symm (Nat.mul_lt_mul_of_pos_left hq.one_lt hq.pos)).not_ge hle
  by_contra! h
  have eqsum : (∑ p ∈ U, if (p:ZMod q)=1 then s.factorization p else 0) =
      (∑ p ∈ U, if (p:ZMod q)=1 then n.factorization p else 0) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hpr : p.Prime := (Finset.mem_union.mp hp).elim
      Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    split
    · next h1 =>
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast,ZMod.val_one] at hv
        have hdv : q ∣ p-1 :=
          ⟨p/q,by have h := Nat.mod_add_div p q;omega⟩
        have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hpr.one_lt) hdv
        exact (h p hpr (lt_of_le_of_lt hlt (Nat.sub_lt hpr.pos (by decide))) hdv).symm
    rfl
  rw [eqsum,Nat.cast_add,Nat.cast_add,mul_add,mul_add] at hh
  have eq := add_right_cancel (add_left_cancel hh)
  apply hd
  by_cases h1 : q ∣ s <;> by_cases h2 : q ∣ n <;> simp_all only
    [if_pos,if_neg,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one,iff_true,iff_false,
      not_false_eq_true,Ne.symm hne]

/-!
The comparison is inspired by Pascal Wallisch, Products of Geometric Sums
and Prime Exponents in Odd Primitive Nondeficient Numbers, arXiv 2612.17714,
Lemma 2.1 and Theorem 3.1. Here the tangent step uses the log inequality
on two finite probability distributions instead of differentiating.
-/
namespace WallischGap

set_option maxHeartbeats 3200000 in
theorem divisorGap {n : ℕ} (hn : 0 < n) :
    σ 1 n * 2^σ 0 n ≤ 2*n*(2^σ 0 n - 1) ∨
    ∃ x y : ℕ, x.Coprime y ∧ n=x*y ∧ 2*x ≤ σ 1 x ∧ σ 1 x < 2^σ 0 n := by
  let G (x e : ℕ) : ℕ := ∑ j ∈ Finset.range (e+1), x^j
  let J (x e : ℕ) : ℝ := ∑ j ∈ Finset.range (e+1), (j:ℝ)*(x:ℝ)^j
  let L (x : ℕ) : ℝ := Real.log (x:ℝ)
  let C (x e : ℕ) : ℝ := e * (G x e : ℝ) / J x e - 1

  have Gpos (x e : ℕ) : 0 < G x e := by
    unfold G
    apply Finset.sum_pos'
    · intros; omega
    · exact ⟨0,Finset.mem_range.mpr (by omega),by simp⟩

  have Jpos {x e : ℕ} (hx : 0 < x) (he : 0 < e) : 0 < J x e := by
    apply Finset.sum_pos'
    · intro i _
      positivity
    · exact ⟨1,Finset.mem_range.mpr (by omega),by positivity⟩

  have Gcast (x e : ℕ) :
      (G x e : ℝ) = ∑ j ∈ Finset.range (e+1), (x:ℝ)^j := by
    simp [G,Nat.cast_sum]

  have Cnonneg {x e : ℕ} (hx : 0 < x) (he : 0 < e) : 0 ≤ C x e := by
    unfold C
    rw [sub_nonneg,le_div_iff₀ (Jpos hx he),one_mul,Gcast,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

  have Lmul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : L (x*y) = L x + L y := by
    unfold L
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]

  have Lpow (x e : ℕ) : L (x^e) = e*L x := by
    unfold L
    rw [Nat.cast_pow,Real.log_pow]

  have Lmono {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : L x ≤ L y :=
    Real.log_le_log (by positivity) (by exact_mod_cast h)

  have Lequiv {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      L x ≤ L y ↔ x ≤ y := by
    unfold L
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast

  have tangent {x z e : ℕ} (hx : 0 < x) (hz : 0 < z) (he : 0 < e) :
      (L (G x e) - e*L x) - (L (G z e) - e*L z) ≤ C x e * (L (G z e) - L (G x e)) := by
    have hX : (0:ℝ) < G x e := by exact_mod_cast Gpos x e
    have hZ : (0:ℝ) < G z e := by exact_mod_cast Gpos z e
    have ht (j : ℕ) : ((j:ℝ)*(x:ℝ)^j)*(L z-L x) + (x:ℝ)^j*(L (G x e)-L (G z e)) ≤
        (z:ℝ)^j*((G x e:ℝ)/G z e) - (x:ℝ)^j := by
      have h := Real.log_le_sub_one_of_pos (by positivity :
        (0:ℝ) < ((z:ℝ)^j * (G x e:ℝ)) / ((x:ℝ)^j * (G z e:ℝ)))
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
      apply le_trans _ ((mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (x:ℝ)^j)).trans
        (le_of_eq (show _ = (z:ℝ)^j*((G x e:ℝ)/G z e) - (x:ℝ)^j by field_simp)))
      unfold L
      exact le_of_eq (by ring)
    have hs := Finset.sum_le_sum (s := Finset.range (e+1)) (fun j _ => ht j)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,Finset.sum_sub_distrib,
        ← Finset.sum_mul,← Gcast,← Gcast] at hs
    have h0 : (G z e:ℝ)*((G x e:ℝ)/G z e) = G x e := by field_simp
    rw [h0, sub_self] at hs
    change J x e * (L z-L x) + (G x e:ℝ)*(L (G x e)-L (G z e)) ≤ 0 at hs
    have hj := Jpos hx he
    unfold C
    apply (mul_le_mul_iff_right₀ hj).mp
    rw [← mul_assoc, mul_sub (J x e) _ 1,mul_div_cancel₀ _ hj.ne']
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℝ) ≤ e) hs]


  let H (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, G p (e p)
  let N (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, p^(e p)
  let D (e : ℕ → ℕ) (s : Finset ℕ) := ∏ p ∈ s, (e p + 1)
  let R (z : ℕ) := L (z-1) - L z

  have Hpos (e : ℕ → ℕ) (s : Finset ℕ) : 0 < H e s :=
    Finset.prod_pos fun _ _ => Gpos _ _
  have Npos {e : ℕ → ℕ} {s : Finset ℕ} (h : ∀ p ∈ s, 0 < p ∧ 0 < e p) :
      0 < N e s := Finset.prod_pos fun p hp => pow_pos (h p hp).1 _
  have Dpos (e : ℕ → ℕ) (s : Finset ℕ) : 0 < D e s :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _

  have rowIdentity {z : ℕ} (hz : 1 < z) (a : ℕ) :
      L (z^(a+1)-1) = L (z-1) + L (G z a) := by
    have h := geom_sum_mul_add (z-1) (a+1)
    rw [Nat.sub_add_cancel hz.le] at h
    change G z a * (z-1) + 1 = z^(a+1) at h
    rw [← h, Nat.add_sub_cancel, mul_comm, Lmul (by omega) (Gpos _ _)]

  have rowRatio {z : ℕ} (hz : 1 < z) (a : ℕ) :
      L (G z a) - a*L z = R (z^(a+1)) - R z := by
    unfold R
    rw [rowIdentity hz,Lpow,Nat.cast_add,Nat.cast_one]
    ring

  have productCompare (e : ℕ → ℕ) (s : Finset ℕ)
      (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      (z A : ℕ) (hz : 1 < z) (hA : 0 < A) (t : ℝ) (ht : 0 ≤ t)
      (htc : ∀ p ∈ s, C p (e p) ≤ t)
      (hb : ∀ u ⊆ s, z^(D e u)-1 ≤ A * H e u) :
      L (H e s) - L (N e s) ≤ R (z^(D e s)) - R z + t*(L A - L (z-1)) := by
    induction s using Finset.strongInductionOn generalizing z A t with
    | _ s ih =>
      have h0 := hb ∅ (Finset.empty_subset _)
      simp only [D,H,Finset.prod_empty,pow_one,mul_one] at h0
      have hL : 0 ≤ L A - L (z-1) := sub_nonneg.mpr (Lmono (by omega) h0)
      by_cases ne : s.Nonempty
      · obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image s (fun p => C p (e p)) ne
        let v := s.erase p
        have hv : v ⊂ s := Finset.erase_ssubset hp
        have hsv : ∀ q ∈ v, 0 < q ∧ 0 < e q := fun q hq => hh q (hv.1 hq)
        have hxp := (hh p hp).1
        have hep := (hh p hp).2
        have hcz := Cnonneg hxp hep
        have hz' : 1 < z^(e p+1) := one_lt_pow₀ hz (Nat.succ_ne_zero _)
        have hh' (u : Finset ℕ) (hu : u ⊆ v) :
            (z^(e p+1))^(D e u)-1 ≤ (A*G p (e p)) * H e u := by
          have hpu : p ∉ u := fun h => (Finset.mem_erase.mp (hu h)).1 rfl
          have hsub : insert p u ⊆ s := Finset.insert_subset hp (hu.trans hv.1)
          have ht' := hb _ hsub
          unfold D H at ht'
          rw [Finset.prod_insert hpu,Finset.prod_insert hpu,pow_mul,← mul_assoc] at ht'
          exact ht'
        have htail := ih v hv hsv _ _ hz' (Nat.mul_pos hA (Gpos p (e p))) _
          hcz (fun q hq => hmax q (hv.1 hq)) hh'
        have heqH : H e s = G p (e p)*H e v :=
          (Finset.mul_prod_erase s (fun p => G p (e p)) hp).symm
        have heqN : N e s = p^(e p)*N e v :=
          (Finset.mul_prod_erase s (fun p => p^(e p)) hp).symm
        have heqD : D e s = (e p+1)*D e v :=
          (Finset.mul_prod_erase s (fun p => (e p+1)) hp).symm
        rw [heqH,heqN,heqD,pow_mul,Lmul (Gpos _ _) (Hpos _ _),
          Lmul (pow_pos hxp _) (Npos hsv), Lpow]
        rw [Lmul hA (Gpos _ _),rowIdentity hz] at htail
        have hr := tangent hxp (by omega : 0 < z) hep
        rw [rowRatio hz] at hr
        linarith only [hr,htail,mul_le_mul_of_nonneg_right (htc p hp) hL]
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne]
        simpa [H,N,D] using mul_nonneg ht hL


  have threshold {e : ℕ → ℕ} {s : Finset ℕ} (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      {A B : ℕ} (ha : 0 < A) (hab : A < B)
      (hb : ∀ u ⊆ s, (A+1)^(D e u)-1 ≤ A * H e u) :
      A * H e s * (A+1)^D e s ≤ B * N e s * ((A+1)^D e s-1) := by
    have ht : ∃ t : ℝ, 0 ≤ t ∧ ∀ p ∈ s, C p (e p) ≤ t := by
      by_cases h : s.Nonempty
      · obtain ⟨p,hp,hm⟩ := Finset.exists_max_image s (fun p => C p (e p)) h
        exact ⟨_,Cnonneg (hh p hp).1 (hh p hp).2,hm⟩
      · exact ⟨0,le_rfl,fun p hp => (h ⟨p,hp⟩).elim⟩
    obtain ⟨t,ht,hc⟩ := ht
    have hl := productCompare e s hh _ _ (by omega : 1 < A+1) ha t ht hc hb
    have hd : 1 < (A+1)^D e s := one_lt_pow₀ (by omega) (Dpos _ _).ne'
    have hs := Hpos e s
    have hn := Npos hh
    have hdp : 0 < (A+1)^D e s-1 := by omega
    have hA : 0 < (A+1) := by omega
    have hp := pow_pos hA (D e s)
    have hbpos : 0 < B := by omega
    apply (Lequiv (Nat.mul_pos (Nat.mul_pos ha hs) hp) (Nat.mul_pos (Nat.mul_pos hbpos hn) hdp)).mp
    rw [Lmul (Nat.mul_pos ha hs) hp,Lmul ha hs,
      Lmul (Nat.mul_pos (by omega : 0 < B) hn) hdp,Lmul (by omega : 0 < B) hn]
    unfold R at hl
    rw [Nat.add_sub_cancel] at hl
    linarith only [hl,Lmono hA hab]

  have gapMono {x y u v : ℕ} (hu : 0 < u) (hv : u ≤ v)
      (h : x*u ≤ y*(u-1)) : x*v ≤ y*(v-1) := by
    have hle := Nat.le_of_mul_le_mul_right
      (h.trans (Nat.mul_le_mul_left y (Nat.sub_le u 1))) hu
    have hh := Nat.mul_le_mul_right (v-u) hle
    rw [Nat.mul_sub,Nat.mul_sub] at hh
    have hx := Nat.mul_le_mul_left x hv
    have hy := Nat.mul_le_mul_left y hv
    have h1 := Nat.mul_le_mul_left y (show 1 ≤ u by omega)
    have h2 := Nat.mul_le_mul_left y (show 1 ≤ v by omega)
    rw [mul_one] at h1 h2
    rw [Nat.mul_sub,mul_one] at h ⊢
    omega

  have separate (e : ℕ → ℕ) (s : Finset ℕ)
      (hh : ∀ p ∈ s, 0 < p ∧ 0 < e p)
      (A B : ℕ) (ha : 0 < A) (hab : A < B) :
      A * H e s * (A+1)^D e s ≤ B * N e s * ((A+1)^D e s-1) ∨
      ∃ u ⊆ s, B * N e u ≤ A * H e u ∧ A * H e u < (A+1)^D e s := by
    induction s using Finset.strongInductionOn generalizing A B with
    | _ s ih =>
      by_cases hb : ∀ u ⊆ s, (A+1)^(D e u)-1 ≤ A * H e u
      · exact .inl (threshold hh ha hab hb)
      push Not at hb
      obtain ⟨u,hu,hu'⟩ := hb
      have hun : u.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h] at hu'
        simp [H,D] at hu'
      let v := s \ u
      have hv : v ⊂ s := Finset.sdiff_ssubset hu hun
      have hh' : ∀ p ∈ v, 0 < p ∧ 0 < e p := fun p hp => hh p (hv.1 hp)
      have hD : D e s = D e u * D e v := by
        rw [mul_comm]
        exact (Finset.prod_sdiff hu).symm
      have hZ : A*H e u+1 ≤ (A+1)^D e u := by omega
      by_cases hub : B*N e u ≤ A*H e u
      · right
        refine ⟨u,hu,hub,?_⟩
        have hle : D e u ≤ D e s := by rw [hD]; exact Nat.le_mul_of_pos_right _ (Dpos _ _)
        exact (show A * H e u < (A+1)^D e u by omega).trans_le
          (Nat.pow_le_pow_right (by omega) hle)
      have hp := Nat.mul_pos ha (Hpos e u)
      have hcmp : (A*H e u+1)^D e v ≤ (A+1)^D e s := by
        rw [hD, pow_mul]
        exact Nat.pow_le_pow_left hZ _
      rcases ih v hv hh' _ _ hp (lt_of_not_ge hub) with h|⟨w,hw,hlo,hhi⟩
      · left
        have hH : A*H e u*H e v = A*H e s := by
          rw [mul_assoc,mul_comm (H e u)]
          exact congrArg (A*·) (Finset.prod_sdiff hu)
        have hN : B*N e u*N e v = B*N e s := by
          rw [mul_assoc,mul_comm (N e u)]
          exact congrArg (B*·) (Finset.prod_sdiff hu)
        rw [hH,hN] at h
        exact gapMono (by positivity) hcmp h
      · right
        have hdis : Disjoint u w := by
          rw [Finset.disjoint_left]
          exact fun x hxu hxw => (Finset.mem_sdiff.mp (hw hxw)).2 hxu
        refine ⟨u ∪ w, Finset.union_subset hu (hw.trans hv.1),?_⟩
        have hH : A*H e (u ∪ w) = A*H e u*H e w := by
          unfold H
          rw [Finset.prod_union hdis, ← mul_assoc]
        have hN : B*N e (u ∪ w) = B*N e u*N e w := by
          unfold N
          rw [Finset.prod_union hdis, ← mul_assoc]
        rw [hH,hN]
        exact ⟨hlo,hhi.trans_le hcmp⟩


  have selectedCoprime {e : ℕ → ℕ} {s t : Finset ℕ}
      (hs : ∀ p ∈ s, Nat.Prime p) (ht : ∀ p ∈ t, Nat.Prime p) (hd : Disjoint s t) :
      (N e s).Coprime (N e t) := by
    unfold N
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    rw [Nat.coprime_prod_right_iff]
    intro q hq
    exact ((Nat.coprime_primes (hs _ hp) (ht _ hq)).mpr (fun h =>
      Finset.disjoint_left.mp hd hp (h.symm ▸ hq))).pow _ _

  have Hsigma {s : Finset ℕ} (e : ℕ → ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      H e s = σ 1 (N e s) := by
    induction s using Finset.induction_on with
    | empty => simp [H,N]
    | @insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self _ _)
      have hh : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hc : (p^(e p)).Coprime (N e s) := by
        unfold N
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        exact ((Nat.coprime_primes hp (hh q hq)).mpr (fun h => hps (h.symm ▸ hq))).pow _ _
      unfold N at hc
      unfold H N
      rw [Finset.prod_insert hps,Finset.prod_insert hps,
        isMultiplicative_sigma.map_mul_of_coprime hc,sigma_one_apply_prime_pow hp]
      exact congrArg (G p (e p) * ·) (ih hh)

  have hprime : ∀ p ∈ n.primeFactors, Nat.Prime p :=
    fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hh : ∀ p ∈ n.primeFactors, 0 < p ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hpr,hd,hne⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hpr.pos, (hpr.pow_dvd_iff_le_factorization hne (k:=1)).mp (by simpa using hd)⟩
  have hN : N n.factorization n.primeFactors = n := by
    have hx := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Nat.prod_factorization_eq_prod_primeFactors] at hx
    exact hx
  have hD : D n.factorization n.primeFactors = σ 0 n := by
    rw [sigma_zero_apply,Nat.card_divisors hn.ne']
  have h := separate n.factorization n.primeFactors hh 1 2 (by decide) (by decide)
  rw [Hsigma _ hprime,hN,hD,one_mul] at h
  rcases h with h|⟨s,hs,hle,hlt⟩
  · exact .inl h
  · right
    let t := n.primeFactors \ s
    have hps : ∀ p ∈ s, Nat.Prime p := fun p hp => hprime p (hs hp)
    have hpt : ∀ p ∈ t, Nat.Prime p := fun p hp => hprime p (Finset.mem_sdiff.mp hp).1
    have hdis : Disjoint s t := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    rw [one_mul,Hsigma _ hps] at hle hlt
    refine ⟨N n.factorization s,N n.factorization t,selectedCoprime hps hpt hdis,?_,hle,hlt⟩
    rw [mul_comm]
    exact hN.symm.trans (Finset.prod_sdiff hs).symm

theorem sigmaLowerSelf (n : ℕ) : n ≤ σ 1 n := by
  by_cases h : n = 0
  · simp [h]
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,h⟩)

theorem unitCross {n : ℕ} (hn : 0 < n)
    (h1 : 2*n*(2^σ 0 n-1) < σ 1 n*2^σ 0 n)
    (h2 : σ 1 n*(2^σ 0 n-1) < 2*n*2^σ 0 n) :
    ∃ x y : ℕ, x.Coprime y ∧ n=x*y ∧ σ 1 x = 2*x := by
  obtain ⟨x,y,hc,he,hx,ht⟩ := (divisorGap hn).resolve_left h1.not_ge
  refine ⟨x,y,hc,he,?_⟩
  by_contra! hne
  have hlt := lt_of_le_of_ne hx (Ne.symm hne)
  have hu : 2*x * 2^σ 0 n ≤ σ 1 x * (2^σ 0 n-1) := by
    have hh := Nat.mul_le_mul_right (2^σ 0 n) (show 2*x+1 ≤ σ 1 x from hlt)
    rw [add_mul,one_mul] at hh
    rw [Nat.mul_sub,mul_one]
    omega
  have hv : 2*n*2^σ 0 n ≤ σ 1 n*(2^σ 0 n-1) := by
    calc
      _ = 2*x * 2^σ 0 n * y := by rw [he]; ring
      _ ≤ _ := (Nat.mul_le_mul hu (sigmaLowerSelf y)).trans (le_of_eq (by
        rw [he,(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc]; ring))
  exact h2.not_ge hv

end WallischGap

-- The scaling lower bound is adapted from PR 137936 by perturbedmuffin.
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace PowerCompare

private theorem sigma_mul_ge (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    m * σ 1 n ≤ σ 1 (n * m) := by
  let e : ℕ ↪ ℕ := ⟨(m * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h⟩
  have hsubset : n.divisors.map e ⊆ (n * m).divisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ha
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hn hm⟩
    rw [mul_comm n m]
    exact Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd)
  calc
    m * σ 1 n = ∑ d ∈ n.divisors.map e, d := by
      simp only [sigma_one_apply, Finset.mul_sum, Finset.sum_map]
      rfl
    _ ≤ σ 1 (n * m) := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsubset


theorem sigmaSub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    σ 1 (a*b) ≤ σ 1 a * σ 1 b := by
  let f (d : ℕ) := (d.gcd a, d / d.gcd a)
  let val (x : ℕ × ℕ) := x.1*x.2
  have hv (d : ℕ) : val (f d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : Set.InjOn f (↑(a*b).divisors) := by
    intro x _ y _ h
    rw [← hv x, ← hv y, h]
  have hsub : (a*b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have hd0 := Nat.pos_of_mem_divisors hd
    have hg := Nat.gcd_pos_of_pos_left a hd0
    have ham := Nat.gcd_dvd_right d a
    have hdm := Nat.gcd_dvd_left d a
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ham, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨?_, hb.ne'⟩⟩
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hdm hg, ← mul_assoc, Nat.mul_div_cancel' ham]
    exact (Nat.mem_divisors.mp hd).1
  calc
    σ 1 (a*b) = ∑ z ∈ (a*b).divisors.image f, val z := by
      rw [Finset.sum_image hf, sigma_one_apply]
      exact Finset.sum_congr rfl fun d _ => (hv d).symm
    _ ≤ ∑ z ∈ a.divisors ×ˢ b.divisors, val z := Finset.sum_le_sum_of_subset hsub
    _ = σ 1 a * σ 1 b := by
      rw [Finset.sum_product, sigma_one_apply, sigma_one_apply, Finset.sum_mul_sum]

theorem strictSigmaSub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hb1 : 1 < b) (hdv : b ∣ a) :
    σ 1 (a*b) < σ 1 a * σ 1 b := by
  let f (d : ℕ) := (d.gcd a, d / d.gcd a)
  let val (x : ℕ × ℕ) := x.1*x.2
  have hv (d : ℕ) : val (f d) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : Set.InjOn f (↑(a*b).divisors) := by
    intro x _ y _ h
    rw [← hv x, ← hv y, h]
  have hsub : (a*b).divisors.image f ⊆ a.divisors ×ˢ b.divisors := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
    have hd0 := Nat.pos_of_mem_divisors hd
    have hg := Nat.gcd_pos_of_pos_left a hd0
    have ham := Nat.gcd_dvd_right d a
    have hdm := Nat.gcd_dvd_left d a
    refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ham, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨?_, hb.ne'⟩⟩
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    rw [Nat.div_dvd_iff_dvd_mul hdm hg, ← mul_assoc, Nat.mul_div_cancel' ham]
    exact (Nat.mem_divisors.mp hd).1
  have hnot : (1,b) ∉ (a*b).divisors.image f := by
    intro hh
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hh
    have heq : b = d := by
      calc
        b = val (1,b) := by simp [val]
        _ = d := by rw [← he, hv]
    subst d
    have hh := congrArg Prod.fst he
    change b.gcd a = 1 at hh
    rw [Nat.gcd_eq_left hdv] at hh
    omega
  have hhit : (1,b) ∈ a.divisors ×ˢ b.divisors :=
    Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨dvd_refl _,hb.ne'⟩⟩
  calc
    σ 1 (a*b) = ∑ z ∈ (a*b).divisors.image f, val z := by
      rw [Finset.sum_image hf, sigma_one_apply]
      exact Finset.sum_congr rfl fun d _ => (hv d).symm
    _ < ∑ z ∈ insert (1,b) ((a*b).divisors.image f), val z := by
      rw [Finset.sum_insert hnot]
      exact Nat.lt_add_of_pos_left (by simpa [val] using hb)
    _ ≤ ∑ z ∈ a.divisors ×ˢ b.divisors, val z :=
      Finset.sum_le_sum_of_subset (Finset.insert_subset hhit hsub)
    _ = σ 1 a * σ 1 b := by
      rw [Finset.sum_product, sigma_one_apply, sigma_one_apply, Finset.sum_mul_sum]


theorem strictPower {y k : ℕ} (hy : 1 < y) (hk : 2 ≤ k) :
    σ 1 (y^k) < (σ 1 y)^k := by
  have hy0 : 0 < y := by omega
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_two,pow_two]
    exact strictSigmaSub y y hy0 hy0 hy (dvd_refl _)
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    exact (sigmaSub _ _ (by positivity) hy0).trans_lt
      (Nat.mul_lt_mul_of_pos_right ih (sigma_pos _ _ hy0.ne'))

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



theorem noExtra {x y : ℕ} (hx : 0 < x) (ho : Odd x) (hy : 0 < y)
    (hc : x.Coprime y) (hp : σ 1 x = 2*x)
    (he : σ 1 (σ 1 (x*y) ^ σ 0 (x*y)) =
      (2 ^ (σ 0 (x*y) + 1) - 1) * σ 1 (∏ i ∈ (x*y).divisors, i^2)) : y = 1 := by
  by_contra hne
  have hy1 : 1 < y := by omega
  let k := σ 0 (x*y)
  have hxy : x*y ≠ 0 := by positivity
  have hk : 2 ≤ k := by
    have hp0 : 0 < k := sigma_pos _ _ hxy
    have hk1 : k ≠ 1 := by
      intro h
      have hh := (sigma_eq_one_iff _ _).mp h
      nlinarith only [hh,hx,hy1]
    omega
  have hc2 : (2:ℕ).Coprime x := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact ho
  rw [prod_divisors_sq] at he
  change σ 1 (σ 1 (x*y) ^ k) = (2^(k+1)-1)*σ 1 ((x*y)^k) at he
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hp, mul_pow (2*x), mul_pow x,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow k k), ← sigma_two_pow,
    ← mul_assoc, ← isMultiplicative_sigma.map_mul_of_coprime (hc2.pow k k), ← mul_pow 2 x] at he
  have hs : 0 < σ 1 y := sigma_pos _ _ hy.ne'
  have hl := sigma_mul_ge ((2*x)^k) ((σ 1 y)^k) (by positivity) (by positivity)
  rw [he,mul_comm (σ 1 ((2*x)^k))] at hl
  exact (strictPower hy1 hk).not_ge
    (Nat.le_of_mul_le_mul_right hl (sigma_pos _ _ (by positivity)))

end PowerCompare

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace SupportGap

theorem geoUpper {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p^e)*(p-1) ≤ p^e*p := by
  have hh := geom_sum_mul_add (p-1) (e+1)
  rw [Nat.sub_add_cancel hp.one_lt.le, pow_succ] at hh
  rw [sigma_one_apply_prime_pow hp]
  omega

theorem eulerUpper (n : ℕ) (hn : 0 < n) :
    σ 1 n*(∏ p ∈ n.primeFactors, (p-1)) ≤ n*(∏ p ∈ n.primeFactors, p) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a=0
    · simp [ha]
    rw [Nat.primeFactors_prime_pow ha hp, Finset.prod_singleton, Finset.prod_singleton]
    exact geoUpper hp _
  | coprime a b ha hb hc ia ib =>
    rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
      Finset.prod_union hc.disjoint_primeFactors, Finset.prod_union hc.disjoint_primeFactors,
      isMultiplicative_sigma.map_mul_of_coprime hc]
    have h := Nat.mul_le_mul (ia (by omega)) (ib (by omega))
    ring_nf at h ⊢
    exact h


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

set_option maxHeartbeats 3200000 in
theorem supportCriterion {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    Odd n ∧ n.Perfect ↔
      2*(∏ p ∈ (σ 1 n).primeFactors \ n.primeFactors, (1-1/(p:ℚ))) =
        ∏ p ∈ n.primeFactors \ (σ 1 n).primeFactors, (1-1/(p:ℚ)) := by
  let ratio (n : ℕ) : ℚ := ∏ p ∈ n.primeFactors, (1 - 1/(p:ℚ))

  have ratioPos (n : ℕ) : 0 ≤ ratio n := by
    apply Finset.prod_nonneg
    intro p hp
    have h : (1:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_nonneg.mpr (by rw [div_le_iff₀ (by linarith),one_mul]; exact h.le)

  have ratioMul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      ratio x * ratio y ≤ ratio (x*y) := by
    have hpos := ratioPos (x*y)
    unfold ratio at *
    rw [Nat.primeFactors_mul hx.ne' hy.ne'] at hpos ⊢
    rw [← Finset.prod_union_inter]
    apply mul_le_of_le_one_right hpos
    apply Finset.prod_le_one
    · intro p hp
      have hp1 := (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt
      have h : (1:ℚ) < p := by exact_mod_cast hp1
      exact sub_nonneg.mpr (by rw [div_le_iff₀ (by linarith),one_mul]; exact h.le)
    · intro p _
      exact sub_le_self _ (by positivity)

  have ratioEuler {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
      (σ 1 (n^k) : ℚ)*ratio n ≤ (n:ℚ)^k := by
    have hh := eulerUpper _ (pow_pos hn k)
    rw [Nat.primeFactors_pow _ hk.ne'] at hh
    have ht : (σ 1 (n^k) : ℚ) * (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ)) ≤
        (n:ℚ)^k * (∏ p ∈ n.primeFactors, (p:ℚ)) := by
      have hhh := (Nat.cast_le (α := ℚ)).mpr hh
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using hhh
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p:ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hrat : ratio n =
        (∏ p ∈ n.primeFactors, ((p-1:ℕ):ℚ)) / (∏ p ∈ n.primeFactors, (p:ℚ)) := by
      unfold ratio
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hh := (Nat.prime_of_mem_primeFactors hp).one_lt
      rw [Nat.cast_sub hh.le,Nat.cast_one]
      field_simp
    rw [hrat, ← mul_div_assoc, div_le_iff₀ hpos]
    exact ht

  have primeGap {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 2 ≤ k) :
      σ 1 (p^k) < (p+1)^k := by
    rw [sigma_one_apply_prime_pow hp]
    induction k, hk using Nat.le_induction with
    | base =>
      have := hp.pos
      simp [Finset.sum_range_succ]
      nlinarith
    | succ k _ ih =>
      rw [Finset.sum_range_succ, pow_succ, pow_succ, mul_add, mul_one]
      have h : p^k*p ≤ (p+1)^k*p := Nat.mul_le_mul_right p (Nat.pow_le_pow_left (Nat.le_succ p) k)
      omega


  have geometricEq {p : ℕ} (hp : p.Prime) (k : ℕ) :
      (σ 1 (p^k) : ℚ) * ((p:ℚ)-1) + 1 = (p:ℚ)^(k+1) := by
    have hh := geom_sum_mul_add (p-1) (k+1)
    rw [Nat.sub_add_cancel hp.one_lt.le,← sigma_one_apply_prime_pow hp] at hh
    have hq := congrArg (fun x : ℕ => (x:ℚ)) hh
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hp.one_lt.le,Nat.cast_pow,Nat.cast_one] using hq

  have singleStep {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
      (1:ℚ)-1/(p:ℚ)^k < (1-1/(p:ℚ)^(k+1)) * (1-1/((p:ℚ)+1)^k) := by
    have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
    have hp0 : (0:ℚ) < p := by linarith
    have hs : (σ 1 (p^k) : ℚ) < ((p:ℚ)+1)^k := by exact_mod_cast primeGap hp k hk
    have hu := mul_lt_mul_of_pos_right hs (sub_pos.mpr hp1)
    have hgeo := geometricEq hp k
    rw [pow_succ] at hgeo ⊢
    field_simp
    linarith only [hu,hgeo]

  let loss (k p : ℕ) : ℚ := 1-1/(p:ℚ)^(k+1)

  have lossPos (k : ℕ) {p : ℕ} (hp : p.Prime) : 0 < loss k p := by
    have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
    have h : (1:ℚ) < (p:ℚ)^(k+1) := one_lt_pow₀ hp1 (Nat.succ_ne_zero k)
    exact sub_pos.mpr (by rw [div_lt_iff₀ (by linarith),one_mul]; exact h)

  have prodLower {k : ℕ} (hk : 2 ≤ k) (s : Finset ℕ) (b : ℕ) (hb : 0 < b)
      (hs : ∀ p ∈ s, p.Prime ∧ b ≤ p) :
      (1:ℚ)-1/(b:ℚ)^k < ∏ p ∈ s, loss k p := by
    induction s using Finset.strongInductionOn generalizing b with
    | _ s ih =>
      by_cases ne : s.Nonempty
      · let p := s.min' ne
        have hp : p ∈ s := s.min'_mem ne
        obtain ⟨hpr,hpb⟩ := hs p hp
        have ht : ∀ q ∈ s.erase p, q.Prime ∧ p+1 ≤ q := by
          intro q hq
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hq
          exact ⟨(hs q hm).1,lt_of_le_of_ne (s.min'_le q hm) (Ne.symm hne)⟩
        have hh := ih _ (Finset.erase_ssubset hp) _ (Nat.succ_pos p) ht
        rw [Nat.cast_succ] at hh
        rw [← Finset.mul_prod_erase _ _ hp]
        calc
          _ ≤ 1-1/(p:ℚ)^k := by
            apply sub_le_sub_left
            exact one_div_le_one_div_of_le (by positivity)
              (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hpb) k)
          _ < _ := (singleStep hpr hk).trans (mul_lt_mul_of_pos_left hh (lossPos _ hpr))
      · rw [Finset.not_nonempty_iff_eq_empty.mp ne, Finset.prod_empty]
        exact sub_lt_self _ (by positivity)

  have sharpLower (k n : ℕ) (hn : 0 < n) :
      (n:ℚ)^k * (∏ p ∈ n.primeFactors, loss k p) ≤ (σ 1 (n^k):ℚ)*ratio n := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p e hp =>
      by_cases he : e = 0
      · simp [he,ratio]
      have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
      have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
      unfold ratio
      rw [Nat.primeFactors_prime_pow he hp,Finset.prod_singleton,Finset.prod_singleton,
        Nat.cast_pow,← pow_mul,← pow_mul]
      have hg := geometricEq hp (e*k)
      rw [pow_succ] at hg
      have hle : (p:ℚ)^k ≤ (p:ℚ)^(e*k) :=
        pow_le_pow_right₀ hp1 (Nat.le_mul_of_pos_left _ (by omega))
      unfold loss
      rw [pow_succ]
      field_simp
      nlinarith only [hle,congrArg (fun a : ℚ => a * (p:ℚ)^k) hg]
    | coprime a b ha hb hc ia ib =>
      have h := mul_le_mul (ia (by omega)) (ib (by omega))
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun q hq =>
          (lossPos _ (Nat.prime_of_mem_primeFactors hq)).le))
        (mul_nonneg (by positivity) (ratioPos _))
      rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0),
        Finset.prod_union hc.disjoint_primeFactors, Nat.cast_mul,mul_pow,
        mul_pow a b,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _), Nat.cast_mul]
      calc
        _ = ((a:ℚ)^k * ∏ p ∈ a.primeFactors, loss k p) *
            ((b:ℚ)^k * ∏ p ∈ b.primeFactors, loss k p) := by ring
        _ ≤ _ := h.trans (le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _))
           (mul_le_mul_of_nonneg_left (ratioMul (by omega) (by omega)) (by positivity)))


  have lowerBound {n k b : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
      (hb : 0 < b) (h : ∀ p ∈ n.primeFactors, b ≤ p) :
      (n:ℚ)^k*(1-1/(b:ℚ)^k) < (σ 1 (n^k):ℚ)*ratio n := by
    have hl := prodLower hk n.primeFactors b hb (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,h p hp⟩)
    exact (mul_lt_mul_of_pos_left hl (by positivity)).trans_le (sharpLower k n hn)

  have lowerTwo {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
      (n:ℚ)^k*(1-1/(2:ℚ)^k) < (σ 1 (n^k):ℚ)*ratio n := by
    simpa only [Nat.cast_ofNat] using lowerBound hn hk (by decide : 0 < 2)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)

  have strongLoss {k a : ℕ} (hk : 3 ≤ k) (ha : 2 ≤ a) :
      (1:ℚ)-1/2^(k+1) ≤ (1-1/2^(a*k+1))*(1-1/3^k) := by
    have h32 : 3*(2:ℚ)^k ≤ 3^k := by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih =>
        rw [pow_succ,pow_succ];linarith [show (0:ℚ)<2^k by positivity]
    have h8 : 8*(2:ℚ)^k ≤ 2^(a*k+1) := by
      rw [show (8:ℚ)=2^3 by norm_num,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      have h := Nat.mul_le_mul_right k ha
      omega
    have hl := one_div_le_one_div_of_le (by positivity) h32
    have hh := one_div_le_one_div_of_le (by positivity) h8
    rw [pow_succ (2:ℚ) k]
    rw [show (1:ℚ)/(3*2^k) = (1/3)*(1/2^k) by field_simp] at hl
    rw [show (1:ℚ)/(8*2^k) = (1/8)*(1/2^k) by field_simp] at hh
    rw [show (1:ℚ)/(2^k*2) = (1/2)*(1/2^k) by field_simp]
    have hx : (0:ℚ) ≤ (1/2^(a*k+1))*(1/3^k) := by positivity
    linarith only [hl,hh,hx,show (0:ℚ)<1/2^k by positivity]

  have lowerFour {n k : ℕ} (hn : 0 < n) (hk : 3 ≤ k) (hd : 4 ∣ n) :
      (n:ℚ)^k*(1-1/(2:ℚ)^(k+1)) < (σ 1 (n^k):ℚ)*ratio n := by
    obtain ⟨a,u,hu,hx⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [hx,h,mul_zero] at hn;omega)
    have hc := (Nat.coprime_two_left.mpr hu).pow_left a
    have ha : 2 ≤ a := by
      rw [hx] at hd
      rw [Nat.odd_iff] at hu
      by_contra! h
      interval_cases a <;> norm_num at hd <;> omega
    have hodd := lowerBound hu0 (by omega : 2 ≤ k) (by decide : 0 < 3) (by
      intro p hp
      have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have ho := Nat.odd_iff.mp (hu.of_dvd_nat (Nat.mem_primeFactors.mp hp).2.1)
      omega)
    rw [Nat.cast_ofNat] at hodd
    have htwo : ((2^a:ℕ):ℚ)^k*(1-1/2^(a*k+1)) =
        (σ 1 ((2^a)^k):ℚ)*ratio (2^a) := by
      unfold ratio
      rw [Nat.primeFactors_prime_pow (by omega : a ≠ 0) Nat.prime_two,Finset.prod_singleton,
        Nat.cast_pow,Nat.cast_ofNat,← pow_mul,← pow_mul,pow_succ (2:ℚ) (a*k)]
      have h := geometricEq Nat.prime_two (a*k)
      rw [Nat.cast_ofNat,pow_succ] at h
      rw [show (σ 1 (2^(a*k)):ℚ)=2^(a*k)*2-1 by linarith]
      field_simp
      ring
    have hp : (0:ℚ) < ((2^a:ℕ):ℚ)^k*(1-1/2^(a*k+1)) := by
      apply mul_pos (by positivity)
      apply sub_pos.mpr
      rw [div_lt_iff₀ (by positivity),one_mul]
      exact one_lt_pow₀ (by norm_num) (by omega : a*k+1 ≠ 0)
    have hmul := mul_lt_mul_of_pos_left hodd hp
    rw [htwo] at hmul
    have hprod := mul_le_mul_of_nonneg_left (ratioMul (show 0 < 2^a by positivity) hu0)
      (show (0:ℚ) ≤ (σ 1 ((2^a)^k):ℚ) * σ 1 (u^k) by positivity)
    refine (mul_le_mul_of_nonneg_left (strongLoss hk ha) (by positivity : 0 ≤ (n:ℚ)^k)).trans_lt ?_
    rw [hx,Nat.cast_mul,mul_pow,mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      Nat.cast_mul,mul_mul_mul_comm (((2^a:ℕ):ℚ)^k) ((u:ℚ)^k),htwo]
    exact hmul.trans_le (le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _)) hprod)

  have abundantCount {n : ℕ} (hn : 0 < n) (ha : 2*n < σ 1 n) : 3 ≤ σ 0 n := by
    have h : σ 1 n ≤ σ 0 n*n := by
      rw [sigma_one_apply,sigma_zero_apply,← smul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun d hd => Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1
    exact Nat.lt_of_mul_lt_mul_right (ha.trans_le h)

  have deficientGap {n : ℕ} (hn : 0 < n) (hd : σ 1 n < 2*n) :
      σ 1 n * 2^σ 0 n ≤ 2*n*(2^σ 0 n-1) := by
    rcases WallischGap.divisorGap hn with h|⟨x,y,hc,hx,ha,_⟩
    · exact h
    rw [hx,isMultiplicative_sigma.map_mul_of_coprime hc,← mul_assoc] at hd
    exact (hd.not_ge (Nat.mul_le_mul ha (WallischGap.sigmaLowerSelf y))).elim

  have abundantGap {n : ℕ} (hn : 0 < n) (ha : 2*n < σ 1 n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
      2*n*2^σ 0 n ≤ σ 1 n*(2^σ 0 n-1) ∨ 4 ∣ σ 1 n := by
    by_cases h : 2*n*2^σ 0 n ≤ σ 1 n*(2^σ 0 n-1)
    · exact Or.inl h
    have hlo : 2*n*(2^σ 0 n-1) < σ 1 n*2^σ 0 n :=
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_lt
        (Nat.mul_lt_mul_of_pos_right ha (by positivity))
    obtain ⟨x,y,hc,rfl,hp⟩ := WallischGap.unitCross hn hlo (lt_of_not_ge h)
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro h;simp [h] at hn)
    have hy : 0 < y := Nat.pos_of_ne_zero (by intro h;simp [h] at hn)
    rcases Nat.even_or_odd x with hev|ho
    · right
      rw [isMultiplicative_sigma.map_mul_of_coprime hc,hp]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) (even_iff_two_dvd.mp hev)) _
    have hy1 := PowerCompare.noExtra hx ho hy hc hp he
    rw [hy1,mul_one,hp] at ha
    omega

  have normalizedBounds {n k s : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
      (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k)) :
      ((2:ℚ)*n)^k*(1-1/2^(k+1))*(1-1/2^k) < (σ 1 (s^k):ℚ)*(ratio n/2) ∧
      (σ 1 (s^k):ℚ)*(ratio n/2) ≤ ((2:ℚ)*n)^k*(1-1/2^(k+1)) := by
    have hpos : 1 ≤ (2:ℕ)^(k+1) := Nat.succ_le_of_lt (by positivity)
    have hM : (0:ℚ) < 2^k*(1-1/2^(k+1)) := by
      apply mul_pos (by positivity)
      apply sub_pos.mpr
      rw [div_lt_iff₀ (by positivity),one_mul]
      exact one_lt_pow₀ (by norm_num) (by omega : k+1 ≠ 0)
    have hterm : (σ 1 (s^k):ℚ)*(ratio n/2) =
        (2^k*(1-1/2^(k+1)))*((σ 1 (n^k):ℚ)*ratio n) := by
      rw [he,Nat.cast_mul,Nat.cast_sub hpos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_succ]
      field_simp
    rw [hterm,mul_pow]
    constructor
    · exact lt_of_eq_of_lt (by ring)
        (mul_lt_mul_of_pos_left (lowerTwo hn hk) hM)
    exact le_trans (mul_le_mul_of_nonneg_left (ratioEuler hn (by omega : 0 < k)) hM.le)
      (le_of_eq (by ring))

  have compareLow {n s k : ℕ} (hn : 0 < n) (hs : 0 < s) (hk : 2 ≤ k)
      (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k))
      (hg : s*2^k ≤ 2*n*(2^k-1)) :
      ratio s < ((s:ℚ)/(2*n))^(k-2)*(ratio n/2) := by
    let r := (s:ℚ)/(2*n)
    let t := (1:ℚ)-1/2^k
    let b := (1:ℚ)-1/2^(k+1)
    have hr : 0 < r := by dsimp [r];positivity
    have ht : r ≤ t := by
      have h2 : 1 ≤ (2:ℕ)^k := Nat.succ_le_of_lt (by positivity)
      have h := (Nat.cast_le (α:=ℚ)).mpr hg
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h2,Nat.cast_one,Nat.cast_ofNat] at h
      dsimp [r,t]
      field_simp
      linarith only [h]
    have hb : t ≤ b := sub_le_sub_left
      (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (Nat.le_succ k))) _
    have hrr : r^2 ≤ b*t := by rw [pow_two];exact mul_le_mul (ht.trans hb) ht hr.le (hr.le.trans (ht.trans hb))
    have hsr : (s:ℚ) = r*(2*n) := (div_mul_cancel₀ _ (by positivity : (2:ℚ)*n ≠ 0)).symm
    have hpos : (0:ℚ) < σ 1 (s^k) := by exact_mod_cast sigma_pos 1 (s^k) (by positivity)
    apply lt_of_mul_lt_mul_left _ hpos.le
    calc
      _ ≤ (s:ℚ)^k := ratioEuler hs (by omega)
      _ = r^(k-2)*(((2:ℚ)*n)^k*r^2) := by
        rw [hsr,mul_pow,show r^k=r^(k-2)*r^2 by rw [← pow_add,Nat.sub_add_cancel hk]];ring
      _ ≤ r^(k-2)*(((2:ℚ)*n)^k*b*t) := by
        rw [mul_assoc (((2:ℚ)*n)^k) b t]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrr (by positivity)) (by positivity)
      _ < r^(k-2)*((σ 1 (s^k):ℚ)*(ratio n/2)) :=
        mul_lt_mul_of_pos_left (normalizedBounds hn hk he).1 (by positivity)
      _ = _ := by dsimp [r];ring

  have compareHigh {n s k : ℕ} (hn : 0 < n) (hs : 0 < s) (hk : 3 ≤ k)
      (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k))
      (ha : 2*n < s) (hg : 2*n*2^k ≤ s*(2^k-1) ∨ 4 ∣ s) :
      ((s:ℚ)/(2*n))^(k-1)*(ratio n/2) < ratio s := by
    let r := (s:ℚ)/(2*n)
    let t := (1:ℚ)-1/2^k
    let b := (1:ℚ)-1/2^(k+1)
    have hr : 0 < r := by dsimp [r];positivity
    have hsr : (s:ℚ) = r*(2*n) := (div_mul_cancel₀ _ (by positivity : (2:ℚ)*n ≠ 0)).symm
    have hpos : (0:ℚ) < σ 1 (s^k) := by exact_mod_cast sigma_pos 1 (s^k) (by positivity)
    have hbound : ∃ v : ℚ, b ≤ r*v ∧ (s:ℚ)^k*v < (σ 1 (s^k):ℚ)*ratio s := by
      rcases hg with h|h
      · refine ⟨t,?_,lowerTwo hs (by omega)⟩
        have h2 : 1 ≤ (2:ℕ)^k := Nat.succ_le_of_lt (by positivity)
        have h' := (Nat.cast_le (α:=ℚ)).mpr h
        simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub h2,Nat.cast_one,Nat.cast_ofNat] at h'
        apply le_trans (show b ≤ 1 from sub_le_self _ (by positivity))
        dsimp [r,t]
        field_simp
        linarith only [h']
      refine ⟨b,?_,lowerFour hs hk h⟩
      have hb : 0 ≤ b := by
        dsimp [b]
        rw [sub_nonneg,div_le_iff₀ (by positivity),one_mul]
        exact one_le_pow₀ (by norm_num)
      have hr1 : 1 ≤ r := by
        dsimp [r]
        rw [le_div_iff₀ (by positivity),one_mul]
        exact_mod_cast ha.le
      exact le_mul_of_one_le_left hb hr1
    obtain ⟨v,hv,h⟩ := hbound
    apply lt_of_mul_lt_mul_left _ hpos.le
    calc
      _ = r^(k-1)*((σ 1 (s^k):ℚ)*(ratio n/2)) := by dsimp [r];ring
      _ ≤ r^(k-1)*(((2:ℚ)*n)^k*b) := mul_le_mul_of_nonneg_left
        (normalizedBounds hn (by omega : 2 ≤ k) he).2 (by positivity)
      _ ≤ r^(k-1)*(((2:ℚ)*n)^k*(r*v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)
      _ = (s:ℚ)^k*v := by
        rw [hsr,mul_pow r,show r^k=r^(k-1)*r by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k)]]
        ring
      _ < _ := h

  have forceRatios {n : ℕ} (hn : 0 < n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
      (σ 1 n < 2*n →
        ratio (σ 1 n) < ((σ 1 n:ℚ)/(2*n))^(σ 0 n-2)*(ratio n/2)) ∧
      (2*n < σ 1 n →
        ((σ 1 n:ℚ)/(2*n))^(σ 0 n-1)*(ratio n/2) < ratio (σ 1 n)) := by
    have h := he
    rw [PowerCompare.prod_divisors_sq] at h
    have hs := sigma_pos 1 n hn.ne'
    have hk : 2 ≤ σ 0 n := by
      have hpos := sigma_pos 0 n hn.ne'
      by_contra! hlt
      have hh := (sigma_eq_one_iff 0 n).mp (show σ 0 n=1 by omega)
      rw [hh] at h
      norm_num at h
    exact ⟨fun hd => compareLow hn hs hk h (deficientGap hn hd),
      fun ha => compareHigh hn hs (abundantCount hn ha) h ha (abundantGap hn ha he)⟩

  have signCriterion {n : ℕ} (hn : 0 < n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
      Odd n ∧ n.Perfect ↔
        ((σ 1 n : ℚ)-2*n)*(2*ratio (σ 1 n)-ratio n) ≤ 0 := by
    constructor
    · rintro ⟨_,hp⟩
      have h : σ 1 n = 2*n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
      rw [h,Nat.cast_mul,Nat.cast_ofNat,sub_self,zero_mul]
    intro h
    have hh := forceRatios hn he
    have hpos : (0:ℚ) ≤ ratio n/2 := div_nonneg (ratioPos n) (by norm_num)
    rcases lt_trichotomy (σ 1 n) (2*n) with hd|hp|ha
    · have hl : (σ 1 n:ℚ) < 2*n := by exact_mod_cast hd
      have hle : (σ 1 n:ℚ)/(2*n) ≤ 1 := by
        rw [div_le_iff₀ (by positivity),one_mul];exact hl.le
      have hq := (hh.1 hd).trans_le
        (mul_le_of_le_one_left hpos (pow_le_one₀ (by positivity) hle))
      exact (h.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr hl)
        (sub_neg.mpr (by linarith only [hq])))).elim
    · rw [PowerCompare.prod_divisors_sq,hp] at he
      exact ⟨odd_of_perfect_identity hn (sigma_pos _ _ hn.ne') he,
        (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mpr (by rwa [← sigma_one_apply])⟩
    have hl : (2:ℚ)*n < σ 1 n := by exact_mod_cast ha
    have hge : 1 ≤ (σ 1 n:ℚ)/(2*n) := by
      rw [le_div_iff₀ (by positivity),one_mul];exact hl.le
    have hq := lt_of_le_of_lt (le_mul_of_one_le_left hpos (one_le_pow₀ hge)) (hh.2 ha)
    exact (h.not_gt (mul_pos (sub_pos.mpr hl) (sub_pos.mpr (by linarith only [hq])))).elim

  have cancelRatio (x y : ℕ) :
      ∃ c : ℚ, 0 < c ∧
        ratio x = (∏ p ∈ x.primeFactors \ y.primeFactors, (1-1/(p:ℚ)))*c ∧
        ratio y = (∏ p ∈ y.primeFactors \ x.primeFactors, (1-1/(p:ℚ)))*c := by
    let T := x.primeFactors ∩ y.primeFactors
    let f := fun p : ℕ => (1-1/(p:ℚ))
    refine ⟨∏ p ∈ T, f p,?_,?_,?_⟩
    · refine Finset.prod_pos ?_
      intro p hp
      have h : (1:ℚ) < p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_lt
      exact sub_pos.mpr (by rw [div_lt_iff₀ (by linarith),one_mul]; exact h)
    · have h : T ⊆ x.primeFactors := Finset.inter_subset_left
      have e := (Finset.prod_sdiff (f:=f) h).symm
      rw [show x.primeFactors \ T = x.primeFactors \ y.primeFactors by ext; simp [T]] at e
      exact e
    have h : T ⊆ y.primeFactors := Finset.inter_subset_right
    have e := (Finset.prod_sdiff (f:=f) h).symm
    rw [show y.primeFactors \ T = y.primeFactors \ x.primeFactors by ext; simp [T]] at e
    exact e

  obtain ⟨c,hc,ha,hb⟩ := cancelRatio (σ 1 n) n
  constructor
  · rintro ⟨ho,hp⟩
    have h : σ 1 n = 2*n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
    have h2 : 2 ∉ n.primeFactors :=
      fun hd => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hd).2.1)
    have hset : (σ 1 n).primeFactors = insert 2 n.primeFactors := by
      rw [h,Nat.primeFactors_mul (by decide) hn.ne',Nat.prime_two.primeFactors]
      simp
    rw [hset,show insert 2 n.primeFactors \ n.primeFactors = {2} by ext; simp; grind,
      show n.primeFactors \ insert 2 n.primeFactors = ∅ by ext; simp; grind]
    norm_num
  intro h
  apply (signCriterion hn he).mpr
  rw [ha,hb,← mul_assoc,h,sub_self,mul_zero]

theorem onlyTwo {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
    Odd n ∧ n.Perfect ↔ (σ 1 n).primeFactors \ n.primeFactors = {2} ∧
      n.primeFactors \ (σ 1 n).primeFactors = ∅ := by
  constructor
  · rintro ⟨ho,hp⟩
    have h : σ 1 n = 2*n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
    have h2 : 2 ∉ n.primeFactors :=
      fun hd => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hd).2.1)
    rw [h,Nat.primeFactors_mul (by decide) hn.ne',Nat.prime_two.primeFactors]
    constructor <;> ext <;> simp <;> grind
  rintro ⟨ha,hb⟩
  apply (supportCriterion hn he).mpr
  rw [ha,hb]
  norm_num

end SupportGap

namespace TwoPower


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


theorem noDouble {x y : ℕ} (hx : 0 < x) (h4 : 4 ∣ x) (hxy : x ∣ y)
    (hy : y=x ∨ 2*x ∣ y) (hy0 : 0 < y)
    (h : 1 ≡ (x-1)*(y-1) [MOD 4*x]) : False := by
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  rw [Nat.cast_one,Nat.cast_mul,Nat.cast_sub (show 1 ≤ x from hx),
    Nat.cast_sub (show 1 ≤ y from hy0),Nat.cast_one] at hh
  have hz : (x:ZMod (4*x))*y = 0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,mul_comm 4]
    exact Nat.mul_dvd_mul (dvd_refl _) (h4.trans hxy)
  have hd : 4*x ∣ x+y := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add]
    calc
      _ = (x:ZMod (4*x))*y + 1 - ((x:ZMod (4*x))-1)*(y-1) := by ring
      _ = 0 := by rw [hz,zero_add,← hh,sub_self]
  rcases hy with rfl|h2
  · have := Nat.le_of_dvd (by omega) hd
    omega
  have h3 : 2*x ∣ x+y := dvd_trans (Nat.mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl x)) hd
  have := Nat.le_of_dvd hx ((Nat.dvd_add_left h2).mp h3)
  omega

theorem dyadic {a b k : ℕ} (hk : 0 < k)
    (h : 2^(a*k+1)-1 ≡ (2^(k+1)-1)*(2^(b*k+1)-1) [MOD 2^(k+3)]) :
    a=1 ∧ b=0 := by
  have h4 : 4 ∣ (2:ℕ)^(k+1) := pow_dvd_pow 2 (by omega : 2 ≤ k+1)
  have ht := h.of_dvd (show 4 ∣ (2:ℕ)^(k+3) from pow_dvd_pow 2 (by omega : 2 ≤ k+3))
  change (2^(a*k+1)-1)%4 = ((2^(k+1)-1)*(2^(b*k+1)-1))%4 at ht
  rw [Nat.mul_mod] at ht
  have h0 : 0 < (2:ℕ)^(k+1) := by positivity
  have hm : ((2:ℕ)^(k+1)-1)%4 = 3 := by omega
  rw [hm] at ht
  by_cases hb : b=0
  · rw [hb,zero_mul,zero_add,pow_one,show 2-1=1 by decide,mul_one] at h
    have ha : a ≠ 0 := by intro h;rw [h,hb] at ht;norm_num at ht
    refine ⟨?_,hb⟩
    by_contra! ha1
    have hle : k+2 ≤ a*k+1 := by
      have hh := Nat.mul_le_mul_right k (by omega : 2 ≤ a)
      omega
    have hd := h.of_dvd (pow_dvd_pow 2 (show k+2 ≤ k+3 by omega))
    have h' := hd.add_right 1
    rw [Nat.sub_add_cancel (show 1 ≤ (2:ℕ)^(a*k+1) by exact Nat.succ_le_of_lt (by positivity)),
      Nat.sub_add_cancel h0] at h'
    have he : (2:ℕ)^(k+2) ∣ 2^(k+1) := Nat.modEq_zero_iff_dvd.mp
      (h'.symm.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 hle)))
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ))
      (by omega : k+1 < k+2)).not_ge (Nat.le_of_dvd h0 he)
  have hb1 := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hb)
  have hy : 4 ∣ (2:ℕ)^(b*k+1) := pow_dvd_pow 2 (show 2 ≤ b*k+1 by omega)
  have hy0 : 0 < (2:ℕ)^(b*k+1) := by positivity
  have ha0 : a=0 := by
    by_contra h
    have h1 := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero h)
    have h2 := pow_dvd_pow 2 (show 2 ≤ a*k+1 by omega)
    have h3 : 0 < (2:ℕ)^(a*k+1) := by positivity
    omega
  rw [ha0,zero_mul,zero_add,pow_one,show 2-1=1 by decide,
    show (2:ℕ)^(k+3)=4*2^(k+1) by rw [show k+3=2+(k+1) by omega,pow_add];rfl] at h
  have hd : (2:ℕ)^(k+1) ∣ 2^(b*k+1) := pow_dvd_pow 2 (by omega)
  apply (noDouble h0 h4 hd _ hy0 h).elim
  by_cases h1 : b=1
  · left;rw [h1,one_mul]
  right
  rw [← pow_succ']
  have hh := Nat.mul_le_mul_right k (by omega : 2 ≤ b)
  exact pow_dvd_pow 2 (by omega)

theorem splitDyadic {a b u v s n k : ℕ} (_hk : 0 < k) (hu : Odd u) (hv : Odd v)
    (hs : s=2^a*u) (hn : n=2^b*v)
    (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k)) :
    (2^(a*k+1)-1)*σ 1 (u^k) = ((2^(k+1)-1)*(2^(b*k+1)-1))*σ 1 (v^k) := by
  rw [hs,hn,mul_pow,mul_pow,
    isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_two_left.mpr hu).pow_left _).pow _ _),
    isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_two_left.mpr hv).pow_left _).pow _ _),
    ← pow_mul,← pow_mul,sigma_two_pow,sigma_two_pow,← mul_assoc] at he
  exact he

theorem oddRight {n b v : ℕ} (hn : 0 < n) (hv : Odd v) (hx : n=2^b*v) :
    Odd (σ 1 (v^σ 0 n)) := by
  have h : Odd (σ 1 (n^σ 0 n)) := by
    rcases Nat.even_or_odd (σ 0 n) with ho|ho
    · obtain ⟨a,ha⟩ := ho
      rw [ha,← mul_two,pow_mul]
      exact (oddSigmaSquare (pow_ne_zero _ hn.ne')).2
    obtain ⟨z,hz⟩ := squareOfOddTau ho
    have hz0 : z ≠ 0 := fun h => by simp [hz,h] at hn
    rw [← pow_two] at hz
    have ht : n^σ 0 n = (z^σ 0 n)^2 :=
      (congrArg (fun v => v^σ 0 n) hz).trans (pow_right_comm _ _ _)
    rw [ht]
    exact (oddSigmaSquare (pow_ne_zero _ hz0)).2
  have ht := (congrArg (fun x : ℕ => x^σ 0 n) hx).trans (mul_pow _ _ _)
  change n^σ 0 n = (2^b)^σ 0 n*v^σ 0 n at ht
  rw [ht,isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_two_left.mpr hv).pow_left b).pow _ _),Nat.odd_mul] at h
  exact h.2

theorem oddTest {n a b u v : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
    (hu : Odd u) (hv : Odd v) (hs : σ 1 n=2^a*u) (hx : n=2^b*v) :
    (σ 1 (u^σ 0 n) ≡ σ 1 (v^σ 0 n) [MOD 2^(σ 0 n+3)]) ↔ a=1 ∧ b=0 := by
  rw [prod_divisors_sq] at he
  have hk := sigma_pos 0 n hn.ne'
  have h := splitDyadic hk hu hv hs hx he
  constructor
  · intro hl
    have hco := ((Nat.coprime_two_left.mpr (oddRight hn hv hx)).pow_left (σ 0 n+3))
    apply dyadic hk
    apply Nat.ModEq.cancel_right_of_coprime hco.gcd_eq_one
    exact (hl.mul_left (2^(a*σ 0 n+1)-1)).symm.trans (by rw [h])
  rintro ⟨rfl,rfl⟩
  rw [one_mul,zero_mul,zero_add,pow_one,show 2-1=1 by decide,mul_one] at h
  have hm : 0 < (2:ℕ)^(σ 0 n+1)-1 :=
    Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (Nat.succ_ne_zero _))
  rw [Nat.eq_of_mul_eq_mul_left hm h]

theorem oddPartCriterion {n a b u v : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
    (hu : Odd u) (hv : Odd v) (hs : σ 1 n=2^a*u) (hx : n=2^b*v) :
    Odd n ∧ n.Perfect ↔ u.primeFactors = v.primeFactors ∧
      (σ 1 (u^σ 0 n) ≡ σ 1 (v^σ 0 n) [MOD 2^(σ 0 n+3)]) := by
  rw [oddTest hn he hu hv hs hx]
  constructor
  · rintro ⟨ho,hp⟩
    have hb : b=0 := by
      by_contra h
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
        (by rw [hx];exact dvd_mul_of_dvd_left (dvd_pow_self _ h) _))
    have hn' : n=v := by simpa [hb] using hx
    have ht : σ 1 n = 2*n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
    have ha : a=1 := by
      have hu' := Nat.odd_iff.mp hu
      have hv' := Nat.odd_iff.mp ho
      rw [ht] at hs
      by_cases h : a=0
      · rw [h,pow_zero,one_mul] at hs;omega
      by_contra h1
      have hd : 4 ∣ 2*n := by
        rw [hs]
        exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ a)) _
      omega
    rw [ht,ha,pow_one,hn'] at hs
    exact ⟨by rw [Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hs],ha,hb⟩
  rintro ⟨hpf,rfl,rfl⟩
  rw [pow_zero,one_mul] at hx
  rw [pow_one] at hs
  have hu0 : u ≠ 0 := by intro h;simp [h] at hu
  have h2 : 2 ∉ v.primeFactors :=
    fun hd => Nat.not_even_iff_odd.mpr hv (even_iff_two_dvd.mpr (Nat.mem_primeFactors.mp hd).2.1)
  apply (SupportGap.onlyTwo hn he).mpr
  rw [hs,hx,Nat.primeFactors_mul (by decide) hu0,Nat.prime_two.primeFactors,hpf]
  constructor <;> ext <;> simp <;> grind

end TwoPower

namespace OrderGap

theorem blockSum (p t m : ℕ) :
    (∑ i ∈ Finset.range (t*m), p^i) =
      (∑ i ∈ Finset.range m, (p^t)^i) * (∑ i ∈ Finset.range t, p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => (p^t)^i)]
    simp_rw [pow_add p (t*m)]
    rw [← Finset.mul_sum, add_mul, pow_mul]

theorem rows {x k : ℕ} (hx : 0 < x) (U : Finset ℕ) (hpr : ∀ p ∈ U, Nat.Prime p) (hU : x.primeFactors ⊆ U) :
    σ 1 (x^k) = ∏ p ∈ U, σ 1 (p^(x.factorization p*k)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a = 0
    · simp [ha]
    have hpU := hU (Nat.mem_primeFactors.mpr ⟨hp,dvd_pow_self _ ha,pow_ne_zero _ hp.ne_zero⟩)
    rw [Finset.prod_eq_single_of_mem p hpU]
    · rw [← pow_mul,Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,
        Finsupp.single_eq_same,smul_eq_mul,mul_one]
    intro r _ hr
    rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization,Finsupp.single_eq_of_ne hr]
    simp
  | coprime a b ha hb hc ia ib =>
    have hU' := hU
    rw [Nat.primeFactors_mul (by omega) (by omega)] at hU'
    have hA : a.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_left hU'
    have hB : b.primeFactors ⊆ U := Finset.Subset.trans Finset.subset_union_right hU'
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      ia (by omega) hA,ib (by omega) hB,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro p hpU
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
    have hp := hpr p hpU
    by_cases hd : p ∣ a
    · have hh := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
      simp [Nat.factorization_eq_zero_of_not_dvd hh]
    simp [Nat.factorization_eq_zero_of_not_dvd hd]

theorem subtractBoth (a b d : ℕ) : a.gcd (b+d*a) = a.gcd b := by
  have h : ∀ c : ℕ, c ∣ a → (c ∣ b+d*a ↔ c ∣ b) := by
    intro c hc
    exact Nat.dvd_add_left (dvd_mul_of_dvd_right hc d)
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((h _ (Nat.gcd_dvd_left _ _)).mp
      (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((h _ (Nat.gcd_dvd_left _ _)).mpr
    (Nat.gcd_dvd_right _ _))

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


theorem strictGrowth (n m : ℕ) (hn : n ≠ 0) (hm1 : 1 < m) :
    m * σ 1 n < σ 1 (n * m) := by
  have hm : m ≠ 0 := by omega
  let e : ℕ ↪ ℕ := ⟨(m * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h⟩
  have hsubset : n.divisors.map e ⊆ (n * m).divisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ha
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hn hm⟩
    rw [mul_comm n m]
    exact Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd)
  calc
    m * σ 1 n = ∑ d ∈ n.divisors.map e, d := by
      simp only [sigma_one_apply, Finset.mul_sum, Finset.sum_map]
      rfl
    _ < σ 1 (n * m) := by
      have hh : 1 ∉ n.divisors.map e := by
        intro h
        obtain ⟨d,_,hd⟩ := Finset.mem_map.mp h
        change m*d=1 at hd
        have := Nat.eq_one_of_dvd_one (show m ∣ 1 from ⟨d,hd.symm⟩)
        omega
      have hi : insert 1 (n.divisors.map e) ⊆ (n*m).divisors :=
        Finset.insert_subset (Nat.mem_divisors.mpr ⟨one_dvd _,mul_ne_zero hn hm⟩) hsubset
      rw [sigma_one_apply]
      apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset (f:=fun d => d) hi)
      rw [Finset.sum_insert hh]
      omega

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

theorem threeLower {k : ℕ} (hk : 0 < k) : 2^(k+1)-1 ≤ (3:ℕ)^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ 2 (k+1),pow_succ 3]
    have : 0 < (3:ℕ)^k := by positivity
    omega

theorem divides {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
    (hd : n ∣ σ 1 n) : Odd n ∧ n.Perfect := by
  rw [prod_divisors_sq] at he
  have hk := sigma_pos 0 n hn.ne'
  have hn1 := sigma_pos 1 (n^σ 0 n) (pow_ne_zero _ hn.ne')
  have hs := sigma_pos 1 n hn.ne'
  obtain ⟨t,ht⟩ := hd
  have tpos : 0 < t := Nat.pos_of_ne_zero (by intro h;simp [ht,h] at hs)
  have ht1 : t ≠ 1 := by
    intro h
    rw [ht,h,mul_one] at he
    have h' := Nat.eq_of_mul_eq_mul_right hn1 ((one_mul _).trans he)
    have hu := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hk.ne'
    rw [pow_succ] at h'
    omega
  have hlt := strictGrowth (n^σ 0 n) (t^σ 0 n) (pow_ne_zero _ hn.ne')
    (one_lt_pow₀ (show 1 < t by omega) hk.ne')
  rw [← mul_pow,← ht,he] at hlt
  have hm := (Nat.mul_lt_mul_right hn1).mp hlt
  have ht2 : t=2 := by
    by_contra h
    exact hm.not_ge ((threeLower hk).trans (Nat.pow_le_pow_left (by omega : 3 ≤ t) _))
  rw [ht2,mul_comm] at ht
  rw [ht] at he
  exact ⟨odd_of_perfect_identity hn hk he,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mpr (by rwa [← sigma_one_apply])⟩

theorem countDvd {n p : ℕ} (hn : 0 < n) :
    n.factorization p + 1 ∣ σ 0 n := by
  by_cases hp : p ∈ n.primeFactors
  · rw [sigma_zero_apply,Nat.card_divisors hn.ne']
    exact Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp
  have hf : n.factorization p = 0 := by
    by_contra h
    exact hp (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff])
  simp [hf]

theorem avoidRow {p q t : ℕ} (hq : q.Prime) (ht : 0 < t)
    (hcop : t.Coprime (q * (q-1))) : ¬ q ∣ ∑ j ∈ Finset.range t, p ^ j := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro hd
  have hz : (∑ j ∈ Finset.range t, (p : ZMod q) ^ j) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range t, p ^ j) q).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hp : (p : ZMod q) ^ t = 1 := by
    have hh := geom_sum_mul (p : ZMod q) t
    rw [hz, zero_mul] at hh
    exact sub_eq_zero.mp hh.symm
  have hu : (p : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow ht.ne'] at hp
    exact zero_ne_one hp
  have hf := ZMod.pow_card_sub_one_eq_one hu
  have hord : orderOf (p : ZMod q) ∣ Nat.gcd t (q-1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hp) (orderOf_dvd_of_pow_eq_one hf)
  rw [(Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hcop).gcd_eq_one] at hord
  have hp1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord)
  rw [hp1] at hz
  have htq : q ∣ t := (ZMod.natCast_eq_zero_iff t q).mp (by simpa using hz)
  exact (hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hcop).symm) htq

theorem doubleRow (q b j : ℕ) :
    ∃ c : ℕ, 2*(∑ i ∈ Finset.range (j+1), (1+q*b)^i) =
      (j+1)*(2+j*q*b)+q^2*c := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(1+q*b)+(j+1)*j*b^2,?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,pow_zero,mul_add,← mul_assoc,hc]
    ring

theorem stripPrimeLength {q p : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ ∑ i ∈ Finset.range q, p^i) :
    ∃ z : ℕ, q.Coprime z ∧ (∑ i ∈ Finset.range q, p^i) = q*z := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (∑ j ∈ Finset.range q, (p : ZMod q) ^ j) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range q, p ^ j) q).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hp : (p:ZMod q) = 1 := by
    have h := geom_sum_mul (p:ZMod q) q
    rw [hz,zero_mul,ZMod.pow_card] at h
    exact sub_eq_zero.mp h.symm
  have hv := congrArg ZMod.val hp
  rw [ZMod.val_natCast,ZMod.val_one] at hv
  let b := p/q
  have hpb : p=1+q*b := by rw [← hv];exact (Nat.mod_add_div _ _).symm
  obtain ⟨z,hz'⟩ := hd
  refine ⟨z,hq.coprime_iff_not_dvd.mpr ?_,hz'⟩
  obtain ⟨c,hc⟩ := doubleRow q b (q-1)
  rw [Nat.sub_add_cancel hq.one_lt.le,← hpb,hz'] at hc
  have hh : 2*z=2+q*((q-1)*b+c) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = 2*(q*z) := by ring
      _ = _ := hc.trans (by ring)
  intro hd'
  have hh' := dvd_mul_of_dvd_right hd' 2
  rw [hh] at hh'
  have ht : q ∣ 2 := (Nat.dvd_add_left (dvd_mul_right q _)).mp hh'
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  rw [Nat.odd_iff] at ho
  omega

theorem nearDivisor {q p t : ℕ} (hq : q.Prime) (ho : Odd q) (ht : 0 < t)
    (hc : (p:ZMod q) = 1) :
    ∃ d y : ℕ, d ∣ t ∧ q.Coprime y ∧ (∑ i ∈ Finset.range t, p^i) = d*y := by
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases hd : q ∣ t
    · obtain ⟨j,hj⟩ := hd
      have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [hj,h,mul_zero] at ht;omega)
      have hjt : j < t := by rw [hj];exact lt_mul_of_one_lt_left hj0 hq.one_lt
      have hcj : (↑(p^q):ZMod q) = 1 := by rw [Nat.cast_pow,hc,one_pow]
      obtain ⟨d,y,hd,hy,he⟩ := ih j hjt (p:=p^q) hj0 hcj
      rw [hj,blockSum,he]
      by_cases hv : q ∣ ∑ i ∈ Finset.range q, p^i
      · obtain ⟨z,hz,hz'⟩ := stripPrimeLength hq ho hv
        refine ⟨q*d,y*z,Nat.mul_dvd_mul (dvd_refl q) hd,hy.mul_right hz,?_⟩
        rw [hz'];ring
      exact ⟨d,y*(∑ i ∈ Finset.range q, p^i),hd.trans (dvd_mul_left j q),
        hy.mul_right (hq.coprime_iff_not_dvd.mpr hv),mul_assoc _ _ _⟩
    refine ⟨1,_,one_dvd _,hq.coprime_iff_not_dvd.mpr ?_,(one_mul _).symm⟩
    intro h
    apply hd
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    simpa [Nat.cast_sum,hc] using h

theorem overflows {q H L z : ℕ} (hH : 0 < H) (hq : q.Prime)
    (hr : q ∣ H / H.gcd L) (hz : q.Coprime z) (hd : H ∣ L*z) : False := by
  have hg : 0 < H.gcd L := Nat.gcd_pos_of_pos_left _ hH
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h : H / H.gcd L ∣ L / H.gcd L * z := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hd
  exact hq.coprime_iff_not_dvd.mp hz (hr.trans (hc.dvd_of_dvd_mul_left h))

theorem outside {H L : ℕ} (hL : 0 < L) (h : L < H) :
    1 < H / H.gcd L ∧ H ≤ (H / H.gcd L)*L := by
  have hh : H ≤ (H / H.gcd L)*L := by
    calc
      H = H / H.gcd L * H.gcd L := (Nat.div_mul_cancel (Nat.gcd_dvd_left H L)).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd hL (Nat.gcd_dvd_right _ _))
  refine ⟨?_,hh⟩
  by_contra! hx
  have := hh.trans (Nat.mul_le_mul_right L hx)
  rw [one_mul] at this
  exact h.not_ge this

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


theorem imageOdd {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n^σ 0 n)) :
    Odd (σ 0 (σ 1 n ^ σ 0 n)) := by
  have hs := sigma_pos 1 n hn.ne'
  rcases Nat.even_or_odd (σ 0 n) with h|h
  · obtain ⟨b,hb⟩ := h
    rw [hb,← mul_two,pow_mul]
    exact (oddSigmaSquare (pow_ne_zero _ hs.ne')).1
  obtain ⟨x,hx⟩ := squareOfOddTau h
  have hx0 : x ≠ 0 := by intro hh;simp [hx,hh] at hn
  rw [← pow_two] at hx
  have hso : Odd (σ 1 n) := by rw [hx];exact (oddSigmaSquare hx0).2
  apply (oddSigmaOddBase hso.pow).mp
  rw [he,Nat.odd_mul]
  constructor
  · rw [pow_succ,Nat.odd_iff]
    have : 0 < (2:ℕ)^(σ 0 n) := by positivity
    omega
  rw [hx,pow_right_comm]
  exact (oddSigmaSquare (pow_ne_zero _ hx0)).2

theorem twice (i : ℕ) : 2*i ≤ 2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have hp : 1 ≤ (2:ℕ)^i := Nat.succ_le_of_lt (by positivity)
      by_cases h0 : i=0
      · subst i;decide
      omega

theorem sumUpper (x k : ℕ) (hx : 0 < x) : σ 1 (x^k) ≤ (σ 0 x)*x^k := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p a hp =>
    by_cases ha : a=0
    · simp [ha]
    rw [← pow_mul,sigma_zero_apply_prime_pow hp]
    apply le_trans _ (Nat.mul_le_mul_right (p^(a*k)) (show 2 ≤ a+1 by omega))
    rw [sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul_add (p-1) (a*k+1)
    rw [Nat.sub_add_cancel hp.one_lt.le,pow_succ] at h
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hp.one_lt)
    have := hp.two_le
    have hle := Nat.mul_le_mul_left (p^(a*k)) hp.two_le
    zify [hp.one_lt.le] at h hle ⊢
    nlinarith
  | coprime a b ha hb hc ia ib =>
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow _ _),
      isMultiplicative_sigma.map_mul_of_coprime hc,mul_mul_mul_comm]
    exact Nat.mul_le_mul (ia (by omega)) (ib (by omega))

theorem boundBase {n k s : ℕ} (hn : 0 < n) (hs : 0 < s) (hk : k=σ 0 n)
    (he : σ 1 (s^k) = (2^(k+1)-1)*σ 1 (n^k)) : s ≤ 4*n := by
  have hk0 : 0 < k := by rw [hk];exact sigma_pos 0 n hn.ne'
  have hx : s^k ≤ σ 1 (s^k) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f:=fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl _,pow_ne_zero _ hs.ne'⟩)
  have hlt : s^k ≤ (4*n)^k := by
    calc
      _ ≤ σ 1 (s^k) := hx
      _ = _ := he
      _ ≤ 2^(k+1)*((σ 0 n)*n^k) := Nat.mul_le_mul (Nat.sub_le _ _) (sumUpper n k hn)
      _ = 2^k*(2*k)*n^k := by rw [← hk,pow_succ];ring
      _ ≤ 2^k*2^k*n^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (twice k))
      _ = _ := by rw [← mul_pow,← mul_pow,show (2:ℕ)*2=4 by decide]
  exact le_of_not_gt fun h => hlt.not_gt (Nat.pow_lt_pow_left h hk0.ne')

theorem singleBudget {a b k c p : ℕ} (hp : Nat.Prime p) (_hk : 0 < k)
    (hc : k*k+1 ≤ 2^c) (h : b < a) (hb : b < k) :
    a*k+1 ≤ (p^(a-b))^c := by
  have hg (d : ℕ) : d*(k*k)+1 ≤ (k*k+1)^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Nat.succ_mul]
      have h0 : 1 ≤ (k*k+1)^d := Nat.succ_le_of_lt (by positivity)
      nlinarith [Nat.mul_le_mul_right (k*k) h0]
  have ha : a ≤ (a-b)*k := by
    have hl := Nat.mul_le_mul_left (a-b) (show b+1 ≤ k from hb)
    rw [Nat.mul_add,mul_one] at hl
    have := Nat.le_mul_of_pos_left b (Nat.sub_pos_of_lt h)
    omega
  have hle := Nat.add_le_add_right (Nat.mul_le_mul_right k ha) 1
  rw [mul_assoc] at hle
  rw [pow_right_comm]
  exact hle.trans ((hg _).trans (Nat.pow_le_pow_left (hc.trans (Nat.pow_le_pow_left hp.two_le _)) _))

theorem cofactorSize {x y : ℕ} (hx : 0 < x) (_hy : 0 < y)
    (hd : ¬ x ∣ y) (h : y ≤ 4*x) :
    2 ≤ x/x.gcd y ∧ y/y.gcd x ≤ (x/x.gcd y)^3 := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have he : g*(x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he' : g*(y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h2 : 2 ≤ x/g := by
    by_contra! h
    have hl : ∀ t : ℕ, t < 2 → t=0 ∨ t=1 := by omega
    rcases hl (x/g) h with ht|ht
    · rw [ht,mul_zero] at he;omega
    rw [ht,mul_one] at he
    exact hd (he ▸ (show g ∣ y from Nat.gcd_dvd_right _ _))
  refine ⟨h2,?_⟩
  rw [Nat.gcd_comm y x]
  have hh : y/g ≤ 4*(x/g) := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [he',mul_left_comm,he];exact h
  exact hh.trans (by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 4 ≤ (x/g)^2 by nlinarith))

theorem budget {k : ℕ} (hk : 48 ≤ k) : k*k+1 ≤ 2^(k/4) := by
  have h (t : ℕ) (ht : 12 ≤ t) : 16*(t+1)^2 ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hle : k+1 ≤ 4*(k/4+1) := by omega
  apply le_trans _ (h (k/4) (by omega))
  nlinarith [Nat.pow_le_pow_left hle 2]

theorem lengthOdd {x : ℕ} (hx : 0 < x) (p : ℕ) :
    Odd (x.factorization p * σ 0 x + 1) := by
  apply Nat.odd_iff.mpr
  rw [Nat.add_mod,Nat.mul_mod]
  rcases Nat.even_or_odd (σ 0 x) with h|h
  · rw [Nat.even_iff] at h
    simp [h]
  have hh := h.of_dvd_nat (countDvd (p:=p) hx)
  rw [Nat.odd_iff] at h hh
  rw [h,mul_one]
  omega

/- In any counterexample with divisor count at least 48, a large divisor R
of the input divisor sum at exponent k has the following property. Every
prime factor of R witnesses nontrivial orders at two distinct bases, one
losing exponent and the other gaining it. The same R works for every c. -/
set_option maxHeartbeats 3200000 in
theorem pairedOrders {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
    (hbad : ¬(Odd n ∧ n.Perfect)) (h48 : 48 ≤ σ 0 n) :
    let s := σ 1 n
    let k := σ 0 n
    2 ≤ n/n.gcd s ∧ ∃ R : ℕ, 1 < R ∧ R ∣ σ 1 (n^k) ∧
      (∀ c : ℕ, k*k+1 ≤ 2^c → 4*c ≤ k → (n/n.gcd s)^(k-4*c) < R) ∧
      ∀ q : ℕ, q.Prime → q ∣ R → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧
        s.factorization p < n.factorization p ∧ n.factorization r < s.factorization r ∧
        1 < orderOf (p:ZMod q) ∧ orderOf (p:ZMod q) ∣ n.factorization p*k+1 ∧
        orderOf (p:ZMod q) ∣ q-1 ∧
        1 < orderOf (r:ZMod q) ∧ orderOf (r:ZMod q) ∣ s.factorization r*k+1 ∧
        orderOf (r:ZMod q) ∣ q-1 := by
  let block (p k : ℕ) : ℕ := ∑ i ∈ Finset.range k, p^i

  have shift (p a d : ℕ) : block p (d+a) = block p d + p^d * block p a := by
    unfold block
    rw [Finset.sum_range_add,Finset.mul_sum]
    simp_rw [pow_add]

  have meet (p a b : ℕ) : (block p a).gcd (block p b) = block p (a.gcd b) := by
    induction hm : a+b using Nat.strong_induction_on generalizing a b with
    | h m ih =>
      have hle (i j : ℕ) (hij : i ≤ j) (hijm : i+j=m) :
          (block p i).gcd (block p j) = block p (i.gcd j) := by
        by_cases h0 : i=0
        · simp [h0,block]
        let d := j-i
        have hd : j=d+i := by unfold d; omega
        have ht := ih (i+d) (by omega) i d rfl
        have he : i.gcd (d+i) = i.gcd d := by simp
        rw [hd,shift,subtractBoth,he,ht]
      rcases le_total a b with h|h
      · exact hle a b h hm
      rw [Nat.gcd_comm,Nat.gcd_comm a b]
      exact hle b a h (by omega)

  let row (k p a : ℕ) : ℕ := block p (a*k+1)
  let loss (k p a b : ℕ) : ℕ := block p ((a*k+1).gcd (b*k+1))
  let part (k p a b : ℕ) : ℕ := row k p a / loss k p a b

  have rowPos (k p a : ℕ) : 0 < row k p a := by
    unfold row block
    apply Finset.sum_pos'
    · intros;omega
    exact ⟨0,Finset.mem_range.mpr (by omega),by simp⟩

  have lossGcd (k p a b : ℕ) :
      loss k p a b = (row k p a).gcd (row k p b) := (meet p _ _).symm

  have rowSplit (k p a b : ℕ) : row k p a = loss k p a b * part k p a b := by
    unfold part
    rw [lossGcd,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

  have lossPos (k p a b : ℕ) : 0 < loss k p a b := by
    rw [lossGcd]
    exact Nat.gcd_pos_of_pos_left _ (rowPos _ _ _)

  have partPos (k p a b : ℕ) : 0 < part k p a b := by
    have h := rowPos k p a
    rw [rowSplit k p a b] at h
    exact Nat.pos_of_mul_pos_left h

  let leftPart (s n k p : ℕ) := part k p (s.factorization p) (n.factorization p)

  let rising (U : Finset ℕ) (x y k : ℕ) : ℕ :=
    ∏ p ∈ U.filter (fun r => y.factorization r < x.factorization r), leftPart x y k p

  have pack {x y k : ℕ} (hx : 0 < x) (hy : 0 < y)
      (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) (hX : x.primeFactors ⊆ U) :
      σ 1 (x^k) ∣ σ 1 ((x.gcd y)^k) * rising U x y k := by
    have hg : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ hx
    have hG : (x.gcd y).primeFactors ⊆ U := by
      intro p hp
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact hX (Nat.mem_primeFactors.mpr ⟨hpr,hd.trans (Nat.gcd_dvd_left _ _),hx.ne'⟩)
    unfold rising
    rw [rows hx U hu hX,rows hg U hu hG,Finset.prod_filter,← Finset.prod_mul_distrib]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := hu p hp
    rw [sigma_one_apply_prime_pow hpr,sigma_one_apply_prime_pow hpr,
      Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply]
    change row k p (x.factorization p) ∣ row k p (min (x.factorization p) (y.factorization p)) *
      (if y.factorization p < x.factorization p then leftPart x y k p else 1)
    split
    · next h =>
        rw [min_eq_right h.le]
        unfold leftPart
        conv_lhs => rw [rowSplit k p (x.factorization p) (y.factorization p)]
        apply Nat.mul_dvd_mul _ (dvd_refl _)
        rw [lossGcd]
        exact Nat.gcd_dvd_right _ _
    next h =>
      rw [min_eq_left (le_of_not_gt h),mul_one]

  have collision {x y k : ℕ} (hx : 0 < x) (hy : 0 < y) (hk : 0 < k)
      (he : σ 1 (x^k) ∣ σ 1 (y^k)) (hne : ¬ x ∣ y) :
      let U := x.primeFactors ∪ y.primeFactors
      (x / x.gcd y)^k < (rising U x y k).gcd (rising U y x k) := by
    intro U
    have hu : ∀ p ∈ U, Nat.Prime p := fun _ hp =>
      (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    let g := x.gcd y
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
    have hxg : g * (x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgt : 1 < x/g := by
      by_contra! h
      have hsmall : ∀ t : ℕ, t ≤ 1 → t=0 ∨ t=1 := by omega
      have hh := hsmall (x/g) h
      rcases hh with h|h
      · rw [h,mul_zero] at hxg;omega
      rw [h,mul_one] at hxg
      exact hne (hxg ▸ (show g ∣ y from Nat.gcd_dvd_right _ _))
    have h1 := pack (k:=k) hx hy U hu Finset.subset_union_left
    have h2 := he.trans (pack hy hx U hu Finset.subset_union_right)
    rw [Nat.gcd_comm y x] at h2
    have hd := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_left] at hd
    have ht := strictGrowth (g^k) ((x/g)^k) (pow_ne_zero _ hg.ne') (one_lt_pow₀ hgt hk.ne')
    rw [← mul_pow,hxg,mul_comm] at ht
    have hpos := sigma_pos 1 (g^k) (pow_ne_zero _ hg.ne')
    have hr : 0 < rising U x y k := Finset.prod_pos fun _ _ => partPos _ _ _ _
    have htot := Nat.mul_pos hpos (Nat.gcd_pos_of_pos_left (rising U y x k) hr)
    exact (Nat.mul_lt_mul_left hpos).mp (ht.trans_le (Nat.le_of_dvd htot hd))

  have criterion {n : ℕ} (hn : 0 < n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2)) :
      let s := σ 1 n
      let k := σ 0 n
      let U := n.primeFactors ∪ s.primeFactors
      Odd n ∧ n.Perfect ↔
        (rising U n s k).gcd (rising U s n k) ≤ (n / n.gcd s)^k := by
    intro s k U
    constructor
    · rintro ⟨_,hp⟩
      have hs : s = 2*n := by
        simp only [s,sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn).mp hp
      have hlow : rising U n s k = 1 := by
        have hh : U.filter (fun p => s.factorization p < n.factorization p) = ∅ := by
          ext p
          simp [hs,Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne',Finsupp.add_apply]
        unfold rising
        rw [hh,Finset.prod_empty]
      have hg : n.gcd s = n := Nat.gcd_eq_left (by rw [hs]; exact dvd_mul_left _ _)
      simp [hlow,hg,Nat.div_self hn]
    intro h
    apply divides hn he
    by_contra hd
    rw [prod_divisors_sq] at he
    have hv : σ 1 (n^k) ∣ σ 1 (s^k) := by
      change σ 1 (n^σ 0 n) ∣ σ 1 (σ 1 n^σ 0 n)
      rw [he]
      exact dvd_mul_left _ _
    exact (collision hn (sigma_pos 1 n hn.ne') (sigma_pos 0 n hn.ne') hv hd).not_ge h

  have partDvd (k p a b : ℕ) : part k p a b ∣ row k p a :=
    ⟨loss k p a b, (rowSplit k p a b).trans (mul_comm _ _)⟩

  let down (x y : ℕ) :=
    (x.primeFactors ∪ y.primeFactors).filter (fun p => y.factorization p < x.factorization p)

  let lengths (x k : ℕ) (T : Finset ℕ) := ∏ p ∈ T, (x.factorization p*k+1)

  have dropped {x y p : ℕ} (hx : 0 < x) (hy : 0 < y) (hp : p ∈ down x y) :
      p.Prime ∧ p ∣ x / x.gcd y := by
    obtain ⟨h,hlt⟩ := Finset.mem_filter.mp hp
    have hpr : Nat.Prime p :=
      (Finset.mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    refine ⟨hpr,?_⟩
    by_contra hn
    have hg : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ hx
    have he : x.gcd y * (x/x.gcd y) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hu : x / x.gcd y ≠ 0 := by intro hd;rw [hd,mul_zero] at he;omega
    have hf := congrArg (fun z : ℕ => z.factorization p) he
    change (x.gcd y * (x/x.gcd y)).factorization p = x.factorization p at hf
    rw [Nat.factorization_mul hg.ne' hu,Finsupp.add_apply,Nat.factorization_gcd hx.ne' hy.ne',
      Finsupp.inf_apply,Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hf
    exact hlt.not_ge (hf.symm.trans_le (min_le_right _ _))

  have rowCover {x y q p k : ℕ} (ho' : Odd (x.factorization p*k+1)) (hq : q.Prime)
      (hc : q ∣ leftPart x y k p → (p:ZMod q) = 1) :
      ∃ z : ℕ, q.Coprime z ∧ leftPart x y k p ∣
        (x.factorization p*k+1)*z := by
    by_cases h : q ∣ leftPart x y k p
    · have hd := h.trans (partDvd k p (x.factorization p) (y.factorization p))
      rcases hq.eq_two_or_odd with h2|ho
      · subst q
        have hh := ho'
        have ht : (x.factorization p*k+1).Coprime (2*(2-1)) := by
          simpa using (Nat.coprime_two_right.mpr hh)
        exact (avoidRow Nat.prime_two (Nat.succ_pos _) ht hd).elim
      obtain ⟨d,z,hdt,hz,he⟩ := nearDivisor hq (Nat.odd_iff.mpr ho) (Nat.succ_pos (x.factorization p*k)) (hc h)
      refine ⟨z,hz,(partDvd k p (x.factorization p) (y.factorization p)).trans ?_⟩
      unfold row block
      rw [he]
      exact Nat.mul_dvd_mul hdt (dvd_refl _)
    exact ⟨_,hq.coprime_iff_not_dvd.mpr h,dvd_mul_left _ _⟩

  have productCover {x y q k : ℕ} (ho : ∀ p, Odd (x.factorization p*k+1)) (hq : q.Prime) (T : Finset ℕ)
      (hc : ∀ p ∈ T, q ∣ leftPart x y k p → (p:ZMod q) = 1) :
      ∃ z : ℕ, q.Coprime z ∧ (∏ p ∈ T, leftPart x y k p) ∣ lengths x k T*z := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp⟩
    | @insert p T hp ih =>
      obtain ⟨z,hz,hd⟩ := ih fun _ h => hc _ (Finset.mem_insert_of_mem h)
      obtain ⟨w,hw,he⟩ := rowCover (y:=y) (ho p) hq (hc p (Finset.mem_insert_self _ _))
      refine ⟨w*z,hw.mul_right hz,?_⟩
      unfold lengths at hd ⊢
      rw [Finset.prod_insert hp,Finset.prod_insert hp,mul_mul_mul_comm]
      exact Nat.mul_dvd_mul he hd

  have nontrivial {x y q p k : ℕ} (hq : q.Prime) (h : q ∣ leftPart x y k p)
      (hne : (p:ZMod q) ≠ 1) :
      1 < orderOf (p:ZMod q) ∧ orderOf (p:ZMod q) ∣ x.factorization p * k + 1 ∧
        orderOf (p:ZMod q) ∣ q-1 := by
    let _ : Fact q.Prime := ⟨hq⟩
    let t := x.factorization p * k + 1
    have hd := h.trans (partDvd k p (x.factorization p) (y.factorization p))
    have hh : (∑ i ∈ Finset.range t, (p:ZMod q)^i) = 0 := by
      rw [← ZMod.natCast_eq_zero_iff] at hd
      simpa only [row,block,Nat.cast_sum,Nat.cast_pow] using hd
    have ht : (p:ZMod q)^t = 1 := by
      have h' := geom_sum_mul (p:ZMod q) t
      rw [hh,zero_mul] at h'
      exact sub_eq_zero.mp h'.symm
    have h0 : (p:ZMod q) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (show t ≠ 0 from Nat.succ_ne_zero _)] at ht
      exact zero_ne_one ht
    have hdiv := orderOf_dvd_of_pow_eq_one ht
    have hop := Nat.pos_of_dvd_of_pos hdiv (show 0 < t from Nat.succ_pos _)
    have ho : orderOf (p:ZMod q) ≠ 1 := fun ha => hne (orderOf_eq_one_iff.mp ha)
    exact ⟨by omega,hdiv,orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)⟩

  have orderWitness {x y k q H L : ℕ} (hq : q.Prime)
      (ho : ∀ p, Odd (x.factorization p*k+1)) (T : Finset ℕ)
      (hH : 0 < H) (hd : H ∣ ∏ p ∈ T, leftPart x y k p)
      (hl : lengths x k T ∣ L) (hr : q ∣ H / H.gcd L) :
      ∃ p ∈ T, q ∣ leftPart x y k p ∧ 1 < orderOf (p:ZMod q) ∧
        orderOf (p:ZMod q) ∣ x.factorization p*k+1 ∧ orderOf (p:ZMod q) ∣ q-1 := by
    by_contra! h
    have hc : ∀ p ∈ T, q ∣ leftPart x y k p → (p:ZMod q) = 1 := by
      intro p hp hv
      by_contra he
      obtain ⟨ha,hb,hc⟩ := nontrivial hq hv he
      exact h p hp hv ha hb hc
    obtain ⟨z,hz,hzd⟩ := productCover ho hq T hc
    exact overflows hH hq hr hz (hd.trans (hzd.trans (Nat.mul_dvd_mul hl (dvd_refl z))))

  have lengthsPos (x k : ℕ) (T : Finset ℕ) : 0 < lengths x k T :=
    Finset.prod_pos fun _ _ => Nat.succ_pos _

  have lengthsBound {x y k c : ℕ} (hx : 0 < x) (hy : 0 < y)
      (hk : 0 < k) (hc : k*k+1 ≤ 2^c)
      (hb : ∀ p ∈ down x y, y.factorization p < k) :
      lengths x k (down x y) ≤ (x / x.gcd y)^c := by
    let d := x / x.gcd y
    have he : x.gcd y*d=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hd : d ≠ 0 := by intro h;rw [h,mul_zero] at he;omega
    have ha : down x y ⊆ d.primeFactors := fun p hp => Nat.mem_primeFactors.mpr
      ⟨(dropped hx hy hp).1,(dropped hx hy hp).2,hd⟩
    have hh : (∏ p ∈ down x y, p^d.factorization p) ∣ d := by
      have r := Nat.prod_factorization_pow_eq_self hd
      rw [Nat.prod_factorization_eq_prod_primeFactors] at r
      have eq := (Finset.prod_sdiff (f:=fun p => p^d.factorization p) ha).trans r
      exact ⟨_,eq.symm.trans (mul_comm _ _)⟩
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hh) c)
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    have hh' := congrArg (fun z : ℕ => z.factorization p) he
    change (x.gcd y*d).factorization p = x.factorization p at hh'
    rw [Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ hx).ne' hd,Finsupp.add_apply,
      Nat.factorization_gcd hx.ne' hy.ne',Finsupp.inf_apply,inf_eq_right.mpr h.le] at hh'
    rw [show d.factorization p = x.factorization p-y.factorization p by omega]
    exact singleBudget (dropped hx hy hp).1 hk hc h (hb _ hp)

  have bothLengths {n c : ℕ} (hn : 0 < n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
      (hbad : ¬(Odd n ∧ n.Perfect)) (hc : σ 0 n * σ 0 n+1 ≤ 2^c) :
      let s := σ 1 n
      let k := σ 0 n
      let d := n/n.gcd s
      2 ≤ d ∧ lengths n k (down n s) * lengths s k (down s n) ≤ d^(4*c) := by
    intro s k d
    have hn' : ¬ n ∣ s := mt (divides hn he) hbad
    rw [prod_divisors_sq] at he
    have hs : 0 < s := sigma_pos 1 n hn.ne'
    have hk : 0 < k := sigma_pos 0 n hn.ne'
    obtain ⟨h2,h3⟩ := cofactorSize hn hs hn' (boundBase hn hs rfl he)
    have hb (p : ℕ) : n.factorization p < k := Nat.le_of_dvd hk (countDvd hn)
    have ha : ∀ p ∈ down n s, s.factorization p < k :=
      fun p hp => lt_trans (Finset.mem_filter.mp hp).2 (hb p)
    have hh := Nat.mul_le_mul (lengthsBound hn hs hk hc ha)
      ((lengthsBound hs hn hk hc (fun p _ => hb p)).trans (Nat.pow_le_pow_left h3 c))
    refine ⟨h2,hh.trans_eq ?_⟩
    rw [← pow_mul,← pow_add,show c+3*c=4*c by omega]

  have bothOrders {n c : ℕ} (hn : 0 < n)
      (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (∏ d ∈ n.divisors, d^2))
      (hbad : ¬(Odd n ∧ n.Perfect)) (hc : σ 0 n * σ 0 n+1 ≤ 2^c) (hck : 4*c ≤ σ 0 n) :
      let s := σ 1 n
      let k := σ 0 n
      let d := n/n.gcd s
      let U := n.primeFactors ∪ s.primeFactors
      let H := (rising U n s k).gcd (rising U s n k)
      let L := lengths n k (down n s) * lengths s k (down s n)
      let R := H / H.gcd L
      2 ≤ d ∧ d^(k-4*c) < R ∧
      ∀ q : ℕ, q.Prime → q ∣ R →
        ∃ p r : ℕ, p ∈ down n s ∧ r ∈ down s n ∧ p ≠ r ∧
          q ∣ leftPart n s k p ∧ q ∣ leftPart s n k r ∧
          1 < orderOf (p:ZMod q) ∧ orderOf (p:ZMod q) ∣ n.factorization p*k+1 ∧
          orderOf (p:ZMod q) ∣ q-1 ∧
          1 < orderOf (r:ZMod q) ∧ orderOf (r:ZMod q) ∣ s.factorization r*k+1 ∧
          orderOf (r:ZMod q) ∣ q-1 := by
    intro s k d U H L R
    have h1 : d^k < H := lt_of_not_ge (mt (criterion hn he).mpr hbad)
    have h2 : 2 ≤ d ∧ L ≤ d^(4*c) := bothLengths hn he hbad hc
    have h3 : L < H := (h2.2.trans (Nat.pow_le_pow_right (show 0 < d from lt_of_lt_of_le (by decide) h2.1) hck)).trans_lt h1
    have h4 : 0 < L := Nat.mul_pos (lengthsPos _ _ _) (lengthsPos _ _ _)
    have h5 : H ≤ R*L := (outside h4 h3).2
    refine ⟨h2.1,?_,?_⟩
    · by_contra! hr
      have hh := h5.trans (Nat.mul_le_mul hr h2.2)
      rw [← pow_add,Nat.sub_add_cancel (show 4*c ≤ k from hck)] at hh
      exact h1.not_ge hh
    intro q hq hqr
    have hp : 0 < H := h4.trans h3
    have hs : 0 < s := sigma_pos _ _ hn.ne'
    have hso (r : ℕ) : Odd (s.factorization r*k+1) := by
      rw [prod_divisors_sq] at he
      have hh := (imageOdd hn he).of_dvd_nat (countDvd (p:=r) (pow_pos hs k))
      rwa [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_comm k] at hh
    obtain ⟨p,hp1,hp2,hp3,hp4,hp5⟩ := orderWitness (x:=n) (y:=s) hq (lengthOdd hn)
      (down n s) hp (Nat.gcd_dvd_left _ _) (dvd_mul_right _ _) hqr
    have hd : H ∣ ∏ r ∈ down s n, leftPart s n k r := by
      have hh : H ∣ rising U s n k := Nat.gcd_dvd_right _ _
      simpa only [down,Finset.union_comm s.primeFactors n.primeFactors,rising,U] using hh
    obtain ⟨r,hr1,hr2,hr3,hr4,hr5⟩ := orderWitness (x:=s) (y:=n) hq hso
      (down s n) hp hd (dvd_mul_left _ _) hqr
    have hne : p ≠ r := by
      rintro rfl
      exact (Finset.mem_filter.mp hp1).2.not_ge (Finset.mem_filter.mp hr1).2.le
    exact ⟨p,r,hp1,hr1,hne,hp2,hr2,hp3,hp4,hp5,hr3,hr4,hr5⟩

  let s := σ 1 n
  let k := σ 0 n
  let U := n.primeFactors ∪ s.primeFactors
  let H := (rising U n s k).gcd (rising U s n k)
  let L := lengths n k (down n s) * lengths s k (down s n)
  let R := H / H.gcd L
  have hd : R ∣ σ 1 (n^k) := by
    have hp : ∀ p ∈ U, Nat.Prime p := fun _ h =>
      (Finset.mem_union.mp h).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
    have h1 : R ∣ H := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have h2 : H ∣ rising U n s k := Nat.gcd_dvd_left _ _
    apply (h1.trans h2).trans
    rw [rows hn U hp Finset.subset_union_left]
    unfold rising
    rw [Finset.prod_filter]
    apply Finset.prod_dvd_prod_of_dvd
    intro p h
    split
    · rw [sigma_one_apply_prime_pow (hp p h)]
      exact partDvd _ _ _ _
    exact one_dvd _
  have hs : 2 ≤ n/n.gcd s ∧ (n/n.gcd s)^(k-4*(k/4)) < R :=
    ⟨(bothOrders hn he hbad (budget h48) (by omega)).1,
      (bothOrders hn he hbad (budget h48) (by omega)).2.1⟩
  have hr : 1 < R := lt_of_le_of_lt (show 1 ≤ (n/n.gcd s)^(k-4*(k/4)) from Nat.succ_le_of_lt (pow_pos (lt_of_lt_of_le (by decide : 0 < 2) hs.1) _)) hs.2
  refine ⟨hs.1,R,hr,hd,fun c hc hck => (bothOrders hn he hbad hc hck).2.1,?_⟩
  intro q hq hqr
  obtain ⟨p,r,hp,hrr,hne,_,_,ha⟩ := (bothOrders hn he hbad (budget h48)
    (by omega)).2.2 q hq hqr
  have hs0 : 0 < s := sigma_pos _ _ hn.ne'
  exact ⟨p,r,(dropped hn hs0 hp).1,(dropped hs0 hn hrr).1,hne,
    (Finset.mem_filter.mp hp).2,(Finset.mem_filter.mp hrr).2,ha⟩

end OrderGap

/-- For odd divisor count both bases are squares. The count is at least
77, or at least 91 for an even input. Its changing prime factors must also
satisfy the divisibility and multiplicative order conditions below. -/
def H1 : Prop :=
  ∀ x y k : ℕ, 0 < x → Odd y → σ 1 (x^2) = y^2 → σ 0 (x^2) = k → ¬ 3 ∣ k →
    (∀ q r : ℕ, q.Prime → Odd q → 0 < r → k ≠ q^r) →
    (∀ q : ℕ, q.Prime → Odd q → q-1 ∣ 2*k → q ∣ k → q ∣ 2^k-1) →
    77 ≤ k → (Even (x^2) → 91 ≤ k) →
    (5 ∣ k → (∃ z : ℕ, x^2=z^4) → ∃ d : ℕ, d ∣ k ∧ d % 5 = 4) →
    (∀ q e : ℕ, q.Prime → q*(q-1) ∣ (2*k)^e → ¬ q ∣ 2^(k+1)-1) →
    (let n := x^2
     let s := y^2
     2 ≤ n/n.gcd s ∧ ∃ R : ℕ, 1 < R ∧ R ∣ σ 1 (n^k) ∧
       (∀ c : ℕ, k*k+1 ≤ 2^c → 4*c ≤ k → (n/n.gcd s)^(k-4*c) < R) ∧
       ∀ q : ℕ, q.Prime → q ∣ R → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧
         s.factorization p < n.factorization p ∧ n.factorization r < s.factorization r ∧
         1 < orderOf (p:ZMod q) ∧ orderOf (p:ZMod q) ∣ n.factorization p*k+1 ∧
         orderOf (p:ZMod q) ∣ q-1 ∧
         1 < orderOf (r:ZMod q) ∧ orderOf (r:ZMod q) ∣ s.factorization r*k+1 ∧
         orderOf (r:ZMod q) ∣ q-1) →
    σ 1 (y^(2*k)) ≠ (2^(k+1)-1) * σ 1 (x^(2*k))

/-- When halving the divisor count leaves an odd count, the reduced
base is square. Compare the odd parts without recording prime multiplicities.
The congruence detects the two-adic orders. -/
def H2 : Prop :=
  ∀ p a u : ℕ, p.Prime → p.Coprime u → 0 < u → IsSquare (p^a*u) →
    let A := p^(a+1)
    let m := p^a*u
    let k := 2 * σ 0 m
    ¬ 6 ∣ A*m →
    (∀ q b : ℕ, q.Prime → (A+1)*σ 1 m ≠ q^b) →
    σ 1 (((A+1) * σ 1 m)^k) = (2^(k+1)-1) * σ 1 ((A*m)^k) →
    ∃ b c v w : ℕ, Odd v ∧ Odd w ∧ (A+1)*σ 1 m = 2^b*v ∧ A*m = 2^c*w ∧
      v.primeFactors = w.primeFactors ∧
      (σ 1 (v^k) ≡ σ 1 (w^k) [MOD 2^(k+3)])

/-- Odd input with divisor count divisible by four. Its divisor sum has
at least two factors of two. Compare the odd parts after removing them. -/
def H3 : Prop :=
  ∀ n w b k : ℕ, Odd n → Odd w → 1 < w → 2 ≤ b → σ 0 n = k → 4 ∣ k → σ 1 n = 2^b*w →
    (∀ q : ℕ, q.Prime → Odd q → q^2*(q-1) ∣ k → (q ∣ 2^b*w ↔ q ∣ n)) →
    (∀ q : ℕ, q.Prime → Odd q → q*(q-1) ∣ k → ¬(q ∣ 2^b*w ↔ q ∣ n) →
      ∃ p : ℕ, p.Prime ∧ q < p ∧ q ∣ p-1 ∧ n.factorization p ≠ (2^b*w).factorization p) →
    (2^(b*k+1)-1) * σ 1 (w^k) ≠ (2^(k+1)-1) * σ 1 (n^k)

/-- The remaining even input has an odd square part and two-adic order
three modulo four. Both Mersenne factors occur on the same side. -/
def H4 : Prop :=
  ∀ a u : ℕ, Odd u → IsSquare u →
    let b := 4*a+3
    let k := (b+1) * σ 0 u
    1 < u → ¬ 3 ∣ u → ¬ 9 ∣ k → ¬ 25 ∣ k →
    σ 1 (((2^(b+1)-1)*σ 1 u)^k) ≠
      (2^(k+1)-1) * ((2^(b*k+1)-1) * σ 1 (u^k))

theorem fourCase (h₃ : H3) (h₄ : H4) {n : ℕ} (hn : 0 < n)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n))
    (ht : 4 ∣ σ 0 n) : False := by
  have horig := he
  rw [← prod_divisors_sq] at horig
  rcases oppositeFour hn he ht with h | h
  · have hd := oddMultFour hn h.1 ht
    obtain ⟨b,w,hw,hb⟩ := Nat.exists_eq_two_pow_mul_odd (sigma_pos 1 n hn.ne').ne'
    have hb2 : 2 ≤ b := by
      rw [hb] at hd
      rw [Nat.odd_iff] at hw
      by_contra! hlt
      interval_cases b <;> norm_num at hd <;> omega
    have hw1 : 1 < w := by
      have hwo := Nat.odd_iff.mp hw
      by_contra! hle
      rw [show w=1 by omega,mul_one] at hb
      exact noPrimePowerSum hn Nat.prime_two hb horig
    have hq : ∀ q : ℕ, q.Prime → Odd q → q^2*(q-1) ∣ σ 0 n → (q ∣ 2^b*w ↔ q ∣ n) := by
      intro q hp ho hk
      rw [← hb]
      exact supportTest hp ho hn hk (sigma_pos _ _ hn.ne') he
    have hL : ∀ q : ℕ, q.Prime → Odd q → q*(q-1) ∣ σ 0 n → ¬(q ∣ 2^b*w ↔ q ∣ n) →
        ∃ p : ℕ, p.Prime ∧ q < p ∧ q ∣ p-1 ∧ n.factorization p ≠ (2^b*w).factorization p := by
      intro q hp ho hk
      rw [← hb]
      exact supportLift hp ho hn (sigma_pos _ _ hn.ne') (sigma_pos _ _ hn.ne') hk he
    rw [hb, powTwoOdd hw] at he
    exact h₃ n w b _ h.1 hw hw1 hb2 rfl ht hb hq hL he
  · have hr := evenRestriction hn h.1 ht he
    obtain ⟨a,u,hu,hus,rfl⟩ := evenMultFour hn h.2 ht
    have h1 : 1 < u := by
      have hu' := Nat.odd_iff.mp hu
      by_contra! hle
      exact noTwoPower (4*a+3) (by rw [show u=1 by omega,mul_one]) horig
    have h3 : ¬3 ∣ u := by
      intro hd
      exact noSix hn (Nat.mul_dvd_mul (show 2 ∣ 2^(4*a+3) from
        dvd_pow_self _ (by omega)) hd) horig
    have hc : (2 : ℕ).Coprime u := by
      rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
      exact hu
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime (hc.pow_left _),
      sigma_two_pow, (isMultiplicative_sigma (k := 0)).map_mul_of_coprime (hc.pow_left _),
      sigma_zero_apply_prime_pow Nat.prime_two, powTwoOdd hu] at he
    rw [(isMultiplicative_sigma (k:=0)).map_mul_of_coprime (hc.pow_left _),
      sigma_zero_apply_prime_pow Nat.prime_two] at hr
    exact h₄ a u hu hus h1 h3 hr.1 hr.2 he

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_1402023.main := by
  intro h₁ h₂ h₃ h₄ n hn he
  have hn' : 0 < n := hn
  have horig := he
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
    have h6 : ¬ 6 ∣ p^(2*a+1)*u := fun hd => noSix hn' hd horig
    have hpr : ∀ q b : ℕ, q.Prime → σ 1 (p^(2*a+1)*u) ≠ q^b :=
      fun q b hq h => noPrimePowerSum hn' hq h horig
    rw [hN] at h6
    rw [hS] at hpr
    obtain ⟨b,c,v,w,hv,hw,hsv,hnw,hsets,hcong⟩ := h₂ p a u hp hu hu0 hm h6 hpr hx
    have hsf : σ 1 (p^(2*a+1)*u) = 2^b*v := hS.trans hsv
    have hnf : p^(2*a+1)*u = 2^c*w := hN.trans hnw
    apply (TwoPower.oddPartCriterion hn' horig hv hw hsf hnf).mpr
    refine ⟨hsets,?_⟩
    rw [hT]
    exact hcong
  · have hs := squareOfOddTau ht
    have h3 := forbidSquareThird hn' hs he
    obtain ⟨y, hy⟩ := (squareBase hn' hs he).1
    have hpp : ∀ q r : ℕ, q.Prime → Odd q → 0 < r → σ 0 n ≠ q^r :=
      fun q r hq ho hr h => noOddPrimePower hn' hq ho hr h horig
    have hct : ∀ q : ℕ, q.Prime → Odd q → q-1 ∣ 2*σ 0 n → q ∣ σ 0 n → q ∣ 2^σ 0 n-1 :=
      fun q hq ho hd hk => squareCountTest hn' hq ho hs hd hk horig
    have h77 := squareMinimum hn' hs horig
    have hpair := OrderGap.pairedOrders hn' horig
      (fun h => (squareBase hn' hs he).2 h.2) (by omega)
    have h91 : Even n → 91 ≤ σ 0 n := fun hv => evenMinimum hn' hs hv horig
    have h5 := fun hk ht => fourthFive hn' hk ht horig
    have hfp : ∀ q e : ℕ, q.Prime → q*(q-1) ∣ (2*σ 0 n)^e → ¬ q ∣ 2^(σ 0 n+1)-1 :=
      fun q e hq hd => forbidPrime hn' hq hd horig
    obtain ⟨x, rfl⟩ := hs
    rw [← pow_two x] at hn' he hy h3 hpp hct h77 h91 h5 hfp hpair
    rw [← pow_two y] at hy
    have hx : 0 < x := Nat.pos_of_ne_zero (by intro h; simp [h] at hn')
    have hyo := (oddSigmaSquare hx.ne').2
    rw [hy, Nat.odd_pow_iff (by decide : (2 : ℕ) ≠ 0)] at hyo
    rw [hy, ← pow_mul, ← pow_mul] at he
    rw [hy] at hpair
    exact (h₁ x y _ hx hyo hy rfl h3 hpp hct h77 h91 h5 hfp hpair he).elim

end OMA.R_mse_1402023_R2
