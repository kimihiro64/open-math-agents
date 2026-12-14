import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1

-- Credit: @kimihiro64
/-!
# A collision restriction for the first twenty shifts

For the middle interval of @Deldor14's PR 247726, any failure of the
representation produces a prime square dividing each of twenty shifts.
Only 3 can occur twice. Indeed, repetition would force the prime square
to divide 2^d - 1 for some d between 1 and 19. This local calculation
uses only bases 5 through 724, independently of n.

H1 is a sieve with primes below 16384. For H2 we generate the candidate
n from a large square, a positive cofactor below 8192 and a shift,
and impose the collision restriction on every remaining prime.

Reference: Hercher, arXiv:2411.01964, Theorem 5.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1

private def testBlock (m : Nat) : Bool :=
  (List.range m).all fun t =>
    (List.range 19).all fun i =>
      decide (Not ((2 ^ (i + 1) - 1) % ((t + 5) ^ 2) = 0))

set_option maxRecDepth 4096 in
private theorem noSquare : testBlock 720 = true := by decide +kernel

private theorem checkDiff (p d : ℕ) (hp : 5 ≤ p) (hd : 0 < d) (hu : d ≤ 19)
    (h : p ^ 2 ∣ 2 ^ d - 1) : False := by
  have pos := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ d from hd)
  have high := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hu
  have le := Nat.le_of_dvd (by omega : 0 < 2 ^ d - 1) h
  have lt : p < 725 := by
    by_contra hn
    have hh := Nat.pow_le_pow_left (show 725 ≤ p by omega) 2
    omega
  have a := List.all_eq_true.mp noSquare (p - 5) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (d - 1) (List.mem_range.mpr (by omega))
  have out := of_decide_eq_true b
  rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hd] at out
  exact out (Nat.mod_eq_zero_of_dvd h)

private theorem shiftBound (i : Fin 20) : 2 ^ (i.val + 1) ≤ (2 : ℕ) ^ 20 :=
  Nat.pow_le_pow_right (by decide) (show i.val + 1 ≤ 20 by omega)

private theorem separate {n p : ℕ} (hn : 2 ^ 32 ≤ n) (prime : p.Prime) (hp : 5 ≤ p)
    (i j : Fin 20) (lt : i.val < j.val)
    (hi : p ^ 2 ∣ n - 2 ^ (i.val + 1)) (hj : p ^ 2 ∣ n - 2 ^ (j.val + 1)) : False := by
  have a := shiftBound i
  have b := shiftBound j
  have c := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show i.val + 1 ≤ j.val + 1 by omega)
  have h := Nat.dvd_sub hi hj
  have eq : n - 2 ^ (i.val + 1) - (n - 2 ^ (j.val + 1)) =
      2 ^ (i.val + 1) * (2 ^ (j.val - i.val) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← pow_add, show i.val + 1 + (j.val - i.val) = j.val + 1 by omega]
    omega
  rw [eq] at h
  have cp : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr fun h2 =>
    (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) h2)
  have cop : (p ^ 2).Coprime (2 ^ (i.val + 1)) := (cp.pow_left 2).pow_right _
  exact checkDiff p (j.val - i.val) hp (by omega) (by omega) (cop.dvd_of_dvd_mul_left h)

def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    ∀ p : Fin 20 → ℕ,
    (∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 14 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
    (∀ i j, p i = p j → p i = 3 ∨ i = j) →
    False

def H2 : Prop :=
  ∀ (k : Fin 20) (q u : ℕ), q.Prime → 2 ^ 14 ≤ q → q < 2 ^ 21 →
    0 < u → u < 2 ^ 13 →
    let n := q ^ 2 * u + 2 ^ (k.val + 1)
    Odd n → 2 ^ 32 ≤ n → n < 2 ^ 41 → ¬ 3 ∣ n →
    ∀ p : Fin 20 → ℕ, p k = q →
    (∀ i, (p i).Prime ∧ 2 < p i ∧ p i < 2 ^ 21 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
    (∀ i j, p i = p j → p i = 3 ∨ i = j) →
    False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1.H2 := by
  intro small large n hn lo hi h3
  by_contra no
  have obstruction (i : Fin 20) : ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < 2 ^ 21 ∧
      p ^ 2 ∣ n - 2 ^ (i.val + 1) := by
    have a := shiftBound i
    have fail : ¬ Squarefree (n - 2 ^ (i.val + 1)) := fun hs =>
      no ⟨_, i.val + 1, hs, by omega⟩
    rw [Nat.squarefree_iff_prime_squarefree] at fail
    obtain ⟨p, h⟩ := not_forall.mp fail
    have hp : p.Prime := by
      by_contra hnp
      exact h fun hy => (hnp hy).elim
    have div : p ^ 2 ∣ n - 2 ^ (i.val + 1) := by
      rw [pow_two]
      exact Classical.byContradiction fun nh => h fun _ => nh
    have p2 := hp.two_le
    have ne : p ≠ 2 := by
      rintro rfl
      obtain ⟨v, hv⟩ := hn
      obtain ⟨u, hu⟩ := div
      rw [pow_succ 2 i.val] at a hu
      omega
    have ub : p < 2 ^ 21 := by
      have pl := Nat.le_of_dvd (by omega : 0 < n - 2 ^ (i.val + 1)) div
      by_contra hn'
      have b := Nat.pow_le_pow_left (show 2 ^ 21 ≤ p by omega) 2
      exact (by decide : ¬ ((2 ^ 21 : ℕ) ^ 2 < 2 ^ 41))
        (Nat.lt_of_le_of_lt (b.trans pl) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi))
    exact ⟨p, hp, by omega, ub, div⟩
  choose p hp using obstruction
  have uniq (i j) (eq : p i = p j) : p i = 3 ∨ i = j := by
    by_cases three : p i = 3
    · exact Or.inl three
    have four : p i ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ (hp i).1)
    have lower := (hp i).2.1
    have big : 5 ≤ p i := by omega
    have di := (hp i).2.2.2
    have dj := (hp j).2.2.2
    rw [← eq] at dj
    rcases lt_trichotomy i.val j.val with lt | same | gt
    · exact (separate lo (hp i).1 big i j lt di dj).elim
    · exact Or.inr (Fin.ext same)
    · exact (separate lo (hp i).1 big j i gt dj di).elim
  by_cases low : ∀ i, p i < 2 ^ 14
  · exact small n hn lo hi h3 p (fun i =>
      ⟨(hp i).1, (hp i).2.1, low i, (hp i).2.2.2⟩) uniq
  obtain ⟨k, hg⟩ := not_forall.mp low
  have big : 2 ^ 14 ≤ p k := Nat.le_of_not_gt hg
  obtain ⟨u, hu⟩ := (hp k).2.2.2
  have a := shiftBound k
  have pos : 0 < u := by
    by_contra hz
    rw [show u = 0 by omega, Nat.mul_zero] at hu
    omega
  have ub : u < 2 ^ 13 := by
    by_contra h
    have b := Nat.mul_le_mul (Nat.pow_le_pow_left big 2) (show 2 ^ 13 ≤ u by omega)
    rw [← hu] at b
    exact (by decide : ¬ ((2 ^ 14 : ℕ) ^ 2 * 2 ^ 13 < 2 ^ 41))
      (Nat.lt_of_le_of_lt b (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi))
  have last := large k (p k) u (hp k).1 big (hp k).2.2.1 pos ub
  dsimp only at last
  rw [show p k ^ 2 * u + 2 ^ (k.val + 1) = n by omega] at last
  exact last hn lo hi h3 p rfl hp uniq

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R1_H2_R1
