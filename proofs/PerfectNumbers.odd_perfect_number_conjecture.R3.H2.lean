import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R3
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring

/-! The square and its deficiency in Robin1984, equation (94).
The split is made halfway through a geometric sum of even length.
The chosen prime may still divide the square.
Credit: @kimihiro64
-/

open ArithmeticFunction

namespace OddPerfectGap

theorem oddGeomParity {r : Nat} (hr : r % 2 = 1) (a : Nat) :
    (Finset.sum (Finset.range a) (fun i => r^i)) % 2 = a % 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hr, one_pow]
    exact (Nat.add_mod a 1 2).symm

lemma square_of_odd_sigma {n : ℕ} (ho : Odd n) (h : Odd (sigma 1 n)) :
    IsSquare n := by
  rw [sigma_one_apply, Nat.sum_divisors ho.pos.ne'] at h
  rw [Nat.prod_primeFactors_pow_factorization ho.pos.ne']
  apply Finset.prod_induction _ IsSquare (fun _ _ ha hb => ha.mul hb) ⟨1, by simp⟩
  intro q hmem
  have hd := (Nat.mem_primeFactors.mp hmem).2.1
  have hu := h.of_dvd_nat (Finset.dvd_prod_of_mem _ hmem)
  have he := Nat.odd_iff.mp hu
  rw [oddGeomParity (Nat.odd_iff.mp (ho.of_dvd_nat hd))] at he
  obtain ⟨j, hj⟩ : Even (n.factorization q) := Nat.even_iff.mpr (by omega)
  exact ⟨q ^ j, by rw [hj, pow_add]⟩

lemma halfSum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + a + 1)) = (p ^ (a + 1) + 1) * sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    show a + a + 1 + 1 = (a + 1) + (a + 1) by omega, Finset.sum_range_add]
  simp_rw [pow_add p (a + 1)]
  rw [← Finset.mul_sum]
  ring

theorem squareGap (n : ℕ) (hn : Nat.Perfect n) (ho : Odd n) :
    ∃ m p g : ℕ, 0 < m ∧ Odd m ∧ IsSquare m ∧ p.Prime ∧ Odd p ∧
      0 < g ∧ g ∣ m ∧ n = p ^ (m.factorization p + 1) * m ∧
      2 * m = (p ^ (m.factorization p + 1) + 1) * g ∧
      sigma 1 m = p ^ (m.factorization p + 1) * g := by
  have hs : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  have hex : ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
    by_contra h
    have he : Odd (sigma 1 n) := by
      rw [sigma_one_apply, Nat.sum_divisors ho.pos.ne']
      apply Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) (by decide)
      intro q hq
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
      rw [Nat.odd_iff, oddGeomParity (Nat.odd_iff.mp (ho.of_dvd_nat hd))]
      have hh : ¬ Odd (n.factorization q) := fun hq' => h ⟨q, hp, hq'⟩
      rw [Nat.odd_iff] at hh
      omega
    have := Nat.odd_iff.mp he
    omega
  obtain ⟨p, hp, hodd⟩ := hex
  have hpn : p ∣ n := by
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at hodd
    exact absurd hodd (by decide)
  have hop := ho.of_dvd_nat hpn
  obtain ⟨a, ha⟩ := hodd
  let t := n / p ^ n.factorization p
  have hnt : p ^ (a + a + 1) * t = n := by
    rw [show a + a + 1 = n.factorization p by omega]
    exact Nat.ordProj_mul_ordCompl_eq_self n p
  have hct : p.Coprime t := Nat.coprime_ordCompl hp hn.2.ne'
  have ht : Odd t := ho.of_dvd_nat (hnt ▸ dvd_mul_left t (p ^ (a + a + 1)))
  let m := p ^ a * t
  let A := p ^ (a + 1)
  have hom : Odd m := (hop.pow).mul ht
  have hA : Odd A := hop.pow
  have hfac : m.factorization p = a := by
    unfold m
    rw [Nat.factorization_mul (pow_pos hp.pos _).ne' ht.pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hct),
      hp.factorization_pow, Finsupp.single_eq_same, add_zero]
  have hnA : n = A * m := by
    unfold A m
    rw [← mul_assoc, ← pow_add, show a + 1 + a = a + a + 1 by omega, hnt]
  have heq : (A + 1) * sigma 1 m = A * (2 * m) := by
    calc
      _ = sigma 1 (p ^ (a + a + 1) * t) := by
        unfold m A
        rw [isMultiplicative_sigma.map_mul_of_coprime (hct.pow_left a),
          isMultiplicative_sigma.map_mul_of_coprime (hct.pow_left (a + a + 1)),
          halfSum hp, mul_assoc]
      _ = _ := by rw [hnt, hs, hnA]; ring
  have hd : A ∣ sigma 1 m := by
    rw [add_mul, one_mul] at heq
    exact (Nat.dvd_add_right (dvd_mul_right A (sigma 1 m))).mp
      (heq.symm ▸ dvd_mul_right A (2 * m))
  obtain ⟨g, hg⟩ := hd
  have hgap : 2 * m = (A + 1) * g := by
    apply Nat.eq_of_mul_eq_mul_left hA.pos
    rw [← heq, hg]
    ring
  obtain ⟨j, hj⟩ : Even (A + 1) := by
    rw [Nat.even_iff]
    have := Nat.odd_iff.mp hA
    omega
  have hmj : m = j * g := by rw [hj, add_mul] at hgap; omega
  have hgm : g ∣ m := ⟨j, hmj.trans (mul_comm j g)⟩
  have hog : Odd g := hom.of_dvd_nat hgm
  have hsq := square_of_odd_sigma hom (hg.symm ▸ hA.mul hog)
  refine ⟨m, p, g, hom.pos, hom, hsq, hp, hop, hog.pos, hgm, ?_⟩
  rw [hfac]
  exact ⟨hnA, hgap, hg⟩

end OddPerfectGap

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R3.H2 := by
  exact OddPerfectGap.squareGap
