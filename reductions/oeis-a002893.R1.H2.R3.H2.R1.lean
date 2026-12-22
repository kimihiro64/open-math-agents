import OMAReductions.R_oeis_a002893_R1_H2_R3

/-!
# Six quadratic prime-power towers in the remaining Barrucand problem

Babbage’s classical congruence is proved independently by the endpoint terms of Vandermonde, using Lucas for every interior term. This extends to the polynomial congruence before applying generalized Eisenstein. The merged 5- and 7-adic cases use the same local principle; the six new towers below are certified through exact two-cycles in quadratic algebras modulo p². For related prior work see https://mathematics.distributed.systems/problems/open-arithmetic-galois-domb.html (Babbage and earlier infinite families). This reduction does not assert irreducibility for the remaining degrees.
-/

open Finset Finset.Nat
namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

private theorem choose_dvd_of_not_dvd {p a k : Nat} (hp : p.Prime)
    (h : ¬ p ∣ k) : p ∣ (p*a).choose k := by
  let : Fact p.Prime := ⟨hp⟩
  have hmod : k % p ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*a) (k := k)
  simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod)] at hc
  exact Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hc)

-- Babbage, proved by antidiagonal Vandermonde before discarding any term.
theorem babbage_cast {p : Nat} (hp : p.Prime) (a b : Nat) :
    (( (p*a).choose (p*b) : Nat) : ZMod (p^2)) = (a.choose b : Nat) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      have hpos : 0 < p*(b+1) := Nat.mul_pos hp.pos (by omega)
      simp [Nat.choose_eq_zero_of_lt hpos]
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      let q := p*(b+1)
      let S : Finset (Nat × Nat) := {(0,q),(p,p*b)}
      have hS : S ⊆ antidiagonal q := by
        intro z hz
        simp only [S, mem_insert, mem_singleton] at hz
        rcases hz with h|h <;> subst z <;> simp [q, Nat.mul_succ, add_comm]
      have hd : (0,q) ≠ (p,p*b) := by
        intro h
        exact hp.ne_zero (Prod.mk.inj h).1.symm
      have hf (z : Nat × Nat) (hz : z ∈ antidiagonal q) (hn : z ∉ S) :
          ((p.choose z.1 * (p*a).choose z.2 : Nat) : ZMod (p^2)) = 0 := by
        have hzsum := mem_antidiagonal.mp hz
        by_cases hgt : p < z.1
        · simp [Nat.choose_eq_zero_of_lt hgt]
        have h0 : z.1 ≠ 0 := by
          intro he
          apply hn
          have h2 : z.2 = q := by omega
          simp [S, Prod.ext_iff, he, h2]
        have h1 : z.1 ≠ p := by
          intro he
          apply hn
          have hq : q = p*b+p := by simp [q, Nat.mul_succ]
          have h2 : z.2 = p*b := by omega
          simp [S, Prod.ext_iff, he, h2]
        have hlt : z.1 < p := by omega
        have hd2 : ¬ p ∣ z.2 := by
          intro h2
          have hsum : p ∣ z.1 + z.2 := by rw [hzsum]; exact dvd_mul_right _ _
          have hfirst := (Nat.dvd_add_iff_left h2).mpr hsum
          exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) hlt) hfirst
        have hprod : p^2 ∣ p.choose z.1 * (p*a).choose z.2 := by
          rw [pow_two]
          exact Nat.mul_dvd_mul (hp.dvd_choose_self h0 hlt) (choose_dvd_of_not_dvd hp hd2)
        exact (ZMod.natCast_eq_zero_iff ..).mpr hprod
      rw [show p*(a+1) = p+p*a by ring, Nat.add_choose_eq, Nat.cast_sum]
      change (∑ z ∈ antidiagonal q, ((p.choose z.1 * (p*a).choose z.2 : Nat) : ZMod (p^2))) = _
      rw [← Finset.sum_subset hS hf]
      simp [S, hd, q, ih, Nat.choose_succ_succ, add_comm]

end OMA.R_oeis_a002893_R1_H2_R3_H2_R1

open Polynomial Finset
namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

private noncomputable def G (R : Type*) [CommRing R] (n : Nat) : R[X] :=
  ∑ k ∈ Finset.range (n+1), C (((n.choose k)^2*(2*k).choose k : Nat) : R)*X^k

theorem coeff_G (R : Type*) [CommRing R] (n k : Nat) :
    (G R n).coeff k = (((n.choose k)^2*(2*k).choose k : Nat) : R) := by
  simp only [G, Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k ≤ n
  · simp [hk]
  · simp [hk, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
theorem G_expand_one {p : Nat} (hp : p.Prime) (a : Nat) :
    G (ZMod (p^2)) (p*a) = expand (ZMod (p^2)) p (G (ZMod (p^2)) a) := by
  ext k
  rw [coeff_G, coeff_expand hp.pos]
  by_cases h : p ∣ k
  · obtain ⟨b,rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos, coeff_G]
    push_cast
    rw [babbage_cast hp a b, show 2*(p*b) = p*(2*b) by ring, babbage_cast hp (2*b) b]
  · rw [if_neg h]
    let : Fact p.Prime := ⟨hp⟩
    have hmod : k % p ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p*a) (k := k)
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hmod)] at hc
    have hd : p ∣ (p*a).choose k := Nat.dvd_iff_mod_eq_zero.mpr (by simpa [Nat.ModEq] using hc)
    have hsq := pow_dvd_pow_of_dvd hd 2
    exact (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_of_dvd_left hsq _)

theorem G_expand_pow {p : Nat} (hp : p.Prime) (a r : Nat) :
    G (ZMod (p^2)) (a*p^r) = expand (ZMod (p^2)) (p^r) (G (ZMod (p^2)) a) := by
  induction r with
  | zero => simp [expand_one]
  | succ r ih =>
    rw [show a*p^(r+1) = p*(a*p^r) by rw [pow_succ]; ring, G_expand_one hp, ih,
        expand_expand, pow_succ p r, mul_comm p (p^r)]

end OMA.R_oeis_a002893_R1_H2_R3_H2_R1

open Polynomial Finset
namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

theorem map_G {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : Nat) :
    (G R n).map f = G S n := by simp [G, Polynomial.map_sum]

theorem degree_G_int (n : Nat) : (G ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k h
    simp [coeff_G, Nat.choose_eq_zero_of_lt h]
  · rw [coeff_G]
    have h : 0 < (2*n).choose n := Nat.choose_pos (by omega)
    simp [Nat.ne_of_gt h]

theorem prim_G_int (n : Nat) : (G ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro a ha
  apply isUnit_iff_dvd_one.mpr
  simpa [coeff_G] using (C_dvd_iff_dvd_coeff _ _).mp ha 0

theorem G_two (R : Type*) [CommRing R] : G R 2 = 1 + C 8 * X + C 6 * X^2 := by
  norm_num [G, Finset.sum_range_succ, Nat.choose, map_ofNat]

theorem G_expand_prime {p : Nat} (hp : p.Prime) (a r : Nat) :
    G (ZMod p) (a*p^r) = (G (ZMod p) a)^(p^r) := by
  let : Fact p.Prime := ⟨hp⟩
  let c : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _
  have h := congrArg (Polynomial.map c) (G_expand_pow hp a r)
  rw [map_G, map_expand, map_G] at h
  rw [h]
  have he : iterateFrobenius (ZMod p) p r = RingHom.id _ := by
    ext x
    simp [iterateFrobenius_def, ZMod.pow_card_pow]
  have hh := map_iterateFrobenius_expand (p := p) (G (ZMod p) a) r
  rw [he, Polynomial.map_id] at hh
  exact hh

-- No assumption about irreducibility of the input polynomial or its rational lift.
-- The decisive premise is a nonzero remainder in the prime-square quotient.
set_option maxHeartbeats 900000 in
theorem generalized_lift {p n e : Nat} (hp : p.Prime) (hn : 0 < n) (q : ℤ[X])
    (hqmon : q.Monic) (hqirr : Irreducible (q.map (algebraMap ℤ (ZMod p))))
    (hlead : ((G ℤ n).leadingCoeff : ZMod p) ≠ 0)
    (hred : G (ZMod p) n = C (((G ℤ n).leadingCoeff : ℤ) : ZMod p) *
      (q.map (algebraMap ℤ (ZMod p)))^e)
    (hobs : AdjoinRoot.mk (q.map (algebraMap ℤ (ZMod (p^2)))) (G (ZMod (p^2)) n) ≠ 0) :
    Irreducible (G ℚ n) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [← map_G (Int.castRingHom ℚ)]
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (prim_G_int n)).mp
  apply generalizedEisenstein (K := ZMod p) (p := e) hqirr hqmon (prim_G_int n) (by rwa [degree_G_int])
  · exact hlead
  · rw [map_G]; exact hred
  · intro hbad
    have hz : ((G ℤ n) %ₘ q).map (algebraMap ℤ (ZMod (p^2))) = 0 := by
      ext i
      have hi := congrArg (fun z => Polynomial.coeff z i) hbad
      simp only [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at hi
      change ((G ℤ n) %ₘ q).coeff i ∈ (RingHom.ker (Int.castRingHom (ZMod p)))^2 at hi
      rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
      rw [coeff_map, coeff_zero]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      exact_mod_cast hi
    rw [Polynomial.map_modByMonic _ hqmon, map_G] at hz
    exact hobs (AdjoinRoot.mk_eq_zero.mpr ((Polynomial.modByMonic_eq_zero_iff_dvd (hqmon.map _)).mp hz))

theorem quad_tower {p r : Nat} (hp : p.Prime) (q : ℤ[X])
    (hqmon : q.Monic) (hqirr : Irreducible (q.map (algebraMap ℤ (ZMod p))))
    (h6 : (6 : ZMod p) ≠ 0)
    (hqbase : G (ZMod p) 2 = C 6 * q.map (algebraMap ℤ (ZMod p)))
    (hobs : AdjoinRoot.mk (q.map (algebraMap ℤ (ZMod (p^2))))
       (expand (ZMod (p^2)) (p^r) (G (ZMod (p^2)) 2)) ≠ 0) :
    Irreducible (G ℚ (2*p^r)) := by
  let : Fact p.Prime := ⟨hp⟩
  let n := 2*p^r
  have hn : 0 < n := Nat.mul_pos (by decide) (pow_pos hp.pos _)
  have hred : G (ZMod p) n = C 6 * (q.map (algebraMap ℤ (ZMod p)))^(p^r) := by
    rw [show n = 2*p^r by rfl, G_expand_prime hp, hqbase, mul_pow, ← C_pow, ZMod.pow_card_pow]
  have hlead : ((G ℤ n).leadingCoeff : ZMod p) = 6 := by
    have hd2 : (G (ZMod p) 2).natDegree = 2 := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro k hk
        simp [coeff_G, Nat.choose_eq_zero_of_lt hk]
      · norm_num [coeff_G, Nat.choose]
        exact h6
    have hl2 : (G (ZMod p) 2).leadingCoeff = 6 := by
      rw [← coeff_natDegree, hd2, coeff_G]
      norm_num [Nat.choose]
    have hd : ((G (ZMod p) 2)^(p^r)).natDegree = n := by
      rw [natDegree_pow, hd2]; exact Nat.mul_comm _ _
    have h := congrArg (fun f : (ZMod p)[X] => f.coeff n) (G_expand_prime hp 2 r)
    have hr : ((G (ZMod p) 2)^(p^r)).coeff n = 6 := by
      rw [← hd, coeff_natDegree, leadingCoeff_pow, hl2, ZMod.pow_card_pow]
    change (G (ZMod p) n).coeff n = _ at h
    rw [hr] at h
    rw [coeff_G] at h
    rw [← coeff_natDegree, degree_G_int, coeff_G, Int.cast_natCast]
    exact h
  apply generalized_lift hp hn q hqmon hqirr (by rwa [hlead])
  · simpa [hlead] using hred
  · rw [show n = 2*p^r by rfl, G_expand_pow hp]; exact hobs

end OMA.R_oeis_a002893_R1_H2_R3_H2_R1

open Polynomial
namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

theorem quadraticCycle {p : Nat} {A : Type*} [CommRing A] [Algebra (ZMod (p^2)) A]
    (q : ℤ[X]) (z v w : A) (r : Nat)
    (hq : (q.map (algebraMap ℤ (ZMod (p^2)))).eval₂ (algebraMap (ZMod (p^2)) A) z = 0)
    (h0 : z^p = v) (h1 : v^p = w) (h2 : w^p = v)
    (hv : 1+8*v+6*v^2 ≠ 0) (hw : 1+8*w+6*w^2 ≠ 0) :
    AdjoinRoot.mk (q.map (algebraMap ℤ (ZMod (p^2))))
      (expand (ZMod (p^2)) (p^(r+1)) (G (ZMod (p^2)) 2)) ≠ 0 := by
  have halt : ∀ r : Nat, z^(p^(r+1)) = v ∨ z^(p^(r+1)) = w := by
    intro i
    induction i with
    | zero => exact Or.inl (by simpa using h0)
    | succ i ih =>
      rw [pow_succ p (i+1), pow_mul]
      rcases ih with h|h
      · exact Or.inr (h ▸ h1)
      · exact Or.inl (h ▸ h2)
  intro hbad
  have h := congrArg (AdjoinRoot.lift (algebraMap (ZMod (p^2)) A) z hq) hbad
  rw [AdjoinRoot.lift_mk, G_two] at h
  simp only [map_zero, map_add, map_one, map_mul, map_pow, expand_X,
      eval₂_add, eval₂_one, eval₂_mul, eval₂_pow, eval₂_ofNat, eval₂_X, map_ofNat] at h
  change 1+8*z^(p^(r+1))+6*(z^(p^(r+1)))^2 = 0 at h
  rcases halt r with hh|hh
  · rw [hh] at h; exact hv h
  · rw [hh] at h; exact hw h

-- The 11-adic quadratic x^2+5x+2 is irreducible modulo eleven.
-- Its root in the quadratic algebra modulo 121 has a verified two-cycle.
theorem eleven_tower (r : Nat) : Irreducible (G ℚ (2*11^(r+1))) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 5*X + C 2
  let A := QuadraticAlgebra (ZMod 121) (-2) (-5)
  let z : A := ⟨0,1⟩
  let v : A := ⟨94,120⟩
  let w : A := ⟨99,1⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 11))) := by
    have hq : q.map (algebraMap ℤ (ZMod 11)) = X^2 + C 5*X + C 2 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (5:ZMod 11)*X+C 2 : (ZMod 11)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 5*X+C 2 : (ZMod 11)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 11, x^2+5*x+2 ≠ 0) x
  have hbase : G (ZMod 11) 2 = C 6 * q.map (algebraMap ℤ (ZMod 11)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 11)) = X^2 + C 5*X + C 2 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*5 = (8 : ZMod 11) := by decide
    have h2 : 6*2 = (1 : ZMod 11) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 11) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end OMA.R_oeis_a002893_R1_H2_R3_H2_R1

open Polynomial
namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

theorem tower_17 (r : Nat) : Irreducible (G ℚ (2*17^(r+1))) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 7*X + C 3
  let A := QuadraticAlgebra (ZMod 289) (-3) (-7)
  let z : A := ⟨0,1⟩
  let v : A := ⟨265,203⟩
  let w : A := ⟨0,86⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 17))) := by
    have hq : q.map (algebraMap ℤ (ZMod 17)) = X^2 + C 7*X + C 3 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (7:ZMod 17)*X+C 3 : (ZMod 17)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 7*X+C 3 : (ZMod 17)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 17, x^2+7*x+3 ≠ 0) x
  have hbase : G (ZMod 17) 2 = C 6 * q.map (algebraMap ℤ (ZMod 17)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 17)) = X^2 + C 7*X + C 3 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*7 = (8 : ZMod 17) := by decide
    have h2 : 6*3 = (1 : ZMod 17) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 17) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem tower_19 (r : Nat) : Irreducible (G ℚ (2*19^(r+1))) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 14*X + C 16
  let A := QuadraticAlgebra (ZMod 361) (-16) (-14)
  let z : A := ⟨0,1⟩
  let v : A := ⟨43,189⟩
  let w : A := ⟨285,172⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 19))) := by
    have hq : q.map (algebraMap ℤ (ZMod 19)) = X^2 + C 14*X + C 16 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (14:ZMod 19)*X+C 16 : (ZMod 19)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 14*X+C 16 : (ZMod 19)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 19, x^2+14*x+16 ≠ 0) x
  have hbase : G (ZMod 19) 2 = C 6 * q.map (algebraMap ℤ (ZMod 19)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 19)) = X^2 + C 14*X + C 16 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*14 = (8 : ZMod 19) := by decide
    have h2 : 6*16 = (1 : ZMod 19) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 19) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem tower_23 (r : Nat) : Irreducible (G ℚ (2*23^(r+1))) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 9*X + C 4
  let A := QuadraticAlgebra (ZMod 529) (-4) (-9)
  let z : A := ⟨0,1⟩
  let v : A := ⟨83,459⟩
  let w : A := ⟨184,70⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 23))) := by
    have hq : q.map (algebraMap ℤ (ZMod 23)) = X^2 + C 9*X + C 4 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (9:ZMod 23)*X+C 4 : (ZMod 23)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 9*X+C 4 : (ZMod 23)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 23, x^2+9*x+4 ≠ 0) x
  have hbase : G (ZMod 23) 2 = C 6 * q.map (algebraMap ℤ (ZMod 23)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 23)) = X^2 + C 9*X + C 4 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*9 = (8 : ZMod 23) := by decide
    have h2 : 6*4 = (1 : ZMod 23) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 23) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem tower_29 (r : Nat) : Irreducible (G ℚ (2*29^(r+1))) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 11*X + C 5
  let A := QuadraticAlgebra (ZMod 841) (-5) (-11)
  let z : A := ⟨0,1⟩
  let v : A := ⟨192,550⟩
  let w : A := ⟨29,291⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 29))) := by
    have hq : q.map (algebraMap ℤ (ZMod 29)) = X^2 + C 11*X + C 5 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (11:ZMod 29)*X+C 5 : (ZMod 29)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 11*X+C 5 : (ZMod 29)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 29, x^2+11*x+5 ≠ 0) x
  have hbase : G (ZMod 29) 2 = C 6 * q.map (algebraMap ℤ (ZMod 29)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 29)) = X^2 + C 11*X + C 5 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*11 = (8 : ZMod 29) := by decide
    have h2 : 6*5 = (1 : ZMod 29) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 29) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


theorem tower_47 (r : Nat) : Irreducible (G ℚ (2*47^(r+1))) := by
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  let q : ℤ[X] := X^2 + C 17*X + C 8
  let A := QuadraticAlgebra (ZMod 2209) (-8) (-17)
  let z : A := ⟨0,1⟩
  let v : A := ⟨77,2161⟩
  let w : A := ⟨893,48⟩
  have hmon : q.Monic := by dsimp [q]; monicity!
  have hirr : Irreducible (q.map (algebraMap ℤ (ZMod 47))) := by
    have hq : q.map (algebraMap ℤ (ZMod 47)) = X^2 + C 17*X + C 8 := by simp [q, map_ofNat]
    rw [hq]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hdeg : (X^2+C (17:ZMod 47)*X+C 8 : (ZMod 47)[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]; decide
    · intro x
      change (X^2+C 17*X+C 8 : (ZMod 47)[X]).eval x ≠ 0
      simpa using (by decide : ∀ x : ZMod 47, x^2+17*x+8 ≠ 0) x
  have hbase : G (ZMod 47) 2 = C 6 * q.map (algebraMap ℤ (ZMod 47)) := by
    rw [G_two]
    have hq : q.map (algebraMap ℤ (ZMod 47)) = X^2 + C 17*X + C 8 := by simp [q, map_ofNat]
    rw [hq]
    rw [mul_add, mul_add, ← mul_assoc, ← C_mul, ← C_mul]
    have h5 : 6*17 = (8 : ZMod 47) := by decide
    have h2 : 6*8 = (1 : ZMod 47) := by decide
    rw [h5,h2,C_1]
    ring
  apply quad_tower (p := 47) (r := r+1) (by decide) q hmon hirr (by decide) hbase
  apply quadraticCycle (A := A) q z v w r
  · simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel


end OMA.R_oeis_a002893_R1_H2_R3_H2_R1

namespace OMA.R_oeis_a002893_R1_H2_R3_H2_R1

/-! The remaining even degrees exclude the six certified towers; odd degrees are unchanged. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ a : ℕ, n ≠ 2*5^(a+1)) → (∀ a : ℕ, n ≠ 2*7^(a+1)) →
    Even n →
    (∀ r : ℕ, n ≠ 2*11^(r+1)) →
    (∀ r : ℕ, n ≠ 2*17^(r+1)) →
    (∀ r : ℕ, n ≠ 2*19^(r+1)) →
    (∀ r : ℕ, n ≠ 2*23^(r+1)) →
    (∀ r : ℕ, n ≠ 2*29^(r+1)) →
    (∀ r : ℕ, n ≠ 2*47^(r+1)) →
    Irreducible (OMA.S_oeis_a002893.g n)

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
    (∀ a : ℕ, n ≠ 2*5^(a+1)) → (∀ a : ℕ, n ≠ 2*7^(a+1)) →
    Odd n → Irreducible (OMA.S_oeis_a002893.g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R3.H2 := by
  intro h1 h2 n hn hp h5 h7
  by_cases he : Even n
  · by_cases h11 : ∃ r : ℕ, n = 2*11^(r+1)
    · obtain ⟨r, rfl⟩ := h11
      simpa [G, OMA.S_oeis_a002893.g] using eleven_tower r
    · by_cases h17 : ∃ r : ℕ, n = 2*17^(r+1)
      · obtain ⟨r, rfl⟩ := h17
        simpa [G, OMA.S_oeis_a002893.g] using tower_17 r
      · by_cases h19 : ∃ r : ℕ, n = 2*19^(r+1)
        · obtain ⟨r, rfl⟩ := h19
          simpa [G, OMA.S_oeis_a002893.g] using tower_19 r
        · by_cases h23 : ∃ r : ℕ, n = 2*23^(r+1)
          · obtain ⟨r, rfl⟩ := h23
            simpa [G, OMA.S_oeis_a002893.g] using tower_23 r
          · by_cases h29 : ∃ r : ℕ, n = 2*29^(r+1)
            · obtain ⟨r, rfl⟩ := h29
              simpa [G, OMA.S_oeis_a002893.g] using tower_29 r
            · by_cases h47 : ∃ r : ℕ, n = 2*47^(r+1)
              · obtain ⟨r, rfl⟩ := h47
                simpa [G, OMA.S_oeis_a002893.g] using tower_47 r
              · exact h1 n hn hp h5 h7 he
                  (fun r hr => h11 ⟨r, hr⟩)
                  (fun r hr => h17 ⟨r, hr⟩)
                  (fun r hr => h19 ⟨r, hr⟩)
                  (fun r hr => h23 ⟨r, hr⟩)
                  (fun r hr => h29 ⟨r, hr⟩)
                  (fun r hr => h47 ⟨r, hr⟩)
  · exact h2 n hn hp h5 h7 (Nat.not_even_iff_odd.mp he)

end OMA.R_oeis_a002893_R1_H2_R3_H2_R1
