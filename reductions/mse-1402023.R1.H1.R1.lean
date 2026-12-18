import OMAReductions.R_mse_1402023_R1
import Mathlib.FieldTheory.Finite.Basic

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace OMA.R_mse_1402023_R1_H1_R1

theorem blockSum (p t m : ℕ) :
    (∑ i ∈ Finset.range (t*m), p^i) =
      (∑ i ∈ Finset.range m, (p^t)^i) * (∑ i ∈ Finset.range t, p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => (p^t)^i)]
    simp_rw [pow_add p (t*m)]
    rw [← Finset.mul_sum, add_mul, pow_mul]

theorem shift (p a d : ℕ) : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) p (d+a) = (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) p d + p^d * (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) p a := by
  dsimp only
  rw [Finset.sum_range_add,Finset.mul_sum]
  simp_rw [pow_add]

theorem block_pos (a : ℕ) {m : ℕ} (hm : 0<m) : 0 < (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) a m := by
  dsimp only
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,Finset.mem_range.mpr hm,by simp⟩

theorem sigma_product {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) :
    σ 1 (n^k) = ∏ q ∈ n.primeFactors, (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (n.factorization q*k+1) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero _ hn),
    Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow _ hk]
  apply Finset.prod_congr rfl
  intro q hq
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,mul_comm k,
    sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]

theorem row_dvd {n q : ℕ} (hn : n≠0) (hq : q∈n.primeFactors) :
    (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (n.factorization q+1) ∣ σ 1 n := by
  have H := sigma_product (k:=1) hn one_ne_zero
  simp only [pow_one,mul_one] at H
  rw [H]
  exact Finset.dvd_prod_of_mem _ hq

theorem block_increasing {q : ℕ} (hq : 0<q) : StrictMono ((fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q) := by
  intro a b h
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h.le
  have hd0 : 0<d := by omega
  rw [hd,shift]
  have H := Nat.mul_pos (pow_pos hq a) (block_pos q hd0)
  omega

theorem block_one {L q d : ℕ} (h : q ≡ 1 [MOD L]) :
    (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q d ≡ d [MOD L] := by
  induction d with
  | zero => exact Nat.ModEq.refl _
  | succ d ih =>
    change (∑ i ∈ Finset.range (d+1), q^i) ≡ d+1 [MOD L]
    rw [Finset.sum_range_succ]
    exact ih.add (by simpa using h.pow d)

theorem self_le_sigma {x : ℕ} (hx : x≠0) : x≤σ 1 x := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors.2 ⟨dvd_refl _,hx⟩)

theorem block_mod_one {q : ℕ} (hq : Odd q) (L : ℕ) :
    (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L ≡ L [MOD 2] :=
  block_one (show q ≡ 1 [MOD 2] from Nat.odd_iff.mp hq)

theorem block_two (q : ℕ) : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 2=1+q := by simp [Finset.sum_range_succ,add_comm]

theorem no_two_base {n e : ℕ} (hn : n≠0) (S : σ 1 n=2^e) : 2∉n.primeFactors := by
  intro H
  have D := row_dvd hn H
  rw [S] at D
  change (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) 2 (n.factorization 2+1) ∣ 2^e at D
  obtain ⟨j,_,J⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 D
  have hn2 : n.factorization 2≠0 := by apply Finsupp.mem_support_iff.1; simpa using H
  have B : 1<(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) 2 (n.factorization 2+1) := by
    simpa using block_increasing (by decide : 0<2)
      (show 1<n.factorization 2+1 by omega)
  have j0 : j≠0 := by intro E; rw [E,pow_zero] at J; omega
  have E : 2∣(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) 2 (n.factorization 2+1) := J ▸ dvd_pow_self 2 j0
  have G := shift 2 (n.factorization 2) 1
  rw [show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) 2 1=1 by simp,pow_one,Nat.add_comm 1] at G
  rw [G] at E
  omega

theorem odd_four_forbidden {q L e : ℕ} (hq : Odd q) (qh : 1<q)
    (D : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L∣2^e) : ¬4∣L := by
  intro F
  obtain ⟨t,ht⟩ := F
  have A : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 4 ∣ (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L := by
    rw [ht,show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (4*t)=(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^4) t*(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 4 from blockSum _ _ _]
    exact dvd_mul_left _ _
  have B : 1+q^2 ∣ (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 4 := by
    have E : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 4=(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) 2*(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 2 := blockSum q 2 2
    rw [E,block_two (q^2)]
    exact dvd_mul_right _ _
  obtain ⟨j,_,J⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (B.trans (A.trans D))
  have V : (1+q^2)%4=2 := by
    have h := Nat.odd_iff.mp hq
    rcases show q%4=1 ∨ q%4=3 by omega with h|h
    · rw [Nat.add_mod,Nat.pow_mod,h]
    · rw [Nat.add_mod,Nat.pow_mod,h]
  have j2 : 2≤j := by
    by_contra! H
    interval_cases j <;> norm_num at J <;> nlinarith
  have Z : 4∣2^j := by simpa using (pow_dvd_pow (2:ℕ) j2)
  exact (by omega : False)

theorem row_squarefree {q L e : ℕ} (hq : Odd q) (qh : 1<q) (hL : 1<L)
    (D : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L∣2^e) : L=2 ∧ ∃ j : ℕ, 2≤j ∧ q+1=2^j := by
  obtain ⟨j,_,J⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 D
  have B : 1<(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L := by
    simpa using block_increasing (by omega : 0<q) hL
  have j0 : j≠0 := by intro E; rw [E,pow_zero] at J; omega
  have d2 : 2∣(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L := J ▸ dvd_pow_self 2 j0
  have M := block_mod_one hq L
  change (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q L%2=L%2 at M
  have L2 : 2∣L := by omega
  obtain ⟨m,E⟩ := L2
  have mO : Odd m := by
    have F := odd_four_forbidden hq qh D
    rw [E] at F
    exact Nat.odd_iff.mpr (by omega)
  have U : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) m∣2^e := by
    rw [E,show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (2*m)=(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) m*(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 2 from blockSum _ _ _] at D
    exact (dvd_mul_right _ _).trans D
  have O := block_mod_one (show Odd (q^2) from hq.pow) m
  change (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) m%2=m%2 at O
  obtain ⟨k,_,K⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 U
  have k0 : k=0 := by
    by_contra! qk
    have t : 2∣(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) m := K ▸ dvd_pow_self 2 qk
    have h := Nat.odd_iff.mp mO
    omega
  have m1 : m=1 := by
    by_contra! h
    have ml : 1<m := by omega
    have B' : 1<(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^2) m := by
      simpa using block_increasing (by positivity : 0<q^2) ml
    rw [k0,pow_zero] at K
    omega
  have L2 : L=2 := by omega
  rw [L2,block_two,add_comm] at J
  have j2 : 2≤j := by
    by_contra! H
    interval_cases j <;> norm_num at J <;> omega
  exact ⟨L2,j,j2,J⟩

theorem all_rows {n e : ℕ} (hn : n≠0) (S : σ 1 n=2^e) :
    ∀ q∈n.primeFactors, n.factorization q=1 ∧
       2≤(q+1).factorization 2 ∧ q+1=2^((q+1).factorization 2) := by
  intro q Q
  have qp := Nat.prime_of_mem_primeFactors Q
  have hqo : Odd q := qp.odd_of_ne_two (fun E => no_two_base hn S (E ▸ Q))
  have a0 : n.factorization q≠0 := by apply Finsupp.mem_support_iff.1; simpa using Q
  have D := row_dvd hn Q
  rw [S] at D
  obtain ⟨L,j,j2,E⟩ := row_squarefree hqo qp.one_lt (by omega : 1<n.factorization q+1) D
  have J : (q+1).factorization 2=j := by
    conv_lhs => rw [E]
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.prime_two.factorization_self,mul_one]
  exact ⟨by omega,J.symm ▸ j2,J.symm ▸ E⟩

theorem finite_bernoulli (S : Finset ℕ) :
    1-(∑ j∈S, (fun (e : ℕ) => (1/2:ℚ)^e) j) ≤ ∏ j∈S, (1-(fun (e : ℕ) => (1/2:ℚ)^e) j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S h IH =>
    rw [Finset.prod_insert h,Finset.sum_insert h]
    have h0 : 0≤(fun (e : ℕ) => (1/2:ℚ)^e) j := by positivity
    have h1 : (fun (e : ℕ) => (1/2:ℚ)^e) j≤1 := by dsimp only; exact pow_le_one₀ (by norm_num) (by norm_num)
    have G := mul_le_mul_of_nonneg_left IH (sub_nonneg.mpr h1)
    have E : 0≤∑ j∈S, (fun (e : ℕ) => (1/2:ℚ)^e) j := Finset.sum_nonneg (fun i _ => by positivity)
    nlinarith [mul_nonneg h0 E]

theorem shifted_sum (k : ℕ) :
    (∑ j∈Finset.range k, (fun (e : ℕ) => (1/2:ℚ)^e) (j+3)) = (1:ℚ)/4*(1-(fun (e : ℕ) => (1/2:ℚ)^e) k) := by
  induction k with
  | zero => norm_num []
  | succ k IH =>
    rw [Finset.sum_range_succ,IH]
    dsimp only
    rw [pow_add ((1:ℚ)/2) k 3, pow_succ ((1:ℚ)/2) k]
    ring

theorem tail_sum {S : Finset ℕ} (h : ∀ j∈S, 3≤j) : ∑ j∈S, (fun (e : ℕ) => (1/2:ℚ)^e) j ≤ 1/4 := by
  let T := S.image (fun j => j-3)
  have inj : Set.InjOn (fun j : ℕ => j-3) (S : Set ℕ) := by
    intro a ha b hb E
    have A := h a ha
    have B := h b hb
    dsimp only at E
    omega
  have Eq : (∑ j∈T, (fun (e : ℕ) => (1/2:ℚ)^e) (j+3))=∑ j∈S, (fun (e : ℕ) => (1/2:ℚ)^e) j := by
    rw [show T=S.image (fun j => j-3) by rfl,Finset.sum_image inj]
    exact Finset.sum_congr rfl fun j hj => by rw [Nat.sub_add_cancel (h j hj)]
  let k := T.sup id+1
  have sm : T⊆Finset.range k := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj))
  have C := Finset.sum_le_sum_of_subset_of_nonneg sm
    (f:=fun j => (fun (e : ℕ) => (1/2:ℚ)^e) (j+3)) (fun j _ _ => by positivity)
  rw [Eq,shifted_sum] at C
  have G : 0≤(fun (e : ℕ) => (1/2:ℚ)^e) k := by positivity
  linarith

theorem inv_product {S : Finset ℕ} (h : ∀ j∈S, 2≤j) :
    (9:ℚ)/16≤∏ j∈S,(1-(fun (e : ℕ) => (1/2:ℚ)^e) j) := by
  by_cases h2 : 2∈S
  · have Tail : ∀ j∈S.erase 2, 3≤j := by
      intro j hj
      obtain ⟨D,M⟩ := Finset.mem_erase.mp hj
      have H := h j M
      omega
    have T := (show (3:ℚ)/4 ≤ 1-∑ j∈S.erase 2, (fun (e : ℕ) => (1/2:ℚ)^e) j by linarith [tail_sum Tail]).trans
      (finite_bernoulli (S.erase 2))
    rw [←Finset.mul_prod_erase _ _ h2,show (1:ℚ)-(fun (e : ℕ) => (1/2:ℚ)^e) 2=3/4 by norm_num []]
    linarith
  · have Tail : ∀ j∈S, 3≤j := by
      intro j hj
      have E : j≠2 := fun e => h2 (e ▸ hj)
      have H := h j hj
      omega
    have T := (show (3:ℚ)/4 ≤ 1-∑ j∈S, (fun (e : ℕ) => (1/2:ℚ)^e) j by linarith [tail_sum Tail]).trans
      (finite_bernoulli S)
    linarith

theorem two_ratio {n e : ℕ} (hn : n≠0) (S : σ 1 n=2^e) :
    (σ 1 n:ℚ)/(n:ℚ)≤16/9 := by
  let E (q : ℕ) := (q+1).factorization 2
  have R := all_rows hn S
  have I : Set.InjOn E (n.primeFactors : Set ℕ) := by
    intro a A b B H
    have E1 := (R a A).2.2
    have E2 := (R b B).2.2
    change (a+1).factorization 2=(b+1).factorization 2 at H
    rw [H,←E2] at E1
    omega
  have P := Nat.prod_factorization_pow_eq_self hn
  rw [Nat.prod_factorization_eq_prod_primeFactors] at P
  have P' : (∏ q∈n.primeFactors,q)=n := by
    exact (Finset.prod_congr rfl fun q hq => by rw [(R q hq).1,pow_one]).symm.trans P
  have H := sigma_product (k:=1) hn one_ne_zero
  simp only [pow_one,mul_one] at H
  have H' : σ 1 n = ∏ q∈n.primeFactors,(q+1) := by
    rw [H]
    exact Finset.prod_congr rfl fun q hq => by rw [(R q hq).1]; simp [Finset.sum_range_succ,add_comm]
  have F : (n:ℚ)/(σ 1 n:ℚ)=∏ j∈n.primeFactors.image E,(1-(fun (e : ℕ) => (1/2:ℚ)^e) j) := by
    nth_rw 1 [←P',H']
    rw [Nat.cast_prod,Nat.cast_prod,←Finset.prod_div_distrib,Finset.prod_image I]
    apply Finset.prod_congr rfl
    intro q Q
    have eqQ : (q:ℚ)+1=(2:ℚ)^(E q) := by exact_mod_cast (R q Q).2.2
    simp only [Nat.cast_add,Nat.cast_one]
    rw [div_pow,one_pow]
    rw [←eqQ]
    have q0 : (q:ℚ)+1≠0 := by positivity
    field_simp
    ring
  have bound := inv_product (S:=n.primeFactors.image E)
    (fun j hj => by obtain ⟨q,Q,rfl⟩ := Finset.mem_image.mp hj; exact (R q Q).2.1)
  rw [←F] at bound
  have hs : (0:ℚ)<σ 1 n := by exact_mod_cast sigma_pos 1 n hn
  have hn' : (0:ℚ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').2
  have A := (le_div_iff₀ hs).1 bound
  linarith

theorem no_two_power {n e : ℕ} (hn : 1<n) (S : σ 1 n=2^e)
    (he : σ 1 (σ 1 n ^ σ 0 n) = (2^(σ 0 n+1)-1)*σ 1 (n^σ 0 n)) : False := by
  let k := σ 0 n
  have E := he
  change σ 1 (σ 1 n ^ k)=(2^(k+1)-1)*σ 1 (n^k) at E
  have hk : 2≤k := by
    change 2≤σ 0 n
    rw [sigma_zero_apply]
    have H : ({1,n}:Finset ℕ)⊆n.divisors := by
      simp [Finset.insert_subset_iff, Nat.mem_divisors,show n≠0 by omega]
    simpa [show 1≠n by omega] using Finset.card_le_card H
  have Z : 0<k := by omega
  have NN : 0<n := by omega
  have x0 : (0:ℚ)<(n:ℚ)^k := by positivity
  have R := two_ratio (show n≠0 by omega) S
  have H : σ 1 (σ 1 n ^ k)<2*(σ 1 n)^k := by
    rw [S,←pow_mul]
    rw [sigma_one_apply_prime_pow Nat.prime_two]
    have G := geom_sum_mul_add 1 (e*k+1)
    simp only [Nat.reduceAdd,mul_one,pow_succ] at G
    omega
  have U := (Nat.mul_le_mul_left (2^(k+1)-1) (self_le_sigma (pow_ne_zero _ NN.ne'))).trans_lt (E.symm ▸ H)
  have K : (7:ℚ)/8< (((σ 1 n:ℚ)/(n:ℚ))/2)^k := by
    have aux : 0<(2:ℕ)^k := by positivity
    have M : (7:ℕ)*2^k ≤ 4*(2^(k+1)-1) := by
      have P : 4≤(2:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
      rw [pow_succ]
      omega
    have D := calc
      (7:ℕ)*2^k*n^k ≤ (4*(2^(k+1)-1))*n^k := Nat.mul_le_mul_right _ M
      _ = 4*((2^(k+1)-1)*n^k) := by ring
      _ < 4*(2*(σ 1 n)^k) := Nat.mul_lt_mul_of_pos_left U (by decide : 0<(4:ℕ))
      _ = 8*(σ 1 n)^k := by ring
    have Dq : (7:ℚ)*(2:ℚ)^k*(n:ℚ)^k < 8*(σ 1 n:ℚ)^k := by exact_mod_cast D
    rw [show (σ 1 n:ℚ)/(n:ℚ)/2=(σ 1 n:ℚ)/(2*(n:ℚ)) by ring,div_pow,mul_pow]
    apply (lt_div_iff₀ (by positivity)).2
    linarith
  have W : (8/9:ℚ)^k≤(8/9:ℚ)^2 := by
    obtain ⟨j,E⟩ := Nat.exists_eq_add_of_le hk
    rw [E,pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have Q : (((σ 1 n:ℚ)/(n:ℚ))/2)^k ≤ (8/9:ℚ)^2 :=
    (pow_le_pow_left₀ (by positivity) (show (σ 1 n:ℚ)/(n:ℚ)/2≤8/9 by linarith) k).trans W
  linarith only [K.trans_le Q]

theorem pow_cycle {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p) :
    q^(p*(p-1)) ≡ 1 [MOD p^2] := by
  have H := Nat.ModEq.pow_totient (hq.pow_right 2)
  rw [Nat.totient_prime_pow hp (by decide : 0 < (2:ℕ)),show (2:ℕ)-1=1 by decide,
    pow_one] at H
  exact H

theorem cycle_block_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Coprime p) :
    p ∣ (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (p*(p-1)) := by
  rw [mul_comm p (p-1),show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q ((p-1)*p)=(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^(p-1)) p * (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (p-1)
    from blockSum _ _ _]
  have H := block_one (Nat.ModEq.pow_card_sub_one_eq_one hp hq) (d:=p)
  exact dvd_mul_of_dvd_left (Nat.modEq_zero_iff_dvd.1 (H.trans (Nat.modEq_zero_iff_dvd.2 (dvd_refl p)))) _

theorem coprime_row {p q k b : ℕ} (hp : p.Prime) (hq : q.Coprime p)
    (hk : (p*(p-1))*p ∣ k) : (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (b*k+1) ≡ 1 [MOD p^2] := by
  obtain ⟨c,rfl⟩ := hk
  have hshape : b*(p*(p-1)*p*c)+1=1+(p*(p-1))*(p*(b*c)) := by ring
  rw [hshape,shift,show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q 1=1 by simp,pow_one,
    show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q ((p*(p-1))*(p*(b*c)))=
      (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^(p*(p-1))) (p*(b*c))*(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (p*(p-1)) from blockSum _ _ _]
  suffices D : p^2 ∣ q*((fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) (q^(p*(p-1))) (p*(b*c))*(fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (p*(p-1))) by
    simpa only [add_zero] using (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.2 D)
  apply dvd_mul_of_dvd_right
  rw [pow_two]
  apply Nat.mul_dvd_mul
  · have H := (block_one (pow_cycle hp hq) (d:=p*(b*c))).of_dvd
      (dvd_pow_self p (by decide : (2:ℕ) ≠ 0))
    exact Nat.modEq_zero_iff_dvd.1 (H.trans (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right p _)))
  · exact cycle_block_dvd hp hq

theorem marker_row {p k b : ℕ} (h : 0 < b*k) :
    (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) p (b*k+1) ≡ 1+p [MOD p^2] := by
  rw [show b*k+1=2+(b*k-1) by omega,shift,show (fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) p 2=1+p by
    simp [Finset.sum_range_succ]]
  exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.2 (dvd_mul_right _ _))

theorem bank_mod {p n k : ℕ} (hp : p.Prime) (hn : n≠0) (hk : k≠0)
    (hD : (p*(p-1))*p ∣ k) :
    σ 1 (n^k) ≡ (if p ∣ n then 1+p else 1) [MOD p^2] := by
  rw [sigma_product hn hk]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast only [Nat.cast_prod]
  have H (q : ℕ) (hq : q∈n.primeFactors) :
      (↑((fun (base len : ℕ) => ∑ i ∈ Finset.range len, base^i) q (n.factorization q*k+1)):ZMod (p^2)) = if q=p then ↑(1+p:ℕ) else 1 := by
    split_ifs with he
    · subst q
      apply (ZMod.natCast_eq_natCast_iff _ _ _).2
      exact marker_row (Nat.mul_pos (Nat.pos_of_ne_zero
        (hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)).ne') (Nat.pos_of_ne_zero hk))
    · have hc : q.Coprime p := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.2
        (fun h => he ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).1 h))
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).2
        (coprime_row (b:=n.factorization q) hp hc hD)
  rw [Finset.prod_congr rfl H,Finset.prod_ite_eq']
  have he : p∈n.primeFactors ↔ p ∣ n := by
    simp [Nat.mem_primeFactors,hp,hn]
  by_cases hd : p ∣ n <;> simp [hd,he]

theorem multiplier_one {p k : ℕ} (hp : p.Prime) (hodd : p≠2)
    (hD : (p*(p-1))*p ∣ k) : 2^(k+1)-1 ≡ 1 [MOD p^2] := by
  have hc : (2:ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.2
    (fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h).symm)
  obtain ⟨c,hc'⟩ := hD
  have H := (pow_cycle hp hc).pow (p*c)
  rw [← pow_mul,← mul_assoc,← hc',one_pow] at H
  have H' := H.mul_right 2
  rw [← pow_succ,one_mul] at H'
  exact (Nat.ModEq.sub Nat.one_le_two_pow (by decide) H' (Nat.ModEq.refl 1))

theorem indicator_match {p n s k : ℕ} (hp : p.Prime) (hodd : p≠2)
    (hn : n≠0) (hs : s≠0) (hk : k≠0) (hD : (p*(p-1))*p ∣ k)
    (he : σ 1 (s^k)=(2^(k+1)-1)*σ 1 (n^k)) : p ∣ n ↔ p ∣ s := by
  have H : σ 1 (s^k) ≡ σ 1 (n^k) [MOD p^2] := by
    rw [he]
    simpa only [one_mul] using (multiplier_one hp hodd hD).mul_right (σ 1 (n^k))
  have E := (bank_mod hp hs hk hD).symm.trans (H.trans (bank_mod hp hn hk hD))
  have Hbad (h : 1+p ≡ 1 [MOD p^2]) : False := by
    have h' : p ≡ 0 [MOD p^2] := Nat.ModEq.add_left_cancel' 1 (by simpa using h)
    have D := Nat.le_of_dvd hp.pos (Nat.modEq_zero_iff_dvd.1 h')
    rw [pow_two] at D
    nlinarith [hp.two_le]
  by_cases hx : p ∣ n <;> by_cases hy : p ∣ s
  · simp [hx,hy]
  · exact False.elim (Hbad (by simpa [hx,hy] using E.symm))
  · exact False.elim (Hbad (by simpa [hx,hy] using E))
  · simp [hx,hy]

/-- For even input, it suffices to rule out odd divisor sum. -/
def H1 : Prop :=
  ∀ n : ℕ, 0<n → Even n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2^(σ 0 n+1)-1)*σ 1 (n^σ 0 n) →
    Even (σ 1 n)

/-- At odd primes, only the non-marker and non-dyadic cases remain. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1<n → p.Prime → p≠2 → p∣n →
    ¬ ((p*(p-1))*p ∣ σ 0 n) → (∀ e : ℕ, σ 1 n≠2^e) →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2^(σ 0 n+1)-1)*σ 1 (n^σ 0 n) →
    p∣σ 1 n

theorem main : H1 → H2 → OMA.R_mse_1402023_R1.H1 := by
  intro evenOutput oddSupport n p hn hp hd he
  have hn1 : 1<n := by
    have := Nat.le_of_dvd hn hd
    have := hp.two_le
    omega
  by_cases hp2 : p=2
  · subst p
    exact even_iff_two_dvd.mp (evenOutput n hn (even_iff_two_dvd.mpr hd) he)
  by_cases Mark : (p*(p-1))*p∣σ 0 n
  · exact (indicator_match hp hp2 hn.ne' (sigma_pos 1 n hn.ne').ne'
      (sigma_pos 0 n hn.ne').ne' Mark he).mp hd
  · exact oddSupport n p hn1 hp hp2 hd Mark (fun e E => no_two_power hn1 E he) he

end OMA.R_mse_1402023_R1_H1_R1

