import OMAReductions.R_oeis_a066919_R1_H1_R1

/-!
# Repeated large prime factors in square orbits of sigma

Reduction oeis-a066919.R1.H1.R1.H2.R1 of step oeis-a066919.R1.H1.R1.H2.
Credit: @kimihiro64. Uses the R1 growth bound and the order-three
calculation from @flash631 in #111195.

If the exponent of each fixed prime stays bounded, bounded divisors
larger than one propagate forward to strictly larger bounded divisors.
A bounded gap between appearances of such divisors then forces arbitrarily
many prime factors at every late step. But two consecutive squares without
a large fourth power give bounded support and a new bounded divisor.
-/

open Finset
open OMA.S_oeis_a066919 (sigma)
namespace OMA.R_oeis_a066919_R1_H1_R1_H2_R1

variable {x : ℕ → ℕ}
variable (pos : ∀ t, 1 < x t) (step : ∀ t, x (t+1) = sigma (x t))
variable (b : ∀ p : ℕ, ∃ B, ∀ t, (x t).factorization p ≤ B)

lemma product_formula (m : ℕ) (h : m ≠ 0) :
    sigma m = ∏ p ∈ m.primeFactors, ∑ i ∈ range (m.factorization p + 1), p ^ i :=
  Nat.sum_divisors h

include b in
lemma component_bound (C : ℕ) :
    ∃ U : ℕ, 1 ≤ U ∧ ∀ t p : ℕ, p ≤ C →
      (∑ i ∈ range ((x t).factorization p + 1), p ^ i) ≤ U := by
  choose B hB using b
  let g (p : ℕ) := ∑ i ∈ range (B p + 1), p ^ i
  refine ⟨(∑ p ∈ range (C+1), g p) + 1, by omega, ?_⟩
  intro t p hp
  have hle : (∑ i ∈ range ((x t).factorization p + 1), p ^ i) ≤ g p :=
    sum_le_sum_of_subset (range_mono (Nat.succ_le_succ (hB p t)))
  exact hle.trans ((single_le_sum (f := g) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show p < C+1 by omega))).trans (Nat.le_succ _))

include pos step b in
lemma propagate (C : ℕ) :
    ∃ U : ℕ, ∀ t d : ℕ, 1 < d → d ≤ C → d ∣ x t →
      ∃ z : ℕ, d < z ∧ z ≤ U ∧ z ∣ x (t+1) := by
  obtain ⟨U,u,bound⟩ := component_bound b C
  refine ⟨U^(C+1),?_⟩
  intro t d hd dc dv
  let g (p : ℕ) := ∑ i ∈ range ((x t).factorization p + 1), p ^ i
  have nz : x t ≠ 0 := by have := pos t; omega
  have dn : d ≠ 0 := by omega
  have le := (Nat.factorization_le_iff_dvd dn nz).mpr dv
  have small (p : ℕ) (m : p ∈ d.primeFactors) : p ≤ C :=
    (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors m)).trans dc
  refine ⟨∏ p ∈ d.primeFactors, g p,?_,?_,?_⟩
  · have ne : d.primeFactors.Nonempty := by
      by_contra a
      have eq := Nat.prod_primeFactors_pow_factorization dn
      rw [not_nonempty_iff_eq_empty.mp a, prod_empty] at eq
      omega
    calc
      d = ∏ p ∈ d.primeFactors, p ^ d.factorization p := Nat.prod_primeFactors_pow_factorization dn
      _ < _ := by
        refine prod_lt_prod_of_nonempty (fun p m =>
          pow_pos (Nat.prime_of_mem_primeFactors m).pos _) ?_ ne
        intro p m
        have hp := Nat.prime_of_mem_primeFactors m
        have e := hp.factorization_pos_of_dvd dn (Nat.dvd_of_mem_primeFactors m)
        have a : d.factorization p ≤ (x t).factorization p := le p
        have h0 : 1 ≤ ∑ i ∈ range ((x t).factorization p), p ^ i := by
          simpa using single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (mem_range.mpr (show 0 < (x t).factorization p by omega))
        have h1 := Nat.pow_le_pow_right hp.pos a
        unfold g
        rw [sum_range_succ]
        omega
  · have card : d.primeFactors.card ≤ C+1 := by
      rw [← card_range (C+1)]
      exact card_le_card fun p m => mem_range.mpr (Nat.lt_succ_of_le (small p m))
    calc
      _ ≤ ∏ _p ∈ d.primeFactors, U := prod_le_prod' (fun p m => bound t p (small p m))
      _ = U^d.primeFactors.card := by simp
      _ ≤ _ := Nat.pow_le_pow_right u card
  · rw [step, product_formula _ nz]
    exact prod_dvd_prod_of_subset _ _ g (Nat.primeFactors_mono dv nz)

include pos step b in
lemma advance (C L : ℕ) :
    ∃ U : ℕ, ∀ s d j : ℕ, 1 < d → d ≤ C → d ∣ x s → j ≤ L →
      ∃ z : ℕ, d + j ≤ z ∧ z ≤ U ∧ z ∣ x (s+j) := by
  induction L with
  | zero =>
    refine ⟨C,?_⟩
    intro s d j _ h m hj
    obtain rfl : j = 0 := by omega
    exact ⟨d,by omega,h,m⟩
  | succ L ih =>
    obtain ⟨V,hV⟩ := ih
    obtain ⟨W,hW⟩ := propagate pos step b V
    refine ⟨max C W,?_⟩
    intro s d j hd h m hj
    cases j with
    | zero => exact ⟨d,by omega,by omega,m⟩
    | succ j =>
      obtain ⟨a,lo,hi,da⟩ := hV s d j hd h m (by omega)
      obtain ⟨z,l,u,dz⟩ := hW (s+j) a (by omega) hi da
      exact ⟨z,by omega,by omega,dz⟩

variable {C L : ℕ} (freq : ∀ s : ℕ, ∃ i : ℕ, s ≤ i ∧ i ≤ s+L ∧
  ∃ d : ℕ, 1 < d ∧ d ≤ C ∧ d ∣ x i)

include pos step b freq in
lemma large_bounded_divisor (k : ℕ) :
    ∃ U T : ℕ, ∀ t ≥ T, ∃ z : ℕ, k < z ∧ z ≤ U ∧ z ∣ x t := by
  obtain ⟨U,hU⟩ := advance pos step b C (k+L)
  refine ⟨U,k+L,?_⟩
  intro t ht
  obtain ⟨i,lo,hi,d,hd,h,m⟩ := freq (t - (k+L))
  obtain ⟨z,l,u,dz⟩ := hU i d (t-i) hd h m (by omega)
  rw [show i+(t-i)=t by omega] at dz
  exact ⟨z,by omega,u,dz⟩

include pos step b freq in
lemma many_primes (m : ℕ) :
    ∃ R T : ℕ, ∀ t ≥ T, m ≤ ((x t).primeFactors.filter fun p => p ≤ R).card := by
  induction m with
  | zero => exact ⟨0,0,fun _ _ => Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨R,T,hT⟩ := ih
    obtain ⟨U,u,bd⟩ := component_bound b R
    obtain ⟨V,W,big⟩ := large_bounded_divisor pos step b freq (U^(R+1))
    refine ⟨max R V,max T W,?_⟩
    intro t ht
    obtain ⟨z,hz,v,dv⟩ := big t (by omega)
    have zn : z ≠ 0 := by omega
    have xn : x t ≠ 0 := by have := pos t; omega
    have existsLarge : ∃ q ∈ z.primeFactors, R < q := by
      by_contra! small
      have ct : z.primeFactors.card ≤ R+1 := by
        rw [← card_range (R+1)]
        exact card_le_card fun p m => mem_range.mpr (Nat.lt_succ_of_le (small p m))
      have le := (Nat.factorization_le_iff_dvd zn xn).mpr dv
      apply hz.not_ge
      calc
        z = ∏ p ∈ z.primeFactors, p ^ z.factorization p := Nat.prod_primeFactors_pow_factorization zn
        _ ≤ ∏ _p ∈ z.primeFactors, U := by
          apply prod_le_prod'
          intro p hp
          apply le_trans _ (bd t p (small p hp))
          apply single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
          exact mem_range.mpr (Nat.lt_succ_of_le (le p))
        _ = U^z.primeFactors.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right u ct
    obtain ⟨q,hq,high⟩ := existsLarge
    let S := (x t).primeFactors.filter fun p => p ≤ R
    have nmem : q ∉ S := fun h => high.not_ge (mem_filter.mp h).2
    have low := Nat.le_of_dvd (Nat.pos_of_ne_zero zn) (Nat.dvd_of_mem_primeFactors hq)
    calc
      _ ≤ S.card + 1 := Nat.succ_le_succ (hT t (by omega))
      _ = (insert q S).card := (card_insert_of_notMem nmem).symm
      _ ≤ _ := by
        apply card_le_card
        intro r hr
        rcases mem_insert.mp hr with rfl|h
        · exact mem_filter.mpr ⟨Nat.primeFactors_mono dv xn hq,by omega⟩
        · obtain ⟨mem,small⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem,by omega⟩

variable (sq : ∀ t : ℕ, IsSquare (x t))

include pos sq in
lemma exact_two (t p : ℕ) (m : p ∈ (x t).primeFactors) (low : ¬ p^4 ∣ x t) :
    (∑ i ∈ range ((x t).factorization p + 1), p ^ i) = p^2+p+1 := by
  have hn : x t ≠ 0 := by have := pos t; omega
  have hp := Nat.prime_of_mem_primeFactors m
  have posp := hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors m)
  have small : (x t).factorization p < 4 :=
    lt_of_not_ge fun h => low ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have ev : Even ((x t).factorization p) := by
    obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp (sq t)
    rw [hz,Nat.factorization_pow,Finsupp.smul_apply, two_smul]
    exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := ev
  rw [show (x t).factorization p = 2 by omega]
  norm_num [sum_range_succ]
  ring

include pos step b sq in
lemma next_residues (K : ℕ) :
    ∃ R ≥ K+3, ∀ t : ℕ, (∀ p : ℕ, p.Prime → K < p → ¬ p^4 ∣ x t) →
      ∀ q ∈ (x (t+1)).primeFactors, R < q → q % 3 = 1 := by
  obtain ⟨U,_,bound⟩ := component_bound b K
  refine ⟨K+3+U,by omega,?_⟩
  intro t clean q m big
  have hq := Nat.prime_of_mem_primeFactors m
  have dv := Nat.dvd_of_mem_primeFactors m
  have hn : x t ≠ 0 := by have := pos t; omega
  rw [step, product_formula _ hn] at dv
  obtain ⟨p,hp,d⟩ := (hq.prime.dvd_finsetProd_iff _).mp dv
  have high : K < p := by
    by_contra! low
    have nz : 0 < ∑ i ∈ range ((x t).factorization p + 1), p ^ i := by
      have h := single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (show 0 < (x t).factorization p + 1 by omega))
      rw [pow_zero] at h
      exact h
    have := (Nat.le_of_dvd nz d).trans (bound t p low)
    omega
  rw [exact_two pos sq t p hp (clean p (Nat.prime_of_mem_primeFactors hp) high)] at d
  rcases OmaSigmaSquarefree.prime_dvd_component hq d with h|h
  · omega
  · exact h

include pos step sq in
lemma charge (s K R : ℕ) (hr : K ≤ R)
    (clean : ∀ p : ℕ, p.Prime → K < p → ¬ p^4 ∣ x s)
    (res : ∀ p ∈ (x s).primeFactors, R < p → p % 3 = 1) :
    3 ^ ((x s).primeFactors.filter fun p => R < p).card ∣ x (s+1) := by
  let A := (x s).primeFactors.filter fun p => R < p
  let g (p : ℕ) := ∑ i ∈ range ((x s).factorization p + 1), p ^ i
  have each (p : ℕ) (hp : p ∈ A) : 3 ∣ g p := by
    obtain ⟨m,hi⟩ := mem_filter.mp hp
    unfold g
    rw [exact_two pos sq s p m (clean p (Nat.prime_of_mem_primeFactors m) (by omega))]
    have h : p ≡ 1 [MOD 3] := res p m hi
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using ((h.pow 2).add h).add_right 1
  have part : 3^A.card ∣ ∏ p ∈ A, g p := by
    simpa only [prod_const] using prod_dvd_prod_of_dvd (fun _ : ℕ => (3 : ℕ)) g each
  rw [step, product_formula _ (show x s ≠ 0 by have := pos s; omega)]
  exact part.trans (prod_dvd_prod_of_subset _ _ g (filter_subset _ _))

include pos step b sq in
lemma windows (K L T : ℕ) :
    ∃ s ≥ T, ∀ t : ℕ, s ≤ t → t ≤ s+L →
      ∃ p : ℕ, p.Prime ∧ K < p ∧ (p^4 ∣ x t ∨ p^4 ∣ x (t+1)) := by
  by_contra! nope
  obtain ⟨R,hr,res⟩ := next_residues pos step b sq K
  obtain ⟨B,hB⟩ := b 3
  have pair (s : ℕ) :
      ∃ i : ℕ, s ≤ i ∧ i ≤ s+(T+L+1) ∧
        3 ^ ((x i).primeFactors.filter fun p => R < p).card ∣ x (i+1) := by
    obtain ⟨t,lo,hi,h⟩ := nope (s+T) (by omega)
    refine ⟨t+1,by omega,by omega,?_⟩
    exact charge pos step sq (t+1) K R (by omega)
      (fun p hp big => (h p hp big).2)
      (res t (fun p hp big => (h p hp big).1))
  have seed : ∀ s : ℕ, ∃ i : ℕ, s ≤ i ∧ i ≤ s+(T+L+2) ∧
      ∃ d : ℕ, 1 < d ∧ d ≤ R ∧ d ∣ x i := by
    intro s
    obtain ⟨i,lo,hi,dv⟩ := pair s
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (pos i).ne'
    by_cases he : p ≤ R
    · exact ⟨i,lo,by omega,p,hp.one_lt,he,h⟩
    have big : 0 < ((x i).primeFactors.filter fun q => R < q).card :=
      card_pos.mpr ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,h,by have := pos i; omega⟩,by omega⟩⟩
    exact ⟨i+1,by omega,by omega,3,by decide,by omega,(dvd_pow_self _ big.ne').trans dv⟩
  obtain ⟨V,W,hw⟩ := many_primes pos step b seed (R+1+B+1)
  obtain ⟨i,lo,_,dv⟩ := pair W
  have count := (hw i lo).trans (card_le_card (filter_subset _ _))
  have nz : x (i+1) ≠ 0 := by have := pos (i+1); omega
  have cap := ((Nat.prime_three.pow_dvd_iff_le_factorization nz).mp dv).trans (hB (i+1))
  have cover : (x i).primeFactors ⊆ range (R+1) ∪
      ((x i).primeFactors.filter fun p => R < p) := by
    intro p hp
    by_cases small : p ≤ R
    · exact mem_union.mpr (.inl (mem_range.mpr (by omega)))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hp,by omega⟩))
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at total
  omega

lemma geom_pos (q e : ℕ) : 0 < ∑ i ∈ range (e+1), q^i := by
  have h := single_le_sum (f := fun i => q ^ i) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (show 0 < e+1 by omega))
  rw [pow_zero] at h
  exact h

lemma no_self (p e : ℕ) (hp : p.Prime) :
    (∑ i ∈ range (e+1), p^i).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [sum_range_succ']
  have dv : p ∣ ∑ i ∈ range e, p^(i+1) :=
    dvd_sum (fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i))
  rw [pow_zero]
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_right dv).mp h)

include pos step in
lemma from_above (p : ℕ) (hp : p.Prime)
    (un : ¬ ∃ B : ℕ, ∀ t, (x t).factorization p ≤ B)
    (small : ∀ q < p, ∃ B : ℕ, ∀ t, (x t).factorization q ≤ B) (D : ℕ) :
    ∃ t : ℕ, D < ∑ q ∈ ((x t).primeFactors.filter fun q => p < q ∧
      p ∣ (∑ i ∈ range ((x t).factorization q + 1), q^i)),
        (∑ i ∈ range ((x t).factorization q + 1), q^i).factorization p := by
  have cap : ∀ q, ∃ B : ℕ, q < p → ∀ t, (x t).factorization q ≤ B := by
    intro q
    by_cases m : q < p
    · obtain ⟨B,h⟩ := small q m
      exact ⟨B,fun _ => h⟩
    · exact ⟨0,fun h => (m h).elim⟩
  choose B hB using cap
  let F (q : ℕ) := ∑ i ∈ range (B q + 1), q^i
  by_contra! all
  apply un
  refine ⟨max ((x 0).factorization p) ((∑ q ∈ range p, F q) + D),?_⟩
  intro t
  cases t with
  | zero => exact le_max_left ..
  | succ t =>
    apply le_trans _ (le_max_right ..)
    let g (q : ℕ) := ∑ i ∈ range ((x t).factorization q + 1), q^i
    let a (q : ℕ) := (g q).factorization p
    let S := (x t).primeFactors
    let A := S.filter fun q => p < q ∧ p ∣ g q
    have div : S.filter (fun q => q < p) ⊆ range p :=
      fun q h => mem_range.mpr (mem_filter.mp h).2
    have low : ∑ q ∈ S.filter (fun q => q < p), a q ≤ ∑ q ∈ range p, F q := by
      apply le_trans _ (sum_le_sum_of_subset div)
      apply sum_le_sum
      intro q hq
      have h := hB q (mem_filter.mp hq).2 t
      apply le_trans (Nat.factorization_lt p (geom_pos q _).ne').le
      exact sum_le_sum_of_subset (range_mono (Nat.succ_le_succ h))
    have high : ∑ q ∈ S.filter (fun q => ¬ q < p), a q ≤ D := by
      have eq : ∑ q ∈ A, a q = ∑ q ∈ S.filter (fun q => ¬ q < p), a q := by
        apply sum_subset
        · intro q hq
          obtain ⟨m,gt,_⟩ := mem_filter.mp hq
          exact mem_filter.mpr ⟨m,by omega⟩
        intro q hq bad
        obtain ⟨m,h⟩ := mem_filter.mp hq
        by_cases same : q = p
        · subst q
          exact no_self p _ hp
        · exact Nat.factorization_eq_zero_of_not_dvd (fun d =>
            bad (mem_filter.mpr ⟨m,by omega,d⟩))
      rw [← eq]
      exact all t
    rw [step,product_formula _ (show x t ≠ 0 by have := pos t; omega),
      Nat.factorization_prod (fun q _ => (geom_pos q _).ne'),Finset.sum_apply']
    change ∑ q ∈ S, a q ≤ _
    rw [← sum_filter_add_sum_filter_not S (fun q => q < p) a]
    exact Nat.add_le_add low high

/-- Single prime-power inputs from above the least unbounded prime. -/
def H1 : Prop := ∀ r : ℕ, Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    IsSquare (sigma (r ^ 2)) →
    let y := fun t : ℕ => sigma^[t] (r ^ 2)
    ∀ p : ℕ, p.Prime →
    (∀ q < p, ∃ B : ℕ, ∀ t : ℕ, (y t).factorization q ≤ B) →
    (∀ D : ℕ, ∃ t : ℕ, ∃ q ∈ (y t).primeFactors, p < q ∧
      p^(D+1) ∣ (∑ i ∈ range ((y t).factorization q + 1), q^i)) →
    ∃ k : ℕ, ¬ IsSquare (y k)

/-- Arbitrarily many different sources above one fixed prime, at the same time. -/
def H2 : Prop := ∀ r : ℕ, Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    IsSquare (sigma (r ^ 2)) →
    let y := fun t : ℕ => sigma^[t] (r ^ 2)
    ∀ p : ℕ, p.Prime →
    (∀ q < p, ∃ B : ℕ, ∀ t : ℕ, (y t).factorization q ≤ B) →
    (∀ D : ℕ, ∃ t : ℕ, D < ((y t).primeFactors.filter fun q =>
        p < q ∧ p ∣ (∑ i ∈ range ((y t).factorization q + 1), q^i)).card) →
    ∃ k : ℕ, ¬ IsSquare (y k)

/-- Every fixed prime stays bounded. Fourth powers of primes beyond
any prescribed cutoff occur in every adjacent pair on long intervals. -/
def H3 : Prop := ∀ r : ℕ, Odd r → 1 < r → ¬ Squarefree r → ¬ IsPrimePow r →
    IsSquare (sigma (r ^ 2)) →
    let y := fun t : ℕ => sigma^[t] (r ^ 2)
    (∀ p : ℕ, ∃ B : ℕ, ∀ t : ℕ, (y t).factorization p ≤ B) →
    (∀ K L T : ℕ, ∃ s ≥ T, ∀ t : ℕ, s ≤ t → t ≤ s+L →
      ∃ p : ℕ, p.Prime ∧ K < p ∧ (p^4 ∣ y t ∨ p^4 ∣ y (t+1))) →
    ∃ k : ℕ, ¬ IsSquare (y k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066919_R1_H1_R1.H2 := by
  classical
  intro single multiple dense r odd big ns np square
  let y (t : ℕ) := sigma^[t] (r^2)
  have step (t : ℕ) : y (t+1) = sigma (y t) := Function.iterate_succ_apply' _ _ _
  have pos (t : ℕ) : 1 < y t := by
    induction t with
    | zero =>
      change 1 < r^2
      exact one_lt_pow₀ big (by decide)
    | succ t ih =>
      rw [step]
      have := OMA.R_oeis_a066919_R1.succ_le_sigma ih
      omega
  change ∃ k : ℕ, ¬ IsSquare (y k)
  by_contra! sq
  have fail : ¬ ∃ k : ℕ, ¬ IsSquare (y k) := fun ⟨k,h⟩ => h (sq k)
  have somePrime : ∃ p : ℕ, ¬ ∃ B : ℕ, ∀ t, (y t).factorization p ≤ B := by
    by_contra! b
    exact fail (dense r odd big ns np square b (windows pos step b sq))
  let p := Nat.find somePrime
  have un : ¬ ∃ B : ℕ, ∀ t, (y t).factorization p ≤ B := Nat.find_spec somePrime
  have pr : p.Prime := by
    by_contra hi
    exact un ⟨0,fun t => (Nat.factorization_eq_zero_of_not_prime _ hi).le⟩
  have earlier : ∀ q < p, ∃ B : ℕ, ∀ t, (y t).factorization q ≤ B := by
    intro q h
    exact not_not.mp (Nat.find_min somePrime h)
  have noSingle := mt (single r odd big ns np square p pr earlier) fail
  have noMany := mt (multiple r odd big ns np square p pr earlier) fail
  obtain ⟨a,ha⟩ := not_forall.mp noSingle
  obtain ⟨b,hb⟩ := not_forall.mp noMany
  obtain ⟨t,above⟩ := from_above pos step p pr un earlier (b*a)
  let g (q : ℕ) := ∑ i ∈ range ((y t).factorization q + 1), q^i
  let S := (y t).primeFactors.filter fun q => p < q ∧ p ∣ g q
  have card : S.card ≤ b := le_of_not_gt (fun h => hb ⟨t,h⟩)
  have each (q : ℕ) (m : q ∈ S) : (g q).factorization p ≤ a := by
    obtain ⟨mem,high,_⟩ := mem_filter.mp m
    by_contra! h
    have div : p^(a+1) ∣ g q := (pr.pow_dvd_iff_le_factorization (geom_pos q _).ne').mpr h
    exact ha ⟨t,q,mem,high,div⟩
  apply above.not_ge
  calc
    _ ≤ ∑ _q ∈ S, a := sum_le_sum each
    _ = S.card*a := by simp
    _ ≤ b*a := Nat.mul_le_mul_right a card

end OMA.R_oeis_a066919_R1_H1_R1_H2_R1
