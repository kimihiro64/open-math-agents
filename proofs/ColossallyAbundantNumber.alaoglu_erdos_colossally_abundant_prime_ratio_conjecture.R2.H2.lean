import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2

-- Credit: @kimihiro64
-- Source: https://github.com/kimihiro64/alaoglu-erdos-lean/tree/54e2ba752ca1be47580d781b77fc6920b65b4584
-- Specialize our common-exponent argument to the imported definitions.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7aa0aece79851f8f575268b77f1caf7e78ae0625/proofs/ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/proofs/ColossallyAbundantNumber.alaoglu_erdos_prime_or_semiprime_ratio.lean (via LTS Wiki)
-- Portions of Sky's CARatiosFC/Local.lean as ported by @senamakel.
-- https://github.com/ChironTheCentaur/rh-lab-ca-maximizers/tree/eabb6173b6271ce4b6ca91c92caab5adb5d44060
-- Changed imports and selected the prime-local and multiplicativity arguments.
-- The six exponentials proof is not included here.
/-
NOTICE of the original package (retained as required by Apache-2.0, section 4(d)):

ColossallyAbundantMaximizers (standalone package)
Copyright 2026 Sky (GitHub: ChironTheCentaur)

The original work in this package (CARatiosFC/, LeanClassics/, ColossallyAbundantMaximizers.lean, check.py,
AxiomAudit.lean, PlantedSorry.lean, controls/) is licensed under the Apache License, Version 2.0 (see LICENSE).

SixExponentials.lean and SixExponentials/Basic/*.lean are copied byte for byte from carlok/six-exponentials-lean,
commit b42d65be65fc4e4a7cea3ba965aabea8f1df8028, Copyright (c) 2026 Carlo Perassi, licensed under the Apache License,
Version 2.0 (see LICENSE.six-exponentials; provenance in vendor/SOURCE.txt, hashes in vendor/SHA256SUMS).

The definitions in CARatiosFC/Defs.lean and the statements of encard_colossallyAbundant_maximizers_le_four
(CARatiosFC/Maximizers.lean) and alaoglu_erdos_prime_or_semiprime_ratio (CARatiosFC/Ratio.lean) are copied verbatim
from google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean, commit ea8e3e19),
Copyright The Formal Conjectures Authors, licensed under the Apache License, Version 2.0.
-/

open scoped ArithmeticFunction.sigma
open Real

namespace CARatiosFC

/-- `g ε n = σ(n) / n^(1+ε)`, the quantity in formal-conjectures' colossally abundant definitions. -/
noncomputable def gEps (ε : ℝ) (n : ℕ) : ℝ := (σ 1 n : ℝ) / (n : ℝ) ^ (1 + ε)

lemma gEps_one (ε : ℝ) : gEps ε 1 = 1 := by simp [gEps]

lemma gEps_mul_of_coprime (ε : ℝ) {m n : ℕ} (h : m.Coprime n) :
    gEps ε (m * n) = gEps ε m * gEps ε n := by
  unfold gEps
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

lemma gEps_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ gEps ε n := by
  unfold gEps; positivity

lemma gEps_pos (ε : ℝ) {n : ℕ} (hn : n ≠ 0) : 0 < gEps ε n := by
  unfold gEps
  have h1 : 0 < σ 1 n := ArithmeticFunction.sigma_pos 1 n hn
  have h1' : (0 : ℝ) < σ 1 n := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have := Real.rpow_pos_of_pos hn' (1 + ε)
  positivity

/-- Euler product of `g ε` over any finite set of primes containing the prime factors. -/
lemma gEps_eq_prod (ε : ℝ) {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ} (hP : n.primeFactors ⊆ P) :
    gEps ε n = ∏ p ∈ P, gEps ε (p ^ n.factorization p) := by
  rw [Nat.multiplicative_factorization (gEps ε) (fun x y h => gEps_mul_of_coprime ε h) (gEps_one ε) hn]
  exact Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    (fun p _ => by simp [gEps_one])

/- ## One prime -/

/-- `σ(p^a)` as a real number. -/
noncomputable def sig (p a : ℕ) : ℝ := (σ 1 (p ^ a) : ℝ)

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    σ 1 (p ^ (a + 1)) = p * σ 1 (p ^ a) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

lemma sig_zero (p : ℕ) : sig p 0 = 1 := by simp [sig]

lemma sig_succ {p : ℕ} (hp : p.Prime) (a : ℕ) : sig p (a + 1) = p * sig p a + 1 := by
  unfold sig; rw [sigma_prime_pow_succ hp]; push_cast; ring

lemma sig_nonneg (p a : ℕ) : 0 ≤ sig p a := by unfold sig; positivity

lemma sig_ge {p : ℕ} (hp : p.Prime) : ∀ a : ℕ, (a : ℝ) + 1 ≤ sig p a
  | 0 => by simp [sig_zero]
  | a + 1 => by
    have ih := sig_ge hp a
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    rw [sig_succ hp]; push_cast
    nlinarith [sig_nonneg p a]

lemma sig_pos {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 < sig p a := by
  have := sig_ge hp a; have : (0 : ℝ) ≤ a := Nat.cast_nonneg a; linarith

lemma sig_strictMono {p : ℕ} (hp : p.Prime) : StrictMono (sig p) := by
  refine strictMono_nat_of_lt_succ fun a => ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [sig_succ hp]; nlinarith [sig_nonneg p a]

lemma gEps_prime_pow (ε : ℝ) (p a : ℕ) : gEps ε (p ^ a) = sig p a / ((p : ℝ) ^ (1 + ε)) ^ a := by
  unfold gEps sig
  push_cast
  rw [Real.rpow_pow_comm (Nat.cast_nonneg p)]

/-- `c = p^(1+ε)` and `δ = c - p`. -/
noncomputable def delta (ε : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (1 + ε) - p

lemma delta_pos {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) : 0 < delta ε p := by
  unfold delta
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have := Real.rpow_lt_rpow_of_exponent_lt hp1 (show (1 : ℝ) < 1 + ε by linarith)
  rw [Real.rpow_one] at this
  linarith

lemma gEps_succ_sub (ε : ℝ) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    gEps ε (p ^ (a + 1)) - gEps ε (p ^ a) =
      (1 - delta ε p * sig p a) / ((p : ℝ) ^ (1 + ε)) ^ (a + 1) := by
  rw [gEps_prime_pow, gEps_prime_pow, sig_succ hp]
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  unfold delta
  field_simp
  ring

/-- The largest exponent at which `a ↦ g ε (p^a)` is still rising: `min {a | 1 ≤ δ σ(p^a)}`. -/
noncomputable def topExp (ε : ℝ) (p : ℕ) : ℕ := sInf {a : ℕ | 1 ≤ delta ε p * sig p a}

/-- `p` ties: two consecutive exponents both maximize `g ε (p^·)`. -/
def Tie (ε : ℝ) (p : ℕ) : Prop := delta ε p * sig p (topExp ε p) = 1

lemma topExp_set_nonempty {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    {a : ℕ | 1 ≤ delta ε p * sig p a}.Nonempty := by
  have hδ := delta_pos hε hp
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / delta ε p)
  refine ⟨n, ?_⟩
  have h1 : 1 < n * delta ε p := (div_lt_iff₀ hδ).mp hn
  have h2 := sig_ge hp n
  show 1 ≤ delta ε p * sig p n
  nlinarith

lemma one_le_topExp {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) :
    1 ≤ delta ε p * sig p (topExp ε p) :=
  Nat.sInf_mem (topExp_set_nonempty hε hp)

lemma lt_one_of_lt_topExp {ε : ℝ} {p a : ℕ} (h : a < topExp ε p) : delta ε p * sig p a < 1 :=
  not_le.mp (Nat.notMem_of_lt_sInf h)

/-- Exponents maximizing `g ε (p^·)`. -/
def IsMaxExp (ε : ℝ) (p a : ℕ) : Prop := ∀ b : ℕ, gEps ε (p ^ b) ≤ gEps ε (p ^ a)

/-- Per-prime argmax: `{A}` or, exactly when `p` ties, `{A, A + 1}`. -/
theorem isMaxExp_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (a : ℕ) :
    IsMaxExp ε p a ↔ a = topExp ε p ∨ (Tie ε p ∧ a = topExp ε p + 1) := by
  set A := topExp ε p with hAdef
  set f : ℕ → ℝ := fun b => gEps ε (p ^ b) with hf
  have hδ := delta_pos hε hp
  have hc : 0 < (p : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hden : ∀ k : ℕ, 0 < ((p : ℝ) ^ (1 + ε)) ^ (k + 1) := fun k => pow_pos hc _
  have hdiff : ∀ k, f (k + 1) - f k = (1 - delta ε p * sig p k) / ((p : ℝ) ^ (1 + ε)) ^ (k + 1) :=
    fun k => gEps_succ_sub ε hp k
  have up : ∀ k, k < A → f k < f (k + 1) := by
    intro k hk
    have h1 := lt_one_of_lt_topExp hk
    have : 0 < f (k + 1) - f k := by rw [hdiff]; exact div_pos (by linarith) (hden k)
    linarith
  have down : ∀ k, A + 1 ≤ k → f (k + 1) < f k := by
    intro k hk
    have h1 := one_le_topExp hε hp
    have h2 : sig p A < sig p k := sig_strictMono hp (by omega)
    have h3 : 1 < delta ε p * sig p k := by nlinarith
    have : f (k + 1) - f k < 0 := by rw [hdiff]; exact div_neg_of_neg_of_pos (by linarith) (hden k)
    linarith
  have step_le : f (A + 1) ≤ f A := by
    have h1 := one_le_topExp hε hp
    have : f (A + 1) - f A ≤ 0 := by rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (hden A).le
    linarith
  have step_eq : f (A + 1) = f A ↔ Tie ε p := by
    have e := hdiff A
    constructor
    · intro h
      rw [h, sub_self] at e
      have := (div_eq_zero_iff.mp e.symm).resolve_right (hden A).ne'
      show delta ε p * sig p A = 1
      linarith
    · intro h
      have h' : delta ε p * sig p A = 1 := h
      rw [h', sub_self, zero_div, sub_eq_zero] at e
      exact e
  have up_chain : ∀ d b, b + d < A → f b < f (b + d + 1) := by
    intro d
    induction d with
    | zero => intro b hb; simpa using up b (by omega)
    | succ d ih =>
      intro b hb
      have h1 := ih b (by omega)
      have h2 := up (b + d + 1) (by omega)
      have e : b + (d + 1) + 1 = b + d + 1 + 1 := by ring
      rw [e]; linarith
  have below : ∀ b, b < A → f b < f A := by
    intro b hb
    have := up_chain (A - b - 1) b (by omega)
    have e : b + (A - b - 1) + 1 = A := by omega
    rwa [e] at this
  have down_chain : ∀ d, f (A + 1 + d + 1) < f (A + 1) := by
    intro d
    induction d with
    | zero => simpa using down (A + 1) le_rfl
    | succ d ih =>
      have h2 := down (A + 1 + d + 1) (by omega)
      have e : A + 1 + (d + 1) + 1 = A + 1 + d + 1 + 1 := by ring
      rw [e]; linarith
  have above : ∀ b, A + 1 < b → f b < f (A + 1) := by
    intro b hb
    have := down_chain (b - A - 2)
    have e : A + 1 + (b - A - 2) + 1 = b := by omega
    rwa [e] at this
  have hAmax : ∀ b, f b ≤ f A := by
    intro b
    rcases lt_trichotomy b A with h | h | h
    · exact (below b h).le
    · rw [h]
    · rcases Nat.lt_or_ge (A + 1) b with h' | h'
      · linarith [above b h']
      · have : b = A + 1 := by omega
        rw [this]; exact step_le
  constructor
  · intro hmax
    have hmax' : ∀ b, f b ≤ f a := hmax
    rcases lt_trichotomy a A with h | h | h
    · linarith [below a h, hmax' A]
    · exact Or.inl h
    · rcases Nat.lt_or_ge (A + 1) a with h' | h'
      · linarith [above a h', hmax' A]
      · have ha : a = A + 1 := by omega
        refine Or.inr ⟨step_eq.mp ?_, ha⟩
        rw [ha] at hmax'
        exact le_antisymm step_le (hmax' A)
  · rintro (h | ⟨ht, h⟩)
    · intro b; rw [h]; exact hAmax b
    · intro b
      show f b ≤ f a
      rw [h, step_eq.mpr ht]; exact hAmax b

lemma tie_delta {ε : ℝ} {p : ℕ} (ht : Tie ε p) : (p : ℝ) ^ (1 + ε) = p + 1 / sig p (topExp ε p) := by
  have h : delta ε p * sig p (topExp ε p) = 1 := ht
  unfold delta at h
  have hs : sig p (topExp ε p) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h; exact zero_ne_one h
  field_simp
  linarith

/-- A tie forces `ε < 1`. -/
theorem tie_lt_one {ε : ℝ} {p : ℕ} (hp : p.Prime) (ht : Tie ε p) : ε < 1 := by
  have h := tie_delta ht
  have hs1 : 1 ≤ sig p (topExp ε p) := by have := sig_ge hp (topExp ε p); have := Nat.cast_nonneg (α := ℝ) (topExp ε p); linarith
  have hinv : 1 / sig p (topExp ε p) ≤ 1 := by rw [div_le_one (by linarith)]; exact hs1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (1 : ℝ) < p := by linarith
  have hlt : (p : ℝ) ^ (1 + ε) < (p : ℝ) ^ (2 : ℝ) := by
    rw [h, Real.rpow_two]; nlinarith
  have := (Real.rpow_lt_rpow_left_iff hp1).mp hlt
  linarith

/- ## Global maximizers -/

/-- `n ≥ 1` maximizes `g ε` over all `m ≥ 1`. -/
def IsMaxG (ε : ℝ) (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → gEps ε m ≤ gEps ε n

/-- A global maximizer must maximize each prime factor separately. -/
theorem maxExp_of_maxG (ε : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsMaxG ε n → ∀ p, p.Prime → IsMaxExp ε p (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  rintro ⟨-, hmax⟩ p hp b
  by_contra hlt
  push Not at hlt
  set a := n.factorization p
  set k := n / p ^ a with hk
  have hnk : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk0 : k ≠ 0 := (Nat.ordCompl_pos p hn0).ne'
  have hcop : (p ^ b).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left b
  have hcop' : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have hm : 1 ≤ p ^ b * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hk0)
  have h1 := hmax _ hm
  rw [gEps_mul_of_coprime ε hcop, ← hnk, gEps_mul_of_coprime ε hcop'] at h1
  have := gEps_pos ε hk0
  nlinarith

lemma factorization_le_of {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : ∀ p, p.Prime → m.factorization p ≤ n.factorization p) : m ∣ n := by
  rw [← Nat.factorization_le_iff_dvd hm hn]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end CARatiosFC

open CARatiosFC
open scoped ArithmeticFunction.sigma
namespace ColossallyAbundantNumber

-- Existence uses only the finite interval from m to n.
private lemma rescale (n : ℕ) (hn : 0 < n) (a b : ℝ) :
    gEps b n * (n : ℝ) ^ (b - a) = gEps a n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (n : ℝ) ^ (1 + b) = (n : ℝ) ^ (1 + a) * (n : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add hn']
    congr 1
    ring
  unfold gEps
  rw [he]
  have ht := Real.rpow_pos_of_pos hn' (b - a)
  field_simp

private lemma larger_at_lower {m n : ℕ} {a b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hab : a ≤ b) (h : gEps b m ≤ gEps b n) :
    gEps a m ≤ gEps a n := by
  rw [← rescale m hm a b, ← rescale n (hm.trans_le hmn) a b]
  apply mul_le_mul h _ (by positivity) (gEps_nonneg b n)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (sub_nonneg.mpr hab)

private lemma smaller_at_higher {m n : ℕ} {a b : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (hab : a ≤ b) (h : gEps a n ≤ gEps a m) :
    gEps b n ≤ gEps b m := by
  have hp : 0 < (m : ℝ) ^ (b - a) := Real.rpow_pos_of_pos (by exact_mod_cast hm) _
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [rescale m hm a b]
  apply le_trans _ ((rescale n (hm.trans_le hmn) a b).le.trans h)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmn) (sub_nonneg.mpr hab))
    (gEps_nonneg b n)

private lemma score_cont {k : ℕ} (hk : 0 < k) : Continuous (fun e : ℝ => gEps e k) := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  exact continuous_const.div ((Real.continuous_const_rpow pos.ne').comp
    (continuous_const.add continuous_id)) (fun e => (Real.rpow_pos_of_pos pos (1 + e)).ne')

theorem shared_exponent {m n : ℕ} (h : AreConsecutiveColossallyAbundant m n) :
    ∃ e : ℝ, 0 < e ∧ gEps e m = gEps e n ∧ ∀ k : ℕ, 1 < k → gEps e k ≤ gEps e n := by
  obtain ⟨hmn, ⟨hm, a, ha, hm'⟩, ⟨hn, b, hb, hn'⟩, gap⟩ := h
  change ∀ k : ℕ, 1 < k → gEps a k ≤ gEps a m at hm'
  change ∀ k : ℕ, 1 < k → gEps b k ≤ gEps b n at hn'
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  rcases le_total a b with hab | hba
  · have he := le_antisymm (larger_at_lower mp hmn.le hab (hn' m hm)) (hm' n hn)
    exact ⟨a, ha, he, fun k hk => (hm' k hk).trans he.le⟩
  let f (e : ℝ) := gEps e m - gEps e n
  have hc : Continuous f := (score_cont mp).sub (score_cont np)
  have hzero : (0 : ℝ) ∈ Set.Icc (f b) (f a) :=
    ⟨sub_nonpos.mpr (hn' m hm), sub_nonneg.mpr (hm' n hn)⟩
  obtain ⟨e, ⟨hbe, hea⟩, het⟩ := intermediate_value_Icc hba hc.continuousOn hzero
  have he : 0 < e := hb.trans_le hbe
  have eq : gEps e m = gEps e n := sub_eq_zero.mp het
  have left : ∀ k, 1 < k → k ≤ m → gEps e k ≤ gEps e n := by
    intro k hk hkm
    exact (larger_at_lower (by omega) hkm hea (hm' k hk)).trans eq.le
  have right : ∀ k, n ≤ k → gEps e k ≤ gEps e n :=
    fun k hnk => smaller_at_higher np hnk hbe (hn' k (hn.trans_le hnk))
  obtain ⟨z, hz, maxz⟩ := Finset.exists_max_image (Finset.Icc m n) (gEps e)
    ⟨n, Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩⟩
  obtain ⟨hmz, hzn⟩ := Finset.mem_Icc.mp hz
  have nz := maxz n (Finset.mem_Icc.mpr ⟨hmn.le, le_rfl⟩)
  have best : ∀ k, 1 < k → gEps e k ≤ gEps e z := by
    intro k hk
    rcases le_total k m with u | u
    · exact (left k hk u).trans nz
    rcases le_total n k with v | v
    · exact (right k v).trans nz
    exact maxz k (Finset.mem_Icc.mpr ⟨u, v⟩)
  refine ⟨e, he, eq, fun k hk => (best k hk).trans ?_⟩
  rcases hmz.eq_or_lt with u | u
  · exact ((congrArg (gEps e) u).symm.trans eq).le
  rcases hzn.eq_or_lt with v | v
  · exact (congrArg (gEps e) v).le
  exact (gap z u v ⟨hm.trans_le hmz, e, he, best⟩).elim

-- For n > 2, comparison with all k > 1 suffices for comparison with 1.
private lemma prime_score {e : ℝ} {p : ℕ} (hp : p.Prime) :
    gEps e p = ((p : ℝ) + 1) / p / (p : ℝ) ^ e := by
  have u := gEps_prime_pow e p (0 + 1)
  rw [sig_succ hp, sig_zero, mul_one, Real.rpow_add (by exact_mod_cast hp.pos), Real.rpow_one] at u
  simp only [zero_add, pow_one] at u
  rw [u]
  field_simp

private lemma prime_lt_two {e : ℝ} (he : 0 < e) {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    gEps e p < gEps e 2 := by
  rw [prime_score hp, prime_score Nat.prime_two]
  have hp' : (2 : ℝ) < p := by exact_mod_cast h
  push_cast
  have hnum : ((p : ℝ) + 1) / p < (2 + 1 : ℝ) / 2 := by
    rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < p) (by norm_num : (0 : ℝ) < 2)]
    linarith
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hnum (Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < p) e))
  exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_le_rpow (by norm_num) hp'.le he.le)

theorem include_one {e : ℝ} (he : 0 < e) {n : ℕ} (hn : 2 < n)
    (best : ∀ k : ℕ, 1 < k → gEps e k ≤ gEps e n) : 1 ≤ gEps e n := by
  by_contra! bad
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  let a := n.factorization p
  let k := n / p ^ a
  have ha : 0 < a := hp.factorization_pos_of_dvd hn0 hd
  have hpa : 1 < p ^ a := Nat.one_lt_pow ha.ne' hp.one_lt
  have hk0 : 0 < k := Nat.ordCompl_pos p hn0
  have cop : (p ^ a).Coprime k := (Nat.coprime_ordCompl hp hn0).pow_left a
  have fac : p ^ a * k = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk : k = 1 := by
    by_contra kn
    have weak := (best (p ^ a) hpa).trans_lt bad
    have sc : gEps e n < gEps e k := calc
      gEps e n = gEps e (p ^ a) * gEps e k := by rw [← gEps_mul_of_coprime e cop, fac]
      _ < 1 * gEps e k := mul_lt_mul_of_pos_right weak (gEps_pos e hk0.ne')
      _ = _ := one_mul _
    exact sc.not_ge (best k (by omega))
  rw [hk, mul_one] at fac
  have weak := (best p hp.one_lt).trans_lt bad
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hdelt : 1 < delta e p := by
    have v := gEps_prime_pow e p (0 + 1)
    rw [sig_succ hp, sig_zero, mul_one] at v
    simp only [zero_add, pow_one] at v
    rw [v, div_lt_one (Real.rpow_pos_of_pos pp _)] at weak
    unfold delta
    linarith
  have dec : StrictAnti (fun b : ℕ => gEps e (p ^ b)) := by
    apply strictAnti_nat_of_succ_lt
    intro b
    apply sub_neg.mp
    rw [gEps_succ_sub e hp]
    have hs : 1 ≤ sig p b := (le_add_of_nonneg_left (Nat.cast_nonneg b)).trans (sig_ge hp b)
    have hb : 1 < delta e p * sig p b :=
      hdelt.trans_le (le_mul_of_one_le_right (by linarith) hs)
    exact div_neg_of_neg_of_pos (by linarith) (pow_pos (Real.rpow_pos_of_pos pp _) _)
  have ha1 : a = 1 := by
    by_contra ne
    have c : gEps e (p ^ a) < gEps e (p ^ 1) := dec (by omega : 1 < a)
    rw [fac, pow_one] at c
    exact c.not_ge (best p hp.one_lt)
  rw [ha1, pow_one] at fac
  have np : n.Prime := fac ▸ hp
  exact (prime_lt_two he np hn).not_ge (best 2 (by omega))

end ColossallyAbundantNumber

open ColossallyAbundantNumber

theorem OMA.solution : OMA.R_ColossallyAbundantNumber_alaoglu_erdos_colossally_abundant_prime_ratio_conjecture_R2.H2 := by
  intro m n h
  have hmn := h.1
  have hm := h.2.1.1
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, he, eq, best⟩ := shared_exponent h
  have ha := include_one he (by omega : 2 < n) best
  have hnmax : IsMaxG e n := by
    refine ⟨by omega, fun k hk => ?_⟩
    rcases hk.eq_or_lt with rfl | hkl
    · rw [gEps_one]
      exact ha
    · exact best k hkl
  have hmmax : IsMaxG e m :=
    ⟨by omega, fun k hk => (hnmax.2 k hk).trans eq.ge⟩
  have exps (p : ℕ) (hp : p.Prime) :=
    And.intro ((isMaxExp_iff he hp _).mp (maxExp_of_maxG e hmmax.1 hmmax p hp))
      ((isMaxExp_iff he hp _).mp (maxExp_of_maxG e hnmax.1 hnmax p hp))
  obtain ⟨p, hp, lt⟩ : ∃ p, p.Prime ∧ m.factorization p < n.factorization p := by
    by_contra! hall
    exact (not_le_of_gt hmn) (Nat.le_of_dvd (by omega) (factorization_le_of hn0 hm0 hall))
  obtain ⟨ht, hsucc⟩ : Tie e p ∧ n.factorization p = m.factorization p + 1 := by
    obtain ⟨hm', hn'⟩ := exps p hp
    rcases hm' with hm' | ⟨_, hm'⟩ <;> rcases hn' with hn' | ⟨ht, hn'⟩
    · omega
    · exact ⟨ht, by omega⟩
    · omega
    · omega
  refine ⟨e, he, tie_lt_one hp ht, ⟨p, hp, hsucc⟩, ?_⟩
  intro q hq hne
  obtain ⟨hm', hn'⟩ := exps q hq
  refine ⟨topExp e q, ?_⟩
  apply tie_delta
  by_contra hnot
  exact hne ((hn'.resolve_right (fun u => hnot u.1)).trans
    (hm'.resolve_right (fun u => hnot u.1)).symm)
