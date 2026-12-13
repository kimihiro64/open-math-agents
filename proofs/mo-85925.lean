import OMAStatements.S_mo_85925

/-!
# Proper similarity fitting and the first variation of length

Source: https://mathoverflow.net/questions/85925
Credit: @kimihiro64

The trace argument is the determinant-corrected Kabsch-Umeyama method
(compare Lawrence, Bernal and Witzgall, doi:10.6028/jres.124.028).
An orthogonal matrix of determinant -1 has a direction it reverses.
Cauchy-Schwarz then charges at least two units of diagonal loss. Assigning
that loss to a least singular direction attains the sharp bound.

For the length problem, a Lipschitz bound justifies differentiating under
the integral. Test the unit tangent against its deviation from its average.
With restricted motions, integrate by parts and use the time weight t(1-t)
to obtain a pointwise test without varying the endpoints.
-/

open Matrix MeasureTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section
namespace OMA.S_mo_85925

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]

lemma Orth.mul {A B : Matrix d d ℝ} (a : Orth A) (b : Orth B) : Orth (A * B) := by
  constructor
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, a.1, one_mul, b.1]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, b.2, one_mul, a.2]

lemma Orth.trans {A : Matrix d d ℝ} (a : Orth A) : Orth Aᵀ := by
  unfold Orth
  rw [transpose_transpose]
  exact ⟨a.2, a.1⟩

lemma row_loss (M : Matrix d d ℝ) (h : Orth M) (i : d) :
    ∑ j, ((M - 1) i j) ^ 2 = 2 * (1 - M i i) := by
  have e := congrArg (fun N : Matrix d d ℝ => N i i)
    (show (M - 1) * (M - 1)ᵀ = 1 - M - (Mᵀ - 1) by
      rw [transpose_sub, transpose_one, sub_mul, mul_sub, h.2, mul_one, one_mul])
  change ((M - 1) * (M - 1)ᵀ : Matrix d d ℝ) i i = (1 - M - (Mᵀ - 1) : Matrix d d ℝ) i i at e
  rw [Matrix.mul_apply] at e
  simp only [transpose_apply, ← sq] at e
  rw [e, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, transpose_apply, one_apply_eq]
  ring

lemma diag_bound (M : Matrix d d ℝ) (h : Orth M) (i : d) : M i i ≤ 1 := by
  have hi := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg ((M - 1) i j))
  rw [row_loss M h i] at hi
  linarith

lemma orientation_loss (M : Matrix d d ℝ) (h : Orth M) (hd : M.det = -1) :
    2 ≤ ∑ i, (1 - M i i) := by
  have e : M * (1 + Mᵀ) = (1 + M : Matrix d d ℝ) := by
    rw [mul_add, mul_one, h.2, add_comm]
  have ez : (1 + M).det = 0 := by
    have ed := congrArg Matrix.det e
    have et : (1 + Mᵀ).det = (1 + M).det := by
      rw [← Matrix.det_transpose (1 + M), transpose_add, transpose_one]
    rw [Matrix.det_mul, hd, et] at ed
    linarith
  obtain ⟨v, hv, hh⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ez
  have hp : 0 < ∑ j, (v j) ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  have hr (i : d) : 4 * v i ^ 2 ≤ 2 * (1 - M i i) * ∑ j, v j ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (M - 1) i j) v
    have hi : ∑ j, (M - 1) i j * v j = -(2 * v i) := by
      change ((M - 1) *ᵥ v) i = _
      rw [sub_mulVec, one_mulVec, Pi.sub_apply]
      rw [add_mulVec, one_mulVec] at hh
      have he := congrFun hh i
      simp only [Pi.add_apply, Pi.zero_apply] at he
      linarith
    rw [hi, row_loss M h i] at hc
    nlinarith
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hr i)
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at ht
  apply le_of_mul_le_mul_right _ hp
  linarith

lemma Orth.det_sq {A : Matrix d d ℝ} (h : Orth A) : A.det * A.det = 1 := by
  have e := congrArg Matrix.det h.1
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e

lemma signs_sq (k : d) {δ : ℝ} (hδ : δ * δ = 1) :
    Orth (diagonal (signs k δ)) := by
  have he : (fun j => signs k δ j * signs k δ j) = fun _ => (1 : ℝ) := by
    funext j
    by_cases hj : j = k <;> simp [signs, hj, hδ]
  unfold Orth
  rw [diagonal_transpose, diagonal_mul_diagonal, he, diagonal_one]
  simp

lemma fit_proper {U V : Matrix d d ℝ} (u : Orth U) (v : Orth V) (k : d) :
    ProperRotation (fitRotation U V k) := by
  have h : U.det * V.det * (U.det * V.det) = 1 := by
    rw [mul_mul_mul_comm, u.det_sq, v.det_sq, one_mul]
  refine ⟨(u.mul (signs_sq k h)).mul v.trans, ?_⟩
  unfold fitRotation
  rw [det_mul, det_mul, det_transpose, det_diagonal]
  have e : ∏ j, signs k (U.det * V.det) j = U.det * V.det := by
    simp [signs]
  rw [e]
  linear_combination h

lemma weight_bound (s : d → ℝ) (k : d) (hs : 0 ≤ s k) (hm : ∀ j, s k ≤ s j)
    (M : Matrix d d ℝ) (h : Orth M) :
    ∑ j, s j * M j j ≤ ∑ j, s j * signs k M.det j := by
  suffices hcost : (∑ j, s j * (1 - signs k M.det j)) ≤ ∑ j, s j * (1 - M j j) by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib] at hcost
    linarith
  have hc : (∑ j, s j * (1 - signs k M.det j)) = s k * (1 - M.det) := by
    rw [Finset.sum_eq_single k]
    · simp [signs]
    · intro j _ hj
      simp [signs, hj]
    · simp
  rw [hc]
  have hd : 1 - M.det ≤ ∑ j, (1 - M j j) := by
    rcases mul_eq_zero.mp (show (M.det - 1) * (M.det + 1) = 0 by
      linear_combination h.det_sq) with he | he
    · rw [sub_eq_zero.mp he, sub_self]
      exact Finset.sum_nonneg (fun j _ => sub_nonneg.mpr (diag_bound M h j))
    · have he' : M.det = -1 := by linarith
      linarith [orientation_loss M h he']
  refine (mul_le_mul_of_nonneg_left hd hs).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_right (hm j) (sub_nonneg.mpr (diag_bound M h j)))

lemma score_formula {X Y : Matrix d ι ℝ} {U V : Matrix d d ℝ} {s : d → ℝ} {k : d}
    (h : Factors X Y U V s k) (R : Matrix d d ℝ) :
    score X Y R = ∑ j, s j * (Uᵀ * R * V : Matrix d d ℝ) j j := by
  unfold score
  rw [h.2.2.2.2, ← Matrix.mul_assoc R, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  change (∑ j, (Uᵀ * R * V * diagonal s : Matrix d d ℝ) j j) = _
  exact Finset.sum_congr rfl (fun j _ => by rw [Matrix.mul_diagonal, mul_comm])

lemma maximize_score {X Y : Matrix d ι ℝ} {U V : Matrix d d ℝ} {s : d → ℝ} {k : d}
    (h : Factors X Y U V s k) (R : Matrix d d ℝ) (hr : ProperRotation R) :
    score X Y R ≤ score X Y (fitRotation U V k) := by
  have e : Uᵀ * fitRotation U V k * V = diagonal (signs k (U.det * V.det)) := by
    unfold fitRotation
    rw [← Matrix.mul_assoc Uᵀ, ← Matrix.mul_assoc Uᵀ, h.1.1, one_mul,
      Matrix.mul_assoc, h.2.1.1, mul_one]
  have hm := weight_bound s k h.2.2.1 h.2.2.2.1 _
    ((h.1.trans.mul hr.1).mul h.2.1)
  rw [det_mul, det_mul, det_transpose, hr.2, mul_one] at hm
  rw [score_formula h, score_formula h, e]
  simp only [diagonal_apply_eq]
  exact hm

omit [DecidableEq d] [Fintype d] in
lemma centered_zero [Nonempty ι] (X : Matrix d ι ℝ) (j : d) :
    ∑ i, centered X j i = 0 := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  simp only [centered, Matrix.of_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, avg]
  rw [mul_div_cancel₀ _ h, sub_self]

omit [DecidableEq d] in
lemma rotated_zero [Nonempty ι] (R : Matrix d d ℝ) (X : Matrix d ι ℝ) (j : d) :
    ∑ i, (R * centered X : Matrix d ι ℝ) j i = 0 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, centered_zero, mul_zero, Finset.sum_const_zero]

omit [DecidableEq d] in
lemma rotated_center (R : Matrix d d ℝ) (X : Matrix d ι ℝ) (j : d) (i : ι) :
    (R * centered X : Matrix d ι ℝ) j i =
      (R * X : Matrix d ι ℝ) j i - (R *ᵥ avg X) j := by
  simp only [Matrix.mul_apply, centered, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  rfl

omit [DecidableEq d] in
lemma spread_eq (X : Matrix d ι ℝ) : spread X = (X * Xᵀ).trace := by
  change spread X = ∑ j, (X * Xᵀ : Matrix d d ℝ) j j
  simp only [spread, Matrix.mul_apply, transpose_apply, sq]

lemma spread_rot (X : Matrix d ι ℝ) (R : Matrix d d ℝ) (hr : Orth R) :
    spread (R * X) = spread X := by
  rw [spread_eq, spread_eq, transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hr.1, Matrix.one_mul]

omit [DecidableEq d] in
lemma score_eq (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) :
    score X Y R = ∑ j, ∑ i, (R * X : Matrix d ι ℝ) j i * Y j i := by
  unfold score
  rw [← Matrix.mul_assoc]
  change (∑ j, (R * X * Yᵀ : Matrix d d ℝ) j j) = _
  simp only [Matrix.mul_apply, transpose_apply]

lemma row_expand (x y : ι → ℝ) (a b : ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    ∑ i, (a * x i + b - y i) ^ 2 =
      a ^ 2 * (∑ i, x i ^ 2) + (∑ i, y i ^ 2) -
        2 * a * (∑ i, x i * y i) + Fintype.card ι * b ^ 2 := by
  have e (i : ι) : (a * x i + b - y i) ^ 2 =
      a ^ 2 * x i ^ 2 + y i ^ 2 - 2 * a * (x i * y i) + b ^ 2 +
        (2 * a * b) * x i - (2 * b) * y i := by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hx, hy]
  ring

lemma residual_eq [Nonempty ι] (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) (hr : Orth R)
    (a : ℝ) (t : d → ℝ) :
    residual X Y R a t =
      a ^ 2 * spread (centered X) + spread (centered Y) -
      2 * a * score (centered X) (centered Y) R +
      Fintype.card ι * ∑ j, (t j - shift X Y R a j) ^ 2 := by
  have er (j : d) (i : ι) :
      a * (R * X : Matrix d ι ℝ) j i + t j - Y j i =
        a * (R * centered X : Matrix d ι ℝ) j i +
          (t j - shift X Y R a j) - centered Y j i := by
    rw [rotated_center]
    simp only [shift, centered, Matrix.of_apply]
    ring
  rw [← spread_rot (centered X) R hr, score_eq]
  unfold residual spread
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [er]
  exact row_expand (fun i => (R * centered X : Matrix d ι ℝ) j i)
    (fun i => centered Y j i) a (t j - shift X Y R a j)
    (rotated_zero R X j) (centered_zero Y j)

omit [DecidableEq d] in
lemma flat_score (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) (h : spread X = 0) :
    score X Y R = 0 := by
  have hx : X = 0 := by
    ext j i
    have hz : X j i ^ 2 ≤ spread X := by
      apply le_trans (Finset.single_le_sum (f := fun k => X j k ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun a => ∑ k, X a k ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [h] at hz
    exact sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
  simp [score, hx]

lemma fixed_scale [Nonempty ι] (X Y : Matrix d ι ℝ) (R S : Matrix d d ℝ)
    (hr : Orth R) (hs : Orth S)
    (hm : score (centered X) (centered Y) S ≤ score (centered X) (centered Y) R)
    (a : ℝ) (ha : 0 ≤ a) (t : d → ℝ) :
    residual X Y R a (shift X Y R a) ≤ residual X Y S a t := by
  rw [residual_eq X Y R hr, residual_eq X Y S hs]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero]
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hm (by positivity)) _)
    (le_add_of_nonneg_right (by positivity))

lemma scale_optimal [Nonempty ι] (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) (hr : Orth R)
    (a : ℝ) (ha : 0 ≤ a) :
    0 ≤ fitScale X Y R ∧
    residual X Y R (fitScale X Y R) (shift X Y R (fitScale X Y R)) ≤
    residual X Y R a (shift X Y R a) := by
  rw [residual_eq X Y R hr, residual_eq X Y R hr]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero]
  unfold fitScale
  by_cases h : spread (centered X) = 0
  · rw [flat_score _ _ _ h, h]
    simp
  rw [if_neg h]
  have hp : 0 < spread (centered X) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h)
  refine ⟨le_max_left _ _, ?_⟩
  by_cases hb : score (centered X) (centered Y) R ≤ 0
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hb hp.le)]
    have hs := mul_nonneg (sq_nonneg a) hp.le
    have ht := mul_nonpos_of_nonneg_of_nonpos ha hb
    linarith
  · rw [max_eq_right (div_nonneg (le_of_not_ge hb) hp.le)]
    field_simp
    nlinarith [sq_nonneg (a * spread (centered X) - score (centered X) (centered Y) R)]

lemma no_positive_min [Nonempty ι] (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ)
    (hr : Orth R) (hz : fitScale X Y R = 0) (a : ℝ) (ha : 0 < a) :
    residual X Y R (a / 2) (shift X Y R (a / 2)) < residual X Y R a (shift X Y R a) := by
  have hn : spread (centered X) ≠ 0 := by
    intro h
    simp [fitScale, h] at hz
  have hp : 0 < spread (centered X) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hn)
  unfold fitScale at hz
  rw [if_neg hn] at hz
  have hc : score (centered X) (centered Y) R ≤ 0 := by
    by_contra! h
    exact (ne_of_gt ((div_pos h hp).trans_le (le_max_right _ _))) hz
  rw [residual_eq X Y R hr, residual_eq X Y R hr]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero, add_zero]
  have he := mul_pos (sq_pos_of_pos ha) hp
  have hf := mul_nonpos_of_nonneg_of_nonpos ha.le hc
  linarith

lemma best_of_max [Nonempty ι] (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ)
    (hr : ProperRotation R)
    (hm : ∀ S, ProperRotation S →
      score (centered X) (centered Y) S ≤ score (centered X) (centered Y) R) :
    BestFit X Y R := by
  refine ⟨hr, (scale_optimal X Y R hr.1 0 le_rfl).1, ?_, ?_⟩
  · intro S hs a ha t
    exact (scale_optimal X Y R hr.1 a ha).2.trans
      (fixed_scale X Y R S hr.1 hs.1 (hm S hs) a ha t)
  · intro hz
    constructor
    · have h : Continuous (fun a => residual X Y R a (shift X Y R a)) := by
        unfold residual shift
        fun_prop
      exact (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · intro S hs a ha t
      exact (no_positive_min X Y R hr.1 hz a ha).trans_le
        (fixed_scale X Y R S hr.1 hs.1 (hm S hs) a ha.le t)

lemma best_svd [Nonempty ι] (X Y : Matrix d ι ℝ) (U V : Matrix d d ℝ) (s : d → ℝ) (k : d)
    (h : Factors (centered X) (centered Y) U V s k) : BestFit X Y (fitRotation U V k) :=
  best_of_max X Y _ (fit_proper h.1 h.2.1 k) (maximize_score h)

lemma rotations_compact : IsCompact {R : Matrix d d ℝ | ProperRotation R} := by
  have ho : Continuous (fun A : d → d → ℝ => Matrix.of A) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have hc : IsCompact (Icc (fun _ _ => -1 : d → d → ℝ) (fun _ _ => 1)) :=
    isCompact_Icc
  apply (hc.image ho).of_isClosed_subset
  · have hi : Continuous (fun M : Matrix d d ℝ => M) := continuous_id
    exact ((isClosed_eq (hi.matrix_transpose.matrix_mul hi) continuous_const).inter
      (isClosed_eq (hi.matrix_mul hi.matrix_transpose) continuous_const)).inter
      (isClosed_eq hi.matrix_det continuous_const)
  · intro R h
    have hr : ProperRotation R := h
    have he (i j : d) : R i j ^ 2 ≤ 1 := by
      have e : (R * Rᵀ : Matrix d d ℝ) i i = 1 := by rw [hr.1.2, one_apply_eq]
      rw [Matrix.mul_apply] at e
      simp only [transpose_apply, ← sq] at e
      exact (Finset.single_le_sum (f := fun a => R i a ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq e
    refine ⟨fun i j => R i j, ⟨?_, ?_⟩, rfl⟩
    · intro i j
      change -1 ≤ R i j
      nlinarith [he i j]
    · intro i j
      change R i j ≤ 1
      nlinarith [he i j]

lemma best_exists [Nonempty ι] (X Y : Matrix d ι ℝ) :
    ∃ R : Matrix d d ℝ, BestFit X Y R := by
  have hn : {R : Matrix d d ℝ | ProperRotation R}.Nonempty := by
    exact ⟨1, by simp [ProperRotation, Orth]⟩
  have hc : Continuous (score (centered X) (centered Y)) := by
    unfold score
    exact (continuous_id.matrix_mul continuous_const).matrix_trace
  obtain ⟨R, hr, hm⟩ := rotations_compact.exists_isMaxOn hn hc.continuousOn
  exact ⟨R, best_of_max X Y R hr (fun _ h => hm h)⟩

lemma norm_variation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (hx : x ≠ 0) :
    HasDerivAt (fun a : ℝ => ‖x + a • y‖) ⟪‖x‖⁻¹ • x, y⟫ 0 := by
  have h : HasDerivAt (fun a : ℝ => x + a • y) y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x
  have he : ‖x + (0 : ℝ) • y‖ ^ 2 ≠ 0 := by simp [hx]
  have hu := h.norm_sq.sqrt he
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at hu
  have hr : 2 * ⟪x, y⟫ / (2 * ‖x‖) = ⟪‖x‖⁻¹ • x, y⟫ := by
    rw [real_inner_smul_left]
    have hn := norm_ne_zero_iff.mpr hx
    field_simp
  rwa [hr] at hu

lemma norm_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    LipschitzOnWith (Real.nnabs ‖y‖) (fun a : ℝ => ‖x + a • y‖) univ := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a _ b _
  rw [Real.coe_nnabs, abs_of_nonneg (norm_nonneg _), Real.dist_eq, Real.dist_eq]
  apply le_trans (abs_norm_sub_norm_le _ _)
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]

lemma heading_cont {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ℝ → E) (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, v t ≠ 0) :
    ContinuousOn (heading v) (Icc 0 1) :=
  (hv.norm.inv₀ (fun t ht => norm_ne_zero_iff.mpr (hn t ht))).smul hv

lemma first_variation {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v w : ℝ → E) (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, v t ≠ 0)
    (hw : ContinuousOn w (Icc 0 1)) :
    HasDerivAt (fun a : ℝ => arc (fun t => v t + a • w t))
      (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, w t⟫) 0 := by
  have hc (a : ℝ) : ContinuousOn (fun t => ‖v t + a • w t‖) (Icc 0 1) :=
    (hv.add (continuousOn_const.smul hw)).norm
  exact (hasDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume.restrict (Icc (0 : ℝ) 1))
    (F := fun (a : ℝ) t => ‖v t + a • w t‖) (x₀ := 0)
    (F' := fun t => ⟪heading v t, w t⟫) (bound := fun t => ‖w t‖) univ_mem
    (Eventually.of_forall fun a => (hc a).aestronglyMeasurable measurableSet_Icc)
    (hc 0).integrableOn_Icc
    (((heading_cont v hv hn).inner hw).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc (fun t _ => norm_lip (v t) (w t)))
    hw.norm.integrableOn_Icc
    (ae_restrict_of_forall_mem measurableSet_Icc
      (fun t ht => norm_variation (v t) (w t) (hn t ht)))).2

lemma mean_pair {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (w : ℝ → E) (hw : ContinuousOn w (Icc 0 1)) (hz : (∫ t in Icc (0 : ℝ) 1, w t) = 0)
    (c : E) : (∫ t in Icc (0 : ℝ) 1, ⟪c, w t⟫) = 0 := by
  have h := (innerSL ℝ c).integral_comp_comm
    (show Integrable w (volume.restrict (Icc (0 : ℝ) 1)) from hw.integrableOn_Icc)
  rw [hz, map_zero] at h
  exact h

lemma fluctuation_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℝ → E) (hu : ContinuousOn u (Icc 0 1))
    (hz : ∀ w : ℝ → E, ContinuousOn w (Icc 0 1) → (∫ t in Icc (0 : ℝ) 1, w t) = 0 →
      (∫ t in Icc (0 : ℝ) 1, ⟪u t, w t⟫) = 0) :
    ∃ c : E, ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), u t = c := by
  let c := ∫ t in Icc (0 : ℝ) 1, u t
  let w := fun t => u t - c
  have hw : ContinuousOn w (Icc 0 1) := hu.sub continuousOn_const
  have hm : (∫ t in Icc (0 : ℝ) 1, w t) = 0 := by
    unfold w
    rw [integral_sub hu.integrableOn_Icc
      (continuousOn_const (c := c)).integrableOn_Icc, integral_const,
      measureReal_restrict_apply_univ, Real.volume_real_Icc]
    simp [c]
  have he : (∫ t in Icc (0 : ℝ) 1, ‖w t‖ ^ 2) = 0 := by
    have e (t : ℝ) : ‖w t‖ ^ 2 = ⟪u t, w t⟫ - ⟪c, w t⟫ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
    simp only [e]
    rw [integral_sub (hu.inner hw).integrableOn_Icc
      (continuousOn_const.inner hw).integrableOn_Icc, hz w hw hm, mean_pair w hw hm c,
      sub_self]
  refine ⟨c, ?_⟩
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun t => ‖w t‖ ^ 2)
    (fun t => sq_nonneg _) (hw.norm.pow 2).integrableOn_Icc).mp he
  filter_upwards [hae] with t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

lemma stationary_iff {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E)
    (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, v t ≠ 0) :
    Stationary v ↔ ∃ c : E, ∀ t ∈ Icc (0 : ℝ) 1, heading v t = c := by
  constructor
  · intro h
    have hu := heading_cont v hv hn
    have hz : ∀ w : ℝ → E, ContinuousOn w (Icc 0 1) → (∫ t in Icc (0 : ℝ) 1, w t) = 0 →
        (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, w t⟫) = 0 :=
      fun w hw h0 => (first_variation v w hv hn hw).unique (h w hw h0)
    obtain ⟨c, hc⟩ := fluctuation_zero _ hu hz
    have he : heading v =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun _ => c) := hc
    have hd : Icc (0 : ℝ) 1 ⊆ closure (interior (Icc (0 : ℝ) 1)) := by
      rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨c, fun _ ht => Measure.eqOn_of_ae_eq he hu continuousOn_const hd ht⟩
  · rintro ⟨c, hc⟩ w hw h0
    have e : (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, w t⟫) = 0 := by
      refine Eq.trans ?_ (mean_pair w hw h0 c)
      exact integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Icc
        (fun t ht => congrArg (fun z => ⟪z, w t⟫) (hc t ht)))
    have hv' := first_variation v w hv hn hw
    rwa [e] at hv'

lemma arc_chord {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E) (hv : ContinuousOn v (Icc 0 1))
    (hn : ∀ t ∈ Icc 0 1, v t ≠ 0) (h : Stationary v) :
    arc v = ‖∫ t in Icc (0 : ℝ) 1, v t‖ := by
  obtain ⟨c, hc⟩ := (stationary_iff v hv hn).mp h
  have hu : ‖c‖ = 1 := by
    have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hz := norm_ne_zero_iff.mpr (hn 0 ht)
    rw [← hc 0 ht, heading, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hz]
  have he : (∫ t in Icc (0 : ℝ) 1, v t) = arc v • c := by
    unfold arc
    rw [← integral_smul_const]
    apply integral_congr_ae
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    change v t = ‖v t‖ • c
    rw [← hc t ht, heading, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn t ht)), one_smul]
  have ha : 0 ≤ arc v := integral_nonneg (fun _ => norm_nonneg _)
  rw [he, norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg ha, mul_one]

lemma variation_parts {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u' z : ℝ → E) (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, v t ≠ 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (heading v) (u' t) t)
    (hu' : Continuous u') (hz : ContDiff ℝ 1 z) (hz0 : z 0 = 0) (hz1 : z 1 = 0) :
    HasDerivAt (fun a : ℝ => arc (fun t => v t + a • deriv z t))
      (-(∫ t in Icc (0 : ℝ) 1, ⟪u' t, z t⟫)) 0 := by
  have hc := heading_cont v hv hn
  have hd := (hz.continuous_deriv le_rfl).continuousOn (s := Icc 0 1)
  have h1 : ContinuousOn (fun t => ⟪u' t, z t⟫) (Icc 0 1) :=
    (hu'.inner hz.continuous).continuousOn
  have h2 : ContinuousOn (fun t => ⟪heading v t, deriv z t⟫) (Icc 0 1) := hc.inner hd
  have hp (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x => ⟪heading v x, z x⟫)
        (⟪u' t, z t⟫ + ⟪heading v t, deriv z t⟫) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [add_comm]
    exact (hu t ht).inner ℝ ((hz.differentiable (by norm_num)) t).hasDerivAt
  have hsum : (∫ t in Icc (0 : ℝ) 1, ⟪u' t, z t⟫ + ⟪heading v t, deriv z t⟫) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hp]
    · simp [hz0, hz1]
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact h1.add h2
  rw [integral_add h1.integrableOn_Icc h2.integrableOn_Icc] at hsum
  have h := first_variation v (deriv z) hv hn hd
  have e : (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, deriv z t⟫) =
      -(∫ t in Icc (0 : ℝ) 1, ⟪u' t, z t⟫) := by linarith
  rwa [e] at h

lemma weighted_zero (f : ℝ → ℝ) (hf : Continuous f)
    (hz : (∫ t in Icc (0 : ℝ) 1, t * (1 - t) * f t ^ 2) = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, f t = 0 := by
  let p : ℝ → ℝ := fun t => t * (1 - t) * f t ^ 2
  have hp : Continuous p := by
    unfold p
    fun_prop
  have ha : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] p := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
  have he : p =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae ha hp.continuousOn.integrableOn_Icc).mp hz
  have hd : Icc (0 : ℝ) 1 ⊆ closure (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have heq : EqOn p (fun _ => 0) (Icc (0 : ℝ) 1) :=
    Measure.eqOn_of_ae_eq he hp.continuousOn continuousOn_const hd
  have hi : EqOn f (fun _ => 0) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have h := heq (Ioo_subset_Icc_self ht)
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left
      (mul_pos ht.1 (sub_pos.mpr ht.2)).ne')
  have hc := hi.closure hf continuous_const
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hc
  exact fun _ ht => hc ht

lemma generator_test {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v u' g : ℝ → E) (hv : ContinuousOn v (Icc 0 1)) (hn : ∀ t ∈ Icc 0 1, v t ≠ 0)
    (hu : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (heading v) (u' t) t)
    (hu' : ContDiff ℝ 1 u') (hg : ContDiff ℝ 1 g) :
    StationaryAlong v g ↔ ∀ t ∈ Icc (0 : ℝ) 1, ⟪u' t, g t⟫ = 0 := by
  have hh (b : ℝ → ℝ) (hb : ContDiff ℝ 1 b) (h0 : b 0 = 0) (h1 : b 1 = 0) :=
    variation_parts v u' (fun t => b t • g t) hv hn hu hu'.continuous (hb.smul hg)
      (by simp [h0]) (by simp [h1])
  constructor
  · intro h
    let f : ℝ → ℝ := fun t => ⟪u' t, g t⟫
    have hf : ContDiff ℝ 1 f := hu'.inner ℝ hg
    let b : ℝ → ℝ := fun t => t * (1 - t) * f t
    have hb : ContDiff ℝ 1 b := (contDiff_id.mul (contDiff_const.sub contDiff_id)).mul hf
    have h0 : b 0 = 0 := by simp [b]
    have h1 : b 1 = 0 := by simp [b]
    have he := (hh b hb h0 h1).unique (h b hb h0 h1)
    rw [neg_eq_zero] at he
    apply weighted_zero f hf.continuous
    simpa only [real_inner_smul_right, b, f, mul_assoc, sq] using he
  · intro h b hb h0 h1
    have he := hh b hb h0 h1
    have hz : (∫ t in Icc (0 : ℝ) 1, ⟪u' t, b t • g t⟫) = 0 := by
      refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume.restrict (Icc (0 : ℝ) 1)))
      apply integral_congr_ae
      apply ae_restrict_of_forall_mem measurableSet_Icc
      intro t ht
      simp [real_inner_smul_right, h t ht]
    rwa [hz, neg_zero] at he

lemma position_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x v : ℝ → E) (hv : ContinuousOn v (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t) :
    ‖x 1 - x 0‖ ≤ arc v ∧ ((∀ t ∈ Icc (0 : ℝ) 1, v t ≠ 0) →
      Stationary v → arc v = ‖x 1 - x 0‖) := by
  have he : (∫ t in Icc (0 : ℝ) 1, v t) = x 1 - x 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rwa [uIcc_of_le zero_le_one]
    · apply ContinuousOn.intervalIntegrable
      rwa [uIcc_of_le zero_le_one]
  rw [← he]
  exact ⟨norm_integral_le_integral_norm _, arc_chord v hv⟩

lemma three_example : Stationary (fun _ => threeVelocity) ∧ arc (fun _ => threeVelocity) = 5 := by
  have hn : ‖threeVelocity‖ = 5 := by
    have h : ‖threeVelocity‖ ^ 2 = 25 := by
      rw [PiLp.norm_sq_eq_of_L2]
      norm_num [threeVelocity, Fintype.sum_prod_type, Fin.sum_univ_succ, Real.norm_eq_abs,
        show (2 : Fin 3) ≠ 1 by decide]
    nlinarith [norm_nonneg threeVelocity]
  have hz : threeVelocity ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  constructor
  · apply (stationary_iff _ continuousOn_const (fun _ _ => hz)).mpr
    exact ⟨‖threeVelocity‖⁻¹ • threeVelocity, fun _ _ => rfl⟩
  · unfold arc
    rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc, hn]
    norm_num

end OMA.S_mo_85925
end

open OMA.S_mo_85925 in
theorem OMA.solution : type_of% @OMA.S_mo_85925.main := by
  refine ⟨?_, ?_, ?_, three_example⟩
  · intro d ι _ _ _ _ X Y
    exact best_exists X Y
  · intro d ι _ _ _ _ X Y U V s k h
    exact best_svd X Y U V s k h
  · intro E _ _ _ v hv hn
    refine ⟨fun w hw => first_variation v w hv hn hw, stationary_iff v hv hn, ?_, ?_⟩
    · intro x hx
      have h := position_bound x v hv hx
      exact ⟨h.1, h.2 hn⟩
    · intro u' g hu hdu hg
      exact generator_test v u' g hv hn hu hdu hg
