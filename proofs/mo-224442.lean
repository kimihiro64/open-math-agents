import OMAStatements.S_mo_224442

/-!
# Two smooth lifts require different tube normalizations

On the plateau a tube forces W into a window of width proportional to r
at time one and independently forces a rescaled Brownian increment to
stay in a tube that suffices at zero. This yields the extra Gaussian
factor. For the Itô calculation only the finiteness and scaling of the
variance of a squared Gaussian increment are needed.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace OMA.S_mo_224442

def nearPath {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (u : ℝ → ℝ) (r : ℝ) : Set Ω :=
  {ω | ∀ t : ℝ≥0, t ≤ 2 → ‖liftPath (W t ω) - liftPath (u t)‖ < r}

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ}

lemma finite_law (h : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (P.map (fun ω t => W t ω)) BrownianReal.projectiveFamily := by
  intro I
  have hr : Measurable (I.restrict : (ℝ≥0 → ℝ) → (↥I → ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  rw [Measure.map_map hr (measurable_pi_lambda _ hm)]
  exact (h.hasLaw I).map_eq

def zoom (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  2 * (W (1 + 1 / 4 * t) ω - W 1 ω)

lemma zoom_law (h : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t)) :
    P.map (fun ω t => zoom W t ω) = P.map (fun ω t => W t ω) := by
  have hs : IsPreBrownianReal (zoom W) P := by
    have hq : (Real.sqrt (↑((1 : ℝ≥0) / 4) : ℝ))⁻¹ = 2 := by
      rw [NNReal.coe_div]
      have ht : Real.sqrt 4 = 2 := by
        convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 2
        norm_num
      norm_num [Real.sqrt_div, ht]
    have hs := (h.shift 1).smul (c := 1 / 4) (by norm_num)
    rw [hq] at hs
    exact hs
  exact IsProjectiveLimit.unique (finite_law hs fun t =>
    ((hm _).sub (hm _)).const_mul 2) (finite_law h hm)

lemma zoom_indep (h : IsPreBrownianReal W P) :
    IndepFun (fun ω t => zoom W t ω) (W 1) P := by
  let scale : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ := fun f t => 2 * f (1 / 4 * t)
  let first : (Iic (1 : ℝ≥0) → ℝ) → ℝ := fun f => f ⟨1, mem_Iic.mpr le_rfl⟩
  have hs : Measurable scale := measurable_pi_lambda _ fun t =>
    (measurable_pi_apply _).const_mul _
  have hf : Measurable first := measurable_pi_apply _
  exact (h.indepFun_shift 1).comp hs hf

lemma zoom_event (h : IsPreBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {A : Set (ℝ≥0 → ℝ)} {D : Set ℝ} (ha : MeasurableSet A) (hd : MeasurableSet D) :
    P.real {ω | (fun t => zoom W t ω) ∈ A ∧ W 1 ω ∈ D} =
      P.real {ω | (fun t => W t ω) ∈ A} * (gaussianReal 0 1).real D := by
  change (P ((fun ω t => zoom W t ω) ⁻¹' A ∩ W 1 ⁻¹' D)).toReal = _
  rw [(zoom_indep h).measure_inter_preimage_eq_mul A D ha hd, ENNReal.toReal_mul]
  have mz : Measurable (fun ω t => zoom W t ω) :=
    measurable_pi_lambda _ fun t => ((hm _).sub (hm _)).const_mul 2
  rw [← Measure.map_apply mz ha, zoom_law h hm, Measure.map_apply (measurable_pi_lambda _ hm) ha,
    ← Measure.map_apply (hm 1) hd, (h.hasLaw_eval 1).map_eq]
  rfl

end

section

lemma eq_coords (x : ℝ) :
    (liftPath x).re = x ∧ (liftPath x).im = x ^ 2 := by
  simp [liftPath, pow_two]

lemma small {z r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hz : |z| ≤ r / 4) :
    ‖liftPath z - liftPath 0‖ < r := by
  have hsq : |z| ^ 2 ≤ |z| := by nlinarith [abs_nonneg z]
  simp only [liftPath, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, sub_zero]
  refine lt_of_le_of_lt (norm_add_le _ _) ?_
  rw [norm_mul, Complex.norm_I, one_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  linarith

lemma squeeze_re {z r : ℝ} (hr : r ≤ 1)
    (hz : ‖liftPath z - liftPath 16‖ < r) :
    |z - 16| < r / 16 := by
  have ha := (Complex.abs_re_le_norm _).trans_lt hz
  have hb := (Complex.abs_im_le_norm _).trans_lt hz
  rw [Complex.sub_re, (eq_coords _).1, (eq_coords _).1, abs_lt] at ha
  rw [Complex.sub_im, (eq_coords _).2, (eq_coords _).2, abs_lt] at hb
  apply abs_lt.mpr
  constructor
  · by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 16-z by linarith) (show 0 ≤ z by linarith)]
  · by_contra! hn
    nlinarith

lemma plateau {t : ℝ≥0} (ht : 1 ≤ t) : rise t = 16 := by
  have h : (1 : ℝ) ≤ t := by exact_mod_cast ht
  simp [rise, Real.smoothTransition.one_of_one_le h]

open scoped ContDiff in
lemma smooth_rise : ContDiff ℝ ∞ rise ∧ rise 0 = 0 := by
  constructor
  · exact contDiff_const.mul Real.smoothTransition.contDiff
  · simp [rise, Real.smoothTransition.zero_of_nonpos le_rfl]

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

def times : ℕ → Iic (2 : ℝ≥0) :=
  letI : Nonempty (Iic (2 : ℝ≥0)) := ⟨⟨2, mem_Iic.mpr le_rfl⟩⟩
  TopologicalSpace.denseSeq _

def inner (r : ℝ) : Set (ℝ≥0 → ℝ) :=
  ⋂ n : ℕ, {f | |f (times n)| ≤ r / 4}

lemma inner_meas (r : ℝ) : MeasurableSet (inner r) :=
  MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_pi_apply _).abs measurable_const

lemma inner_zero (h : IsBrownianReal W P)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    P.real {ω | (fun t => W t ω) ∈ inner r} ≤ P.real (nearPath W 0 r) := by
  let : Nonempty (Iic (2 : ℝ≥0)) := ⟨⟨2, mem_Iic.mpr le_rfl⟩⟩
  have hd : DenseRange times := TopologicalSpace.denseRange_denseSeq _
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [h.cont] with ω hc
  intro hm t ht
  apply small hr hr'
  exact hd.induction_on (p := fun s => |W s ω| ≤ r / 4) ⟨t, mem_Iic.mpr ht⟩
    (isClosed_le (hc.comp continuous_subtype_val).abs continuous_const)
    (fun n => mem_iInter.mp hm n)

omit [MeasurableSpace Ω] in
lemma zoom_bound {r : ℝ} (hr : r ≤ 1) {ω : Ω} (hw : ω ∈ nearPath W rise r) :
    (fun t => zoom W t ω) ∈ inner r ∧ W 1 ω ∈ Metric.ball (16 : ℝ) r := by
  have bound (s : ℝ≥0) (a : 1 ≤ s) (b : s ≤ 2) : |W s ω - 16| < r / 16 := by
    apply squeeze_re hr
    rw [← plateau a]
    exact hw s b
  have h₁ := bound 1 le_rfl (by norm_num)
  constructor
  · apply mem_iInter.mpr
    intro n
    have ht : ((times n).val : ℝ≥0) ≤ 2 := (times n).property
    have h₂ := bound (1 + 1 / 4 * (times n).val) (le_add_of_nonneg_right (by positivity))
      (by
        have ht' : ((times n).val : ℝ) ≤ 2 := by exact_mod_cast ht
        change (1 : ℝ≥0) + 1 / 4 * _ ≤ 2
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith)
    change |2 * (W (1 + 1 / 4 * (times n).val) ω - W 1 ω)| ≤ r / 4
    rw [abs_lt] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq]
    linarith [abs_nonneg (W 1 ω - 16)]

lemma tube_estimate (h : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    P.real (nearPath W rise r) ≤
      P.real (nearPath W 0 r) * (gaussianReal 0 1).real (Metric.ball (16 : ℝ) r) := by
  refine le_trans (b := P.real {ω | (fun t => zoom W t ω) ∈ inner r ∧
    W 1 ω ∈ Metric.ball (16 : ℝ) r}) (measureReal_mono (fun _ hw => zoom_bound hr' hw)) ?_
  rw [zoom_event h.toIsPreBrownianReal hm (inner_meas r) measurableSet_ball]
  exact mul_le_mul_of_nonneg_right (inner_zero h hr hr') measureReal_nonneg

end

section

lemma vanishes (x : ℝ) :
    Tendsto (fun r => (gaussianReal 0 1).real (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let μ := gaussianReal 0 1
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have he : (⋂ r : ℝ, ⋂ (_ : r > 0), Metric.ball x r) = {x} := by
    ext y
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      exact lt_irrefl _ (hy _ (dist_pos.mpr hne))
    · rintro rfl r hr
      simpa using hr
  have hl := tendsto_measure_biInter_gt (μ := μ) (s := Metric.ball x) (a := 0)
    (fun _ _ => measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ h => Metric.ball_subset_ball h)
    ⟨1, one_pos, measure_ne_top _ _⟩
  rw [he, measure_singleton] at hl
  simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

lemma normalized_zero (h : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {c : ℝ → ℝ} (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ c r)
    {b : ℝ} (hb : Tendsto (fun r => c r * P.real (nearPath W 0 r)) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun r => c r * P.real (nearPath W rise r)) (𝓝[>] 0) (𝓝 0) := by
  have hu := hb.mul (vanishes 16)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [hc] with r hr
    exact mul_nonneg hr measureReal_nonneg
  · filter_upwards [hc, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hc' hr hr'
    simp only [mul_assoc]
    exact mul_le_mul_of_nonneg_left (tube_estimate h hm hr (le_of_lt hr')) hc'

lemma raw_zero (h : IsBrownianReal W P) :
    Tendsto (fun r => P.real (nearPath W 0 r)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (vanishes 0)
  · exact Eventually.of_forall fun _ => measureReal_nonneg
  · refine Eventually.of_forall fun r => ?_
    have eq : P {ω | W 1 ω ∈ Metric.ball 0 r} = gaussianReal 0 1 (Metric.ball 0 r) :=
      (h.hasLaw_eval 1).measure_eq measurableSet_ball
    rw [measureReal_def, measureReal_def, ← eq]
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono _)
    intro ω hw
    have z := (Complex.abs_re_le_norm _).trans_lt (hw 1 (by norm_num))
    rw [Complex.sub_re, (eq_coords _).1, (eq_coords _).1] at z
    exact Metric.mem_ball.mpr (by rw [Real.dist_eq]; exact z)

end

def squares {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, (inc W d i ω) ^ 2

section

def dispersion : ℝ :=
  Var[fun x : ℝ => x ^ 2; gaussianReal 0 1]

lemma var_square (d : ℝ≥0) :
    Var[fun x : ℝ => x ^ 2; gaussianReal 0 d] = (d : ℝ) ^ 2 * dispersion := by
  have hmap : (gaussianReal 0 1).map (fun x => Real.sqrt d * x) = gaussianReal 0 d := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    have he : (⟨Real.sqrt d ^ 2, sq_nonneg _⟩ : ℝ≥0) = d :=
      NNReal.eq (Real.sq_sqrt d.coe_nonneg)
    exact congrArg (gaussianReal 0) he
  rw [← hmap, variance_map (by fun_prop) (by fun_prop)]
  have he : (fun x : ℝ => x ^ 2) ∘ (fun x => Real.sqrt d * x) =
      (fun x : ℝ => (d : ℝ) * x ^ 2) := by
    ext x
    simp [mul_pow, Real.sq_sqrt]
  rw [he, variance_const_mul ↑d (fun x : ℝ => x ^ 2)]
  rfl

lemma gauss_second (d : ℝ≥0) : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 d) = d := by
  have h := variance_id_gaussianReal (μ := 0) (v := d)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ}

lemma inc_law (h : IsPreBrownianReal W P) (d : ℝ≥0) (i : ℕ) :
    HasLaw (inc W d i) (gaussianReal 0 d) P := by
  have hw := h.hasLaw_sub ((↑i + 1) * d) (↑i * d)
  have he : nndist (↑(((i : ℝ≥0) + 1) * d) : ℝ) (↑((i : ℝ≥0) * d) : ℝ) = d := by
    apply NNReal.eq
    rw [coe_nndist, Real.dist_eq]
    push_cast
    rw [show ((i : ℝ) + 1) * d - i * d = d by ring, abs_of_nonneg d.coe_nonneg]
  exact (congrArg (fun v => HasLaw (inc W d i) (gaussianReal 0 v) P) he).mp hw

lemma square_lp (h : IsPreBrownianReal W P) (d : ℝ≥0) (i : ℕ) :
    MemLp (fun ω => inc W d i ω ^ 2) 2 P := by
  have hg : HasGaussianLaw (inc W d i) P :=
    h.isGaussianProcess.hasGaussianLaw_fun_sub
  apply (memLp_two_iff_integrable_sq ((inc_law h d i).aemeasurable.pow_const 2).aestronglyMeasurable).mpr
  have m : MemLp (inc W d i) (↑(4 : ℕ)) P := hg.memLp (by simp)
  have hu := m.integrable_norm_pow (by norm_num)
  simpa only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using hu

lemma inc_independence (h : IsPreBrownianReal W P) (d : ℝ≥0) :
    iIndepFun (fun i ω => inc W d i ω) P := by
  have g : Monotone (fun i : ℕ => (i : ℝ≥0) * d) := fun i j hle =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity)
  simpa only [inc, Nat.cast_add, Nat.cast_one] using h.hasIndepIncrements.nat g

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

lemma squares_mean (h : IsPreBrownianReal W P) (d : ℝ≥0) (n : ℕ) :
    (∫ ω, squares W d n ω ∂P) = n * (d : ℝ) := by
  unfold squares
  rw [integral_finsetSum _ (fun i _ => (square_lp h d i).integrable (by norm_num))]
  have hr (i : ℕ) : (∫ ω, inc W d i ω ^ 2 ∂P) = d :=
    ((inc_law h d i).integral_comp (f := fun x => x ^ 2) (by fun_prop)).trans (gauss_second d)
  simp [hr]

lemma squares_var (h : IsPreBrownianReal W P) (d : ℝ≥0) (n : ℕ) :
    Var[squares W d n; P] = n * ((d : ℝ) ^ 2 * dispersion) := by
  let X := fun i ω => inc W d i ω ^ 2
  have hi : iIndepFun X P :=
    (inc_independence h d).comp (γ := fun _ => ℝ) (fun _ x => x ^ 2) (by intro; fun_prop)
  have hp (i : ℕ) : MemLp (X i) 2 P := square_lp h d i
  have hv (i : ℕ) : Var[X i; P] = (d : ℝ) ^ 2 * dispersion := by
    have hv := var_square d
    rw [← (inc_law h d i).map_eq, variance_map (by fun_prop) (inc_law h d i).aemeasurable] at hv
    exact hv
  unfold squares
  rw [variance_fun_sum' (X := X) (fun i _ => hp i)]
  calc
    _ = ∑ i ∈ Finset.range n, (d : ℝ) ^ 2 * dispersion := by
      refine Finset.sum_congr rfl fun i hi' => ?_
      rw [Finset.sum_eq_single_of_mem i hi' (fun j _ hn =>
        (hi.indepFun (Ne.symm hn)).covariance_eq_zero (hp i) (hp j))]
      exact (covariance_self (hp i).aemeasurable).trans (hv i)
    _ = _ := by simp

lemma squares_error (h : IsPreBrownianReal W P) (t : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    (∫ ω, (squares W (t / n) n ω - t) ^ 2 ∂P) = ((t : ℝ) ^ 2 * dispersion) / n := by
  have me : MemLp (squares W (t / n) n) 2 P :=
    memLp_finsetSum _ (fun i _ => square_lp h (t/n) i)
  have he := squares_var h (t / n) n
  rw [variance_eq_integral me.aemeasurable, squares_mean h] at he
  have hh : (n : ℝ) ≠ 0 := by positivity
  rw [show (n : ℝ) * ↑(t / (n : ℝ≥0)) = t by push_cast; field_simp] at he
  rw [he]
  push_cast
  field_simp

end

def stepTerm {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (i : ℕ) (ω : Ω) : ℂ :=
  coeff (liftPath (W (i * d) ω)) * (inc W d i ω : ℂ)

section

variable {Ω : Type*}

lemma one_step (x y : ℝ) :
    liftPath y - liftPath x =
      coeff (liftPath x) * (↑(y - x) : ℂ) + Complex.I * (↑((y - x) ^ 2) : ℂ) := by
  rw [coeff, (eq_coords x).1]
  unfold liftPath
  push_cast
  ring

lemma telescope (W : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (n : ℕ) (ω : Ω) :
    liftPath (W (n * d) ω) - liftPath (W 0 ω) =
      (∑ i ∈ Finset.range n, stepTerm W d i ω) + Complex.I * (squares W d n ω : ℂ) := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    rw [Nat.cast_succ, Finset.sum_range_succ, squares, Finset.sum_range_succ,
      Complex.ofReal_add, mul_add]
    have hh : liftPath (W ((↑n + 1) * d) ω) - liftPath (W (n * d) ω) =
        stepTerm W d n ω + Complex.I * (↑(inc W d n ω ^ 2) : ℂ) := one_step _ _
    unfold squares at ih
    linear_combination (norm := ring) hh + ih

lemma scalar_error (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    ‖liftPath (W t ω) - liftPath (W 0 ω) - Complex.I * (↑(t : ℝ) : ℂ) -
        ∑ i ∈ Finset.range n, stepTerm W (t / n) i ω‖ ^ 2 =
      (squares W (t / n) n ω - t) ^ 2 := by
  have h := telescope W (t/n) n ω
  rw [mul_div_cancel₀ _ (show (n : ℝ≥0) ≠ 0 by positivity)] at h
  rw [h, show ∀ u v w : ℂ, u + Complex.I * v - Complex.I * w - u =
    Complex.I * (v - w) by intros; ring, norm_mul, Complex.norm_I, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

lemma mesh_L2 (h : IsPreBrownianReal W P) (t : ℝ≥0) (n : ℕ) :
    Integrable (fun ω => (squares W (t/n) n ω - t) ^ 2) P := by
  have m : MemLp (squares W (t/n) n) 2 P :=
    memLp_finsetSum _ fun i _ => square_lp h (t/n) i
  exact (m.sub (memLp_const (t : ℝ))).integrable_sq

lemma mesh_limit (h : IsPreBrownianReal W P) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => ∫ ω, (squares W (t/n) n ω - t) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((t : ℝ) ^ 2 * dispersion) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (squares_error h t n hn).symm

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma place_sq (j : ι) (x y : ℂ) : distSq (place j x) (place j y) = ‖x - y‖ ^ 2 := by
  unfold distSq
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp [place]
  · intro i _ h
    simp [place, h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma mass_eq (j : ι) (u : ℝ → ℝ) {r : ℝ} (hr : 0 < r) :
    mass P W j (curve j u) r = P.real (nearPath W u r) := by
  simp only [mass, nearPath, driven, curve, place_sq,
    sq_lt_sq, abs_norm, abs_of_pos hr]

omit [Fintype ι] [MeasurableSpace Ω] in
lemma single_error (j i : ι) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    (fun ω => ‖residual j W t n i ω‖ ^ 2) =
      if i = j then (fun ω => (squares W (t/n) n ω - t) ^ 2) else 0 := by
  by_cases hj : i = j
  · subst i
    rw [if_pos rfl]
    funext ω
    simpa only [residual, noise, driven, drift, place, if_true, stepTerm] using
      scalar_error W t n hn ω
  · rw [if_neg hj]
    funext ω
    simp [residual, noise, driven, drift, place, hj]

lemma ito_lift (j : ι) (h : IsBrownianReal W P) : ItoSolution P W j := by
  constructor
  · filter_upwards [h.cont, h.eval_zero_ae_eq_zero] with ω hw hz
    constructor
    · ext i
      simp [driven, place, liftPath, hz]
    · apply continuous_pi
      intro i
      by_cases hi : i = j
      · simp only [driven, place, if_pos hi, liftPath]
        fun_prop
      · simp only [driven, place, if_neg hi]
        exact continuous_const
  · intro t i
    constructor
    · intro n hn
      rw [single_error j i W t n hn]
      split
      · exact mesh_L2 h.toIsPreBrownianReal t n
      · exact integrable_zero _ _ _
    · by_cases hi : i = j
      · apply (mesh_limit h.toIsPreBrownianReal t).congr'
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [single_error j i W t n hn, if_pos hi]
      · apply tendsto_const_nhds.congr'
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [single_error j i W t n hn, if_neg hi]
        simp

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ}

lemma measurable_tube (j : ι) (h : IsBrownianReal W P) (hm : ∀ t, Measurable (W t))
    {v : ℝ → ι → ℂ} (hv : Continuous v) (r : ℝ) :
    NullMeasurableSet {ω | ∀ t : ℝ≥0, t ≤ 2 → distSq (driven j W t ω) (v t) < r ^ 2} P := by
  let : Nonempty (Iic (2 : ℝ≥0)) := ⟨⟨2, mem_Iic.mpr le_rfl⟩⟩
  have hd : DenseRange times := TopologicalSpace.denseRange_denseSeq _
  let F (ω : Ω) (s : Iic (2 : ℝ≥0)) := distSq (driven j W s ω) (v s)
  let E := ⋃ q : ℚ, ⋃ (_ : (q : ℝ) < r ^ 2), ⋂ n : ℕ, {ω | F ω (times n) ≤ q}
  have he : MeasurableSet E := by
    refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iInter fun n => measurableSet_le ?_ measurable_const
    have ha (s : Iic (2 : ℝ≥0)) (i : ι) : Measurable (fun ω => driven j W s ω i) := by
      by_cases hi : i = j
      · simp only [driven, place, if_pos hi, liftPath]
        fun_prop
      · simp only [driven, place, if_neg hi]
        exact measurable_const
    unfold F distSq
    exact Finset.measurable_fun_sum _ fun i _ => ((ha _ _).sub measurable_const).norm.pow_const _
  apply he.nullMeasurableSet.congr
  filter_upwards [h.cont] with ω hw
  have hc : Continuous (F ω) := by
    have ha (i : ι) : Continuous (fun s : Iic (2 : ℝ≥0) => driven j W s ω i) := by
      by_cases hi : i = j
      · simp only [driven, place, if_pos hi, liftPath]
        fun_prop
      · simp only [driven, place, if_neg hi]
        exact continuous_const
    unfold F distSq
    apply continuous_finsetSum
    intro i _
    exact ((ha i).sub (show Continuous fun s : Iic (2 : ℝ≥0) => v s i by fun_prop)).norm.pow _
  apply propext
  change ω ∈ E ↔ ∀ t : ℝ≥0, t ≤ 2 → distSq (driven j W t ω) (v t) < r ^ 2
  simp only [E, mem_iUnion, mem_iInter, mem_ofPred]
  constructor
  · rintro ⟨q, hq, hs⟩ t ht
    exact lt_of_le_of_lt (hd.induction_on (p := fun s => F ω s ≤ (q : ℝ))
      ⟨t, mem_Iic.mpr ht⟩ (isClosed_le hc continuous_const) hs) hq
  · intro ht
    have compact : IsCompact (Iic (2 : ℝ≥0)) := by
      rw [← Icc_bot]
      exact isCompact_Icc
    let : CompactSpace (Iic (2 : ℝ≥0)) := isCompact_iff_compactSpace.mp compact
    obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Iic (2 : ℝ≥0)))
      hc.continuousOn
    obtain ⟨q, hq, hr⟩ := exists_rat_btwn (show F ω s < r ^ 2 from ht s s.property)
    exact ⟨q, hr, fun n => le_trans (hs (mem_univ (times n))) hq.le⟩

end

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ}

omit [Fintype ι] in
lemma curve_zero (j : ι) : curve j 0 = 0 := by
  funext t i
  simp [curve, place, liftPath]

open scoped ContDiff in
lemma smooth_noise (j : ι) : ContDiff ℝ ∞ (noise j) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = j
  · simp only [noise, place, if_pos hi, coeff]
    have ha : ContDiff ℝ ∞ (fun x : ι → ℂ => x j) := by fun_prop
    have hb : ContDiff ℝ ∞ (fun x : ι → ℂ => ((x j).re : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp ha)
    exact contDiff_const.add (contDiff_const.mul hb)
  · simp only [noise, place, if_neg hi]
    exact contDiff_const

open scoped ContDiff in
lemma smooth_curve (j : ι) : ContDiff ℝ ∞ (curve j rise) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = j
  · have hs := smooth_rise.1
    simp only [curve, place, if_pos hi, liftPath]
    have hc : ContDiff ℝ ∞ (fun t => (rise t : ℂ)) := Complex.ofRealCLM.contDiff.comp hs
    exact hc.add (contDiff_const.mul (hc.pow 2))
  · simp only [curve, place, if_neg hi]
    exact contDiff_const

omit [Fintype ι] in
lemma noise_ne (j : ι) (z : ι → ℂ) : noise j z ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re (congrFun hz j)
  simp [noise, place, coeff, Complex.mul_re, Complex.mul_im] at hr

lemma obstruction (h : IsBrownianReal W P) (hm : ∀ t, Measurable (W t)) (j : ι) :
    Obstruction P W j := by
  refine ⟨ito_lift j h, smooth_noise j, noise_ne j, fun _ hv => measurable_tube j h hm hv,
    smooth_curve j, ?_, ?_, ?_, ?_⟩
  · funext i
    simp [curve, smooth_rise.2, place, liftPath]
  · apply (raw_zero h).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [curve_zero] using (mass_eq (P := P) (W := W) j 0 hr).symm
  · intro r hr h1
    rw [mass_eq j rise hr, ← curve_zero j, mass_eq j 0 hr]
    exact tube_estimate h hm hr h1
  · rintro ⟨c, hc, hv⟩
    obtain ⟨a, ha⟩ := hv 0 contDiff_const rfl
    obtain ⟨b, hb⟩ := hv rise smooth_rise.1 smooth_rise.2
    have hn := normalized_zero h hm hc (b := Real.exp (-(1 / 2) * a)) (by
      apply ha.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [mass_eq j 0 hr])
    have h0 : Tendsto (fun r => c r * mass P W j (curve j rise) r) (𝓝[>] 0) (𝓝 0) := by
      apply hn.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      rw [mass_eq j rise hr]
    exact (Real.exp_pos _).ne' (tendsto_nhds_unique hb h0)

end

end OMA.S_mo_224442
end

open OMA.S_mo_224442 in
theorem OMA.solution : type_of% @OMA.S_mo_224442.main := by
  intro Ω m P hp W h hm n hn
  exact ⟨fun j => obstruction h hm j, fun j => obstruction h hm j⟩
