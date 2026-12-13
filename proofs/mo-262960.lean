import OMAStatements.S_mo_262960

/-!
# A finite branching chain with an independent exponential clock

The strong law controls the clock uniformly after rescaling. Uniform
continuity then handles the displacement of sample times. Clipping
eventually disappears on every uniformly converging sequence of paths.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval ENNReal
noncomputable section
namespace OMA.S_mo_262960

section

lemma density_one (x : ℝ) (hx : x ≠ 0) :
    exponentialPDFReal 1 x = (Ioi (0 : ℝ)).indicator (fun t => Real.exp (-t)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [exponentialPDFReal, gammaPDFReal, h.not_ge, h.not_gt]
  · simp [exponentialPDFReal, gammaPDFReal, h, h.le]

lemma pdf_meas : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

lemma exp_mean : (∫ x : ℝ, x ∂expMeasure 1) = 1 := by
  change (∫ x : ℝ, x ∂volume.withDensity (exponentialPDF 1)) = 1
  rw [integral_withDensity_eq_integral_toReal_smul pdf_meas
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  have h : (∫ x : ℝ in Ioi 0, Real.exp (-x) * x) = 1 := by
    have g := Real.Gamma_eq_integral (show (0 : ℝ) < 1 + 1 by norm_num)
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one] at g
    simpa only [add_sub_cancel_right, Real.rpow_one, one_mul] using g.symm
  refine Eq.trans ?_ h
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx
  rw [exponentialPDF, ENNReal.toReal_ofReal (exponentialPDFReal_nonneg one_pos x),
    density_one x hx, smul_eq_mul]
  by_cases he : x ∈ Ioi (0 : ℝ) <;> simp [he]

lemma exp_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  change ∀ᵐ x ∂volume.withDensity (exponentialPDF 1), 0 < x
  rw [ae_withDensity_iff pdf_meas]
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := by simp [ae_iff]
  filter_upwards [hn] with x hx h
  by_contra he
  exact h (by rw [exponentialPDF, density_one x hx, indicator_of_notMem
    (show x ∉ Ioi (0 : ℝ) from he), ENNReal.ofReal_zero])

lemma clock_law :
    IsProbabilityMeasure clocks ∧
    ∀ᵐ u ∂clocks, (∀ k, 0 < u k) ∧
      Tendsto (fun n : ℕ => elapsed u n / n) atTop (𝓝 1) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hmap (i : ℕ) : Measure.map (fun u : ℕ → ℝ => u i) clocks = expMeasure 1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure 1) i
  have hp (i : ℕ) : MeasurePreserving (fun u : ℕ → ℝ => u i) clocks (expMeasure 1) :=
    ⟨measurable_pi_apply i, hmap i⟩
  have hi : Integrable (fun x : ℝ => x) (expMeasure 1) := by
    by_contra he
    exact one_ne_zero (exp_mean.symm.trans (integral_undef he))
  have h0 : Integrable (fun u : ℕ → ℝ => u 0) clocks :=
    (hp 0).integrable_comp_of_integrable hi
  have hind : iIndepFun (fun i (u : ℕ → ℝ) => u i) clocks :=
    iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure 1)
      (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id)
  have hll := strong_law_ae_real (fun i (u : ℕ → ℝ) => u i) h0
    (fun _ _ hij => hind.indepFun hij)
    (fun i => ⟨(hp i).measurable.aemeasurable, (hp 0).measurable.aemeasurable,
      (hmap i).trans (hmap 0).symm⟩)
  have he : (∫ u : ℕ → ℝ, u 0 ∂clocks) = 1 := by
    have hm := integral_map (μ := clocks) (hp 0).measurable.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [hmap] at hm
    exact hm.symm.trans exp_mean
  rw [he] at hll
  have hpos : ∀ᵐ u ∂clocks, ∀ k, 0 < u k :=
    ae_all_iff.mpr (fun k => (hp k).quasiMeasurePreserving.ae exp_pos)
  exact ⟨by unfold clocks; infer_instance, hpos.and hll⟩

end

section

variable {u : ℕ → ℝ}

lemma phase_props (u : ℕ → ℝ) (n : ℕ) (t : I) :
    phase u n t ≤ n ∧ elapsed u (phase u n t) ≤ n * (t : ℝ) ∧
      (phase u n t < n → n * (t : ℝ) < elapsed u (phase u n t + 1)) := by
  let F := (Finset.range (n + 1)).filter (fun k => elapsed u k ≤ n * (t : ℝ))
  have hF : F.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    simpa [elapsed] using mul_nonneg (Nat.cast_nonneg (α := ℝ) n) t.property.1
  have hm : phase u n t ∈ F := by
    obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup F hF id
    exact (show F.sup id ∈ F from he.symm ▸ hk)
  obtain ⟨hk, he⟩ := Finset.mem_filter.mp hm
  refine ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hk), he, ?_⟩
  intro h
  by_contra! hle
  have hj : phase u n t + 1 ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  exact (Nat.lt_succ_self (phase u n t)).not_ge (Finset.le_sup (f := id) hj)

lemma uniform_elapsed (hu : Tendsto (fun n : ℕ => elapsed u n / n) atTop (𝓝 1))
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |elapsed u k - k| + 1 < e * n := by
  have hh : 0 < e / 2 := half_pos he
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hu (e / 2) hh)
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range (K + 1),
      |elapsed u k - k| + 1 < e * n := by
    apply (Finset.eventually_all _).mpr
    intro k _
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((|elapsed u k - k| + 1) / e))] with n hn
    exact (div_lt_iff₀' he).mp hn
  filter_upwards [hsmall, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (1 / (e / 2)))] with n hs hn
  intro k hk
  by_cases h : k ≤ K
  · exact hs k (Finset.mem_range.mpr (by omega))
  have hnk : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha := hK k (by omega)
  have hdiff : elapsed u k / k - 1 = (elapsed u k - k) / k := by
    rw [sub_div, div_self hp.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at ha
  have hb := mul_le_mul_of_nonneg_left hnk hh.le
  have hc := (div_lt_iff₀' hh).mp hn
  linarith

lemma clock_uniform (hu : Tendsto (fun n : ℕ => elapsed u n / n) atTop (𝓝 1)) :
    TendstoUniformly (fun n (t : I) => grid n (phase u n t)) id atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  filter_upwards [uniform_elapsed hu he, eventually_gt_atTop 0] with n h hn
  intro t
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hkn, htime, hnext⟩ := phase_props u n t
  change dist (t : ℝ) ((min (phase u n t) n : ℕ) / (n : ℝ)) < e
  rw [min_eq_left hkn, Real.dist_eq, abs_lt]
  have hk := h (phase u n t) hkn
  constructor
  · rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    apply (div_lt_iff₀ hp).mpr
    linarith [neg_le_abs (elapsed u (phase u n t) - (phase u n t : ℝ))]
  · rw [sub_lt_iff_lt_add', ← sub_lt_iff_lt_add]
    apply (lt_div_iff₀ hp).mpr
    rcases hkn.eq_or_lt with ht | ht
    · rw [ht]
      nlinarith [t.property.2]
    · have hsucc := h (phase u n t + 1) ht
      have hx := le_abs_self (elapsed u (phase u n t + 1) - ((phase u n t + 1 : ℕ) : ℝ))
      rw [Nat.cast_add, Nat.cast_one] at hsucc hx
      linarith [hnext ht]

end

section

variable {Ω : Type*} [MeasurableSpace Ω]

lemma sample_meas (X : Ω → C(I, ℝ)) (hm : ∀ t, Measurable (fun ω => X ω t))
    (n : ℕ) (w : Word n) : MeasurableSet {ω | sample n (X ω) = w} := by
  have he : {ω | sample n (X ω) = w} =
      ⋂ i : Fin n, {ω | (sample n (X ω) i).val = (w i).val} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h _ => by rw [h], fun h => funext fun i => Subtype.ext (h i)⟩
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hclip : Measurable (fun z : ℤ => (clip n z).val) := measurable_of_countable _
  exact measurableSet_eq_fun
    (hclip.comp ((measurable_const.mul (hm (grid n (i.val + 1)))).floor)) measurable_const

lemma weight_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → C(I, ℝ))
    (hm : ∀ t, Measurable (fun ω => X ω t)) (n : ℕ) :
    ∑ w, weight μ X n w = 1 := by
  have h := sum_measureReal_preimage_singleton (μ := μ)
    (f := fun ω => sample n (X ω)) Finset.univ (fun w _ => sample_meas X hm n w)
  simpa only [Finset.coe_univ, preimage_univ, measureReal_def, measure_univ,
    ENNReal.toReal_one] using! h

lemma clip_exact (n : ℕ) {y : ℝ} (hy : |y| ≤ n) :
    (clip n ⌊(n : ℝ) * y⌋).val = ⌊(n : ℝ) * y⌋ := by
  obtain ⟨hl, hr⟩ := abs_le.mp hy
  have h₁ : -((n : ℤ) ^ 2) ≤ ⌊(n : ℝ) * y⌋ := by
    apply Int.le_floor.mpr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)]
  have h₂ : ⌊(n : ℝ) * y⌋ ≤ (n : ℤ) ^ 2 := by
    have he : ((⌊(n : ℝ) * y⌋ : ℤ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [Int.floor_le ((n : ℝ) * y),
        mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast he
  simp only [clip, min_eq_left h₂, max_eq_right h₁]

lemma sample_bound (x : ℝ) (f : C(I, ℝ)) (hx : f 0 = x) (n k : ℕ)
    (hn : 0 < n) (hf : ‖f‖ ≤ n) (hk : k ≤ n) :
    dist (target x n (visit (sample n f) k)) (f (grid n k)) < 1 / (n : ℝ) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  cases k with
  | zero =>
    have he : grid n 0 = 0 := Subtype.ext (by simp [grid])
    rw [he, hx, visit, target, dist_self]
    positivity
  | succ k =>
    let y := f (grid n (k + 1))
    have hy : |y| ≤ n := by
      rw [← Real.norm_eq_abs]
      exact (f.norm_coe_le_norm _).trans hf
    rw [visit, dif_pos (show k < n by omega), target]
    change dist (((clip n ⌊(n : ℝ) * y⌋).val : ℝ) / n) y < 1 / (n : ℝ)
    rw [clip_exact n hy, dist_comm, Real.dist_eq, abs_lt]
    constructor
    · have h := (div_le_iff₀ hp).mpr
        (show ((⌊(n : ℝ) * y⌋ : ℤ) : ℝ) ≤ y * n by rw [mul_comm]; exact Int.floor_le _)
      linarith [one_div_pos.mpr hp]
    · rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hp]
      linarith [Int.lt_floor_add_one ((n : ℝ) * y)]

end

section

variable {n : ℕ} {p : Word n → ℝ}

lemma valid_rates (hp : ∀ w, 0 ≤ p w) (hs : ∑ w, p w = 1) : Valid n p := by
  constructor
  · intro i j h
    rw [generator, if_neg h, sub_zero, trans]
    apply mul_nonneg (Nat.cast_nonneg _)
    exact Finset.sum_nonneg (fun w _ => by split <;> simp [hp])
  · intro s
    have h : (∑ j, trans n p s j) = 1 := by
      simp only [trans]
      rw [Finset.sum_comm]
      simp [hs]
    simp only [generator, ← Finset.mul_sum, Finset.sum_sub_distrib, h]
    simp

lemma entry_rate (hn : 0 < n) (w : Word n) :
    generator n p none (some (w, ⟨0, hn⟩)) = (n : ℝ) * p w := by
  simp [generator, trans, step, visit, hn]

lemma later_rate (hs : ∑ w, p w = 1) (w : Word n) (i : Fin n) (j : State n) :
    generator n p (some (w, i)) j =
      (n : ℝ) * ((if step w (some (w, i)) = j then 1 else 0) -
        if some (w, i) = j then 1 else 0) := by
  have h : trans n p (some (w, i)) j =
      if step w (some (w, i)) = j then 1 else 0 := by
    by_cases he : step w (some (w, i)) = j
    · simp only [step] at he
      simp [trans, step, he, hs]
    · simp only [step] at he
      simp [trans, step, he]
  rw [generator, h]

lemma jump_succ (w : Word n) (k : ℕ) (hk : k < n) :
    visit w (k + 1) = step w (visit w k) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [visit, dif_pos hk, visit, dif_pos (show k < n by omega), step, dif_pos hk]

lemma absorbed (w : Word n) : step w (visit w n) = visit w n := by
  cases n with
  | zero => simp [visit, step]
  | succ n =>
    rw [visit, dif_pos (Nat.lt_succ_self _), step, dif_neg (by simp)]

end

section

lemma separate {A : Type*} (b : A → ℝ) (x e : ℝ) (he : 0 < e) (s : Finset A) :
    ∃ g : A → ℝ, Set.InjOn g ↑s ∧ ∀ i ∈ s, g i ≠ x ∧ dist (g i) (b i) < e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨b, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hne⟩ := ih
    obtain ⟨y, hy, ht⟩ := (Set.Ioo_infinite (show b i < b i + e by linarith)).exists_notMem_finset
      (insert x (s.image g))
    have hxy : y ≠ x := fun h => ht (Finset.mem_insert.mpr (Or.inl h))
    have hd : dist y (b i) < e := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hgy (j) (hj : j ∈ s) : y ≠ g j :=
      fun h => ht (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, h.symm⟩))
    refine ⟨fun j => if j = i then y else g j, ?_, ?_⟩
    · intro j hj k hk h
      by_cases hji : j = i <;> by_cases hki : k = i
      · exact hji.trans hki.symm
      · simp only [if_pos hji, if_neg hki] at h
        exact False.elim (hgy k ((Finset.mem_insert.mp hk).resolve_left hki) h)
      · simp only [if_neg hji, if_pos hki] at h
        exact False.elim (hgy j ((Finset.mem_insert.mp hj).resolve_left hji) h.symm)
      · simp only [if_neg hji, if_neg hki] at h
        exact hg ((Finset.mem_insert.mp hj).resolve_left hji)
          ((Finset.mem_insert.mp hk).resolve_left hki) h
    · intro j hj
      by_cases hji : j = i
      · subst j
        simpa using And.intro hxy hd
      · simp only [if_neg hji]
        exact hne j ((Finset.mem_insert.mp hj).resolve_left hji)

lemma labels (x : ℝ) (n : ℕ) :
    ∃ l : State n → ℝ, Function.Injective l ∧ l none = x ∧
      ∀ i, dist (l i) (target x n i) < 1 / ((n : ℝ) + 1) := by
  obtain ⟨g, hg, hb⟩ :=
    separate (fun j => target x n (some j)) x (1 / ((n : ℝ) + 1)) (by positivity) Finset.univ
  refine ⟨fun s => Option.elim s x g, ?_, rfl, ?_⟩
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact False.elim ((hb j (Finset.mem_univ _)).1 h.symm)
    · exact False.elim ((hb i (Finset.mem_univ _)).1 h)
    · exact congrArg some (hg (Finset.mem_univ i) (Finset.mem_univ j) h)
  · rintro (_ | i)
    · change dist x x < _
      rw [dist_self]
      positivity
    · exact (hb i (Finset.mem_univ i)).2

end

section

variable {x : ℝ} {l : (n : ℕ) → State n → ℝ}

lemma phase_iff {u : ℕ → ℝ} (hu : ∀ i, 0 < u i)
    (n k : ℕ) (hk : k ≤ n) (t : I) :
    k ≤ phase u n t ↔ elapsed u k ≤ n * (t : ℝ) := by
  have hs : StrictMono (elapsed u) := by
    apply strictMono_nat_of_lt_succ
    intro i
    rw [elapsed, elapsed, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hu i)
  exact ⟨fun h => (hs.monotone h).trans (phase_props u n t).2.1,
    fun h => Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), h⟩)⟩

/-- Input paths may themselves be numerical approximations. The
generator at level n then uses the law of that level's approximation. -/
lemma stable (hl : Labelling x l) (f : C(I, ℝ)) (Y : ℕ → C(I, ℝ))
    (hx : ∀ n, Y n 0 = x) (hy : Tendsto Y atTop (𝓝 f))
    {u : ℕ → ℝ} (hu : Tendsto (fun n : ℕ => elapsed u n / n) atTop (𝓝 1)) :
    TendstoUniformly (fun n => run n (l n) (sample n (Y n)) u) f atTop := by
  have hc := (CompactSpace.uniformContinuous_of_continuous f.continuous).comp_tendstoUniformly
    (clock_uniform hu)
  have hr : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop 1
  apply Metric.tendstoUniformly_iff.mpr
  intro e he
  have hd : 0 < e / 4 := by linarith
  have hb : ∀ᶠ n in atTop, ‖Y n‖ ≤ (n : ℝ) := by
    filter_upwards [hy.norm.eventually (gt_mem_nhds (show ‖f‖ < ‖f‖ + 1 by linarith)),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖f‖ + 1))] with n h₁ h₂
    exact h₁.le.trans h₂
  filter_upwards [Metric.tendstoUniformly_iff.mp hc (e / 4) hd,
    eventually_gt_atTop 0, hb, hr.eventually (gt_mem_nhds hd),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd),
    Metric.tendsto_nhds.mp hy (e / 4) hd] with n hn hp hf h₁ h₂ h₃
  intro t
  let k := phase u n t
  let i := visit (sample n (Y n)) k
  let s := grid n k
  have ha : dist (f t) (f s) < e / 4 := hn t
  have hc' : dist (f s) (Y n s) < e / 4 := by
    rw [dist_comm]
    exact (ContinuousMap.dist_apply_le_dist s).trans_lt h₃
  have hy' : dist (Y n s) (target x n i) < e / 4 := by
    rw [dist_comm]
    exact (sample_bound x (Y n) (hx n) n k hp hf (phase_props u n t).1).trans h₁
  have hd' : dist (target x n i) (l n i) < e / 4 := by
    rw [dist_comm]
    exact ((hl n).2.2 i).trans h₂
  apply lt_of_le_of_lt (dist_triangle4 (f t) (f s) (target x n i) (l n i))
  linarith [dist_triangle (f s) (Y n s) (target x n i)]

lemma from_approximations {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(I, ℝ)) (Y : ℕ → Ω → C(I, ℝ)) (hl : Labelling x l)
    (h : ∀ᵐ ω ∂μ, (∀ n, Y n ω 0 = x) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    ∀ᵐ z ∂μ.prod clocks, TendstoUniformly
      (fun n => run n (l n) (sample n (Y n z.1)) z.2) (X z.1) atTop := by
  have hX : ∀ᵐ z ∂μ.prod clocks, (∀ n, Y n z.1 0 = x) ∧
      Tendsto (fun n => Y n z.1) atTop (𝓝 (X z.1)) :=
    Measure.quasiMeasurePreserving_fst.ae h
  have hU : ∀ᵐ z ∂μ.prod clocks, (∀ i, 0 < z.2 i) ∧
      Tendsto (fun n : ℕ => elapsed z.2 n / n) atTop (𝓝 1) :=
    Measure.quasiMeasurePreserving_snd.ae clock_law.2
  filter_upwards [hX, hU] with z hz hu
  exact stable hl (X z.1) (fun n => Y n z.1) hz.1 hz.2 hu.2

end

section

variable {x : ℝ} {l : (n : ℕ) → State n → ℝ}

lemma clock_start {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (n : ℕ) : phase u n 0 = 0 := by
  have hs : StrictMono (elapsed u) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [elapsed, elapsed, Finset.sum_range_succ]
    exact lt_add_of_pos_right _ (hu k)
  have h := (phase_props u n 0).2.1
  have he : elapsed u (phase u n 0) ≤ elapsed u 0 := by simpa [elapsed] using h
  exact Nat.eq_zero_of_le_zero (hs.le_iff_le.mp he)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(I, ℝ))

lemma couple (hl : Labelling x l) (hx : ∀ᵐ ω ∂μ, X ω 0 = x) :
    ∀ᵐ z ∂μ.prod clocks,
      (∀ i, 0 < z.2 i) ∧
      (∀ n, run n (l n) (sample n (X z.1)) z.2 0 = x) ∧
      TendstoUniformly (fun n => run n (l n) (sample n (X z.1)) z.2) (X z.1) atTop := by
  have hX : ∀ᵐ z ∂μ.prod clocks, X z.1 0 = x := Measure.quasiMeasurePreserving_fst.ae hx
  have hU : ∀ᵐ z ∂μ.prod clocks, (∀ i, 0 < z.2 i) ∧
      Tendsto (fun n : ℕ => elapsed z.2 n / n) atTop (𝓝 1) :=
    Measure.quasiMeasurePreserving_snd.ae clock_law.2
  filter_upwards [hX, hU] with z hz hu
  refine ⟨hu.1, ?_,
    stable hl (X z.1) (fun _ => X z.1) (fun _ => hz) tendsto_const_nhds hu.2⟩
  intro n
  rw [run, clock_start hu.1, visit, (hl n).2.1]

lemma joint (n : ℕ) (w : Word n) (s : Finset ℕ) (B : ℕ → Set ℝ)
    (hb : ∀ i ∈ s, MeasurableSet (B i)) :
    (μ.prod clocks) ({ω | sample n (X ω) = w} ×ˢ (↑s : Set ℕ).pi B) =
      μ {ω | sample n (X ω) = w} * ∏ i ∈ s, expMeasure 1 (B i) := by
  let _ : IsProbabilityMeasure clocks := clock_law.1
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [Measure.prod_prod]
  exact congrArg (μ {ω | sample n (X ω) = w} * ·)
    (Measure.infinitePi_pi (fun _ : ℕ => expMeasure 1) hb)

end

lemma chain_law {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → C(I, ℝ)) (hm : ∀ t, Measurable (fun ω => X ω t)) (n : ℕ) :
    ChainLaw μ X n := by
  have hp (w : Word n) : 0 ≤ weight μ X n w := measureReal_nonneg
  have hs := weight_sum μ X hm n
  exact ⟨sample_meas X hm n, hs, hp, valid_rates hp hs, fun hn w => entry_rate hn w,
    later_rate hs, jump_succ, absorbed, joint μ X n⟩

end OMA.S_mo_262960
end

open OMA.S_mo_262960 in
theorem OMA.solution : type_of% @OMA.S_mo_262960.main := by
  refine ⟨clock_law.1, fun _ hu => phase_iff hu, ?_⟩
  intro x
  let l := fun n => Classical.choose (labels x n)
  have hl : Labelling x l := fun n => Classical.choose_spec (labels x n)
  refine ⟨l, hl, ?_⟩
  intro Ω m μ hμ X hm hx
  refine ⟨chain_law μ X hm, couple μ X hl hx, ?_⟩
  intro Y hY hy
  exact ⟨fun n => chain_law μ (Y n) (hY n) n, from_approximations μ X Y hl hy⟩
