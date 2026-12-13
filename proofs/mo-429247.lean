import OMAStatements.S_mo_429247

/-!
# Finite projection searches, transverse slices and a query lower bound

Compactness supplies a gap away from the nearest-point set. For the
local method intersect the nested brackets with the zero set. To obtain
the query bound follow the branch receiving constant local information,
then average the counting bound over the random seed.
-/

open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_429247

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity

lemma tol_lim : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma mesh_lim : Tendsto (fun k => tol k ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow (show 2 ≠ 0 by norm_num)] using tol_lim.pow 2

omit [NormedSpace ℝ E] in
lemma nets [ProperSpace E] : ∃ G : ℕ → Finset E, Covers G := by
  classical
  have aux (k : ℕ) : ∃ s : Finset E, ∀ z : E, ‖z‖ ≤ k → ∃ y ∈ s, dist y z < tol k ^ 2 := by
    obtain ⟨s, _, hs, hc⟩ :=
      (isCompact_closedBall (0 : E) k).finite_cover_balls (pow_pos (tol_pos k) 2)
    refine ⟨hs.toFinset, fun z hz => ?_⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hc (show z ∈ closedBall (0 : E) k by simpa using hz))
    obtain ⟨hy', he⟩ := mem_iUnion.mp hy
    exact ⟨y, hs.mem_toFinset.mpr hy', by rwa [dist_comm, ← mem_ball]⟩
  choose G h using aux
  exact ⟨G, h⟩

lemma feasible {f : E → ℝ} (hf : Differentiable ℝ f) {G : ℕ → Finset E} (hg : Covers G)
    {z : E} (hz : f z = 0) :
    ∀ᶠ k in atTop, ∃ y ∈ candidates f (G k) k, dist y z < tol k ^ 2 := by
  obtain ⟨C, hc, hC⟩ := (hf z).hasFDerivAt.isBigO_sub.exists_pos
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp hC.bound
  have hsmall : Tendsto (fun k => C * tol k) atTop (𝓝 0) := by
    simpa using tol_lim.const_mul C
  filter_upwards [mesh_lim.eventually (gt_mem_nhds hd),
    hsmall.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop ‖z‖)] with k hk ht hk'
  obtain ⟨y, hy, hr⟩ := hg k z hk'
  have hb : ‖f y - f z‖ ≤ C * ‖y - z‖ := he (mem_ball.mpr (hr.trans hk))
  rw [hz, sub_zero, Real.norm_eq_abs, ← dist_eq_norm] at hb
  refine ⟨y, Finset.mem_filter.mpr ⟨hy, hb.trans ?_⟩, hr⟩
  calc
    C * dist y z ≤ C * tol k ^ 2 := by gcongr
    _ = C * tol k * tol k := by ring
    _ ≤ tol k := mul_le_of_le_one_left (tol_pos _).le (le_of_lt ht)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {x z : E}

omit [NormedSpace ℝ E] in
lemma gap (hf : Continuous f) (hz : Closest f x z) {e : ℝ} (he : 0 < e) :
    ∃ a : ℝ, 0 < a ∧ ∀ y : E, |f y| < a → dist x y < dist x z + a →
      ∃ w, Closest f x w ∧ dist y w < e := by
  classical
  let D := closedBall x (dist x z + 1) ∩
    ⋂ w : E, ⋂ (_ : Closest f x w), {y : E | e ≤ dist y w}
  have hd : IsCompact D := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  let v (y : E) := max |f y| (dist x y - dist x z)
  have hp (y : E) (hy : y ∈ D) : 0 < v y := by
    by_contra! h
    have h0 : f y = 0 := abs_nonpos_iff.mp (le_max_left _ _ |>.trans h)
    have h1 : dist x y ≤ dist x z := sub_nonpos.mp (le_max_right _ _ |>.trans h)
    have hm : Closest f x y := ⟨h0, fun w hw => h1.trans (hz.2 w hw)⟩
    have h2 : e ≤ dist y y := mem_iInter.mp (mem_iInter.mp hy.2 y) hm
    exact he.not_ge (by simpa using h2)
  have hg : ∃ a : ℝ, 0 < a ∧ ∀ y ∈ D, a ≤ v y := by
    by_cases hn : D.Nonempty
    · obtain ⟨p, hp', hr⟩ := hd.exists_isMinOn hn
        (show Continuous v by unfold v; fun_prop).continuousOn
      exact ⟨v p, hp p hp', fun y hy => hr hy⟩
    · exact ⟨1, one_pos, fun y hy => (hn ⟨y, hy⟩).elim⟩
  obtain ⟨a, ha, hbound⟩ := hg
  refine ⟨min a 1, lt_min ha one_pos, ?_⟩
  intro y hy hy'
  by_contra! hbad
  have hr := lt_min_iff.mp (show dist x y - dist x z < min a 1 by linarith)
  have hm : y ∈ D := by
    refine ⟨?_, mem_iInter.mpr fun w => mem_iInter.mpr fun hw => hbad w hw⟩
    rw [mem_closedBall, dist_comm]
    linarith [hr.2]
  exact (hbound y hm).not_gt (max_lt (lt_min_iff.mp hy).1 hr.1)

lemma projections (hf : Differentiable ℝ f) (h0 : {z | f z = 0}.Nonempty)
    (hc : IsCompact {z | f z = 0}) (x : E) {G : ℕ → Finset E} (hg : Covers G)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ k in atTop, (∃ y, Pick f x (G k) k y) ∧
      ∀ y, Pick f x (G k) k y → ∃ w, Closest f x w ∧ dist y w < e := by
  obtain ⟨z, hz, hz'⟩ := hc.exists_isMinOn h0 (show Continuous (dist x) from continuous_const.dist continuous_id).continuousOn
  obtain ⟨a, ha, hgap⟩ := gap hf.continuous (show Closest f x z from
    ⟨hz, fun w hw => hz' hw⟩) he
  filter_upwards [feasible hf hg (show f z = 0 from hz),
    tol_lim.eventually (gt_mem_nhds ha), mesh_lim.eventually (gt_mem_nhds ha)]
    with k hkey hk hk'
  obtain ⟨p, hp, hpz⟩ := hkey
  refine ⟨Finset.exists_min_image _ (dist x) ⟨p, hp⟩, ?_⟩
  intro y hy
  apply hgap y ((Finset.mem_filter.mp hy.1).2.trans_lt hk)
  refine (hy.2 p hp).trans_lt ?_
  rw [dist_comm p z] at hpz
  exact (dist_triangle x z p).trans_lt (by linarith)

end

section

variable {g : ℝ → ℝ} {a b : ℝ}

lemma invariant (hab : a < b) (ha : g a ≤ 0) (hb : 0 ≤ g b) (k : ℕ) :
    let l := (bracket g a b k).1
    let r := (bracket g a b k).2
    l < r ∧ g l ≤ 0 ∧ 0 ≤ g r ∧ r - l = (b - a) / 2 ^ k := by
  induction k with
  | zero => exact ⟨hab, ha, hb, by simp [bracket]⟩
  | succ k ih =>
    obtain ⟨h, hl, hr, hd⟩ := ih
    simp only [bracket, pow_succ]
    split <;> simp only
    · exact ⟨by linarith, by assumption, hr, by rw [← div_div, ← hd]; ring⟩
    · exact ⟨by linarith, hl, by linarith, by rw [← div_div, ← hd]; ring⟩

lemma bisection (hg : Continuous g) (hab : a < b) (ha : g a ≤ 0) (hb : 0 ≤ g b) :
    ∃ s, g s = 0 ∧ ∀ k, s ∈ Icc (bracket g a b k).1 (bracket g a b k).2 := by
  let S (k : ℕ) := Icc (bracket g a b k).1 (bracket g a b k).2 ∩ {s | g s = 0}
  have hn (k : ℕ) : (S k).Nonempty := by
    obtain ⟨h, hl, hr, _⟩ := invariant hab ha hb k
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc h.le hg.continuousOn (mem_Icc.mpr ⟨hl, hr⟩)
    exact ⟨t, ht, he⟩
  have hs (k : ℕ) : S (k + 1) ⊆ S k := by
    have h := (invariant hab ha hb k).1
    refine inter_subset_inter ?_ (Subset.refl _)
    simp only [bracket]
    split <;> simp only <;> exact Icc_subset_Icc (by linarith) (by linarith)
  have hc : IsClosed {s | g s = 0} := isClosed_eq hg continuous_const
  obtain ⟨s, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    hs hn (isCompact_Icc.inter_right hc) (fun k => isClosed_Icc.inter hc)
  exact ⟨s, (mem_iInter.mp h 0).2, fun k => (mem_iInter.mp h k).1⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : E → ℝ} {p v : E}

lemma transverse (hf : Differentiable ℝ f) (hp : f p = 0) (hv : 0 < fderiv ℝ f p v) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧
      ∀ᶠ y in 𝓝 p, sliceFun f v y a < 0 ∧ 0 < sliceFun f v y b := by
  have hv' : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p)
  have hs : HasDerivAt (sliceFun f v p) (fderiv ℝ f p v) 0 :=
    (hf p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv' (by simp)
  have hz : sliceFun f v p 0 = 0 := by simp [sliceFun, hp]
  have hu : ∀ᶠ a : ℝ in 𝓝[<] 0, a < 0 := self_mem_nhdsWithin
  have hw : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b := self_mem_nhdsWithin
  obtain ⟨a, hal, ha⟩ := (hu.and
    (hs.tendsto_slope_zero_left.eventually (lt_mem_nhds hv))).exists
  obtain ⟨b, hbr, hb⟩ := (hw.and
    (hs.tendsto_slope_zero_right.eventually (lt_mem_nhds hv))).exists
  have hla : a < 0 := hal
  have hrb : 0 < b := hbr
  change 0 < a⁻¹ • (sliceFun f v p (0 + a) - sliceFun f v p 0) at ha
  change 0 < b⁻¹ • (sliceFun f v p (0 + b) - sliceFun f v p 0) at hb
  rw [zero_add, hz, sub_zero, smul_eq_mul, inv_mul_eq_div] at ha hb
  have h1 : sliceFun f v p a < 0 := by simpa using (lt_div_iff_of_neg hla).mp ha
  have h2 : 0 < sliceFun f v p b := by simpa using (lt_div_iff₀ hrb).mp hb
  have hc (s : ℝ) : Continuous (fun y => sliceFun f v y s) :=
    hf.continuous.comp (continuous_id.add continuous_const)
  exact ⟨a, b, hla, hrb, ((hc a).continuousAt.eventually (gt_mem_nhds h1)).and
    ((hc b).continuousAt.eventually (lt_mem_nhds h2))⟩

lemma slice_samples (hf : Differentiable ℝ f) (hp : f p = 0)
    (hv : 0 < fderiv ℝ f p v) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∀ᶠ y in 𝓝 p,
      ∃ s ∈ Icc a b, f (y + s • v) = 0 ∧
        ∀ k, dist (localPoint f v y a b k) (y + s • v) ≤
          ((b - a) / 2 ^ (k+1)) * ‖v‖ := by
  obtain ⟨a, b, ha, hb, h⟩ := transverse hf hp hv
  refine ⟨a, b, ha, hb, ?_⟩
  filter_upwards [h] with y hy
  have hg : Continuous (sliceFun f v y) := hf.continuous.comp
    (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨s, hs, hh⟩ := bisection hg (ha.trans hb) hy.1.le hy.2.le
  refine ⟨s, hh 0, hs, fun k => ?_⟩
  have hd := (invariant (ha.trans hb) hy.1.le hy.2.le k).2.2.2
  obtain ⟨h₁, h₂⟩ := hh k
  simp only [localPoint, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pow_succ, ← div_div, ← hd]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma hidden_smooth (c : E) : ContDiff ℝ ∞ (hidden c) := by
  have ht : ContDiff ℝ ∞ (fun x : E => ‖x - c‖ ^ 2 - 1) :=
    (ContDiff.norm_sq (𝕜 := ℝ) (contDiff_id.sub contDiff_const)).sub contDiff_const
  exact ht.add ((contDiff_const.sub ht).mul
    (Real.smoothTransition.contDiff.comp (ht.sub contDiff_const)))

omit [InnerProductSpace ℝ E] in
lemma zero_sphere (c : E) : {x | hidden c x = 0} = sphere c 1 := by
  ext x
  rw [mem_ofPred, mem_sphere, dist_eq_norm]
  let t := ‖x - c‖ ^ 2 - 1
  by_cases h : t ≤ 1
  · have hu : hidden c x = t := by
      change t + (1 - t) * Real.smoothTransition (t - 1) = t
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
    rw [hu]
    unfold t
    constructor
    · intro hk
      nlinarith [norm_nonneg (x - c)]
    · intro hk
      rw [hk]
      norm_num
  · have ht : 1 ≤ hidden c x := by
      change 1 ≤ t + (1 - t) * Real.smoothTransition (t - 1)
      nlinarith [Real.smoothTransition.le_one (t - 1)]
    constructor
    · intro h0
      linarith
    · intro h0
      unfold t at h
      rw [h0] at h
      norm_num at h

omit [InnerProductSpace ℝ E] in
lemma away (c x : E) (h : 2 < dist x c) :
    (hidden c : Filter.Germ (𝓝 x) ℝ) = ((fun _ : E => (1 : ℝ)) : Filter.Germ (𝓝 x) ℝ) := by
  apply Filter.Germ.coe_eq.mpr
  have ht : Continuous (fun y : E => dist y c) := continuous_id.dist continuous_const
  filter_upwards [ht.continuousAt.eventually (lt_mem_nhds h)] with y hy
  change 2 < dist y c at hy
  rw [dist_eq_norm] at hy
  simp only [hidden, Real.smoothTransition.one_of_one_le
    (show 1 ≤ ‖y - c‖ ^ 2 - 1 - 1 by nlinarith)]
  ring

end

section

variable {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {c : Fin N → E}

lemma at_most_one (h : ∀ i j, i ≠ j → 4 < dist (c i) (c j)) (x : E) :
    (Finset.univ.filter (fun i => dist x (c i) ≤ 2)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  by_contra hne
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rw [dist_comm] at hi'
  linarith [h i j hne, dist_triangle (c i) x (c j)]

lemma hit_count (h : ∀ i j, i ≠ j → 4 < dist (c i) (c j)) (q : ℕ) (A : Strategy E q) :
    (Finset.univ.filter fun i => dist (play (hidden (c i)) q A) (c i) ≤ 2).card ≤ q + 1 := by
  induction q with
  | zero => exact at_most_one h A
  | succ q ih =>
    let B : Strategy E q := A.2 ((fun _ : E => (1 : ℝ)) : Filter.Germ (𝓝 A.1) ℝ)
    let U := Finset.univ.filter fun i => dist A.1 (c i) ≤ 2
    let V := Finset.univ.filter fun i => dist (play (hidden (c i)) q B) (c i) ≤ 2
    have hu : U.card ≤ 1 := at_most_one h A.1
    have hv : V.card ≤ q + 1 := ih B
    refine le_trans (Finset.card_le_card (t := U ∪ V) ?_) ?_
    · intro i hi
      by_cases hx : dist A.1 (c i) ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      · have hs := (Finset.mem_filter.mp hi).2
        rw [play, away (c i) A.1 (lt_of_not_ge hx)] at hs
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    · exact (Finset.card_union_le _ _).trans (by omega)

end

section

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E]
    {N : ℕ} {c : Fin N → E} {S : Type*} [MeasurableSpace S]

lemma random_bound (hn : 0 < N) (h : ∀ i j, i ≠ j → 4 < dist (c i) (c j))
    (P : Measure S) [IsProbabilityMeasure P] {q : ℕ} (A : S → Strategy E q)
    (hm : ∀ i, MeasurableSet (succeeds A (c i))) :
    ∃ i, P.real (succeeds A (c i)) ≤ ((q : ℝ) + 1) / N := by
  classical
  let U := fun i => succeeds A (c i)
  let g := fun i => (U i).indicator (fun _ : S => (1 : ℝ))
  have hg (i : Fin N) : Integrable (g i) P := (integrable_const _).indicator (hm i)
  have hs (s : S) : ∑ i, g i s ≤ (q : ℝ) + 1 := by
    let T := Finset.univ.filter (fun i => s ∈ U i)
    have ht : T ⊆ Finset.univ.filter (fun i => dist (play (hidden (c i)) q (A s)) (c i) ≤ 2) := by
      intro i hi
      obtain ⟨z, hz, hr⟩ := (Finset.mem_filter.mp hi).2
      have hd : dist z (c i) = 1 := mem_sphere.mp
        ((zero_sphere (c i)) ▸ (show z ∈ {x | hidden (c i) x = 0} from hz) :
          z ∈ sphere (c i) 1)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (dist_triangle _ z _).trans (by linarith)
    have hn' := (Finset.card_le_card ht).trans (hit_count h q (A s))
    calc
      _ = ∑ _i ∈ T, (1 : ℝ) := by
        unfold g T
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : s ∈ U i <;> simp [hi]
      _ ≤ _ := by simpa using (show (T.card : ℝ) ≤ (q : ℝ) + 1 by exact_mod_cast hn')
  have hu : ∑ i, P.real (U i) ≤ (q : ℝ) + 1 := by
    have hh := integral_mono (integrable_finsetSum Finset.univ fun i _ => hg i)
      (integrable_const _) hs
    rw [integral_finsetSum _ (fun i _ => hg i)] at hh
    have he (i : Fin N) : (∫ s, g i s ∂P) = P.real (U i) := by
      unfold g
      rw [integral_indicator (hm i)]
      simp [U]
    simpa only [he, integral_const, probReal_univ, one_smul] using hh
  by_contra! hu'
  let : Nonempty (Fin N) := ⟨⟨0, hn⟩⟩
  have hc : (∑ _i : Fin N, ((q : ℝ) + 1) / N) < ∑ i, P.real (U i) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hu' i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (N : ℝ) ≠ 0 by positivity)] at hc
  exact hu.not_gt hc

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma radial {c x : E} (hx : hidden c x = 0) :
    fderiv ℝ (hidden c) x (x - c) = 2 := by
  have hn : ‖x - c‖ = 1 := by
    rw [← dist_eq_norm, ← mem_sphere, ← zero_sphere]
    exact hx
  let p := fun s : ℝ => x + s • (x - c)
  have hp : HasDerivAt p (x - c) 0 := by
    simpa [p] using (((hasDerivAt_id' (0 : ℝ)).smul_const (x - c)).const_add x)
  have hd := ((hidden_smooth c).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hp (by simp [p])
  have he : hidden c ∘ p =ᶠ[𝓝 0] fun s : ℝ => (1 + s)^2 - 1 := by
    have hc : Continuous (fun s : ℝ => (1 + s)^2 - 1) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show (1 + (0 : ℝ))^2 - 1 < 1 by
      norm_num))] with s hs
    change (1 + s)^2 - 1 < 1 at hs
    have hr : p s - c = (1 + s) • (x - c) := by
      rw [add_smul, one_smul]
      dsimp [p]
      abel
    simp only [Function.comp_apply, hidden, hr, norm_smul, hn, Real.norm_eq_abs, mul_one,
      sq_abs, Real.smoothTransition.zero_of_nonpos (show (1 + s)^2 - 1 - 1 ≤ 0 by linarith),
      mul_zero, add_zero]
  have hq : HasDerivAt (fun s : ℝ => (1 + s)^2 - 1) 2 0 := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).sub_const 1)
  exact hd.unique (hq.congr_of_eventuallyEq he)

lemma separated (N : ℕ) (v : E) (hv : ‖v‖ = 1) :
    ∃ c : Fin N → E, ∀ i j, i ≠ j → 4 < dist (c i) (c j) := by
  let c := fun i : Fin N => (5 * (i.val : ℝ)) • v
  have hlt (i j : Fin N) (hij : i < j) : 4 < dist (c i) (c j) := by
    have hi : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    dsimp [c]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact (lt_of_lt_of_le (by linarith) (neg_le_abs _))
  refine ⟨c, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt i j h
  · rw [dist_comm]
    exact hlt j i h

end

end OMA.S_mo_429247
end

open OMA.S_mo_429247 in
theorem OMA.solution : type_of% @OMA.S_mo_429247.main := by
  intro n
  refine ⟨nets, ?_, ?_⟩
  · intro f hf h0 hc
    have hd := hf.differentiable (by simp)
    exact ⟨fun x _ hg _ he => projections hd h0 hc x hg he,
      fun _ _ hp hv => slice_samples hd hp hv⟩
  · intro hn N hN
    let v : Ambient n := EuclideanSpace.single ⟨0, hn⟩ 1
    have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.norm_single]
    obtain ⟨c, h⟩ := separated N v hv
    exact ⟨c, h, fun i => ⟨hidden_smooth _, zero_sphere _, fun x hx => radial hx⟩,
      fun _ _ _ P _ A hm => random_bound hN h P A hm⟩
