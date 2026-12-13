import OMAStatements.S_mo_415502
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A rational counterexample and recovery of the tail parameters

Source https://mathoverflow.net/questions/415502 by Victor Ramos.
Proof by @kimihiro64.

Integrate t exp(-t) on the positive ray and change its natural-number
values to zero. To identify parameters when a tail exists, pair the
transform with inverse Schwartz tests, deduce almost-everywhere equality
and use that no null set can contain a whole ray. Take logarithms of the
norm only after proving eventual nonvanishing.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped FourierTransform
noncomputable section
namespace OMA.S_mo_415502

section
variable {f : ℝ → ℂ} {a v : ℝ} {C : ℂ}

lemma rescale_eq (f : ℝ → ℂ) : rescale (transform f) = 𝓕 f := by
  funext u
  rw [Real.fourier_eq', rescale, transform]
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_comm, Real.inner_apply, smul_eq_mul, mul_comm (f t)]
  ring_nf

lemma Tail.limit (h : Tail f a v C) :
    Tendsto (scaled f a v) atTop (𝓝 C) := by
  obtain ⟨m, hm, he⟩ := h.2
  simpa only [sub_add_cancel, zero_add] using
    (he.trans_tendsto (tendsto_rpow_neg_atTop hm)).add_const C

lemma Tail.recover (h : Tail f a v C) : Recovers f a v C := by
  let L := fun t => Real.log ‖scaled f a v t‖
  have hl : Tendsto L atTop (𝓝 (Real.log ‖C‖)) := h.limit.norm.log (norm_ne_zero_iff.mpr h.1)
  have he : ∀ᶠ t in atTop, L t = Real.log ‖f t‖ + a * t + v * Real.log t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h.limit.eventually_ne h.1] with t ht hn
    have hn' : f t ≠ 0 := by
      intro hz
      exact hn (by simp [scaled, hz])
    have hu := Real.exp_pos (a * t)
    have hv := Real.rpow_pos_of_pos ht v
    dsimp only [L, scaled]
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hu.le, Complex.norm_of_nonneg hv.le,
      Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hn') hu.ne') hv.ne',
      Real.log_mul (norm_ne_zero_iff.mpr hn') hu.ne', Real.log_exp, Real.log_rpow ht]
  refine ⟨?_, ?_, h.limit⟩
  · have hr : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hb : Tendsto (fun t => a + v * (Real.log t / t) - L t / t) atTop (𝓝 a) := by
      simpa using ((tendsto_const_nhds (x := a)).add (hr.const_mul v)).sub
        (hl.div_atTop tendsto_id)
    apply hb.congr'
    filter_upwards [he, eventually_gt_atTop (0 : ℝ)] with t heq ht
    rw [heq, rate]
    field_simp
    ring
  · have hb : Tendsto (fun t => v - L t / Real.log t) atTop (𝓝 v) := by
      simpa using (tendsto_const_nhds (x := v)).sub (hl.div_atTop Real.tendsto_log_atTop)
    apply hb.congr'
    filter_upwards [he, eventually_gt_atTop (1 : ℝ)] with t heq ht
    have hp := Real.log_pos ht
    rw [heq, power]
    field_simp
    ring
end

section
open scoped SchwartzMap

variable {f g : ℝ → ℂ}

lemma pairing (hf : Integrable f) (u : 𝓢(ℝ, ℂ)) :
    (∫ w : ℝ, 𝓕 f w * (𝓕⁻ u) w) = ∫ t : ℝ, f t * u t := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (L := innerₗ ℝ) (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
    (continuous_fst.inner continuous_snd) hf ((𝓕⁻ u).integrable (μ := volume))
  have hsym : (innerₗ ℝ).flip = innerₗ ℝ := by
    exact LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm x y
  rw [hsym] at h
  change (∫ w : ℝ, 𝓕 f w * (𝓕⁻ u) w) =
    ∫ t : ℝ, f t * (𝓕 (fun s : ℝ => (𝓕⁻ u) s)) t at h
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at h
  exact h

lemma determine (hf : Integrable f) (hg : Integrable g)
    (he : transform f = transform g) : f =ᵐ[volume] g := by
  have hF : 𝓕 f = 𝓕 g := by rw [← rescale_eq, ← rescale_eq, he]
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable hg.locallyIntegrable
  intro u hu hcu
  let v : 𝓢(ℝ, ℂ) := (hcu.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hu)
  have hv (t : ℝ) : v t = (u t : ℂ) := rfl
  have hp : (∫ t : ℝ, f t * v t) = ∫ t : ℝ, g t * v t := by
    rw [← pairing hf v, ← pairing hg v, hF]
  simpa only [Complex.real_smul, hv, mul_comm (f _), mul_comm (g _)] using hp

lemma ae_top : ((atTop : Filter ℝ) ⊓ ae volume).NeBot := by
  apply Filter.inf_neBot_iff.mpr
  intro A hA B hB
  obtain ⟨t, ht⟩ := mem_atTop_sets.mp hA
  have hn : volume Bᶜ = 0 := hB
  by_contra h
  have hs : Ioi t ⊆ Bᶜ := by
    intro x hx hB'
    exact h ⟨x, ht x (mem_Ioi.mp hx).le, hB'⟩
  exact (volume.measure_Ioi_pos t).ne' (measure_mono_null hs hn)
end

section
variable {z : ℂ}

lemma exp_integrable (hz : z.re = -1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (z * t)) (Ioi 0) := by
  have hi := integrableOn_exp_mul_Ioi (show (-1 / 2 : ℝ) < 0 by norm_num) 0
  apply (hi.integrable.const_mul 2).mono'
  · exact (by fun_prop : Continuous (fun t : ℝ => (t : ℂ) *
      Complex.exp (z * t))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_of_nonneg (le_of_lt (mem_Ioi.mp ht)), Complex.norm_exp,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hz, neg_one_mul]
  calc
    _ ≤ 2 * Real.exp (t / 2) * Real.exp (-t) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t / 2)])
        (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma exp_integral (hz : z.re = -1) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) * Complex.exp (z * t)) = 1 / z ^ 2 := by
  have hn : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    norm_num at hz
  have hneg : z.re < 0 := by rw [hz]; norm_num
  have hi := integrableOn_exp_mul_complex_Ioi hneg 0
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.exp (z * s))
      (Complex.exp (z * t) + (t : ℂ) * Complex.exp (z * t) * z) t := by
    have ht : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    simpa only [one_mul, mul_one, mul_assoc] using! ht.mul (ht.const_mul z).cexp
  have hl : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (z * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [abs_of_nonneg ht, Complex.norm_exp, hz]
  have hs := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ => hd t) (hi.integrable.add ((exp_integrable hz).integrable.mul_const z)) hl
  rw [integral_add hi.integrable ((exp_integrable hz).integrable.mul_const z),
    integral_exp_mul_complex_Ioi hneg, integral_mul_const] at hs
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, zero_mul, sub_zero] at hs
  apply mul_right_cancel₀ hn
  rw [eq_sub_of_add_eq' hs]
  field_simp
  ring

def exampleTail (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator (fun s : ℝ => (s : ℂ) * Complex.exp (-s)) t

lemma example_integrable : Integrable exampleTail := by
  have h := exp_integrable (z := -1) (by simp)
  simpa only [neg_one_mul] using! h.integrable_indicator measurableSet_Ioi

lemma example_transform (w : ℝ) :
    transform exampleTail w = 1 / (1 - (w : ℂ) * Complex.I) ^ 2 := by
  let z : ℂ := -1 + w * Complex.I
  have hz : z.re = -1 := by simp [z]
  have he : (fun t : ℝ => exampleTail t * Complex.exp (↑(w * t) * Complex.I)) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ => (t : ℂ) * Complex.exp (z * t)) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [exampleTail, indicator_of_mem ht, indicator_of_mem ht, mul_assoc,
        ← Complex.exp_add, Complex.ofReal_mul]
      congr 2
      unfold z
      ring
    · rw [exampleTail, indicator_of_notMem ht, indicator_of_notMem ht, zero_mul]
  rw [transform, he, integral_indicator measurableSet_Ioi, exp_integral hz]
  unfold z
  ring_nf
end

section
variable {f g : ℝ → ℂ} {a v : ℝ} {C : ℂ}

lemma read_any (hf : Integrable f) (hg : Integrable g)
    (he : transform f = transform g) (h : Tail f a v C) : Reads g a v C := by
  let l := (atTop : Filter ℝ) ⊓ ae volume
  have hl : l ≤ atTop := inf_le_left
  have hfg : f =ᶠ[l] g := (determine hf hg he).filter_mono inf_le_right
  refine ⟨(h.recover.1.mono_left hl).congr' ?_,
    (h.recover.2.1.mono_left hl).congr' ?_, (h.limit.mono_left hl).congr' ?_⟩
  · filter_upwards [hfg] with t ht
    rw [rate, rate, ht]
  · filter_upwards [hfg] with t ht
    rw [power, power, ht]
  · filter_upwards [hfg] with t ht
    rw [scaled, scaled, ht]

lemma spike_cont : Continuous exampleTail := by
  have h : exampleTail = fun t : ℝ =>
      ((max t 0 : ℝ) : ℂ) * Complex.exp (-(t : ℂ)) := by
    funext t
    by_cases ht : 0 < t
    · rw [exampleTail, indicator_of_mem (mem_Ioi.mpr ht), max_eq_left ht.le]
    · rw [exampleTail, indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht),
        max_eq_right (le_of_not_gt ht), Complex.ofReal_zero, zero_mul]
  rw [h]
  fun_prop
end

section
variable {f g : ℝ → ℂ} {a b v w : ℝ} {C D : ℂ}

lemma unique_params (hf : Integrable f) (hg : Integrable g) (he : transform f = transform g)
    (h : Tail f a v C) (k : Tail g b w D) : a = b ∧ v = w ∧ C = D := by
  let l := (atTop : Filter ℝ) ⊓ ae volume
  have : l.NeBot := ae_top
  have hl : l ≤ atTop := inf_le_left
  have hfg : f =ᶠ[l] g := (determine hf hg he).filter_mono inf_le_right
  have hab : a = b := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (h.recover.1.mono_left hl) (k.recover.1.mono_left hl)
    filter_upwards [hfg] with t ht
    rw [rate, rate, ht]
  subst b
  have hvw : v = w := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (h.recover.2.1.mono_left hl) (k.recover.2.1.mono_left hl)
    filter_upwards [hfg] with t ht
    rw [power, power, ht]
  subst w
  refine ⟨rfl, rfl, ?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq (h.limit.mono_left hl) (k.limit.mono_left hl)
  filter_upwards [hfg] with t ht
  rw [scaled, scaled, ht]

lemma invert (hf : Integrable f) (hc : Continuous f)
    (hi : Integrable (rescale (transform f))) :
    (Tail f a v C ↔ Tail (𝓕⁻ (rescale (transform f))) a v C) ∧
      (Tail f a v C → Recovers (𝓕⁻ (rescale (transform f))) a v C) := by
  rw [rescale_eq] at hi ⊢
  rw [hc.fourierInv_fourier_eq hf hi]
  exact ⟨Iff.rfl, Tail.recover⟩

lemma example_good : Tail exampleTail 1 (-1) 1 := by
  refine ⟨one_ne_zero, 1, zero_lt_one, ?_⟩
  apply (Asymptotics.isBigO_zero (fun t : ℝ => t ^ (-(1 : ℝ))) atTop).congr' _ (EventuallyEq.refl _ _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [scaled, exampleTail, indicator_of_mem (mem_Ioi.mpr ht), one_mul,
    Complex.ofReal_exp, Real.rpow_neg ht.le, Real.rpow_one, Complex.ofReal_inv,
    mul_assoc (t : ℂ) (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one, mul_inv_cancel₀ (by exact_mod_cast ht.ne'), sub_self]

lemma obstruction :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Integrable f ∧ Integrable g ∧ transform f = transform g ∧
      (∀ u : ℝ, transform f u = 1 / (1 - (u : ℂ) * Complex.I) ^ 2) ∧
      Tail f 1 (-1) 1 ∧ ¬ ∃ b w D, Tail g b w D := by
  let S := Set.range (fun n : ℕ => (n : ℝ))
  let u := Sᶜ.indicator exampleTail
  have hn : volume S = 0 := (Set.countable_range _).measure_zero _
  have he : exampleTail =ᵐ[volume] u := by
    have ha : ∀ᵐ x : ℝ, x ∉ S := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hn
    filter_upwards [ha] with x hx
    exact (indicator_of_mem (show x ∈ Sᶜ from hx) exampleTail).symm
  have eqt : transform exampleTail = transform u := by
    funext z
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  refine ⟨exampleTail, u, spike_cont, example_integrable, example_integrable.congr he, eqt,
    example_transform, example_good, ?_⟩
  rintro ⟨b, w, D, hd⟩
  obtain ⟨n, hn'⟩ := ((hd.limit.comp tendsto_natCast_atTop_atTop).eventually_ne hd.1).exists
  have hs : (n : ℝ) ∈ S := ⟨n, rfl⟩
  apply hn'
  simp [scaled, u, hs]
end

end OMA.S_mo_415502
end

open OMA.S_mo_415502 in
theorem OMA.solution : type_of% @OMA.S_mo_415502.main := by
  refine ⟨obstruction, ?_, ?_⟩
  · intro f g a v C hf hg he h
    exact ⟨read_any hf hg he h, fun _ _ _ k => unique_params hf hg he h k⟩
  · intro f a v C hf hc hi
    exact invert hf hc hi
