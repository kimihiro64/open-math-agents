import OMAStatements.S_mo_369172
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exit by the last jump from the live interval

Source https://mathoverflow.net/questions/369172 by Kernel.
Proof by @kimihiro64.

Every finite row omits a strictly positive jump, hence the matrix norm
is below one. The Neumann series counts all live visits before exit.
For r = d + 1, replace each jump length j + r by max(j,r). This loses
at most a factor two in length and separates the two sums, so a single
pair of tables works for all overshoots. For the asymptotic, retain the
exact length and take a limit in the finite sum for each fixed radius.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
namespace OMA.S_mo_369172

section
variable {a : ℝ}

lemma raw_nonneg (a : ℝ) (z : ℤ) : 0 ≤ raw a z :=
  Real.rpow_nonneg (abs_nonneg _) _

lemma raw_sum (ha : 0 < a) : Summable (raw a) :=
  Real.summable_abs_int_rpow (show (1 : ℝ) < 1 + a by linarith)

lemma mass_pos (ha : 0 < a) : 0 < mass a :=
  (raw_sum ha).tsum_pos (raw_nonneg a) 1 (by simp [raw])

lemma jump_law (ha : 0 < a) :
    jump a 0 = 0 ∧ (∀ z : ℤ, 0 ≤ jump a z) ∧ HasSum (jump a) 1 := by
  have h := mass_pos ha
  refine ⟨by rw [jump, raw, Int.cast_zero, abs_zero,
    Real.zero_rpow (show -(1 + a) ≠ 0 by linarith), zero_div],
    fun z => div_nonneg (raw_nonneg a z) h.le, ?_⟩
  have hs : HasSum (raw a) (mass a) := (raw_sum ha).hasSum
  change HasSum (fun z => raw a z / mass a) 1
  simpa only [div_eq_mul_inv, mul_inv_cancel₀ h.ne'] using hs.mul_right (mass a)⁻¹

lemma row_lt (ha : 0 < a) (N : ℕ) (i : Site N) :
    (∑ j : Site N, killed a N i j) < 1 := by
  let f := fun j : Site N => (j.val : ℤ) - i.val
  let S := univ.image f
  let z : ℤ := 2 * (N : ℤ) + 1
  have hn : z ∉ S := by
    intro he
    obtain ⟨j, _, hj⟩ := mem_image.mp he
    have := j.isLt
    unfold f at hj
    unfold z at hj
    omega
  have hp : 0 < jump a z := by
    have hz : 0 < z := by unfold z; omega
    exact div_pos (Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast hz.ne')) _) (mass_pos ha)
  have hs := (jump_law ha).2.2.summable.sum_le_tsum (insert z S)
    (fun k _ => (jump_law ha).2.1 k)
  rw [(jump_law ha).2.2.tsum_eq, sum_insert hn] at hs
  have hi : Function.Injective f := by
    intro j k h
    unfold f at h
    apply Fin.ext
    omega
  change (∑ j : Site N, jump a (f j)) < 1
  rw [← sum_image hi.injOn]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ hp) hs

lemma killed_lt (ha : 0 < a) (N : ℕ) : ‖killed a N‖ < 1 := by
  rw [Matrix.linfty_opNorm_def]
  change univ.sup (fun i => ∑ j, ‖killed a N i j‖₊) < 1
  apply (Finset.sup_lt_iff (by exact zero_lt_one)).mpr
  intro i _
  have h (j : Site N) : ‖killed a N i j‖ = killed a N i j :=
    Real.norm_of_nonneg ((jump_law ha).2.1 _)
  change ((∑ j, ‖killed a N i j‖₊ : NNReal) : ℝ) < 1
  simpa only [NNReal.coe_sum, coe_nnnorm, h] using row_lt ha N i
end

section
variable {a : ℝ} {N : ℕ}

lemma matrix_sum (ha : 0 < a) (N : ℕ) :
    HasSum (fun t : ℕ => killed a N ^ t) (1 - killed a N)⁻¹ := by
  have h := killed_lt ha N
  rw [Matrix.inv_eq_left_inv (geom_series_mul_neg (killed a N) h)]
  exact (summable_geometric_of_norm_lt_one h).hasSum

lemma visits (ha : 0 < a) (j : Site N) :
    HasSum (fun t : ℕ => (killed a N ^ t) (start N) j)
      ((1 - killed a N)⁻¹ (start N) j) := by
  let ev : Matrix (Site N) (Site N) ℝ →+ ℝ :=
    { toFun := fun M => M (start N) j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hc : Continuous ev := (continuous_apply j).comp (continuous_apply (start N))
  exact (matrix_sum ha N).map ev hc

lemma entries_nonneg (ha : 0 < a) (t : ℕ) (j : Site N) :
    0 ≤ (killed a N ^ t) (start N) j :=
  Matrix.pow_apply_nonneg (fun _ _ => (jump_law ha).2.1 _) t _ _

lemma coeff_nonneg (ha : 0 < a) (j : Site N) : 0 ≤ coeff a N j :=
  div_nonneg (HasSum.nonneg (fun t => entries_nonneg ha t j) (visits ha j)) (mass_pos ha).le

lemma coeff_pos (ha : 0 < a) (N : ℕ) : 0 < coeff a N (start N) := by
  apply div_pos _ (mass_pos ha)
  have hv := visits ha (start N)
  rw [← hv.tsum_eq]
  exact hv.summable.tsum_pos (fun t => entries_nonneg ha t _) 0 (by simp)

lemma landing (a : ℝ) (d : ℕ) (j : Site N) :
    (1 - killed a N)⁻¹ (start N) j * jump a ((j.val : ℤ) + d + 1) =
      coeff a N j * ((j.val : ℝ) + (d + 1 : ℝ)) ^ (-(1 + a)) := by
  have hj : 0 ≤ (j.val : ℝ) + (d + 1 : ℝ) := by positivity
  rw [jump, raw, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
    Int.cast_one, add_assoc, abs_of_nonneg hj, coeff]
  ring

lemma exit_series (ha : 0 < a) (N d : ℕ) :
    HasSum (firstExit a N d)
      (∑ j : Site N, coeff a N j * ((j.val : ℝ) + (d + 1 : ℝ)) ^ (-(1 + a))) := by
  apply hasSum_sum (f := fun j t =>
    (killed a N ^ t) (start N) j * jump a ((j.val : ℤ) + d + 1))
  intro j _
  rw [← landing]
  exact (visits ha j).mul_right _
end

section
variable {a : ℝ}

lemma profile_eq (a : ℝ) (N d : ℕ) :
    profile a N d = ∑ j : Site N, coeff a N j *
      (max (j.val : ℝ) (d + 1 : ℝ)) ^ (-(1 + a)) := by
  rw [profile, prefixMass, suffixMass, sum_mul, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j.val ≤ d + 1
  · have he : (j.val : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast h
    rw [if_pos h, if_neg (not_lt.mpr h), add_zero, max_eq_right he]
  · have he : (d : ℝ) + 1 < (j.val : ℝ) := by exact_mod_cast lt_of_not_ge h
    rw [if_neg h, if_pos (lt_of_not_ge h), zero_add, max_eq_left he.le]

lemma tail_pos (ha : 0 < a) (N : ℕ) : 0 < tailConst a N :=
  Finset.sum_pos' (fun _ _ => coeff_nonneg ha _)
    ⟨start N, mem_univ _, coeff_pos ha N⟩

lemma profile_pos (ha : 0 < a) (N d : ℕ) : 0 < profile a N d := by
  rw [profile_eq]
  apply sum_pos'
  · intro j _
    exact mul_nonneg (coeff_nonneg ha _) (Real.rpow_nonneg (by positivity) _)
  · exact ⟨start N, mem_univ _,
      mul_pos (coeff_pos ha N) (Real.rpow_pos_of_pos (by positivity) _)⟩

lemma estimate (ha : 0 < a) (N d : ℕ) :
    (2 : ℝ) ^ (-(1 + a)) * profile a N d ≤ exitMass a N d ∧
      exitMass a N d ≤ profile a N d := by
  rw [exitMass, (exit_series ha N d).tsum_eq, profile_eq, Finset.mul_sum]
  constructor
  · apply sum_le_sum
    intro j _
    have hx : 0 ≤ (j.val : ℝ) := by positivity
    have hy : 0 < (d : ℝ) + 1 := by positivity
    have hz : (j.val : ℝ) + (d + 1 : ℝ) ≤ 2 * max (j.val : ℝ) (d + 1 : ℝ) := by
      rw [two_mul (max (j.val : ℝ) (d + 1 : ℝ))]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    rw [mul_left_comm, ← Real.mul_rpow (by norm_num) (hx.trans (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hz (by linarith)) (coeff_nonneg ha _)
  · apply sum_le_sum
    intro j _
    have hx : 0 ≤ (j.val : ℝ) := by positivity
    have hy : 0 < (d : ℝ) + 1 := by positivity
    have hz : max (j.val : ℝ) (d + 1 : ℝ) ≤ (j.val : ℝ) + (d + 1 : ℝ) :=
      max_le (le_add_of_nonneg_right hy.le) (le_add_of_nonneg_left hx)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hy.trans_le (le_max_right _ _)) hz (by linarith))
      (coeff_nonneg ha _)

lemma far_profile (a : ℝ) (N d : ℕ) (h : 2 * N ≤ d + 1) :
    profile a N d = tailConst a N * (d + 1 : ℝ) ^ (-(1 + a)) := by
  rw [profile_eq, tailConst, sum_mul]
  apply sum_congr rfl
  intro j _
  have hc : j.val ≤ d + 1 := (Nat.le_of_lt_succ j.isLt).trans h
  rw [max_eq_right (show (j.val : ℝ) ≤ (d : ℝ) + 1 by exact_mod_cast hc)]
end

section
variable {a : ℝ}

lemma tail_limit (ha : 0 < a) (N : ℕ) :
    Tendsto (fun d : ℕ => (d + 1 : ℝ) ^ (1 + a) * exitMass a N d)
      atTop (𝓝 (tailConst a N)) := by
  have ht : Tendsto (fun d : ℕ => (d : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun d => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have term (j : Site N) :
      Tendsto (fun d : ℕ => coeff a N j *
        ((j.val : ℝ) / (d + 1 : ℝ) + 1) ^ (-(1 + a))) atTop (𝓝 (coeff a N j)) := by
    have h : Tendsto (fun d : ℕ => (j.val : ℝ) / (d + 1 : ℝ) + 1) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (j.val : ℝ))).div_atTop ht).add
        (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (h.rpow_const (p := -(1 + a)) (Or.inl one_ne_zero)).const_mul (coeff a N j)
  have hl := tendsto_finsetSum (s := (univ : Finset (Site N))) (fun j _ => term j)
  apply hl.congr'
  filter_upwards with d
  rw [exitMass, (exit_series ha N d).tsum_eq, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  have hd : 0 < (d : ℝ) + 1 := by positivity
  have he : (j.val : ℝ) / (d + 1 : ℝ) + 1 =
      ((j.val : ℝ) + (d + 1 : ℝ)) / (d + 1 : ℝ) := by
    rw [add_div, div_self hd.ne']
  rw [he, Real.div_rpow (by positivity) hd.le, Real.rpow_neg hd.le, div_inv_eq_mul]
  ring
end

end OMA.S_mo_369172
end

open OMA.S_mo_369172 in
theorem OMA.solution : type_of% @OMA.S_mo_369172.main := by
  intro a ha _ha2
  refine ⟨jump_law ha, fun N => ⟨tail_pos ha N, ?_, tail_limit ha N⟩⟩
  intro d
  exact ⟨exit_series ha N d, profile_pos ha N d, (estimate ha N d).1,
    (estimate ha N d).2, far_profile a N d⟩
