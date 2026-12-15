import KernelMass

/-! Product integrals for the main terms of the normalized mass
and energy. The constant chordPotential 0 cancels exactly. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable abbrev powerOneMeasure : Measure Real := volume.restrict (Ioo 0 1)
noncomputable abbrev powerOnePairs := powerOneMeasure.prod powerOneMeasure

theorem powerOne_prob : IsProbabilityMeasure powerOneMeasure := by
  constructor
  simp [powerOneMeasure,Real.volume_Ioo]

attribute [local instance] powerOne_prob

theorem powerOne_pair_domain : Filter.Eventually
    (fun x : Prod Real Real => And (Membership.mem (Ioo (0 : Real) 1) x.1)
      (Membership.mem (Ioo (0 : Real) 1) x.2)) (ae powerOnePairs) := by
  unfold powerOnePairs powerOneMeasure
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

noncomputable def powerOneSumLog (t : Real) := powerOneLog t + powerOneLog (1-t)
noncomputable def powerOneMixed (t : Real) := powerOneLog t * powerOneSumLog t

theorem powerOneSumLog_mean :
    And (Integrable powerOneSumLog powerOneMeasure)
      (integral powerOneMeasure powerOneSumLog = 2) := by
  have h := powerOneLog_mean
  have k := powerOneLog_flip_mean
  refine And.intro (Integrable.fun_add h.1 k.1) ?_
  unfold powerOneSumLog powerOneMeasure
  rw [integral_add h.1 k.1,h.2,k.2]
  norm_num

theorem powerOneMixed_mean :
    And (Integrable powerOneMixed powerOneMeasure)
      (integral powerOneMeasure powerOneMixed = 4-chordPotential 0) := by
  have h := powerOneCross_mean
  have g := chordIntegrand_integrable (le_refl 0)
  have ht : powerOneMixed = fun t => powerOneCross t - chordIntegrand 0 t := by
    funext t
    simp [powerOneMixed,powerOneSumLog,powerOneCross,chordIntegrand,chordD]
  rw [ht]
  refine And.intro (Integrable.sub h.1 g) ?_
  unfold powerOneMeasure chordPotential
  rw [integral_sub h.1 g,h.2]

noncomputable def powerOneTarget (x : Prod Real Real) := powerOneLog x.1 + powerOneLog x.2

noncomputable def powerOneRadius (L : Real) (x : Prod Real Real) :=
  L+(1/2)*(powerOneSumLog x.1+powerOneSumLog x.2)

noncomputable def powerOneSurrogate (L : Real) (x : Prod Real Real) :=
  chordPotential 0 + L * powerOneTarget x + (1/2) *
    ((powerOneMixed x.1 + powerOneMixed x.2) +
      (powerOneLog x.1 * powerOneSumLog x.2 + powerOneSumLog x.1 * powerOneLog x.2))

theorem powerOneTarget_mean :
    And (Integrable powerOneTarget powerOnePairs)
      (integral powerOnePairs powerOneTarget = 2) := by
  have h : Integrable powerOneLog powerOneMeasure := powerOneLog_mean.1
  have hh : integral powerOneMeasure powerOneLog = 1 := powerOneLog_mean.2
  have x := h.comp_fst powerOneMeasure
  have y := h.comp_snd powerOneMeasure
  refine And.intro (x.fun_add y) ?_
  unfold powerOneTarget powerOnePairs
  rw [integral_add x y,integral_fun_fst,integral_fun_snd,hh]
  norm_num

theorem powerOneRadius_mean (L : Real) :
    And (Integrable (powerOneRadius L) powerOnePairs)
      (integral powerOnePairs (powerOneRadius L) = L+2) := by
  have h := powerOneSumLog_mean
  have x := h.1.comp_fst powerOneMeasure
  have y := h.1.comp_snd powerOneMeasure
  have c : Integrable (fun _ => L) powerOnePairs := integrable_const _
  have a := (x.fun_add y).const_mul (1/2 : Real)
  refine And.intro (c.fun_add a) ?_
  unfold powerOneRadius powerOnePairs
  rw [integral_add c a,integral_const,integral_const_mul,integral_add x y,
    integral_fun_fst,integral_fun_snd,h.2]
  norm_num

theorem powerOneSurrogate_mean (L : Real) :
    And (Integrable (powerOneSurrogate L) powerOnePairs)
      (integral powerOnePairs (powerOneSurrogate L) = 2*(L+2)+2) := by
  have h := powerOneSumLog_mean
  have m := powerOneMixed_mean
  have t := powerOneTarget_mean
  have u : Integrable powerOneLog powerOneMeasure := powerOneLog_mean.1
  have hu : integral powerOneMeasure powerOneLog = 1 := powerOneLog_mean.2
  have c : Integrable (fun _ => chordPotential 0) powerOnePairs := integrable_const _
  have a := t.1.const_mul L
  have x := m.1.comp_fst powerOneMeasure
  have y := m.1.comp_snd powerOneMeasure
  have p := u.mul_prod h.1
  have q := h.1.mul_prod u
  have b := ((x.fun_add y).fun_add (p.fun_add q)).const_mul (1/2 : Real)
  refine And.intro ((c.fun_add a).fun_add b) ?_
  unfold powerOneSurrogate
  rw [integral_add (c.fun_add a) b,integral_add c a,integral_const_mul,t.2,integral_const,
    integral_const_mul,integral_add (x.fun_add y) (p.fun_add q),integral_add x y,integral_add p q]
  unfold powerOnePairs
  rw [integral_fun_fst,integral_fun_snd,integral_prod_mul,integral_prod_mul,h.2,hu,m.2]
  simp
  <;> ring

#print axioms powerOne_prob
#print axioms powerOne_pair_domain
#print axioms powerOneMixed_mean
#print axioms powerOneRadius_mean
#print axioms powerOneSurrogate_mean
end OddLayers
