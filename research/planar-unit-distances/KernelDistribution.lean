import KernelProducts

/-! Integrable error envelopes on the product of two unit intervals. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000
attribute [local instance] powerOne_prob

theorem kernel_sandwich {f g h : Prod Real Real -> Real}
    (hf : Measurable f) (hg : Integrable g powerOnePairs) (hh : Integrable h powerOnePairs)
    (he : Filter.Eventually (fun x => abs (f x - g x) <= h x) (ae powerOnePairs)) :
    And (Integrable f powerOnePairs)
      (abs (integral powerOnePairs f - integral powerOnePairs g) <= integral powerOnePairs h) := by
  have hd : Integrable (fun x => f x - g x) powerOnePairs :=
    Integrable.mono' hh (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable) he
  have hi : Integrable f powerOnePairs := by
    simpa only [sub_add_cancel] using hd.fun_add hg
  refine And.intro hi ?_
  rw [<- integral_sub hi hg,<- Real.norm_eq_abs]
  exact le_trans (norm_integral_le_integral_norm _) (integral_mono_ae hd.norm hh he)

noncomputable def powerOneOverlap (L : Real) (x : Prod Real Real) :=
  hyperMass (powerOneRadius L x)

noncomputable def powerOneEnergy (L : Real) (x : Prod Real Real) :=
  chordPotential (exp (-(2*powerOneRadius L x))) + powerOneTarget x * powerOneOverlap L x

theorem powerOneRadius_ge {L : Real} (hL : 15/2 <= L) {x : Prod Real Real}
    (h : And (Membership.mem (Ioo (0 : Real) 1) x.1) (Membership.mem (Ioo (0 : Real) 1) x.2)) :
    8 <= powerOneRadius L x := by
  unfold powerOneRadius powerOneSumLog powerOneLog
  linarith [shift_radius_min hL h.1.1 h.1.2 h.2.1 h.2.2]

theorem powerOneRadius_measurable (L : Real) : Measurable (powerOneRadius L) := by
  have h : Measurable powerOneSumLog :=
    Real.measurable_log.neg.add
      (Real.measurable_log.comp (measurable_const.sub measurable_id')).neg
  exact measurable_const.add (measurable_const.mul
    ((h.comp measurable_fst).add (h.comp measurable_snd)))

theorem powerOneOverlap_measurable (L : Real) : Measurable (powerOneOverlap L) := by
  have h := powerOneRadius_measurable L
  exact h.div (measurable_const.sub (Real.measurable_exp.comp (measurable_const.mul h).neg))

theorem chordPotential_measurable : Measurable chordPotential := by
  have hm : StronglyMeasurable (Function.uncurry chordIntegrand) :=
    ((Real.measurable_log.comp measurable_snd).neg.div
      ((measurable_const.sub measurable_snd).add (measurable_fst.mul measurable_snd))).stronglyMeasurable
  exact hm.integral_prod_right.measurable

theorem powerOneEnergy_measurable (L : Real) : Measurable (powerOneEnergy L) := by
  have hm : Measurable powerOneTarget :=
    (Real.measurable_log.comp measurable_fst).neg.add (Real.measurable_log.comp measurable_snd).neg
  exact (chordPotential_measurable.comp (Real.measurable_exp.comp
    (measurable_const.mul (powerOneRadius_measurable L)).neg)).add
      (hm.mul (powerOneOverlap_measurable L))

theorem powerOneOverlap_bounds {L : Real} (hL : 15/2 <= L) :
    And (Integrable (powerOneOverlap L) powerOnePairs)
      (And (L+2 <= integral powerOnePairs (powerOneOverlap L))
        (integral powerOnePairs (powerOneOverlap L) <= L+2+1/1000000)) := by
  have h := powerOneRadius_mean L
  have he : Filter.Eventually (fun x => abs (powerOneOverlap L x - powerOneRadius L x)
      <= 1/1000000) (ae powerOnePairs) := by
    apply powerOne_pair_domain.mono
    intro x hx
    have a := hyperMass_remainder (powerOneRadius_ge hL hx)
    unfold powerOneOverlap
    rw [abs_of_nonneg (sub_nonneg.mpr a.1)]
    linarith [a.2]
  have z := kernel_sandwich (powerOneOverlap_measurable L) h.1
    (integrable_const (1/1000000 : Real)) he
  refine And.intro z.1 (And.intro ?_ ?_)
  . rw [<- h.2]
    apply integral_mono_ae h.1 z.1
    exact powerOne_pair_domain.mono (fun x hx => (hyperMass_remainder (powerOneRadius_ge hL hx)).1)
  . have g := z.2
    rw [h.2,integral_const] at g
    simp [abs_le] at g
    linarith

#print axioms kernel_sandwich
#print axioms chordPotential_measurable
#print axioms powerOneEnergy_measurable
#print axioms powerOneOverlap_bounds
end OddLayers
