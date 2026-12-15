import KernelMoment

/-! The logarithmic loss after the hyperbolic change of variable
is bounded by the integral of the same rational kernel. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def chordIntegral (z : Real) : Real :=
  integral (volume.restrict (Ioo (0 : Real) 1)) (fun t => 1 / chordD z t)

noncomputable def chordIntegrand (z t : Real) := powerOneLog t / chordD z t

noncomputable def chordPotential (z : Real) :=
  integral (volume.restrict (Ioo (0 : Real) 1)) (chordIntegrand z)

theorem chord_unit_pos {z t : Real} (hz : 0 < z) (h : Membership.mem (Icc (0 : Real) 1) t) :
    0 < chordD z t := by
  rcases h.1.eq_or_lt with h0 | hp
  . rw [<- h0]
    norm_num [chordD]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.2) (mul_pos hz hp)

theorem chordIntegral_mass {r : Real} (hr : 8 <= r) :
    And (IntegrableOn (fun t => 1 / chordD (exp (-(2*r))) t) (Ioo 0 1))
      (chordIntegral (exp (-(2*r))) = 2*hyperMass r) := by
  let z := exp (-(2*r))
  have hz : 0 < z := exp_pos _
  have hz' : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hn : z-1 < 0 := sub_neg.mpr hz'
  have hc : Continuous (chordD z) :=
    (continuous_const.sub continuous_id').add (continuous_const.mul continuous_id')
  have hlog : ContinuousOn (fun t => log (chordD z t)/(z-1)) (Icc 0 1) :=
    (hc.continuousOn.log (fun _ ht => (chord_unit_pos hz ht).ne')).div_const _
  have hd : forall t, Membership.mem (Ioo (0 : Real) 1) t ->
      HasDerivAt (fun t => log (chordD z t)/(z-1)) (1 / chordD z t) t := by
    intro t ht
    have ha : 0 < chordD z t := chord_unit_pos hz (Ioo_subset_Icc_self ht)
    have h : HasDerivAt (chordD z) (z-1) t := by
      have x := hasDerivAt_id' t
      rw [show z-1 = -1+z*1 by ring]
      exact (x.const_sub 1).add (x.const_mul z)
    refine HasDerivAt.congr_deriv ((h.log ha.ne').div_const (z-1)) ?_
    have hn' := hn.ne
    field_simp
  have h := chord_unit_interval hlog hd (fun _ ht =>
    div_nonneg zero_le_one (chord_unit_pos hz (Ioo_subset_Icc_self ht)).le)
  refine And.intro h.1 ?_
  change integral _ (fun t => 1 / chordD z t) = _
  rw [h.2,show chordD z 1 = z by unfold chordD; ring,
    show chordD z 0 = 1 by unfold chordD; ring,log_one,zero_div,sub_zero]
  have he : log z = -(2*r) := log_exp _
  rw [he]
  change -(2*r)/(z-1) = 2*(r/(1-z))
  rw [show z-1 = -(1-z) by ring,neg_div_neg_eq,mul_div_assoc]

theorem chordIntegrand_integrable {z : Real} (hz : 0 <= z) :
    IntegrableOn (chordIntegrand z) (Ioo (0 : Real) 1) := by
  have hm : Measurable (chordIntegrand z) :=
    Real.measurable_log.neg.div
      ((measurable_const.sub measurable_id').add (measurable_const.mul measurable_id'))
  refine Integrable.mono' powerOneCross_mean.1 hm.aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_Ioo).mono ?_
  intro t ht
  have ht' := sub_pos.mpr ht.2
  have h0 := powerOneLog_pos ht
  have h1 : 0 <= powerOneLog (1-t) :=
    powerOneLog_pos (And.intro ht' (by linarith [ht.1]))
  have hp : 0 <= chordIntegrand z t :=
    div_nonneg h0 (add_nonneg ht'.le (mul_nonneg hz ht.1.le))
  rw [Real.norm_of_nonneg hp]
  exact (sub_nonneg.mp (chord_loss hz ht.1 ht.2).1).trans
    (le_add_of_nonneg_left (mul_nonneg h0 (add_nonneg h0 h1)))

theorem chordPotential_bounds {r : Real} (hr : 8 <= r) :
    And (chordPotential (exp (-(2*r))) <= chordPotential 0)
        (chordPotential 0 <= chordPotential (exp (-(2*r))) + 2/1000000) := by
  let z := exp (-(2*r))
  have hz : 0 < z := exp_pos _
  have h := chordIntegral_mass hr
  have h0 := chordIntegrand_integrable (le_refl 0)
  have h1 := chordIntegrand_integrable hz.le
  have hm : IntegrableOn (fun t => z * (1 / chordD z t)) (Ioo 0 1) :=
    Integrable.const_mul h.1 z
  have h2 : z * chordIntegral z <= 2/1000000 := by
    have hz' : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have ht : z * (2*hyperMass r) = 2*(hyperMass r-r) := by
      change z * (2*(r/(1-z))) = 2*(r/(1-z)-r)
      have hu := (sub_pos.mpr hz').ne'
      field_simp
      <;> ring
    have hx : chordIntegral z = _ := h.2
    rw [hx,ht]
    linarith [(hyperMass_remainder hr).2]
  constructor
  . apply setIntegral_mono_on h1 h0 measurableSet_Ioo
    intro t ht
    have u := (chord_loss hz.le ht.1 ht.2).1
    simpa [chordIntegrand, chordD,powerOneLog] using sub_nonneg.mp u
  . have h3 : chordPotential 0 <= chordPotential z + z*chordIntegral z := by
      unfold chordPotential chordIntegral
      rw [<- integral_const_mul, <- integral_add h1 hm]
      apply setIntegral_mono_on h0 (Integrable.add h1 hm) measurableSet_Ioo
      intro t ht
      have u := sub_le_iff_le_add'.mp (chord_loss hz.le ht.1 ht.2).2
      simpa [chordIntegrand, chordD, powerOneLog, div_eq_mul_inv] using u
    exact h3.trans (add_le_add_right h2 _)

#print axioms chordIntegral_mass
#print axioms chordIntegrand_integrable
#print axioms chordPotential_bounds
end OddLayers
