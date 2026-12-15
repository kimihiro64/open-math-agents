import KernelProducts

/-! Real Feynman parameter at exponent one. The log integral is
shifted up by one so that every integrand stays nonnegative. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable def feynmanDenom (A B t : Real) := t*A+(1-t)*B
noncomputable def feynmanQuotient (A B t : Real) := t/feynmanDenom A B t
noncomputable def feynmanMass (A B t : Real) := 1/(feynmanDenom A B t)^2
noncomputable def feynmanLog (A B t : Real) :=
  (log (feynmanDenom A B t) - log t)/(feynmanDenom A B t)^2

theorem feynman_lower {A B t : Real} (ha : 1 <= A) (hb : 1 <= B)
    (ht : Membership.mem (Icc (0 : Real) 1) t) : 1 <= feynmanDenom A B t := by
  unfold feynmanDenom
  linarith [mul_le_mul_of_nonneg_left ha ht.1,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2)]

theorem feynmanQuotient_continuous {A B : Real} (ha : 1 <= A) (hb : 1 <= B) :
    ContinuousOn (feynmanQuotient A B) (Icc 0 1) := by
  have h : Continuous (feynmanDenom A B) :=
    (continuous_id'.mul continuous_const).add
      ((continuous_const.sub continuous_id').mul continuous_const)
  exact continuous_id'.continuousOn.div h.continuousOn
    (fun t ht => (lt_of_lt_of_le zero_lt_one (feynman_lower ha hb ht)).ne')

theorem feynmanQuotient_deriv {A B t : Real} (ha : 1 <= A) (hb : 1 <= B)
    (ht : Membership.mem (Ioo (0 : Real) 1) t) :
    HasDerivAt (feynmanQuotient A B) (B / feynmanDenom A B t ^ 2) t := by
  have hp := (lt_of_lt_of_le zero_lt_one (feynman_lower ha hb (Ioo_subset_Icc_self ht))).ne'
  have u := hasDerivAt_id' t
  have d : HasDerivAt (feynmanDenom A B) (1*A+(-1)*B) t :=
    (u.mul_const A).add ((u.const_sub 1).mul_const B)
  refine HasDerivAt.congr_deriv (u.div d hp) ?_
  unfold feynmanDenom
  ring

theorem feynmanMass_mean {A B : Real} (ha : 1 <= A) (hb : 1 <= B) :
    And (Integrable (feynmanMass A B) powerOneMeasure)
      (integral powerOneMeasure (feynmanMass A B) = 1 / (A*B)) := by
  have pa : 0 < A := lt_of_lt_of_le zero_lt_one ha
  have pb : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have d : forall t, Membership.mem (Ioo (0 : Real) 1) t ->
      HasDerivAt (fun s => feynmanQuotient A B s / B) (feynmanMass A B t) t := by
    intro t ht
    have p := lt_of_lt_of_le zero_lt_one (feynman_lower ha hb (Ioo_subset_Icc_self ht))
    refine HasDerivAt.congr_deriv ((feynmanQuotient_deriv ha hb ht).div_const B) ?_
    unfold feynmanMass
    field_simp
  have h := chord_unit_interval ((feynmanQuotient_continuous ha hb).div_const B) d
    (fun _ _ => div_nonneg zero_le_one (sq_nonneg _))
  refine And.intro h.1 (h.2.trans ?_)
  simp [feynmanQuotient,feynmanDenom,div_eq_mul_inv,mul_comm]

#print axioms feynmanQuotient_deriv
#print axioms feynmanMass_mean
end OddLayers
