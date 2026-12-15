import FractionalParameter

/-! Logarithmic Feynman parameter without differentiation of a beta law. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable def feynmanPrimitive (A B t : Real) :=
  (feynmanQuotient A B t - feynmanQuotient A B t * log (feynmanQuotient A B t))/B

theorem feynmanPrimitive_continuous {A B : Real} (ha : 1 <= A) (hb : 1 <= B) :
    ContinuousOn (feynmanPrimitive A B) (Icc 0 1) := by
  have h := feynmanQuotient_continuous ha hb
  exact (h.sub (Real.continuous_mul_log.comp_continuousOn h)).div_const _

theorem feynmanPrimitive_deriv {A B t : Real} (ha : 1 <= A) (hb : 1 <= B)
    (ht : Membership.mem (Ioo (0 : Real) 1) t) :
    HasDerivAt (feynmanPrimitive A B) (feynmanLog A B t) t := by
  have pb : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have p := lt_of_lt_of_le zero_lt_one (feynman_lower ha hb (Ioo_subset_Icc_self ht))
  have pq : 0 < feynmanQuotient A B t := div_pos ht.1 p
  have h := feynmanQuotient_deriv ha hb ht
  have d := (Real.hasDerivAt_mul_log pq.ne').comp t h
  refine HasDerivAt.congr_deriv ((h.sub d).div_const B) ?_
  unfold feynmanQuotient feynmanLog
  rw [Real.log_div ht.1.ne' p.ne']
  field_simp
  <;> ring

theorem feynmanLog_mean {A B : Real} (ha : 1 <= A) (hb : 1 <= B) :
    And (Integrable (feynmanLog A B) powerOneMeasure)
      (integral powerOneMeasure (feynmanLog A B) = (1+log A)/(A*B)) := by
  have pa : 0 < A := lt_of_lt_of_le zero_lt_one ha
  have pb : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have hp : forall t, Membership.mem (Ioo (0 : Real) 1) t -> 0 <= feynmanLog A B t := by
    intro t ht
    have h := Real.log_nonneg (feynman_lower ha hb (Ioo_subset_Icc_self ht))
    exact div_nonneg (sub_nonneg.mpr ((Real.log_nonpos ht.1.le ht.2.le).trans h)) (sq_nonneg _)
  have h := chord_unit_interval (feynmanPrimitive_continuous ha hb)
    (fun _ ht => feynmanPrimitive_deriv ha hb ht) hp
  refine And.intro h.1 (h.2.trans ?_)
  unfold feynmanPrimitive feynmanQuotient feynmanDenom
  simp [Real.log_inv]
  <;> field_simp
  <;> ring

#print axioms feynmanPrimitive_deriv
#print axioms feynmanLog_mean
end OddLayers
