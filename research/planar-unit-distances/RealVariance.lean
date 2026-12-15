import UnitDistance.GaussianMoments
import UnitDistance.EndpointSymmetry
import WindowLaw

/-! Symmetry and normalization for the real-place block with fixed
displacement one. -/

namespace OddLayers
open MeasureTheory Real UnitDistance ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable def realGaussian_energy (b : Real) (z : Complex) := b*(Norm.norm z)^2

noncomputable def realGaussian_overlap (b : Real) := exp (-b/2) * (Real.pi/(2*b))

noncomputable def realGaussian_measure (b : Real) :=
  overlapLaw volume (realGaussian_energy b) (fun z => realGaussian_energy b (z+1))
    (realGaussian_overlap b)

theorem realGaussian_pair (b : Real) (z : Complex) :
    exp (-(realGaussian_energy b z + realGaussian_energy b (z+1))) =
      complexGaussian b z * complexGaussian b (z+1) := by
  simp only [realGaussian_energy,complexGaussian,neg_add,exp_add,neg_mul]

theorem realGaussian_prob {b : Real} (hb : 0 < b) :
    IsProbabilityMeasure (realGaussian_measure b) := by
  have hZ : 0 < realGaussian_overlap b := by unfold realGaussian_overlap; positivity
  apply overlapLaw_probability _ _ _ hZ
  . simp only [realGaussian_pair]
    exact complexGaussian_overlap_integrable hb
  . simp only [realGaussian_pair]
    exact complexGaussian_overlap hb

noncomputable def realGaussian_exchange : MeasurableEquiv Complex Complex where
  toFun := fun z => -z-1
  invFun := fun z => -z-1
  left_inv := by intro z; ring
  right_inv := by intro z; ring
  measurable_toFun := by change Measurable (fun z : Complex => -z-1); fun_prop
  measurable_invFun := by change Measurable (fun z : Complex => -z-1); fun_prop

theorem realGaussian_variance {b : Real} (hb : 0 < b) :
    let E := realGaussian_energy b
    let mu := realGaussian_measure b
    sufficient_window_data mu E (fun z => E (z+1)) (integral mu E) (variance E mu) 1 := by
  let E := realGaussian_energy b
  let W := fun z => E (z+1)
  let mu := realGaussian_measure b
  have hZ : 0 < realGaussian_overlap b := by unfold realGaussian_overlap; positivity
  have hm : And (MemLp E 2 mu) (MemLp W 2 mu) := gaussian_endpoint_memLp hb hZ
  have he : Measurable E := by unfold E realGaussian_energy; fun_prop
  have hw : Measurable W := he.comp (measurable_add_const (1 : Complex))
  have ht : MeasurePreserving realGaussian_exchange volume volume := by
    change MeasurePreserving (fun z : Complex => -z-1) volume volume
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure Complex) (-1)).comp
        (Measure.measurePreserving_neg (volume : Measure Complex))
  have h1 (z) : E (realGaussian_exchange z) = W z := by
    change E (-z-1) = E (z+1)
    rw [show -z-1 = -(z+1) by ring]
    simp only [E,realGaussian_energy,norm_neg]
  have h2 (z) : W (realGaussian_exchange z) = E z := by
    change E (-z-1+1) = E z
    simp only [sub_add_cancel,E,realGaussian_energy,norm_neg]
  have h3 := endpoint_means_equal volume E W (realGaussian_overlap b)
    realGaussian_exchange ht h1 h2
  have h4 := endpoint_variances_equal volume E W (realGaussian_overlap b)
    realGaussian_exchange ht h1 h2 he.aemeasurable
  refine sufficient_window_data.mk he hw hm.1 hm.2 rfl h3 ?_ ?_
  . rw [mul_one]
  . rw [mul_one]
    exact h4.le

#print axioms realGaussian_prob
#print axioms realGaussian_variance
end OddLayers
