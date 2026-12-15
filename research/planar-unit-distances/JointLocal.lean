import RealCosts
import PlaneTransfer
import JointLaw

/-! Probability laws and common variance bounds for the two kinds of
infinite place, with the true masses and means. -/
namespace OddLayers
open Real UnitDistance MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable def realVarianceBound (b : Real) :=
  4 * variance (realGaussian_energy b) (realGaussian_measure b)

noncomputable def planeVarianceBound (L p : Real) :=
  let X := firstEnergy (D := Real) (planeEnergy_cost (exp (-L)))
  let V := variance X (planeEnergy_measure L)
  max V (p^2 * V)

theorem real_joint_energy {b : Real} (hb : 0 < b) :
    let E := realGaussian_energy b
    joint_energy_law volume E (fun z => E (z+1)) (fun z => 2*E z) (fun z => 2*E (z+1))
      (realGaussian_overlap b) (1/2+b/4) (2*(1/2+b/4)) (realVarianceBound b) := by
  have hp : 0 < realGaussian_overlap b := by unfold realGaussian_overlap; positivity
  refine joint_energy_law.mk hp ?_ ?_ ?_ ?_
  . simp only [realGaussian_pair]
    exact complexGaussian_overlap_integrable hb
  . simp only [realGaussian_pair]
    exact complexGaussian_overlap hb
  . have h := realGaussian_variance hb
    dsimp only at h
    rw [realGaussian_mean hb] at h
    refine window_moment_mono h ?_
    unfold realVarianceBound
    linarith only [variance_nonneg (realGaussian_energy b) (realGaussian_measure b)]
  . refine window_moment_mono (realGaussian_moments hb 2) ?_
    unfold realVarianceBound
    norm_num

theorem plane_joint_energy {L : Real} (hL : 15/2 <= L) (p : Real) :
    let E := planeEnergy_cost (exp (-L))
    let X := firstEnergy (D := Real) E
    let Y := secondEnergy E powerOneStep
    joint_energy_law volume X Y (fun z => p*X z) (fun z => p*Y z)
      (profile_mass L) (profile_energy L) (p * profile_energy L) (planeVarianceBound L p) := by
  refine joint_energy_law.mk (profile_mass_pos hL) ?_ ?_ ?_ ?_
  . simp only [firstEnergy,secondEnergy,planeEnergy_product (exp_pos (-L))]
    exact (shiftedPlaneMoment_mass hL).1
  . simp only [firstEnergy,secondEnergy,planeEnergy_product (exp_pos (-L))]
    exact (shiftedPlaneMoment_mass hL).2
  . have h := planeVariance_counting hL 1
    simp only [one_mul,one_pow] at h
    refine window_moment_mono h ?_
    rw [mul_one,mul_one]
    exact le_max_left _ _
  . refine window_moment_mono (planeVariance_counting hL p) ?_
    rw [mul_one,mul_one]
    exact le_max_right _ _

#print axioms plane_joint_energy
#print axioms real_joint_energy
end OddLayers
