import GeometricTarget
import UnitDistance.RelativeArithmeticAmplitude

/-! Arithmetic normalization of the cost bounds. Half the available
tolerance absorbs the constant factor in the relative unit mass. -/
namespace OddLayers
open Real NumberField NumberField.InfinitePlace
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {D : Nat} {r : Real} (A : arithmetic_level D r)

theorem field_budget_disc : log (rootDiscriminant A.F) <= 6 := by
  have hs := shifted_discriminant_bounds.2
  unfold shifted_discriminant at hs
  have hp := Real.log_le_sub_one_of_pos (show 0 < Real.pi / ((4/3)^2) by positivity)
  rw [log_div Real.pi_pos.ne' (by norm_num),log_pow,Nat.cast_ofNat] at hp
  rw [show Real.pi/((4/3)^2) = (9/16)*Real.pi by ring] at hp
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 4/3)
  rw [A.disc,Witness.logRD]
  linarith only [hs,hp,ht,Real.pi_lt_d20,disc_slack_bounds.1]

theorem field_budget_signature :
    And ((nrRealPlaces A.F:Real) = (1-2*signatureRatio A.F)*D)
      ((nrRealPlaces A.F:Real) + nrComplexPlaces A.F = (1-signatureRatio A.F)*D) := by
  have h : (nrRealPlaces A.F:Real) + 2*nrComplexPlaces A.F = D := by
    exact_mod_cast (card_add_two_mul_card_eq_rank A.F).trans A.deg
  have e : signatureRatio A.F * D = nrComplexPlaces A.F := by
    have hp := degree_pos_real (F := A.F)
    unfold signatureRatio
    rw [A.deg] at hp
    rw [A.deg,div_mul_eq_mul_div,mul_div_assoc,div_self hp.ne',mul_one]
  constructor <;> linarith only [h,e]

theorem field_budget_amp (hD : 160000 <= (D:Real)) :
    And ((nrRealPlaces A.F:Real)*(log (1000*Real.pi)+1+1/4000) + (D:Real)/320000 <=
        D*real_point_base (signatureRatio A.F) + disc_slack*D +
          (D:Real)/160000 + log (arithmeticCovolume A.K))
      (D*real_edge_base (signatureRatio A.F) + 3/2*disc_slack*D - 2*(D:Real)/160000 +
        log (arithmeticCovolume A.K) <= log (relativeUnitMass A.c) +
          (nrRealPlaces A.F:Real)*(log (1000*Real.pi)+1) - 2*(D:Real)/320000) := by
  rw [log_arithmeticCovolume A.unramified,log_relativeUnitMass A.unramified A.c A.hc A.real_pos,
    A.deg,A.disc,Witness.logRD,(field_budget_signature A).2,(field_budget_signature A).1]
  have ht : log (relativeResidue A.K A.F) < 423/10000*(D:Real) := by
    have hv := mul_lt_mul_of_pos_right A.residue (degree_pos_real (F := A.F))
    have he : log (relativeResidue A.K A.F) / (Module.finrank Rat A.F:Real) * Module.finrank Rat A.F =
        log (relativeResidue A.K A.F) := by
      rw [div_mul_eq_mul_div,mul_div_assoc,div_self (degree_pos_real (F := A.F)).ne',mul_one]
    rw [he,A.deg] at hv
    exact hv
  unfold real_point_base real_edge_base
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:Real)<2)
  constructor <;> linarith only [ht,hD,h2]

#print axioms field_budget_disc
#print axioms field_budget_amp
end OddLayers
