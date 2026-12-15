import PlaneCount
import UnitDistance.StudentSchwartzGrowth

/-! Factor both counting coordinates, including their regularity. -/
namespace OddLayers
open Real UnitDistance MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem planeCounting_product {a : Real} (ha : 0 < a) (p : Real) (w : Prod Complex Complex) :
    powerOneCounting a p w = studentWeight a p w.1 * studentWeight a p w.2 := by
  have h1 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha w.1)
  have h2 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha w.2)
  unfold powerOneCounting powerOnePlane
  rw [one_div,Real.inv_rpow (mul_pos h1 h2).le,Real.mul_rpow h1.le h2.le]
  change _ = (planeBase a w.1)^(-p)*(planeBase a w.2)^(-p)
  rw [Real.rpow_neg h1.le, Real.rpow_neg h2.le,mul_inv_rev,mul_comm]

theorem planeCounting_temperate {a : Real} (ha : 0 < a) (p : Real) :
    Function.HasTemperateGrowth (powerOneCounting a p) := by
  have hw := temperateGrowth_studentWeight ha p
  have hf := (ContinuousLinearMap.fst Real Complex Complex).hasTemperateGrowth
  have hs := (ContinuousLinearMap.snd Real Complex Complex).hasTemperateGrowth
  rw [show powerOneCounting a p = (fun w : Prod Complex Complex =>
    studentWeight a p w.1 * studentWeight a p w.2) from funext (planeCounting_product ha p)]
  exact (hw.comp hf).mul (hw.comp hs)

theorem planeMix_admissible {B : Real} (hb : 19/2 <= B) :
    And (1 < powerOnePower B) (powerOnePower B <= 2) := by
  have hB : 0 < B := by linarith
  have ht : 0 < 2/B := by positivity
  have h : 2 / (2 + 2/B) <= 1 := by
    field_simp
    all_goals linarith
  exact And.intro (powerOnePower_gt_one hb) (by unfold powerOnePower; linarith only [h])

#print axioms planeCounting_temperate
#print axioms planeMix_admissible
end OddLayers
