import UnitDistance.IdealScale
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The fixed reciprocal lattice gap follows from the same strict
period threshold as in the allocation theorem. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace Real
open UnitDistance UnitDistance.EuclideanIdeal
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem allocated_separation {H D : Real} (hh : 8 < H) (hd : D <= 6) :
    log 2+2*log 5+2 <= 30*(2*exp (H/2-D)) := by
  have hp : 5 <= exp 2 := by
    rw [show (2:Real) = 1+1 by norm_num,exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  have hu : exp 2 <= 8 := by
    rw [show (2:Real) = 1+1 by norm_num,exp_add]
    nlinarith only [Real.exp_one_lt_d9,exp_pos 1]
  have h5 := (Real.log_le_iff_le_exp (by norm_num : (0:Real)<5)).mpr hp
  have h2 : log 2 <= 1 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:Real)<2)).mpr
    linarith only [Real.exp_one_gt_d9]
  have hm : 7 <= 30*(2*exp (-2)) := by
    rw [Real.exp_neg]
    field_simp
    linarith only [hu]
  have ht := Real.exp_le_exp.mpr (show -2 <= H/2-D by linarith only [hh,hd])
  linarith only [hm,h2,h5,ht]

theorem allocated_ideal_scale (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (I : Units (FractionalIdeal (nonZeroDivisors (RingOfIntegers K)) K))
    (hh : 8 < logarithmicIdealDensity K I) (hd : logarithmicRootDiscriminant K <= 6) :
    log 2+2*log 5+2 <= 30*dualScale K I := by
  rw [dualScale_eq_two_mul_exp]
  exact allocated_separation hh hd

#print axioms allocated_ideal_scale
end OddLayers
