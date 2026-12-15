import PlanePrimitive
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Complex volume normalization and radial mass, including log moments. -/

namespace OddLayers
open Real MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem radialOne_norm_formula {f : Real -> Real}
    (h : IntegrableOn (fun t => t*f t) (Ioi (0 : Real))) :
    And (Integrable (fun z : Complex => f (Norm.norm z)))
      (integral volume (fun z : Complex => f (Norm.norm z)) =
        2*Real.pi*integral (volume.restrict (Ioi (0 : Real))) (fun t => t*f t)) := by
  have hh := integrable_fun_norm_addHaar (volume : Measure Complex) (f := f)
  have he := integral_fun_norm_addHaar (volume : Measure Complex) f
  have hc : (volume : Measure Complex).real (Metric.ball 0 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball,NNReal.coe_real_pi]
  rw [hc] at he
  norm_num [smul_eq_mul] at hh he
  refine And.intro (hh.mpr h) (he.trans ?_)
  ring

theorem radialOne_plane {a C b d : Real} (ha : 0 < a) (hc : 1 <= C)
    (hb : 0 <= b) (hd : 0 <= d) :
    And (Integrable (fun z : Complex => radialOneEnergy a C b d (Norm.norm z)))
      (integral volume (fun z : Complex => radialOneEnergy a C b d (Norm.norm z))
        = (Real.pi/a)*((b+d*(1+log C))/C)) := by
  have h := radialOneEnergy_integral ha hc hb hd
  have hu := radialOne_norm_formula (f := radialOneEnergy a C b d) h.1
  refine And.intro hu.1 (hu.2.trans ?_)
  rw [h.2]
  have pc : 0 < C := by linarith
  field_simp
  <;> ring

#print axioms radialOne_norm_formula
#print axioms radialOne_plane
end OddLayers
