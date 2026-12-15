import JointProduct
import WindowInput

/-! Regroup independent coordinates while preserving both pairs
of observables on the same normalized edge law. -/
namespace OddLayers
open MeasureTheory UnitDistance Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {mu : Measure A} {nu : Measure B} {X Y P Q : B -> Real} {m n Z V : Real}

theorem window_moment_change (e : MeasurableEquiv A B) (he : MeasurePreserving e mu nu)
    (h : sufficient_window_data nu X Y m V 1) :
    sufficient_window_data mu (fun z => X (e z)) (fun z => Y (e z)) m V 1 := by
  refine sufficient_window_data.mk (h.mx.comp e.measurable) (h.my.comp e.measurable)
    (h.lx.comp_measurePreserving he) (h.ly.comp_measurePreserving he)
    ((he.integral_comp' X).trans h.ex) ((he.integral_comp' Y).trans h.ey) ?_ ?_
  . exact le_trans (he.variance_fun_comp h.mx.aemeasurable).le h.vx
  . exact le_trans (he.variance_fun_comp h.my.aemeasurable).le h.vy

theorem joint_energy_rearrange (e : MeasurableEquiv A B) (he : MeasurePreserving e mu nu)
    (h : joint_energy_law nu X Y P Q Z m n V) :
    joint_energy_law mu (fun z => X (e z)) (fun z => Y (e z))
      (fun z => P (e z)) (fun z => Q (e z)) Z m n V := by
  have ht := overlapLaw_measurePreserving_coordinates mu nu e he X Y Z
  exact joint_energy_law.mk h.pos (he.integrable_comp_of_integrable h.integrable)
    ((he.integral_comp' (fun z => exp (-(X z + Y z)))).trans h.mass)
    (window_moment_change e ht h.edge) (window_moment_change e ht h.count)

theorem joint_energy_concentration (h : joint_energy_law nu X Y P Q Z m n V)
    {t d : Real} (ht : 0 < t) (hd : 0 < d) (hb : 8*V <= (t*d)^2)
    (hfin : Not (nu {z | And (P z <= n+t*d) (Q z <= n+t*d)} = Top.top)) :
    1/2 * Z * exp (2*(m-t*d)) <= nu.real {z | And (P z <= n+t*d) (Q z <= n+t*d)} := by
  have hv : V*1 <= (V/d)*d := by field_simp <;> exact le_rfl
  have hh : 8*(V/d) <= t^2*d := by field_simp <;> nlinarith only [hb]
  exact window_overlap_bound nu X Y P Q h.pos h.integrable h.mass ht hd hh
    (window_moment_mono h.edge hv) (window_moment_mono h.count hv) hfin

#print axioms joint_energy_rearrange
#print axioms joint_energy_concentration
end OddLayers
