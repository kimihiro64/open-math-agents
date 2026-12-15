import JointLaw
import UnitDistance.TensorOverlapCoordinates

/-! Combine independent groups. Neither group needs identical
marginal laws at its two different observables. -/
namespace OddLayers
open MeasureTheory UnitDistance Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {mu : Measure A} {nu : Measure B}
    {X Y P Q : A -> Real} {U W R S : B -> Real}
    {m n m' n' C D Z T : Real}

theorem window_moment_product [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (h : sufficient_window_data mu X Y m C 1)
    (k : sufficient_window_data nu U W n D 1) :
    sufficient_window_data (mu.prod nu) (fun z => X z.1 + U z.2)
      (fun z => Y z.1 + W z.2) (m+n) (C+D) 1 := by
  have h1 := h.lx.comp_fst nu
  have h2 := k.lx.comp_snd mu
  have h3 := h.ly.comp_fst nu
  have h4 := k.ly.comp_snd mu
  refine sufficient_window_data.mk ((h.mx.comp measurable_fst).add (k.mx.comp measurable_snd))
    ((h.my.comp measurable_fst).add (k.my.comp measurable_snd)) (h1.add h2) (h3.add h4)
    ?_ ?_ ?_ ?_
  . rw [integral_add (h1.integrable (by norm_num)) (h2.integrable (by norm_num)),
      integral_fun_fst, integral_fun_snd, h.ex,k.ex,probReal_univ,probReal_univ,one_smul,one_smul]
  . rw [integral_add (h3.integrable (by norm_num)) (h4.integrable (by norm_num)),
      integral_fun_fst, integral_fun_snd, h.ey,k.ey,probReal_univ,probReal_univ,one_smul,one_smul]
  . rw [variance_add_prod h.lx k.lx,add_mul]
    exact add_le_add h.vx k.vx
  . rw [variance_add_prod h.ly k.ly,add_mul]
    exact add_le_add h.vy k.vy

theorem joint_energy_product [SFinite mu] [SFinite nu]
    (h : joint_energy_law mu X Y P Q Z m n C) (k : joint_energy_law nu U W R S T m' n' D) :
    joint_energy_law (mu.prod nu) (fun z => X z.1 + U z.2)
      (fun z => Y z.1 + W z.2) (fun z => P z.1 + R z.2) (fun z => Q z.1 + S z.2)
      (Z*T) (m+m') (n+n') (C+D) := by
  letI := joint_energy_probability h
  letI := joint_energy_probability k
  have he := prod_overlapLaw mu nu X Y U W h.edge.mx h.edge.my k.edge.mx k.edge.my
    Z T h.pos k.pos
  have hf : (fun z : Prod A B => exp (-(X z.1+U z.2 + (Y z.1+W z.2)))) =
      fun z => exp (-(X z.1+Y z.1)) * exp (-(U z.2+W z.2)) := by
    funext z
    rw [<- exp_add]
    congr 1
    ring
  refine joint_energy_law.mk (mul_pos h.pos k.pos) ?_ ?_ ?_ ?_
  . rw [hf]
    exact h.integrable.mul_prod k.integrable
  . rw [hf,integral_prod_mul (fun x => exp (-(X x + Y x))) (fun y => exp (-(U y + W y))),
      h.mass,k.mass]
  . rw [he]
    exact window_moment_product h.edge k.edge
  . rw [he]
    exact window_moment_product h.count k.count

#print axioms joint_energy_product
end OddLayers
