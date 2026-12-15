import ShellDQ16K8
import ShellDQ9K10
import ShellDQ25K7
import ShellDQ2825761K1
import LogLaws

/-! Combine the shell certificates and the analytic offsets at endpoint D.
The displayed phase has at least 1/20000 slack before allocation. -/

namespace OddLayers
open Shell BinaryLog Real
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

private theorem combine_phase_D (g0 g1 g2 g3 : Grid)
    (h0 : bounded g0 boundDQ16K8)
    (h1 : bounded g1 boundDQ9K10)
    (h2 : bounded g2 boundDQ25K7)
    (h3 : bounded g3 boundDQ2825761K1) :
    And (point_offset (50000/3790) +
        1/32*g0.X + 1/4*g1.X + 1/4*g2.X + 1/8*g3.X <= 23.6192 - 1/20000)
      (And (651/625*23.6192 + 1/20000 <= edge_offset (50000/3790) +
        1/32*g0.Z + 1/4*g1.Z + 1/4*g2.Z + 1/8*g3.Z)
        (9 <= 1/32*g0.H + 1/4*g1.H + 1/4*g2.H + 1/8*g3.H)) := by
  have hl := lower_correct (a := 50000) (b := 3790) (u := 25796569863238112) (by decide +kernel)
  have hu := upper_correct (a := 53790) (b := 50000) (u := 730645708670052) (by decide +kernel)
  have hw := shifted_discriminant_bounds
  have hlog : log (1 + 1/(50000/3790:Real)) <= 730645708670052/(ticks:Real) := by
    rw [show 1+1/(50000/3790:Real) = 53790/50000 by norm_num]
    exact hu
  have hb : 25796569863238112/(ticks:Real) <= log (50000/3790) := hl
  have x0 := h0.point
  have z0 := h0.edge
  have p0 := h0.period
  have x1 := h1.point
  have z1 := h1.edge
  have p1 := h1.period
  have x2 := h2.point
  have z2 := h2.edge
  have p2 := h2.period
  have x3 := h3.point
  have z3 := h3.edge
  have p3 := h3.period
  norm_num [ticks, boundDQ16K8, boundDQ9K10, boundDQ25K7, boundDQ2825761K1] at hlog hb x0 z0 p0 x1 z1 p1 x2 z2 p2 x3 z3 p3
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold point_offset
    norm_num
    linarith only [Real.log_two_lt_d9, hw.1, hlog, x0, x1, x2, x3]
  . unfold edge_offset
    norm_num
    linarith only [Real.log_two_gt_d9, hw.2, hb, z0, z1, z2, z3]
  . linarith only [p0, p1, p2, p3]

theorem phase_D_bounds :
    And (point_offset (50000/3790) +
        1/32*gridDQ16K8.X + 1/4*gridDQ9K10.X + 1/4*gridDQ25K7.X + 1/8*gridDQ2825761K1.X <= 23.6192 - 1/20000)
      (And (651/625*23.6192 + 1/20000 <= edge_offset (50000/3790) +
        1/32*gridDQ16K8.Z + 1/4*gridDQ9K10.Z + 1/4*gridDQ25K7.Z + 1/8*gridDQ2825761K1.Z)
        (9 <= 1/32*gridDQ16K8.H + 1/4*gridDQ9K10.H + 1/4*gridDQ25K7.H + 1/8*gridDQ2825761K1.H)) :=
  combine_phase_D _ _ _ _
    checkedDQ16K8 checkedDQ9K10 checkedDQ25K7 checkedDQ2825761K1

#print axioms phase_D_bounds

end OddLayers
