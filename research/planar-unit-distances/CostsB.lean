import ShellBQ16K9
import ShellBQ9K12
import ShellBQ25K8
import ShellBQ707281K1
import ShellBQ2825761K1
import LogLaws

/-! Combine the shell certificates and the analytic offsets at endpoint B.
The displayed phase has at least 1/20000 slack before allocation. -/

namespace OddLayers
open Shell BinaryLog Real
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

private theorem combine_phase_B (g0 g1 g2 g3 g4 : Grid)
    (h0 : bounded g0 boundBQ16K9)
    (h1 : bounded g1 boundBQ9K12)
    (h2 : bounded g2 boundBQ25K8)
    (h3 : bounded g3 boundBQ707281K1)
    (h4 : bounded g4 boundBQ2825761K1) :
    And (point_offset (50000/3400) +
        1/32*g0.X + 1/4*g1.X + 1/4*g2.X + 1/4*g3.X + 1/8*g4.X <= 30.395 - 1/20000)
      (And (651/625*30.395 + 1/20000 <= edge_offset (50000/3400) +
        1/32*g0.Z + 1/4*g1.Z + 1/4*g2.Z + 1/4*g3.Z + 1/8*g4.Z)
        (9 <= 1/32*g0.H + 1/4*g1.H + 1/4*g2.H + 1/4*g3.H + 1/8*g4.H)) := by
  have hl := lower_correct (a := 50000) (b := 3400) (u := 26882475737960304) (by decide +kernel)
  have hu := upper_correct (a := 53400) (b := 50000) (u := 657877405480031) (by decide +kernel)
  have hw := shifted_discriminant_bounds
  have hlog : log (1 + 1/(50000/3400:Real)) <= 657877405480031/(ticks:Real) := by
    rw [show 1+1/(50000/3400:Real) = 53400/50000 by norm_num]
    exact hu
  have hb : 26882475737960304/(ticks:Real) <= log (50000/3400) := hl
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
  have x4 := h4.point
  have z4 := h4.edge
  have p4 := h4.period
  norm_num [ticks, boundBQ16K9, boundBQ9K12, boundBQ25K8, boundBQ707281K1, boundBQ2825761K1] at hlog hb x0 z0 p0 x1 z1 p1 x2 z2 p2 x3 z3 p3 x4 z4 p4
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold point_offset
    norm_num
    linarith only [Real.log_two_lt_d9, hw.1, hlog, x0, x1, x2, x3, x4]
  . unfold edge_offset
    norm_num
    linarith only [Real.log_two_gt_d9, hw.2, hb, z0, z1, z2, z3, z4]
  . linarith only [p0, p1, p2, p3, p4]

theorem phase_B_bounds :
    And (point_offset (50000/3400) +
        1/32*gridBQ16K9.X + 1/4*gridBQ9K12.X + 1/4*gridBQ25K8.X + 1/4*gridBQ707281K1.X + 1/8*gridBQ2825761K1.X <= 30.395 - 1/20000)
      (And (651/625*30.395 + 1/20000 <= edge_offset (50000/3400) +
        1/32*gridBQ16K9.Z + 1/4*gridBQ9K12.Z + 1/4*gridBQ25K8.Z + 1/4*gridBQ707281K1.Z + 1/8*gridBQ2825761K1.Z)
        (9 <= 1/32*gridBQ16K9.H + 1/4*gridBQ9K12.H + 1/4*gridBQ25K8.H + 1/4*gridBQ707281K1.H + 1/8*gridBQ2825761K1.H)) :=
  combine_phase_B _ _ _ _ _
    checkedBQ16K9 checkedBQ9K12 checkedBQ25K8 checkedBQ707281K1 checkedBQ2825761K1

#print axioms phase_B_bounds

end OddLayers
