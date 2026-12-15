import ShellAQ16K6
import ShellAQ9K7
import ShellAQ25K5
import ShellAQ707281K0
import ShellAQ707281K1
import ShellAQ2825761K0
import LogLaws

/-! Combine the shell certificates and the analytic offsets at endpoint A.
The displayed phase has at least 1/20000 slack before allocation. -/

namespace OddLayers
open Shell BinaryLog Real
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

private theorem combine_phase_A (g0 g1 g2 g3 g4 g5 : Grid)
    (h0 : bounded g0 boundAQ16K6)
    (h1 : bounded g1 boundAQ9K7)
    (h2 : bounded g2 boundAQ25K5)
    (h3 : bounded g3 boundAQ707281K0)
    (h4 : bounded g4 boundAQ707281K1)
    (h5 : bounded g5 boundAQ2825761K0) :
    And (point_offset (50000/5145) +
        1/32*g0.X + 1/4*g1.X + 1/4*g2.X + 81/2000*g3.X + 419/2000*g4.X + 1/8*g5.X <= 17.67905 - 1/20000)
      (And (651/625*17.67905 + 1/20000 <= edge_offset (50000/5145) +
        1/32*g0.Z + 1/4*g1.Z + 1/4*g2.Z + 81/2000*g3.Z + 419/2000*g4.Z + 1/8*g5.Z)
        (9 <= 1/32*g0.H + 1/4*g1.H + 1/4*g2.H + 81/2000*g3.H + 419/2000*g4.H + 1/8*g5.H)) := by
  have hl := lower_correct (a := 50000) (b := 5145) (u := 22739976361321332) (by decide +kernel)
  have hu := upper_correct (a := 55145) (b := 50000) (u := 979430743399641) (by decide +kernel)
  have hw := shifted_discriminant_bounds
  have hlog : log (1 + 1/(50000/5145:Real)) <= 979430743399641/(ticks:Real) := by
    rw [show 1+1/(50000/5145:Real) = 55145/50000 by norm_num]
    exact hu
  have hb : 22739976361321332/(ticks:Real) <= log (50000/5145) := hl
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
  have x5 := h5.point
  have z5 := h5.edge
  have p5 := h5.period
  norm_num [ticks, boundAQ16K6, boundAQ9K7, boundAQ25K5, boundAQ707281K0, boundAQ707281K1, boundAQ2825761K0] at hlog hb x0 z0 p0 x1 z1 p1 x2 z2 p2 x3 z3 p3 x4 z4 p4 x5 z5 p5
  refine And.intro ?_ (And.intro ?_ ?_)
  . unfold point_offset
    norm_num
    linarith only [Real.log_two_lt_d9, hw.1, hlog, x0, x1, x2, x3, x4, x5]
  . unfold edge_offset
    norm_num
    linarith only [Real.log_two_gt_d9, hw.2, hb, z0, z1, z2, z3, z4, z5]
  . linarith only [p0, p1, p2, p3, p4, p5]

theorem phase_A_bounds :
    And (point_offset (50000/5145) +
        1/32*gridAQ16K6.X + 1/4*gridAQ9K7.X + 1/4*gridAQ25K5.X + 81/2000*gridAQ707281K0.X + 419/2000*gridAQ707281K1.X + 1/8*gridAQ2825761K0.X <= 17.67905 - 1/20000)
      (And (651/625*17.67905 + 1/20000 <= edge_offset (50000/5145) +
        1/32*gridAQ16K6.Z + 1/4*gridAQ9K7.Z + 1/4*gridAQ25K5.Z + 81/2000*gridAQ707281K0.Z + 419/2000*gridAQ707281K1.Z + 1/8*gridAQ2825761K0.Z)
        (9 <= 1/32*gridAQ16K6.H + 1/4*gridAQ9K7.H + 1/4*gridAQ25K5.H + 81/2000*gridAQ707281K0.H + 419/2000*gridAQ707281K1.H + 1/8*gridAQ2825761K0.H)) :=
  combine_phase_A _ _ _ _ _ _
    checkedAQ16K6 checkedAQ9K7 checkedAQ25K5 checkedAQ707281K0 checkedAQ707281K1 checkedAQ2825761K0

#print axioms phase_A_bounds

end OddLayers
