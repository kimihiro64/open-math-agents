import ScaledProfiles

/-! Turn a pair of verified normalized endpoints into the integer
costs needed by the geometric transfer. The one rounding threshold
is computed from the fixed local profiles alone. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 2100000

structure cost_row where
  u : Fin 6 -> Real
  v : Fin 6 -> Real
  alt : Real

namespace cost_row

noncomputable def abs_metric (w : cost_row) (D base : Real) :=
  make_metric D base w.u w.v w.alt

noncomputable def lower (w : cost_row) (t r base : Real) :=
  weighted_low t r base w.u w.alt

noncomputable def upper (w : cost_row) (t r base : Real) :=
  weighted_high t r base w.v

noncomputable def error (w : cost_row) := (w.abs_metric 1 0).loss

end cost_row

structure cost_band (r L U : Real) where
  X : cost_row
  Z : cost_row
  H : cost_row
  valid : forall t : Real, 65535/131072 <= t -> t <= 1/2 ->
    And (X.lower t r (real_point_base t) <= L - 1/20000)
    (And (X.upper t r (real_point_base t) <= U - 1/20000)
    (And (651/625*L + 1/20000 <= Z.lower t r (real_edge_base t))
    (And (651/625*U + 1/20000 <= Z.upper t r (real_edge_base t))
    (And (9 <= H.lower t r 0) (9 <= H.upper t r 0)))))

namespace cost_band
variable {D t r L U : Real} (w : cost_band r L U)

noncomputable def cutoff := 40000 * max w.X.error (max w.Z.error w.H.error)

noncomputable def realization (C : block_counts D t r)
    (hl : 65535/131072 <= t) (hu : t <= 1/2)
    (hd : 0 < D) (h : w.cutoff <= D) : phase_interval (Fin 6) D L U := by
  have e := w.valid t hl hu
  have x := scale_block_metric C (real_point_base t) w.X.u w.X.v w.X.alt
  have z := scale_block_metric C (real_edge_base t) w.Z.u w.Z.v w.Z.alt
  have a := scale_block_metric C 0 w.H.u w.H.v w.H.alt
  have he : max w.X.error (max w.Z.error w.H.error) <= D/40000 := by
    unfold cutoff at h
    linarith
  have hh := max_le_iff.mp he
  have hh' := max_le_iff.mp hh.2
  refine phase_interval.mk C.m share29 admissible_share29
    (w.X.abs_metric D (real_point_base t)) (w.Z.abs_metric D (real_edge_base t))
    (w.H.abs_metric D 0) ?_ ?_ ?_ ?_ ?_ ?_ hh.1 hh'.1 hh'.2
  all_goals unfold cost_row.abs_metric
  . rw [x.1]
    have hx := mul_le_mul_of_nonneg_left e.1 hd.le
    unfold cost_row.lower at hx
    linarith only [hx]
  . rw [x.2]
    have hx := mul_le_mul_of_nonneg_left e.2.1 hd.le
    unfold cost_row.upper at hx
    linarith only [hx]
  . rw [z.1]
    have hz := mul_le_mul_of_nonneg_left e.2.2.1 hd.le
    unfold cost_row.lower at hz
    linarith only [hz]
  . rw [z.2]
    have hz := mul_le_mul_of_nonneg_left e.2.2.2.1 hd.le
    unfold cost_row.upper at hz
    linarith only [hz]
  . rw [a.1]
    have ha := mul_le_mul_of_nonneg_left e.2.2.2.2.1 hd.le
    unfold cost_row.lower at ha
    linarith only [ha]
  . rw [a.2]
    have ha := mul_le_mul_of_nonneg_left e.2.2.2.2.2 hd.le
    unfold cost_row.upper at ha
    linarith only [ha]

end cost_band

#print axioms cost_band.realization

end OddLayers
