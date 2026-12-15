import KernelGoal

/-! Use just an upper bound for log root discriminant.
A deficit g adds gD to the log point estimate and 3gD/2 to
the log pair estimate. Widen the high end by 36g/25, since
(651/625)(36/25) is strictly less than 3/2. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

noncomputable def metricShift (w : phase_metric (Fin 6)) (s : Real) : phase_metric (Fin 6) :=
  { w with base := w.base + s }

noncomputable def phaseShift {D L U : Real} (q : phase_interval (Fin 6) D L U)
    {g : Real} (hg : 0 <= g) (hd : 0 < D) :
    phase_interval (Fin 6) D (L+g) (U+36/25*g) := by
  have hn := mul_nonneg hg hd.le
  refine phase_interval.mk q.m q.r q.hr (metricShift q.X (g*D))
    (metricShift q.Z (3/2*g*D)) q.H ?_ ?_ ?_ ?_ q.hlo q.hhi q.dx q.dz q.dh
  . have hh := q.xlo
    simp only [phase_metric.low,metricShift] at hh
    simp only [phase_metric.low,metricShift]
    linarith
  . have hh := q.xhi
    simp only [phase_metric.high] at hh
    simp only [phase_metric.high,metricShift]
    linarith
  . have hh := q.zlo
    simp only [phase_metric.low] at hh
    simp only [phase_metric.low,metricShift]
    linarith
  . have hh := q.zhi
    simp only [phase_metric.high] at hh
    simp only [phase_metric.high,metricShift]
    linarith

def family_discriminant_graphs {r L U : Real} (w : cost_band r L U) (g D : Real) : Prop :=
  exists (t : Real) (C : block_counts D t r),
    And (65535/131072 <= t) (And (t <= 1/2)
    (forall a b c : Fin 6 -> Nat, (forall i, a i+b i+c i = C.m i) ->
      8*D < (w.H.abs_metric D 0).actual a b c ->
      exists P Q : Finset Complex,
        And ((P.card : Real) + Q.card <=
          4 * exp ((w.X.abs_metric D (real_point_base t)).actual a b c + g*D + D/160000))
          (exp ((w.Z.abs_metric D (real_edge_base t)).actual a b c + 3/2*g*D - 2*D/160000)/4 <=
             (ordered_unit_pairs P Q : Real))))

theorem shifted_window_graph {r L U D g : Real} (w : cost_band r L U)
    (hd : 0 < D) (hc : w.cutoff <= D) (hlu : L < U)
    (hg : 0 <= g) (h : family_discriminant_graphs w g D) :
    forall x, (L+g)*D <= x -> x <= (U+36/25*g)*D -> finite_window_bound D x := by
  refine Exists.elim h ?_
  intro t ht
  refine Exists.elim ht ?_
  intro C ht
  let q := w.realization C ht.1 ht.2.1 hd hc
  refine realized_window (phaseShift q hg hd) ?_ hd (by linarith)
  intro a b c hm hh
  have hu : forall (u : phase_metric (Fin 6)) (s : Real),
      (metricShift u s).actual a b c = u.actual a b c + s := by
    intro u s
    simp only [phase_metric.actual,metricShift]
    ring
  change exists P Q : Finset Complex,
    And ((P.card : Real) + Q.card <= 4 * exp ((metricShift q.X (g*D)).actual a b c + D/160000))
      (exp ((metricShift q.Z (3/2*g*D)).actual a b c - 2*D/160000)/4 <=
       (ordered_unit_pairs P Q : Real))
  rw [hu,hu]
  exact ht.2.2 a b c hm hh

#print axioms phaseShift
#print axioms shifted_window_graph
end OddLayers
