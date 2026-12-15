import WindowLaw

/-! The upper window uses the counting weight. Only the lower bounds
for edge energies are used to remove the edge density. -/
namespace OddLayers
open MeasureTheory ProbabilityTheory UnitDistance Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem window_overlap_bound {B : Type*} [MeasurableSpace B]
    (mu : Measure B) (X Y U W : B -> Real) {Z m n V t d : Real}
    (hZ : 0 < Z) (hI : Integrable (fun b => exp (-(X b + Y b))) mu)
    (hz : integral mu (fun b => exp (-(X b + Y b))) = Z)
    (ht : 0 < t) (hd : 0 < d) (hlarge : 8*V <= t^2*d)
    (h : sufficient_window_data (overlapLaw mu X Y Z) X Y m V d)
    (k : sufficient_window_data (overlapLaw mu X Y Z) U W n V d)
    (hfin : Not (mu {b | And (U b <= n+t*d) (W b <= n+t*d)} = Top.top)) :
    1/2 * Z * exp (2*(m-t*d)) <=
      mu.real {b | And (U b <= n+t*d) (W b <= n+t*d)} := by
  letI : IsProbabilityMeasure (overlapLaw mu X Y Z) := overlapLaw_probability mu X Y hZ hI hz
  have hm := mixed_concentration_mass ht hd hlarge h k
  have hg := (mixed_energy_measurable h.mx h.my m (t*d)).inter
    (mixed_energy_measurable k.mx k.my n (t*d))
  refine overlap_unweight mu X Y hZ hI hg ?_ hfin ?_ ?_ hm
  . intro b hb
    exact And.intro (by linarith only [(abs_lt.mp hb.2.1).2])
      (by linarith only [(abs_lt.mp hb.2.2).2])
  . intro b hb
    linarith only [(abs_lt.mp hb.1.1).1]
  . intro b hb
    linarith only [(abs_lt.mp hb.1.2).1]

#print axioms window_overlap_bound
end OddLayers
