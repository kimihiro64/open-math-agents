import UnitDistance.EnergyWindow

/-! Two different weights on the same support. We use the edge law
for both concentration estimates. The two endpoints may be dependent. -/

namespace OddLayers
open MeasureTheory ProbabilityTheory UnitDistance Real
set_option autoImplicit false
set_option maxHeartbeats 1800000

structure sufficient_window_data {B : Type*} [MeasurableSpace B] (nu : Measure B)
    (X Y : B -> Real) (m V d : Real) : Prop where
  mx : Measurable X
  my : Measurable Y
  lx : MemLp X 2 nu
  ly : MemLp Y 2 nu
  ex : integral nu X = m
  ey : integral nu Y = m
  vx : variance X nu <= V*d
  vy : variance Y nu <= V*d

def mixed_energy_window {B : Type*} (X Y : B -> Real) (m r : Real) : Set B :=
  {b | And (abs (X b - m) < r) (abs (Y b - m) < r)}

theorem mixed_energy_measurable {B : Type*} [MeasurableSpace B] {X Y : B -> Real}
    (hx : Measurable X) (hy : Measurable Y) (m r : Real) :
    MeasurableSet (mixed_energy_window X Y m r) := by
  have hm : Measurable (fun b => abs (X b - m)) := by
    simpa only [Real.norm_eq_abs] using (hx.sub_const m).norm
  have hn : Measurable (fun b => abs (Y b - m)) := by
    simpa only [Real.norm_eq_abs] using (hy.sub_const m).norm
  exact (measurableSet_lt hm (measurable_const (a := r))).inter
    (measurableSet_lt hn (measurable_const (a := r)))

theorem profile_window_mass {B : Type*} [MeasurableSpace B]
    {nu : Measure B} [IsProbabilityMeasure nu] {X Y : B -> Real}
    {m V t d : Real} (ht : 0 < t) (hd : 0 < d) (hlarge : 8*V <= t^2*d)
    (h : sufficient_window_data nu X Y m V d) :
    3/4 <= nu.real (mixed_energy_window X Y m (t*d)) := by
  have hc := two_endpoint_concentration nu X Y h.mx h.my h.lx h.ly (mul_pos ht hd)
  rw [h.ex,h.ey] at hc
  apply le_trans _ hc
  have hsum : (variance X nu + variance Y nu) / (t*d)^2 <= 1/4 := by
    have hh := mul_le_mul_of_nonneg_right hlarge hd.le
    field_simp
    linarith only [h.vx,h.vy,hh]
  linarith only [hsum]

theorem mixed_concentration_mass {B : Type*} [MeasurableSpace B]
    {nu : Measure B} [IsProbabilityMeasure nu] {X Y U W : B -> Real}
    {m n V t d : Real} (ht : 0 < t) (hd : 0 < d) (hlarge : 8*V <= t^2*d)
    (h : sufficient_window_data nu X Y m V d) (k : sufficient_window_data nu U W n V d) :
    1/2 <= nu.real (Inter.inter (mixed_energy_window X Y m (t*d))
      (mixed_energy_window U W n (t*d))) := by
  let S := mixed_energy_window X Y m (t*d)
  let T := mixed_energy_window U W n (t*d)
  have h1 : 3/4 <= nu.real S := profile_window_mass ht hd hlarge h
  have h2 : 3/4 <= nu.real T := profile_window_mass ht hd hlarge k
  have h3 : nu.real (Union.union S T) + nu.real (Inter.inter S T) = nu.real S + nu.real T :=
    measureReal_union_add_inter (mixed_energy_measurable k.mx k.my n (t*d))
  have h4 : nu.real (Union.union S T) <= 1 := by
    exact le_trans (measureReal_mono (Set.subset_univ _)) (le_of_eq probReal_univ)
  change 1/2 <= nu.real (Inter.inter S T)
  linarith only [h1,h2,h3,h4]

#print axioms mixed_concentration_mass
end OddLayers
