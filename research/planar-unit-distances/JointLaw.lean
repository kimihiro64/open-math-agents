import WindowLaw
import UnitDistance.TensorProfiles

/-! Local data for two different endpoint observables under a common
law. Individual variance bounds may vary with the profile. -/
namespace OddLayers
open MeasureTheory UnitDistance Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 2200000

structure joint_energy_law {A : Type*} [MeasurableSpace A] (mu : Measure A)
    (X Y P Q : A -> Real) (Z m n V : Real) : Prop where
  pos : 0 < Z
  integrable : Integrable (fun x => exp (-(X x+Y x))) mu
  mass : integral mu (fun x => exp (-(X x+Y x))) = Z
  edge : sufficient_window_data (overlapLaw mu X Y Z) X Y m V 1
  count : sufficient_window_data (overlapLaw mu X Y Z) P Q n V 1

theorem joint_energy_probability {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {X Y P Q : A -> Real} {Z m n V : Real} (h : joint_energy_law mu X Y P Q Z m n V) :
    IsProbabilityMeasure (overlapLaw mu X Y Z) :=
  overlapLaw_probability _ _ _ h.pos h.integrable h.mass

theorem window_moment_mono {A : Type*} [MeasurableSpace A] {mu : Measure A}
    {X Y : A -> Real} {m V d W e : Real} (h : sufficient_window_data mu X Y m V d)
    (hb : V*d <= W*e) : sufficient_window_data mu X Y m W e :=
  sufficient_window_data.mk h.mx h.my h.lx h.ly h.ex h.ey (h.vx.trans hb) (h.vy.trans hb)

theorem window_moment_pi {I : Type*} [Fintype I] {A : I -> Type*}
    [forall i, MeasurableSpace (A i)] (mu : forall i, Measure (A i))
    [forall i, IsProbabilityMeasure (mu i)] (X Y : forall i, A i -> Real)
    (m V : I -> Real) (h : forall i, sufficient_window_data (mu i) (X i) (Y i) (m i) (V i) 1) :
    sufficient_window_data (Measure.pi mu) (tensorEnergy X) (tensorEnergy Y)
      (Finset.univ.sum m) (Finset.univ.sum V) 1 := by
  have hx := fun i => (h i).lx
  have hy := fun i => (h i).ly
  refine sufficient_window_data.mk ?_ ?_ (tensorEnergy_memLp mu X hx)
    (tensorEnergy_memLp mu Y hy) ?_ ?_ ?_ ?_
  . exact Finset.measurable_sum _ (fun i _ => (h i).mx.comp (measurable_pi_apply i))
  . exact Finset.measurable_sum _ (fun i _ => (h i).my.comp (measurable_pi_apply i))
  . rw [tensorEnergy_integral mu X (fun i => (hx i).integrable (by norm_num))]
    exact Finset.sum_congr rfl (fun i _ => (h i).ex)
  . rw [tensorEnergy_integral mu Y (fun i => (hy i).integrable (by norm_num))]
    exact Finset.sum_congr rfl (fun i _ => (h i).ey)
  . rw [tensorEnergy_variance mu X hx,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (h i).vx)
  . rw [tensorEnergy_variance mu Y hy,Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (h i).vy)

theorem joint_energy_pi {I : Type*} [Fintype I] {A : I -> Type*}
    [forall i, MeasurableSpace (A i)] (mu : forall i, Measure (A i))
    [forall i, SigmaFinite (mu i)] (X Y P Q : forall i, A i -> Real)
    (Z m n V : I -> Real)
    (h : forall i, joint_energy_law (mu i) (X i) (Y i) (P i) (Q i) (Z i) (m i) (n i) (V i)) :
    joint_energy_law (Measure.pi mu) (tensorEnergy X) (tensorEnergy Y)
      (tensorEnergy P) (tensorEnergy Q) (Finset.univ.prod Z) (Finset.univ.sum m)
      (Finset.univ.sum n) (Finset.univ.sum V) := by
  let law := fun i => overlapLaw (mu i) (X i) (Y i) (Z i)
  letI : forall i, IsProbabilityMeasure (law i) := fun i => joint_energy_probability (h i)
  have hi := fun i => (h i).integrable
  have he := tensor_overlapLaw mu X Y Z (fun i => (h i).pos) hi
  refine joint_energy_law.mk (Finset.prod_pos (fun i _ => (h i).pos))
    (tensor_overlap_integrable mu X Y hi) ?_ ?_ ?_
  . rw [tensor_overlap_integral]
    exact Finset.prod_congr rfl (fun i _ => (h i).mass)
  . rw [he]
    exact window_moment_pi law X Y m V (fun i => (h i).edge)
  . rw [he]
    exact window_moment_pi law P Q n V (fun i => (h i).count)

#print axioms joint_energy_pi
end OddLayers
