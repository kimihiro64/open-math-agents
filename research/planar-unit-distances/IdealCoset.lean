import IdealLatticeSum
import UnitDistance.SIntegerProfileBound

/-! Sum the archimedean estimate over the actual local period cosets.
The norm of the ideal cancels with the normalized Haar volume. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain Real
open UnitDistance UnitDistance.EuclideanIdeal UnitDistance.SIntegerCRT
set_option autoImplicit false
set_option maxHeartbeats 3100000

attribute [local instance] UnitDistance.RelativeUnits.localMeasurableSpace
  UnitDistance.RelativeUnits.localBorelSpace

variable (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
  {J H : Type*} [Fintype J] [Fintype H]
  (g : Equiv (ComplexPlaces K) (Sum J (Sum H H))) (L p : H -> Real)

theorem allocated_sinteger_sum {T : Type*} [Fintype T]
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (P : T -> HeightOneSpectrum (RingOfIntegers K)) (hP : Function.Injective P)
    (a : T -> Int) (hh : 8 < logarithmicIdealDensity K (periodIdeal P a))
    (hd : logarithmicRootDiscriminant K <= 6)
    (v : LocalProduct P -> Real) (hv : forall x, 0 <= v x)
    (hi : Integrable v (localProductHaar P))
    (hvper : forall z, Membership.mem (finitePeriod P a) z -> forall x, v (x+z) = v x)
    (h : ComplexPlace K -> Real) (he : Finset.univ.sum h = 0)
    (r : Space K) (t : LocalProduct P) (s : Finset ((Set.range P).integer K)) :
    s.sum (fun x => allocatedFieldProfile K g L p (deformation K h (r+embedding K x.val)) *
      v (localEmbedding P x.val+t)) <=
      2*allocatedTensorMass J L p * integral (localProductHaar P) v /
        ((1/2)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real))) := by
  letI : (localProductHaar P).IsAddRightInvariant := by
    unfold localProductHaar
    infer_instance
  let I := periodIdeal P a
  let A := allocatedTensorMass J L p
  let D := (1/2:Real)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real))
  let N := (FractionalIdeal.absNorm I.val : Real)
  let C := 2*A/(N*D)
  let f := fun x => allocatedFieldProfile K g L p (deformation K h x)
  have hf (r' : Space K) (s' : Finset (lattice K I)) :
      s'.sum (fun z => f (r'+(z:Space K))) <= C := by
    simpa only [f,C,A,N,D,mul_assoc] using allocated_ideal_sum K g L p hL hp hu I hh hd h he r' s'
  have hc : 0 <= C := by simpa using hf 0 {}
  have hn : 0 < N := Rat.cast_pos.mpr (IdealMinimum.absNorm_pos K I I.ne_zero)
  have hb := finite_weighted_coset_sum_mul_measureReal_le (localProductHaar P)
    (finitePeriod P a) (finitePeriod_measurable P a) v hv hi hvper s
    (fun x => localEmbedding P (x:K)+t) (fun x => f (r+embedding K (x:K))) C hc
    (sInteger_coset_archimedean_sum_le P hP a f C hc hf s r t)
  rw [finitePeriod_volume_eq_inv_norm] at hb
  have hm := mul_le_mul_of_nonneg_right hb hn.le
  let F := s.sum (fun x => f (r+embedding K x.val)*v (localEmbedding P x.val+t))
  change F * (Inv.inv N) * N <= _ at hm
  rw [<- one_div] at hm
  change s.sum (fun x => f (r+embedding K x.val)*v (localEmbedding P x.val+t)) * (1/N) * N
    <= _ at hm
  rw [mul_assoc,show 1/N*N = 1 by field_simp,mul_one] at hm
  refine hm.trans (le_of_eq ?_)
  change C * integral (localProductHaar P) v * N = 2*A*integral (localProductHaar P) v / D
  unfold C
  field_simp

#print axioms allocated_sinteger_sum
end OddLayers
