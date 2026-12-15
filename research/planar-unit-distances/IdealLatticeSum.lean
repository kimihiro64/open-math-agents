import IdealProfile
import IdealSeparation
import UnitDistance.RelativeFieldProfile

/-! Poisson bound on any translate of the actual ideal lattice and
all reciprocal deformations, using the period and discriminant bounds. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace Real
open UnitDistance UnitDistance.EuclideanIdeal UnitDistance.Witness
set_option autoImplicit false
set_option maxHeartbeats 2900000

variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
  {J H : Type*} [Fintype J] [Fintype H]
  (g : Equiv (ComplexPlaces K) (Sum J (Sum H H))) (L p : H -> Real)

theorem allocated_ideal_sum (hL : forall j, 15/2 <= L j)
    (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (I : Units (FractionalIdeal (nonZeroDivisors (RingOfIntegers K)) K))
    (hh : 8 < logarithmicIdealDensity K I) (hd : logarithmicRootDiscriminant K <= 6)
    (h : ComplexPlace K -> Real) (he : Finset.univ.sum h = 0)
    (r : Space K) (s : Finset (lattice K I)) :
    s.sum (fun v => allocatedFieldProfile K g L p (deformation K h (r+(v:Space K)))) <=
      2 * allocatedTensorMass J L p /
        ((FractionalIdeal.absNorm I.val : Real)*(1/2)^nrComplexPlaces K *
          Real.sqrt (abs (discr K : Real))) := by
  have hA : 0 < integral volume (allocatedFieldProfile K g L p) := by
    rw [allocated_field_integral]
    exact allocated_tensor_positive_mass L p J hp
  have hi := translated_pulledBack_ideal_sum_le_of_envelope K I h he
    (allocated_field_growth K g L p)
    (fun x => (allocated_tensor_positive L p (tensorCoordinates K g x)).le)
    (allocated_field_integrable K g L p hp) hA (by norm_num : (1:Real) <= 2)
    (by norm_num : (0:Real) <= 30) (allocated_ideal_scale K I hh hd)
    (by
      intro w
      rw [Real.fourier_eq']
      simpa only [smul_eq_mul] using allocated_field_fourier K g L p hL hp hu w) r s
  simpa only [allocated_field_integral,one_div] using hi

#print axioms allocated_ideal_sum
end OddLayers
