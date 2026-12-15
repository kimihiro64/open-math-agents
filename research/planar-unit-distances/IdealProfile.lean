import TensorEnvelope
import TensorProfile
import UnitDistance.TensorFieldCoordinates

/-! Transfer the varying counting weights to the Euclidean space
of the field. The transform is stated as a literal Fourier integral. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace Real
open UnitDistance UnitDistance.EuclideanIdeal UnitDistance.Witness
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
  {J H : Type*} [Fintype J] [Fintype H]
  (g : Equiv (ComplexPlaces K) (Sum J (Sum H H))) (L p : H -> Real)

noncomputable def allocatedFieldProfile (x : Space K) :=
  allocatedTensorWeight L p (tensorCoordinates K g x)

theorem allocated_field_growth :
    Function.HasTemperateGrowth (allocatedFieldProfile K g L p) :=
  (allocated_tensor_growth L p J).comp (tensorCoordinates K g).hasTemperateGrowth

theorem allocated_field_integrable (hp : forall j, 1 < p j) :
    Integrable (allocatedFieldProfile K g L p) :=
  (tensorCoordinates_measurePreserving K g).integrable_comp_of_integrable
    (allocated_tensor_integrable L p J hp)

theorem allocated_field_integral :
    integral volume (allocatedFieldProfile K g L p) = allocatedTensorMass J L p := by
  unfold allocatedFieldProfile
  rw [(tensorCoordinates_measurePreserving K g).integral_comp
    (tensorCoordinates K g).toHomeomorph.measurableEmbedding,allocated_tensor_integral]

theorem allocated_field_fourier (hL : forall j, 15/2 <= L j)
    (hp : forall j, 1 < p j) (hu : forall j, p j <= 2) (w : Space K) :
    Norm.norm (integral volume (fun x : Space K =>
      Complex.exp (((-2*Real.pi*inner Real x w:Real):Complex)*Complex.I) *
      (allocatedFieldProfile K g L p x : Complex))) <=
      (integral volume (allocatedFieldProfile K g L p) * 2^nrComplexPlaces K) *
        exp (-30*coordinateNorm K w) := by
  rw [allocated_field_integral]
  simp_rw [tensorCoordinates_inner K g,allocatedFieldProfile]
  rw [(tensorCoordinates_measurePreserving K g).integral_comp
    (tensorCoordinates K g).toHomeomorph.measurableEmbedding
      (fun x => Complex.exp (((-2*Real.pi*tensorInner x (tensorCoordinates K g w):Real):Complex)
        * Complex.I) * (allocatedTensorWeight L p x : Complex))]
  have h := allocated_tensor_decay L p hL hp hu (tensorCoordinates K g w)
  rw [tensorCoordinates_card K g,tensorCoordinates_norm K g] at h
  exact h

#print axioms allocated_field_growth
#print axioms allocated_field_fourier
end OddLayers
