import FieldCoset
import UnitDistance.SIntegerWitnessVertices

/-! The graph window is defined by pullback of the mixed counting
window. Reciprocal rescaling preserves the full product measure. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 35000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.Witness
variable (L p : PairPlaceIndex F -> Real)

noncomputable def fieldPairPosition (T : Real) : Set (WitnessMixedPosition D) :=
  supportedWindow (allocatedMixedSupport g (witnessPairHaar D) (fieldPairBalls D g hQ)
      (RealPlaceIndex F) (PairPlaceIndex F))
    (allocatedMixedCount g (witnessPairHaar D) (fieldPairBalls D g hQ) L p) T

noncomputable def fieldPairWindow (hc : Not (c = 1)) (n : S -> Int) (T : Real)
    (h : PairPlaceIndex F -> Real) :=
  Set.preimage (witnessNormalizedCoordinates hc D n h) (fieldPairPosition D g hQ L p T)

noncomputable def fieldPairEnergy (hc : Not (c = 1)) (n : S -> Int)
    (h : PairPlaceIndex F -> Real) (x : Prod (EuclideanIdeal.Space K) (LocalProduct D.prime)) :=
  allocatedMixedCount g (witnessPairHaar D) (fieldPairBalls D g hQ) L p
    (witnessNormalizedCoordinates hc D n h x)

theorem fieldPairSupport_measurable (T : Real) :
    MeasurableSet (fieldPairPosition D g hQ L p T) :=
  measurableSet_supportedWindow
    (allocated_mixed_support_measurable g (witnessPairHaar D) (fieldPairBalls D g hQ) (RealPlaceIndex F) (PairPlaceIndex F))
    (allocated_mixed_count_measurable g (witnessPairHaar D) (fieldPairBalls D g hQ) L p (RealPlaceIndex F)) T

theorem fieldPairWindow_volume (hc : Not (c = 1)) (n : S -> Int) (T : Real)
    (h : PairPlaceIndex F -> Real) :
    semiLocalHaar D.prime (fieldPairWindow D g hQ L p hc n T h) =
      mixedPositionMeasure (witnessPairHaar D) (fieldPairPosition D g hQ L p T) :=
  (witnessNormalizedCoordinates_measurePreserving hc D n h).measure_preimage
    (fieldPairSupport_measurable D g hQ L p T).nullMeasurableSet

theorem fieldPairWindow_measurable_family (hc : Not (c = 1)) (n : S -> Int) (T : Real) :
    MeasurableSet {z : Prod (PairPlaceIndex F -> Real)
      (Prod (EuclideanIdeal.Space K) (LocalProduct D.prime)) |
      Membership.mem (fieldPairWindow D g hQ L p hc n T z.1) z.2} := by
  have h0 : Measurable (fun z : Prod (PairPlaceIndex F -> Real) (Prod (EuclideanIdeal.Space K) (LocalProduct D.prime)) => (z.1,z.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hr : Measurable (fun z : Prod (PairPlaceIndex F -> Real) (Prod (EuclideanIdeal.Space K) (LocalProduct D.prime)) => z.2.2) := measurable_snd.snd
  have h1 := (continuous_reciprocalDeformation c hc).measurable.comp h0
  have h2 := (referenceRescaling_measurePreserving D n).measurable.comp hr
  have hm := (witnessMixedCoordinates_measurePreserving hc D).measurable.comp
    (h1.prodMk h2)
  exact (fieldPairSupport_measurable D g hQ L p T).preimage hm

#print axioms fieldPairWindow_volume
#print axioms fieldPairWindow_measurable_family
end OddLayers
