import FieldRotation
import FieldSteps
import LabelSelection

/-! The overlap of two windows displaced by a norm-one field element
depends only on the finite label and the relative logarithmic shift. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1350000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.Witness
variable (L p : PairPlaceIndex F -> Real)

noncomputable def fieldPairOverlap (T : Real) (n : S -> Int) (u : PairPlaceIndex F -> Real) :=
  allocatedLabelProfile g (witnessPairHaar D) (fieldPairBalls D g hQ)
    (fieldPairSteps D g hQ) L p (RealPlaceIndex F) (witnessUnitDirection D) T n u

theorem fieldPairWindow_transport (hc : Not (c = 1)) (n0 n : S -> Int)
    (h : PairPlaceIndex F -> Real) (T : Real)
    (z : K) (hz : Algebra.norm F z = 1)
    (hv : forall s, (D.prime (s,false)).valuation K z = WithZero.exp (-(n s-n0 s))) :
    semiLocalHaar D.prime (overlapSet (fieldPairWindow D g hQ L p hc n0 T h)
      (EuclideanIdeal.embedding K z,localEmbedding D.prime z)) =
      fieldPairOverlap D g hQ L p T n (elementDifferenceLog c z-h) := by
  let e := witnessNormalizedCoordinates hc D n0 h
  let d : Prod (EuclideanIdeal.Space K) (LocalProduct D.prime) :=
    (EuclideanIdeal.embedding K z,localEmbedding D.prime z)
  let W := fieldPairPosition D g hQ L p T
  have hW : MeasurableSet W := fieldPairSupport_measurable D g hQ L p T
  have hpre : Set.preimage e (overlapSet W (e d)) =
      overlapSet (fieldPairWindow D g hQ L p hc n0 T h) d := by
    ext x
    change And (Membership.mem W (e x)) (Membership.mem W (e x + e d)) <->
      And (Membership.mem W (e x)) (Membership.mem W (e (x+d)))
    rw [map_add]
  have hO : MeasurableSet (overlapSet W (e d)) :=
    hW.inter (hW.preimage (measurable_id.add_const (e d)))
  rw [<- hpre,(witnessNormalizedCoordinates_measurePreserving hc D n0 h).measure_preimage
    hO.nullMeasurableSet]
  refine Exists.elim (fieldPairCoordinates_period D g hQ hc n0 n z hz hv) ?_
  intro a ha
  have hfin : (e d).2 = fun s => (fieldPairSteps D g hQ s).step (n s) (a s) := ha
  refine fieldPairOverlap_equal D g hQ L p (e d)
    (allocatedMixedStep g (witnessPairHaar D) (fieldPairBalls D g hQ)
      (fieldPairSteps D g hQ) (RealPlaceIndex F)
      (elementDifferenceLog c z-h,fun i => (n i,witnessUnitDirection D i))) ?_ ?_ ?_ ?_ ?_ T
  . intro i
    change Norm.norm ((EuclideanIdeal.tensorCoordinates K (relativePlaceGrouping c hc)
      (EuclideanIdeal.deformation K (reciprocalLogScale c hc h) (EuclideanIdeal.embedding K z))).1 i) =
        Norm.norm (1:Complex)
    rw [EuclideanIdeal.tensorCoordinates_singleton,norm_one]
    exact reciprocal_compact_modulus c hc h hz i
  . intro j
    change Norm.norm (((EuclideanIdeal.tensorCoordinates K (relativePlaceGrouping c hc)
      (EuclideanIdeal.deformation K (reciprocalLogScale c hc h) (EuclideanIdeal.embedding K z))).2 j).1) =
        Norm.norm (Real.exp ((elementDifferenceLog c z-h) j) : Complex)
    rw [EuclideanIdeal.tensorCoordinates_pair_fst,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact reciprocal_first_modulus c hc h hz j
  . intro j
    change Norm.norm (((EuclideanIdeal.tensorCoordinates K (relativePlaceGrouping c hc)
      (EuclideanIdeal.deformation K (reciprocalLogScale c hc h) (EuclideanIdeal.embedding K z))).2 j).2) =
        Norm.norm (Real.exp (-((elementDifferenceLog c z-h) j)) : Complex)
    rw [EuclideanIdeal.tensorCoordinates_pair_snd,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact reciprocal_second_modulus c hc h hz j
  . intro s
    rw [hfin]
    change intValuation (WitnessLocalType D s) (uniformizer (WitnessLocalType D s) ^ (n s)*(a s : WitnessLocalType D s)) =
      intValuation (WitnessLocalType D s) (uniformizer (WitnessLocalType D s) ^ (n s)*1)
    rw [map_mul, (a s).property, mul_one, mul_one]
  . intro s
    rw [hfin]
    change intValuation (WitnessLocalType D s) (uniformizer (WitnessLocalType D s) ^ (-(n s))*Inv.inv (a s : WitnessLocalType D s)) =
      intValuation (WitnessLocalType D s) (uniformizer (WitnessLocalType D s) ^ (-(n s))*Inv.inv 1)
    simp [map_mul,(a s).property]

#print axioms fieldPairWindow_transport
end OddLayers
