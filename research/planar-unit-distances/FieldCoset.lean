import FieldRescale
import UnitDistance.IdealRootDiscriminant
import UnitDistance.RelativeClassNumber

/-! A bound uniform in the reference prime label, the deformation,
the translate and the finite set of S-integers. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 3800000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)

open UnitDistance.NumberFieldAnalysis UnitDistance.EuclideanIdeal
attribute [local instance] UnitDistance.RelativeUnits.localMeasurableSpace
  UnitDistance.RelativeUnits.localBorelSpace

include hQ in
theorem fieldPairPeriod_rate (hq : forall i, 2 <= (g i).q) (n : S -> Int)
    (h : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H)) :
    8 < logarithmicIdealDensity K (periodIdeal D.prime (fieldPairPeriod g n)) := by
  have hp : 0 < (Module.finrank Rat F:Real) := Nat.cast_pos.mpr Module.finrank_pos
  rw [fieldPairPeriod_density D g hQ hq,
    nrComplexPlaces_eq_base_degree K F (Algebra.IsQuadraticExtension.finrank_eq_two F K)]
  field_simp <;> exact h

theorem fieldPairWeight_bound (hc : Not (c = 1)) (hun : FiniteUnramified F K)
    (hd : Real.log (rootDiscriminant F) <= 6)
    {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q)
    (hH : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H))
    (L p : PairPlaceIndex F -> Real)
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (n : S -> Int) (h : PairPlaceIndex F -> Real) (r : Space K)
    (t : LocalProduct D.prime) (s : Finset ((Set.range D.prime).integer K)) :
    s.sum (fun x => allocatedFieldProfile K (relativePlaceGrouping c hc) L p
      (deformation K (reciprocalLogScale c hc h) (r+embedding K x.val)) *
      fieldPairFiniteWeight D g hQ n (localEmbedding D.prime x.val + t)) <=
      2 * allocatedMixedMass g (RealPlaceIndex F) L p /
        ((1/2)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real))) := by
  have hd' : logarithmicRootDiscriminant K <= 6 := by
    rw [logarithmicRootDiscriminant_eq_base F K hun]
    exact hd
  have ht := allocated_sinteger_sum K (relativePlaceGrouping c hc) L p hL hp hu D.prime
    (primePair_injective D) (fieldPairPeriod g n) (fieldPairPeriod_rate D g hQ hq n hH)
    hd' (fieldPairFiniteWeight D g hQ n)
    (fieldPairWeight_nonneg D g hQ hb hq n) (fieldPairWeight_integrable D g hQ hq n)
    (fun _ hz => fieldPairWeight_period D g hQ n hz)
    (reciprocalLogScale c hc h) (sum_reciprocalLogScale c hc h) r t s
  rw [fieldPairWeight_integral D g hQ hq n,mul_assoc 2] at ht
  exact ht

#print axioms fieldPairWeight_bound
end OddLayers
