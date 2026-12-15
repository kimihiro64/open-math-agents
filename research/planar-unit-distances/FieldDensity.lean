import FieldModel
import UnitDistance.SIntegerWitnessAmbient
import UnitDistance.RelativeArithmeticAmplitude

/-! Geometric transfer for arbitrary bounded allocations. Only the two
logarithmic budgets and the variance bound remain at the arithmetic level. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1800000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.Witness
variable (L p : PairPlaceIndex F -> Real)
open NumberField.Units
open UnitDistance.NumberFieldAnalysis Real

include D hQ in
theorem allocated_graph_density (hc : Not (c = 1)) (hun : FiniteUnramified F K)
    (hd : Real.log (rootDiscriminant F) <= 6)
    {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q)
    (hH : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H))
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (hr : 0 < nrRealPlaces F) {r : Real} (hr0 : 0 < r)
    (hv : 8*allocatedMixedVariance g (RealPlaceIndex F) L p <= r^2)
    (x z : Real)
    (hx : log (allocatedMixedMass g (RealPlaceIndex F) L p) +
      (allocatedMixedCountMean g (RealPlaceIndex F) L p + r) <= x + log (arithmeticCovolume K))
    (hz : z + log (arithmeticCovolume K) <= log (relativeUnitMass c) +
      log (allocatedMixedOverlap g (RealPlaceIndex F) L) +
        2*(allocatedMixedMean g (RealPlaceIndex F) L-r)) :
    geometric_density_bound x z := by
  letI := differenceLattice_discrete c hc
  letI := differenceLattice_isZLattice c hc
  letI : Fintype (torsion K) := Fintype.ofFinite _
  letI := diagonalSIntegers_vaddInvariant D.prime
  letI : VAddInvariantMeasure (differenceLattice c) (PairPlaceIndex F -> Real) volume :=
    (inferInstance : VAddInvariantMeasure (differenceLattice c).toAddSubgroup _ volume)
  let T := allocatedMixedCountMean g (RealPlaceIndex F) L p + r
  let X := allocatedMixedMass g (RealPlaceIndex F) L p
  let Z := allocatedMixedOverlap g (RealPlaceIndex F) L
  let m := allocatedMixedMean g (RealPlaceIndex F) L
  let W := fieldPairWindow D g hQ L p hc 0 T 0
  let mu := witnessPairHaar D
  let B := fieldPairBalls D g hQ
  let U := fieldPairSteps D g hQ
  let a := witnessUnitDirection D
  have hs := fieldPairSteps_measurable D g hQ
  have hsel := allocated_label_selection g mu B U L p (RealPlaceIndex F) hb hq hs a hL hp hr0 hv
  have hw := allocated_mixed_volume g mu B L p (RealPlaceIndex F) hb hq hp T
  have he : semiLocalHaar D.prime W =
      mixedPositionMeasure mu (fieldPairPosition D g hQ L p T) :=
    fieldPairWindow_volume D g hQ L p hc 0 T 0
  have hX : 0 < X := mul_pos (allocated_tensor_positive_mass L p (RealPlaceIndex F) hp)
    (allocated_shell_joint g mu B U (fun i => Measure.dirac (a i)) hb hq hs).pos
  have hZ : 0 < Z := (allocated_mixed_joint g mu B U
    (fun i => Measure.dirac (a i)) L p (RealPlaceIndex F) hb hq hs hL).pos
  have hC : 0 < arithmeticCovolume K := arithmeticCovolume_pos
  refine Exists.elim hsel.2.2 ?_
  intro A hsum
  let phi := fun n : A => fieldPairOverlap D g hQ L p T n.val
  refine Exists.elim (allocated_weighted_model D g hQ L p hc hun hd hb hq hH hL hp hu hr A T) ?_
  intro model hweight
  refine window_density_lower volume (relativeLogDomain c hc) (relativeLogDomain_fundamental c hc)
    (relativeLogDomain_finite c hc) (relativeLogDomain_positive c hc)
    (diagonalSIntegers D.prime) (semiLocalHaar D.prime)
    (productDomain D.prime 0) (productDomain_fundamental D.prime
      (fun _ _ h => D.distinct (congrArg (fun t => t.asIdeal) h)) 0)
    (productDomain_finite D.prime 0) W phi T model
    (by rw [he]; exact hsel.1) (by rw [he]; exact hw.1)
    (fun n => allocated_label_measurable g mu B U L p (RealPlaceIndex F) hs a T n.val)
    (fun n => hsel.2.1 n.val)
    X (arithmeticCovolume K) (1/4*Z*exp (2*(m-r))) x z hX hC (by positivity)
    ?_ ?_ ?_ ?_ ?_
  . exact le_trans hsum.le (le_of_eq (Finset.sum_attach A
      (fun n => (lintegral volume (fieldPairOverlap D g hQ L p T n)).toReal)).symm)
  . rw [he]
    exact hw.2
  . intro n h t
    simpa only [X,arithmeticCovolume,absoluteDiscriminant_eq_abs,one_div] using hweight n h t
  . change log X + T <= x + log (arithmeticCovolume K) at hx
    have h := exp_le_exp.mpr hx
    rwa [exp_add,exp_log hX,exp_add x,exp_log hC] at h
  . change z + log (arithmeticCovolume K) <= log (relativeUnitMass c) + log Z + 2*(m-r) at hz
    have h := exp_le_exp.mpr hz
    rw [exp_add,exp_log hC,exp_add,exp_add,exp_log (relativeUnitMass_pos c hc),exp_log hZ] at h
    apply le_trans h
    rw [relativeUnitMass,relativeMassDenominator_eq_classQuotient,torsionOrder,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,relativeLogDomain_volumeReal]
    exact le_of_eq (by ring)

#print axioms allocated_graph_density
end OddLayers
