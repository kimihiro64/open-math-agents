import FieldLabel
import FieldVertices
import WindowModel
import UnitDistance.RelativeUnitFundamentalDomain

/-! Assemble the weighted model with the chosen finite set of labels.
The energy cutoff for vertices and the overlap profile are independent. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1300000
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
open UnitDistance.NumberFieldAnalysis UnitDistance.EuclideanIdeal
variable [Fintype (torsion K)]

theorem allocated_weighted_model (hc : Not (c = 1)) (hun : FiniteUnramified F K)
    (hd : Real.log (rootDiscriminant F) <= 6)
    {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q)
    (hH : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H))
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (hr : 0 < nrRealPlaces F) (A : Finset (S -> Int)) (T : Real) :
    exists m : WeightedWindowModel (G := differenceLattice c) (Torsion := torsion K)
      (C := RelativeClassQuotient (F := F) (K := K))
      (relativeLogDomain c hc) (diagonalSIntegers D.prime) (semiLocalHaar D.prime)
      (fieldPairWindow D g hQ L p hc 0 T 0) (fun n : A => fieldPairOverlap D g hQ L p T n.val) T,
    forall (n0 : A) (h : PairPlaceIndex F -> Real) (r : Prod (Space K) (LocalProduct D.prime)),
      (m.vertices n0 (h,r)).sum (fun l => Real.exp (-m.energy n0 h (l.val+r))) <=
        2 * allocatedMixedMass g (RealPlaceIndex F) L p /
        ((1/2)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real))) := by
  refine Exists.elim (relativeLogDomain_finite_cutoff c hc
    (fun n : A => fieldPairOverlap D g hQ L p T n.val)
    (fun n => allocated_mixed_compactSupport g (witnessPairHaar D) (fieldPairBalls D g hQ)
      (fieldPairSteps D g hQ) L p (RealPlaceIndex F) hp (witnessUnitDirection D) T n.val)
    (allocatedLogShift D hc A)) ?_
  intro cutoff hcutoff
  refine Exists.elim (exists_sIntegerPlaneProjection c hc hr D.prime) ?_
  intro plane hplane
  choose V hV using fun (n : A) h r =>
    fieldPairVertices_exists D g hQ L p hc hun hd hb hq hH hL hp hu n.val T h r
  refine Exists.intro {
    classOf := allocatedLabelClass D A
    cutoff := cutoff
    window := fun n h => fieldPairWindow D g hQ L p hc n.val T h
    measurable_window := fun n => fieldPairWindow_measurable_family D g hQ L p hc n.val T
    volume_eq := fun n h => (fieldPairWindow_volume D g hQ L p hc n.val T h).trans
      (fieldPairWindow_volume D g hQ L p hc 0 T 0).symm
    vertices := fun n w => V n w.1 w.2
    membership := fun n h r l => (hV n h r).1 l
    step := allocatedStep D hc hr A
    step_injective := fun n => allocated_step_injective D hc hr A n cutoff
    logShift := allocatedLogShift D hc A
    overlap_eq := fun n0 h _ n hn t l _ => allocated_step_overlap D g hQ L p hc hr A T n0 n hn h t l
    omitted_overlap := fun n0 h hh n _ l hl => hcutoff n0 n h hh l hl
    plane := plane
    plane_injective := hplane.1
    unit_step := ?_
    energy := fun n => fieldPairEnergy D g hQ L p hc n.val
    energy_le := fun _ _ _ hx => hx.2
    } ?_
  . intro n0 n hn t l _
    rw [allocatedStep,dite_eq_left hn]
    exact hplane.2 _ (signedReferenceEnumeratedPoint_norm hc hr D n0.val (Subtype.mk n.val hn) t l)
  . exact fun n h r => (hV n h r).2

#print axioms allocated_weighted_model
end OddLayers
