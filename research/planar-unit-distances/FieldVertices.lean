import FieldWindow
import WindowVertices

/-! Control of every finite collection of diagonal points in a window,
and existence of a finite vertex set with the exact membership test. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1100000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.Witness
variable (L p : PairPlaceIndex F -> Real)

open UnitDistance.NumberFieldAnalysis UnitDistance.EuclideanIdeal

theorem fieldPairVertices_sum (hc : Not (c = 1)) (hun : FiniteUnramified F K)
    (hd : Real.log (rootDiscriminant F) <= 6)
    {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q)
    (hH : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H))
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (n : S -> Int) (T : Real) (h : PairPlaceIndex F -> Real)
    (r : Prod (Space K) (LocalProduct D.prime))
    (s : Finset (diagonalSIntegers D.prime))
    (hs : forall l, Membership.mem s l ->
      Membership.mem (fieldPairWindow D g hQ L p hc n T h) (l.val+r)) :
    s.sum (fun l => Real.exp (-fieldPairEnergy D g hQ L p hc n h (l.val+r))) <=
    2 * allocatedMixedMass g (RealPlaceIndex F) L p /
        ((1/2)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real))) := by
  have hw := fieldPairWeight_bound D g hQ hc hun hd hb hq hH L p hL hp hu n h r.1 r.2
    (s.map (diagonalEmbeddingEquiv D.prime).symm.toEmbedding)
  rw [Finset.sum_map] at hw
  refine le_trans (le_of_eq ?_) hw
  apply Finset.sum_congr rfl
  intro l hl
  let z := witnessNormalizedCoordinates hc D n h (l.val+r)
  have hx : Membership.mem (allocatedMixedSupport g (witnessPairHaar D) (fieldPairBalls D g hQ)
      (RealPlaceIndex F) (PairPlaceIndex F)) z := (hs l hl).1
  have ha := congrFun (allocated_mixed_count_weight g (witnessPairHaar D)
    (fieldPairBalls D g hQ) L p (RealPlaceIndex F) hb hq) z
  rw [Set.indicator_of_mem hx] at ha
  refine ha.trans ?_
  have he := congrArg Subtype.val ((diagonalEmbeddingEquiv D.prime).apply_symm_apply l)
  change diagonalEmbedding D.prime ((diagonalEmbeddingEquiv D.prime).symm l) = l.val at he
  unfold z
  rw [<- he]
  change allocatedFieldProfile K (relativePlaceGrouping c hc) L p
    (deformation K (reciprocalLogScale c hc h)
      (embedding K ((diagonalEmbeddingEquiv D.prime).symm l).val+r.1)) * _ = _
  rw [add_comm (embedding K ((diagonalEmbeddingEquiv D.prime).symm l).val) r.1]
  rfl

theorem fieldPairVertices_exists (hc : Not (c = 1)) (hun : FiniteUnramified F K)
    (hd : Real.log (rootDiscriminant F) <= 6)
    {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q)
    (hH : 8*(Module.finrank Rat F:Real) < Finset.univ.sum (fun i => (g i).H))
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) (hu : forall j, p j <= 2)
    (n : S -> Int) (T : Real) (h : PairPlaceIndex F -> Real)
    (r : Prod (Space K) (LocalProduct D.prime)) :
    exists s : Finset (diagonalSIntegers D.prime),
      And (forall l, Membership.mem s l <->
        Membership.mem (fieldPairWindow D g hQ L p hc n T h) (l.val+r))
      (s.sum (fun l => Real.exp (-fieldPairEnergy D g hQ L p hc n h (l.val+r))) <=
        2 * allocatedMixedMass g (RealPlaceIndex F) L p /
        ((1/2)^nrComplexPlaces K * Real.sqrt (abs (discr K : Real)))) :=
  window_vertex_selection
    {l : diagonalSIntegers D.prime |
      Membership.mem (fieldPairWindow D g hQ L p hc n T h) (l.val+r)}
    (fun l => fieldPairEnergy D g hQ L p hc n h (l.val+r)) T _
    (fun _ hx => hx.2) (fieldPairVertices_sum D g hQ L p hc hun hd hb hq hH hL hp hu n T h r)

#print axioms fieldPairVertices_exists
end OddLayers
