import FieldOverlap
import UnitDistance.SIntegerReferenceSteps

/-! Use an arbitrary finite subset of the valuation labels. Restricting
to a single relative class retains injectivity on all torsion and log shifts. -/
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

noncomputable def allocatedLabelClass (A : Finset (S -> Int)) (n : A) :
    RelativeClassQuotient (F := F) (K := K) :=
  signedChoiceClass D n.val

noncomputable def allocatedStep (hc : Not (c = 1)) (hr : 0 < nrRealPlaces F)
    (A : Finset (S -> Int)) (n0 n : A) (t : torsion K) (l : differenceLattice c) :
    diagonalSIntegers D.prime :=
  if hn : allocatedLabelClass D A n = allocatedLabelClass D A n0 then
    signedReferenceLatticeStep hc hr D n0.val (Subtype.mk n.val hn) t l else 0

noncomputable def allocatedLogShift (hc : Not (c = 1))
    (A : Finset (S -> Int)) (n0 n : A) : PairPlaceIndex F -> Real :=
  if hn : allocatedLabelClass D A n = allocatedLabelClass D A n0 then
    elementDifferenceLog c (signedReferenceGenerator hc D n0.val (Subtype.mk n.val hn) : K) else 0

variable [Fintype (torsion K)]

theorem allocated_step_injective (hc : Not (c = 1)) (hr : 0 < nrRealPlaces F)
    (A : Finset (S -> Int)) (n0 : A) (cutoff : Finset (differenceLattice c)) :
    Set.InjOn (fun w : Prod (Prod A (torsion K)) (differenceLattice c) =>
      allocatedStep D hc hr A n0 w.1.1 w.1.2 w.2)
      ((SProd.sprod (SProd.sprod
        (Finset.univ.filter (fun n => allocatedLabelClass D A n = allocatedLabelClass D A n0))
        (Finset.univ : Finset (torsion K))) cutoff) : Set _) := by
  intro w hw w' hw' he
  have hn : allocatedLabelClass D A w.1.1 = allocatedLabelClass D A n0 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hw).1).1).2
  have hn' : allocatedLabelClass D A w'.1.1 = allocatedLabelClass D A n0 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hw').1).1).2
  change allocatedStep D hc hr A n0 w.1.1 w.1.2 w.2 =
    allocatedStep D hc hr A n0 w'.1.1 w'.1.2 w'.2 at he
  simp only [allocatedStep,dite_eq_left hn,dite_eq_left hn'] at he
  have hi : (((Subtype.mk w.1.1.val hn : SignedReferenceFiber D n0.val),w.1.2),w.2) =
      (((Subtype.mk w'.1.1.val hn' : SignedReferenceFiber D n0.val),w'.1.2),w'.2) :=
    signedReferenceLatticeStep_injective hc hr D n0.val he
  have h1 := congrArg (fun x => x.1.1.val) hi
  have h2 := congrArg (fun x => x.1.2) hi
  have h3 := congrArg Prod.snd hi
  exact Prod.ext (Prod.ext (Subtype.ext h1) h2) h3

theorem allocated_step_overlap (hc : Not (c = 1)) (hr : 0 < nrRealPlaces F)
    (A : Finset (S -> Int)) (T : Real) (n0 n : A)
    (hn : allocatedLabelClass D A n = allocatedLabelClass D A n0)
    (h : PairPlaceIndex F -> Real) (t : torsion K) (l : differenceLattice c) :
    semiLocalHaar D.prime (overlapSet (fieldPairWindow D g hQ L p hc n0.val T h)
      (allocatedStep D hc hr A n0 n t l : Prod (EuclideanIdeal.Space K) (LocalProduct D.prime))) =
        fieldPairOverlap D g hQ L p T n.val (allocatedLogShift D hc A n0 n - VAdd.vadd l h) := by
  rw [allocatedStep, dite_eq_left hn, signedReferenceLatticeStep_coe,
    fieldPairWindow_transport D g hQ L p hc n0.val n.val h T _
      (signedReferenceEnumeratedPoint_norm hc hr D n0.val (Subtype.mk n.val hn) t l)
      (signedReferenceEnumeratedPoint_first_valuation hc hr D n0.val (Subtype.mk n.val hn) t l),
    signedReferenceEnumeratedPoint_log, allocatedLogShift, dite_eq_left hn]
  congr 1
  change _ - (l : PairPlaceIndex F -> Real) - h = _ - ((l : PairPlaceIndex F -> Real)+h)
  abel

#print axioms allocated_step_injective
#print axioms allocated_step_overlap
end OddLayers
