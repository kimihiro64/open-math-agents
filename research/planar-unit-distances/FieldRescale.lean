import FieldPeriod
import FieldWeight

/-! The actual CRT period acts on the two coordinates of each rescaled
shell through the ball of radius zero and the ball of index k. -/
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

open UnitDistance.RelativeCompletion

theorem fieldPairPeriod_mem (n : S -> Int) {z : LocalProduct D.prime}
    (hz : Membership.mem (finitePeriod D.prime (fieldPairPeriod g n)) z) (i : S) :
    And (Membership.mem (ValuedHaar.ball (WitnessLocalType D i) 0)
        (fieldPairReference D n z i).1)
      (Membership.mem (ValuedHaar.ball (WitnessLocalType D i) (g i).k)
        (fieldPairReference D n z i).2) := by
  have ha (t : Prod S Bool) :
      ValuedHaar.intValuation ((D.prime t).adicCompletion K) (z t) <=
        WithZero.exp (fieldPairScale g n t) := by
    rw [canonical_intValuation_eq]
    simpa only [fieldPairPeriod,neg_neg] using hz t
  rw [fieldPairReference,pairedCoordinates_referenceRescaling]
  constructor
  . change Membership.mem (ValuedHaar.ball (WitnessLocalType D i) 0)
      (uniformizerMul _ (n i) (z (i,false)))
    apply (uniformizerMul_mem_ball _ (n i) 0 _).mpr
    rw [zero_add]
    exact ha (i,false)
  . let e := completionInvolution c (D.prime (i,false)) (D.prime (i,true)) (D.partner i)
    let y := e.symm (z (i,true))
    change Membership.mem (ValuedHaar.ball (WitnessLocalType D i) (g i).k)
      (uniformizerMul _ (-(n i)) y)
    apply (uniformizerMul_mem_ball _ (-(n i)) _ _).mpr
    change ValuedHaar.intValuation ((D.prime (i,false)).adicCompletion K) y <=
      WithZero.exp (((g i).k:Int) + -(n i))
    have ht := completionInvolution_intValuation c (D.prime (i,false))
      (D.prime (i,true)) (D.partner i) y
    have hu : e y = z (i,true) := e.apply_symm_apply _
    change ValuedHaar.intValuation ((D.prime (i,true)).adicCompletion K) (e y) = _ at ht
    rw [hu] at ht
    rw [<- ht,<- sub_eq_add_neg]
    exact ha (i,true)

theorem fieldPairWeight_period (n : S -> Int) {z : LocalProduct D.prime}
    (hz : Membership.mem (finitePeriod D.prime (fieldPairPeriod g n)) z)
    (x : LocalProduct D.prime) :
    fieldPairFiniteWeight D g hQ n (x+z) = fieldPairFiniteWeight D g hQ n x := by
  have ht : fieldPairReference D n (x+z) = fieldPairReference D n x + fieldPairReference D n z := by
    simp only [fieldPairReference,map_add]
  unfold fieldPairFiniteWeight
  rw [ht]
  apply Finset.prod_congr rfl
  intro i _
  exact (fieldPairBalls D g hQ i).shellProfile_period (g i).k (g i).indexSet
    (g i).countWeight (fieldPairPeriod_mem D g n hz i) (fieldPairReference D n x i)

#print axioms fieldPairWeight_period
end OddLayers
