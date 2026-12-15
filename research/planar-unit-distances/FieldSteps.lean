import FieldPair
import UnitDistance.SIntegerReferenceFiniteSteps

/-! Lift a signed valuation label through the actual allocated step system.
The original reference calculation uses a fixed table of norms. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1000000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.RelativeCompletion

theorem fieldPairCoordinates_period (hc : Not (c = 1))
    (n0 n : S -> Int) (z : K) (hz : Algebra.norm F z = 1)
    (hv : forall s, (D.prime (s,false)).valuation K z = WithZero.exp (-(n s-n0 s))) :
    Exists fun u : (s : S) -> ValuationOneUnits ((D.prime (s,false)).adicCompletion K) =>
      pairedCoordinates D (referenceRescaling D n0 (localEmbedding D.prime z)) =
        fun s => (fieldPairSteps D g hQ s).step (n s) (u s) := by
  have hs (s : S) := normOne_eq_reciprocalStep_of_valuation c hc
    (D.prime (s,false)) (D.prime (s,true)) (D.partner s) z hz (n s-n0 s) (hv s)
  choose u hu using hs
  refine Exists.intro u ?_
  rw [pairedCoordinates_referenceRescaling]
  funext s
  change reciprocalRescaling ((D.prime (s,false)).adicCompletion K) (n0 s)
    (pairCoordinates c (D.prime (s,false)) (D.prime (s,true)) (D.partner s)
      (algebraMap K ((D.prime (s,false)).adicCompletion K) z,
       algebraMap K ((D.prime (s,true)).adicCompletion K) z)) = _
  rw [hu s, reciprocalRescaling_step]
  change (reciprocalSteps ((D.prime (s,false)).adicCompletion K)).step
    (n s-n0 s+n0 s) (u s) =
    (reciprocalSteps ((D.prime (s,false)).adicCompletion K)).step (n s) (u s)
  rw [sub_add_cancel]

#print axioms fieldPairCoordinates_period
end OddLayers
