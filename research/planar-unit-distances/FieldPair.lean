import UnitDistance.SIntegerMixedCoordinates
import UnitDistance.SIntegerMixedOverlap
import MixedVolume

/-! Specialize the actual ball systems at the selected completions
to the integer norms on the allocated grids. -/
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

noncomputable def fieldPairBalls
    (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q) (i : S) :
    BallSystem (WitnessLocalType D i) (witnessPairHaar D i) (g i).q where
  ball := ValuedHaar.ball _
  mono := ValuedHaar.ball_mono _
  measurable := ValuedHaar.ball_measurable _
  volume a := by
    refine (ValuedHaar.normalizedHaar_ball ((D.prime (i,false)).adicCompletion K) a).trans ?_
    rw [Local.AdicResidue.residueCard_eq_absNorm,hQ]

noncomputable def fieldPairSteps (i : S) :
    (fieldPairBalls D g hQ i).ReciprocalSteps (ValuationOneUnits (WitnessLocalType D i)) where
  step := (reciprocalSteps (WitnessLocalType D i)).step
  fst_mem := (reciprocalSteps (WitnessLocalType D i)).fst_mem
  snd_mem := (reciprocalSteps (WitnessLocalType D i)).snd_mem

theorem fieldPairSteps_measurable (i : S) (n : Int) :
    Measurable ((fieldPairSteps D g hQ i).step n) :=
  ValuedHaar.reciprocalSteps_measurable (WitnessLocalType D i) n

noncomputable def fieldPairReference (n : S -> Int) (x : LocalProduct D.prime) :
    PairedLocalProduct D :=
  pairedCoordinates D (referenceRescaling D n x)

theorem fieldPairReference_preserving (n : S -> Int) :
    MeasurePreserving (fieldPairReference D n) (localProductHaar D.prime) (pairedLocalHaar D) :=
  (pairedCoordinates_measurePreserving D).comp (referenceRescaling_measurePreserving D n)

#print axioms fieldPairSteps_measurable
#print axioms fieldPairReference_preserving
end OddLayers
