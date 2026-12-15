import LabelMass
import MixedLog

/-! Canonical valuation labels for general grids. Restricting the
unit measure to a point leaves the Haar formulas unchanged. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3100000

variable {I : Type*} [Fintype I] {G U : I -> Type*}
  [forall i, AddCommGroup (G i)] [forall i, TopologicalSpace (G i)]
  [forall i, IsTopologicalAddGroup (G i)] [forall i, SecondCountableTopology (G i)]
  [forall i, MeasurableSpace (G i)] [forall i, BorelSpace (G i)]
  [forall i, MeasurableSpace (U i)] (g : I -> Grid) (mu : forall i, Measure (G i))
  [forall i, SigmaFinite (mu i)] [forall i, (mu i).IsAddRightInvariant]
  [forall i, (mu i).IsAddLeftInvariant] [forall i, (mu i).IsNegInvariant]
  (B : forall i, BallSystem (G i) (mu i) (g i).q)
  (S : forall i, (B i).ReciprocalSteps (U i))
  (nu : forall i, Measure (U i)) [forall i, IsProbabilityMeasure (nu i)]
variable {J K : Type*} [Fintype J] [Fintype K] (L p : K -> Real)

noncomputable def allocatedLabelProfile (J : Type*) [Fintype J]
    (a : forall i, U i) (T : Real) (n : I -> Int) (u : K -> Real) :=
  let W := supportedWindow (allocatedMixedSupport g mu B J K)
    (allocatedMixedCount g mu B L p) T
  mixedPositionMeasure mu (overlapSet W (allocatedMixedStep g mu B S J
    (u, fun i => (n i,a i))))

theorem allocated_label_measurable (J : Type*) [Fintype J]
    (hs : forall i n, Measurable ((S i).step n)) (a : forall i, U i) (T : Real) (n : I -> Int) :
    Measurable (allocatedLabelProfile g mu B S L p J a T n) := by
  have hm := allocated_mixed_step_measurable g mu B S J K hs
  have hw := measurableSet_supportedWindow (allocated_mixed_support_measurable g mu B J K)
    (allocated_mixed_count_measurable g mu B L p J) T
  exact (measurable_overlap_volume (mixedPositionMeasure mu) _ hw _ hm).comp
    (measurable_id.prodMk (measurable_const (a := fun i => (n i,a i))))

theorem allocated_mixed_compactSupport (J : Type*) [Fintype J]
    (hp : forall j, 1 < p j) (a : forall i, U i) (T : Real) (n : I -> Int) :
    HasCompactSupport (allocatedLabelProfile g mu B S L p J a T n) :=
  allocated_mixed_log_support g mu B L p J hp T
    (allocatedFiniteStep g mu B S (fun i => (n i,a i))) (mixedPositionMeasure mu)

theorem allocated_label_weighted_sum (J : Type*) [Fintype J]
    (hs : forall i n, Measurable ((S i).step n)) (a : forall i, U i) (T : Real) :
    supportedWindowOverlap
      (mixedDisplacementMeasure (fun i => Measure.dirac (a i)))
      (mixedPositionMeasure mu) (allocatedMixedStep g mu B S J)
      (allocatedMixedSupport g mu B J K) (allocatedMixedCount g mu B L p) T =
      tsum (fun n => lintegral volume (allocatedLabelProfile g mu B S L p J a T n)) := by
  have hm := allocated_mixed_step_measurable g mu B S J K hs
  have hw := measurableSet_supportedWindow (allocated_mixed_support_measurable g mu B J K)
    (allocated_mixed_count_measurable g mu B L p J) T
  exact allocated_label_integral (volume : Measure (K -> Real)) a _
    (measurable_overlap_volume (mixedPositionMeasure mu) _ hw _ hm)

#print axioms allocated_mixed_compactSupport
#print axioms allocated_label_weighted_sum
end OddLayers
