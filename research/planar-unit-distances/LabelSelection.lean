import LabelProfile

/-! A finite family of labels with enough overlap for the density
estimate. The loss is exactly the buffer left in the model bound. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 2400000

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

theorem allocated_label_selection (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hs : forall i n, Measurable ((S i).step n)) (a : forall i, U i)
    (hL : forall j, 15/2 <= L j) (hp : forall j, 1 < p j) {r : Real} (hr : 0 < r)
    (hlarge : 8*allocatedMixedVariance g J L p <= r^2) :
    let T := allocatedMixedCountMean g J L p + r
    let phi := allocatedLabelProfile g mu B S L p J a T
    let W := supportedWindow (allocatedMixedSupport g mu B J K) (allocatedMixedCount g mu B L p) T
    And (Not (mixedPositionMeasure mu W = 0))
      (And (forall n, Not (lintegral volume (phi n) = Top.top))
        (exists s : Finset (I -> Int),
          (1/4) * allocatedMixedOverlap g J L * exp (2*(allocatedMixedMean g J L-r)) <
            s.sum (fun n => (lintegral volume (phi n)).toReal))) := by
  let nu0 := fun i => Measure.dirac (a i)
  have h := allocated_mixed_concentration g mu B S nu0 L p J hb hq hs hL hp hr hlarge
  have hz := (allocated_mixed_joint g mu B S nu0 L p J hb hq hs hL).pos
  dsimp only [nu0] at h
  rw [allocated_label_weighted_sum g mu B S L p J hs a] at h
  refine And.intro h.2.1 (And.intro (ENNReal.ne_top_of_tsum_ne_top h.1)
    (finite_partial_mass _ h.1 _ ?_))
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num : (1:Real)/4 < 1/2) hz) (exp_pos _)) h.2.2

#print axioms allocated_label_selection
end OddLayers
