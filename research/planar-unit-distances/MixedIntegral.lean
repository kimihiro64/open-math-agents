import JointMixed
import MixedWindow

/-! Concentration bound for the actual overlap integral of the
counting window. The two energy functions can vary by coordinate. -/

namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3600000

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

theorem allocated_mixed_concentration (J : Type*) [Fintype J] {b : I -> Bounds}
    (hb : forall i, bounded (g i) (b i)) (hq : forall i, 2 <= (g i).q)
    (hs : forall i n, Measurable ((S i).step n)) (hL : forall j, 15/2 <= L j)
    (hp : forall j, 1 < p j) {r : Real} (hr : 0 < r)
    (hlarge : 8*allocatedMixedVariance g J L p <= r^2) :
    let D := allocatedMixedStep g mu B S J (K := K)
    let R := allocatedMixedSupport g mu B J K
    let P := allocatedMixedCount g mu B L p (J := J)
    let T := allocatedMixedCountMean g J L p + r
    let V := supportedWindowOverlap (mixedDisplacementMeasure nu) (mixedPositionMeasure mu) D R P T
    And (Not (V = Top.top))
      (And (Not (mixedPositionMeasure mu (supportedWindow R P T) = 0))
        (1/2 * allocatedMixedOverlap g J L * exp (2*(allocatedMixedMean g J L-r)) <= V.toReal)) := by
  have h := allocated_mixed_joint g mu B S nu L p J hb hq hs hL
  have hd := allocated_mixed_step_measurable g mu B S J K hs
  have hR := allocated_mixed_support_measurable g mu B J K
  have he := allocated_mixed_energy_measurable g mu B L J
  have hm := allocated_mixed_count_measurable g mu B L p J
  refine Exists.elim (allocated_energy_gap g mu B L p J hp) ?_
  intro C hc
  have hf := mixed_overlap_integrable (mixedDisplacementMeasure nu) (mixedPositionMeasure mu)
    _ hd _ hR _ _ he hm (allocatedMixedCountMean g J L p+r*1) C hc h.integrable
  have hlo := overlap_density_cost (mixedDisplacementMeasure nu) (mixedPositionMeasure mu)
    _ hd _ hR _ _ hm h.pos h.integrable h.mass hr zero_lt_one
    (by simpa only [mul_one] using hlarge) h.edge h.count hf
  simp only [mul_one] at hf hlo
  have hz : 0 < 1/2 * allocatedMixedOverlap g J L * exp (2*(allocatedMixedMean g J L-r)) :=
    mul_pos (mul_pos (by norm_num) h.pos) (exp_pos _)
  refine And.intro hf (And.intro ?_ hlo)
  exact window_measure_ne_zero_of_overlap_pos (mixedDisplacementMeasure nu)
    (mixedPositionMeasure mu) _ (allocatedMixedStep g mu B S J (K := K))
    (lt_of_lt_of_le hz hlo)

#print axioms allocated_mixed_concentration
end OddLayers
