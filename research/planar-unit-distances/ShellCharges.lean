import ShellAverage
import ShellWeight

/-! Evaluate the mean of the logarithm of any second shell profile
under the actual edge law. -/
namespace OddLayers
namespace Shell
open Real MeasureTheory UnitDistance UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {mu : Measure G} [SFinite mu] [mu.IsAddRightInvariant]
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem grid_endpoint_charge {b : Bounds} (hb : bounded g b)
    (hq : 2 <= g.q) (hs : forall n, Measurable (S.step n)) (f : Prod Nat Nat -> Real) :
    integral (B.shellOverlapLaw S nu g.k g.indexSet g.edgeWeight)
      (fun z => B.shellEnergy g.k g.indexSet f z.2) =
      -(g.indexSet.sum (fun x => g.pointMass x * log (f x))) / total g.marks := by
  let E := B.shellEnergy g.k g.indexSet g.edgeWeight
  let step := fun d : Prod Int U => S.step d.1 d.2
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (total g.marks:Real) := Nat.cast_pos.mpr hb.positive
  have hw : forall i, Membership.mem g.indexSet i -> 0 <= g.edgeWeight i :=
    fun i hi => (grid_cell_positive hb hq hi).1.le
  have hz : 0 < B.profileEnergy S nu (B.shellProfile g.k g.indexSet g.edgeWeight) := by
    rw [grid_profile_energy B S nu hq]
    positivity
  have he : Measurable E := B.shellEnergy_measurable _ _ _
  have hx : Measurable (firstEnergy (D := Prod Int U) E) := he.comp measurable_snd
  have hy : Measurable (secondEnergy E step) :=
    he.comp (measurable_snd.add ((B.reciprocalSteps_measurable S hs).comp measurable_fst))
  refine Eq.trans (grid_weight_ratio ((Measure.count.prod nu).prod (mu.prod mu)) _
    (B.shellOverlap_support_measurable S hs _ _ _) _ _ _ hx hy
    (B.shellOverlap_indicator_exp S _ _ _ hw) _ hz
    (fun z => B.shellEnergy g.k g.indexSet f z.2)) ?_
  rw [grid_kernel_moment B S nu hq hs f,grid_profile_energy B S nu hq]
  simp only [mul_neg,Finset.sum_neg_distrib]
  field_simp

#print axioms grid_endpoint_charge
end Shell
end OddLayers
