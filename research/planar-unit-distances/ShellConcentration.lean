import ShellCharges
import WindowLaw

/-! Endpoint exchange preserves the edge law for both observables.
The variance bound depends only on the finite table of coefficients. -/

namespace OddLayers
namespace Shell
open MeasureTheory UnitDistance UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 2700000

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {mu : Measure G} [SFinite mu] [mu.IsAddRightInvariant]
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem grid_energy_comp [mu.IsAddLeftInvariant] [mu.IsNegInvariant]
    {b : Bounds} (hb : bounded g b)
    (hq : 2 <= g.q) (hs : forall n, Measurable (S.step n)) (f : Prod Nat Nat -> Real) :
    let F := B.shellEnergy g.k g.indexSet f
    let step := fun d : Prod Int U => S.step d.1 d.2
    sufficient_window_data (B.shellOverlapLaw S nu g.k g.indexSet g.edgeWeight)
      (firstEnergy F) (secondEnergy F step)
      (-(g.indexSet.sum (fun x => g.pointMass x * Real.log (f x))) / total g.marks)
      ((BallSystem.shellEnergyBound g.indexSet f)^2) 1 := by
  let E := B.shellEnergy g.k g.indexSet g.edgeWeight
  let F := B.shellEnergy g.k g.indexSet f
  let step := fun d : Prod Int U => S.step d.1 d.2
  let law := B.shellOverlapLaw S nu g.k g.indexSet g.edgeWeight
  let W := B.shellProfile g.k g.indexSet g.edgeWeight
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have ht : 0 < (total g.marks:Real) := Nat.cast_pos.mpr hb.positive
  have hw : forall i, Membership.mem g.indexSet i -> 0 <= g.edgeWeight i :=
    fun i hi => (grid_cell_positive hb hq hi).1.le
  have hz : 0 < B.profileEnergy S nu W := by
    unfold W
    rw [grid_profile_energy B S nu hq]
    positivity
  letI : IsProbabilityMeasure law := B.shellOverlapLaw_probability S nu hp hs _ _ _ hw hz
  have hstep : Measurable step := B.reciprocalSteps_measurable S hs
  have hneg : forall z, Membership.mem (Function.support W) (-z) <->
      Membership.mem (Function.support W) z := by
    intro z
    change Not (W (-z.1,-z.2) = 0) <-> Not (W z = 0)
    unfold W
    rw [B.shellProfile_invariant Neg.neg Neg.neg (by intros; simp) (by intros; simp) _ _ _ z]
  have hsupp : MeasurableSet (Function.support W) :=
    measurableSet_support (B.shellProfile_measurable _ _ _)
  have hbase := endpointExchange_supported_measurePreserving (Measure.count.prod nu)
    (mu.prod mu) step hstep _ hsupp hneg
  have heven : forall z, E (-z) = E z := B.shellEnergy_neg _ _ _
  have htau : MeasurePreserving (endpointExchange step hstep) law law :=
    overlapLaw_symmetry _ (firstEnergy E) (secondEnergy E step) _ _ hbase
      (endpointExchange_firstEnergy step hstep E heven)
      (endpointExchange_secondEnergy step hstep E heven)
  have hF : Measurable F := B.shellEnergy_measurable _ _ _
  have hf : forall z, F (-z) = F z := B.shellEnergy_neg _ _ _
  have hmean : integral law (secondEnergy F step) = integral law (firstEnergy F) := by
    have h := htau.integral_comp' (firstEnergy F)
    simpa only [Function.comp_def,endpointExchange_firstEnergy step hstep F hf] using h
  have h2 : Measurable (fun z : Prod (Prod Int U) (Prod G G) => z.2 + step z.1) :=
    measurable_snd.add (hstep.comp measurable_fst)
  refine sufficient_window_data.mk (hF.comp measurable_snd) (hF.comp h2)
    (B.shellEnergy_comp_memLp law _ measurable_snd _ _ _ 2)
    (B.shellEnergy_comp_memLp law _ h2 _ _ _ 2)
    (grid_endpoint_charge B S nu hb hq hs f)
    (hmean.trans (grid_endpoint_charge B S nu hb hq hs f)) ?_ ?_
  . rw [mul_one]
    exact B.shellEnergy_comp_variance_le law _ measurable_snd _ _ _
  . rw [mul_one]
    exact B.shellEnergy_comp_variance_le law _ h2 _ _ _

#print axioms grid_energy_comp
end Shell
end OddLayers
