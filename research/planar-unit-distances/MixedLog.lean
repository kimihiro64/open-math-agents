import MixedIntegral

/-! A reciprocal displacement with nonzero overlap lies in a
compact box of pair logarithms. No uniform bound on label ranges
or on the size of this box is needed. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 2900000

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

theorem allocated_mixed_pair_bound (hp : forall j, 1 < p j)
    (x : MixedPositionCoordinates J K G) (j : K) :
    planeEnergy_cost (exp (-(L j))) (x.1.2 j) <=
      allocatedMixedCount g mu B L p x +
        Finset.univ.sum (fun i => BallSystem.shellEnergyBound (g i).indexSet (g i).countWeight) := by
  have hr : 0 <= Finset.univ.sum (fun i : J => 2*realGaussian_energy (1/2000) (x.1.1 i)) := by
    apply Finset.sum_nonneg
    intro i _
    unfold realGaussian_energy
    positivity
  have h0 (i) := planeEnergy_nonneg (exp_pos (-(L i))) (x.1.2 i)
  have hc := Finset.single_le_sum (f := fun i => p i *
    planeEnergy_cost (exp (-(L i))) (x.1.2 i))
    (fun i _ => mul_nonneg (zero_le_one.trans (hp i).le) (h0 i)) (Finset.mem_univ j)
  have hn := le_mul_of_one_le_left (h0 j) (hp j).le
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (abs_le.mp (show abs ((B i).shellEnergy (g i).k (g i).indexSet (g i).countWeight (x.2 i)) <=
      BallSystem.shellEnergyBound (g i).indexSet (g i).countWeight by
      rw [<- Real.norm_eq_abs]
      exact (B i).shellEnergy_norm_le _ _ _ _)).1)
  rw [Finset.sum_neg_distrib] at hf
  unfold allocatedMixedCount allocatedPointEnergy allocatedFiniteCount
  linarith only [hr,hc,hn,hf]

theorem allocated_mixed_log_support (J : Type*) [Fintype J] (hp : forall j, 1 < p j)
    (T : Real) (v : forall i, Prod (G i) (G i))
    (rho : Measure (MixedPositionCoordinates J K G)) :
    let W := supportedWindow (allocatedMixedSupport g mu B J K)
      (allocatedMixedCount g mu B L p) T
    HasCompactSupport (fun u : K -> Real => rho (overlapSet W (tensorStep u,v))) := by
  let W := supportedWindow (allocatedMixedSupport g mu B J K)
    (allocatedMixedCount g mu B L p) T
  let C := Finset.univ.sum (fun i => BallSystem.shellEnergyBound (g i).indexSet (g i).countWeight)
  let R := fun j => log (4/exp (-(L j))) / 2 + T + C
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Set.Icc (fun j => -(R j)) R))
  intro u hu
  have hn : (overlapSet W (tensorStep u,v)).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro h
    apply hu
    change rho (overlapSet W (tensorStep u,v)) = 0
    rw [h,measure_empty]
  refine Exists.elim hn ?_
  intro x hx
  let y := x + (tensorStep u,v)
  have h1 : allocatedMixedCount g mu B L p x <= T := hx.1.2
  have h2 : allocatedMixedCount g mu B L p y <= T := hx.2.2
  have hx' (j : K) : abs (u j) <= R j := by
    have ha := planeEnergy_step (exp_pos (-(L j))) (u j) (x.1.2 j)
    change 2*abs (u j) <= log (4/exp (-(L j))) + planeEnergy_cost (exp (-(L j))) (x.1.2 j)
      + planeEnergy_cost (exp (-(L j))) (y.1.2 j) at ha
    unfold R C
    linarith only [ha,h1,h2,allocated_mixed_pair_bound g mu B L p hp x j,
      allocated_mixed_pair_bound g mu B L p hp y j]
  exact And.intro (fun j => (abs_le.mp (hx' j)).1) (fun j => (abs_le.mp (hx' j)).2)

#print axioms allocated_mixed_log_support
end OddLayers
