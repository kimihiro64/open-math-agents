import MixedPosition

/-! Window support, measurability and a degree-dependent finite bound
on the difference between the two energies. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness UnitDistance.Local Shell
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {I : Type*} [Fintype I] {G U : I -> Type*}
  [forall i, AddCommGroup (G i)] [forall i, TopologicalSpace (G i)]
  [forall i, IsTopologicalAddGroup (G i)] [forall i, SecondCountableTopology (G i)]
  [forall i, MeasurableSpace (G i)] [forall i, BorelSpace (G i)]
  [forall i, MeasurableSpace (U i)] (g : I -> Grid) (mu : forall i, Measure (G i))
  (B : forall i, BallSystem (G i) (mu i) (g i).q)
  (S : forall i, (B i).ReciprocalSteps (U i))
variable {J K : Type*} [Fintype J] [Fintype K] (L p : K -> Real)

theorem allocated_mixed_step_measurable [forall i, SFinite (mu i)] (J K : Type*) [Fintype J] [Fintype K]
    (hs : forall i n, Measurable ((S i).step n)) :
    Measurable (allocatedMixedStep g mu B S J (K := K)) := by
  have hc : Continuous (tensorStep : (K -> Real) -> TensorCoordinates J K) :=
    continuous_tensorStep
  exact (hc.measurable.comp measurable_fst).prodMk
    (Measurable.of_eval (fun i => ((B i).reciprocalSteps_measurable (S i) (hs i)).comp
      ((measurable_pi_apply i).comp measurable_snd)))

theorem allocated_mixed_support_measurable (J K : Type*) [Fintype J] [Fintype K] :
    MeasurableSet (allocatedMixedSupport g mu B J K) := by
  unfold allocatedMixedSupport
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_support ((B i).shellProfile_measurable _ _ _)).preimage
    ((measurable_pi_apply i).comp measurable_snd)

theorem allocated_mixed_energy_measurable (J : Type*) [Fintype J] :
    Measurable (allocatedMixedEnergy g mu B L (J := J)) := by
  have he : Measurable (allocatedEdgeEnergy L (J := J)) := by
    unfold allocatedEdgeEnergy
    apply Measurable.add <;> apply Finset.measurable_sum <;> intro i hi
    . unfold realGaussian_energy
      fun_prop
    . unfold planeEnergy_cost powerOnePlane planeBase
      fun_prop
  exact (he.comp measurable_fst).add (Finset.measurable_sum _ (fun i _ =>
    ((B i).shellEnergy_measurable _ _ _).comp ((measurable_pi_apply i).comp measurable_snd)))

theorem allocated_mixed_count_measurable (J : Type*) [Fintype J] :
    Measurable (allocatedMixedCount g mu B L p (J := J)) := by
  have he : Measurable (allocatedPointEnergy L p (J := J)) := by
    unfold allocatedPointEnergy
    apply Measurable.add <;> apply Finset.measurable_sum <;> intro i hi
    . unfold realGaussian_energy
      fun_prop
    . unfold planeEnergy_cost powerOnePlane planeBase
      fun_prop
  exact (he.comp measurable_fst).add (Finset.measurable_sum _ (fun i _ =>
    ((B i).shellEnergy_measurable _ _ _).comp ((measurable_pi_apply i).comp measurable_snd)))

theorem allocated_energy_gap (J : Type*) [Fintype J] (hp : forall j, 1 < p j) :
    exists C : Real, forall z : MixedPositionCoordinates J K G,
      allocatedMixedEnergy g mu B L z <= allocatedMixedCount g mu B L p z + C := by
  let c := fun i => BallSystem.shellEnergyBound (g i).indexSet (g i).edgeWeight +
    BallSystem.shellEnergyBound (g i).indexSet (g i).countWeight
  refine Exists.intro (Finset.univ.sum c) ?_
  intro z
  have ha : allocatedEdgeEnergy L z.1 <= allocatedPointEnergy L p z.1 := by
    refine add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)
    . intro i _
      have h : 0 <= realGaussian_energy (1/2000) (z.1.1 i) := by
        unfold realGaussian_energy
        positivity
      exact le_mul_of_one_le_left h (by norm_num)
    . intro j _
      exact le_mul_of_one_le_left (planeEnergy_nonneg (exp_pos _) _) (hp j).le
  have hf : allocatedFiniteEnergy g mu B z.2 <= allocatedFiniteCount g mu B z.2 +
      Finset.univ.sum c := by
    unfold allocatedFiniteEnergy allocatedFiniteCount
    rw [<- Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hb := (B i).shellEnergy_norm_le (g i).k (g i).indexSet (g i).edgeWeight (z.2 i)
    have hc := (B i).shellEnergy_norm_le (g i).k (g i).indexSet (g i).countWeight (z.2 i)
    rw [Real.norm_eq_abs] at hb hc
    linarith only [(abs_le.mp hb).2,(abs_le.mp hc).1]
  unfold allocatedMixedEnergy allocatedMixedCount
  rw [add_assoc]
  exact add_le_add ha hf

#print axioms allocated_mixed_support_measurable
#print axioms allocated_energy_gap
end OddLayers
