import ShellGrid

/-! Compute a mixed first moment by inserting a cell observable
on the first endpoint before summing the displacement kernel. -/

namespace OddLayers
namespace Shell
open MeasureTheory UnitDistance UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {mu : Measure G} [SFinite mu] [mu.IsAddRightInvariant]
  {g : Grid} (B : BallSystem G mu g.q)
  {U : Type*} [MeasurableSpace U] (S : B.ReciprocalSteps U)
  (nu : Measure U) [IsProbabilityMeasure nu]

theorem grid_kernel_moment (hq : 2 <= g.q) (hs : forall n, Measurable (S.step n))
    (f : Prod Nat Nat -> Real) :
    integral ((Measure.count.prod nu).prod (mu.prod mu))
      (fun z : Prod (Prod Int U) (Prod G G) =>
        B.shellOverlapWeight S g.k g.indexSet g.edgeWeight z * B.shellEnergy g.k g.indexSet f z.2) =
      (g.q:Real)^g.k * g.indexSet.sum (fun x => g.pointMass x * (-Real.log (f x))) := by
  classical
  have hp : 0 < (g.q:Real) := Nat.cast_pos.mpr (by omega)
  have hi := (B.shellOverlapWeight_integrable S nu hp hs g.k g.indexSet g.edgeWeight).mul_bdd
    ((B.shellEnergy_measurable g.k g.indexSet f).comp measurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => B.shellEnergy_norm_le g.k g.indexSet f z.2))
  simp only [Function.comp_apply] at hi
  rw [integral_prod _ hi,integral_prod _ hi.integral_prod_left,
    integral_countable hi.integral_prod_left.integral_prod_left]
  simp only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul,
    BallSystem.shellOverlapWeight,grid_cell_term B f]
  let I := g.indexSet
  let c := fun v : Prod (Prod Nat Nat) (Prod Nat Nat) =>
    g.edgeWeight v.1 * (-Real.log (f v.1)) * g.edgeWeight v.2
  simp_rw [integral_finsetSum (SProd.sprod g.indexSet g.indexSet) (fun v _ =>
    (B.shell_overlap_integrable hp g.k v.1.1 v.1.2 v.2.1 v.2.2 _).const_mul (g.edgeWeight v.1 * (-Real.log (f v.1)) * g.edgeWeight v.2))]
  simp_rw [integral_const_mul]
  simp_rw [integral_finsetSum (SProd.sprod g.indexSet g.indexSet) (fun v _ =>
    (B.shell_inner_integrable S nu hp g.k v.1.1 v.1.2 v.2.1 v.2.2 _).const_mul (g.edgeWeight v.1 * (-Real.log (f v.1)) * g.edgeWeight v.2))]
  simp_rw [integral_const_mul]
  rw [Summable.tsum_finsetSum (fun v _ =>
    (B.shell_average_summable S nu hp g.k v.1.1 v.1.2 v.2.1 v.2.2).mul_left (g.edgeWeight v.1 * (-Real.log (f v.1)) * g.edgeWeight v.2))]
  simp_rw [tsum_mul_left]
  change (SProd.sprod I I).sum (fun v =>
    c v * B.shellGram S nu g.k v.1.1 v.1.2 v.2.1 v.2.2) = _
  simp_rw [B.shellGram_eq S nu hp]
  rw [Finset.sum_product,<- grid_shell_contraction hq (fun x => -Real.log (f x)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [c]
  ring

#print axioms grid_kernel_moment
end Shell
end OddLayers
