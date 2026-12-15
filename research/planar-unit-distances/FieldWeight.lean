import FieldPair
import TensorFinite

/-! The counting weight on the original local product has the same
mass for every reciprocal choice of reference label. -/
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

noncomputable def fieldPairFiniteWeight (n : S -> Int) (x : LocalProduct D.prime) :=
  allocatedFiniteWeight g (witnessPairHaar D) (fieldPairBalls D g hQ)
    (fieldPairReference D n x)

theorem fieldPairWeight_nonneg {b : S -> Bounds} (hb : forall i, bounded (g i) (b i))
    (hq : forall i, 2 <= (g i).q) (n : S -> Int) (x : LocalProduct D.prime) :
    0 <= fieldPairFiniteWeight D g hQ n x := by
  apply Finset.prod_nonneg
  intro i _
  exact (fieldPairBalls D g hQ i).shellProfile_nonneg _ _ _
    (fun j hj => (grid_cell_positive (hb i) (hq i) (x := j) hj).2.2.le) _

theorem fieldPairWeight_integrable (hq : forall i, 2 <= (g i).q) (n : S -> Int) :
    Integrable (fieldPairFiniteWeight D g hQ n) (localProductHaar D.prime) :=
  (fieldPairReference_preserving D n).integrable_comp_of_integrable
    (allocated_finite_integrable g (witnessPairHaar D) (fieldPairBalls D g hQ) hq)

theorem fieldPairWeight_integral (hq : forall i, 2 <= (g i).q) (n : S -> Int) :
    integral (localProductHaar D.prime) (fieldPairFiniteWeight D g hQ n) =
      allocatedFiniteMass g := by
  let v := allocatedFiniteWeight g (witnessPairHaar D) (fieldPairBalls D g hQ)
  have he := fieldPairReference_preserving D n
  have hm : AEStronglyMeasurable v (Measure.map (fieldPairReference D n)
      (localProductHaar D.prime)) := by
    rw [he.map_eq]
    exact (allocated_finite_integrable g (witnessPairHaar D) (fieldPairBalls D g hQ)
      hq).aestronglyMeasurable
  have hi := integral_map he.measurable.aemeasurable hm
  rw [he.map_eq] at hi
  exact hi.symm.trans (allocated_finite_integral g (witnessPairHaar D) (fieldPairBalls D g hQ) hq)

#print axioms fieldPairWeight_integral
#print axioms fieldPairWeight_integrable
end OddLayers
