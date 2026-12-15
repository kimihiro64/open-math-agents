import IdealCoset
import FieldPair

/-! The signed exponents in a conjugate prime pair add to minus
the grid period. The ideal density is independent of the label. -/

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

def fieldPairScale (n : S -> Int) (t : Prod S Bool) : Int :=
  if t.2 then ((g t.1).k:Int) - n t.1 else n t.1

def fieldPairPeriod (n : S -> Int) (t : Prod S Bool) : Int := -fieldPairScale g n t

include hQ in
theorem fieldPairPeriod_norm (hq : forall i, 2 <= (g i).q) (n : S -> Int) :
    -Real.log (FractionalIdeal.absNorm (periodIdeal D.prime (fieldPairPeriod g n)).val : Real) =
      Finset.univ.sum (fun i => (g i).H) := by
  have hp (t : Prod S Bool) : 0 < (Ideal.absNorm (D.prime t).asIdeal:Real) := by
    apply Nat.cast_pos.mpr
    cases t with
    | mk i j =>
      cases j
      . rw [hQ]
        exact lt_of_lt_of_le (by norm_num) (hq i)
      . rw [primePair_norm,hQ]
        exact lt_of_lt_of_le (by norm_num) (hq i)
  rw [periodIdeal_absNorm]
  simp only [Rat.cast_prod,Rat.cast_zpow,Rat.cast_natCast]
  rw [Real.log_prod (fun t _ => (zpow_pos (hp t) _).ne'),Fintype.sum_prod_type,
    <- Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,Real.log_zpow,fieldPairPeriod,fieldPairScale,
    Bool.false_eq_true,ite_false,ite_true,primePair_norm,hQ,Int.cast_neg,Int.cast_sub,
    Int.cast_natCast,Grid.H]
  ring

include hQ in
theorem fieldPairPeriod_density (hq : forall i, 2 <= (g i).q) (n : S -> Int) :
    EuclideanIdeal.logarithmicIdealDensity K (periodIdeal D.prime (fieldPairPeriod g n)) =
      (Finset.univ.sum fun i => (g i).H) / nrComplexPlaces K := by
  rw [EuclideanIdeal.logarithmicIdealDensity,fieldPairPeriod_norm D g hQ hq]

#print axioms fieldPairPeriod_density
end OddLayers
