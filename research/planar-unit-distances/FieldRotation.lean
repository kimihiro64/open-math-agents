import FieldWindow
import UnitDistance.SIntegerMixedInvariance

/-! The mixed counting window is invariant under the product of the
ordinary rotations and the valuation-preserving local rotations. -/
namespace OddLayers
open scoped Classical
open MeasureTheory NumberField NumberField.InfinitePlace IsDedekindDomain
open UnitDistance UnitDistance.RelativeUnits UnitDistance.RelativeIdealCosets
open UnitDistance.SIntegerCRT UnitDistance.Local UnitDistance.Local.ValuedHaar Shell
set_option autoImplicit false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1800000
attribute [local instance] UnitDistance.SIntegerCRT.mixedLocalMeasurableSpace
  UnitDistance.SIntegerCRT.mixedLocalBorelSpace

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S] {c : AlgEquiv F K K}
  (D : PrimePairFamily c S) (g : S -> Grid)
  (hQ : forall i, Ideal.absNorm (D.prime (i,false)).asIdeal = (g i).q)
open UnitDistance.Witness
variable (L p : PairPlaceIndex F -> Real)

variable (x y : WitnessMixedPosition D)
  (hr : forall i, Norm.norm (x.1.1 i) = Norm.norm (y.1.1 i))
  (ha : forall j, Norm.norm (x.1.2 j).1 = Norm.norm (y.1.2 j).1)
  (hb : forall j, Norm.norm (x.1.2 j).2 = Norm.norm (y.1.2 j).2)
  (hf : forall i, intValuation (WitnessLocalType D i) (x.2 i).1 =
    intValuation (WitnessLocalType D i) (y.2 i).1)
  (hg : forall i, intValuation (WitnessLocalType D i) (x.2 i).2 =
    intValuation (WitnessLocalType D i) (y.2 i).2)

theorem fieldPairOverlap_rotation (T : Real) (z : WitnessMixedPosition D) :
    Membership.mem (fieldPairPosition D g hQ L p T) (witnessMixedRotation D x y hr ha hb hf hg z)
      <-> Membership.mem (fieldPairPosition D g hQ L p T) z := by
  let e := witnessMixedRotation D x y hr ha hb hf hg
  let B := fieldPairBalls D g hQ
  let mu := witnessPairHaar D
  have he (s : S) (w : Prod Nat Nat -> Real) :
      (B s).shellProfile (g s).k (g s).indexSet w ((e z).2 s) =
        (B s).shellProfile (g s).k (g s).indexSet w (z.2 s) :=
    (B s).shellProfile_invariant
      (valuationRotation (WitnessLocalType D s) (x.2 s).1 (y.2 s).1 (hf s))
      (valuationRotation (WitnessLocalType D s) (x.2 s).2 (y.2 s).2 (hg s))
      (valuationRotation_preserves_ball _ _ _ (hf s))
      (valuationRotation_preserves_ball _ _ _ (hg s)) _ _ _ _
  have hfin : allocatedFiniteCount g mu B (e z).2 = allocatedFiniteCount g mu B z.2 :=
    Finset.sum_congr rfl (fun s _ => congrArg (fun a => -Real.log a) (he s (g s).countWeight))
  have harch : allocatedPointEnergy L p (e z).1 = allocatedPointEnergy L p z.1 := by
    unfold allocatedPointEnergy
    congr 1
    . apply Finset.sum_congr rfl
      intro i _
      have h : Norm.norm ((e z).1.1 i) = Norm.norm (z.1.1 i) :=
        (normRotation (x.1.1 i) (y.1.1 i) (hr i)).norm_map _
      simp only [realGaussian_energy,h]
    . apply Finset.sum_congr rfl
      intro j _
      have h1 : Norm.norm ((e z).1.2 j).1 = Norm.norm (z.1.2 j).1 :=
        (normRotation (x.1.2 j).1 (y.1.2 j).1 (ha j)).norm_map _
      have h2 : Norm.norm ((e z).1.2 j).2 = Norm.norm (z.1.2 j).2 :=
        (normRotation (x.1.2 j).2 (y.1.2 j).2 (hb j)).norm_map _
      simp only [planeEnergy_cost,powerOnePlane,planeBase,h1,h2]
  change And (Membership.mem (allocatedMixedSupport g mu B _ _) (e z))
      (allocatedPointEnergy L p (e z).1 + allocatedFiniteCount g mu B (e z).2 <= T) <->
    And (Membership.mem (allocatedMixedSupport g mu B _ _) z)
      (allocatedPointEnergy L p z.1 + allocatedFiniteCount g mu B z.2 <= T)
  rw [harch,hfin]
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro i
  rw [Function.mem_support,Function.mem_support,he]

include hr ha hb hf hg in
theorem fieldPairOverlap_equal (T : Real) :
    let W := fieldPairPosition D g hQ L p T
    mixedPositionMeasure (witnessPairHaar D) (overlapSet W x) =
      mixedPositionMeasure (witnessPairHaar D) (overlapSet W y) := by
  intro W
  let e := witnessMixedRotation D x y hr ha hb hf hg
  have he : Set.preimage e (overlapSet W y) = overlapSet W x := by
    ext z
    change And (Membership.mem W (e z)) (Membership.mem W (e z+y)) <->
      And (Membership.mem W z) (Membership.mem W (z+x))
    have h : e x = y := witnessMixedRotation_apply D x y hr ha hb hf hg
    rw [<- h,<- map_add]
    exact and_congr (fieldPairOverlap_rotation D g hQ L p x y hr ha hb hf hg T z)
      (fieldPairOverlap_rotation D g hQ L p x y hr ha hb hf hg T (z+x))
  have hm : MeasurableSet W := fieldPairSupport_measurable D g hQ L p T
  rw [<- he]
  exact (witnessMixedRotation_measurePreserving D x y hr ha hb hf hg).measure_preimage
    (hm.inter (hm.preimage (measurable_id.add_const _))).nullMeasurableSet

#print axioms fieldPairOverlap_equal
end OddLayers
