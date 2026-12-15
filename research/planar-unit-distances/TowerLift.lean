import TowerSubset
import RetainedTransfer

/-! Apply the cubic lifting rule to the 41-cap prime windows.
The output family has no pairs marked 29 and has the original
normalized counts for every other label. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.RelativeIdealCosets UnitDistance.NumberFieldAnalysis
open NumberField IsDedekindDomain InfinitePlace
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem tower_catalog_cubic {F K J L : Type} [Field F] [Field K] [Field J] [Field L]
    [NumberField F] [NumberField K] [NumberField J] [NumberField L]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    [Algebra J L] [Algebra.IsQuadraticExtension J L]
    {c : AlgEquiv F K K} (d : AlgEquiv J L L)
    (C : tower_prime_catalog c 1)
    (hj : Module.finrank Rat J = 3 * Module.finrank Rat F)
    (P : Prod (Prod (towerDrop C.label) (Fin 3)) Bool -> HeightOneSpectrum (RingOfIntegers L))
    (hi : Function.Injective (fun a => (P a).asIdeal))
    (hp : forall s, (P (s,true)).asIdeal =
        (P (s,false)).asIdeal.map (RingOfIntegers.mapRingHom d.toRingHom))
    (hn : forall s, (P (s,false)).asIdeal.absNorm =
      ((towerOmit C).prime (s.1,false)).asIdeal.absNorm) :
    Nonempty (tower_prime_catalog d 0) := by
  let Q : PrimePairFamily d (Prod (towerDrop C.label) (Fin 3)) := PrimePairFamily.mk P hp hi
  refine Nonempty.intro { S := Prod (towerDrop C.label) (Fin 3), P := Q, label := fun s => C.label s.1.1, norm := ?_, count := ?_ }
  . intro s
    exact (hn s).trans (C.norm s.1.1)
  . intro a
    rw [hj,Nat.cast_mul,Nat.cast_ofNat,zero_mul]
    exact tower_omit_counts C a

#print axioms tower_catalog_cubic
end OddLayers
