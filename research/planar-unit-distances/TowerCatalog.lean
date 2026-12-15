import Tower41Fields
import UnitDistance.RelativeIdealCosetsFamily
import UnitDistance.Sqrt241.Geometry.WitnessPrimePairs
import UnitDistance.PrimeNormCounts

/-! One prime-pair interface for both families, with the actual ideals,
the exact absolute norm at every index, and a multiplicity condition
that explicitly switches off the label at 29 in the cubic family. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2
open UnitDistance.RelativeIdealCosets UnitDistance.NumberFieldAnalysis
open NumberField IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

structure tower_prime_catalog {F K : Type} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (c : AlgEquiv F K K) (r : Real) where
  S : Type
  [fin : Fintype S]
  P : PrimePairFamily c S
  label : S -> Fin 5
  norm : forall s, (P.prime (s,false)).asIdeal.absNorm = Witness.primeNorm (label s)
  count : forall a : Fin 5,
    (Fintype.card {s // label s = a} : Real) *
      ((Witness.ramification a : Real)*Witness.residueDegree a) =
        if a = 3 then r*Module.finrank Rat F else (Module.finrank Rat F : Real)

attribute [instance] tower_prime_catalog.fin

noncomputable def towerSmallAut (T : TowerData) (j : Nat) :
    AlgEquiv (towerSmall T j) (T.Ks j) (T.Ks j) := fixedAut (T.c j)

noncomputable def tower_catalog_all (T : TowerData) (j : Nat) :
    letI := towerSmall_quadratic T j
    tower_prime_catalog (towerSmallAut T j) 1 := by
  letI := towerSmall_quadratic T j
  let c := towerSmallAut T j
  have hc : Not (c = 1) := fixedAut_ne_one (T.hc1 j)
  have hx : forall a, RingOfIntegers.mapRingHom c.toRingHom (T.window j a) = T.window j a :=
    fun a => T.window_fixed j a
  let S := WindowPairs c hc (T.window j) hx
  let P := windowPrimePairFamily c hc (T.window j) hx
  refine { S := S, P := P, label := fun s => s.1, norm := ?_, count := ?_ }
  . intro s
    have h := windowPrimePairFamily_norm c hc (T.window j) hx s
    rw [<- Witness.primeNorm_cast] at h
    exact_mod_cast h
  . intro a
    have h := windowPrimePairFamily_multiplicity c hc (T.window j) hx a
      (fun w => T.window_free j a w) (T.window_count j a)
    simpa only [one_mul,ite_self] using h

theorem tower_window_lies {K : Type} [Field K] [NumberField K]
    (P : HeightOneSpectrum (RingOfIntegers K)) (a : Fin 5)
    (hn : P.asIdeal.absNorm = Witness.primeNorm a) (ha : Not (a = 3)) :
    exists p : Nat, And p.Prime
      (And (Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))))
        (P.asIdeal.LiesOver (Ideal.span {(p : Int)}))) := by
  have hpr := Witness.primes_prime a
  have he := (Witness.residueDegree_pos a).ne'
  have hq : 1 < Witness.primeNorm a := Nat.one_lt_pow he hpr.one_lt
  have h := primeNormFiber_liesOver K hq (Subtype.mk P hn)
  have hmin : (Witness.primeNorm a).minFac = Witness.primes a := hpr.pow_minFac he
  rw [hmin] at h
  refine Exists.intro (Witness.primes a) (And.intro hpr (And.intro ?_ h))
  have u : forall v : Fin 5, Not (v = 3) ->
      Or (Witness.primes v = 2) (Or (Witness.primes v = 3)
        (Or (Witness.primes v = 5) (Or (Witness.primes v = 41) (Witness.primes v = 241)))) := by
    decide +kernel
  exact u a ha

#print axioms tower_catalog_all
#print axioms tower_window_lies
end OddLayers
