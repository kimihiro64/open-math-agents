import Level41Roots
import PrimeCensus
import UnitDistance.NonGaloisPrimeTypes
import UnitDistance.Sqrt241.Levels.Census
import UnitDistance.PrimeNormCounts

/-! Transfer the inertia census through the actual nonsymmetric levels.
Only the smaller retained field needs to be Galois over the rationals. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.Retained UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis UnitDistance.PrimeCompletion
open NumberField IsDedekindDomain
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem tower41_inertia (j p : Nat)
    (hp : Membership.mem ({41,47,53,59,61,67,79,83,97} : Finset Nat) p)
    (P : Ideal (RingOfIntegers (level j))) [P.IsPrime]
    [P.LiesOver (rationalPrimeIdeal p)] :
    4 <= P.inertiaDeg Int := by
  let := algebraOfLe (M_le_level j)
  let V := P.under (RingOfIntegers input.M)
  have hV : V.IsPrime := Ideal.IsPrime.under _ P
  have hP : P.LiesOver V := Ideal.LiesOver.mk rfl
  have hL : V.LiesOver (rationalPrimeIdeal p) := Ideal.LiesOver.tower_bot P V _
  have he := inertiaDeg_eq_inertiaDegIn p V
  exact ((M_census p hp).trans he.ge).trans (inertiaDeg_le_of_liesOver V P)

theorem tower41_restricted (j : Nat) : restricted_prime_types (level j) := by
  constructor
  . intro P hP h
    have hh : P.LiesOver (rationalPrimeIdeal (v1Primes (0 : Fin 4).castSucc)) := h
    exact (level_types j 0 P).2
  . intro P hP h
    have hh : P.LiesOver (rationalPrimeIdeal (v1Primes (1 : Fin 4).castSucc)) := h
    exact (level_types j 1 P).2
  . intro P hP h
    have hh : P.LiesOver (rationalPrimeIdeal (v1Primes (2 : Fin 4).castSucc)) := h
    exact (level_types j 2 P).2
  . intro p hp P hP h
    have hh : P.LiesOver (rationalPrimeIdeal p) := h
    rcases hp with rfl | he
    . have hu : P.LiesOver (rationalPrimeIdeal (v1Primes (3 : Fin 4).castSucc)) := h
      exact (level_types j 3 P).2.ge
    . refine tower41_inertia j p ?_ P
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact he

theorem tower41_small_norm_count (j : Nat) (a : Fin 4) :
    primeNormCount (level j) (Witness.primeNorm a.castSucc) *
      (Witness.ramification a.castSucc * Witness.residueDegree a.castSucc) =
        Module.finrank Rat (level j) := by
  unfold primeNormCount
  rw [<- Nat.card_congr (windowFiberZeroEquiv (level j) (Witness.primeNorm a.castSucc))]
  exact level_window_count_small j a

#print axioms tower41_inertia
#print axioms tower41_restricted
#print axioms tower41_small_norm_count
end OddLayers
