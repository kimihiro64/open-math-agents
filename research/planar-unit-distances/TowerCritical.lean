import LevelOutput
import UnitDistance.MixedTower.Zeta.Completion
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-! Specialize the comparison proof as in UnitDistance.MixedTower.Reduction
(ebe024885fc9738ee557f8dbb6fa5f9f7f8aab85) directly to our levels.
Only the unit-distance application imports these comparison results. -/

namespace OddLayers
open UnitDistance.Sqrt241.V2.Exact UnitDistance.Octic.Critical
open Filter
set_option autoImplicit false
set_option maxHeartbeats 2800000

open OAI.NumberTheory.ExtendedRiemannHypothesis in
theorem tower41_online (j : Nat) : OnLine (towerDataV2.Ks j) := by
  have h := critical_line_of_comparison Primes.primeTarget hasDigitPrimes
    arithmeticBound gainLowerBound
  refine Exists.elim (h (towerDataV2.Ks j)) ?_
  intro g hg
  exact UnitDistance.MixedTower.Zeta.online _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2

theorem tower41_residue_ceiling :
    Filter.Eventually (fun j => exists eta : Real, And (0 < eta)
      (tower41_zeta j (1+eta) + tower41_correction eta < 423/10000)) atTop :=
  tower41_fixed_s tower41_online

theorem arithmetic_levels_eventually :
    Filter.Eventually (fun k : Nat => And
      (Nonempty (arithmetic_level (2^k) 1))
      (Nonempty (arithmetic_level (3*2^k) 0))) atTop :=
  arithmetic_level_shift tower41_residue_ceiling

#print axioms arithmetic_levels_eventually
#print axioms tower41_online
#print axioms tower41_residue_ceiling
end OddLayers
