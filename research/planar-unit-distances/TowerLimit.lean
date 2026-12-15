import TowerDensities
import DiscBudget
import UnitDistance.PrimeNormCountLimits
import UnitDistance.Octic.Critical.Budget

/-! Specialize the critical-line prime budget to the actual 41-cap fields,
on every diverging subsequence. Only the upper bound on the root
discriminant is needed. The critical-line hypothesis is explicit here. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open Real Filter NumberField InfinitePlace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

noncomputable def tower41_zeta (j : Nat) (s : Real) :=
  log (dedekindZeta (towerDataV2.Ks j) s).re / (Module.finrank Rat (towerDataV2.Ks j) : Real)

theorem tower41_density_cap (j : Nat) :
    log (rootDiscriminant (towerDataV2.Ks j)) <= Witness.logRD := by
  rw [rootDiscriminant_eq_of_finiteUnramified _ _ (towerDataV2.hunrM j)]
  exact sub_nonneg.mp disc_slack_bounds.1

theorem tower41_subsequence_budget
    (hz : forall j, OnLine (towerDataV2.Ks j))
    (n : Nat -> Nat) (hn : Tendsto n atTop atTop) :
    exists (b : Nat -> Real) (u : Nat -> Nat),
       And (StrictMono u) (And (critical_density_data b)
        (forall s : Real, 1 < s -> Tendsto (fun j => tower41_zeta (n (u j)) s) atTop
          (nhds (tsum (fun q : Nat => b q * (-log (1 - ((q:Real)+2) ^ (-s)))))))) := by
  refine Exists.elim
    (exists_subsequence_normalized_dedekindZeta_limits (fun j => towerDataV2.Ks (n j))) ?_
  intro b hh
  refine Exists.elim hh ?_
  intro u h
  let v := fun j => n (u j)
  have hdeg : Tendsto (fun j => Module.finrank Rat (towerDataV2.Ks (v j))) atTop atTop :=
    towerDataV2.hdegree.comp (hn.comp h.1.tendsto_atTop)
  have hc : forall j, nrRealPlaces (towerDataV2.Ks (v j)) = 0 :=
    fun j => nrRealPlaces_eq_zero_iff.mpr (towerLarge_complex towerDataV2 (v j))
  have hlim := budget (fun j => towerDataV2.Ks (v j)) b h.2.2.1 hdeg
    (Filter.Eventually.of_forall hc)
    (Filter.Eventually.of_forall (fun j => tower41_density_cap (v j)))
    (Filter.Eventually.of_forall (fun j => hz (v j)))
  refine Exists.intro b (Exists.intro u (And.intro h.1 (And.intro ?_ ?_)))
  . exact critical_density_limit
      (fun j q => normalizedPrimeNormCount (towerDataV2.Ks (v j)) (q+2)) b
      (fun j => tower41_finite_densities (v j)) h.2.2.1 hlim.1 hlim.2
  . intro s hs
    simpa only [tower41_zeta,primeEulerLog,Nat.cast_add,Nat.cast_ofNat] using h.2.2.2 s hs

#print axioms tower41_density_cap
#print axioms tower41_subsequence_budget
end OddLayers
