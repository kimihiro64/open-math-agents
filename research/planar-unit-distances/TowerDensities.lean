import TowerInertia
import UnitLimits

/-! The finite prime-density constraints, now for every selected field K.
No assumption on convergence of the full sequence is needed. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis NumberField IsDedekindDomain
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem tower41_short_density (j q : Nat) (hq : 1 < q) (hu : q < 10000)
    (h9 : Not (q = 9)) (h16 : Not (q = 16)) (h25 : Not (q = 25)) :
    And (normalizedPrimeNormCount (towerDataV2.Ks j) q <= 1/4)
      (Not (q = 2401) -> normalizedPrimeNormCount (towerDataV2.Ks j) q = 0) := by
  let K := towerDataV2.Ks j
  have h : restricted_prime_types K := tower41_restricted j
  refine short_ideal_density K (tower41_roots j) h q hq hu h9 h16 h25
    (PrimeNormFiber K q) (fun x => x.1.asIdeal) ?_ (fun x => x.1.isPrime) (fun x => x.2)
    (fun x => primeNormFiber_liesOver K hq x)
  exact fun _ _ he => Subtype.ext (HeightOneSpectrum.ext he)

theorem tower41_normalized_small (j q e : Nat) (he : 0 < e)
    (h : primeNormCount (level j) q * e = Module.finrank Rat (level j)) :
    normalizedPrimeNormCount (towerDataV2.Ks j) q = 1/(e : Real) := by
  have h' : primeNormCount (towerDataV2.Ks j) q * e =
      Module.finrank Rat (towerDataV2.Ks j) :=
    h.trans (UnitDistance.RationalGalois.finrank_eq (level j) _ _)
  have hp : 0 < (Module.finrank Rat (towerDataV2.Ks j) : Real) := by
    exact_mod_cast Module.finrank_pos (R := Rat) (M := towerDataV2.Ks j)
  have hx : (primeNormCount (towerDataV2.Ks j) q : Real)*e =
      (Module.finrank Rat (towerDataV2.Ks j) : Real) := by exact_mod_cast h'
  have hpe : 0 < (e : Real) := by exact_mod_cast he
  unfold normalizedPrimeNormCount
  field_simp
  <;> linarith

theorem tower41_finite_densities (j : Nat) :
    finite_density_data (fun q => normalizedPrimeNormCount (towerDataV2.Ks j) (q+2)) := by
  constructor
  . intro q
    exact (normalizedPrimeNormCount_mem _ (by omega : 1 < q+2)).1
  . have h := tower41_normalized_small j 9 4 (by decide) (tower41_small_norm_count j 1)
    norm_num at h
    exact h
  . have h := tower41_normalized_small j 16 32 (by decide) (tower41_small_norm_count j 0)
    norm_num at h
    exact h
  . have h := tower41_normalized_small j 25 4 (by decide) (tower41_small_norm_count j 2)
    norm_num at h
    exact h
  . exact (tower41_short_density j 2401 (by decide) (by decide)
      (by decide) (by decide) (by decide)).1
  . intro q h h1 h2 h3 h4
    exact (tower41_short_density j (q+2) (by omega) h (by omega)
      (by omega) (by omega)).2 (by omega)

#print axioms tower41_short_density
#print axioms tower41_normalized_small
#print axioms tower41_finite_densities
end OddLayers
