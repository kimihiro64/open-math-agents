import TowerCeiling

/-! All field data consumed by the two geometric estimates. The
normalized coefficient for the norm 29^4 is r/4. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis
open Real NumberField InfinitePlace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

structure arithmetic_level (D : Nat) (r : Real) where
  F : Type
  K : Type
  [ff : Field F]
  [nf : NumberField F]
  [fk : Field K]
  [nk : NumberField K]
  [alg : Algebra F K]
  [quad : Algebra.IsQuadraticExtension F K]
  [cm : IsTotallyComplex K]
  c : AlgEquiv F K K
  hc : Not (c = 1)
  deg : Module.finrank Rat F = D
  real_pos : 0 < nrRealPlaces F
  signature : 65535/131072 <= signatureRatio F
  unramified : FiniteUnramified F K
  disc : log (rootDiscriminant F) = Witness.logRD - disc_slack
  residue : log (relativeResidue K F)/(Module.finrank Rat F : Real) < 423/10000
  primes : tower_prime_catalog c r

attribute [instance] arithmetic_level.ff arithmetic_level.nf arithmetic_level.fk arithmetic_level.nk
  arithmetic_level.alg arithmetic_level.quad arithmetic_level.cm

theorem level_cubic_theta (F J : Type) [Field F] [NumberField F] [Field J] [NumberField J]
    (h : 65535/131072 <= signatureRatio F)
    (hd : Module.finrank Rat J = 3 * Module.finrank Rat F)
    (hc : 3*nrComplexPlaces F <= nrComplexPlaces J) :
    65535/131072 <= signatureRatio J := by
  have hf := degree_pos_real (F := F)
  have hj := degree_pos_real (F := J)
  have hn : (3 : Real)*nrComplexPlaces F <= nrComplexPlaces J := by exact_mod_cast hc
  unfold signatureRatio at h
  have hu := mul_le_mul_of_nonneg_right h hf.le
  rw [show (nrComplexPlaces F : Real)/Module.finrank Rat F * Module.finrank Rat F =
    nrComplexPlaces F by field_simp] at hu
  unfold signatureRatio
  apply le_of_mul_le_mul_right _ hj
  rw [show (nrComplexPlaces J : Real)/Module.finrank Rat J * Module.finrank Rat J =
    nrComplexPlaces J by field_simp, hd, Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hu,hn]

theorem dyadic_arithmetic_level (j : Nat) {eta : Real} (he : 0 < eta)
    (h : tower41_zeta j (1+eta) + tower41_correction eta < 423/10000) :
    Nonempty (arithmetic_level (2^(j+cut41_offset)) 1) := by
  let T := towerDataV2
  let := towerSmall_quadratic T j
  let := towerLarge_complex T j
  refine Nonempty.intro
    { F := towerSmall T j
      K := T.Ks j
      c := towerSmallAut T j
      hc := fixedAut_ne_one (T.hc1 j)
      deg := cut41_tower_degree j
      real_pos := towerSmall_positive T j
      signature := towerSmall_signature T j
      unramified := towerSmall_unramified T j
      disc := tower_small_disc_log j
      residue := lt_of_le_of_lt (tower41_finite_debit j eta he) h
      primes := tower_catalog_all T j }

#print axioms level_cubic_theta
#print axioms dyadic_arithmetic_level
end OddLayers
