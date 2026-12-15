import TowerLimit
import UnitDistance.RelativeHeckeEntireComparison
import UnitDistance.RelativeHeckeGamma
import UnitDistance.Sqrt241.Geometry.ImaginaryQuadraticContinuation
import UnitDistance.PrimeDebit

/-! Entire relative factor comparison at each fixed s>1. The base
of the Euler comparison need not be the quadratic fixed field. -/

namespace OddLayers
open Real Filter NumberField InfinitePlace UnitDistance.NumberFieldAnalysis
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2.Exact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem tower41_relative_debit (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
    (r : F) (hr : r^2 = ((3 : Nat) : F))
    (i : K) (hi : i^2 = -1) (hreal : 0 < nrRealPlaces F) (hunr : FiniteUnramified F K)
    (eta : Real) (he : 0 < eta) :
    log (relativeResidue K F)/(Module.finrank Rat F : Real) <=
      log (dedekindZeta K ((1+eta : Real) : Complex)).re / (Module.finrank Rat K : Real) +
        relativeGammaError (log (rootDiscriminant F)) eta := by
  have h2 := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have hdeg : Module.finrank Rat K = 2*Module.finrank Rat F := by
    rw [<- Module.finrank_mul_finrank Rat F K,h2,mul_comm]
  have h0 : nrRealPlaces K = 0 := nrRealPlaces_eq_zero_iff.mpr inferInstance
  have hsig : nrComplexPlaces K = nrRealPlaces F + 2*nrComplexPlaces F := by
    have h := card_add_two_mul_card_eq_rank K
    rw [h0,hdeg] at h
    rw [card_add_two_mul_card_eq_rank]
    omega
  have hD : log (abs (discr K : Real)) - log (abs (discr F : Real)) =
      (Module.finrank Rat F : Real)*log (rootDiscriminant F) := by
    rw [<- absoluteDiscriminant_eq_abs,<- absoluteDiscriminant_eq_abs,
      <- rootDiscriminant_rpow_degree K,<- rootDiscriminant_rpow_degree F,
      Real.log_rpow (rootDiscriminant_pos K),Real.log_rpow (rootDiscriminant_pos F),
      rootDiscriminant_eq_of_finiteUnramified F K hunr,hdeg,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine Exists.elim
    (UnitDistance.Sqrt241.NumberFieldAnalysis.exists_entire_relative_factor_of_imaginary_quadratic
      F K r hr hreal i hi h2 hunr) ?_
  intro W hW
  have h := normalized_log_relativeResidue_le_of_entire_factor K F h2 hW.1 hW.2
    h0 hsig hD he
  rw [hdeg,Nat.cast_mul,Nat.cast_ofNat,Complex.ofReal_add,Complex.ofReal_one]
  exact h.trans (add_le_add_right ((le_abs_self _).trans
    (abs_relativeGammaCorrection_le _ _ (complexPlaceRatio_mem F))) _)

noncomputable def tower41_correction := relativeGammaError (log (rootDiscriminant towerDataV2.M))

theorem tower41_eta_limit :
    Tendsto tower41_correction (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_relativeGammaError_zero _).mono_left nhdsWithin_le_nhds

theorem tower41_finite_debit (j : Nat) (eta : Real) (he : 0 < eta) :
    log (relativeResidue (towerDataV2.Ks j) (towerSmall towerDataV2 j)) /
      (Module.finrank Rat (towerSmall towerDataV2 j) : Real) <=
       tower41_zeta j (1+eta)+tower41_correction eta := by
  let T := towerDataV2
  let := towerSmall_quadratic T j
  let := towerLarge_complex T j
  have h := tower41_relative_debit (towerSmall T j) (T.Ks j)
    (QuadraticRoot.fixedRoot _ (T.c j) (T.hc j) _ (towerLarge_root_three T j))
    (QuadraticRoot.fixedRoot_sq _ (T.c j) (T.hc j) _ (towerLarge_root_three T j))
    _ (towerLarge_negOne T j) (towerSmall_positive T j) (towerSmall_unramified T j) eta he
  rw [towerSmall_discriminant T j] at h
  exact h

#print axioms tower41_relative_debit
#print axioms tower41_eta_limit
#print axioms tower41_finite_debit
end OddLayers
