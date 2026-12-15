import Dyadic41Windows
import UnitDistance.RelativeDiscriminant
import UnitDistance.Sqrt241.Geometry.ImaginaryRootUnramified
import UnitDistance.Sqrt241.Geometry.QuadraticRootConjugation

/-! The quadratic pair carried by each level of the 41-cap tower.
The discriminant, signature and real place are needed before cubic extension. -/

namespace OddLayers
open UnitDistance UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2
open UnitDistance.NumberFieldAnalysis UnitDistance.Sqrt241.QuadraticRoot
open NumberField NumberField.InfinitePlace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable abbrev towerSmall (T : TowerData) (j : Nat) :=
  GaloisConjugation.fixedField (T.Ks j) (T.c j)

theorem towerSmall_positive (T : TowerData) (j : Nat) : 0 < nrRealPlaces (towerSmall T j) :=
  GaloisConjugation.nrRealPlaces_pos _ (T.c j) (T.hc j)

theorem towerSmall_quadratic (T : TowerData) (j : Nat) :
    Algebra.IsQuadraticExtension (towerSmall T j) (T.Ks j) :=
  quadratic (T.hc j) (T.hc1 j)

theorem towerLarge_negOne (T : TowerData) (j : Nat) :
    (algebraMap T.M (T.Ks j) T.ii)^2 = -1 := by
  rw [<- map_pow,T.hii,map_neg,map_one]

theorem towerLarge_complex (T : TowerData) (j : Nat) :
    IsTotallyComplex (T.Ks j) :=
  isTotallyComplex_of_sqrt_neg_one _ (towerLarge_negOne T j)

theorem towerLarge_root_three (T : TowerData) (j : Nat) :
    (algebraMap T.M (T.Ks j) T.r3)^2 = ((3 : Nat) : T.Ks j) := by
  rw [<- map_pow,T.hr3,map_ofNat]
  norm_num

theorem towerSmall_unramified (T : TowerData) (j : Nat) :
    FiniteUnramified (towerSmall T j) (T.Ks j) := by
  exact ImaginaryRoot.finiteUnramified_of_real_place (towerSmall T j) (T.Ks j)
    (fixedRoot _ (T.c j) (T.hc j) _ (towerLarge_root_three T j))
    (fixedRoot_sq _ (T.c j) (T.hc j) _ (towerLarge_root_three T j))
    _ (towerLarge_negOne T j)
    (GaloisConjugation.relativeDegree_eq_two _ (T.c j) (T.hc j) (T.hc1 j))
    (towerSmall_positive T j)

theorem towerSmall_signature (T : TowerData) (j : Nat) :
    65535/131072 <= RelativeUnits.signatureRatio (towerSmall T j) := by
  letI := towerLarge_complex T j
  exact thetaMin_le_signatureRatio (T.hc j) (T.hc1 j) (T.hcD j) T.hindexD

theorem towerSmall_discriminant (T : TowerData) (j : Nat) :
    rootDiscriminant (towerSmall T j) = rootDiscriminant T.M := by
  rw [<- rootDiscriminant_eq_of_finiteUnramified (towerSmall T j) (T.Ks j)
    (towerSmall_unramified T j),
    rootDiscriminant_eq_of_finiteUnramified T.M (T.Ks j) (T.hunrM j)]

#print axioms towerSmall_positive
#print axioms towerSmall_quadratic
#print axioms towerSmall_unramified
#print axioms towerSmall_signature
#print axioms towerSmall_discriminant
end OddLayers
