import Level41Roots
import TowerLift

/-! A cubic extension of each actual exact-index level. The conclusion
keeps the relative fields and unramifiedness for the zeta comparison. -/

namespace OddLayers
open UnitDistance UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis NumberField InfinitePlace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem tower41_cubic_fields (j : Nat) :
    let F := towerSmall towerDataV2 j
    let K := towerDataV2.Ks j
    exists (L : Type) (_ : Field L) (_ : NumberField L)
      (a : Algebra K L) (b : Algebra F L) (J : IntermediateField F L)
      (_ : Algebra.IsQuadraticExtension J L) (d : AlgEquiv J L L),
      And (@IsScalarTower F K L (inferInstance : Algebra F K).toSMul a.toSMul b.toSMul)
      (And (IsGalois K L)
      (And (Module.finrank K L = 3)
      (And (Module.finrank F J = 3)
      (And (Module.finrank Rat J = 3*2^(j+cut41_offset))
      (And (IsTotallyComplex L)
      (And (Not (d = 1))
      (And (0 < nrRealPlaces J)
      (And (nrRealPlaces J <= 3*nrRealPlaces F)
      (And (3*nrComplexPlaces F <= nrComplexPlaces J)
      (And (FiniteUnramified J L)
      (And (FiniteUnramified F J)
      (And (FiniteUnramified K L)
      (And (rootDiscriminant J = rootDiscriminant towerDataV2.M)
        (Nonempty (tower_prime_catalog d 0))))))))))))))) := by
  let T := towerDataV2
  let F := towerSmall T j
  let K := T.Ks j
  let := towerSmall_quadratic T j
  let := towerLarge_complex T j
  let C := tower_catalog_all T j
  let D := towerOmit C
  have u := cubic_level_transfer F K (j+cut41_offset) (cut41_tower_degree j)
    (towerSmall_positive T j) (tower41_roots j) (towerSmall_unramified T j)
    (towerSmallAut T j) (fixedAut_ne_one (T.hc1 j))
  refine Exists.elim u ?_
  intro L e
  refine Exists.elim e ?_
  intro l e
  refine Exists.elim e ?_
  intro nf e
  refine Exists.elim e ?_
  intro a e
  refine Exists.elim e ?_
  intro b e
  refine Exists.elim e ?_
  intro J e
  refine Exists.elim e ?_
  intro d h
  have he := h.2.2.2.2.1
  have hq := h.2.2.2.2.2.1
  have E := h.2.2.2.2.2.2
  have R := E.2.2.2.2.2
  have hF : Module.finrank Rat F = 2^(j+cut41_offset) := cut41_tower_degree j
  have hn : Module.finrank Rat J = 3*2^(j+cut41_offset) := he.trans (congrArg (fun n : Nat => 3*n) hF)
  have hr : rootDiscriminant J = rootDiscriminant T.M :=
    (rootDiscriminant_eq_of_finiteUnramified F J R.2.1).trans (towerSmall_discriminant T j)
  refine Exists.intro L (Exists.intro l (Exists.intro nf (Exists.intro a
    (Exists.intro b (Exists.intro J (Exists.intro hq (Exists.intro d ?_)))))))
  refine And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (And.intro h.2.2.2.1 ?_)))
  refine And.intro hn (And.intro E.1 (And.intro E.2.1 (And.intro E.2.2.1
    (And.intro E.2.2.2.1 (And.intro E.2.2.2.2.1 ?_)))))
  refine And.intro R.1 (And.intro R.2.1 (And.intro R.2.2.1 (And.intro hr ?_)))
  refine Exists.elim (R.2.2.2 _ D.prime D.distinct D.partner (tower_omit_lies C)) ?_
  intro P hP
  exact tower_catalog_cubic d C he P hP.1 hP.2.1 hP.2.2

#print axioms tower41_cubic_fields
end OddLayers
