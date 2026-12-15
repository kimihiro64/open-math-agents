import CubicDescent

/-! Compatibility of the two quadratic automorphisms. Any nontrivial
one upstairs restricts to the specified one downstairs because the
intervening Galois degree is three. This also identifies the
contractions of conjugate prime ideals. -/

namespace OddLayers
open NumberField
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {F K L : Type} [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Algebra.IsQuadraticExtension F K]

theorem cubic_conjugation_lift [IsGalois K L]
    (hd : Module.finrank K L = 3)
    (J : IntermediateField F L) [Algebra.IsQuadraticExtension J L]
    (c : AlgEquiv F K K) (hc : Not (c = 1)) :
    exists d : AlgEquiv J L L, And (Not (d = 1))
      (forall x : K, algebraMap K L (c x) = d (algebraMap K L x)) := by
  have hK : Nat.card (AlgEquiv F K K) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have hL : Nat.card (AlgEquiv J L L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have he := (Nat.card_eq_two_iff' (1 : AlgEquiv J L L)).mp hL
  refine Exists.elim he.exists ?_
  intro d hd1
  let g := d.restrictScalars F
  let e := g.restrictNormal K
  have hmap : forall x : K, algebraMap K L (e x) = d (algebraMap K L x) :=
    fun x => AlgEquiv.restrictNormal_commutes g K x
  have hne : Not (e = 1) := by
    intro h
    have hfix : forall x : K, d (algebraMap K L x) = algebraMap K L x := by
      intro x
      rw [<- hmap, h]
      rfl
    let u : AlgEquiv K L L := { d.toRingEquiv with commutes' := hfix }
    have htwo := pow_card_eq_one' (x := d)
    have hthree := pow_card_eq_one' (x := u)
    rw [hL, pow_two] at htwo
    rw [IsGalois.card_aut_eq_finrank, hd, pow_succ, pow_two] at hthree
    apply hd1
    apply AlgEquiv.ext
    intro x
    have h2 := DFunLike.congr_fun htwo (d x)
    have h3 := DFunLike.congr_fun hthree x
    change d (d (d x)) = d x at h2
    change d (d (d x)) = x at h3
    exact h2.symm.trans h3
  have hEq : e = c := ((Nat.card_eq_two_iff' 1).mp hK).unique hne hc
  rw [hEq] at hmap
  exact Exists.intro d (And.intro hd1 hmap)

theorem conjugate_prime_under (J : IntermediateField F L)
    (c : AlgEquiv F K K) (d : AlgEquiv J L L)
    (h : forall x : K, algebraMap K L (c x) = d (algebraMap K L x))
    (P : Ideal (RingOfIntegers L)) :
    (P.map (RingOfIntegers.mapRingHom d.toRingHom)).under (RingOfIntegers K) =
      (P.under (RingOfIntegers K)).map (RingOfIntegers.mapRingHom c.toRingHom) := by
  let a := RingOfIntegers.mapRingEquiv c.toRingEquiv
  let b := RingOfIntegers.mapRingEquiv d.toRingEquiv
  let i := algebraMap (RingOfIntegers K) (RingOfIntegers L)
  have comm : forall x : RingOfIntegers K, i (a x) = b (i x) := by
    intro x
    exact RingOfIntegers.ext (h x)
  have inv : b.symm.toRingHom.comp i = i.comp a.symm.toRingHom := by
    apply RingHom.ext
    intro x
    change b.symm (i x) = i (a.symm x)
    apply b.injective
    rw [b.apply_symm_apply, <- comm, a.apply_symm_apply]
  change (P.map b.toRingHom).comap i = (P.comap i).map a.toRingHom
  rw [RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
    Ideal.map_comap_of_equiv b, Ideal.map_comap_of_equiv a]
  exact congrArg (fun w : RingHom (RingOfIntegers K) (RingOfIntegers L) => Ideal.comap w P) inv

#print axioms cubic_conjugation_lift
#print axioms conjugate_prime_under

end OddLayers
