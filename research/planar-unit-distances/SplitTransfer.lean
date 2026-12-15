import CubicSquare

/-! Lift an indexed family of disjoint conjugate prime pairs through
the cubic square. Each original label acquires an independent index in
Fin 3. The norm, partner equation and injectivity use actual ideals. -/

namespace OddLayers
open NumberField IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {F K L : Type} [Field F] [Field K] [Field L]
    [NumberField F] [NumberField K] [NumberField L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    [Algebra.IsQuadraticExtension F K] [IsGalois K L]

theorem triple_prime_pairs {S : Type} (D : cubic_orbit_data K L)
    (J : IntermediateField F L)
    (c : AlgEquiv F K K) (d : AlgEquiv J L L)
    (h : forall x : K, algebraMap K L (c x) = d (algebraMap K L x))
    (q : Prod S Bool -> HeightOneSpectrum (RingOfIntegers K))
    (hq : Function.Injective (fun a => (q a).asIdeal))
    (hpartner : forall s : S, (q (s,true)).asIdeal =
      (q (s,false)).asIdeal.map (RingOfIntegers.mapRingHom c.toRingHom))
    (hs : forall s : S, exists p : Nat, And p.Prime
      (And (Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))))
        ((q (s,false)).asIdeal.LiesOver (Ideal.span {(p : Int)})))) :
    exists P : Prod (Prod S (Fin 3)) Bool -> HeightOneSpectrum (RingOfIntegers L),
      And (Function.Injective (fun a => (P a).asIdeal))
       (And (forall s, (P (s,true)).asIdeal =
          (P (s,false)).asIdeal.map (RingOfIntegers.mapRingHom d.toRingHom))
         (forall s, (P (s,false)).asIdeal.absNorm = (q (s.1,false)).asIdeal.absNorm)) := by
  let A := fun s : S => (q (s,false)).asIdeal
  let B := fun s : S => (A s).primesOver (RingOfIntegers L)
  have split : forall s, And (Nat.card (B s) = 3)
      (forall v : B s, v.val.absNorm = (A s).absNorm) := by
    intro s
    refine Exists.elim (hs s) ?_
    intro p hp
    have hl := hp.2.2
    have hq0 : (A s).IsPrime := (q (s,false)).isPrime
    have hb := cubic_split_selected D p hp.1 hp.2.1 (A s)
    rw [Nat.card_coe_set_eq]
    exact And.intro hb.1 (fun v => (hb.2 v.val v.property.1 v.property.2).2)
  have hb : forall s, Finite (B s) := fun s =>
    Nat.finite_of_card_ne_zero (by rw [(split s).1]; decide)
  let e := fun s : S => (Finite.equivFinOfCardEq (split s).1).symm
  let U := fun s : S => fun i : Fin 3 => (e s i).val
  let m := RingOfIntegers.mapRingHom d.toRingHom
  let V := fun a : Prod (Prod S (Fin 3)) Bool =>
    if a.2 then (U a.1.1 a.1.2).map m else U a.1.1 a.1.2
  have under : forall s i b,
      (V ((s,i),b)).under (RingOfIntegers K) = (q (s,b)).asIdeal := by
    intro s i b
    have hu : (U s i).under (RingOfIntegers K) = A s :=
      (e s i).property.2.over.symm
    cases b
    . exact hu
    . change ((U s i).map m).under (RingOfIntegers K) = _
      unfold m
      rw [conjugate_prime_under J c d h, hu, hpartner]
  have prime : forall a, (V a).IsPrime := by
    intro v
    cases v
    rename_i u b
    cases u
    rename_i s i
    have hu : (U s i).IsPrime := (e s i).property.1
    cases b
    . exact hu
    . exact Ideal.map_isPrime_of_equiv (RingOfIntegers.mapRingEquiv d.toRingEquiv)
  have nz : forall a, Not (V a = Bot.bot) := by
    intro v
    cases v
    rename_i u b
    cases u
    rename_i s i
    have hl : (V ((s,i),b)).LiesOver (q (s,b)).asIdeal :=
      Ideal.LiesOver.mk (under s i b).symm
    exact Ideal.ne_bot_of_liesOver_of_ne_bot (q (s,b)).ne_bot _
  let P := fun a => HeightOneSpectrum.mk (V a) (prime a) (nz a)
  refine Exists.intro P (And.intro ?_ (And.intro (fun s => rfl)
    (fun s => (split s.1).2 (e s.1 s.2))))
  intro v w ha
  cases v
  rename_i u b
  cases u
  rename_i s i
  cases w
  rename_i z a
  cases z
  rename_i t j
  change V ((s,i),b) = V ((t,j),a) at ha
  have hq' := congrArg (Ideal.under (RingOfIntegers K)) ha
  rw [under, under] at hq'
  have hbase := hq hq'
  have ht : s = t := congrArg Prod.fst hbase
  have hba : b = a := congrArg Prod.snd hbase
  subst t
  subst a
  have hui : U s i = U s j := by
    cases b
    . exact ha
    . have hj : Function.Bijective m := (RingOfIntegers.mapRingEquiv d.toRingEquiv).bijective
      change (U s i).map m = (U s j).map m at ha
      rw [<- Ideal.comap_map_of_bijective m hj (I := U s i),
        <- Ideal.comap_map_of_bijective m hj (I := U s j), ha]
  have hij := (e s).injective (show e s i = e s j from Subtype.ext hui)
  rw [hij]

#print axioms triple_prime_pairs

end OddLayers
