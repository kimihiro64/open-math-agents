import SplitTransfer

/-! The complete cubic operation on one input level, before transfer
of the analytic residue estimate. All three prime pairs are indexed
by the same three-element set, preserving the original label. -/

namespace OddLayers
open NumberField InfinitePlace IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cubic_level_transfer
    (F K : Type) [Field F] [Field K] [NumberField F] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
    (n : Nat) (hn : Module.finrank Rat F = 2^n)
    (hr : 0 < nrRealPlaces F) (g : genus_field_roots K)
    (hu : forall (p : Ideal (RingOfIntegers K)) (_ : p.IsMaximal),
        Algebra.IsUnramifiedAt (RingOfIntegers F) p)
    (c : AlgEquiv F K K) (hc : Not (c = 1)) :
    exists (L : Type) (_ : Field L) (_ : NumberField L)
      (_ : Algebra K L) (_ : Algebra F L) (J : IntermediateField F L)
      (d : AlgEquiv J L L),
    And (IsScalarTower F K L)
    (And (IsGalois K L)
    (And (Module.finrank K L = 3)
    (And (Module.finrank F J = 3)
    (And (Module.finrank Rat J = 3 * Module.finrank Rat F)
    (And (Algebra.IsQuadraticExtension J L)
    (And (IsTotallyComplex L)
    (And (Not (d = 1))
    (And (0 < nrRealPlaces J)
    (And (nrRealPlaces J <= 3 * nrRealPlaces F)
    (And (3 * nrComplexPlaces F <= nrComplexPlaces J)
    (And (forall (P : Ideal (RingOfIntegers L)) (_ : P.IsMaximal),
           Algebra.IsUnramifiedAt (RingOfIntegers J) P)
    (And (forall (Q : Ideal (RingOfIntegers J)) (_ : Q.IsMaximal),
           Algebra.IsUnramifiedAt (RingOfIntegers F) Q)
    (And (forall (P : Ideal (RingOfIntegers L)) (_ : P.IsMaximal),
           Algebra.IsUnramifiedAt (RingOfIntegers K) P)
     (forall (S : Type) (q : Prod S Bool -> HeightOneSpectrum (RingOfIntegers K)),
       Function.Injective (fun a => (q a).asIdeal) ->
       (forall s : S, (q (s,true)).asIdeal =
         (q (s,false)).asIdeal.map (RingOfIntegers.mapRingHom c.toRingHom)) ->
       (forall s : S, exists p : Nat, And p.Prime
         (And (Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))))
           ((q (s,false)).asIdeal.LiesOver (Ideal.span {(p : Int)})))) ->
       exists P : Prod (Prod S (Fin 3)) Bool -> HeightOneSpectrum (RingOfIntegers L),
         And (Function.Injective (fun a => (P a).asIdeal))
           (And (forall s, (P (s,true)).asIdeal =
             (P (s,false)).asIdeal.map (RingOfIntegers.mapRingHom d.toRingHom))
             (forall s, (P (s,false)).asIdeal.absNorm = (q (s.1,false)).asIdeal.absNorm)))))))))))))))) := by
  have hk := Algebra.IsQuadraticExtension.finrank_eq_two F K
  have hnk : Module.finrank Rat K = 2^(n+1) := by
    rw [<- Module.finrank_mul_finrank Rat F K, hn, hk, pow_succ]
  refine Exists.elim (radical_from_genus g) ?_
  intro s hs
  refine Exists.elim (cubic_galois_field K (n+1) hnk s hs) ?_
  intro L e
  refine Exists.elim e ?_
  intro i e
  refine Exists.elim e ?_
  intro j e
  refine Exists.elim e ?_
  intro k e
  have hgal := e.2.1
  have hd := e.2.2.1
  refine Exists.elim e.2.2.2 ?_
  intro r h
  refine Nonempty.elim (cubic_ideal_data hd r h.1 h.2) ?_
  intro D
  let a : Algebra F L := Algebra.compHom L (algebraMap F K)
  have ht : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine Exists.elim (cubic_intermediate F K L n hn hk hd r h.1 hr) ?_
  intro J hJ
  have hquad := hJ.2.2.1
  have hun := cubic_ramification_descent F K L D hu J
  refine Exists.elim (cubic_conjugation_lift hd J c hc) ?_
  intro d hdc
  refine Exists.intro L (Exists.intro i (Exists.intro j (Exists.intro k
    (Exists.intro a (Exists.intro J (Exists.intro d ?_))))))
  refine And.intro ht (And.intro hgal (And.intro hd (And.intro hJ.1
    (And.intro hJ.2.1 (And.intro hquad (And.intro (isTotallyComplex_of_algebra K L) ?_))))))
  refine And.intro hdc.1 (And.intro hJ.2.2.2.1 (And.intro hJ.2.2.2.2.1
    (And.intro hJ.2.2.2.2.2 (And.intro hun.1 (And.intro hun.2 (And.intro ?_ ?_))))))
  . intro P hP
    exact cubic_unramified_all D (P.under (RingOfIntegers K)) P inferInstance inferInstance
  . intro S q hq hpartner hsel
    exact triple_prime_pairs D J c d hdc.2 q hq hpartner hsel

#print axioms cubic_level_transfer

end OddLayers
