import CubicIdeals
import Mathlib.NumberTheory.RamificationInertia.Unramified

/-! A uniform arithmetic extension theorem. In addition to the relative
degree, it gives unramifiedness at all finite primes and the three lifts
of each retained prime ideal with exactly the original absolute norm. -/

namespace OddLayers
open NumberField
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

theorem cubic_unramified_all (D : cubic_orbit_data K L)
    (q : Ideal (RingOfIntegers K)) [q.IsPrime] :
    Algebra.IsUnramifiedIn (RingOfIntegers L) q := by
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP hq
  rw [<- Ideal.ramificationIdxIn_eq_ramificationIdx q P (AlgEquiv K L L),
    <- Ideal.card_inertia_eq_ramificationIdxIn (G := AlgEquiv K L L) q P,
    cubic_ideal_inertia D P, Subgroup.card_bot]

theorem cubic_split_selected (D : cubic_orbit_data K L)
    (p : Nat) (hp : p.Prime)
    (hs : Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))))
    (q : Ideal (RingOfIntegers K)) [q.IsPrime] [q.LiesOver (Ideal.span {(p : Int)})] :
    And ((q.primesOver (RingOfIntegers L)).ncard = 3)
      (forall P : Ideal (RingOfIntegers L), P.IsPrime -> P.LiesOver q ->
       And (P.inertiaDeg (RingOfIntegers K) = 1) (P.absNorm = q.absNorm)) := by
  have hP : Nonempty (q.primesOver (RingOfIntegers L)) := inferInstance
  refine Nonempty.elim hP ?_
  intro z
  let P := z.val
  have hpP : P.IsPrime := z.property.1
  have hqP : P.LiesOver q := z.property.2
  have hbase : P.LiesOver (Ideal.span {(p : Int)}) := Ideal.LiesOver.trans P q _
  have h_span : (Ideal.span {(p : Int)}).IsMaximal := by
    have hn : Not ((p : Int) = 0) := Int.natCast_ne_zero.mpr hp.ne_zero
    have hi := (Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)
    exact hi.isMaximal (fun h => hn (Ideal.span_singleton_eq_bot.mp h))
  have hpm := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : Int)})
  have hc := prime_degree_char hp P
  have hst := Ideal.card_stabilizer_eq (G := AlgEquiv K L L) q P
  rw [cubic_ideal_stabilizer D P p hs, Subgroup.card_bot] at hst
  have hn := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    q (RingOfIntegers L) (AlgEquiv K L L)
  rw [<- hst, mul_one, IsGalois.card_aut_eq_finrank, D.hd] at hn
  refine And.intro hn ?_
  intro Q hQ hL
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx q P (AlgEquiv K L L),
    (cubic_unramified_all D q).ramificationIdx_eq_one hqP, one_mul] at hst
  have hidx := hst.symm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg q Q (AlgEquiv K L L)] at hidx
  refine And.intro hidx ?_
  rw [<- Ideal.absNorm_pow_inertiaDeg q Q, hidx, pow_one]

theorem cubic_base_change (A : Type) [Field A] [NumberField A]
    (n : Nat) (hn : Module.finrank Rat A = 2^n) (g : genus_field_roots A) :
    exists (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra A E),
      And (FiniteDimensional A E)
      (And (IsGalois A E) (And (Module.finrank A E = 3)
        (And (forall q : Ideal (RingOfIntegers A), q.IsPrime ->
            Algebra.IsUnramifiedIn (RingOfIntegers E) q)
          (forall p : Nat, p.Prime ->
           Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241)))) ->
           forall q : Ideal (RingOfIntegers A), q.IsPrime ->
           q.LiesOver (Ideal.span {(p : Int)}) ->
           And ((q.primesOver (RingOfIntegers E)).ncard = 3)
            (forall P : Ideal (RingOfIntegers E), P.IsPrime -> P.LiesOver q ->
             And (P.inertiaDeg (RingOfIntegers A) = 1) (P.absNorm = q.absNorm)))))) := by
  refine Exists.elim (radical_from_genus g) ?_
  intro s hs
  refine Exists.elim (cubic_galois_field A n hn s hs) ?_
  intro E hE
  refine Exists.elim (hE) ?_
  intro i hE
  refine Exists.elim (hE) ?_
  intro j hE
  refine Exists.elim (hE) ?_
  intro a hE
  have hfin := hE.1
  have hgal := hE.2.1
  have hd := hE.2.2.1
  refine Exists.elim (hE.2.2.2) ?_
  intro r hr
  refine Nonempty.elim (cubic_ideal_data hd r hr.1 hr.2) ?_
  intro D
  refine Exists.intro E (Exists.intro i (Exists.intro j (Exists.intro a
    (And.intro hfin (And.intro hgal (And.intro hd (And.intro ?_ ?_)))))))
  . intro q hq
    exact cubic_unramified_all D q
  . intro p hp hs q hq hbase
    exact cubic_split_selected D p hp hs q

#print axioms cubic_unramified_all
#print axioms cubic_split_selected
#print axioms cubic_base_change

end OddLayers
