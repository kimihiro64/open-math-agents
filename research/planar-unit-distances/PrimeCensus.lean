import PrimeMultiplicity

/-! Prime-ideal version of the low-norm argument. Use the actual
residue degrees at two, three and five, and the ten-prime lower
bounds. The normalization uses the absolute field degree. -/

namespace OddLayers
open NumberField IsDedekindDomain
set_option autoImplicit false
set_option maxHeartbeats 2100000

structure restricted_prime_types (K : Type) [Field K] : Prop where
  two : forall P : Ideal (RingOfIntegers K), P.IsPrime ->
    P.LiesOver (Ideal.span {(2 : Int)}) -> P.inertiaDeg Int = 4
  three : forall P : Ideal (RingOfIntegers K), P.IsPrime ->
    P.LiesOver (Ideal.span {(3 : Int)}) -> P.inertiaDeg Int = 2
  five : forall P : Ideal (RingOfIntegers K), P.IsPrime ->
    P.LiesOver (Ideal.span {(5 : Int)}) -> P.inertiaDeg Int = 2
  census : forall p : Nat, small_split_forced p ->
    forall P : Ideal (RingOfIntegers K), P.IsPrime ->
    P.LiesOver (Ideal.span {(p : Int)}) -> 4 <= P.inertiaDeg Int

theorem short_ideal_norm (K : Type) [Field K] [NumberField K]
    (g : genus_field_roots K) (t : restricted_prime_types K)
    (P : Ideal (RingOfIntegers K)) [hP : P.IsPrime]
    (p : Nat) (hp : p.Prime) [hl : P.LiesOver (Ideal.span {(p : Int)})]
    (hu : P.absNorm < 10000) :
    Or (P.absNorm = 9) (Or (P.absNorm = 16) (Or (P.absNorm = 25) (P.absNorm = 2401))) := by
  have he := (Ideal.pow_inertiaDeg p P).symm
  by_cases h : 7 <= p
  . have hw := residue_data_of_ideal g hp h P (fun u => t.census p u P hP hl)
    refine Nonempty.elim hw ?_
    intro w
    let _ := w.fieldF
    let _ := w.finiteF
    let _ := w.charF
    have hi : w.p^w.f < 10000 := w.norm.symm.trans_lt hu
    have hh := short_norm_dichotomy w.prime w.lower w.positive w.size hi
      w.census w.r w.hr w.hm w.h2 w.h3 w.h5 w.ha w.hb w.hc w.hd
    exact Or.inr (Or.inr (Or.inr (w.norm.trans hh)))
  have hsmall : forall j : Fin 7, j.val.Prime ->
      Or (j.val = 2) (Or (j.val = 3) (j.val = 5)) := by decide
  have hj : Or (p = 2) (Or (p = 3) (p = 5)) :=
    hsmall (Fin.mk p (by omega)) hp
  rcases hj with rfl | rfl | rfl
  . rw [t.two P hP (by simpa using hl)] at he
    exact Or.inr (Or.inl he)
  . rw [t.three P hP (by simpa using hl)] at he
    exact Or.inl he
  . rw [t.five P hP (by simpa using hl)] at he
    exact Or.inr (Or.inr (Or.inl he))

theorem short_ideal_density (K : Type) [Field K] [NumberField K]
    (g : genus_field_roots K) (t : restricted_prime_types K)
    (q : Nat) (hq : 1 < q) (hu : q < 10000)
    (h9 : Not (q = 9)) (h16 : Not (q = 16)) (h25 : Not (q = 25))
    (A : Type) [Finite A] (P : A -> Ideal (RingOfIntegers K))
    (hi : Function.Injective P) (hp : forall a, (P a).IsPrime)
    (hn : forall a, (P a).absNorm = q)
    (hl : forall a, (P a).LiesOver (Ideal.span {(q.minFac : Int)})) :
    And ((Nat.card A : Real) / Module.finrank Rat K <= 1/4)
      (Not (q = 2401) -> (Nat.card A : Real) / Module.finrank Rat K = 0) := by
  by_cases h : q = 2401
  . subst q
    refine And.intro (normalized_2401 K A P hi hp ?_ hn) (fun n => (n rfl).elim)
    intro a
    have e := hl a
    have hh : Nat.minFac 2401 = 7 :=
      (show Nat.Prime 7 from by decide).pow_minFac (by decide : Not ((4 : Nat) = 0))
    rw [hh] at e
    simpa using e
  have hempty : IsEmpty A := by
    constructor
    intro a
    have hpa := hp a
    have hla := hl a
    have z := short_ideal_norm K g t (P a) _ (Nat.minFac_prime hq.ne')
      ((hn a).trans_lt hu)
    rw [hn] at z
    rcases z with e | e | e | e
    . exact h9 e
    . exact h16 e
    . exact h25 e
    . exact h e
  simp

#print axioms short_ideal_norm
#print axioms short_ideal_density

end OddLayers
