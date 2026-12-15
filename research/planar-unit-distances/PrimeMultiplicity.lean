import CubicBaseChange

/-! A residue-degree divisor in the prime count. No Galois or uniform
type hypothesis is made for the primes over seven. This controls the
last low-norm exception at 2401 in the limiting Euler sum. -/

namespace OddLayers
open NumberField IsDedekindDomain
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem prime_fiber_multiplicity (K : Type) [Field K] [NumberField K]
    (p f : Nat) (hp : p.Prime)
    (A : Type) [Finite A] (P : A -> Ideal (RingOfIntegers K))
    (hinj : Function.Injective P) (hP : forall a, (P a).IsPrime)
    (hl : forall a, (P a).LiesOver (Ideal.span {(p : Int)}))
    (hf : forall a, f <= (P a).inertiaDeg Int) :
    Nat.card A * f <= Module.finrank Rat K := by
  let q := Ideal.span {(p : Int)}
  have : Fact p.Prime := Fact.mk hp
  have hqp : q.IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let B := q.primesOver (RingOfIntegers K)
  let _ : Fintype B := (Algebra.QuasiFinite.finite_primesOver q).fintype
  let g : A -> B := fun a => Subtype.mk (P a) (And.intro (hP a) (hl a))
  have hg : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
  let _ : Fintype A := Fintype.ofFinite A
  let w : B -> Nat := fun b => b.val.ramificationIdx Int * b.val.inertiaDeg Int
  have he := Ideal.sum_ramification_inertia_eq_finrank q (RingOfIntegers K)
  rw [RingOfIntegers.rank] at he
  have hle : forall a, f <= w (g a) := by
    intro a
    have ha := hP a
    exact (hf a).trans (Nat.le_mul_of_pos_left _ ((P a).ramificationIdx_pos Int))
  calc
    Nat.card A * f = Finset.univ.sum (fun _ : A => f) := by
      rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ <= Finset.univ.sum (fun a => w (g a)) := Finset.sum_le_sum (fun a _ => hle a)
    _ = (Finset.univ.image g).sum w :=
      (Finset.sum_image (f := w) hg.injOn).symm
    _ <= Finset.univ.sum w := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = Module.finrank Rat K := he

theorem normalized_2401 (K : Type) [Field K] [NumberField K]
    (A : Type) [Finite A] (P : A -> Ideal (RingOfIntegers K))
    (hinj : Function.Injective P) (hP : forall a, (P a).IsPrime)
    (hl : forall a, (P a).LiesOver (Ideal.span {(7 : Int)}))
    (hN : forall a, (P a).absNorm = 2401) :
    (Nat.card A : Real) / Module.finrank Rat K <= 1/4 := by
  have hp : Nat.Prime 7 := by decide
  have hd : forall a, 4 <= (P a).inertiaDeg Int := by
    intro a
    have ha := hP a
    have hq := hl a
    have hpow : 7^(P a).inertiaDeg Int = (7 : Nat)^4 :=
      (Ideal.pow_inertiaDeg 7 (P a)).trans (hN a)
    by_contra h
    exact (Nat.pow_lt_pow_right hp.one_lt (lt_of_not_ge h)).ne hpow
  have hdeg := prime_fiber_multiplicity K 7 4 hp A P hinj hP hl hd
  have hr : 0 < (Module.finrank Rat K : Real) := by
    exact_mod_cast Module.finrank_pos (R := Rat) (M := K)
  have hw : (Nat.card A : Real)*4 <= (Module.finrank Rat K : Real) := by exact_mod_cast hdeg
  field_simp
  linarith

#print axioms prime_fiber_multiplicity
#print axioms normalized_2401

end OddLayers
