import PrimeNormGaps
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum

/-! Transfer the low-norm obstruction to prime ideals in the ring of integers.
The hypotheses on the roots live in the field. Integrality is proved
before reducing the roots in the residue field. -/

namespace OddLayers
open NumberField
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {K : Type} [Field K] [NumberField K]

structure genus_field_roots (L : Type) [Field L] where
  r : L
  hr : r^2 = 241
  hm : IsSquare (-1 : L)
  h2 : IsSquare (2 : L)
  h3 : IsSquare (3 : L)
  h5 : IsSquare (5 : L)
  ha : IsSquare (2 * (-142022136 + 9148450*r))
  hb : IsSquare (2 * (-6101 - 393*r))
  hc : IsSquare (2 * (62 - 4*r))
  hd : IsSquare (2 * (652 - 42*r))

theorem reduce_integral_square (x : RingOfIntegers K)
    (h : IsSquare (algebraMap (RingOfIntegers K) K x)) :
    IsSquare x := by
  refine Exists.elim (IsSquare.exists_sq _ h) ?_
  intro y hy
  have hi : IsIntegral (RingOfIntegers K) (y^2) :=
    IsIntegrallyClosed.isIntegral_iff.mpr (Exists.intro x hy)
  have hyi := IsIntegral.of_pow (by decide : 0 < 2) hi
  refine Exists.elim (IsIntegrallyClosed.isIntegral_iff.mp hyi) ?_
  intro z hz
  apply (isSquare_iff_exists_sq x).mpr
  refine Exists.intro z ?_
  apply IsFractionRing.injective (RingOfIntegers K) K
  rw [map_pow,hz,hy]

omit [NumberField K] in
theorem prime_degree_char {p : Nat} (hp : Nat.Prime p)
    (P : Ideal (RingOfIntegers K)) [P.IsMaximal]
    [hl : P.LiesOver (Ideal.span {(p : Int)})] :
    CharP (HasQuotient.Quotient (RingOfIntegers K) P) p := by
  apply (CharP.charP_iff_prime_eq_zero hp).mpr
  have h : Membership.mem (P.under Int) (p : Int) := by
    rw [hl.over.symm]
    exact Ideal.subset_span (Set.mem_singleton_iff.mpr rfl)
  have h' := (Ideal.mem_under Int P).mp h
  rw [(map_natCast (Ideal.Quotient.mk P) p).symm]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa using h'

theorem residue_data_of_ideal (R : genus_field_roots K)
    {p : Nat} (hp : Nat.Prime p) (hl : 7 <= p)
    (P : Ideal (RingOfIntegers K)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : Int)})]
    (he : small_split_forced p -> 4 <= P.inertiaDeg Int) :
    Nonempty (residue_obstruction_at_small_norm P.absNorm) := by
  have hpm : (Ideal.span {(p : Int)}).IsMaximal := by
    have hn : Not ((p : Int) = 0) := Int.natCast_ne_zero.mpr hp.ne_zero
    have hi := (Ideal.span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)
    exact hi.isMaximal (fun h => hn (Ideal.span_singleton_eq_bot.mp h))
  have hP : P.IsMaximal :=
    Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(p : Int)})
  let F := HasQuotient.Quotient (RingOfIntegers K) P
  let _ : Field F := Ideal.Quotient.field P
  have hnorm : P.absNorm = p ^ P.inertiaDeg Int := (Ideal.pow_inertiaDeg p P).symm
  have hsize : Nat.card F = p ^ P.inertiaDeg Int := hnorm
  have hf : Finite F := Nat.finite_of_card_ne_zero (by rw [hsize]; exact pow_ne_zero _ hp.ne_zero)
  have hchar : CharP F p := prime_degree_char hp P
  have hi : IsIntegral (RingOfIntegers K) (R.r^2) := by
    apply IsIntegrallyClosed.isIntegral_iff.mpr
    refine Exists.intro 241 ?_
    rw [map_ofNat,R.hr]
  refine Exists.elim (IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow (by decide : 0 < 2) hi)) ?_
  intro r hr
  have hsq : r^2 = 241 := by
    apply IsFractionRing.injective (RingOfIntegers K) K
    rw [map_pow,hr,R.hr,map_ofNat]
  let u := Ideal.Quotient.mk P
  have sq (x : RingOfIntegers K) (hx : IsSquare (algebraMap (RingOfIntegers K) K x)) :
      IsSquare (u x) := IsSquare.map u (reduce_integral_square x hx)
  have h0 : (u r)^2 = 241 := by rw [(map_pow u r 2).symm, hsq, map_ofNat]
  refine Nonempty.intro {
    p := p, f := P.inertiaDeg Int, F := F, prime := hp,
    lower := hl, positive := Ideal.inertiaDeg_pos P Int, size := hsize, norm := hnorm,
    census := he, r := u r, hr := h0, hm := ?hm, h2 := ?h2, h3 := ?h3, h5 := ?h5,
    ha := ?ha, hb := ?hb, hc := ?hc, hd := ?hd }
  case hm => simpa using sq (-1) (by simpa using R.hm)
  case h2 => simpa only [map_ofNat] using sq 2 (by rw [map_ofNat]; exact R.h2)
  case h3 => simpa only [map_ofNat] using sq 3 (by rw [map_ofNat]; exact R.h3)
  case h5 => simpa only [map_ofNat] using sq 5 (by rw [map_ofNat]; exact R.h5)
  case ha =>
    simpa only [map_mul,map_add,map_neg,map_ofNat] using sq (2 * (-142022136 + 9148450*r)) (by
      rw [map_mul,map_ofNat,map_add,map_neg,map_ofNat,map_mul,map_ofNat,hr]
      exact R.ha)
  case hb =>
    simpa only [map_mul,map_sub,map_neg,map_ofNat] using sq (2 * (-6101 - 393*r)) (by
      rw [map_mul,map_ofNat,map_sub,map_neg,map_ofNat,map_mul,map_ofNat,hr]
      exact R.hb)
  case hc =>
    simpa only [map_mul,map_sub,map_ofNat] using sq (2 * (62 - 4*r)) (by
      rw [map_mul,map_ofNat,map_sub,map_ofNat,map_mul,map_ofNat,hr]
      exact R.hc)
  case hd =>
    simpa only [map_mul,map_sub,map_ofNat] using sq (2 * (652 - 42*r)) (by
      rw [map_mul,map_ofNat,map_sub,map_ofNat,map_mul,map_ofNat,hr]
      exact R.hd)

#print axioms residue_data_of_ideal

end OddLayers
