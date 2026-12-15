import DegreeTwo
import AnalyticCeiling
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Combine residue-field obstructions and the logarithmic prime budget.
The ten primes are the norm-29 type and the nine retained census primes.
This formulation separates their inertia lower bounds from the universal
finite-field algebra used for the remaining primes. -/
namespace OddLayers
set_option autoImplicit false
open Real

theorem short_norm_dichotomy {F : Type*} [Field F] [Finite F]
    {p f : Nat} [CharP F p] (hp : Nat.Prime p) (hl : 7 <= p) (hf : 0 < f)
    (hq : Nat.card F = p^f) (hu : p^f < 10000)
    (he : small_split_forced p -> 4 <= f)
    (r : F) (hr : r^2 = 241)
    (hm : IsSquare (-1 : F)) (h2 : IsSquare (2 : F)) (h3 : IsSquare (3 : F))
    (h5 : IsSquare (5 : F))
    (ha : IsSquare (2 * (-142022136 + 9148450*r)))
    (hb : IsSquare (2 * (-6101 - 393*r)))
    (hc : IsSquare (2 * (62 - 4*r)))
    (hd : IsSquare (2 * (652 - 42*r))) : p^f = 2401 := by
  have upper : f < 5 := by
    by_contra h
    have t := (Nat.pow_le_pow_left hl 5).trans
      (Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 5 <= f))
    omega
  by_cases t : f = 1
  case pos =>
    subst f
    rw [pow_one] at hu hq
    exact (first_power_excluded hp hl hu hq r hr hm h2 h3 h5 ha hb hc hd).elim
  by_cases t2 : f = 2
  case pos =>
    subst f
    have h : p < 100 := by
      by_contra hf'
      have := Nat.pow_le_pow_left (by omega : 100 <= p) 2
      omega
    have := he (residue_quadratic_forces_split hp hl h hq r hr ha hb hc hd)
    omega
  by_cases t3 : f = 3
  case pos =>
    subst f
    have h : p < 22 := by
      by_contra hf'
      have := Nat.pow_le_pow_left (by omega : 22 <= p) 3
      omega
    exact (residue_cubic_excluded hp hl h hq r hr hm h2 h3 h5).elim
  have heq : f = 4 := by omega
  subst f
  have h : p < 11 := by
    by_contra hf'
    have := Nat.pow_le_pow_left (by omega : 11 <= p) 4
    omega
  have hp7 : forall i : Fin 11, Nat.Prime i.val -> 7 <= i.val -> i.val = 7 := by
    decide +kernel
  have hh : p = 7 := hp7 (Fin.mk p h) hp hl
  rw [hh]
  decide

/-- These are statements about one residue field, with no hypothesis on
its absolute norm beyond the residue degree formula. -/
structure residue_obstruction_at_small_norm (q : Nat) where
  p : Nat
  f : Nat
  F : Type
  [fieldF : Field F]
  [finiteF : Finite F]
  [charF : CharP F p]
  prime : Nat.Prime p
  lower : 7 <= p
  positive : 0 < f
  size : Nat.card F = p^f
  norm : q = p^f
  census : small_split_forced p -> 4 <= f
  r : F
  hr : r^2 = 241
  hm : IsSquare (-1 : F)
  h2 : IsSquare (2 : F)
  h3 : IsSquare (3 : F)
  h5 : IsSquare (5 : F)
  ha : IsSquare (2 * (-142022136 + 9148450*r))
  hb : IsSquare (2 * (-6101 - 393*r))
  hc : IsSquare (2 * (62 - 4*r))
  hd : IsSquare (2 * (652 - 42*r))

theorem dyadic_charge (b : Nat -> Real)
    (hb : forall j, 0 <= b j)
    (h9 : b 7 = 1/4) (h16 : b 14 = 1/32) (h25 : b 23 = 1/4)
    (h7 : b 2399 <= 1/4)
    (localData : forall j : Nat, j+2 < 10000 -> Not (j = 7) -> Not (j = 14) ->
      Not (j = 23) -> 0 < b j -> Nonempty (residue_obstruction_at_small_norm (j+2)))
    (sm : Summable (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))))
    (cap : tsum (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))) <=
      ((9 / 4 * log 2 + 1 / 2 * log 3615) - eulerMascheroniConstant -
        log (8 * Real.pi)) / 2)
    (s : Real) (hs : 1 <= s) :
    tsum (fun j : Nat => b j * (-log (1 - ((j:Real)+2) ^ (-s)))) < 423 / 10000 := by
  refine low_norm_ceiling b hb h9 h16 h25 h7 ?_ sm cap s hs
  intro j hu a c d e
  by_contra ne
  have hpos := lt_of_le_of_ne (hb j) (Ne.symm ne)
  let t := Classical.choice (localData j hu a c d hpos)
  let _ := t.fieldF
  let _ := t.finiteF
  let _ := t.charF
  have hi : t.p^t.f < 10000 := t.norm.symm.trans_lt hu
  have hn := short_norm_dichotomy t.prime t.lower t.positive t.size hi
    t.census t.r t.hr t.hm t.h2 t.h3 t.h5 t.ha t.hb t.hc t.hd
  have hx : j+2 = 2401 := t.norm.trans hn
  omega

#print axioms short_norm_dichotomy
#print axioms dyadic_charge

end OddLayers
