import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Lifting the specified cubic. An explicit integer factor d of the
derivative is allowed, so the same lemma treats the nonsimple root at 3. -/

namespace OddLayers
open Polynomial
set_option autoImplicit false

noncomputable def cubic_polynomial : Polynomial Int :=
  X ^ 3 + C 27 * X + C 82

theorem cubic_hensel_root {p : Nat} [Fact p.Prime] (a d t u : Int)
    (hd : Not (d = 0)) (hf : a ^ 3 + 27 * a + 82 = d^2 * t)
    (hg : 3 * a ^ 2 + 27 = d * u)
    (ht : Dvd.dvd (p : Int) t) (hu : Not (Dvd.dvd (p : Int) u)) :
    exists x : PadicInt p, x ^ 3 + 27 * x + 82 = 0 := by
  have hF : aeval (a : PadicInt p) cubic_polynomial = ((d^2 * t : Int) : PadicInt p) := by
    rw [<- hf]
    simp [cubic_polynomial, map_ofNat]
  have hG : aeval (a : PadicInt p) cubic_polynomial.derivative =
      ((d * u : Int) : PadicInt p) := by
    rw [<- hg]
    simp [cubic_polynomial, Polynomial.derivative_pow, map_ofNat]
  have hv := (PadicInt.norm_int_lt_one_iff_dvd (p := p) t).mpr ht
  have hw := le_antisymm (PadicInt.norm_le_one (u : PadicInt p))
    (not_lt.mp (mt (PadicInt.norm_int_lt_one_iff_dvd (p := p) u).mp hu))
  have hp : 0 < Norm.norm (d : PadicInt p) := norm_pos_iff.mpr (Int.cast_ne_zero.mpr hd)
  refine Exists.elim (hensels_lemma (F := cubic_polynomial) (a := (a : PadicInt p)) ?_) ?_
  . rw [hF, hG, Int.cast_mul, Int.cast_mul, Int.cast_pow, norm_mul, norm_pow,
        norm_mul, hw, mul_one]
    exact mul_lt_of_lt_one_right (pow_pos hp 2) hv
  . intro y hy
    exact Exists.intro y (by simpa [cubic_polynomial, map_ofNat] using hy.1)

theorem cubic_local_root (p : Nat) [Fact p.Prime]
    (h : Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241))))) :
    exists x : PadicInt p, x ^ 3 + 27 * x + 82 = 0 := by
  rcases h with rfl | rfl | rfl | rfl | rfl
  . apply cubic_hensel_root 0 1 82 27 <;> decide
  . apply cubic_hensel_root 8 3 90 73 <;> decide
  . apply cubic_hensel_root 3 1 190 54 <;> decide
  . apply cubic_hensel_root 0 1 82 27 <;> decide
  . apply cubic_hensel_root 143 1 2928150 61374 <;> decide

#print axioms cubic_hensel_root
#print axioms cubic_local_root

end OddLayers
