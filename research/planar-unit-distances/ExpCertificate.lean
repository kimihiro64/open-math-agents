import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Binary exponentiation with directed integer rounding. A logarithm
certificate only needs natural multiplications, comparisons and divisions.
The precision is fixed, while the bit length of the exponent is arbitrary. -/

namespace OddLayers
namespace BinaryLog
open Real
set_option autoImplicit false
set_option maxHeartbeats 2300000

def ticks : Nat := 10000000000000000
def unitScale : Nat := ticks*ticks

def multiplier (up : Bool) (r : Nat) : Nat :=
  if r = 0 then unitScale else unitScale+ticks+(if up then 2 else 0)

def exp_integer (up : Bool) : Nat -> Nat -> Nat
  | 0, _ => unitScale
  | k+1, n => if n = 0 then unitScale else
      let a := exp_integer up k (n/2)
      (a*a*multiplier up (n%2))/(unitScale*unitScale) + (if up then 1 else 0)

theorem unitScale_positive : 0 < (unitScale:Real) := by norm_num [unitScale,ticks]

theorem one_digit_exp (r : Nat) (hr : r < 2) :
    And ((multiplier false r : Real) <= unitScale * exp (r/(ticks:Real)))
        ((unitScale:Real) * exp (r/(ticks:Real)) <= multiplier true r) := by
  have hs : Or (r = 0) (r = 1) := by omega
  rcases hs with rfl | rfl
  . simp [multiplier]
  . have a := Real.add_one_le_exp (1/(ticks:Real))
    have b := Real.add_one_le_exp (-(1/(ticks:Real)))
    have hp := Real.exp_pos (1/(ticks:Real))
    have e := mul_le_mul_of_nonneg_right b hp.le
    rw [<- exp_add, neg_add_cancel, exp_zero] at e
    norm_num [multiplier,unitScale,ticks] at *
    constructor <;> linarith

theorem directed_product (a b c d : Nat) (X Y : Real)
    (ha : (a:Real) <= unitScale*X) (hb : (unitScale:Real)*X <= b)
    (hc : (c:Real) <= unitScale*Y) (hd : (unitScale:Real)*Y <= d) :
    And (((a*a*c/(unitScale*unitScale) : Nat):Real) <= unitScale*(X*X*Y))
      ((unitScale:Real)*(X*X*Y) <= ((b*b*d/(unitScale*unitScale)+1 : Nat):Real)) := by
  have h0 := unitScale_positive
  have hx : 0 <= (unitScale:Real)*X := (Nat.cast_nonneg a).trans ha
  have hy : 0 <= (unitScale:Real)*Y := (Nat.cast_nonneg c).trans hc
  have hu : 0 < unitScale*unitScale := by decide
  have h1 := mul_le_mul (mul_self_le_mul_self (by positivity) ha) hc (by positivity)
    (mul_self_nonneg _)
  have h2 := mul_le_mul (mul_self_le_mul_self hx hb) hd hy (mul_self_nonneg _)
  have hl : (((a*a*c/(unitScale*unitScale) : Nat):Real))*(unitScale*unitScale) <=
      (a:Real)*a*c := by exact_mod_cast Nat.div_mul_le_self (a*a*c) (unitScale*unitScale)
  have hh : (b:Real)*b*d <= (unitScale:Real)*unitScale*
      ((b*b*d/(unitScale*unitScale)+1 : Nat):Real) := by
    exact_mod_cast (Nat.lt_mul_div_succ (b*b*d) hu).le
  have hp : 0 < (unitScale:Real)*unitScale := by positivity
  constructor
  . apply le_of_mul_le_mul_right _ hp
    linarith only [hl,h1]
  . apply le_of_mul_le_mul_left _ hp
    linarith only [hh,h2]

theorem exp_integer_bounds (k n : Nat) (hn : n < 2^k) :
    And ((exp_integer false k n : Real) <= unitScale * exp (n/(ticks:Real)))
      ((unitScale:Real) * exp (n/(ticks:Real)) <= exp_integer true k n) := by
  induction k generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    simp [exp_integer]
  | succ k ih =>
    by_cases hz : n = 0
    . subst n
      simp [exp_integer]
    have hhalf : n/2 < 2^k := by rw [pow_succ] at hn; omega
    have ha := ih (n/2) hhalf
    have hb := one_digit_exp (n%2) (Nat.mod_lt _ (by decide))
    have h := directed_product _ _ _ _ _ _ ha.1 ha.2 hb.1 hb.2
    have he : (n:Real)/ticks =
        ((n/2:Nat):Real)/ticks + ((n/2:Nat):Real)/ticks + ((n%2:Nat):Real)/ticks := by
      have ha' : ((n%2:Nat):Real)+2*((n/2:Nat):Real) = n := by
        exact_mod_cast Nat.mod_add_div n 2
      rw [<- ha']
      ring
    rw [he, Real.exp_add, Real.exp_add]
    simpa only [exp_integer, ite_eq_right hz, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero] using h

#print axioms exp_integer_bounds

end BinaryLog
end OddLayers
