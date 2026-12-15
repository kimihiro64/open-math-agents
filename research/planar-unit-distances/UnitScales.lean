import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cover all large logarithmic cardinalities by interleaving two sequences
of allowed degrees. The index can be subject to an arbitrary tail cutoff.
This is the step absent from a pure sequence theorem. -/

namespace OddLayers

theorem interleaved_windows (x : Real) (k : Nat)
    (hx : 2 * 17.67905 * 2^k <= x) :
    exists j : Nat, And (k <= j)
      (Or (And (17.67905 * 2^(j+1) <= x) (x <= 30.395 * 2^(j+1)))
          (And (19.974 * (3 * 2^j) <= x) (x <= 23.6192 * (3 * 2^j)))) := by
  have hk : (2 : Real)^k <= x / (2 * 17.67905) :=
    by field_simp; linarith only [hx]
  have ho : (1 : Real) <= 2^k := by
    have hh : (1 : Nat) <= 2^k := by
      simpa only [pow_zero] using Nat.pow_le_pow_right (n := 2) (by decide) (Nat.zero_le k)
    exact_mod_cast hh
  have h := exists_nat_pow_near (ho.trans hk) (show (1 : Real) < 2 by norm_num)
  refine Exists.elim h ?_
  intro j hj
  have hm : k <= j := by
    by_contra hf
    have he : j + 1 <= k := by omega
    have hle : (2 : Nat)^(j+1) <= 2^k := Nat.pow_le_pow_right (by decide) he
    have hr : (2 : Real)^(j+1) <= 2^k := by exact_mod_cast hle
    exact (not_lt_of_ge (hr.trans hk)) hj.2
  refine Exists.intro j (And.intro hm ?_)
  have hl := hj.1
  have hu := hj.2
  field_simp at hl
  field_simp at hu
  rw [pow_succ] at hu
  have ht : (0 : Real) < 2^j := by positivity
  by_cases hb : x <= 30.395 * 2^(j+1)
  case pos =>
    refine Or.inl (And.intro ?_ hb)
    rw [pow_succ]
    linarith only [hl]
  case neg =>
    rw [pow_succ] at hb
    exact Or.inr (And.intro (by linarith only [ht, hb]) (by linarith only [ht, hu]))

#print axioms interleaved_windows

end OddLayers
