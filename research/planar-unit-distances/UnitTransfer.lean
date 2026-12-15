import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import UnitScales

/-! A uniform, exact-cardinality consumer of two geometric transfer estimates.
The estimates on the two families are explicit hypotheses. The sequenced
lower bound alone cannot fill them. -/

namespace OddLayers
set_option autoImplicit false
open Filter
open scoped Classical

noncomputable def ordered_unit_pairs (P Q : Finset Complex) : Nat :=
  ((P.product Q).filter (fun e => dist e.1 e.2 = 1)).card

def finite_window_bound (D x : Real) : Prop :=
  exists P Q : Finset Complex,
    And ((P.card : Real) + Q.card <= 4 * Real.exp (x - 3 * D / 160000))
        (Real.exp (x * (651 / 625) + D / 80000) / 4 <=
          (ordered_unit_pairs P Q : Real))

theorem eventually_planar_ratio (n : Nat) (hn : 0 < (n : Real)) (D T : Real)
    (hd : 80000 * (8 * max T 1) <= D)
    (hw : finite_window_bound D (Real.log n)) :
    exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real))) := by
  have hmax : 1 <= max T 1 := le_max_right _ _
  have hpoint : 4 <= Real.exp (3 * D / 160000) := by
    linarith only [hmax, hd, Real.add_one_le_exp (3 * D / 160000)]
  have hedge : 8 * T <= Real.exp (D / 80000) := by
    linarith only [hd, le_max_left T 1, Real.add_one_le_exp (D / 80000)]
  refine Exists.elim hw ?_
  intro P hh
  refine Exists.elim hh ?_
  intro Q hpair
  have hx := hpair.1
  have hz := hpair.2
  let U := Union.union P Q
  have hu : U.card <= n := by
    have cap : 4 * Real.exp (Real.log n - 3 * D / 160000) <= (n : Real) := by
      rw [Real.exp_sub, Real.exp_log hn]
      have hp := Real.exp_pos (3 * D / 160000)
      field_simp
      exact hpoint
    have ht : P.card + Q.card <= n := by
      exact_mod_cast hx.trans cap
    exact (Finset.card_union_le P Q).trans ht
  have hs := Infinite.exists_superset_card_eq U n hu
  let S := hs.choose
  have he : ordered_unit_pairs P Q <= ordered_unit_pairs S S := by
    apply Finset.card_le_card
    intro e h
    have h1 := Finset.mem_filter.mp h
    have h2 := Finset.mem_product.mp h1.1
    apply Finset.mem_filter.mpr
    refine And.intro (Finset.mem_product.mpr ?_) h1.2
    exact And.intro (hs.choose_spec.1 (Finset.subset_union_left h2.1))
      (hs.choose_spec.1 (Finset.subset_union_right h2.2))
  refine Exists.intro S (And.intro hs.choose_spec.2 ?_)
  have hr : (ordered_unit_pairs P Q : Real) <= ordered_unit_pairs S S := by exact_mod_cast he
  change Real.exp (Real.log n * (651 / 625) + D / 80000) / 4 <=
    (ordered_unit_pairs P Q : Real) at hz
  rw [Real.exp_add] at hz
  rw [Real.rpow_def_of_pos hn]
  have hp := Real.exp_pos (Real.log n * (651 / 625))
  have ht := mul_le_mul_of_nonneg_left hedge hp.le
  field_simp
  rw [mul_div_assoc]
  linarith only [ht, hz, hr]

theorem uniform_from_two_windows (J : Nat)
    (ha : forall j : Nat, J <= j -> forall x : Real,
      17.67905 * 2^(j+1) <= x -> x <= 30.395 * 2^(j+1) ->
      finite_window_bound (2^(j+1)) x)
    (hb : forall j : Nat, J <= j -> forall x : Real,
      19.974 * (3 * 2^j) <= x -> x <= 23.6192 * (3 * 2^j) ->
      finite_window_bound (3 * 2^j) x) (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  have hpower := pow_unbounded_of_one_lt (80000 * (8 * max T 1))
    (show (1 : Real) < 2 by norm_num)
  let k := max J hpower.choose
  have lim : Tendsto (fun n : Nat => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_atTop.mp lim (2 * 17.67905 * 2^k)).and
    (eventually_ge_atTop (1 : Nat))
  refine hlarge.mono ?_
  intro n hn
  have hn' : 0 < (n : Real) := by exact_mod_cast (show 0 < n from hn.2)
  refine Exists.elim (interleaved_windows (Real.log n) k hn.1) ?_
  intro j hj
  have hJ : J <= j := le_trans (le_max_left _ _) hj.1
  have hl : hpower.choose <= j := le_trans (le_max_right _ _) hj.1
  have hle : (2 : Real)^hpower.choose <= 2^j := by
    exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) hl
  have hd := hpower.choose_spec.le.trans hle
  have ht : 0 < (2 : Real)^j := by positivity
  apply Or.elim hj.2
  case left =>
    intro h
    apply eventually_planar_ratio n hn' _ T _ (ha j hJ _ h.1 h.2)
    rw [pow_succ]
    linarith only [ht, hd]
  case right =>
    intro h
    exact eventually_planar_ratio n hn' _ T (by linarith only [ht, hd]) (hb j hJ _ h.1 h.2)

#print axioms eventually_planar_ratio
#print axioms uniform_from_two_windows

end OddLayers
