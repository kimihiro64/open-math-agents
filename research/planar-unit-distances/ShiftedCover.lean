import UnitTransfer

/-! Coverage when the discriminant allowance is any g in [0,7].
The lower endpoints move by g and the upper endpoints by 36g/25.
No equality of the discriminant with its ceiling is needed. -/

namespace OddLayers
open Filter
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem interleaved_shifted_windows (g : Real) (hg : 0 <= g) (hg' : g <= 7)
    (x : Real) (k : Nat)
    (hx : 2 * (17.67905+g) * 2^k <= x) :
    exists j : Nat, And (k <= j)
      (Or (And ((17.67905+g) * 2^(j+1) <= x) (x <= (30.395+36/25*g) * 2^(j+1)))
          (And ((19.974+g) * (3 * 2^j) <= x) (x <= (23.6192+36/25*g) * (3 * 2^j)))) := by
  have hp : 0 < 17.67905+g := by linarith
  have hk : (2 : Real)^k <= x / (2 * (17.67905+g)) :=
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
  by_cases hb : x <= (30.395+36/25*g) * 2^(j+1)
  case pos =>
    refine Or.inl (And.intro ?_ hb)
    rw [pow_succ]
    linarith only [hl]
  case neg =>
    rw [pow_succ] at hb
    have m := mul_nonneg hg ht.le
    have t := mul_le_mul_of_nonneg_right hg' ht.le
    exact Or.inr (And.intro (by linarith only [ht, hb,t]) (by linarith only [ht, hu,m]))

theorem two_shifted_windows (g : Real) (hg : 0 <= g) (hg' : g <= 7) (J : Nat)
    (ha : forall j : Nat, J <= j -> forall x : Real,
      (17.67905+g) * 2^(j+1) <= x -> x <= (30.395+36/25*g) * 2^(j+1) ->
      finite_window_bound (2^(j+1)) x)
    (hb : forall j : Nat, J <= j -> forall x : Real,
      (19.974+g) * (3 * 2^j) <= x -> x <= (23.6192+36/25*g) * (3 * 2^j) ->
      finite_window_bound (3 * 2^j) x) (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  have hpower := pow_unbounded_of_one_lt (80000 * (8 * max T 1))
    (show (1 : Real) < 2 by norm_num)
  let k := max J hpower.choose
  have lim : Tendsto (fun n : Nat => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := (tendsto_atTop.mp lim (2 * (17.67905+g) * 2^k)).and
    (eventually_ge_atTop (1 : Nat))
  refine hlarge.mono ?_
  intro n hn
  have hn' : 0 < (n : Real) := by exact_mod_cast (show 0 < n from hn.2)
  refine Exists.elim (interleaved_shifted_windows g hg hg' (Real.log n) k hn.1) ?_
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

#print axioms interleaved_shifted_windows
#print axioms two_shifted_windows
end OddLayers
