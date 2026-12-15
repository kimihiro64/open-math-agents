import FieldInput

/-! The same analytic comparison controls both members of the
interleaved construction. All choices are made at a single level. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis NumberField InfinitePlace Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

theorem cubic_arithmetic_level (j : Nat) {eta : Real} (he : 0 < eta)
    (h : tower41_zeta j (1+eta) + tower41_correction eta < 423/10000) :
    Nonempty (arithmetic_level (3*2^(j+cut41_offset)) 0) := by
  refine Exists.elim (tower41_cubic_fields j) ?_
  intro L h1
  refine Exists.elim h1 ?_
  intro fl h1
  refine Exists.elim h1 ?_
  intro nl h1
  refine Exists.elim h1 ?_
  intro kl h1
  refine Exists.elim h1 ?_
  intro al h1
  refine Exists.elim h1 ?_
  intro J h1
  refine Exists.elim h1 ?_
  intro q h1
  refine Exists.elim h1 ?_
  intro d e
  have hd := e.2.2.2.2.1
  have E := e.2.2.2.2.2
  have cm := E.1
  have hv := E.2.2.1
  have hc := E.2.2.2.2.1
  have R := E.2.2.2.2.2
  have hx := R.2.2.2.1
  have hdeg : Module.finrank Rat J = 3*Module.finrank Rat (towerSmall towerDataV2 j) := by
    unfold towerSmall
    rw [cut41_tower_degree]
    exact hd
  refine Nonempty.elim R.2.2.2.2 ?_
  intro C
  refine Nonempty.intro
    { F := J
      K := L
      c := d
      hc := E.2.1
      deg := hd
      real_pos := hv
      signature := level_cubic_theta _ _ (towerSmall_signature towerDataV2 j) hdeg hc
      unramified := R.1
      disc := ?_
      residue := lt_of_le_of_lt (tower41_cubic_debit j J L hv R.1 hx eta he) h
      primes := C }
  rw [hx]
  unfold disc_slack
  ring

theorem arithmetic_level_shift
    (hu : Filter.Eventually (fun j => exists eta : Real, And (0 < eta)
      (tower41_zeta j (1+eta) + tower41_correction eta < 423/10000)) atTop) :
    Filter.Eventually (fun k : Nat => And
      (Nonempty (arithmetic_level (2^k) 1))
      (Nonempty (arithmetic_level (3*2^k) 0))) atTop := by
  refine Exists.elim (eventually_atTop.mp hu) ?_
  intro m hm
  refine (eventually_ge_atTop (m+cut41_offset)).mono ?_
  intro k hk
  refine Exists.elim (hm (k-cut41_offset) (by omega)) ?_
  intro eta he
  have hd := dyadic_arithmetic_level (k-cut41_offset) he.1 he.2
  have hc := cubic_arithmetic_level (k-cut41_offset) he.1 he.2
  rw [Nat.sub_add_cancel (by omega : cut41_offset <= k)] at hd hc
  exact And.intro hd hc

#print axioms cubic_arithmetic_level
#print axioms arithmetic_level_shift
end OddLayers
