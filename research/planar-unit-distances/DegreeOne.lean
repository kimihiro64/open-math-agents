import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The degree-one test below uses both signs of the square root of 241.
The four mixed radicands have been multiplied by the square 4. -/

namespace OddLayers
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev eval_genus (p q : Nat) (a : Int) : Prop :=
  Or (Int.ModEq (p : Int) a 0) (Int.ModEq (p : Int) (a^((q-1)/2)) 1)

theorem genus_square_test {F : Type*} [Field F] [Finite F] {p q : Nat}
    [CharP F p] (hq : Nat.card F = q) (ho : 2*((q-1)/2) = q-1)
    (a : Int) (ha : IsSquare (a : F)) : eval_genus p q a := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  refine Exists.elim (IsSquare.exists_sq _ ha) ?_
  intro y hy
  by_cases h : y = 0
  case pos =>
    apply Or.inl
    apply (CharP.intCast_eq_intCast F p).mp
    simpa [h] using hy
  case neg =>
    apply Or.inr
    apply (CharP.intCast_eq_intCast F p).mp
    rw [Int.cast_pow, hy, (pow_mul y 2 ((q-1)/2)).symm, ho, hq.symm,
      FiniteField.pow_card_sub_one_eq_one y h, Int.cast_one]

def screen_witness (p : Nat) : Int :=
  match p with
  | 241 => 0
  | 601 => 269
  | 1009 => 124
  | 1201 => 62
  | 1321 => 617
  | 2089 => 238
  | 2161 => 82
  | 3121 => 98
  | 3169 => 1379
  | 3769 => 1678
  | 4129 => 1991
  | 4561 => 118
  | 4729 => 953
  | 5449 => 1085
  | 5641 => 213
  | 5881 => 2350
  | 6121 => 2206
  | 7321 => 593
  | 7489 => 1584
  | 7561 => 3111
  | 8209 => 2354
  | 8329 => 3858
  | 8929 => 648
  | 9241 => 2384
  | 9649 => 3424
  | 9721 => 854
  | _ => 0

abbrev genus_radicals (p : Nat) (r : Int) : Prop :=
  And (eval_genus p p (2 * (-142022136 + 9148450*r)))
    (And (eval_genus p p (2 * (-6101 - 393*r)))
      (And (eval_genus p p (2 * (62 - 4*r)))
           (eval_genus p p (2 * (652 - 42*r)))))

abbrev split_cert (p : Nat) : Prop :=
  7 <= p -> Not (p = 1729) -> eval_genus p p (-1) ->
    eval_genus p p 2 -> eval_genus p p 3 -> eval_genus p p 5 ->
    eval_genus p p 241 ->
    And (Int.ModEq (p : Int) (screen_witness p ^ 2) 241)
      (And (Not (genus_radicals p (screen_witness p)))
        (Not (genus_radicals p (-screen_witness p))))

theorem degree_one_screen : forall i j : Fin 100, split_cert (100*i.val+j.val) := by
  decide +kernel

theorem first_power_excluded {F : Type*} [Field F] [Finite F]
    {p : Nat} [CharP F p] (hp : Nat.Prime p) (hl : 7 <= p) (hu : p < 10000)
    (hq : Nat.card F = p) (r : F) (hr : r^2 = 241)
    (hm : IsSquare (-1 : F)) (h2 : IsSquare (2 : F)) (h3 : IsSquare (3 : F))
    (h5 : IsSquare (5 : F))
    (ha : IsSquare (2 * (-142022136 + 9148450*r)))
    (hb : IsSquare (2 * (-6101 - 393*r)))
    (hc : IsSquare (2 * (62 - 4*r)))
    (hd : IsSquare (2 * (652 - 42*r))) : False := by
  have hh : Not (p = 1729) := by
    intro e
    rw [e] at hp
    exact (by decide : Not (Nat.Prime 1729)) hp
  have ho : 2*((p-1)/2) = p-1 := by
    refine Exists.elim (hp.odd_of_ne_two (by omega)) ?_
    intro a h
    omega
  have test := @genus_square_test F _ _ p p _ hq ho
  have cert : split_cert p := by
    have he : p = 100*(p/100)+p%100 := (Nat.div_add_mod p 100).symm
    have hp1 : p/100 < 100 := by omega
    have hp2 : p%100 < 100 := by omega
    rw [he]
    exact degree_one_screen (Fin.mk _ hp1) (Fin.mk _ hp2)
  have h241 : IsSquare (241 : F) := (isSquare_iff_exists_sq _).mpr (Exists.intro r hr.symm)
  have data := cert hl hh (test (-1) (by simpa using hm)) (test 2 (by simpa using h2))
    (test 3 (by simpa using h3)) (test 5 (by simpa using h5)) (test 241 (by simpa using h241))
  have res (z : Int) (hz : r = (z : F)) : genus_radicals p z := by
    subst r
    exact And.intro (test _ (by push_cast; exact ha))
      (And.intro (test _ (by push_cast; exact hb))
        (And.intro (test _ (by push_cast; exact hc)) (test _ (by push_cast; exact hd))))
  have e : (screen_witness p : F)^2 = 241 := by
    have hv := (CharP.intCast_eq_intCast F p).mpr data.1
    push_cast at hv
    exact hv
  apply Or.elim (sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans e.symm))
  case left => exact fun h => data.2.1 (res _ h)
  case right =>
    intro h
    exact data.2.2 (res _ (by rw [Int.cast_neg]; exact h))

#print axioms degree_one_screen
#print axioms first_power_excluded

end OddLayers
