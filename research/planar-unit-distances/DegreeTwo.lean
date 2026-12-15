import DegreeOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Residue degrees two and three below the logarithm comparison cutoff.
Frobenius either fixes the chosen root of 241 or exchanges its signs.
In the second case the norm of each mixed square passes an integer test. -/

namespace OddLayers
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

abbrev small_split_forced (p : Nat) : Prop :=
  (Or (p = 29) (Or (p = 41) (Or (p = 47) (Or (p = 53) (Or (p = 59) (Or (p = 61) (Or (p = 67) (Or (p = 79) (Or (p = 83) (p = 97))))))))))

theorem two_degree_screen : forall i : Fin 100, Nat.Prime i.val -> 7 <= i.val ->
    And (eval_genus i.val i.val 241 -> small_split_forced i.val)
      (eval_genus i.val i.val (-16) -> eval_genus i.val i.val (-32) ->
       eval_genus i.val i.val (-48) -> eval_genus i.val i.val (-80) -> False) := by
  decide +kernel

theorem residue_cubic_excluded {F : Type*} [Field F] [Finite F]
    {p : Nat} [CharP F p] (hp : Nat.Prime p) (hl : 7 <= p) (hu : p < 22)
    (hq : Nat.card F = p^3) (r : F) (hr : r^2 = 241)
    (hm : IsSquare (-1 : F)) (h2 : IsSquare (2 : F)) (h3 : IsSquare (3 : F))
    (h5 : IsSquare (5 : F)) : False := by
  have hc : forall i : Fin 22, Nat.Prime i.val -> 7 <= i.val ->
      And (2*((i.val^3-1)/2) = i.val^3-1)
        (eval_genus i.val (i.val^3) (-1) -> eval_genus i.val (i.val^3) 2 ->
         eval_genus i.val (i.val^3) 3 -> eval_genus i.val (i.val^3) 5 ->
         eval_genus i.val (i.val^3) 241 -> False) := by decide +kernel
  have h := hc (Fin.mk p hu) hp hl
  have t := @genus_square_test F _ _ p (p^3) _ hq h.1
  have h241 : IsSquare (241 : F) := (isSquare_iff_exists_sq _).mpr (Exists.intro r hr.symm)
  exact h.2 (t (-1) (by simpa using hm)) (t 2 (by simpa using h2))
    (t 3 (by simpa using h3)) (t 5 (by simpa using h5)) (t 241 (by simpa using h241))

theorem norm_genus_square {F : Type*} [Field F] [Finite F]
    {p : Nat} [CharP F p] (hq : Nat.card F = p^2)
    (ho : 2*((p-1)/2) = p-1) (hl : 7 <= p)
    (a : Int) (x : F) (hx : IsSquare x) (hy : x^p * x = (a : F)) :
    eval_genus p p a := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hq
  refine Exists.elim (IsSquare.exists_sq _ hx) ?_
  intro y he
  by_cases hz : y = 0
  case pos =>
    apply Or.inl
    apply (CharP.intCast_eq_intCast F p).mp
    rw [hy.symm, he, hz]
    simp
  case neg =>
    apply Or.inr
    apply (CharP.intCast_eq_intCast F p).mp
    have hm : 2 * ((p+1) * ((p-1)/2)) = p^2-1 := by
      rw [Nat.mul_left_comm, ho]
      apply Nat.eq_sub_of_add_eq
      have ht : p-1+1 = p := by omega
      calc
        (p+1)*(p-1)+1 = (p+1)*(p-1+1)-p := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        _ = p^2 := by rw [ht, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel, pow_two]
    rw [Int.cast_pow, hy.symm, (pow_succ x p).symm, he, (pow_mul _ 2 (p+1)).symm,
      (pow_mul _ _ _).symm, Nat.mul_assoc, hm, hq.symm,
      FiniteField.pow_card_sub_one_eq_one y hz, Int.cast_one]

theorem residue_quadratic_forces_split {F : Type*} [Field F] [Finite F]
    {p : Nat} [CharP F p] (hp : Nat.Prime p) (hl : 7 <= p) (hu : p < 100)
    (hq : Nat.card F = p^2) (r : F) (hr : r^2 = 241)
    (ha : IsSquare (2 * (-142022136 + 9148450*r)))
    (hb : IsSquare (2 * (-6101 - 393*r)))
    (hc : IsSquare (2 * (62 - 4*r)))
    (hd : IsSquare (2 * (652 - 42*r))) : small_split_forced p := by
  have hpf : Fact (Nat.Prime p) := Fact.mk hp
  have ho : 2*((p-1)/2) = p-1 := by
    refine Exists.elim (hp.odd_of_ne_two (by omega)) ?_
    intro a h
    omega
  have test := two_degree_screen (Fin.mk _ hu) hp hl
  have eps : (frobenius F p r)^2 = r^2 := by
    rw [(map_pow _ _ _).symm, hr, map_ofNat]
  apply Or.elim (sq_eq_sq_iff_eq_or_eq_neg.mp eps)
  case left =>
    intro h
    apply test.1
    change eval_genus p p 241
    by_cases hz : r = 0
    case pos =>
      apply Or.inl
      apply (CharP.intCast_eq_intCast F p).mp
      push_cast
      rw [hr.symm, hz]
      simp
    case neg =>
      have he : r^(p-1) = 1 := by
        have eq : r^(p-1)*r = r := by
          rw [(pow_succ _ _).symm, Nat.sub_add_cancel (by omega)]
          exact h
        have ht : (r^(p-1)-1)*r = 0 := by rw [sub_mul,eq,one_mul,sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hz)
      apply Or.inr
      apply (CharP.intCast_eq_intCast F p).mp
      rw [Int.cast_pow, Int.cast_ofNat, hr.symm, (pow_mul _ _ _).symm, ho, he, Int.cast_one]
  case right =>
    intro h
    exfalso
    have t := @norm_genus_square F _ _ p _ hq ho hl
    apply test.2
    all_goals first
      | apply t (-16) _ ha
      | apply t (-32) _ hb
      | apply t (-48) _ hc
      | apply t (-80) _ hd
    all_goals
      rw [(frobenius_def p _).symm]
      simp only [map_mul, map_add, map_neg, map_sub, map_ofNat, h, Int.cast_neg, Int.cast_ofNat]
      ring_nf
      rw [hr]
      norm_num

#print axioms two_degree_screen
#print axioms residue_cubic_excluded
#print axioms residue_quadratic_forces_split

end OddLayers
