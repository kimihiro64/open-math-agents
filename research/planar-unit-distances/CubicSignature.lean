import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic.Linarith

/-! Control of the signature after adjoining a cubic root. This
works even when the cubic extension of the smaller field is not
normal. At least one real place survives by parity in each fiber. -/

namespace OddLayers
open NumberField InfinitePlace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem cubic_signature (F J : Type) [Field F] [Field J]
    [NumberField F] [NumberField J] [Algebra F J]
    (hd : Module.finrank F J = 3) (hr : 0 < nrRealPlaces F) :
    And (0 < nrRealPlaces J) (And (nrRealPlaces J <= 3 * nrRealPlaces F)
      (And (3 * nrComplexPlaces F <= nrComplexPlaces J)
        (2 * nrComplexPlaces J < Module.finrank Rat J))) := by
  let R := {v : InfinitePlace F // v.IsReal}
  let S := {w : InfinitePlace J // w.IsReal}
  have hp : 0 < nrRealPlaces J := by
    have hR : Nonempty R := Fintype.card_pos_iff.mp hr
    refine Nonempty.elim hR ?_
    intro v
    have hc := unramifedPlacesOver_ncard_add_eq_finrank J v.val
    have hn : 0 < (unramifiedPlacesOver J v.val).ncard := by omega
    have he := (Set.ncard_pos (Set.toFinite _)).mp hn
    refine Exists.elim he ?_
    intro w hw
    have hl : w.LiesOver v.val := hw.1
    have hu : IsUnramified F w := hw.2
    exact Fintype.card_pos_iff.mpr
      (Nonempty.intro (Subtype.mk w (hu.liesOver_isReal_over w v.val v.property)))
  let B := fun v : R => (unramifiedPlacesOver J v.val : Set (InfinitePlace J))
  let f : S -> Sigma (fun v : R => (B v : Type)) := fun w =>
    Sigma.mk (Subtype.mk (w.val.comap (algebraMap F J)) (w.property.comap _))
      (Subtype.mk w.val (And.intro (AbsoluteValue.LiesOver.mk rfl)
        (w.property.isUnramified F)))
  have hi : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg
      (fun t : Sigma (fun v : R => (B v : Type)) => t.snd.val) h)
  have hu : nrRealPlaces J <= 3 * nrRealPlaces F := by
    have hc := Nat.card_le_card_of_injective f hi
    rw [Nat.card_sigma, Nat.card_eq_fintype_card] at hc
    refine hc.trans ?_
    calc
      _ <= Finset.univ.sum (fun _ : R => (3 : Nat)) := by
        refine Finset.sum_le_sum ?_
        intro v _
        rw [Nat.card_coe_set_eq]
        have h := unramifedPlacesOver_ncard_add_eq_finrank J v.val
        change (unramifiedPlacesOver J v.val).ncard <= 3
        omega
      _ = 3 * nrRealPlaces F := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hF := card_add_two_mul_card_eq_rank F
  have hJ := card_add_two_mul_card_eq_rank J
  have hdJ := Module.finrank_mul_finrank Rat F J
  rw [hd] at hdJ
  exact And.intro hp (And.intro hu (And.intro (by omega) (by omega)))

#print axioms cubic_signature

end OddLayers
