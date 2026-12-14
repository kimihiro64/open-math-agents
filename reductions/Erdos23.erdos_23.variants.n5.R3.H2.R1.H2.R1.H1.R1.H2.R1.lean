import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1

/-!
# The maximal 23-vertex core for the 25-vertex cut problem

Only the edge-maximal part of McKay's bipartization enumeration is needed.
Enlargement preserves the obstruction to a homomorphism to the pentagon.
In the reverse direction a good cut restricts without increasing its cost.

The first step gives necessary conditions for the finite classification in
the second. In particular, one may discard graphs with 108 or more edges
and all graphs of minimum degree at least nine. The classification itself
is left explicit and is not inferred from a file of examples.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1

/-- Independent cuts, the second moment of the degrees, and integer rounding. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∃ c : Fin 23 → Bool,
      (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∨
    ((∑ v, C.degree v) ≤ 214 ∧
     (∃ v, C.degree v ≤ 8) ∧
     2 * (∑ v, C.degree v ^ 2) + 920 ≤ 23 * (∑ v, C.degree v) ∧
     (∀ I : Finset (Fin 23), C.IsIndepSet (I : Set (Fin 23)) →
      2 * (∑ v ∈ I, C.degree v) + 40 ≤ ∑ v, C.degree v))

/-- Remaining finite case of the maximal triangle-free graph enumeration. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    ¬ (∃ g : Fin 23 → Fin 5, ∀ u v, C.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) →
    (∑ v, C.degree v) ≤ 214 →
    (∃ v, C.degree v ≤ 8) →
    2 * (∑ v, C.degree v ^ 2) + 920 ≤ 23 * (∑ v, C.degree v) →
    (∀ I : Finset (Fin 23), C.IsIndepSet (I : Set (Fin 23)) →
      2 * (∑ v ∈ I, C.degree v) + 40 ≤ ∑ v, C.degree v) →
    ∃ c : Fin 23 → Bool,
      (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38

namespace CoreAux

-- Reused from our 23-vertex Ramsey extension argument, PR #292711.
private lemma add_edge_free (D : SimpleGraph (Fin 23)) (ht : D.CliqueFree 3)
    {u v : Fin 23} (hn : ¬ ∃ w, D.Adj u w ∧ D.Adj v w) :
    (D ⊔ edge u v).CliqueFree 3 := by
  have noThird (x : Fin 23) (hu : (D ⊔ edge u v).Adj u x)
      (hv : (D ⊔ edge u v).Adj v x) : False := by
    have hxu := hu.ne
    have hxv := hv.ne
    apply hn
    refine ⟨x, ?_, ?_⟩
    · rcases (sup_adj _ _ _ _).mp hu with hu | hu
      · exact hu
      rcases ((edge_adj _ _ _ _).mp hu).1 with h | h
      · exact (hxv h.2.symm).elim
      · exact (hxu h.2.symm).elim
    · rcases (sup_adj _ _ _ _).mp hv with hv | hv
      · exact hv
      rcases ((edge_adj _ _ _ _).mp hv).1 with h | h
      · exact (hxv h.2.symm).elim
      · exact (hxu h.2.symm).elim
  have old {a b c : Fin 23} (hab : (D ⊔ edge u v).Adj a b)
      (hac : (D ⊔ edge u v).Adj a c) (hbc : (D ⊔ edge u v).Adj b c) : D.Adj a b := by
    rcases (sup_adj _ _ _ _).mp hab with hab | hab
    · exact hab
    rcases ((edge_adj _ _ _ _).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (noThird c hac hbc).elim
    · exact (noThird c hbc hac).elim
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  exact D.isIndepSet_neighborSet_of_triangleFree ht a (old hab hac hbc)
    (old hac hab hbc.symm) hbc.ne (old hbc hab.symm hac.symm)

private lemma saturated_core (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) :
    ∃ C : SimpleGraph (Fin 23), G ≤ C ∧ C.CliqueFree 3 ∧ (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) := by
  let good : Set (SimpleGraph (Fin 23)) := {C | G ≤ C ∧ C.CliqueFree 3}
  have has : good.Nonempty := ⟨G, le_rfl, ht⟩
  obtain ⟨C, hc, hm⟩ := good.toFinite.exists_maximal has
  change G ≤ C ∧ C.CliqueFree 3 at hc
  refine ⟨C, hc.1, hc.2, ?_⟩
  intro u v huv hmiss
  by_contra h
  have hgood : C ⊔ edge u v ∈ good :=
    ⟨hc.1.trans le_sup_left, add_edge_free C hc.2 h⟩
  have hle : C ⊔ edge u v ≤ C := hm hgood le_sup_left
  exact hmiss (hle ((sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))))

end CoreAux

open CoreAux

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ G ht U hU hn
  let e : Fin 23 ≃ ↥U := Fintype.equivOfCardEq (by simp [hU])
  let f : Fin 23 → Fin 25 := fun i => (e i).val
  let p : Fin 25 → Fin 23 := fun v => if hv : v ∈ U then e.symm ⟨v, hv⟩ else 0
  have hf (i : Fin 23) : f i ∈ U := (e i).property
  have hpf (i : Fin 23) : p (f i) = i := by
    dsimp only [p]
    rw [dif_pos (hf i)]
    exact e.symm_apply_apply i
  have hfp (v : Fin 25) (hv : v ∈ U) : f (p v) = v := by
    dsimp only [p, f]
    rw [dif_pos hv, e.apply_symm_apply]
  have hp : Function.LeftInverse p f := hpf
  have hfree : (G.comap f).CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact G.isIndepSet_neighborSet_of_triangleFree ht (f a) hab hac
      (hp.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  obtain ⟨C, hGC, hC, hs⟩ := saturated_core (G.comap f) hfree
  have noMap : ¬ (∃ g : Fin 23 → Fin 5, ∀ u v, C.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) := by
    rintro ⟨g, hg⟩
    apply hn
    refine ⟨fun v => g (p v), ?_⟩
    intro u v hu hv huv
    apply hg (p u) (p v)
    apply hGC
    change G.Adj (f (p u)) (f (p v))
    rwa [hfp u hu, hfp v hv]
  obtain ⟨c, hc⟩ : ∃ c : Fin 23 → Bool,
      (∑ u, ∑ v, if C.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38 := by
    rcases h₁ C hC with h | ⟨hM, hδ, hsq, hi⟩
    · exact h
    · exact h₂ C hC hs noMap hM hδ hsq hi
  have transport (a : Fin 25 → ℕ) : (∑ x ∈ U, a x) = ∑ i, a (f i) := by
    symm
    refine Finset.sum_bij (fun i _ => f i) (fun i _ => hf i)
      (fun _ _ _ _ h => hp.injective h) ?_ (fun _ _ => rfl)
    exact fun v hv => ⟨p v, mem_univ _, hfp v hv⟩
  let d : Fin 25 → Bool := fun x => c (p x)
  have cut : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ d u = d v then 1 else 0 : ℕ) ≤ 38 := by
    rw [transport]
    refine le_trans ?_ hc
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [transport]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases h : G.Adj (f i) (f j) ∧ d (f i) = d (f j)
    · have ha : C.Adj i j := hGC h.1
      have he : c i = c j := by simpa only [d, hpf] using h.2
      rw [if_pos h, if_pos ⟨ha, he⟩]
    · rw [if_neg h]
      exact Nat.zero_le _
  exact ⟨fun _ => ⟨d, cut⟩, fun _ => ⟨d, by omega⟩⟩

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R1_H2_R1
