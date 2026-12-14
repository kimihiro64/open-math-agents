import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-!
A missing edge that lies in no triangle after insertion must be internal
to every independent seven-set of an extremal extension.

Credit: @kimihiro64
-/

open SimpleGraph
open scoped Classical

namespace SevenSaturation

private lemma add_edge_free (D : SimpleGraph (Fin 19)) (ht : D.CliqueFree 3)
    {u v : Fin 19} (hn : ¬ ∃ w, D.Adj u w ∧ D.Adj v w) :
    (D ⊔ edge u v).CliqueFree 3 := by
  have noThird (x : Fin 19) (hu : (D ⊔ edge u v).Adj u x)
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
  have old {a b c : Fin 19} (hab : (D ⊔ edge u v).Adj a b)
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

end SevenSaturation

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro C ht hs
  let good : Set (SimpleGraph (Fin 19)) := {D | C ≤ D ∧ D.CliqueFree 3 ∧
    ∃ S : Finset (Fin 19), S.card = 7 ∧ D.IsIndepSet (S : Set (Fin 19))}
  have has : good.Nonempty := ⟨C, le_rfl, ht, hs⟩
  obtain ⟨D, hd, hm⟩ := good.toFinite.exists_maximal has
  change C ≤ D ∧ D.CliqueFree 3 ∧ _ at hd
  refine ⟨D, hd.1, hd.2.1, hd.2.2, ?_⟩
  intro u v huv hmiss
  by_cases hc : ∃ w, D.Adj u w ∧ D.Adj v w
  · exact Or.inl hc
  right
  intro I hcard hi
  by_contra hpair
  have hgood : D ⊔ edge u v ∈ good := by
    refine ⟨hd.1.trans le_sup_left, SevenSaturation.add_edge_free D hd.2.1 hc, I, hcard, ?_⟩
    intro x hx y hy hne hxy
    rcases (sup_adj _ _ _ _).mp hxy with h | h
    · exact hi hx hy hne h
    rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hpair ⟨hx, hy⟩
    · exact hpair ⟨hy, hx⟩
  have hle : D ⊔ edge u v ≤ D := hm hgood le_sup_left
  exact hmiss (hle ((sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))))
