import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

/-!
Every finite triangle-free graph has a maximal triangle-free extension.
The edge insertion argument is adapted from our independence-seven case
in https://github.com/lefttosolve2/open-math-agents/pull/292560.

Credit: @kimihiro64
-/

open SimpleGraph
open scoped Classical

namespace SixSaturation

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

end SixSaturation

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro G ht
  let good : Set (SimpleGraph (Fin 19)) := {C | G ≤ C ∧ C.CliqueFree 3}
  have has : good.Nonempty := ⟨G, le_rfl, ht⟩
  obtain ⟨C, hc, hm⟩ := good.toFinite.exists_maximal has
  change G ≤ C ∧ C.CliqueFree 3 at hc
  refine ⟨C, hc.1, hc.2, ?_⟩
  intro u v huv hmiss
  by_contra h
  have hgood : C ⊔ edge u v ∈ good :=
    ⟨hc.1.trans le_sup_left, SixSaturation.add_edge_free C hc.2 h⟩
  have hle : C ⊔ edge u v ≤ C := hm hgood le_sup_left
  exact hmiss (hle ((sup_adj _ _ _ _).mpr
    (Or.inr ((edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))))
