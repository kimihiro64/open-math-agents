import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Saturation and a neighborhood bound for nineteen-vertex hosts

For an edge vx, delete v, x and the other neighbors' neighborhoods.
The remainder is independent. This bounds the sum of the other neighbors'
degrees even after their shared neighbor v is discounted. It implies
minimum degree four. In the degree-six case use an entire neighborhood
as the first independent block.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

/-- Extend a triangle-free graph until each missing edge completes a triangle. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 19), G.CliqueFree 3 →
    ∃ C : SimpleGraph (Fin 19), G ≤ C ∧ C.CliqueFree 3 ∧ (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w)

/-- An edge leaves eleven vertices to cover after allowing six independent vertices. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    ∀ v x, C.Adj v x → 11 ≤ ∑ w ∈ (C.neighborFinset v).erase x, (C.degree w - 1)

/-- No degree six. The vertices of degree four must have at least three neighbors of degree five. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, 4 ≤ C.degree v ∧ C.degree v ≤ 5) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v x, C.Adj v x → 11 ≤ ∑ w ∈ (C.neighborFinset v).erase x, (C.degree w - 1)) →
    (∃ v, C.degree v = 4) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Maximum degree six. The independent block is a neighborhood. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, 4 ≤ C.degree v ∧ C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 7 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v x, C.Adj v x → 11 ≤ ∑ w ∈ (C.neighborFinset v).erase x, (C.degree w - 1)) →
    (∃ v, ∀ i : Fin 19, C.Adj v i ↔ i.val < 6) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

namespace SixAux

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma ramsey_step {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) {U : Finset V} {k m : ℕ}
    (hk : 1 ≤ k) (hcard : k + m ≤ U.card)
    (prev : ∀ W : Finset V, m ≤ W.card → ∃ I ⊆ W, I.card = k - 1 ∧ C.IsIndepSet (I : Set V)) :
    ∃ I ⊆ U, I.card = k ∧ C.IsIndepSet (I : Set V) := by
  by_cases hhigh : ∃ u ∈ U, k ≤ (U.filter (C.Adj u)).card
  · obtain ⟨u, _, hdeg⟩ := hhigh
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hdeg
    refine ⟨I, hIsub.trans (Finset.filter_subset _ _), hIcard, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht u
      (Finset.mem_filter.mp (hIsub hx)).2 (Finset.mem_filter.mp (hIsub hy)).2 hne hadj
  · push Not at hhigh
    obtain ⟨u, hu⟩ : U.Nonempty := Finset.card_pos.mp (by omega)
    let W := (U.erase u).filter fun x => ¬ C.Adj u x
    have hpart : (U.erase u).filter (C.Adj u) ∪ W = U.erase u := by
      ext x
      simp only [W, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdis : Disjoint ((U.erase u).filter (C.Adj u)) W :=
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hsum : ((U.erase u).filter (C.Adj u)).card + W.card = (U.erase u).card := by
      rw [← Finset.card_union_of_disjoint hdis, hpart]
    have hsub_deg : (U.erase u).filter (C.Adj u) ⊆ U.filter (C.Adj u) :=
      Finset.filter_subset_filter _ (Finset.erase_subset u U)
    have hdeg_lt : ((U.erase u).filter (C.Adj u)).card < k :=
      (Finset.card_le_card hsub_deg).trans_lt (hhigh u hu)
    have herase : (U.erase u).card + 1 = U.card := Finset.card_erase_add_one hu
    have hWcard : m ≤ W.card := by omega
    obtain ⟨J, hJW, hJcard, hJind⟩ := prev W hWcard
    have huJ : u ∉ J := by
      intro huJ
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hJW huJ)).1).1 rfl
    refine ⟨insert u J, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · exact hu
      · exact Finset.mem_of_mem_erase (Finset.mem_filter.mp (hJW hxJ)).1
    · rw [Finset.card_insert_of_notMem huJ, hJcard, Nat.sub_add_cancel hk]
    · intro x hx y hy hne hadj
      rcases Finset.mem_insert.mp hx with rfl | hxJ
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact hne rfl
        · exact (Finset.mem_filter.mp (hJW hyJ)).2 hadj
      · rcases Finset.mem_insert.mp hy with rfl | hyJ
        · exact (Finset.mem_filter.mp (hJW hxJ)).2 hadj.symm
        · exact hJind hxJ hyJ hne hadj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_four {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 9 ≤ W.card → ∃ I ⊆ W, I.card = 4 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨U, hUW, hU9⟩ := Finset.exists_subset_card_eq hW
  let e : Fin 9 ≃ U := Fintype.equivOfCardEq (by simp [hU9])
  let emb : Fin 9 ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  let G : SimpleGraph (Fin 9) := C.comap emb
  have hGt : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
    exact C.isIndepSet_neighborSet_of_triangleFree ht (emb a) hab hac
      (emb.injective.ne (SimpleGraph.Adj.ne hbc)) hbc
  by_cases hdeg4 : ∃ v : Fin 9, 4 ≤ G.degree v
  · obtain ⟨v, hv⟩ := hdeg4
    have hncard : 4 ≤ (G.neighborFinset v).card := by rwa [G.card_neighborFinset_eq_degree v]
    obtain ⟨J, hJn, hJ4⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hva : C.Adj (emb v) (emb a) := (G.mem_neighborFinset v a).mp (hJn ha)
      have hvb : C.Adj (emb v) (emb b) := (G.mem_neighborFinset v b).mp (hJn hb)
      exact C.isIndepSet_neighborSet_of_triangleFree ht (emb v) hva hvb hne hadj
  · push Not at hdeg4
    have hnot_all3 : ¬ ∀ v : Fin 9, G.degree v = 3 := by
      intro hall3
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hall3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all3
    obtain ⟨v, hv_ne3⟩ := hnot_all3
    have hv_le2 : G.degree v ≤ 2 := by
      have hv_lt4 := hdeg4 v
      omega
    let Z : Finset (Fin 9) := (insert v (G.neighborFinset v))ᶜ
    have hvn : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
    have hZ6 : 6 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK3, hKind⟩ := exists_indep_three G hGt Z hZ6
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    let J : Finset (Fin 9) := insert v K
    have hJ4 : J.card = 4 := by rw [Finset.card_insert_of_notMem hvK, hK3]
    have hJind : G.IsIndepSet (J : Set (Fin 9)) := by
      intro a ha b hb hne hadj
      rcases Finset.mem_insert.mp ha with hav | haK
      · subst a
        rcases Finset.mem_insert.mp hb with hbv | hbK
        · exact hne hbv.symm
        · exact (Finset.mem_compl.mp (hKZ hbK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v b).mpr hadj))
      · rcases Finset.mem_insert.mp hb with hbv | hbK
        · subst b
          exact (Finset.mem_compl.mp (hKZ haK))
            (Finset.mem_insert_of_mem ((G.mem_neighborFinset v a).mpr hadj.symm))
        · exact hKind haK hbK hne hadj
    refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJ4], ?_⟩
    · intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hx
      exact hUW (e k).2
    · intro x hx y hy hne hadj
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact hJind ha hb (fun h => hne (congrArg emb h)) hadj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_five {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 14 ≤ W.card → ∃ I ⊆ W, I.card = 5 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 5 + 9 ≤ W.card by omega) (exists_indep_four C ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_six_nineteen (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3) :
    ∃ I : Finset (Fin 19), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 19)) := by
  by_cases hdeg6 : ∃ v : Fin 19, 6 ≤ C.degree v
  · obtain ⟨v, hv⟩ := hdeg6
    have hncard : 6 ≤ (C.neighborFinset v).card := by rwa [C.card_neighborFinset_eq_degree v]
    obtain ⟨I, hIn, hI6⟩ := Finset.exists_subset_card_eq hncard
    refine ⟨I, hI6, ?_⟩
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp (hIn hx)) ((C.mem_neighborFinset v y).mp (hIn hy)) hne hadj
  · push Not at hdeg6
    have hnot_all5 : ¬ ∀ v : Fin 19, C.degree v = 5 := by
      intro hall5
      have hs := C.sum_degrees_eq_twice_card_edges
      simp only [hall5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
      omega
    push Not at hnot_all5
    obtain ⟨v, hv_ne5⟩ := hnot_all5
    have hv_le4 : C.degree v ≤ 4 := by
      have hv_lt6 := hdeg6 v
      omega
    let Z : Finset (Fin 19) := (insert v (C.neighborFinset v))ᶜ
    have hvn : v ∉ C.neighborFinset v := C.notMem_neighborFinset_self v
    have hZ14 : 14 ≤ Z.card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem hvn, Fintype.card_fin,
        C.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨K, hKZ, hK5, hKind⟩ := exists_indep_five C ht Z hZ14
    have hvK : v ∉ K := fun h => (Finset.mem_compl.mp (hKZ h)) (Finset.mem_insert_self _ _)
    refine ⟨insert v K, by rw [Finset.card_insert_of_notMem hvK, hK5], ?_⟩
    intro a ha b hb hne hadj
    rcases Finset.mem_insert.mp ha with hav | haK
    · subst a
      rcases Finset.mem_insert.mp hb with hbv | hbK
      · exact hne hbv.symm
      · exact (Finset.mem_compl.mp (hKZ hbK))
          (Finset.mem_insert_of_mem ((C.mem_neighborFinset v b).mpr hadj))
    · rcases Finset.mem_insert.mp hb with hbv | hbK
      · subst b
        exact (Finset.mem_compl.mp (hKZ haK))
          (Finset.mem_insert_of_mem ((C.mem_neighborFinset v a).mpr hadj.symm))
      · exact hKind haK hbK hne hadj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma relabel_found {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19))
    (h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma perm_from_disjoint_sets {a b : ℕ} (hab : a + b ≤ 19)
    (A B : Finset (Fin 19)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin 19),
      (∀ i : Fin 19, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin 19, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => i.val < a
  let P2 : Finset (Fin 19) := Finset.univ.filter fun i : Fin 19 => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin 19 :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin 19 :=
      ⟨fun k => ⟨a + k.val, by omega⟩,
        fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P2 = Finset.map emb2 Finset.univ := by
      ext x
      simp only [P2, emb2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨hlo, hhi⟩ => ⟨⟨x.val - a, by omega⟩, ?_⟩, ?_⟩
      · apply Fin.ext
        change a + (x.val - a) = x.val
        omega
      · rintro ⟨k, rfl⟩
        exact ⟨by change a ≤ a + k.val; omega, by change a + k.val < a + b; omega⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hPdis : Disjoint P1 P2 := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    omega
  let Rsrc : Finset (Fin 19) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin 19) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin 19 → Fin 19 := fun x =>
    if hx1 : x ∈ P1 then (e1 ⟨x, hx1⟩).1
    else if hx2 : x ∈ P2 then (e2 ⟨x, hx2⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr (by simp [Finset.mem_union, hx1, hx2])⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    by_cases hx1 : x ∈ P1 <;> by_cases hy1 : y ∈ P1
    · simp only [toF, dif_pos hx1, dif_pos hy1] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · by_cases hy2 : y ∈ P2
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_pos hy2] at hxy
        exact (Finset.disjoint_left.mp hdis (hxy ▸ (e1 _).2) (e2 _).2).elim
      · simp only [toF, dif_pos hx1, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_pos hy1] at hxy
        exact (Finset.disjoint_left.mp hdis (e1 _).2 (hxy ▸ (e2 _).2)).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_pos hy1] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_left B (hxy.symm ▸ (e1 _).2))).elim
    · by_cases hx2 : x ∈ P2 <;> by_cases hy2 : y ∈ P2
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
      · simp only [toF, dif_neg hx1, dif_pos hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_pos hy2] at hxy
        exact ((Finset.mem_compl.mp (hxy ▸ (e2 _).2 |> fun _ => (e3 _).2))
          (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
      · simp only [toF, dif_neg hx1, dif_neg hx2, dif_neg hy1, dif_neg hy2] at hxy
        exact congrArg Subtype.val (e3.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective toF ⟨hinj, Finite.surjective_of_injective hinj⟩, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ P1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change toF i ∈ A
    simp only [toF, dif_pos hmem]
    exact (e1 _).2
  · intro i hlo hhi
    have hn1 : i ∉ P1 := fun h => by have := (Finset.mem_filter.mp h).2; omega
    have hmem2 : i ∈ P2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo, hhi⟩
    change toF i ∈ B
    simp only [toF, dif_neg hn1, dif_pos hmem2]
    exact (e2 _).2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma comap_cliqueFree {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 19)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma comap_degree {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19)) (v : Fin 19) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52027a5faa0d520700b1505a2b677696c2060bde/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma comap_no_indep {C : SimpleGraph (Fin 19)} {k : ℕ}
    (hno : ∀ I : Finset (Fin 19), I.card = k → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (σ : Equiv.Perm (Fin 19)) :
    ∀ I : Finset (Fin 19), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin 19)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

private lemma bounds (G : SimpleGraph (Fin 19)) (ht : G.CliqueFree 3)
    (hn : ∀ I : Finset (Fin 19), I.card = 7 → ¬ G.IsIndepSet (I : Set (Fin 19)))
    (hs : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (hf : ∀ v x, G.Adj v x → 11 ≤ ∑ w ∈ (G.neighborFinset v).erase x, (G.degree w - 1)) :
    ∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 6 := by
  have upper : ∀ v, G.degree v ≤ 6 := by
    intro v
    by_contra hbad
    have h7 : 7 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree v]
      omega
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq h7
    apply hn I hc
    intro x hx y hy hne
    exact G.isIndepSet_neighborSet_of_triangleFree ht v
      ((G.mem_neighborFinset v x).mp (hI hx)) ((G.mem_neighborFinset v y).mp (hI hy)) hne
  intro v
  refine ⟨?_, upper v⟩
  obtain ⟨x, hx⟩ : ∃ x, G.Adj v x := by
    let y : Fin 19 := if v = 0 then 1 else 0
    have hne : v ≠ y := by dsimp [y]; split <;> omega
    by_cases h : G.Adj v y
    · exact ⟨y, h⟩
    obtain ⟨w, hw, _⟩ := hs v y hne h
    exact ⟨w, hw⟩
  have h : 11 ≤ ∑ _w ∈ (G.neighborFinset v).erase x, (5 : ℕ) :=
    (hf v x hx).trans (Finset.sum_le_sum (fun w _ => by have := upper w; omega))
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem ((G.mem_neighborFinset v x).mpr hx),
    G.card_neighborFinset_eq_degree v] at h
  exact (show ∀ n : ℕ, 11 ≤ (n - 1) * 5 → 4 ≤ n by intro n h'; omega) (G.degree v) h

end SixAux

open SixAux

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro he hf hlo hhi C ht _ hno _ _
  obtain ⟨D, hcd, hdt, hs⟩ := he C ht
  have hdno : ∀ S : Finset (Fin 19), S.card = 7 → ¬ D.IsIndepSet (S : Set (Fin 19)) := by
    intro S hcard hS
    exact hno S hcard (fun _ hx _ hy hne h => hS hx hy hne (hcd h))
  obtain ⟨A, ha, hia, hsel⟩ : ∃ A : Finset (Fin 19), A.card = 6 ∧
      D.IsIndepSet (A : Set (Fin 19)) ∧
      ((∀ v, D.degree v ≠ 6) ∨ ∃ v, A = D.neighborFinset v) := by
    by_cases h6 : ∃ v, D.degree v = 6
    · obtain ⟨v, hv⟩ := h6
      refine ⟨D.neighborFinset v, (D.card_neighborFinset_eq_degree v).trans hv, ?_,
        Or.inr ⟨v, rfl⟩⟩
      intro a ha' b hb' hab
      exact D.isIndepSet_neighborSet_of_triangleFree hdt v
        ((D.mem_neighborFinset v a).mp ha') ((D.mem_neighborFinset v b).mp hb') hab
    obtain ⟨I, hc, hi⟩ := exists_indep_six_nineteen D hdt
    exact ⟨I, hc, hi, Or.inl (not_exists.mp h6)⟩
  have hsize : 4 + 6 ≤ (Aᶜ : Finset (Fin 19)).card := by
    rw [card_compl, Fintype.card_fin, ha]
    decide
  obtain ⟨B, hb, hb4, hib⟩ := ramsey_step D hdt (k := 4) (m := 6)
    (by decide) hsize (exists_indep_three D hdt)
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hb hy)) hx
  obtain ⟨σ, hσ, hτ⟩ := perm_from_disjoint_sets (by decide : 6 + 4 ≤ 19) A B ha hb4 hd
  let G := D.comap σ
  have hgt : G.CliqueFree 3 := comap_cliqueFree hdt σ
  have hgno := comap_no_indep hdno σ
  have hA : ∀ i j : Fin 19, i.val < 6 → j.val < 6 → ¬ G.Adj i j := by
    intro i j h i' hij
    exact hia (hσ i h) (hσ j i') (σ.injective.ne hij.ne) hij
  have hB : ∀ i j : Fin 19, 6 ≤ i.val → i.val < 10 → 6 ≤ j.val → j.val < 10 →
      ¬ G.Adj i j := by
    intro i j a b c d hij
    exact hib (hτ i a b) (hτ j c d) (σ.injective.ne hij.ne) hij
  have hsat : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w := by
    intro u v huv hmiss
    obtain ⟨w, hw, hw'⟩ := hs (σ u) (σ v) (σ.injective.ne huv) hmiss
    obtain ⟨w', rfl⟩ := σ.surjective w
    exact ⟨w', hw, hw'⟩
  have hfan := hf G hgt hgno hsat
  have hdg := bounds G hgt hgno hsat hfan
  suffices h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ G.Adj (f i) (f j) by
    obtain ⟨f, hf'⟩ := relabel_found (C := D) σ h
    exact ⟨f, fun i j hij hbit hxy => hf' i j hij hbit (hcd hxy)⟩
  rcases hsel with hlow | ⟨v, hv⟩
  · have hall : ∀ w, 4 ≤ G.degree w ∧ G.degree w ≤ 5 := by
      intro w
      have hne : G.degree w ≠ 6 := fun h => hlow (σ w) ((comap_degree (C := D) σ w).symm.trans h)
      exact ⟨(hdg w).1, Nat.le_of_lt_succ (lt_of_le_of_ne (hdg w).2 hne)⟩
    apply hlo G hgt hall hgno hA hB hsat hfan
    by_contra hbad
    have h5 : ∀ w, G.degree w = 5 := by
      intro w
      exact le_antisymm (hall w).2 (Nat.succ_le_of_lt
        (lt_of_le_of_ne (hall w).1 (Ne.symm (not_exists.mp hbad w))))
    have heven := G.sum_degrees_eq_twice_card_edges
    simp only [h5, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at heven
    omega
  apply hhi G hgt hdg hgno hA hB hsat hfan
  obtain ⟨u, rfl⟩ := σ.surjective v
  have hmem (i : Fin 19) (hi : i.val < 6) : G.Adj u i := by
    have hiA := hσ i hi
    rw [hv] at hiA
    exact (D.mem_neighborFinset _ _).mp hiA
  let S := Finset.univ.filter (fun i : Fin 19 => i.val < 6)
  have hs6 : S.card = 6 := by decide
  have heq : S = G.neighborFinset u := Finset.eq_of_subset_of_card_le
    (fun i hi => (G.mem_neighborFinset u i).mpr (hmem i (mem_filter.mp hi).2))
    (by rw [hs6, G.card_neighborFinset_eq_degree u]; exact (hdg u).2)
  refine ⟨u, fun i => ⟨fun hi => ?_, hmem i⟩⟩
  have hm := (G.mem_neighborFinset u i).mpr hi
  rw [← heq] at hm
  exact (mem_filter.mp hm).2

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1
