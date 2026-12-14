import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-!
# Common nonneighbors of an independent set

An independent set among the remaining vertices extends the original
set. Use the parent reduction's elementary Ramsey bounds to test six
possible extension sizes.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace CommonNonneighbors

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma exists_indep_five {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 14 ≤ W.card → ∃ I ⊆ W, I.card = 5 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 5 + 9 ≤ W.card by omega) (exists_indep_four C ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma exists_indep_six {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 20 ≤ W.card → ∃ I ⊆ W, I.card = 6 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 6 + 14 ≤ W.card by omega) (exists_indep_five C ht)

end CommonNonneighbors

open CommonNonneighbors

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro C k ht ha U hu
  let W := (U ∪ U.biUnion (fun x => C.neighborFinset x))ᶜ
  have grow (t : ℕ) (hex : ∃ J ⊆ W, J.card = t ∧ C.IsIndepSet (J : Set (Fin 23))) :
      U.card + t ≤ k := by
    obtain ⟨J, hj, hjc, hjind⟩ := hex
    have outside {y : Fin 23} (hy : y ∈ J) : y ∉ U ∪ U.biUnion (fun x => C.neighborFinset x) :=
      mem_compl.mp (hj hy)
    have dis : Disjoint U J := Finset.disjoint_left.mpr fun _ hx hy =>
      outside hy (mem_union.mpr (Or.inl hx))
    have across {x y : Fin 23} (hx : x ∈ U) (hy : y ∈ J) : ¬ C.Adj x y := by
      intro he
      exact outside hy (mem_union.mpr (Or.inr (mem_biUnion.mpr
        ⟨x, hx, (C.mem_neighborFinset x y).mpr he⟩)))
    have hun : C.IsIndepSet (↑(U ∪ J) : Set (Fin 23)) := by
      intro x hx y hy hne hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hu hx hy hne hxy
      · exact across hx hy hxy
      · exact across hy hx hxy.symm
      · exact hjind hx hy hne hxy
    by_contra hbad
    have hbig : k + 1 ≤ (U ∪ J).card := by
      rw [card_union_of_disjoint dis, hjc]
      omega
    obtain ⟨I, hsub, hc⟩ := exists_subset_card_eq hbig
    exact ha I hc (fun _ hx _ hy hne => hun (hsub hx) (hsub hy) hne)
  exact ⟨fun h => grow 1 (exists_indep_one C W h),
    fun h => grow 2 (exists_indep_two C ht W h),
    fun h => grow 3 (exists_indep_three C ht W h),
    fun h => grow 4 (exists_indep_four C ht W h),
    fun h => grow 5 (exists_indep_five C ht W h),
    fun h => grow 6 (exists_indep_six C ht W h)⟩
