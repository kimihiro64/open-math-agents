import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1

/-!
# Independent blocks and their common nonneighbors on 23 vertices

Extend to a maximal triangle-free host. Relabel using a maximum
independent set and a disjoint independent five-set. The complement of
the closed neighborhood of any independent set U cannot contain an
independent set with more than k - |U| elements. Six explicit Ramsey
bounds turn this into cardinality tests on the remaining vertices.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1

/-- Vertex counts outside the closed neighborhood of each independent set. -/
def H1 : Prop :=
  ∀ (C : SimpleGraph (Fin 23)) (k : ℕ), C.CliqueFree 3 →
    (∀ I : Finset (Fin 23), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    ∀ U : Finset (Fin 23), C.IsIndepSet (U : Set (Fin 23)) →
      let W := (U ∪ U.biUnion (fun x => C.neighborFinset x))ᶜ
      (1 ≤ W.card → U.card + 1 ≤ k) ∧ (3 ≤ W.card → U.card + 2 ≤ k) ∧
      (6 ≤ W.card → U.card + 3 ≤ k) ∧ (9 ≤ W.card → U.card + 4 ≤ k) ∧
      (14 ≤ W.card → U.card + 5 ≤ k) ∧ (20 ≤ W.card → U.card + 6 ≤ k)

def H2 : Prop :=
  ∀ (C : SimpleGraph (Fin 23)) (k : ℕ), k = 9 →
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ k) →
    (∀ I : Finset (Fin 23), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    (∀ i j : Fin 23, i.val < k → j.val < k → ¬ C.Adj i j) →
    (∀ i j : Fin 23, k ≤ i.val → i.val < k + 5 → k ≤ j.val → j.val < k + 5 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ U : Finset (Fin 23), C.IsIndepSet (U : Set (Fin 23)) →
      let W := (U ∪ U.biUnion (fun x => C.neighborFinset x))ᶜ
      (1 ≤ W.card → U.card + 1 ≤ k) ∧ (3 ≤ W.card → U.card + 2 ≤ k) ∧
      (6 ≤ W.card → U.card + 3 ≤ k) ∧ (9 ≤ W.card → U.card + 4 ≤ k) ∧
      (14 ≤ W.card → U.card + 5 ≤ k) ∧ (20 ≤ W.card → U.card + 6 ≤ k)) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H3 : Prop :=
  ∀ (C : SimpleGraph (Fin 23)) (k : ℕ), k = 8 →
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ k) →
    (∀ I : Finset (Fin 23), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    (∀ i j : Fin 23, i.val < k → j.val < k → ¬ C.Adj i j) →
    (∀ i j : Fin 23, k ≤ i.val → i.val < k + 5 → k ≤ j.val → j.val < k + 5 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ U : Finset (Fin 23), C.IsIndepSet (U : Set (Fin 23)) →
      let W := (U ∪ U.biUnion (fun x => C.neighborFinset x))ᶜ
      (1 ≤ W.card → U.card + 1 ≤ k) ∧ (3 ≤ W.card → U.card + 2 ≤ k) ∧
      (6 ≤ W.card → U.card + 3 ≤ k) ∧ (9 ≤ W.card → U.card + 4 ≤ k) ∧
      (14 ≤ W.card → U.card + 5 ≤ k) ∧ (20 ≤ W.card → U.card + 6 ≤ k)) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

def H4 : Prop :=
  ∀ (C : SimpleGraph (Fin 23)) (k : ℕ), 6 ≤ k ∧ k ≤ 7 →
    C.CliqueFree 3 →
    (∀ v, C.degree v ≤ k) →
    (∀ I : Finset (Fin 23), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin 23))) →
    (∀ i j : Fin 23, i.val < k → j.val < k → ¬ C.Adj i j) →
    (∀ i j : Fin 23, k ≤ i.val → i.val < k + 5 → k ≤ j.val → j.val < k + 5 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ U : Finset (Fin 23), C.IsIndepSet (U : Set (Fin 23)) →
      let W := (U ∪ U.biUnion (fun x => C.neighborFinset x))ᶜ
      (1 ≤ W.card → U.card + 1 ≤ k) ∧ (3 ≤ W.card → U.card + 2 ≤ k) ∧
      (6 ≤ W.card → U.card + 3 ≤ k) ∧ (9 ≤ W.card → U.card + 4 ≤ k) ∧
      (14 ≤ W.card → U.card + 5 ≤ k) ∧ (20 ≤ W.card → U.card + 6 ≤ k)) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

namespace TwelveAux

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma relabel_found {n N m : ℕ} {C : SimpleGraph (Fin N)} (σ : Equiv.Perm (Fin N))
    (h : ∃ f : Fin n ↪ Fin N, ∀ i j, i < j →
      m.testBit (i.val * n + j.val) = false → ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin n ↪ Fin N, ∀ i j, i < j →
      m.testBit (i.val * n + j.val) = false → ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma perm_from_disjoint_sets {N a b : ℕ} (hab : a + b ≤ N)
    (A B : Finset (Fin N)) (hA : A.card = a) (hB : B.card = b) (hdis : Disjoint A B) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ i : Fin N, i.val < a → σ i ∈ A) ∧
      (∀ i : Fin N, a ≤ i.val → i.val < a + b → σ i ∈ B) := by
  let P1 : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < a
  let P2 : Finset (Fin N) := Finset.univ.filter fun i : Fin N => a ≤ i.val ∧ i.val < a + b
  have hP1 : P1.card = a := by
    let emb1 : Fin a ↪ Fin N :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => by cases x; cases y; simp at h; exact Fin.ext h⟩
    have heq : P1 = Finset.map emb1 Finset.univ := by
      ext x
      simp only [P1, emb1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hP2 : P2.card = b := by
    let emb2 : Fin b ↪ Fin N :=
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
  let Rsrc : Finset (Fin N) := (P1 ∪ P2)ᶜ
  let Rdst : Finset (Fin N) := (A ∪ B)ᶜ
  have hRcard : Rsrc.card = Rdst.card := by
    rw [Finset.card_compl, Finset.card_compl, Finset.card_union_of_disjoint hPdis,
      Finset.card_union_of_disjoint hdis, hP1, hP2, hA, hB]
  let e1 : P1 ≃ A := Fintype.equivOfCardEq (by simp [hP1, hA])
  let e2 : P2 ≃ B := Fintype.equivOfCardEq (by simp [hP2, hB])
  let e3 : Rsrc ≃ Rdst := Fintype.equivOfCardEq (by simp [hRcard])
  let toF : Fin N → Fin N := fun x =>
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
        exact ((Finset.mem_compl.mp (e3 _).2) (Finset.mem_union_right A (hxy.symm ▸ (e2 _).2))).elim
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma comap_cliqueFree {N : ℕ} {C : SimpleGraph (Fin N)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin N)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma comap_degree {N : ℕ} {C : SimpleGraph (Fin N)} (σ : Equiv.Perm (Fin N)) (v : Fin N) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma comap_no_indep {N k : ℕ} {C : SimpleGraph (Fin N)}
    (hno : ∀ I : Finset (Fin N), I.card = k → ¬ C.IsIndepSet (I : Set (Fin N)))
    (σ : Equiv.Perm (Fin N)) :
    ∀ I : Finset (Fin N), I.card = k → ¬ (C.comap σ).IsIndepSet (I : Set (Fin N)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rw [Finset.card_map, hI])
  intro x hx y hy hne hadj
  rw [Finset.mem_coe, Finset.mem_map] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/285134e84402ed3ea2352b5e090b51fe4c79065b/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.lean (via LTS Wiki)
private lemma bound_deg_of_no_indep {N k : ℕ} {C : SimpleGraph (Fin N)} (ht : C.CliqueFree 3)
    (hno : ∀ I : Finset (Fin N), I.card = k + 1 → ¬ C.IsIndepSet (I : Set (Fin N))) :
    ∀ v : Fin N, C.degree v ≤ k := by
  intro v
  by_contra hgt
  have hle : k + 1 ≤ (C.neighborFinset v).card := by
    rw [C.card_neighborFinset_eq_degree v]
    omega
  obtain ⟨I, hIn, hIk⟩ := Finset.exists_subset_card_eq hle
  have hIind : C.IsIndepSet (I : Set (Fin N)) := by
    intro x hx y hy hne hadj
    exact C.isIndepSet_neighborSet_of_triangleFree ht v
      ((C.mem_neighborFinset v x).mp (hIn hx))
      ((C.mem_neighborFinset v y).mp (hIn hy)) hne hadj
  exact hno I hIk hIind

-- Edge insertion adapted from our https://github.com/lefttosolve2/open-math-agents/pull/292619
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

private lemma extend (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) :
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

end TwelveAux

open TwelveAux

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro hcount h9 h8 h67 C ht _ hno _ _
  obtain ⟨D, hcd, hdt, hs⟩ := extend C ht
  let good := Finset.univ.filter fun I : Finset (Fin 23) => D.IsIndepSet (I : Set (Fin 23))
  obtain ⟨I, _, hc, hi⟩ :=
    exists_indep_six D hdt Finset.univ (by rw [card_univ, Fintype.card_fin]; decide)
  have him : I ∈ good := mem_filter.mpr ⟨mem_univ _, hi⟩
  obtain ⟨A, ham, hmax⟩ := Finset.exists_max_image good Finset.card ⟨I, him⟩
  have hia := (mem_filter.mp ham).2
  let k := A.card
  have hlo : 6 ≤ k := hc.ge.trans (hmax I him)
  have hhi : k ≤ 9 := by
    by_contra hbad
    obtain ⟨J, hj, hj10⟩ := Finset.exists_subset_card_eq (show 10 ≤ A.card by
      change 10 ≤ k
      omega)
    exact hno J hj10 (fun _ hx _ hy hne hadj => hia (hj hx) (hj hy) hne (hcd hadj))
  have hdno : ∀ S : Finset (Fin 23), S.card = k + 1 → ¬ D.IsIndepSet (S : Set (Fin 23)) := by
    intro S hc' hi'
    have hle : S.card ≤ k := hmax S (mem_filter.mpr ⟨mem_univ _, hi'⟩)
    omega
  have hsize : 14 ≤ (Aᶜ : Finset (Fin 23)).card := by
    rw [card_compl, Fintype.card_fin]
    change 14 ≤ 23 - k
    omega
  obtain ⟨B, hb, hbc, hib⟩ := exists_indep_five D hdt Aᶜ hsize
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hb hy)) hx
  have hfit : k + 5 ≤ 23 := by omega
  obtain ⟨σ, hσ, hτ⟩ := perm_from_disjoint_sets hfit A B rfl hbc hd
  let G := D.comap σ
  have hgt : G.CliqueFree 3 := comap_cliqueFree hdt σ
  have hgno := comap_no_indep hdno σ
  have hdeg : ∀ v, G.degree v ≤ k := bound_deg_of_no_indep hgt hgno
  have hA : ∀ i j : Fin 23, i.val < k → j.val < k → ¬ G.Adj i j := by
    intro i j a b' hij
    exact hia (hσ i a) (hσ j b') (σ.injective.ne hij.ne) hij
  have hB : ∀ i j : Fin 23, k ≤ i.val → i.val < k + 5 → k ≤ j.val → j.val < k + 5 →
      ¬ G.Adj i j := by
    intro i j a b' c d hij
    exact hib (hτ i a b') (hτ j c d) (σ.injective.ne hij.ne) hij
  have hsat : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w := by
    intro u v huv hmiss
    obtain ⟨w, hw, hw'⟩ := hs (σ u) (σ v) (σ.injective.ne huv) hmiss
    obtain ⟨w', rfl⟩ := σ.surjective w
    exact ⟨w', hw, hw'⟩
  have hcuts := hcount G k hgt hgno
  suffices h : ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false →
      ¬ G.Adj (f i) (f j) by
    obtain ⟨f, hf⟩ := relabel_found (n := 12) (m := 14855280693082744087392632874) (C := D) σ h
    exact ⟨f, fun i j hij hbit hxy => hf i j hij hbit (hcd hxy)⟩
  by_cases hsml : k ≤ 7
  · exact h67 G k ⟨hlo, hsml⟩ hgt hdeg hgno hA hB hsat hcuts
  by_cases heq : k = 9
  · exact h9 G k heq hgt hdeg hgno hA hB hsat hcuts
  exact h8 G k (by omega) hgt hdeg hgno hA hB hsat hcuts

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H4_R1
