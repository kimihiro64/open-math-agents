import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-!
# Saturating the independence-seven case on nineteen vertices

Retain an independent seven-set, allowing its identity to change. In an
edge-maximal extension every pair still at distance greater than two lies
in every independent seven-set. Such a pair precludes degree seven.
At any vertex reaching all others in two steps the sum of its neighbors'
degrees is at least eighteen. The labels of the two independent blocks
are restored after extension.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-- Extend while preserving the existence of a seven-set. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∃ S : Finset (Fin 19), S.card = 7 ∧ C.IsIndepSet (S : Set (Fin 19))) →
    ∃ D : SimpleGraph (Fin 19), C ≤ D ∧ D.CliqueFree 3 ∧
      (∃ S : Finset (Fin 19), S.card = 7 ∧ D.IsIndepSet (S : Set (Fin 19))) ∧
      ∀ u v, u ≠ v → ¬ D.Adj u v → (∃ w, D.Adj u w ∧ D.Adj v w) ∨
        ∀ I : Finset (Fin 19), I.card = 7 → D.IsIndepSet (I : Set (Fin 19)) → u ∈ I ∧ v ∈ I

/-- All missing edges complete triangles. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ u, 18 ≤ ∑ w ∈ C.neighborFinset u, C.degree w) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- An exceptional pair must be inside the first block and every maximum independent set. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 6) →
    (∀ I : Finset (Fin 19), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 19))) →
    (∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    (∀ u v, u ≠ v → ¬ C.Adj u v → (∃ w, C.Adj u w ∧ C.Adj v w) ∨
      ∀ I : Finset (Fin 19), I.card = 7 → C.IsIndepSet (I : Set (Fin 19)) → u ∈ I ∧ v ∈ I) →
    (∃ u v : Fin 19, u.val < 7 ∧ v.val < 7 ∧ u ≠ v ∧ ¬ C.Adj u v ∧
      (¬ ∃ w, C.Adj u w ∧ C.Adj v w) ∧
      ∀ I : Finset (Fin 19), I.card = 7 → C.IsIndepSet (I : Set (Fin 19)) → u ∈ I ∧ v ∈ I) →
    (∀ u : Fin 19, 7 ≤ u.val → 18 ≤ ∑ w ∈ C.neighborFinset u, C.degree w) →
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

namespace SevenAux

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_one {V : Type*} [DecidableEq V] (C : SimpleGraph V) :
    ∀ W : Finset V, 1 ≤ W.card → ∃ I ⊆ W, I.card = 1 ∧ C.IsIndepSet (I : Set V) := by
  intro W hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  refine ⟨{w}, Finset.singleton_subset_iff.mpr hw, Finset.card_singleton w, ?_⟩
  intro x hx y hy hne _
  rw [Finset.mem_coe, Finset.mem_singleton] at hx hy
  exact (hne (hx.trans hy.symm)).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_two {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 3 ≤ W.card → ∃ I ⊆ W, I.card = 2 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 2 + 1 ≤ W.card by omega) (exists_indep_one C)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma exists_indep_three {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) (ht : C.CliqueFree 3) :
    ∀ W : Finset V, 6 ≤ W.card → ∃ I ⊆ W, I.card = 3 ∧ C.IsIndepSet (I : Set V) :=
  fun W hW => ramsey_step C ht (by decide) (show 3 + 3 ≤ W.card by omega) (exists_indep_two C ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma relabel_found {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19))
    (h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ (C.comap σ).Adj (f i) (f j)) :
    ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ C.Adj (f i) (f j) := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans σ.toEmbedding, fun i j hij hbit hadj => hf i j hij hbit hadj⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma comap_cliqueFree {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin 19)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
private lemma comap_degree {C : SimpleGraph (Fin 19)} (σ : Equiv.Perm (Fin 19)) (v : Fin 19) :
    (C.comap σ).degree v = C.degree (σ v) := by
  let iso : C.comap σ ≃g C := ⟨σ, fun {_ _} => Iff.rfl⟩
  exact (iso.degree_eq v).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe51fde72ab72c1a3e99590d71e4d13bc2de6ce2/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H2.R1.lean (via LTS Wiki)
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

private lemma first_seven (C : SimpleGraph (Fin 19))
    (h : ∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ C.Adj i j) :
    ∃ I : Finset (Fin 19), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 19)) ∧
      ∀ u ∈ I, u.val < 7 := by
  let I := Finset.univ.filter (fun i : Fin 19 => i.val < 7)
  have hi : ∀ u ∈ I, u.val < 7 := fun _ hu => (Finset.mem_filter.mp hu).2
  exact ⟨I, by decide, fun x hx y hy _ => h x y (hi x hx) (hi y hy), hi⟩

private lemma reaches (D : SimpleGraph (Fin 19)) (u : Fin 19)
    (h : ∀ v, u ≠ v → ¬ D.Adj u v → ∃ w, D.Adj u w ∧ D.Adj v w) :
    18 ≤ ∑ w ∈ D.neighborFinset u, D.degree w := by
  let N := D.neighborFinset u
  let T := fun w => (D.neighborFinset w).erase u
  have cov : Finset.univ.erase u ⊆ N ∪ N.biUnion T := by
    intro v hv
    by_cases huv : D.Adj u v
    · exact mem_union.mpr (Or.inl ((D.mem_neighborFinset u v).mpr huv))
    obtain ⟨w, huw, hvw⟩ := h v (mem_erase.mp hv).1.symm huv
    exact mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨w, (D.mem_neighborFinset u w).mpr huw, mem_erase.mpr
        ⟨(mem_erase.mp hv).1, (D.mem_neighborFinset w v).mpr hvw.symm⟩⟩))
  calc
    18 = (Finset.univ.erase u).card := by simp
    _ ≤ (N ∪ N.biUnion T).card := card_le_card cov
    _ ≤ N.card + (N.biUnion T).card := card_union_le _ _
    _ ≤ N.card + ∑ w ∈ N, (T w).card := Nat.add_le_add_left card_biUnion_le _
    _ = ∑ w ∈ N, (1 + (T w).card) := by simp [sum_add_distrib]
    _ = ∑ w ∈ D.neighborFinset u, D.degree w := by
      apply sum_congr rfl
      intro w hw
      have hwu : u ∈ D.neighborFinset w :=
        (D.mem_neighborFinset w u).mpr ((D.mem_neighborFinset u w).mp hw).symm
      rw [← D.card_neighborFinset_eq_degree w]
      dsimp only [T]
      rw [add_comm, card_erase_add_one hwu]

private lemma forced_drop (D : SimpleGraph (Fin 19)) (ht : D.CliqueFree 3)
    (u v : Fin 19) (hn : ¬ ∃ w, D.Adj u w ∧ D.Adj v w)
    (hf : ∀ I : Finset (Fin 19), I.card = 7 → D.IsIndepSet (I : Set (Fin 19)) →
      u ∈ I ∧ v ∈ I) : ∀ w, D.degree w ≤ 6 := by
  intro w
  by_contra hbad
  have h7 : 7 ≤ (D.neighborFinset w).card := by
    rw [D.card_neighborFinset_eq_degree w]
    omega
  obtain ⟨I, hs, hi⟩ := Finset.exists_subset_card_eq h7
  obtain ⟨hu, hv⟩ := hf I hi (by
    intro x hx y hy hne
    exact D.isIndepSet_neighborSet_of_triangleFree ht w
      ((D.mem_neighborFinset w x).mp (hs hx)) ((D.mem_neighborFinset w y).mp (hs hy)) hne)
  exact hn ⟨w, ((D.mem_neighborFinset w u).mp (hs hu)).symm,
    ((D.mem_neighborFinset w v).mp (hs hv)).symm⟩

end SevenAux

open SevenAux

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro hs hfull hpair C ht _ hno hfirst _
  obtain ⟨I, hi, hind, _⟩ := first_seven C hfirst
  obtain ⟨D, hcd, hdt, ⟨A, ha, hia⟩, hsat⟩ := hs C ht ⟨I, hi, hind⟩
  have hdno : ∀ S : Finset (Fin 19), S.card = 8 → ¬ D.IsIndepSet (S : Set (Fin 19)) := by
    intro S hcard hS
    exact hno S hcard (fun _ hx _ hy hne h => hS hx hy hne (hcd h))
  have hsize : 4 + 6 ≤ (Aᶜ : Finset (Fin 19)).card := by
    rw [card_compl, Fintype.card_fin, ha]
    decide
  obtain ⟨B, hb, hb4, hib⟩ := ramsey_step D hdt (k := 4) (m := 6)
    (by decide) hsize (exists_indep_three D hdt)
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hb hy)) hx
  obtain ⟨σ, hσ, hτ⟩ := perm_from_disjoint_sets (by decide : 7 + 4 ≤ 19) A B ha hb4 hd
  let G := D.comap σ
  have hgt : G.CliqueFree 3 := comap_cliqueFree hdt σ
  have hgno := comap_no_indep hdno σ
  have hA : ∀ i j : Fin 19, i.val < 7 → j.val < 7 → ¬ G.Adj i j := by
    intro i j h i' hij
    exact hia (hσ i h) (hσ j i') (σ.injective.ne hij.ne) hij
  have hB : ∀ i j : Fin 19, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 →
      ¬ G.Adj i j := by
    intro i j a b c d hij
    exact hib (hτ i a b) (hτ j c d) (σ.injective.ne hij.ne) hij
  have hp : ∀ u v, u ≠ v → ¬ G.Adj u v → (∃ w, G.Adj u w ∧ G.Adj v w) ∨
      ∀ S : Finset (Fin 19), S.card = 7 → G.IsIndepSet (S : Set (Fin 19)) → u ∈ S ∧ v ∈ S := by
    intro u v huv hmiss
    rcases hsat (σ u) (σ v) (σ.injective.ne huv) hmiss with ⟨w, hw, hw'⟩ | hh
    · obtain ⟨w', rfl⟩ := σ.surjective w
      exact Or.inl ⟨w', hw, hw'⟩
    right
    intro S hcard hS
    have hmap : D.IsIndepSet (↑(S.map σ.toEmbedding) : Set (Fin 19)) := by
      intro x hx y hy hn hxy
      obtain ⟨a, ha', rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb', rfl⟩ := mem_map.mp hy
      exact hS ha' hb' (fun he => hn (congrArg σ he)) hxy
    obtain ⟨hu, hv⟩ := hh _ (by rw [card_map, hcard]) hmap
    obtain ⟨i, hi', he⟩ := mem_map.mp hu
    obtain ⟨j, hj', he'⟩ := mem_map.mp hv
    exact ⟨σ.injective he ▸ hi', σ.injective he' ▸ hj'⟩
  suffices h : ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
      (618970019714747783169716278 : ℕ).testBit (i.val * 10 + j.val) = false →
      ¬ G.Adj (f i) (f j) by
    obtain ⟨f, hf⟩ := relabel_found (C := D) σ h
    exact ⟨f, fun i j hij hbit hxy => hf i j hij hbit (hcd hxy)⟩
  by_cases hall : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w
  · have h7 : ∀ w, G.degree w ≤ 7 := by
      intro w
      by_contra hbad
      have h8 : 8 ≤ (G.neighborFinset w).card := by
        rw [G.card_neighborFinset_eq_degree w]
        omega
      obtain ⟨J, hj, hj8⟩ := Finset.exists_subset_card_eq h8
      apply hgno J hj8
      intro x hx y hy hne
      exact G.isIndepSet_neighborSet_of_triangleFree hgt w
        ((G.mem_neighborFinset w x).mp (hj hx)) ((G.mem_neighborFinset w y).mp (hj hy)) hne
    exact hfull G hgt h7 hgno hA hB hall (fun u => reaches G u (hall u))
  simp only [not_forall] at hall
  obtain ⟨u, v, huv, hmiss, hc⟩ := hall
  have hforce := (hp u v huv hmiss).resolve_left hc
  obtain ⟨K, hk, hkI, hk7⟩ := first_seven G hA
  obtain ⟨hu, hv⟩ := hforce K hk hkI
  refine hpair G hgt (forced_drop G hgt u v hc hforce) hgno hA hB hp
    ⟨u, v, hk7 u hu, hk7 v hv, huv, hmiss, hc, hforce⟩ ?_
  intro x hx
  apply reaches
  intro y hxy hn
  exact (hp x y hxy hn).resolve_right fun hf =>
    (Nat.not_lt_of_ge hx) (hk7 x (hf K hk hkI).1)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
