import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1

/-!
# Counting after deleting one direction at a vertex

For an edge vx, the vertices other than v and x not reached through any
neighbor of v besides x form an independent set. Indeed any such vertex
adjacent to v has no edges in the remainder, while the other vertices
are neighbors of x. At most six vertices can remain.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro C ht hno hs v x hx
  let U := (C.neighborFinset v).erase x
  let T := fun w => (C.neighborFinset w).erase v
  let B := U.biUnion T
  let S := (insert v (insert x B))ᶜ
  have outside {y : Fin 19} (hy : y ∈ S) : y ≠ v ∧ y ≠ x ∧ y ∉ B := by
    simpa only [S, mem_compl, mem_insert, not_or] using hy
  have away {y z : Fin 19} (hy : y ∈ S) (hz : z ∈ S) (hyz : C.Adj y z) :
      C.Adj x y := by
    obtain ⟨hv, hne, _⟩ := outside hy
    obtain ⟨hzv, _, hzB⟩ := outside hz
    have hny : ¬ C.Adj v y := by
      intro h
      exact hzB (mem_biUnion.mpr ⟨y, mem_erase.mpr
        ⟨hne, (C.mem_neighborFinset v y).mpr h⟩,
        mem_erase.mpr ⟨hzv, (C.mem_neighborFinset y z).mpr hyz⟩⟩)
    obtain ⟨w, hw, hyw⟩ := hs v y hv.symm hny
    by_cases eq : w = x
    · exact eq ▸ hyw.symm
    · exact ((outside hy).2.2 (mem_biUnion.mpr ⟨w, mem_erase.mpr
        ⟨eq, (C.mem_neighborFinset v w).mpr hw⟩,
        mem_erase.mpr ⟨hv, (C.mem_neighborFinset w y).mpr hyw.symm⟩⟩)).elim
  have hi : C.IsIndepSet (S : Set (Fin 19)) := by
    intro y hy z hz hne hyz
    exact C.isIndepSet_neighborSet_of_triangleFree ht x
      (away hy hz hyz) (away hz hy hyz.symm) hne hyz
  have h6 : S.card ≤ 6 := by
    by_contra hbad
    obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq (show 7 ≤ S.card by omega)
    exact hno I hc (fun _ ha _ hb hab => hi (hI ha) (hI hb) hab)
  have big : 11 ≤ B.card := by
    have h1 := Finset.card_insert_le v (insert x B)
    have h2 := Finset.card_insert_le x B
    dsimp only [S] at h6
    rw [Finset.card_compl, Fintype.card_fin] at h6
    omega
  calc
    11 ≤ B.card := big
    _ ≤ ∑ w ∈ U, (T w).card := card_biUnion_le
    _ = ∑ w ∈ U, (C.degree w - 1) := by
      apply sum_congr rfl
      intro w hw
      have h : v ∈ C.neighborFinset w :=
        (C.mem_neighborFinset w v).mpr ((C.mem_neighborFinset v w).mp (mem_erase.mp hw).2).symm
      dsimp only [T]
      rw [card_erase_of_mem h, C.card_neighborFinset_eq_degree w]
