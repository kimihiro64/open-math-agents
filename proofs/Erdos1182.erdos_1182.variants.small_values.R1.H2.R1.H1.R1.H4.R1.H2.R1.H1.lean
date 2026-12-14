import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
# A bound for all subsets of a neighborhood

Let U be any subset of the neighbors of v. Count v, its neighbors and
the vertices reached from U. Every remaining vertex lies in the
neighborhood of some w outside U adjacent to v. Inside each such
neighborhood these remaining vertices together with U are independent.

Credit: @kimihiro64
-/

open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro C k ht ha hs v U hU
  let N := C.neighborFinset v
  let T := fun w => (C.neighborFinset w).erase v
  let B := insert v (N ∪ U.biUnion T)
  let S := Bᶜ
  let R := fun w => S ∩ C.neighborFinset w
  have outside {y : Fin 21} (hy : y ∈ S) : y ≠ v ∧ y ∉ N ∧ y ∉ U.biUnion T := by
    simpa only [S, B, mem_compl, mem_insert, mem_union, not_or] using hy
  have separate {x y : Fin 21} (hx : x ∈ U) (hy : y ∈ S) : ¬ C.Adj x y := by
    intro hxy
    exact (outside hy).2.2 (mem_biUnion.mpr ⟨x, hx, mem_erase.mpr
      ⟨(outside hy).1, (C.mem_neighborFinset x y).mpr hxy⟩⟩)
  have cover : S ⊆ (N \ U).biUnion R := by
    intro y hy
    have hm := outside hy
    have hn : ¬ C.Adj v y := fun h => hm.2.1 ((C.mem_neighborFinset v y).mpr h)
    obtain ⟨w, hw, hyw⟩ := hs v y hm.1.symm hn
    have hwu : w ∉ U := fun hw' => separate hw' hy hyw.symm
    exact mem_biUnion.mpr ⟨w, mem_sdiff.mpr ⟨(C.mem_neighborFinset v w).mpr hw, hwu⟩,
      mem_inter.mpr ⟨hy, (C.mem_neighborFinset w y).mpr hyw.symm⟩⟩
  have part (w : Fin 21) : (R w).card ≤ k - U.card := by
    have dis : Disjoint U (R w) :=
      Finset.disjoint_left.mpr fun _ hx hy => (outside (mem_inter.mp hy).1).2.1 (hU hx)
    have ind : C.IsIndepSet (↑(U ∪ R w) : Set (Fin 21)) := by
      intro x hx y hy hne hxy
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact C.isIndepSet_neighborSet_of_triangleFree ht v
          ((C.mem_neighborFinset v x).mp (hU hx)) ((C.mem_neighborFinset v y).mp (hU hy)) hne hxy
      · exact separate hx (mem_inter.mp hy).1 hxy
      · exact separate hy (mem_inter.mp hx).1 hxy.symm
      · exact C.isIndepSet_neighborSet_of_triangleFree ht w
          ((C.mem_neighborFinset w x).mp (mem_inter.mp hx).2)
          ((C.mem_neighborFinset w y).mp (mem_inter.mp hy).2) hne hxy
    have hcard : (U ∪ R w).card ≤ k := by
      by_contra hbad
      obtain ⟨I, hI, hc⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ (U ∪ R w).card by omega)
      exact ha I hc (fun _ hx _ hy hne => ind (hI hx) (hI hy) hne)
    rw [card_union_of_disjoint dis] at hcard
    omega
  have hrest : S.card ≤ (C.degree v - U.card) * (k - U.card) := by
    have h := (card_le_card cover).trans
      (card_biUnion_le_card_mul _ _ (k - U.card) (fun w _ => part w))
    change U ⊆ N at hU
    rw [card_sdiff_of_subset hU] at h
    rw [← C.card_neighborFinset_eq_degree v]
    exact h
  have hseen : B.card ≤ 1 + C.degree v + ∑ w ∈ U, (C.degree w - 1) := by
    have h := Finset.card_insert_le v (N ∪ U.biUnion T)
    have hsum : (U.biUnion T).card ≤ ∑ w ∈ U, (C.degree w - 1) := by
      refine card_biUnion_le.trans ?_
      apply le_of_eq
      apply sum_congr rfl
      intro w hw
      have hwv := (C.mem_neighborFinset w v).mpr ((C.mem_neighborFinset v w).mp (hU hw)).symm
      dsimp only [T]
      rw [card_erase_of_mem hwv, C.card_neighborFinset_eq_degree w]
    have hN : N.card = C.degree v := C.card_neighborFinset_eq_degree v
    have hb := card_union_le N (U.biUnion T)
    dsimp only [B]
    omega
  have htotal : B.card + S.card = 21 := by
    rw [add_comm, show S = Bᶜ from rfl, card_compl_add_card, Fintype.card_fin]
  exact htotal.ge.trans (Nat.add_le_add hseen hrest)
