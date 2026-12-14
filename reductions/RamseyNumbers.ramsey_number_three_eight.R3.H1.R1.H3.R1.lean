import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1

-- Credit: @kimihiro64
/-!
# Restrict the vertices missed by the independent five-set

This is the five-vertex case of @absane's PR 244240. Split the outside
vertices without neighbours in B according to whether they carry d.
The carriers X are independent, so at most two can be added to B.
Any two noncarriers Y must be adjacent, since otherwise adding them
gives an independent seven-set missing d. Hence Y has at most two
vertices by triangle-freeness.

If B uses only five labels, every vertex of Y must carry the unique
other unused label e. Adjacent vertices cannot share it. Thus in H1
there are at most three missed vertices, and in H2 at most four.

Reference: McKay and Min, The value of the Ramsey number R(3,8).
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H3_R1

open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (d : Fin 7),
    B.card = 5 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ b ∈ B, d ∉ A b) → (∀ i, 1 ≤ (A i).card) →
    1 + (∑ i, (A i).card) ≤ 49 →
    (B.biUnion A).card = 5 →
    ∀ X Y : Finset (Fin 20),
    (∀ i, i ∈ X ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∈ A i) →
    (∀ i, i ∈ Y ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∉ A i) →
    X.card ≤ 2 → Y.card ≤ 1 → F.IsClique Y →
    ∀ e, e ∉ B.biUnion A → e ≠ d → (∀ i ∈ Y, e ∈ A i) →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨
       (Disjoint J B ∧ (J.biUnion A ∪ {d}).card < J.card + 1))

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7))
    (B : Finset (Fin 20)) (d : Fin 7),
    B.card = 5 → F.CliqueFree 3 → Fᶜ.IsClique B →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ b ∈ B, d ∉ A b) → (∀ i, 1 ≤ (A i).card) →
    1 + (∑ i, (A i).card) ≤ 49 →
    (B.biUnion A).card = 6 →
    ∀ X Y : Finset (Fin 20),
    (∀ i, i ∈ X ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∈ A i) →
    (∀ i, i ∈ Y ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∉ A i) →
    X.card ≤ 2 → Y.card ≤ 2 → F.IsClique Y →
    ∃ J : Finset (Fin 20), Fᶜ.IsClique J ∧
      ((J.biUnion A).card < J.card ∨
       (Disjoint J B ∧ (J.biUnion A ∪ {d}).card < J.card + 1))

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1.H3 := by
  intro five six F A B D sizeB sizeD tri indep edges avoid pos sum
  obtain ⟨d, rfl⟩ := Finset.card_eq_one.mp sizeD
  rw [Finset.card_singleton] at sum
  have missingD (b) (hb : b ∈ B) : d ∉ A b := fun hd =>
    Finset.disjoint_left.mp (avoid b hb) hd (mem_singleton_self d)
  by_contra bad
  let X := univ.filter fun i => i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∈ A i
  let Y := univ.filter fun i => i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∉ A i
  have hx (i) : i ∈ X ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∈ A i := by simp [X]
  have hy (i) : i ∈ Y ↔ i ∉ B ∧ (∀ b ∈ B, ¬ F.Adj i b) ∧ d ∉ A i := by simp [Y]
  have extend (J : Finset (Fin 20)) (cl : Fᶜ.IsClique J)
      (free : ∀ i ∈ J, i ∉ B ∧ ∀ b ∈ B, ¬ F.Adj i b) :
      J.card + 5 ≤ ((J ∪ B).biUnion A).card := by
    have both : Fᶜ.IsClique (J ∪ B : Finset (Fin 20)) := by
      intro a ha b hb ne
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
      · exact cl ha hb ne
      · exact ⟨ne, (free a ha).2 b hb⟩
      · exact ⟨ne, fun h => (free b hb).2 a ha h.symm⟩
      · exact indep ha hb ne
    have dis : Disjoint J B := Finset.disjoint_left.mpr fun i hi => (free i hi).1
    rw [← sizeB, ← Finset.card_union_of_disjoint dis]
    exact Nat.le_of_not_gt fun h => bad ⟨J ∪ B, both, Or.inl h⟩
  have xc : Fᶜ.IsClique X := by
    intro i hi j hj ne
    exact ⟨ne, fun h => Finset.disjoint_left.mp (edges i j h)
      ((hx i).mp hi).2.2 ((hx j).mp hj).2.2⟩
  have xbound : X.card ≤ 2 := by
    have a := extend X xc (fun i hi => ⟨((hx i).mp hi).1, ((hx i).mp hi).2.1⟩)
    have b : ((X ∪ B).biUnion A).card ≤ 7 := by
      simpa using Finset.card_le_univ ((X ∪ B).biUnion A)
    omega
  have yc : F.IsClique Y := by
    intro y hy' x hx' ne
    by_contra noedge
    have pair : Fᶜ.IsClique ({y, x} : Finset (Fin 20)) := by
      intro a ha b hb diff
      change a ∈ ({y, x} : Finset (Fin 20)) at ha
      change b ∈ ({y, x} : Finset (Fin 20)) at hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (diff rfl).elim
      · exact ⟨diff, noedge⟩
      · exact ⟨diff, fun h => noedge h.symm⟩
      · exact (diff rfl).elim
    have sub : ({y, x} : Finset (Fin 20)) ⊆ Y := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hy'
      · exact hx'
    have a := extend {y, x} pair fun i hi =>
      ⟨((hy i).mp (sub hi)).1, ((hy i).mp (sub hi)).2.1⟩
    have small : (({y, x} ∪ B : Finset (Fin 20)).biUnion A) ⊆ univ \ {d} := by
      intro z hz
      obtain ⟨i, hi, hzi⟩ := mem_biUnion.mp hz
      refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
      intro eq
      have zd := mem_singleton.mp eq
      subst z
      rcases mem_union.mp hi with h | h
      · exact ((hy i).mp (sub h)).2.2 hzi
      · exact missingD i h hzi
    have b := a.trans (card_le_card small)
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_singleton] at b
    simp [ne] at b
  have nd : d ∉ B.biUnion A := by
    intro h
    obtain ⟨b, hb, hd⟩ := mem_biUnion.mp h
    exact missingD b hb hd
  have low : 5 ≤ (B.biUnion A).card := by
    rw [← sizeB]
    exact Nat.le_of_not_gt fun h => bad ⟨B, indep, Or.inl h⟩
  have up : (B.biUnion A).card ≤ 6 := by
    have a := Finset.card_le_univ (insert d (B.biUnion A))
    rw [card_insert_of_notMem nd, Fintype.card_fin] at a
    omega
  by_cases sz : (B.biUnion A).card = 5
  · have one : (univ \ insert d (B.biUnion A)).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem nd, sz]
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp one
    have outside : e ∉ insert d (B.biUnion A) :=
      (mem_sdiff.mp (he.symm ▸ mem_singleton_self e : e ∈ univ \ insert d (B.biUnion A))).2
    have forced (i) (hi : i ∈ Y) : e ∈ A i := by
      by_contra absent
      have cl : Fᶜ.IsClique ({i} : Finset (Fin 20)) := by
        intro a ha b hb ne
        exact (ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
      have a := extend {i} cl (by simpa using And.intro ((hy i).mp hi).1 ((hy i).mp hi).2.1)
      have sub : (({i} ∪ B : Finset (Fin 20)).biUnion A) ⊆ B.biUnion A := by
        intro z hz
        obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hz
        rcases mem_union.mp hj with h | h
        · have ji := mem_singleton.mp h
          subst j
          by_contra out
          have ze : z ∈ univ \ insert d (B.biUnion A) := by
            refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
            intro hin
            rcases mem_insert.mp hin with rfl | yes
            · exact ((hy i).mp hi).2.2 hzj
            · exact out yes
          rw [he, mem_singleton] at ze
          exact absent (ze ▸ hzj)
        · exact mem_biUnion.mpr ⟨j, h, hzj⟩
      have small := a.trans (card_le_card sub)
      simp [sz] at small
    have ybound : Y.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra ne
      exact Finset.disjoint_left.mp (edges i j (yc hi hj ne)) (forced i hi) (forced j hj)
    exact bad (five F A B d sizeB tri indep edges missingD pos sum sz X Y hx hy
      xbound ybound yc e (fun h => outside (mem_insert_of_mem h))
        (fun h => outside (mem_insert.mpr (Or.inl h))) forced)
  have ybound : Y.card ≤ 2 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
    have ca := card_erase_of_mem ha
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (Y.erase a).card by omega)
    have cb := card_erase_of_mem hb
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < ((Y.erase a).erase b).card by omega)
    obtain ⟨ba, by'⟩ := mem_erase.mp hb
    obtain ⟨cne, hc'⟩ := mem_erase.mp hc
    obtain ⟨cna, cy⟩ := mem_erase.mp hc'
    let S : Finset (Fin 20) := {c, b, a}
    have sub : S ⊆ Y := by
      intro i hi
      simp only [S, mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact cy
      · exact by'
      · exact ha
    have size : S.card = 3 := by simp [S, cne, cna, ba]
    have cl : F.IsClique S := by
      intro i hi j hj ne
      exact yc (sub hi) (sub hj) ne
    exact @tri S ⟨cl, size⟩
  exact bad (six F A B d sizeB tri indep edges missingD pos sum (by omega)
    X Y hx hy xbound ybound yc)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H3_R1
