import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

/-!
# Edges with a unique common neighbour in the equality case

Credit: @kimihiro64. This applies the vertex-excess identity of PR 262420.
The common-neighbour counts at every vertex satisfy H1. In particular,
edges with one common neighbour form a matching. If no such edge exists,
there is a path joining two nonadjacent vertices of local degree four
inside every neighbourhood, and there are at most 19 opposite triangles.

At an edge with only one common neighbour y, either side remaining
after removal of the other endpoint and y has eight vertices. It is
cubic when y has local degree three. Otherwise precisely two vertices
have degree two and six have degree three. H3 and H4 distinguish
whether a cubic side occurs. H1 is proved in this batch.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let N := fun v => G.neighborFinset v
    let opposite := fun v => ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ N v)).card = 15) →
    (∀ v, 18 ≤ opposite v ∧
      ∑ x ∈ N v, (N v ∩ N x).card ^ 2 =
        2 * opposite v + 60) →
    let side := fun v x y : Fin 24 =>
      let s := N v
      let U := s \ {x,y}
      let d := fun z => (U ∩ N z).card
      let r := (s ∩ N y).card
      U.card = 8 ∧ (∀ z ∈ U, d z = 2 ∨ d z = 3) ∧
      ((r = 3 ∧ (∑ z ∈ U, d z) = 24 ∧ (U.filter (fun z => d z = 2)).card = 0) ∨
       (r = 4 ∧ (∑ z ∈ U, d z) = 22 ∧ (U.filter (fun z => d z = 2)).card = 2))
    (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let l := (s.filter (fun x => c x = 1)).card
    let m := (s.filter (fun x => c x = 2)).card
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 1 ≤ c x ∧ c x ≤ 4) ∧
      l ≤ 1 ∧ h ≤ 4 ∧ 2 ≤ h ∧ h = 2*l+m ∧ t = 15+l+h ∧ t ≤ 20) ∧
    ((∀ v x, G.Adj v x → (N v ∩ N x).card ≠ 1) → (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 2 ≤ c x) ∧ 3 ≤ h ∧ t ≤ 19 ∧
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬G.Adj x y ∧ c x = 4 ∧ c y = 4 ∧
        ∃ z ∈ s, G.Adj x z ∧ G.Adj y z)) ∧
    (∀ v x y, G.Adj v x → N v ∩ N x = {y} →
    (Disjoint (N v \ {x,y}) (N x \ {v,y}) ∧
      (N v ∪ N x).card = 19 ∧
      ((N v ∩ N y).card +
        (N x ∩ N y).card) +
        (N y \ (N v ∪ N x)).card = 10 ∧
    side v x y ∧ side x v y))

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let N := fun v => G.neighborFinset v
    let opposite := fun v => ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ N v)).card = 15) →
    (∀ v, 18 ≤ opposite v ∧
      ∑ x ∈ N v, (N v ∩ N x).card ^ 2 =
        2 * opposite v + 60) →
    (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let l := (s.filter (fun x => c x = 1)).card
    let m := (s.filter (fun x => c x = 2)).card
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 1 ≤ c x ∧ c x ≤ 4) ∧
      l ≤ 1 ∧ h ≤ 4 ∧ 2 ≤ h ∧ h = 2*l+m ∧ t = 15+l+h ∧ t ≤ 20) →
    (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 2 ≤ c x) ∧ 3 ≤ h ∧ t ≤ 19 ∧
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ ¬G.Adj x y ∧ c x = 4 ∧ c y = 4 ∧
        ∃ z ∈ s, G.Adj x z ∧ G.Adj y z) → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let N := fun v => G.neighborFinset v
    let opposite := fun v => ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ N v)).card = 15) →
    (∀ v, 18 ≤ opposite v ∧
      ∑ x ∈ N v, (N v ∩ N x).card ^ 2 =
        2 * opposite v + 60) →
    let side := fun v x y : Fin 24 =>
      let s := N v
      let U := s \ {x,y}
      let d := fun z => (U ∩ N z).card
      let r := (s ∩ N y).card
      U.card = 8 ∧ (∀ z ∈ U, d z = 2 ∨ d z = 3) ∧
      ((r = 3 ∧ (∑ z ∈ U, d z) = 24 ∧ (U.filter (fun z => d z = 2)).card = 0) ∨
       (r = 4 ∧ (∑ z ∈ U, d z) = 22 ∧ (U.filter (fun z => d z = 2)).card = 2))
    (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let l := (s.filter (fun x => c x = 1)).card
    let m := (s.filter (fun x => c x = 2)).card
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 1 ≤ c x ∧ c x ≤ 4) ∧
      l ≤ 1 ∧ h ≤ 4 ∧ 2 ≤ h ∧ h = 2*l+m ∧ t = 15+l+h ∧ t ≤ 20) →
    ∀ v x y, G.Adj v x → N v ∩ N x = {y} →
    (Disjoint (N v \ {x,y}) (N x \ {v,y}) ∧
      (N v ∪ N x).card = 19 ∧
      ((N v ∩ N y).card +
        (N x ∩ N y).card) +
        (N y \ (N v ∪ N x)).card = 10 ∧
    side v x y ∧ side x v y) →
    ((N v ∩ N y).card = 3 ∨ (N x ∩ N y).card = 3) → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    let N := fun v => G.neighborFinset v
    let opposite := fun v => ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ N v)).card = 15) →
    (∀ v, 18 ≤ opposite v ∧
      ∑ x ∈ N v, (N v ∩ N x).card ^ 2 =
        2 * opposite v + 60) →
    let side := fun v x y : Fin 24 =>
      let s := N v
      let U := s \ {x,y}
      let d := fun z => (U ∩ N z).card
      let r := (s ∩ N y).card
      U.card = 8 ∧ (∀ z ∈ U, d z = 2 ∨ d z = 3) ∧
      ((r = 3 ∧ (∑ z ∈ U, d z) = 24 ∧ (U.filter (fun z => d z = 2)).card = 0) ∨
       (r = 4 ∧ (∑ z ∈ U, d z) = 22 ∧ (U.filter (fun z => d z = 2)).card = 2))
    (∀ v,
    let s := N v
    let c := fun x => (s ∩ N x).card
    let t := opposite v
    let l := (s.filter (fun x => c x = 1)).card
    let m := (s.filter (fun x => c x = 2)).card
    let h := (s.filter (fun x => c x = 4)).card
    (∀ x ∈ s, 1 ≤ c x ∧ c x ≤ 4) ∧
      l ≤ 1 ∧ h ≤ 4 ∧ 2 ≤ h ∧ h = 2*l+m ∧ t = 15+l+h ∧ t ≤ 20) →
    ∀ v x y, G.Adj v x → N v ∩ N x = {y} →
    (Disjoint (N v \ {x,y}) (N x \ {v,y}) ∧
      (N v ∪ N x).card = 19 ∧
      ((N v ∩ N y).card +
        (N x ∩ N y).card) +
        (N y \ (N v ∪ N x)).card = 10 ∧
    side v x y ∧ side x v y) →
    (N v ∩ N y).card = 4 → (N x ∩ N y).card = 4 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1.H3 := by
  intro classify dense cubic both G _ red blue tight balance
  obtain ⟨rows,paths,sides⟩ := classify G red blue tight balance
  by_cases hp : ∃ v x, G.Adj v x ∧ (G.neighborFinset v ∩ G.neighborFinset x).card = 1
  · obtain ⟨v,x,hvx,hp⟩ := hp
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hp
    have hf := sides v x y hvx hy
    by_cases h : (G.neighborFinset v ∩ G.neighborFinset y).card = 3 ∨ (G.neighborFinset x ∩ G.neighborFinset y).card = 3
    · exact cubic G red blue tight balance rows v x y hvx hy hf h
    · have ha := hf.2.2.2.1.2.2
      have hb := hf.2.2.2.2.2.2
      apply both G red blue tight balance rows v x y hvx hy hf
      · exact ha.elim (fun q => (h (Or.inl q.1)).elim) (fun q => q.1)
      · exact hb.elim (fun q => (h (Or.inr q.1)).elim) (fun q => q.1)
  · apply dense G red blue tight balance rows
    exact paths (fun v x hvx h => hp ⟨v,x,hvx,h⟩)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H3_R1
