import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

/-!
# Tight opposite neighbourhoods in a 13-vertex Ramsey graph

Credit: @kimihiro64. This addresses the local triangle bound from PR 262420.
A counterexample has at least five tight vertices. Each has a six-set of
non-neighbours consisting of two triangles, with no crossing edge in the
degree-six case and exactly one in the degree-five case. The cost bound
increases the minimum number of such vertices to eight or eleven if the
triangle count drops to sixteen or fifteen. H1 proves these constraints.
H2, H3 and H4 ask for the remaining extension exclusions.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 13 → G.CliqueFree 4 → Gᶜ.CliqueFree 4 → (G.cliqueFinset 2).card = 35 →
    (G.cliqueFinset 3).card < 18 →
    let b := fun v => ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card
    let S := Finset.univ.filter fun v => (G.degree v = 5 ∧ b v = 11) ∨ (G.degree v = 6 ∧ b v = 6)
    let n := fun j => (Finset.univ.filter (fun v => G.degree v = j)).card
    let k := (G.cliqueFinset 3).card
    (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) ∧
    (56 + n 4 + 3 * n 7 ≤ 3 * k + S.card) ∧
    (∀ v ∈ S, ∃ t ⊆ Gᶜ.neighborFinset v, t.card = 6 ∧
      ((G.cliqueFinset 2).filter (· ⊆ t)).card + G.degree v = 12 ∧
      ∃ A ⊆ t, G.IsNClique 3 A ∧ G.IsNClique 3 (t \ A)) ∧
    ((k = 17 ∧ n 7 = 0 ∧ S.card = 5 + n 4 ∧ S = Finset.univ.filter (fun v => G.degree v = 6)) ∨
      (16 ≤ k ∧ 3 * n 4 + 2 * n 7 + 48 ≤ 3 * k ∧ ∀ v ∈ S, G.degree v = 5) ∨
      (15 ≤ k ∧ (∃ v ∈ S, G.degree v = 5) ∧ (∃ v ∈ S, G.degree v = 6)))

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 13 → G.CliqueFree 4 → Gᶜ.CliqueFree 4 → (G.cliqueFinset 2).card = 35 →
    (G.cliqueFinset 3).card < 18 →
    let b := fun v => ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card
    let S := Finset.univ.filter fun v => (G.degree v = 5 ∧ b v = 11) ∨ (G.degree v = 6 ∧ b v = 6)
    let n := fun j => (Finset.univ.filter (fun v => G.degree v = j)).card
    let k := (G.cliqueFinset 3).card
    (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) →
    (56 + n 4 + 3 * n 7 ≤ 3 * k + S.card) →
    (∀ v ∈ S, ∃ t ⊆ Gᶜ.neighborFinset v, t.card = 6 ∧
      ((G.cliqueFinset 2).filter (· ⊆ t)).card + G.degree v = 12 ∧
      ∃ A ⊆ t, G.IsNClique 3 A ∧ G.IsNClique 3 (t \ A)) →
    (k = 17 ∧ n 7 = 0 ∧ S.card = 5 + n 4 ∧ S = Finset.univ.filter (fun v => G.degree v = 6)) → False

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 13 → G.CliqueFree 4 → Gᶜ.CliqueFree 4 → (G.cliqueFinset 2).card = 35 →
    (G.cliqueFinset 3).card < 18 →
    let b := fun v => ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card
    let S := Finset.univ.filter fun v => (G.degree v = 5 ∧ b v = 11) ∨ (G.degree v = 6 ∧ b v = 6)
    let n := fun j => (Finset.univ.filter (fun v => G.degree v = j)).card
    let k := (G.cliqueFinset 3).card
    (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) →
    (56 + n 4 + 3 * n 7 ≤ 3 * k + S.card) →
    (∀ v ∈ S, ∃ t ⊆ Gᶜ.neighborFinset v, t.card = 6 ∧
      ((G.cliqueFinset 2).filter (· ⊆ t)).card + G.degree v = 12 ∧
      ∃ A ⊆ t, G.IsNClique 3 A ∧ G.IsNClique 3 (t \ A)) →
    (16 ≤ k ∧ 3 * n 4 + 2 * n 7 + 48 ≤ 3 * k ∧ ∀ v ∈ S, G.degree v = 5) → False

def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = 13 → G.CliqueFree 4 → Gᶜ.CliqueFree 4 → (G.cliqueFinset 2).card = 35 →
    (G.cliqueFinset 3).card < 18 →
    let b := fun v => ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card
    let S := Finset.univ.filter fun v => (G.degree v = 5 ∧ b v = 11) ∨ (G.degree v = 6 ∧ b v = 6)
    let n := fun j => (Finset.univ.filter (fun v => G.degree v = j)).card
    let k := (G.cliqueFinset 3).card
    (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) →
    (56 + n 4 + 3 * n 7 ≤ 3 * k + S.card) →
    (∀ v ∈ S, ∃ t ⊆ Gᶜ.neighborFinset v, t.card = 6 ∧
      ((G.cliqueFinset 2).filter (· ⊆ t)).card + G.degree v = 12 ∧
      ∃ A ⊆ t, G.IsNClique 3 A ∧ G.IsNClique 3 (t \ A)) →
    (15 ≤ k ∧ (∃ v ∈ S, G.degree v = 5) ∧ (∃ v ∈ S, G.degree v = 6)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1.H1 := by
  intro classify six five mixed V _ _ G _ hn red blue he
  by_contra! hlt
  obtain ⟨hd,hc,hp,hh⟩ := classify G hn red blue he hlt
  rcases hh with a | b | c
  · exact six G hn red blue he hlt hd hc hp a
  · exact five G hn red blue he hlt hd hc hp b
  · exact mixed G hn red blue he hlt hd hc hp c

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H1_R1
