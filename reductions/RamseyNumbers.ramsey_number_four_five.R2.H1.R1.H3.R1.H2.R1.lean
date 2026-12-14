import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1

/-!
# Three exceptional neighbourhoods in the regular (4,5,24) case

Credit: @kimihiro64. This refines the positive-excess case of @tic-top
in PR 262420. Count the degrees 1, 2 and 4 in the neighbourhood of v.
There are ten vertices, so the remaining multiplicity is determined.
The three possibilities left by H1 are

* four twos, two threes and four fours,
* one one, one two, five threes and three fours,
* one one, two twos, three threes and four fours.

The first two possibilities force exactly 18 triangles on the opposite
side. The last permits 18 or 19. The extension problems retain all the
original ambient conditions. H1 is proved in this batch.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    ∀ v, 96 < ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 →
    let d := fun x => (G.neighborFinset v ∩ G.neighborFinset x).card
    let a := ((G.neighborFinset v).filter (fun x => d x = 1)).card
    let b := ((G.neighborFinset v).filter (fun x => d x = 2)).card
    let c := ((G.neighborFinset v).filter (fun x => d x = 4)).card
    let q := ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2
    (a=0 ∧ b=4 ∧ c=4 ∧ q=98) ∨
    (a=1 ∧ b=1 ∧ c=3 ∧ q=98) ∨
    (a=1 ∧ b=2 ∧ c=4 ∧ q=100)

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    (∀ v, 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card) →
    ∀ v,
    let d := fun x => (G.neighborFinset v ∩ G.neighborFinset x).card
    let a := ((G.neighborFinset v).filter (fun x => d x = 1)).card
    let b := ((G.neighborFinset v).filter (fun x => d x = 2)).card
    let c := ((G.neighborFinset v).filter (fun x => d x = 4)).card
    a = 0 → b = 4 → c = 4 → ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card = 18 → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    (∀ v, 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card) →
    ∀ v,
    let d := fun x => (G.neighborFinset v ∩ G.neighborFinset x).card
    let a := ((G.neighborFinset v).filter (fun x => d x = 1)).card
    let b := ((G.neighborFinset v).filter (fun x => d x = 2)).card
    let c := ((G.neighborFinset v).filter (fun x => d x = 4)).card
    a = 1 → b = 1 → c = 3 → ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card = 18 → False

def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 24)) [DecidableRel G.Adj], G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v, G.degree v = 10 ∧ ((G.cliqueFinset 2).filter (· ⊆ G.neighborFinset v)).card = 15) →
    (∀ v, 18 ≤ ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card) →
    ∀ v,
    let d := fun x => (G.neighborFinset v ∩ G.neighborFinset x).card
    let a := ((G.neighborFinset v).filter (fun x => d x = 1)).card
    let b := ((G.neighborFinset v).filter (fun x => d x = 2)).card
    let c := ((G.neighborFinset v).filter (fun x => d x = 4)).card
    a = 1 → b = 2 → c = 4 → ((G.cliqueFinset 3).filter (· ⊆ Gᶜ.neighborFinset v)).card ≤ 19 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1.H2 := by
  intro classify first second third G _ red blue tight lower v hv
  have ht := lower v
  have high : 96 < ∑ x ∈ G.neighborFinset v, (G.neighborFinset v ∩ G.neighborFinset x).card ^ 2 := by omega
  rcases classify G red blue tight v high with
    ⟨ha,hb,hc,hq⟩ | ⟨ha,hb,hc,hq⟩ | ⟨ha,hb,hc,hq⟩
  · exact first G red blue tight lower v ha hb hc (by omega)
  · exact second G red blue tight lower v ha hb hc (by omega)
  · exact third G red blue tight lower v ha hb hc (by omega)

end OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H2_R1
