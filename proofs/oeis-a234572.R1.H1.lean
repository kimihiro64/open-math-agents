import OMAReductions.R_oeis_a234572_R1

-- Credit: @kimihiro64
-- The strict increase follows by adjoining a part equal to one and omitting the singleton partition.

theorem OMA.solution : OMA.R_oeis_a234572_R1.H1 := by
  intro n hn
  change Fintype.card (Nat.Partition n) < Fintype.card (Nat.Partition (n+1))
  let f : Nat.Partition n → Nat.Partition (n+1) := fun p =>
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with rfl | hi
        · decide
        · exact p.parts_pos hi
      parts_sum := by simp [p.parts_sum, Nat.add_comm] }
  have hf : Function.Injective f := by
    intro a b hab
    apply Nat.Partition.ext
    have hparts := congrArg Nat.Partition.parts hab
    change 1 ::ₘ a.parts = 1 ::ₘ b.parts at hparts
    exact (Multiset.cons_inj_right 1).mp hparts
  have hns : ¬Function.Surjective f := by
    intro hs
    let z : Nat.Partition (n+1) :=
      { parts := {n+1}
        parts_pos := by
          intro i hi
          simp at hi
          omega
        parts_sum := by simp }
    obtain ⟨p,hp⟩ := hs z
    have hm : 1 ∈ (f p).parts := by simp [f]
    rw [hp] at hm
    simp [z] at hm
    omega
  exact Fintype.card_lt_of_injective_not_surjective f hf hns

