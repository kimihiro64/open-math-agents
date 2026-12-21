import OMAStatements.S_oeis_a268755

-- Reduction oeis-a268755.R1: diagonal pairs imply the columns ending in 0 and 1.
-- Credit: @kimihiro64

namespace OMA.R_oeis_a268755_R1

open OMA.S_oeis_a268755

private theorem advance (n : ℕ) : a (n + 2) = next (build n) := by
  simp only [a, show n + 2-1=n + 1 by omega, build, List.headD_cons]

private theorem buildStep (n : ℕ) : build (n + 1) = a (n + 2) :: build n := by
  rw [advance]
  rfl

private theorem memBuild (n x : ℕ) :
    x ∈ build n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  induction n with
  | zero =>
    simp only [build, List.mem_singleton]
    constructor
    · intro h
      exact ⟨1, by omega, by omega, h.symm⟩
    · rintro ⟨i, hl, hu, e⟩
      have hi : i=1 := by omega
      subst i
      exact e.symm
  | succ n ih =>
    rw [buildStep]
    simp only [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i,hl,hu,e⟩)
      · exact ⟨n + 2, by omega, by omega, h.symm⟩
      · exact ⟨i, hl, by omega, e⟩
    · rintro ⟨i,hl,hu,e⟩
      by_cases hi : i ≤ n + 1
      · exact Or.inr ⟨i,hl,hi,e⟩
      · have : i=n + 2 := by omega
        subst i
        exact Or.inl e.symm

private theorem firstFollowedByZero (x : ℕ) (hx : ∃ i : ℕ, 1 ≤ i ∧ a i=x) :
    ∃ i : ℕ, 1 ≤ i ∧ a i=x ∧ a (i + 1)=0 := by
  let i := Nat.find hx
  have hi : 1 ≤ i ∧ a i=x := Nat.find_spec hx
  have hmin (m : ℕ) (hm : 1 ≤ m) (he : a m=x) : i ≤ m := Nat.find_min' hx ⟨hm,he⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, i=j + 1 := ⟨i-1, by omega⟩
  cases j with
  | zero =>
    exact ⟨1, by decide, by simpa [hj] using hi.2, by decide⟩
  | succ j =>
    have hai : a (j + 2)=x := by simpa [hj, Nat.succ_eq_add_one, Nat.add_assoc] using hi.2
    have hnot : x ∉ build j := by
      intro hm
      obtain ⟨m,hl,hu,e⟩ := (memBuild j x).mp hm
      have := hmin m hl e
      omega
    refine ⟨j + 2, by omega, hai, ?_⟩
    change a ((j + 1) + 2)=0
    rw [advance, buildStep, hai]
    simp [next,hnot]

private theorem history (n : ℕ) : ∃ L : List ℕ, build n = a (n + 1) :: L := by
  cases n with
  | zero => exact ⟨[], rfl⟩
  | succ n => exact ⟨build n, buildStep n⟩

private theorem repeatedFollowedByOne {i x : ℕ} (hi : 1 ≤ i)
    (hx : a i=x) (hy : a (i + 1)=x) : a (i + 2)=1 := by
  obtain ⟨j,rfl⟩ : ∃j : ℕ, i=j + 1 := ⟨i-1, by omega⟩
  obtain ⟨L,hL⟩ := history j
  rw [advance, buildStep, hL, hx, hy]
  simp [next]

def H1 : Prop := ∀ x : ℕ, 2 ≤ x → ∃ i : ℕ, 1 ≤ i ∧ a i=x ∧ a (i + 1)=x

def H2 : Prop := ∀ x y : ℕ, 2 ≤ y → x ≠ y → ∃ i : ℕ, 1 ≤ i ∧ a i=x ∧ a (i + 1)=y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268755.main := by
  intro h1 h2 x y he
  by_cases hy : 2 ≤ y
  · by_cases h : x=y
    · subst x
      exact h1 y hy
    · exact h2 x y hy h
  · have hys : y=0 ∨ y=1 := by omega
    rcases hys with rfl | rfl
    · by_cases hx : x=0
      · subst x
        exact ⟨1, by decide, by decide, by decide⟩
      by_cases hx' : x=1
      · subst x
        exact ⟨3, by decide, by decide, by decide⟩
      obtain ⟨i,hi,hix,_⟩ := h1 x (by omega)
      exact firstFollowedByZero x ⟨i,hi,hix⟩
    · by_cases hx : x=0
      · subst x
        exact ⟨2, by decide, by decide, by decide⟩
      have hx' : x ≠ 1 := fun h => he (by rw [h])
      obtain ⟨i,hi,hix,hix'⟩ := h1 x (by omega)
      exact ⟨i + 1, by omega, hix', repeatedFollowedByOne hi hix hix'⟩

end OMA.R_oeis_a268755_R1
