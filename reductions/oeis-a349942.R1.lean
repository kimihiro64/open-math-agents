import OMAStatements.S_oeis_a349942

-- Credit: @kimihiro64
namespace OMA.R_oeis_a349942_R1

open OMA.S_oeis_a349942

private theorem cleared (n x y z w : Nat) :
    P n x y z w ↔ 25 * (x^4 + y^2) + z^4 + w^2 = 25*n := by
  unfold P
  omega

private theorem quartic (x : Nat) :
    (x^4 % 16 = 0 ∧ 2 ∣ x) ∨ x^4 % 16 = 1 := by
  have tab : ∀ i : Fin 16, (i.val^4 % 16 = 0 ∧ 2 ∣ i.val) ∨ i.val^4 % 16 = 1 := by decide
  have ht := tab ⟨x%16, Nat.mod_lt _ (by decide)⟩
  change ((x%16)^4 % 16 = 0 ∧ 2 ∣ x%16) ∨ (x%16)^4 % 16 = 1 at ht
  rw [← Nat.pow_mod] at ht
  omega

private theorem quadratic (x : Nat) :
    (x^2 % 16 = 0 ∧ 4 ∣ x) ∨ x^2 % 16 = 1 ∨ x^2 % 16 = 4 ∨ x^2 % 16 = 9 := by
  have tab : ∀ i : Fin 16, (i.val^2 % 16 = 0 ∧ 4 ∣ i.val) ∨
      i.val^2 % 16 = 1 ∨ i.val^2 % 16 = 4 ∨ i.val^2 % 16 = 9 := by decide
  have ht := tab ⟨x%16, Nat.mod_lt _ (by decide)⟩
  change ((x%16)^2 % 16 = 0 ∧ 4 ∣ x%16) ∨
    (x%16)^2 % 16 = 1 ∨ (x%16)^2 % 16 = 4 ∨ (x%16)^2 % 16 = 9 at ht
  rw [← Nat.pow_mod] at ht
  omega

set_option maxHeartbeats 3000000 in
private theorem rigid (n x y z w : Nat) (h : P (16*n) x y z w) :
    2 ∣ x ∧ 4 ∣ y ∧ 2 ∣ z ∧ 4 ∣ w := by
  have hh := (cleared ..).mp h
  have hm : (25 * (x^4 % 16 + y^2 % 16) + z^4 % 16 + w^2 % 16) % 16 = 0 := by
    omega
  clear hh h
  rcases quartic x with ⟨hx,dx⟩ | hx <;>
    rcases quartic z with ⟨hz,dz⟩ | hz <;>
    rcases quadratic y with ⟨hy,dy⟩ | hy | hy | hy <;>
    rcases quadratic w with ⟨hw,dw⟩ | hw | hw | hw <;>
    omega

private theorem scale_p (n x y z w : Nat) :
    P (16*n) (2*x) (4*y) (2*z) (4*w) ↔ P n x y z w := by
  rw [cleared, cleared]
  have hr : 25*((2*x)^4 + (4*y)^2) + (2*z)^4 + (4*w)^2 =
      16*(25*(x^4+y^2) + z^4 + w^2) := by ring
  rw [hr]
  omega

theorem scale_count (n : Nat) : a (16*n) = a n := by
  unfold a
  let f : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat :=
    fun t => (2*t.1, 4*t.2.1, 2*t.2.2.1, 4*t.2.2.2)
  have hf : Function.Injective f := by
    rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    omega
  have hs : {t : Nat × Nat × Nat × Nat | P (16*n) t.1 t.2.1 t.2.2.1 t.2.2.2} =
      f '' {t : Nat × Nat × Nat × Nat | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
    ext t
    rcases t with ⟨x,y,z,w⟩
    constructor
    · intro h
      change P (16*n) x y z w at h
      obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ := rigid n x y z w h
      exact ⟨(x',y',z',w'), (scale_p n x' y' z' w').mp h, rfl⟩
    · rintro ⟨⟨x',y',z',w'⟩, h, he⟩
      have h' : (2*x',4*y',2*z',4*w') = (x,y,z,w) := he
      exact h' ▸ (show (2*x',4*y',2*z',4*w') ∈
        {t : Nat × Nat × Nat × Nat | P (16*n) t.1 t.2.1 t.2.2.1 t.2.2.2} from
        (scale_p n x' y' z' w').mpr h)
  rw [hs]
  exact Set.ncard_image_of_injective _ hf

private theorem count_zero : a 0 = 1 := by
  unfold a
  have hs : {t : Nat × Nat × Nat × Nat | P 0 t.1 t.2.1 t.2.2.1 t.2.2.2} =
      {(0,0,0,0)} := by
    ext t
    rcases t with ⟨x,y,z,w⟩
    constructor
    · intro h
      have he : 25*(x^4+y^2)+z^4+w^2 = 0 := by
        simpa using (cleared 0 x y z w).mp h
      have hx : x=0 := by by_contra hn; exact pow_ne_zero 4 hn (by omega)
      have hy : y=0 := by by_contra hn; exact pow_ne_zero 2 hn (by omega)
      have hz : z=0 := by by_contra hn; exact pow_ne_zero 4 hn (by omega)
      have hw : w=0 := by by_contra hn; exact pow_ne_zero 2 hn (by omega)
      simp [hx,hy,hz,hw]
    · intro h
      have ht : (x,y,z,w) = ((0,0,0,0) : Nat × Nat × Nat × Nat) := h
      rw [ht]
      simp [P]
  rw [hs, Set.ncard_singleton]

/-- Existence only at the primitive scale. -/
def H1 : Prop := ∀ n : Nat, 0 < n → ¬ 16 ∣ n → 0 < a n

/-- Uniqueness only at the primitive scale. -/
def H2 : Prop := ∀ n : Nat, 0 < n → ¬ 16 ∣ n → a n = 1 →
  n ∈ ({7, 8, 23, 44, 47} : Finset Nat)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a349942.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [count_zero]
    · have hp : 0 < n := by omega
      by_cases hd : 16 ∣ n
      · obtain ⟨m, hm⟩ := hd
        obtain ⟨hm1, hm2⟩ := ih m (by omega)
        rw [hm, scale_count]
        refine ⟨hm1, fun h => ?_⟩
        rcases hm2 h with hzero | ⟨k, t, hmem, hmt⟩
        · exact Or.inl (by simp [hzero])
        · refine Or.inr ⟨k+1, t, hmem, ?_⟩
          rw [hmt, pow_succ']
          ring
      · exact ⟨h1 n hp hd, fun h => Or.inr ⟨0,n,h2 n hp hd h,by simp⟩⟩

end OMA.R_oeis_a349942_R1
