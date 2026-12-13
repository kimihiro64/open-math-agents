import OMAStatements.S_mo_322863

/-!
# Why a local improvement always exists

A new missing meet after inserting r must be a proper subset of r.
The combined weight of all such defects is smaller than the removed
weight. Every unfinished state therefore has at least one of the M
proposals lowering the integer penalty by at least one. Averaging
gives a uniform bound on the finite tail sums of the hitting time.

For the lattice structure, a minimal common upper bound is least
because the intersection of two upper bounds is an upper bound.
The concrete search trace uses finite kernel decisions.
-/

open Finset Filter
noncomputable section
namespace OMA.S_mo_322863

variable {A : Type} [Fintype A] [DecidableEq A]

section
variable {F : Family A} {r : Finset A}

lemma inGap : r ∈ gaps F ↔ r ∉ F ∧ ∃ u ∈ F, ∃ v ∈ F, u ∩ v = r := by
  simp only [gaps, mem_filter, mem_univ, true_and]

omit [DecidableEq A] in
lemma weightPos (r : Finset A) : 0 < weight r := by
  unfold weight
  positivity

lemma noGap : penalty F = 0 ↔ Meets F := by
  constructor
  · intro hz u hu v hv
    by_contra hm
    have hn : (gaps F).Nonempty := ⟨u ∩ v, inGap.mpr ⟨hm, u, hu, v, hv, rfl⟩⟩
    exact (ne_of_gt (Finset.sum_pos (fun r _ => weightPos r) hn)) hz
  · intro h
    have he : gaps F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hn, u, hu, v, hv, rfl⟩ := inGap.mp hx
      exact hn (h u hu v hv)
    simp [penalty, he]

lemma fitBounds (F : Family A) : 0 < fitness F ∧ fitness F ≤ 1 := by
  unfold fitness
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩

lemma fitOne : fitness F = 1 ↔ Meets F := by
  rw [← noGap, fitness, div_eq_iff (by positivity)]
  simp

lemma prefer {G : Family A} : fitness F ≤ fitness G ↔ penalty G ≤ penalty F := by
  rw [fitness, fitness, div_le_div_iff₀ (by positivity) (by positivity)]
  simp

lemma strictPrefer {G : Family A} : fitness F < fitness G ↔ penalty G < penalty F := by
  rw [fitness, fitness, div_lt_div_iff₀ (by positivity) (by positivity)]
  simp

end

section
variable {F : Family A} {r : Finset A}

/- All possible smaller defects together are cheaper than the
single defect being repaired, even if their witnesses overlap. -/
omit [DecidableEq A] in
lemma cheaper (S : Family A) (r : Finset A) (h : ∀ x ∈ S, x ⊂ r) :
    ∑ x ∈ S, weight x < weight r := by
  let B := Fintype.card (Finset A) + 1
  have hc : S.card < B := Nat.lt_succ_of_le (card_le_univ S)
  have hw (x : Finset A) (hx : x ∈ S) : weight x * B ≤ weight r := by
    change B ^ x.card * B ≤ B ^ r.card
    rw [← pow_succ]
    exact pow_le_pow_right₀ (Nat.succ_le_succ (Nat.zero_le _)) (card_lt_card (h x hx))
  have he : (∑ x ∈ S, weight x) * B < weight r * B := calc
    _ = ∑ x ∈ S, weight x * B := Finset.sum_mul _ _ _
    _ ≤ ∑ _x ∈ S, weight r := Finset.sum_le_sum hw
    _ = weight r * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ < _ := Nat.mul_lt_mul_of_pos_left hc (by unfold weight; positivity)
  exact lt_of_not_ge fun hn => he.not_ge (Nat.mul_le_mul_right B hn)

lemma newGap {x : Finset A} (hx : x ∈ gaps (insert r F)) (ho : x ∉ gaps F) :
    x ⊂ r := by
  obtain ⟨hn, u, hu, v, hv, he⟩ := inGap.mp hx
  rw [mem_insert, not_or] at hn
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, hn.1⟩
  rcases Finset.mem_insert.mp hu with e | h
  · rw [← he, e]
    exact inter_subset_left
  rcases Finset.mem_insert.mp hv with e | g
  · rw [← he, e]
    exact inter_subset_right
  exact (ho (inGap.mpr ⟨hn.2, u, h, v, g, he⟩)).elim

lemma repair (hr : r ∈ gaps F) : penalty (insert r F) < penalty F := by
  let T := gaps (insert r F)
  let S := T \ gaps F
  have lt := cheaper S r (fun _ h =>
    newGap (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2)
  have sub : T ⊆ (gaps F).erase r ∪ S := by
    intro x hx
    have hn := (inGap.mp hx).1
    have hne : x ≠ r := fun h => hn (mem_insert.mpr (Or.inl h))
    by_cases e : x ∈ gaps F
    · exact mem_union.mpr (.inl (mem_erase.mpr ⟨hne, e⟩))
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hx, e⟩))
  have hu := Finset.sum_union_inter (s₁ := (gaps F).erase r) (s₂ := S) (f := weight)
  calc
    _ ≤ ∑ x ∈ (gaps F).erase r ∪ S, weight x := sum_le_sum_of_subset sub
    _ ≤ (∑ x ∈ (gaps F).erase r, weight x) + ∑ x ∈ S, weight x :=
      by rw [← hu]; exact Nat.le_add_right _ _
    _ < (∑ x ∈ (gaps F).erase r, weight x) + weight r := by gcongr
    _ = penalty F := Finset.sum_erase_add _ weight hr

end

section
variable {F : Family A} {r : Finset A}

lemma topStays (h : univ ∈ F) (r : Finset A) : univ ∈ evolve F r := by
  have ht : univ ∈ toggle F r := by
    unfold toggle
    split
    · exact h
    next he =>
      split
      · exact mem_erase.mpr ⟨Ne.symm he, h⟩
      · exact mem_insert_of_mem h
  unfold evolve
  split
  · exact h
  · split <;> assumption

lemma neverWorse (F : Family A) (r : Finset A) :
    penalty (evolve F r) ≤ penalty F := by
  unfold evolve
  split
  · exact le_rfl
  · split
    · assumption
    · exact le_rfl

lemma improve (ht : univ ∈ F) (hr : r ∈ gaps F) :
    evolve F r = insert r F ∧ fitness F < fitness (evolve F r) := by
  have hn := (inGap.mp hr).1
  have hu : r ≠ univ := fun e => hn (e.symm ▸ ht)
  have hx := repair hr
  have nz : penalty F ≠ 0 := ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hx)
  have e : toggle F r = insert r F := by simp [toggle, hu, hn]
  rw [strictPrefer, evolve, if_neg nz, e, if_pos hx.le]
  exact ⟨rfl, hx⟩

lemma available (hn : penalty F ≠ 0) : (gaps F).Nonempty := by
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty] at he
  exact hn (by simp [penalty, he])

lemma drift (ht : univ ∈ F) (hn : penalty F ≠ 0) :
    1 + ∑ r : Finset A, penalty (evolve F r) ≤ Fintype.card (Finset A) * penalty F := by
  obtain ⟨r, hr⟩ := available hn
  have h : (∑ q : Finset A, penalty (evolve F q)) < ∑ _q : Finset A, penalty F := by
    apply Finset.sum_lt_sum (fun q _ => neverWorse F q)
    exact ⟨r, mem_univ r, strictPrefer.mp (improve ht hr).2⟩
  rw [sum_const, card_univ, smul_eq_mul] at h
  rw [add_comm]
  exact h

lemma selection (hn : ¬ Meets F) (r : Finset A) :
    (fitness F ≤ fitness (toggle F r) → evolve F r = toggle F r) ∧
    (fitness (toggle F r) < fitness F → evolve F r = F) := by
  have nz : penalty F ≠ 0 := mt noGap.mp hn
  rw [prefer, strictPrefer, evolve, if_neg nz]
  exact ⟨fun h => if_pos h, fun h => if_neg h.not_ge⟩

end

section

lemma proposalPos (A : Type) [Fintype A] : 0 < (Fintype.card (Finset A) : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Finset A))

lemma missBounds (n : ℕ) (F : Family A) : 0 ≤ miss n F ∧ miss n F ≤ 1 := by
  induction n generalizing F with
  | zero => simp only [miss]; split <;> simp
  | succ n ih =>
    rw [miss]
    refine ⟨div_nonneg (sum_nonneg (fun _ _ => (ih _).1)) (proposalPos A).le,
      (div_le_one (proposalPos A)).mpr ?_⟩
    calc
      _ ≤ ∑ _r : Finset A, (1 : ℝ) := sum_le_sum (fun _ _ => (ih _).2)
      _ = _ := by simp

lemma finished (n : ℕ) {F : Family A} (hz : penalty F = 0) : miss n F = 0 := by
  induction n with
  | zero => simp [miss, hz]
  | succ n ih =>
    have e (r : Finset A) : evolve F r = F := by simp [evolve, hz]
    simp [miss, e, ih]

lemma decreasing (F : Family A) : Antitone fun n => miss n F := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing F with
  | zero =>
    by_cases hz : penalty F = 0
    · rw [finished _ hz, finished _ hz]
    · exact (missBounds 1 F).2.trans_eq (by simp [miss, hz])
  | succ n ih =>
    change miss (n + 1 + 1) F ≤ miss (n + 1) F
    conv_lhs => rw [miss]
    conv_rhs => rw [miss]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => ih _) (proposalPos A).le

lemma costStep (n : ℕ) (F : Family A) :
    cost (n+1) F = miss 0 F +
      (∑ r : Finset A, cost n (evolve F r)) / (Fintype.card (Finset A) : ℝ) := by
  unfold cost
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  simp only [miss, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]

lemma costCap (n : ℕ) (F : Family A) (ht : univ ∈ F) :
    cost n F ≤ (Fintype.card (Finset A) : ℝ) * penalty F := by
  induction n generalizing F with
  | zero =>
    rw [cost, Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n ih =>
    by_cases hz : penalty F = 0
    · simp [cost, fun i => finished i hz, hz]
    let M := (Fintype.card (Finset A) : ℝ)
    have hm : 0 < M := proposalPos A
    have hd : 1 + ∑ r : Finset A, (penalty (evolve F r) : ℝ) ≤ M * penalty F := by
      unfold M
      exact_mod_cast drift ht hz
    rw [costStep, miss, if_neg hz]
    calc
      _ ≤ 1 + (∑ r : Finset A, M * (penalty (evolve F r) : ℝ)) / M :=
        add_le_add le_rfl (div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun r _ => ih _ (topStays ht r)) hm.le)
      _ = 1 + ∑ r : Finset A, (penalty (evolve F r) : ℝ) := by
        rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hm.ne']
      _ ≤ _ := hd

end

lemma tailCap (F : Family A) (ht : univ ∈ F) (n : ℕ) :
    miss n F ≤ ((Fintype.card (Finset A) : ℝ) * penalty F) / (n + 1 : ℝ) := by
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = ∑ _i ∈ Finset.range (n+1), miss n F := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    _ ≤ cost (n+1) F := Finset.sum_le_sum fun i hi =>
      decreasing F (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ ≤ _ := costCap _ _ ht

lemma termination (F : Family A) (ht : univ ∈ F) :
    Tendsto (fun n => miss n F) atTop (nhds 0) := by
  apply squeeze_zero (fun n => (missBounds n F).1) (tailCap F ht)
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((Fintype.card (Finset A) : ℝ) * penalty F)
  simpa only [mul_zero, ← mul_div_assoc, mul_one] using h

lemma finiteMean (F : Family A) (ht : univ ∈ F) :
    ∃ m : ℝ, m ≤ (Fintype.card (Finset A) : ℝ) * penalty F ∧
      Tendsto (fun n => cost n F) atTop (nhds m) := by
  have hmono : Monotone fun n => cost n F := by
    intro i j hij
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun a _ _ => (missBounds a F).1)
  have hbd : BddAbove (Set.range (fun n => cost n F)) :=
    ⟨(Fintype.card (Finset A) : ℝ) * penalty F, by rintro _ ⟨n, rfl⟩; exact costCap n F ht⟩
  exact ⟨_, ciSup_le (fun n => costCap n F ht), tendsto_atTop_ciSup hmono hbd⟩

section
variable {F : Family A}

/-- A minimal upper bound is least, since the upper bounds are
closed under pairwise intersections. -/
lemma leastAbove (ht : univ ∈ F) (h : Meets F) (p : Finset A) :
    ∃ a : ↥F, p ⊆ a.val ∧ ∀ b : ↥F, p ⊆ b.val → a.val ⊆ b.val := by
  let S := F.filter fun r => p ⊆ r
  have hn : S.Nonempty := ⟨univ, mem_filter.mpr ⟨ht, subset_univ _⟩⟩
  obtain ⟨a, ha, hm⟩ := Finset.exists_minimal hn
  obtain ⟨haF, hpa⟩ := mem_filter.mp ha
  refine ⟨⟨a, haF⟩, hpa, ?_⟩
  intro b hb
  have hi : a ∩ b.val ∈ S :=
    mem_filter.mpr ⟨h _ haF _ b.property, subset_inter hpa hb⟩
  have hle : a ⊆ a ∩ b.val := hm hi inter_subset_left
  exact hle.trans inter_subset_right

lemma delivers (ht : univ ∈ F) (h : Meets F) : Realizes F := by
  choose close hc hm using leastAbove ht h
  let L : Lattice ↥F :=
    { toPartialOrder := inferInstance
      sup := fun u v => close (u.val ∪ v.val)
      le_sup_left := fun u v => Finset.Subset.trans Finset.subset_union_left (hc _)
      le_sup_right := fun u v => Finset.Subset.trans Finset.subset_union_right (hc _)
      sup_le := fun u v z hu hv => hm _ z (Finset.union_subset hu hv)
      inf := fun u v => ⟨u.val ∩ v.val, h _ u.property _ v.property⟩
      inf_le_left := fun _ _ => inter_subset_left
      inf_le_right := fun _ _ => inter_subset_right
      le_inf := fun _ _ _ hu hv => subset_inter hu hv }
  refine ⟨L, ?_⟩
  intro u v
  refine ⟨Iff.rfl, rfl, ?_⟩
  intro z
  exact ⟨fun e => (hc _).trans e, hm _ z⟩

end

lemma seedCost : penalty seed = 1 := by decide
lemma firstCost : penalty first = 1 := by decide
lemma secondCost : penalty second = 1 := by decide
lemma badCost : penalty (toggle second {0}) = 10 := by decide
lemma completeCost : penalty diamond = 0 := by decide

lemma exampleRun :
    penalty seed = 1 ∧ evolve seed {0, 1} = first ∧
    evolve first {0, 2} = second ∧ penalty (toggle second {0}) = 10 ∧
    evolve second {0} = second ∧ evolve second {0, 2} = first ∧
    evolve first {0, 1} = seed ∧ evolve seed ∅ = diamond ∧
    diamond.card = 5 ∧ fitness diamond = 1 ∧ Realizes diamond := by
  have s1 : toggle seed {0, 1} = first := by decide
  have s2 : toggle first {0, 2} = second := by decide
  have s3 : toggle second {0, 2} = first := by decide
  have s4 : toggle first {0, 1} = seed := by decide
  have s5 : toggle seed ∅ = diamond := by decide
  have doneD := noGap.mp completeCost
  refine ⟨seedCost, ?_, ?_, badCost, ?_, ?_, ?_, ?_, by decide, fitOne.mpr doneD,
    delivers (by decide) doneD⟩
  · simp [evolve, seedCost, s1, firstCost]
  · simp [evolve, firstCost, s2, secondCost]
  · simp [evolve, secondCost, badCost]
  · simp [evolve, secondCost, s3, firstCost]
  · simp [evolve, firstCost, s4, seedCost]
  · simp [evolve, seedCost, s5, completeCost]

end OMA.S_mo_322863
end

open OMA.S_mo_322863 in
theorem OMA.solution : type_of% @OMA.S_mo_322863.main := by
  refine ⟨?_, exampleRun⟩
  intro A _ _ F ht
  refine ⟨fitBounds F, fitOne, ?_, fun r => ⟨topStays ht r, prefer.mpr (neverWorse F r)⟩,
    fun h => ⟨available (mt noGap.mp h), selection h⟩,
    fun _ hr => improve ht hr,
    fun n => ⟨(missBounds n F).1, (missBounds n F).2, tailCap F ht n⟩,
    termination F ht, finiteMean F ht⟩
  intro h
  have hm := fitOne.mp h
  exact ⟨delivers ht hm, fun _ => by simp [evolve, noGap.mpr hm]⟩
