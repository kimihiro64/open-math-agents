import OMAStatements.S_mo_384778

/-!
# Joint eigenfunctionals and finite-field resultant search

Source: https://mathoverflow.net/questions/384778
Credit: @kimihiro64

Evaluation descends through the ideal of the equations. Conversely the
transpose equations force the functional on every polynomial by induction.
For background on constructing multiplication matrices see arXiv:1711.04543.

For the second method, eliminate with a monic split polynomial. Its resultant
is a product in the tag polynomial ring after specialization. That ring is
a domain, so some factor must vanish as a polynomial. Reading the individual
tags recovers *all* equations at the same point. The splitting argument
never picks random weights or assumes that a point over an extension is
rational. The final step keeps one feasible half of a coordinate at a time.
-/

open MvPolynomial
noncomputable section
namespace OMA.S_mo_384778

variable {K σ ι : Type} [Field K]

lemma joint_value {L : Type} [Field L] [Algebra K L] (f : ι → MvPolynomial σ K)
    (x : σ → L) (w : Coord f →ₗ[K] L) (hw : Joint f x w) (p : MvPolynomial σ K) :
    w (Ideal.Quotient.mk (Ideal.span (Set.range f)) p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have hc : (C c : MvPolynomial σ K) = c • (1 : MvPolynomial σ K) := by
      rw [smul_eq_C_mul, mul_one]
    rw [aeval_C, hc, ← Ideal.Quotient.mkₐ_eq_mk K, map_smul, map_one,
      map_smul, hw.1, Algebra.smul_def, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, hw.2, hp, map_mul, aeval_X]

lemma joint_roots {L : Type} [Field L] [Algebra K L] (f : ι → MvPolynomial σ K)
    (x : σ → L) :
    (∀ j, aeval x (f j) = 0) ↔ ∃! w : Coord f →ₗ[K] L, Joint f x w := by
  let I := Ideal.span (Set.range f)
  constructor
  · intro hx
    have hi : I ≤ RingHom.ker (aeval x : MvPolynomial σ K →ₐ[K] L) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.mpr (hx j)
    let φ := Ideal.Quotient.liftₐ I (aeval x) (fun _ h => RingHom.mem_ker.mp (hi h))
    have hφ : Joint f x φ.toLinearMap := by
      refine ⟨map_one φ, ?_⟩
      intro i v
      have he : φ (Ideal.Quotient.mk I (X i)) = x i := by
        change aeval x (X i : MvPolynomial σ K) = x i
        exact aeval_X x i
      change φ (v * Ideal.Quotient.mk I (X i)) = φ v * x i
      rw [map_mul, he]
    refine ⟨φ.toLinearMap, hφ, ?_⟩
    intro w hw
    apply LinearMap.ext
    intro v
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) v
    exact (joint_value f x w hw p).trans (joint_value f x _ hφ p).symm
  · rintro ⟨w, hw, _⟩ j
    have hz : Ideal.Quotient.mk I (f j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
    rw [← joint_value f x w hw]
    exact (congrArg w hz).trans (map_zero w)

lemma point_map (x : σ → K) (p : MvPolynomial σ K) :
    atPoint x (MvPolynomial.map (C : K →+* MvPolynomial ι K) p) =
      C (MvPolynomial.eval x p) := by
  unfold atPoint
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul, map_mul, map_X, eval_X, eval_X]

lemma tag_zero [Fintype ι] (f : ι → MvPolynomial σ K) (x : σ → K) :
    atPoint x (tag f) = 0 ↔ ∀ j, MvPolynomial.eval x (f j) = 0 := by
  classical
  have he : atPoint x (tag f) =
      ∑ j, C (MvPolynomial.eval x (f j)) * (X j : MvPolynomial ι K) := by
    unfold tag
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, point_map]
    simp [atPoint]
  rw [he]
  constructor
  · intro h j
    have hh := congrArg (MvPolynomial.eval (fun k => if k = j then (1 : K) else 0)) h
    simpa [map_sum] using hh
  · intro h
    simp [h]

omit [Field K] in
lemma split_resultant {R : Type} [CommRing R] [Nontrivial R]
    (S : Finset K) (z : K → R) (g : Polynomial R) :
    Polynomial.resultant (∏ a ∈ S, (Polynomial.X - Polynomial.C (z a))) g =
      ∏ a ∈ S, Polynomial.eval (z a) g := by
  rw [Polynomial.resultant_prod_left S (fun a => Polynomial.X - Polynomial.C (z a))
    g g.natDegree (by simp) le_rfl]
  apply Finset.prod_congr rfl
  intro a _
  rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl]

lemma point_slice [DecidableEq σ] (x : σ → K) (i : σ) (a : K)
    (p : MvPolynomial σ (MvPolynomial ι K)) :
    atPoint x (Polynomial.eval (C (C a)) (sliceAt i p)) =
      atPoint (Function.update x i a) p := by
  unfold atPoint sliceAt
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.eval_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, Polynomial.eval_mul, map_mul, hp, map_mul, map_X, eval_X, eval_X]
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

lemma eliminate_zero [DecidableEq σ] (x : σ → K) (i : σ) (S : Finset K)
    (p : MvPolynomial σ (MvPolynomial ι K)) :
    atPoint x (eliminate i S p) = 0 ↔
      ∃ a ∈ S, atPoint (Function.update x i a) p = 0 := by
  unfold eliminate
  rw [split_resultant S (fun a => C (C a)) (sliceAt i p), map_prod, Finset.prod_eq_zero_iff]
  simp only [point_slice]

lemma sweep_zero [DecidableEq σ] (B : σ → Finset K)
    (p : MvPolynomial σ (MvPolynomial ι K)) (l : List σ) (x : σ → K) :
    atPoint x (sweep B p l) = 0 ↔
      ∃ y : σ → K, (∀ j ∈ l, y j ∈ B j) ∧ (∀ j ∉ l, y j = x j) ∧ atPoint y p = 0 := by
  induction l generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x, by simp, by simp, h⟩
    · rintro ⟨y, _, hy, hz⟩
      have he : y = x := funext (fun j => hy j (by simp))
      subst y
      exact hz
  | cons i l ih =>
    rw [sweep, eliminate_zero]
    constructor
    · rintro ⟨a, ha, h⟩
      obtain ⟨y, hin, hout, hz⟩ := (ih _).mp h
      refine ⟨y, ?_, ?_, hz⟩
      · intro j hj
        rcases List.mem_cons.mp hj with hji | hj
        · subst j
          by_cases hj : i ∈ l
          · exact hin i hj
          · rw [hout i hj, Function.update_self]
            exact ha
        · exact hin j hj
      · intro j hj
        simp only [List.mem_cons, not_or] at hj
        rw [hout j hj.2, Function.update_of_ne hj.1]
    · rintro ⟨y, hin, hout, hz⟩
      refine ⟨y i, hin i (by simp), (ih _).mpr ⟨y, ?_, ?_, hz⟩⟩
      · exact fun j hj => hin j (List.mem_cons_of_mem _ hj)
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hout j (by simp [hji, hj])

lemma box_correct [Fintype σ] [DecidableEq σ] [Fintype ι]
    (f : ι → MvPolynomial σ K) (B : σ → Finset K) :
    testBox f B = 0 ↔ ∃ x : σ → K, (∀ i, x i ∈ B i) ∧ ∀ j, MvPolynomial.eval x (f j) = 0 := by
  unfold testBox
  rw [sweep_zero]
  simp [tag_zero]

omit [Field K] in
lemma half_spec [DecidableEq K] (S : Finset K) :
    halfSet S ⊆ S ∧ (halfSet S).card = S.card / 2 := by
  unfold halfSet
  constructor
  · intro a ha
    exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp ha))
  · rw [List.toFinset_card_of_nodup S.nodup_toList.take, List.length_take,
      Finset.length_toList, min_eq_left (Nat.div_le_self _ _)]

lemma cut_correct [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (i : σ) (B : σ → Finset K) (n : ℕ)
    (h : testBox f B = 0) (hc : (B i).card ≤ 2 * n) :
    testBox f (cutBox f i B) = 0 ∧ (cutBox f i B i).card ≤ n ∧
      ∀ j, j ≠ i → cutBox f i B j = B j := by
  obtain ⟨hsub, hcard⟩ := half_spec (B i)
  unfold cutBox
  dsimp only
  split
  · rename_i ht
    refine ⟨ht, ?_, fun j hj => Function.update_of_ne hj _ _⟩
    rw [Function.update_self, hcard]
    omega
  · rename_i ht
    refine ⟨?_, ?_, fun j hj => Function.update_of_ne hj _ _⟩
    · obtain ⟨x, hx, hz⟩ := (box_correct _ _).mp h
      have hnot : x i ∉ halfSet (B i) := by
        intro hi
        apply ht
        apply (box_correct _ _).mpr
        refine ⟨x, ?_, hz⟩
        intro j
        by_cases hj : j = i
        · subst j
          rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          exact hx j
      apply (box_correct _ _).mpr
      refine ⟨x, ?_, hz⟩
      intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact Finset.mem_sdiff.mpr ⟨hx i, hnot⟩
      · rw [Function.update_of_ne hj]
        exact hx j
    · rw [Function.update_self, Finset.card_sdiff_of_subset hsub, hcard]
      omega

lemma narrow_correct [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (i : σ) (n : ℕ) (B : σ → Finset K)
    (h : testBox f B = 0) (hc : (B i).card ≤ 2 ^ n) :
    testBox f (narrow f i n B) = 0 ∧ (narrow f i n B i).card ≤ 1 ∧
      ∀ j, j ≠ i → narrow f i n B j = B j := by
  induction n generalizing B with
  | zero => exact ⟨h, by simpa [narrow] using hc, fun _ _ => rfl⟩
  | succ n ih =>
    rw [pow_succ'] at hc
    obtain ⟨hz, hn, he⟩ := cut_correct f i B (2 ^ n) h hc
    obtain ⟨hz', hn', he'⟩ := ih _ hz hn
    exact ⟨hz', hn', fun j hj => (he' j hj).trans (he j hj)⟩

lemma locate_correct [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (n : ℕ) (l : List σ) (B : σ → Finset K)
    (h : testBox f B = 0) (hc : ∀ j, (B j).card ≤ 2 ^ n) :
    testBox f (locate f n l B) = 0 ∧
      (∀ j ∈ l, (locate f n l B j).card ≤ 1) ∧
      ∀ j ∉ l, locate f n l B j = B j := by
  induction l generalizing B with
  | nil => exact ⟨h, by simp, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain ⟨hz, hn, he⟩ := narrow_correct f i n B h (hc i)
    have hb : ∀ j, (narrow f i n B j).card ≤ 2 ^ n := by
      intro j
      by_cases hj : j = i
      · subst j
        have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
        exact hn.trans hp
      · rw [he j hj]
        exact hc j
    obtain ⟨hz', hin, hout⟩ := ih _ hz hb
    rw [locate]
    refine ⟨hz', ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with hji | hj
      · subst j
        by_cases hi : i ∈ l
        · exact hin i hi
        · rw [hout i hi]
          exact hn
      · exact hin j hj
    · intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [hout j hj.2, he j hj.1]

lemma solve_correct [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype K] [DecidableEq K]
    (f : ι → MvPolynomial σ K) (n : ℕ) (hc : Fintype.card K ≤ 2 ^ n) :
    match solve f n with
    | none => ¬ ∃ x : σ → K, ∀ j, MvPolynomial.eval x (f j) = 0
    | some x => ∀ j, MvPolynomial.eval x (f j) = 0 := by
  let B : σ → Finset K := fun _ => Finset.univ
  unfold solve
  dsimp only
  by_cases ht : testBox f B = 0
  · rw [if_pos ht]
    let D := locate f n Finset.univ.toList B
    have hb : ∀ i, (B i).card ≤ 2 ^ n := fun _ => hc
    obtain ⟨hz, hin, _⟩ := locate_correct f n Finset.univ.toList B ht hb
    obtain ⟨x, hx, hs⟩ := (box_correct _ _).mp hz
    have he : (fun i => (D i).toList.headD 0) = x := by
      funext i
      have hu : (D i).card ≤ 1 := hin i (by simp)
      have hd : D i = {x i} := by
        ext a
        rw [Finset.mem_singleton]
        exact ⟨fun ha => Finset.card_le_one_iff.mp hu ha (hx i), fun ha => ha.symm ▸ hx i⟩
      simp [hd]
    change ∀ j, MvPolynomial.eval (fun i => (D i).toList.headD 0) (f j) = 0
    rw [he]
    exact hs
  · rw [if_neg ht]
    change ¬ ∃ x : σ → K, ∀ j, MvPolynomial.eval x (f j) = 0
    rintro ⟨x, hx⟩
    exact ht ((box_correct _ _).mpr ⟨x, fun _ => Finset.mem_univ _, hx⟩)

end OMA.S_mo_384778
end

open OMA.S_mo_384778 in
theorem OMA.solution : type_of% @OMA.S_mo_384778.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L σ ι _ _ _ f x
    exact joint_roots f x
  · intro K σ ι _ _ _ _ f B
    exact box_correct f B
  · intro K σ ι _ _ _ _ _ _ f n hn
    exact solve_correct f n hn
