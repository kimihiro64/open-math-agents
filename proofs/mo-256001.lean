import OMAStatements.S_mo_256001

/-!
# Detecting boundaries on matched lower cells

Isolate each coordinate of a restricted boundary by eliminating
successors in the acyclic relation. The resulting surjection gives
the exact defect by rank–nullity. Computing homology directly avoids
any assumption of Morse inequalities or of a supplied Betti vector.
-/

open Module
noncomputable section
namespace OMA.S_mo_256001

section
variable {K R S : Type} [Field K] [DecidableEq S] {m : ℕ}

lemma expandCoord (a : Fin m → K) :
    (∑ j, a j • (Pi.single j 1 : Fin m → K)) = a := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma basisInRange {D : (S → K) →ₗ[K] (R → K)} {l : Fin m → R} {u : Fin m → S}
    (ho : Oriented D l u) (i : Fin m) :
    (Pi.single i 1 : Fin m → K) ∈ (restrictRows D l).range := by
  induction i using ho.2.induction
  rename_i k ih
  let Q := restrictRows D l
  let b : D.range := ⟨D (Pi.single (u k) 1), Pi.single (u k) 1, rfl⟩
  let a := Q b
  let e : Fin m → K := Pi.single k 1
  have h0 : a k ≠ 0 := ho.1 k
  have ha : a ∈ Q.range := ⟨b,rfl⟩
  have hr : a - a k • e ∈ Q.range := by
    rw [← expandCoord (a - a k • e)]
    apply Submodule.sum_mem
    intro j _
    by_cases he : j = k
    · subst j
      simp [e]
    by_cases hn : a j = 0
    · simp [e, Pi.single_apply, he, hn]
    exact Q.range.smul_mem _ (ih j ⟨he,hn⟩)
  have ht := Q.range.sub_mem ha hr
  rw [sub_sub_cancel] at ht
  have hu := Q.range.smul_mem (a k)⁻¹ ht
  rw [inv_smul_smul₀ h0] at hu
  exact hu

lemma onto {D : (S → K) →ₗ[K] (R → K)} {l : Fin m → R} {u : Fin m → S}
    (ho : Oriented D l u) : Function.Surjective (restrictRows D l) := by
  intro a
  change a ∈ (restrictRows D l).range
  rw [← expandCoord a]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (basisInRange ho i))

lemma rangeCount [Fintype R] {D : (S → K) →ₗ[K] (R → K)} {l : Fin m → R}
    {u : Fin m → S} (ho : Oriented D l u) :
    finrank K D.range = m + defect D l := by
  have h := (restrictRows D l).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (onto ho), finrank_top, finrank_pi, Fintype.card_fin] at h
  exact h.symm

omit [DecidableEq S] in
lemma detectsIff [Fintype R] (D : (S → K) →ₗ[K] (R → K)) (l : Fin m → R) :
    Detects D l ↔ defect D l = 0 := by
  unfold defect
  rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro hd b hb
    obtain ⟨v,hv⟩ := b.property
    have h : restrictRows D l b = 0 := hb
    have hz := hd v (fun i => by rw [hv]; exact congrFun h i)
    exact Subtype.ext (hv.symm.trans hz)
  · intro h v hv
    let b : D.range := ⟨D v, v, rfl⟩
    have hb : restrictRows D l b = 0 := funext hv
    exact congrArg Subtype.val (h b hb)

end

section
variable {K : Type} [Field K] {C : ℕ → Type} [∀ k, Fintype (C k)]
  [∀ k, DecidableEq (C k)] {m : ℕ → ℕ} {D : Differential K C}
  {l : ∀ k, Fin (m k) → C k} {u : ∀ k, Fin (m k) → C (k+1)}

lemma countCritical (hm : Acyclic D l u) (k : ℕ) :
    critical l u k = Fintype.card (C (k+1)) - (m k + m (k+1)) := by
  have dis : Disjoint (Finset.univ.image (u k)) (Finset.univ.image (l (k+1))) := by
    rw [Finset.disjoint_left]
    intro x hx he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp he
    exact (hm k).2.2.1 i j eq.symm
  rw [critical, Finset.card_compl, Finset.card_union_of_disjoint dis,
    Finset.card_image_of_injective _ (hm k).2.1,
    Finset.card_image_of_injective _ (hm (k+1)).1]
  simp

omit [∀ k, DecidableEq (C k)] in
lemma countCells (hd : ∀ k, (D (k+1)).range ≤ (D k).ker) (k : ℕ) :
    Fintype.card (C (k+1)) = finrank K (D k).range + betti D k +
      finrank K (D (k+1)).range := by
  have h := (D k).finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  have eq := ((D (k+1)).range.submoduleOf (D k).ker).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe (hd k)).finrank_eq] at eq
  unfold betti
  rw [← h, ← eq]
  exact (add_assoc _ _ _).symm

lemma excess (hd : ∀ k, (D (k+1)).range ≤ (D k).ker)
    (hm : Acyclic D l u) (k : ℕ) :
    critical l u k = betti D k + defect (D k) (l k) + defect (D (k+1)) (l (k+1)) := by
  rw [countCritical hm, countCells hd,
    rangeCount (hm k).2.2.2, rangeCount (hm (k+1)).2.2.2]
  omega

lemma criterion (hd : ∀ k, (D (k+1)).range ≤ (D k).ker)
    (hm : Acyclic D l u) :
    Perfect D l u ↔ ∀ k, Detects (D k) (l k) := by
  constructor
  · intro hp k
    rw [detectsIff]
    have h := excess hd hm k
    rw [hp k] at h
    omega
  · intro ht k
    have hz (t : ℕ) := (detectsIff _ _).mp (ht t)
    rw [excess hd hm, hz, hz, add_zero, add_zero]

lemma best (hd : ∀ k, (D (k+1)).range ≤ (D k).ker) (hm : Acyclic D l u)
    (hp : Perfect D l u) {b : ℕ → ℕ} {s : ∀ k, Fin (b k) → C k}
    {t : ∀ k, Fin (b k) → C (k+1)} (hb : Acyclic D s t) (k : ℕ) :
    b k ≤ m k := by
  have hz := (detectsIff _ _).mp ((criterion hd hm).mp hp k)
  have ha := rangeCount (hm k).2.2.2
  have he := rangeCount (hb k).2.2.2
  omega

end

section
variable {R S : Type} [DecidableEq S]

def sumCells (T : Finset S) : S → ZMod 2 := ∑ s ∈ T, Pi.single s 1

lemma countParity (D : (S → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2))
    (T : Finset S) (r : R) : D (sumCells T) r = 0 ↔ 2 ∣ hits D T r := by
  have binary : ∀ z : ZMod 2, z = if z ≠ 0 then 1 else 0 := by decide
  have he : D (sumCells T) r = (hits D T r : ZMod 2) := by
    rw [sumCells, map_sum, Finset.sum_apply, hits, ← Finset.sum_boole]
    exact Finset.sum_congr rfl (fun s _ => binary _)
  rw [he, ZMod.natCast_eq_zero_iff]

lemma subsetRep [Fintype S] (v : S → ZMod 2) : ∃ T, sumCells T = v := by
  refine ⟨Finset.univ.filter (fun s => v s ≠ 0), ?_⟩
  funext i
  have binary : ∀ z : ZMod 2, (if z ≠ 0 then 1 else 0 : ZMod 2) = z := by decide
  simpa [sumCells, Finset.sum_apply, Pi.single_apply] using binary (v i)

lemma parityTest [Fintype S] {m : ℕ} (D : (S → ZMod 2) →ₗ[ZMod 2] (R → ZMod 2))
    (l : Fin m → R) :
    Detects (K := ZMod 2) D l ↔ ∀ T : Finset S, (∀ i, 2 ∣ hits D T (l i)) → ∀ r, 2 ∣ hits D T r := by
  constructor
  · intro h T ht r
    rw [← countParity]
    exact congrFun (h (sumCells T) (fun i => (countParity D T (l i)).mpr (ht i))) r
  · intro h v hv
    obtain ⟨T,rfl⟩ := subsetRep v
    funext r
    exact (countParity D T r).mpr (h T (fun i => (countParity D T (l i)).mp (hv i)) r)

end

lemma hexChain (k : ℕ) : (hexD (k+1)).range ≤ (hexD k).ker := by
  rcases k with _|k
  · simp [hexD]
  · simp [hexD]

lemma hexAcyclic : Acyclic (K := ZMod 2) (C := Hex) (m := sizes) hexD lo hi := by
  have hu (k : ℕ) (h : sizes k = 0) :
      Function.Injective (lo k) ∧ Function.Injective (hi k) ∧
      (∀ i j, hi k i ≠ lo (k+1) j) ∧ Oriented (K := ZMod 2) (hexD k) (lo k) (hi k) := by
    have empty (i : Fin (sizes k)) : False := by have hlt := i.isLt; omega
    exact ⟨fun i => (empty i).elim,fun i => (empty i).elim,fun i => (empty i).elim,
      fun i => (empty i).elim,⟨fun i => (empty i).elim⟩⟩
  intro k
  rcases k with _|_|k
  · exact hu 0 rfl
  · refine ⟨?_,?_,?_,?_,?_⟩
    · unfold Function.Injective
      decide
    · unfold Function.Injective
      decide
    · intro i j
      exact Fin.elim0 j
    · decide
    · have noEdge : ∀ i j, j ≠ i → hexD 1 (Pi.single (hi 1 i) 1) (lo 1 j) = 0 := by decide
      exact ⟨fun i => Acc.intro i (fun j e => (e.2 (noEdge i j e.1)).elim)⟩
  · exact hu (k+2) rfl

lemma blocked (k : ℕ) (v : Hex k) (s : Hex (k+1)) :
    hexD k (Pi.single s 1) v ≠ 0 → (∃ i, lo k i = v) ∨ ∃ i, hi k i = s := by
  rcases k with _|_|k
  · simp [hexD]
  · revert v s
    decide
  · simp [hexD]

lemma hexFails : ¬ Perfect (K := ZMod 2) (C := Hex) (m := sizes) hexD lo hi := by
  intro hp
  have h := (criterion hexChain hexAcyclic).mp hp 1
  let v : Fin 6 → ZMod 2 := ![0,1,1,1,0,0]
  have hl : ∀ i, hexD 1 v (lo 1 i) = 0 := by unfold v; decide
  have hn : hexD 1 v (1 : Fin 6) ≠ 0 := by unfold v; decide
  exact hn (congrFun (h v hl) _)

end OMA.S_mo_256001
end

open OMA.S_mo_256001 in
theorem OMA.solution : type_of% @OMA.S_mo_256001.main := by
  refine ⟨?_, ?_, hexChain, hexAcyclic, blocked, ?_, ?_, hexFails⟩
  · intro K inst C cf cd D hd m l u hm
    exact ⟨excess hd hm, criterion hd hm, fun hp _ _ _ hb => best hd hm hp hb⟩
  · intro C cf cd D hd m l u hm
    rw [criterion hd hm]
    exact forall_congr' (fun k => parityTest (D k) (l k))
  · rw [countCritical hexAcyclic]
    simp [Hex,sizes]
  · rw [countCritical hexAcyclic]
    simp [Hex,sizes]
