import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Dense triangle-good graphs of order 7

Credit: @kimihiro64. The dense values in Table 2 of Brandt, Brinkmann
and Harmuth (1998). The upper bound uses an obstruction one edge
above the proposed maximum and a connected spanning subgraph of that
size. For the lower bound, the witness has diameter at most two. A
minimum-degree peeling certificate embeds it in the complement of every
triangle-free host. All search data are checked by kernel reduction.

The upper-bound sources are linked at the relevant lemmas. The host
trees are our certificates from PR 293645, repeated here so the proof
is independent of its merge. The peeling checker is credited below.
-/

namespace DenseValue
open SimpleGraph Erdos1182

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.lean
-- Use the Ramsey characterization and the intermediate connected graph lemma.
lemma good_iff {n : ℕ} (hn : 2≤n) {G : SimpleGraph (Fin n)} (hc : G.Connected) :
    IsTriangleGood G ↔ ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S = 2*n-1 ↔ _
  constructor
  · intro h C ht
    have hne : S.Nonempty := by
      by_contra hs
      rw [Set.not_nonempty_iff_eq_empty.mp hs, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    exact (hmem C).resolve_left (by simpa only [← completeGraph_eq_top,
      ← not_cliqueFree_iff_top_isContained] using not_not_intro ht)
  · intro h
    have hm : 2*n-1 ∈ S := by
      intro C
      by_cases ht : C.CliqueFree 3
      · exact Or.inr (h C ht)
      · exact Or.inl (by simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨_,hm⟩
    intro m hmem
    by_contra! hlt
    obtain ⟨C, ht, hg⟩ := OMA.tree_ramsey_lower_witness n m hn hlt G hc
    exact (hmem C).elim ht hg

lemma intermediate {n q : ℕ} {G : SimpleGraph (Fin n)} (hc : G.Connected)
    (hq : n-1≤q) (hm : q≤G.edgeSet.ncard) :
    ∃ B : SimpleGraph (Fin n), B≤G ∧ B.Connected ∧ B.edgeSet.ncard=q := by
  classical
  obtain ⟨T, hTG, ht⟩ := hc.exists_isTree_le
  have tcard := ht.card_edgeFinset
  rw [Fintype.card_fin] at tcard
  have hcard (D : SimpleGraph (Fin n)) : D.edgeSet.ncard = D.edgeFinset.card :=
    Set.ncard_eq_toFinset_card' _
  obtain ⟨W, hTW, hWG, hw⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono hTG)
    (show T.edgeFinset.card≤q by omega) (by simpa only [hcard] using hm)
  let B := fromEdgeSet (W : Set (Sym2 (Fin n)))
  have wG : (W : Set (Sym2 (Fin n))) ⊆ G.edgeSet := fun e he => by
    have := hWG he
    simpa using this
  have eB : B.edgeSet = (W : Set (Sym2 (Fin n))) := by
    rw [show B.edgeSet = _ from edgeSet_fromEdgeSet (W : Set (Sym2 (Fin n)))]
    ext e
    exact ⟨And.left,fun he => ⟨he,G.not_isDiag_of_mem_edgeSet (wG he)⟩⟩
  have hTB : T ≤ B := by
    apply edgeSet_subset_edgeSet.mp
    rw [eB]
    intro e he
    exact hTW (by simpa using he)
  refine ⟨B, edgeSet_subset_edgeSet.mp (eB ▸ wG), ht.connected.mono hTB, ?_⟩
  simpa [eB] using hw


lemma threshold {n m q : ℕ} (hn : 2 ≤ n) (hq : n-1 ≤ q+1)
    (lo : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 →
      ∃ g : Fin n ↪ Fin (2*n-1), ∀ i j, i < j → m.testBit (i.val*n+j.val) = false →
        ¬ C.Adj (g i) (g j))
    (hi : ∀ B : SimpleGraph (Fin n), B.Connected → B.edgeSet.ncard = q+1 →
      ∃ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 ∧ ¬ B ⊑ Cᶜ)
    (facts :
      let G : SimpleGraph (Fin n) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*n+(max i j).val) = false
          symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
      (∀ i j : Fin n, i = j ∨ G.Adj i j ∨ ∃ v, G.Adj i v ∧ G.Adj v j) ∧ G.edgeFinset.card=q) :
    f n = q := by
  classical
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val*n+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  letI : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (_ ∧ _))
  -- Adapt the path and embedding arguments from the dense witness construction.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.lean
  obtain ⟨paths,card⟩ := facts
  have gc : G.Connected := by
    haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
    refine ⟨fun i j => ?_⟩
    rcases paths i j with h|h|⟨v,ha,hb⟩
    · subst j; exact Reachable.refl _
    · exact h.reachable
    · exact ha.reachable.trans hb.reachable
  have ge : G.edgeSet.ncard = q :=
    (Set.ncard_eq_toFinset_card' _ : G.edgeSet.ncard = G.edgeFinset.card).trans card
  apply le_antisymm
  · unfold f
    apply csSup_le'
    rintro z ⟨B,hcB,hed,good⟩
    by_contra! hz
    obtain ⟨T,hTB,hcT,hsize⟩ := intermediate hcB hq (by omega)
    obtain ⟨C,ht,hmiss⟩ := hi T hcT hsize
    exact hmiss (((good_iff hn hcB).mp good C ht).mono_left hTB)
  · unfold f
    apply le_csSup
    · refine ⟨n.choose 2, ?_⟩
      rintro z ⟨B,_,rfl,_⟩
      rw [Set.ncard_eq_toFinset_card']
      change B.edgeFinset.card ≤ n.choose 2
      simpa only [Fintype.card_fin] using B.card_edgeFinset_le_card_choose_two
    · refine ⟨G,gc,ge,(good_iff hn gc).mpr ?_⟩
      intro C ht
      obtain ⟨g,hg⟩ := lo C ht
      refine ⟨⟨⟨g,?_⟩,g.injective⟩⟩
      intro i j hij
      refine ⟨g.injective.ne hij.ne,?_⟩
      rcases lt_or_gt_of_ne hij.ne with h|h
      · exact hg i j h (by simpa [min_eq_left h.le,max_eq_right h.le] using hij.2)
      · exact fun t => hg j i h (by simpa [min_eq_right h.le,max_eq_left h.le] using hij.2) t.symm

end DenseValue

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.lean
namespace DenseOrder
open SimpleGraph Finset

theorem triangleFree {h : ℕ} (C : SimpleGraph (Fin h))
    (ht : ∀ i j l, C.Adj i j → C.Adj i l → ¬C.Adj j l) : C.CliqueFree 3 := by
  intro S hS
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht x y z hxy hxz hyz

theorem saturated {n h q : ℕ} (G : SimpleGraph (Fin n)) (B : SimpleGraph (Fin h))
    [DecidableRel B.Adj] (e : G.Copy B) (gsize : G.edgeSet.ncard = q)
    (bound : ∀ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card ≤ q) :
    ∃ S ∈ (univ : Finset (Fin h)).powersetCard n, (B.edgeFinset ∩ S.sym2).card = q ∧ Nonempty (G ≃g B.induce (S : Set (Fin h))) := by
  classical
  let f := e.toEmbedding
  let S := (univ : Finset (Fin n)).map f
  have hs : S ∈ (univ : Finset (Fin h)).powersetCard n := by simp [S]
  let fn (i : Fin n) : (S : Set (Fin h)) := ⟨f i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have fb : Function.Bijective fn := by
    constructor
    · intro i j eq
      exact f.injective (congrArg Subtype.val eq)
    · intro v
      obtain ⟨i,_,eq⟩ := mem_map.mp v.prop
      exact ⟨i,Subtype.ext eq⟩
  let σ := Equiv.ofBijective fn fb
  let T := B.induce (S : Set (Fin h))
  let D := T.comap σ
  let iso : D ≃g T := SimpleGraph.Iso.comap σ T
  have dcard : D.edgeFinset.card = (B.edgeFinset ∩ S.sym2).card := by
    calc
      _ = T.edgeFinset.card := iso.card_edgeFinset_eq
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset, B.card_filter_edgeFinset_toFinset_subset]
  have sub : G ≤ D := fun _ _ h => e.toHom.map_rel' h
  have gc : G.edgeFinset.card = q := by
    convert gsize using 1
    rw [Set.ncard_eq_toFinset_card G.edgeSet]
    congr 1
    ext v
    simp [SimpleGraph.edgeFinset]
  have eql : G = D := SimpleGraph.edgeFinset_inj.mp <| Finset.eq_of_subset_of_card_le
    (edgeFinset_mono sub) (by rw [gc,dcard]; exact bound S hs)
  refine ⟨S,hs,?_,?_⟩
  · exact le_antisymm (bound S hs) (gc ▸ ((Finset.card_le_card (edgeFinset_mono sub)).trans_eq dcard))
  · exact ⟨eql ▸ iso⟩

lemma sq_eq {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (B : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel B.Adj] (e : G ≃g B) :
    (∑ v, G.degree v ^ 2) = ∑ w, B.degree w ^ 2 := by
  calc
    _ = ∑ i, B.degree (e i)^2 := by simp
    _ = _ := e.toEquiv.sum_comp (fun i => B.degree i ^ 2)

lemma measures {h : ℕ} (B : SimpleGraph (Fin h)) [DecidableRel B.Adj] (S : Finset (Fin h)) :
    (∑ v ∈ S, (S.filter (B.Adj v)).card) = 2*(B.edgeFinset ∩ S.sym2).card ∧
    (∑ v ∈ S, (S.filter (B.Adj v)).card ^ 2) = ∑ v : S, (B.induce (S : Set (Fin h))).degree v ^ 2 := by
  let D := B.induce (S : Set (Fin h))
  have degree (v : S) : D.degree v = (S.filter (B.Adj v.val)).card := by
    let eqv : D.neighborSet v ≃ {x // x ∈ S.filter (B.Adj v.val)} :=
      { toFun := fun w => ⟨w.1.1,Finset.mem_filter.mpr ⟨w.1.2,w.2⟩⟩
        invFun := fun w => ⟨⟨w.1,(Finset.mem_filter.mp w.2).1⟩,(Finset.mem_filter.mp w.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (D.card_neighborSet_eq_degree v).symm.trans ((Fintype.card_congr eqv).trans (Fintype.card_coe _))
  constructor
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card := (Finset.sum_coe_sort S _).symm
      _ = ∑ v : S, D.degree v := Finset.sum_congr rfl (fun v _ => (degree v).symm)
      _ = 2*D.edgeFinset.card := D.sum_degrees_eq_twice_card_edges
      _ = _ := by rw [← B.filter_edgeFinset_toFinset_subset,B.card_filter_edgeFinset_toFinset_subset]
  · calc
      _ = ∑ v : S, (S.filter (B.Adj v.val)).card^2 := (Finset.sum_coe_sort S _).symm
      _ = _ := Finset.sum_congr rfl (fun v _ => congrArg (·^2) (degree v).symm)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma leftData :
  let leftHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674714610467219645711623535978988764196899492 : ℕ).testBit ((min i j).val*13+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel leftHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let B := leftHostᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card^2) = 172)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
lemma rightData :
  let rightHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45677501523083455278743916298545253931614405028 : ℕ).testBit ((min i j).val*13+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel rightHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let B := rightHostᶜ
  let bad (S : Finset (Fin 13)) :=
    let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
    !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card^2) ≤ 170)))
  ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem upperSeven (G : SimpleGraph (Fin 7)) (hg : G.edgeSet.ncard = 17) :
    ∃ C : SimpleGraph (Fin 13), C.CliqueFree 3 ∧ ¬ G ⊑ Cᶜ := by
  let leftHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45674714610467219645711623535978988764196899492 : ℕ).testBit ((min i j).val*13+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel leftHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  have leftBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := leftHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) = 172) := by
    let B := leftHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card^2) = 172)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := leftData
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T=true) :=
        Finset.mem_filter.mpr ⟨hs,by simpa using hy⟩
      simp [check] at hx
    have ⟨total,moment⟩ := measures B S
    simp only [bad,Bool.not_eq_false',decide_eq_true_eq,total,moment] at allowed
    rcases allowed with small|⟨tight,hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega,hval⟩
  let rightHost : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (45677501523083455278743916298545253931614405028 : ℕ).testBit ((min i j).val*13+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel rightHost.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  have rightBound : ∀ S ∈ (univ : Finset (Fin 13)).powersetCard 7,
      let B := rightHostᶜ
      let v := (B.edgeFinset ∩ S.sym2).card
      v < 17 ∨ (v = 17 ∧ (∑ v, (B.induce (S : Set (Fin 13))).degree v ^ 2) ≤ 170) := by
    let B := rightHostᶜ
    let bad (S : Finset (Fin 13)) :=
      let v := ∑ a ∈ S, (S.filter (B.Adj a)).card
      !(decide (v < 34 ∨ (v = 34 ∧ (∑ a ∈ S, (S.filter (B.Adj a)).card^2) ≤ 170)))
    have check : ((univ : Finset (Fin 13)).powersetCard 7).filter (fun S => bad S = true) = ∅ := rightData
    intro S hs
    have allowed : bad S = false := by
      by_contra! hy
      have hx : S ∈ ((univ : Finset (Fin 13)).powersetCard 7).filter (fun T => bad T=true) :=
        Finset.mem_filter.mpr ⟨hs,by simpa using hy⟩
      simp [check] at hx
    have ⟨total,moment⟩ := measures B S
    simp only [bad,Bool.not_eq_false',decide_eq_true_eq,total,moment] at allowed
    rcases allowed with small|⟨tight,hval⟩
    · left; change (B.edgeFinset ∩ S.sym2).card < 17; omega
    · right; exact ⟨by change (B.edgeFinset ∩ S.sym2).card = 17; omega,hval⟩
  classical
  by_cases hl : G ⊑ leftHostᶜ
  · refine ⟨rightHost,triangleFree rightHost (by decide),?_⟩
    rintro ⟨r⟩
    obtain ⟨l⟩ := hl
    obtain ⟨S,hs,sc,⟨iso⟩⟩ := saturated G leftHostᶜ l hg
      (fun s h => (leftBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    obtain ⟨T,ht,tc,⟨iso'⟩⟩ := saturated G rightHostᶜ r hg
      (fun s h => (rightBound s h).elim Nat.le_of_lt (fun z => z.1.le))
    have h₁ := ((leftBound S hs).resolve_left (by omega)).2
    have h₂ := ((rightBound T ht).resolve_left (by omega)).2
    have x := sq_eq _ _ iso
    have y := sq_eq _ _ iso'
    omega
  · exact ⟨leftHost,triangleFree leftHost (by decide),hl⟩

end DenseOrder


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f08b57778d4bdf6e156e66a48ba19c2bd46d57c/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H2.lean
-- The certificate checker is adapted from the order-seven/eight density proof.
-- The host search and its certificate data have been regenerated for these masks.
/-! Kernel-checked certificates: every triangle-free graph `C` on `N` vertices contains the
template `G` (given by a non-edge mask `pat`) in its complement.

Invariant `GoodP k R`: whenever `l` labels a `k`-element set `P` of `C` that occurs in a
minimum-degree peeling of `C` (`Peel`), and every edge of `C` between labelled vertices lies in
the relation `R`, the template embeds. Level `k` lists host graphs `h` with `GoodP k (hb h)`.
A level is proved from the next one by adding the vertex peeled last from the next set: its
neighbourhood `S` among the labelled vertices is covered by boxes `lo ⊆ S ⊆ hi`, read from a
bit stream. Leaves: an explicit embedding of `G` into the complement of the box graph; a
permutation sending the box graph into a host of the next level; or a degree contradiction (the
added vertex has minimum degree in the next set, so its degree is at most that of any labelled
vertex). Splits branch on a vertex the kernel recomputes. -/

namespace SparsePeel
open SimpleGraph Finset

/-- carrier of a kernel-decided fact: definitions are checked one after another -/
structure Holds (p : Prop) : Type where
  out : p

/-! ## Bits -/

def tb (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem tb_eq (m i : Nat) : tb m i = m.testBit i := by
  have h : tb m i = Nat.beq ((m >>> i) &&& 1) 1 := rfl
  rw [h, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> i) with e | e <;> rw [e] <;> rfl

theorem tb_or_shl (a v j : Nat) :
    tb (Nat.lor a (Nat.shiftLeft 1 v)) j = (tb a j || decide (v = j)) := by
  have h : Nat.lor a (Nat.shiftLeft 1 v) = a ||| 1 <<< v := rfl
  rw [h, tb_eq, tb_eq, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem tb_xor_shl (a v j : Nat) :
    tb (Nat.xor a (Nat.shiftLeft 1 v)) j = (bne (tb a j) (decide (v = j))) := by
  have h : Nat.xor a (Nat.shiftLeft 1 v) = a ^^^ 1 <<< v := rfl
  rw [h, tb_eq, tb_eq, Nat.testBit_xor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

/-- adjacency of a host: row `i` occupies bits `16 i .. 16 i + 15` -/
def hb (h i j : Nat) : Bool := tb h (Nat.add (Nat.mul 16 i) j)
/-- a 4-bit digit read at bit offset `s` -/
def digs (w s : Nat) : Nat := Nat.land (Nat.shiftRight w s) 15
def dig (w i : Nat) : Nat := digs w (Nat.mul 4 i)

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m+1, p => p m && allLt m p

theorem allLt_spec {p : Nat → Bool} : ∀ {m : Nat}, allLt m p = true → ∀ i, i < m → p i = true := by
  intro m
  induction m with
  | zero => intro _ i hi; omega
  | succ m ih =>
    intro h i hi
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1

def cntLt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m+1 => Nat.add (cntLt p m) (cond (p m) 1 0)

theorem cntLt_range (p : Nat → Bool) : ∀ m : Nat,
    ((range m).filter (fun j => p j = true)).card = cntLt p m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.range_add_one, filter_insert]
    have hn : m ∉ (range m).filter (fun j => p j = true) := by simp
    show _ = cntLt p m + cond (p m) 1 0
    cases hp : p m
    · simp only [Bool.false_eq_true, if_false, cond_false, ih]; rfl
    · rw [if_pos rfl, card_insert_of_notMem hn, ih]; rfl

theorem cntLt_card (p : Nat → Bool) (m : Nat) :
    (univ.filter (fun j : Fin m => p j.val = true)).card = cntLt p m := by
  rw [← Finset.card_map Fin.valEmbedding, ← cntLt_range]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.isLt, hj⟩
  · rintro ⟨hx, hp⟩; exact ⟨⟨x, hx⟩, hp, rfl⟩

/-! ## The template -/

def Found (n pat : Nat) {N : Nat} (C : SimpleGraph (Fin N)) : Prop :=
  ∃ g : Fin n ↪ Fin N, ∀ i j : Fin n, i < j → pat.testBit (i.val*n+j.val) = false →
    ¬ C.Adj (g i) (g j)

/-- the first `m` digits are `< k` and pairwise distinct -/
def injAcc (w k : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | i+1, acc => Nat.blt (dig w i) k && !(tb acc (dig w i)) &&
      injAcc w k i (Nat.lor acc (Nat.shiftLeft 1 (dig w i)))

theorem injAcc_spec {w k : Nat} : ∀ (m acc : Nat), injAcc w k m acc = true →
    (∀ i, i < m → dig w i < k ∧ tb acc (dig w i) = false) ∧
    (∀ i j, i < m → j < m → dig w i = dig w j → i = j) := by
  intro m
  induction m with
  | zero =>
    intro acc _
    exact ⟨fun i hi => absurd hi (by omega), fun i j hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro acc h
    simp only [injAcc, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨ia, ib⟩ := ih _ h3
    have key : ∀ i, i < m → dig w m ≠ dig w i ∧ tb acc (dig w i) = false := by
      intro i hi
      have t := (ia i hi).2
      rw [tb_or_shl] at t
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at t
      exact ⟨t.2, t.1⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
      · exact ⟨(ia i l).1, (key i l).2⟩
      · exact ⟨h1, h2⟩
    · intro i j hi hj e
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with li | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lj | rfl
      · exact ib i j li lj e
      · exact absurd e.symm (key i li).1
      · exact absurd e (key j lj).1
      · rfl

/-- injective digit map as an embedding -/
def digEmb {m k : Nat} (w : Nat) (h : injAcc w k m 0 = true) : Fin m ↪ Fin k :=
  ⟨fun i => ⟨dig w i.val, ((injAcc_spec _ _ h).1 i.val i.isLt).1⟩, fun a b e =>
    Fin.ext ((injAcc_spec _ _ h).2 _ _ a.isLt b.isLt (congrArg Fin.val e))⟩

def avoid (R : Nat → Nat → Bool) (w : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | x :: r => !(R (digs w x.1) (digs w x.2)) && avoid R w r

theorem avoid_spec {R : Nat → Nat → Bool} {w : Nat} : ∀ (L : List (Nat × Nat)),
    avoid R w L = true → ∀ x ∈ L, R (digs w x.1) (digs w x.2) = false := by
  intro L
  induction L with
  | nil => intro _ x hx; exact absurd hx (by simp)
  | cons y r ih =>
    intro h x hx
    simp only [avoid, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- template edges `i < j`, as pairs of digit offsets -/
def gEdgesAux (n pat : Nat) : Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, acc => acc
  | a+1, m, acc => gEdgesAux n pat a m (gRow n pat a m acc)
where gRow (n pat a : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | b+1, acc => gRow n pat a b
      (cond (Nat.blt a b && !(tb pat (Nat.add (Nat.mul a n) b)))
        ((Nat.mul 4 a, Nat.mul 4 b) :: acc) acc)

def gEdges (n pat : Nat) : List (Nat × Nat) := gEdgesAux n pat n n []

theorem gRow_mono {n pat a : Nat} : ∀ (m : Nat) (acc : List (Nat × Nat)) x,
    x ∈ acc → x ∈ gEdgesAux.gRow n pat a m acc := by
  intro m
  induction m with
  | zero => intro acc x hx; exact hx
  | succ m ih =>
    intro acc x hx
    apply ih
    cases (Nat.blt a m && !(tb pat (Nat.add (Nat.mul a n) m))) <;> simp [hx]

theorem gRow_mem {n pat a : Nat} : ∀ (m : Nat) (acc : List (Nat × Nat)) b, b < m → a < b →
    pat.testBit (a*n+b) = false → (Nat.mul 4 a, Nat.mul 4 b) ∈ gEdgesAux.gRow n pat a m acc := by
  intro m
  induction m with
  | zero => intro acc b hb; omega
  | succ m ih =>
    intro acc b hb hab hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with l | rfl
    · exact ih _ b l hab hp
    · show _ ∈ gEdgesAux.gRow n pat a b
        (cond (Nat.blt a b && !(tb pat (Nat.add (Nat.mul a n) b))) ((Nat.mul 4 a, Nat.mul 4 b) :: acc) acc)
      apply gRow_mono
      have t : tb pat (Nat.add (Nat.mul a n) b) = false := by rw [tb_eq]; exact hp
      have u : Nat.blt a b = true := Nat.blt_eq.mpr hab
      rw [t, u]; simp

theorem gAux_mono {n pat m : Nat} : ∀ (M : Nat) (acc : List (Nat × Nat)) x,
    x ∈ acc → x ∈ gEdgesAux n pat M m acc := by
  intro M
  induction M with
  | zero => intro acc x hx; exact hx
  | succ M ih => intro acc x hx; exact ih _ x (gRow_mono _ _ x hx)

theorem gAux_mem {n pat m : Nat} : ∀ (M : Nat) (acc : List (Nat × Nat)) a b, a < M → b < m →
    a < b → pat.testBit (a*n+b) = false → (Nat.mul 4 a, Nat.mul 4 b) ∈ gEdgesAux n pat M m acc := by
  intro M
  induction M with
  | zero => intro acc a b ha; omega
  | succ M ih =>
    intro acc a b ha hb hab hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with l | rfl
    · exact ih _ a b l hb hab hp
    · show _ ∈ gEdgesAux n pat a m (gEdgesAux.gRow n pat a m acc)
      exact gAux_mono _ _ _ (gRow_mem _ _ b hb hab hp)

def embOK (n k1 : Nat) (R : Nat → Nat → Bool) (w : Nat) (ge : List (Nat × Nat)) : Bool :=
  injAcc w k1 n 0 && avoid R w ge

theorem emb_found {n pat N k1 : Nat} {R : Nat → Nat → Bool} {w : Nat}
    (h : embOK n k1 R w (gEdges n pat) = true) (C : SimpleGraph (Fin N)) (l : Fin k1 ↪ Fin N)
    (hl : ∀ i j : Fin k1, C.Adj (l i) (l j) → R i.val j.val = true) : Found n pat C := by
  simp only [embOK, Bool.and_eq_true] at h
  obtain ⟨hinj, hed⟩ := h
  let d := digEmb (m := n) (k := k1) w hinj
  refine ⟨d.trans l, ?_⟩
  intro i j lt miss adj
  have r := hl (d i) (d j) adj
  have mem : (Nat.mul 4 i.val, Nat.mul 4 j.val) ∈ gEdges n pat :=
    gAux_mem _ _ _ _ i.isLt j.isLt lt miss
  have t := avoid_spec _ hed _ mem
  change R (dig w i.val) (dig w j.val) = true at r
  change R (dig w i.val) (dig w j.val) = false at t
  rw [t] at r; exact Bool.noConfusion r

/-! ## Minimum-degree peeling -/

open Classical in
/-- degree of `y` inside `P` -/
noncomputable def degP {N : Nat} (C : SimpleGraph (Fin N)) (P : Finset (Fin N)) (y : Fin N) : Nat :=
  (P.filter (fun z => C.Adj y z)).card

/-- `P` arises from the full vertex set by repeatedly deleting a vertex of minimum degree -/
inductive Peel {N : Nat} (C : SimpleGraph (Fin N)) : Finset (Fin N) → Prop
  | top : Peel C univ
  | step (P : Finset (Fin N)) (x : Fin N) : Peel C P → x ∈ P →
      (∀ y ∈ P, degP C P x ≤ degP C P y) → Peel C (P.erase x)

theorem exists_peel {N : Nat} (C : SimpleGraph (Fin N)) :
    ∀ m, m ≤ N → ∃ P : Finset (Fin N), P.card = N - m ∧ Peel C P := by
  intro m
  induction m with
  | zero => intro _; exact ⟨univ, by simp, Peel.top⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, hc, hp⟩ := ih (by omega)
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx, hmin⟩ := P.exists_min_image (degP C P) hne
    refine ⟨P.erase x, ?_, Peel.step P x hp hx hmin⟩
    rw [card_erase_of_mem hx]; omega

def GoodP (n pat N k : Nat) (R : Nat → Nat → Prop) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 → ∀ P : Finset (Fin N), Peel C P → P.card = k →
    ∀ l : Fin k ↪ Fin N, (∀ i, l i ∈ P) →
      (∀ i j : Fin k, C.Adj (l i) (l j) → R i.val j.val) → Found n pat C

open Classical in
/-- degree of label `i` inside the labelled set -/
noncomputable def degIn {N k : Nat} (C : SimpleGraph (Fin N)) (l : Fin k ↪ Fin N) (i : Fin k) : Nat :=
  (univ.filter (fun j => C.Adj (l i) (l j))).card

theorem image_eq {N k : Nat} {P : Finset (Fin N)} (l : Fin k ↪ Fin N) (mem : ∀ i, l i ∈ P)
    (card : P.card = k) : univ.map l = P := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, -, rfl⟩ := mem_map.mp hy
    exact mem i
  · rw [card_map, card_univ, Fintype.card_fin, card]

theorem degIn_eq {N k : Nat} (C : SimpleGraph (Fin N)) {P : Finset (Fin N)} (l : Fin k ↪ Fin N)
    (mem : ∀ i, l i ∈ P) (card : P.card = k) (i : Fin k) : degIn C l i = degP C P (l i) := by
  classical
  unfold degIn degP
  rw [← image_eq l mem card, filter_map, card_map]
  congr 1

/-- the graph on `k+1` labels after adding a vertex (label `k`) with neighbourhood `S` -/
def expS (k : Nat) (R : Nat → Nat → Prop) (S : Nat → Prop) (i j : Nat) : Prop :=
  if i = k then j ≠ k ∧ S j else if j = k then S i else R i j ∧ ¬ (S i ∧ S j)

def BoxGood (n pat N k h : Nat) (S : Nat → Prop) : Prop :=
  ∀ C : SimpleGraph (Fin N), C.CliqueFree 3 → ∀ P : Finset (Fin N), Peel C P → P.card = k+1 →
    ∀ l : Fin (k+1) ↪ Fin N, (∀ i, l i ∈ P) →
      (∀ i j : Fin (k+1), C.Adj (l i) (l j) → expS k (fun a b => hb h a b = true) S i.val j.val) →
      (∀ j : Fin (k+1), j.val < k → S j.val → C.Adj (l (Fin.last k)) (l j)) →
      (∀ i, degIn C l (Fin.last k) ≤ degIn C l i) → Found n pat C

theorem step {n pat N k h : Nat} (hk : k < N)
    (box : ∀ S : Nat → Prop, (∀ i, S i → i < k) → BoxGood n pat N k h S) :
    GoodP n pat N k (fun a b => hb h a b = true) := by
  classical
  intro C tri P hP hcard l mem hl
  cases hP with
  | top => rw [card_univ, Fintype.card_fin] at hcard; omega
  | step P' x hP' hx hmin =>
    have xnot : ∀ i, l i ≠ x := fun i e => by
      have := mem i; rw [e] at this; simp at this
    have card' : P'.card = k+1 := by
      have := card_pos.mpr ⟨x, hx⟩
      rw [card_erase_of_mem hx] at hcard; omega
    let l' : Fin (k+1) → Fin N := fun i => if hi : i.val < k then l ⟨i.val, hi⟩ else x
    have l'inj : Function.Injective l' := by
      intro a b e
      simp only [l'] at e
      by_cases ha : a.val < k <;> by_cases hb' : b.val < k
      · rw [dif_pos ha, dif_pos hb'] at e
        exact Fin.ext (by simpa using congrArg Fin.val (l.injective e))
      · rw [dif_pos ha, dif_neg hb'] at e; exact absurd e (xnot _)
      · rw [dif_neg ha, dif_pos hb'] at e; exact absurd e.symm (xnot _)
      · exact Fin.ext (by omega)
    let L : Fin (k+1) ↪ Fin N := ⟨l', l'inj⟩
    have Lmem : ∀ i, L i ∈ P' := by
      intro i
      change l' i ∈ P'
      simp only [l']
      split
      · exact mem_of_mem_erase (mem _)
      · exact hx
    have Llast : L (Fin.last k) = x := by
      change l' (Fin.last k) = x
      simp [l']
    let S : Nat → Prop := fun j => ∃ hj : j < k, C.Adj x (l ⟨j, hj⟩)
    apply box S (fun i hi => hi.1) C tri P' hP' card' L Lmem
    · intro i j adj
      change C.Adj (l' i) (l' j) at adj
      simp only [l'] at adj
      unfold expS
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · rw [dif_pos hi, dif_pos hj] at adj
        rw [if_neg (by omega), if_neg (by omega)]
        refine ⟨hl _ _ adj, ?_⟩
        rintro ⟨⟨_, si⟩, ⟨_, sj⟩⟩
        apply tri {x, l ⟨i.val, hi⟩, l ⟨j.val, hj⟩}
        rw [is3Clique_triple_iff]
        exact ⟨si, sj, adj⟩
      · rw [dif_pos hi, dif_neg hj] at adj
        have : j.val = k := by omega
        rw [if_neg (by omega), if_pos this]
        exact ⟨hi, adj.symm⟩
      · rw [dif_neg hi, dif_pos hj] at adj
        have : i.val = k := by omega
        rw [if_pos this]
        exact ⟨by omega, hj, adj⟩
      · rw [dif_neg hi, dif_neg hj] at adj
        exact absurd adj (C.loopless.irrefl x)
    · intro j hj sj
      rw [Llast]
      obtain ⟨_, a⟩ := sj
      change C.Adj x (l' j)
      simp only [l', dif_pos hj]
      exact a
    · intro i
      rw [degIn_eq C L Lmem card', degIn_eq C L Lmem card', Llast]
      exact hmin _ (Lmem i)

/-! ## Boxes -/

/-- box graph on `k+1` labels: edges inside `lo` removed, label `k` joined to `hi` -/
def xb (k h lo hi i j : Nat) : Bool :=
  cond (Nat.beq i k) (!(Nat.beq j k) && tb hi j)
    (cond (Nat.beq j k) (tb hi i) (hb h i j && !(tb lo i && tb lo j)))

def Fits (lo hi : Nat) (S : Nat → Prop) : Prop :=
  ∀ i, (tb lo i = true → S i) ∧ (S i → tb hi i = true)

theorem xb_sub {k h lo hi : Nat} {S : Nat → Prop} (fit : Fits lo hi S) (a b : Nat)
    (e : expS k (fun a b => hb h a b = true) S a b) : xb k h lo hi a b = true := by
  unfold expS at e
  unfold xb
  cases hak : Nat.beq a k
  · have ha : a ≠ k := Nat.ne_of_beq_eq_false hak
    rw [if_neg ha] at e
    cases hbk : Nat.beq b k
    · have hb' : b ≠ k := Nat.ne_of_beq_eq_false hbk
      rw [if_neg hb'] at e
      obtain ⟨r, ns⟩ := e
      simp only [cond_false, Bool.and_eq_true, Bool.not_eq_true', r, true_and]
      by_contra hc
      simp only [Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at hc
      exact ns ⟨(fit a).1 hc.1, (fit b).1 hc.2⟩
    · have hb' : b = k := Nat.eq_of_beq_eq_true hbk
      rw [if_pos hb'] at e
      simpa using (fit a).2 e
  · have ha : a = k := Nat.eq_of_beq_eq_true hak
    rw [if_pos ha] at e
    have hbk : Nat.beq b k = false := by
      cases hq : Nat.beq b k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hq) e.1
    simp only [cond_true, hbk, Bool.not_false, Bool.true_and]
    exact (fit b).2 e.2

/-! ## Into a host of the next level -/

def intoOK (k1 : Nat) (R : Nat → Nat → Bool) (M w : Nat) : Bool :=
  injAcc w k1 k1 0 && allLt k1 (fun a => allLt k1 (fun b => !(R a b) || hb M (dig w a) (dig w b)))

theorem into_found {n pat N k1 : Nat} {R : Nat → Nat → Bool} {M w : Nat}
    (h : intoOK k1 R M w = true) (good : GoodP n pat N k1 (fun a b => hb M a b = true))
    (C : SimpleGraph (Fin N)) (tri : C.CliqueFree 3) (P : Finset (Fin N)) (hP : Peel C P)
    (card : P.card = k1) (l : Fin k1 ↪ Fin N) (mem : ∀ i, l i ∈ P)
    (hl : ∀ i j : Fin k1, C.Adj (l i) (l j) → R i.val j.val = true) : Found n pat C := by
  simp only [intoOK, Bool.and_eq_true] at h
  obtain ⟨hinj, hed⟩ := h
  let d := digEmb (m := k1) (k := k1) w hinj
  let p : Fin k1 ≃ Fin k1 := Equiv.ofBijective d ⟨d.injective, Finite.surjective_of_injective d.injective⟩
  apply good C tri P hP card (p.symm.toEmbedding.trans l) (fun i => mem _)
  intro a b adj
  have r := hl (p.symm a) (p.symm b) adj
  have t := allLt_spec (allLt_spec hed (p.symm a).val (p.symm a).isLt) (p.symm b).val (p.symm b).isLt
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at t
  rcases t with t | t
  · rw [t] at r; exact Bool.noConfusion r
  · have ea : dig w (p.symm a).val = a.val := congrArg Fin.val (p.apply_symm_apply a)
    have eb : dig w (p.symm b).val = b.val := congrArg Fin.val (p.apply_symm_apply b)
    rw [ea, eb] at t; exact t

/-! ## The bit-stream checker -/

/-- split vertex: the label in `hi \ lo` with most host-neighbours in `hi` (plus one; 0 = none) -/
def pickAux (k h lo hi : Nat) : Nat → Nat → Nat → Nat
  | 0, best, _ => best
  | i+1, best, bc =>
    let c := cntLt (fun j => tb hi j && hb h i j) k
    let ok := tb hi i && !(tb lo i) && Nat.blt bc c
    pickAux k h lo hi i (cond ok (Nat.add i 1) best) (cond ok c bc)

def pickV (k h lo hi : Nat) : Nat := Nat.sub (pickAux k h lo hi k 0 0) 1

def runE (n k h : Nat) (ge : List (Nat × Nat)) (lo hi r : Nat) : Option Nat :=
  cond (embOK n (k+1) (xb k h lo hi) r ge) (some (Nat.shiftRight r (Nat.mul 4 n))) none

def runI (k h ib : Nat) (tg : List Nat) (lo hi r : Nat) : Option Nat :=
  match tg[Nat.land r (Nat.sub (Nat.pow 2 ib) 1)]? with
  | none => none
  | some M => cond (intoOK (k+1) (xb k h lo hi) M (Nat.shiftRight r ib))
      (some (Nat.shiftRight r (Nat.add ib (Nat.mul 4 (k+1))))) none

def runD (k h lo hi r : Nat) : Option Nat :=
  cond (Nat.blt (Nat.land r 15) k &&
      Nat.blt (cntLt (xb k h lo hi (Nat.land r 15)) (k+1))
        (cntLt (fun j => Nat.blt j k && tb lo j) (k+1)))
    (some (Nat.shiftRight r 4)) none

def run (n k h ib : Nat) (ge : List (Nat × Nat)) (tg : List Nat) :
    Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f+1, bs, lo, hi =>
    cond (Nat.beq (Nat.land bs 3) 0)
      (cond (tb hi (pickV k h lo hi))
        (match run n k h ib ge tg f (Nat.shiftRight bs 2) lo
            (Nat.xor hi (Nat.shiftLeft 1 (pickV k h lo hi))) with
          | none => none
          | some r2 => run n k h ib ge tg f r2 (Nat.lor lo (Nat.shiftLeft 1 (pickV k h lo hi))) hi)
        none)
      (cond (Nat.beq (Nat.land bs 3) 1) (runE n k h ge lo hi (Nat.shiftRight bs 2))
        (cond (Nat.beq (Nat.land bs 3) 2) (runI k h ib tg lo hi (Nat.shiftRight bs 2))
          (runD k h lo hi (Nat.shiftRight bs 2))))

theorem runD_sound {n pat N k h lo hi r r' : Nat} (hr : runD k h lo hi r = some r') (S : Nat → Prop)
    (fit : Fits lo hi S) : BoxGood n pat N k h S := by
  classical
  intro C tri P hP card l mem hl hS hdeg
  exfalso
  unfold runD at hr
  cases hc : (Nat.blt (Nat.land r 15) k &&
      Nat.blt (cntLt (xb k h lo hi (Nat.land r 15)) (k+1))
        (cntLt (fun j => Nat.blt j k && tb lo j) (k+1)))
  · rw [hc] at hr; simp at hr
  simp only [Bool.and_eq_true, Nat.blt_eq] at hc
  obtain ⟨hi', hlt⟩ := hc
  set i := Nat.land r 15
  let I : Fin (k+1) := ⟨i, by omega⟩
  have up : degIn C l I ≤ cntLt (xb k h lo hi i) (k+1) := by
    rw [← cntLt_card]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact xb_sub fit _ _ (hl I j hj)
  have down : cntLt (fun j => Nat.blt j k && tb lo j) (k+1) ≤ degIn C l (Fin.last k) := by
    rw [← cntLt_card]
    apply card_le_card
    intro j hj
    simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Nat.blt_eq] at hj ⊢
    exact hS j hj.1 ((fit j.val).1 hj.2)
  have := hdeg I
  omega

theorem run_sound {n pat N k h ib : Nat} {tg : List Nat}
    (good : ∀ M ∈ tg, GoodP n pat N (k+1) (fun a b => hb M a b = true)) :
    ∀ (f bs lo hi r : Nat), run n k h ib (gEdges n pat) tg f bs lo hi = some r →
      ∀ S : Nat → Prop, Fits lo hi S → BoxGood n pat N k h S := by
  intro f
  induction f with
  | zero => intro bs lo hi r hr; simp [run] at hr
  | succ f ih =>
    intro bs lo hi r hr S fit
    simp only [run] at hr
    cases t0 : Nat.beq (Nat.land bs 3) 0
    · rw [t0, cond_false] at hr
      cases t1 : Nat.beq (Nat.land bs 3) 1
      · rw [t1, cond_false] at hr
        cases t2 : Nat.beq (Nat.land bs 3) 2
        · rw [t2, cond_false] at hr
          exact runD_sound hr S fit
        · rw [t2, cond_true] at hr
          intro C tri P hP card l mem hl _ _
          unfold runI at hr
          split at hr
          · simp at hr
          · rename_i M hM
            cases hc : intoOK (k+1) (xb k h lo hi) M (Nat.shiftRight (Nat.shiftRight bs 2) ib)
            · rw [hc] at hr; simp at hr
            · exact into_found hc (good M (List.mem_of_getElem? hM)) C tri P hP card l mem
                (fun i j adj => xb_sub fit _ _ (hl i j adj))
      · rw [t1, cond_true] at hr
        intro C tri P hP card l mem hl _ _
        unfold runE at hr
        cases hc : embOK n (k+1) (xb k h lo hi) (Nat.shiftRight bs 2) (gEdges n pat)
        · rw [hc] at hr; simp at hr
        · exact emb_found hc C l (fun i j adj => xb_sub fit _ _ (hl i j adj))
    · rw [t0, cond_true] at hr
      set v := pickV k h lo hi
      cases hv : tb hi v
      · rw [hv, cond_false] at hr; simp at hr
      rw [hv, cond_true] at hr
      split at hr
      · simp at hr
      · rename_i r2 h1
        classical
        by_cases sv : S v
        · apply ih _ _ _ _ hr S
          intro i
          refine ⟨fun hlo => ?_, (fit i).2⟩
          rw [tb_or_shl] at hlo
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hlo
          rcases hlo with hlo | rfl
          · exact (fit i).1 hlo
          · exact sv
        · apply ih _ _ _ _ h1 S
          intro i
          refine ⟨(fit i).1, fun si => ?_⟩
          rw [tb_xor_shl, (fit i).2 si]
          have : v ≠ i := fun e => sv (e ▸ si)
          simp [this]

/-! ## Levels -/

def AllGood (n pat N k : Nat) (L : List Nat) : Prop :=
  ∀ M ∈ L, GoodP n pat N k (fun a b => hb M a b = true)

def lvl (n k ib : Nat) (ge : List (Nat × Nat)) (tg : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | h :: hs, b :: bs =>
    (run n k h ib ge tg (k+1) b 0 (Nat.sub (Nat.pow 2 k) 1)).isSome && lvl n k ib ge tg hs bs
  | _, _ => false

theorem lvl_sound {n pat N k ib : Nat} {tg : List Nat} {ge : List (Nat × Nat)} (hk : k < N)
    (hge : ge = gEdges n pat) (good : AllGood n pat N (k+1) tg) :
    ∀ (hs bs : List Nat), lvl n k ib ge tg hs bs = true → AllGood n pat N k hs := by
  subst hge
  intro hs
  induction hs with
  | nil => intro _ _ M hM; exact absurd hM (by simp)
  | cons h hs ih =>
    intro bs c
    cases bs with
    | nil => simp [lvl] at c
    | cons b bs =>
      simp only [lvl, Bool.and_eq_true] at c
      intro M hM
      rcases List.mem_cons.mp hM with rfl | hM
      · apply step hk
        intro S hS
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp c.1
        apply run_sound good _ _ _ _ r hr S
        intro i
        refine ⟨fun h0 => ?_, fun si => ?_⟩
        · rw [tb_eq] at h0; simp at h0
        · have e : Nat.sub (Nat.pow 2 k) 1 = 2^k - 1 := rfl
          rw [tb_eq, e, Nat.testBit_two_pow_sub_one]; simpa using hS i si
      · exact ih bs c.2 M hM

theorem allGood_nil (n pat N k : Nat) : AllGood n pat N k [] := fun M hM => absurd hM (by simp)

theorem allGood_append {n pat N k : Nat} {A B : List Nat} (a : AllGood n pat N k A)
    (b : AllGood n pat N k B) : AllGood n pat N k (A ++ B) := by
  intro M hM
  rcases List.mem_append.mp hM with h | h
  · exact a M h
  · exact b M h

theorem found_of {n pat N : Nat} (g0 : AllGood n pat N 0 [0]) (C : SimpleGraph (Fin N))
    (tri : C.CliqueFree 3) : Found n pat C := by
  obtain ⟨P, hc, hp⟩ := exists_peel C N le_rfl
  exact g0 0 (by simp) C tri P hp (by simpa using hc) (Function.Embedding.ofIsEmpty)
    (fun i => i.elim0) (fun i => i.elim0)

end SparsePeel

namespace DenseValue
open SimpleGraph DenseOrder

theorem value7
    (lo : ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 →
      ∃ g : Fin 7 ↪ Fin 13, ∀ i j, i < j → (8757838336 : ℕ).testBit (i.val*7+j.val) = false →
        ¬ C.Adj (g i) (g j)) :
    Erdos1182.f 7 = 16 := by
  exact threshold (m := 8757838336) (by decide) (by decide)
    lo (fun B _ he => upperSeven B he) (by decide +kernel)

end DenseValue

namespace SparsePeel

namespace Case7_0
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(0,20),(0,24),(4,12),(4,16),(4,20),(4,24),(8,16),(8,20),(8,24),(12,20),(16,24),(20,24)]
theorem geq : GE = gEdges 7 8757838336 := by decide +kernel
noncomputable def L0_0 : List Nat := [0x0]
noncomputable def L0 : List Nat := L0_0
noncomputable def L1_0 : List Nat := [0x0]
noncomputable def L1 : List Nat := L1_0
noncomputable def L2_0 : List Nat := [0x10002]
noncomputable def L2 : List Nat := L2_0
noncomputable def L3_0 : List Nat := [0x100010006]
noncomputable def L3 : List Nat := L3_0
noncomputable def L4_0 : List Nat := [0x6000900090006,0x100010001000e]
noncomputable def L4 : List Nat := L4_0
noncomputable def L5_0 : List Nat := [0x60006001900190006,0x30006000900180014,0x1000100010001001e]
noncomputable def L5 : List Nat := L5_0
noncomputable def L6_0 : List Nat := [0x1900260026001900190026,0x600060006003900390006,0x300060006001900380024,0x10001000100010001003e]
noncomputable def L6 : List Nat := L6_0
noncomputable def L7_0 : List Nat := [0x19001900660066001900190066,0x3001900260026001900580064,0x6000600060006007900790006,0x3000600060006003900780044,0x3000300060006001900780064,0x100010001000100010001007e]
noncomputable def L7 : List Nat := L7_0
noncomputable def L8_0 : List Nat := [0x660099009900660066009900990066,0x190019001900e600e60019001900e6,0x300190019006600660019009800e4,0x700190019006600660098009800e0,0x30003001900260026001900d800e4,0x4c00830019002600a2009100580064,0x6000600060006000600f900f90006,0x30006000600060006007900f80084,0x30003000600060006003900f800c4]
noncomputable def L8 : List Nat := L8_0
noncomputable def L9_0 : List Nat := [0x6600660199019900660066019901990066,0x300660099009900660066009901980164,0x700660099009900660066019801980160,0x1900190019001901e601e60019001901e6,0x300190019001900e600e60019011801e4]
noncomputable def L9_1 : List Nat := [0x700190019001900e600e60118011801e0,0x3000300190019006600660019019801e4,0x7000700190019006600660198019801e0,0x8c010300190019006601620111009800e4,0x2a000700190111006601440098019000e0,0x300030003001900260026001901d801e4]
noncomputable def L9 : List Nat := L9_0 ++ L9_1
noncomputable def L10_0 : List Nat := [0x199026602660199019902660266019901990266]
noncomputable def L10_1 : List Nat := [0x66006600660399039900660066039903990066,0x3006600660199019900660066019903980264,0xb006600660199019900660264019903900264,0x7006600660199019900660066039803980260]
noncomputable def L10_2 : List Nat := [0x3000300660099009900660066009903980364,0x7000700660099009900660066039803980360,0x10c020300660099009900660262029101980164,0x12c020300660099029100660242029101980164]
noncomputable def L10_3 : List Nat := [0xf000f00660099009900660360039003900360,0x2a000700660099029100660244019803900160,0x7000700190019001900e600e60318031803e0,0x168020700190211021100e602860118011801e0]
noncomputable def L10_4 : List Nat := [0x2a0007000700190211006602440198039001e0,0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0 ++ L10_1 ++ L10_2 ++ L10_3 ++ L10_4
noncomputable def L11_0 : List Nat := [0x1990199066606660199019906660666019901990666,0x30199026602660199019902660266019905980664,0xb0199026602660199019902660664019905900664,0xf0199026602660199019902660660059005900660]
noncomputable def L11_1 : List Nat := [0xb000b006600660199019900660664019907900664,0xf000f006600660199019900660660079007900660,0x294040b006604620199019904620264050903900264,0x30c0403040300660099009900660462049103980364,0x11c012c060300660099029104620642068101980164]
noncomputable def L11_2 : List Nat := [0x1d0012c060304260409029104260242029101980164]
noncomputable def L11 : List Nat := L11_0 ++ L11_1 ++ L11_2
noncomputable def L12_0 : List Nat := [0x66609990999066606660999099906660666099909990666,0xf000f0199026602660199019902660e600d900d900e60,0x4f0080f019902660a06090909090a060660059005900660]
noncomputable def L12 : List Nat := L12_0
noncomputable def L13 : List Nat := []
theorem g13 : AllGood 7 8757838336 13 13 L13 := allGood_nil _ _ _ _
noncomputable def B12_0 : List Nat := [0x279e7b38c047409e7b37c048427b34c0784b43c07840952b16a6496c5a9a26c1594249ac569a25c1694a52c16940a52b1696896c5a5926c15a4289ac565925c16a4952c16a428a6c559625c19a4652c19a4562c19a40ae76d58b066902b9db562c19a402b9db562c19a40807c43b42b9db562c19a40807c34b4837c04b42b9db562c19a40804c37b4834c07b4843c07b42b9db562c19a40704c38b4734c08b4743c08b4473c08b40,0x22519ead89764ab6789763ab523282dd089760ab52328edd0d02f21d0079864ab6779863ab51f282e1079860ab51f28ee10d02f1e102749863ab5d3282e1049860ab5d328ee10d32c1e10bebc4b3a78411ce82e1b740ac8411c28ee1b743ac84c43b078400beb8df8a794cb400946ce59251b096637cd32c1e1000946ce59251b096637cd32c1e100251b3964946c25968975ab59e616ad34cb0784002faed68b1a50562a1b955b286e50561a2b955b28ae50946f1a502faed70a9a50562a1b9597286e50561a2b959728ae50972c5a50562a19b558ac669c5b2a694158a86e5b651ac9415868ae5b652ac94c52b169400,0x1f6d74d916329d007d33dc32d0e1006d72d872d4a500dc292e1261a5b949469ae55794ca64007db5d93215e90192615e9645897a496e85a567485ca401d6251a9754986a4d2e81e176594ca4034ba078496e85a567985ca4003cb1c83204ed019d61269679458a55e51a2964c857a40082604ed201893b592615e9730b4c840649857a591625e9209813b5cead231000c6240ad310982b5d6251a9621b5c94070ab438586ad4a523981cb40758946a5d5261a9318902b58aad67100f2c8e6072d03cd2e832102c96e872511625f2902c9ae872511a25f2919160a9d62ab59c464985ac403cdee8321121b0e9d73ab48c415e61b2919e61729000]
def c12_0 : Holds (lvl 7 12 0 GE L13 L12_0 B12_0 = true) := ⟨by decide +kernel⟩
theorem g12_0 : AllGood 7 8757838336 13 12 L12_0 :=
  lvl_sound (by norm_num) geq g13 L12_0 B12_0 c12_0.out
theorem g12 : AllGood 7 8757838336 13 12 L12 := g12_0
noncomputable def B11_0 : List Nat := [0xae76d58ac66902b9db562b19a402b9db562b19a40ae76d58ac669002b9db562b19a40ae76d58ac66900ae76d58ac66901b5cba29b156405cba26b15940ba25b1694a52b169405cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a4002b9db562b19a40ae76d58ac66900ae76d58ac6690134cba29b156404cba26b15940ba25b1694a52b169404cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a400ae76d58ac66900f3cba29b156403cba26b15940ba25b1694a52b169403cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a40030c3a29b156400c3a26b159403a25b1694a52b169400c3926b15a403925b16a4952b16a403625b19a4652b19a4562b19a40562819a594a0669625819a68a6c5590254a05a9925816a689ac5650926815a6896c5a5294ac5a50294a05a5a258169649ac5690a2681596496c5a9254ac5a90a2981565896c669194ac669158ac6690002b9db562b19a40ae76d58ac66900ae76d58ac6690134cba29b156404cba26b15940ba25b1694a52b169404cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a400ae76d58ac66900f3cba29b156403cba26b15940ba25b1694a52b169403cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a40030c3a29b156400c3a26b159403a25b1694a52b169400c3926b15a403925b16a4952b16a403625b19a4652b19a4562b19a40562719a5949c669625719a68a6c55902549c5a9925716a689ac5650926715a6896c5a5294ac5a502949c5a5a257169649ac5690a2671596496c5a9254ac5a90a2971565896c669194ac669158ac669000ae76d58ac66900f3cba29b156403cba26b15940ba25b1694a52b169403cb926b15a40b925b16a4952b16a40b625b19a4652b19a4562b19a40030c3a29b156400c3a26b159403a25b1694a52b169400c3926b15a403925b16a4952b16a403625b19a4652b19a4562b19a40562419a59490669625419a68a6c5590254905a9925416a689ac5650926415a6896c5a5294ac5a50294905a5a254169649ac5690a2641596496c5a9254ac5a90a2941565896c669194ac669158ac66900030c3a29b156400c3a26b159403a25b1694a52b169400c3926b15a403925b16a4952b16a403625b19a4652b19a4562b19a40562319a5948c669625319a68a6c55902548c5a9925316a689ac5650926315a6896c5a5294ac5a502948c5a5a253169649ac5690a2631596496c5a9254ac5a90a2931565896c669194ac669158ac66900562019a59480669625019a68a6c5590254805a9925016a689ac5650926015a6896c5a5294ac5a50294805a5a250169649ac5690a2601596496c5a9254ac5a90a2901565896c669194ac669158ac66902ea61d950c840800,0x11ce42a174390a85cd242a1aeb0d02ae1d0084390a760d2429daeb0d02ade1020de4291aeb0d2e81e10aeb10ee81e12b473a0b844730ab8400ac38df40ab37840237d33eb4730ab840061ab5294237d33eb4730ab840061ab2594ad94ac6a50946ada50237d33eb4730ab840051ab2694ad58ac6a5096e85a50ad58ac6a514ae85a515886ea5562a1b945621ab9400,0x158a06a565281a9589606a51c946ae59009e71d58a06a565281a9646ac9590027ad028ee1d0ad0e82e1d0d02ae1d009e71d589c6a565271a9646ac9590027ad028ede10ad0e82de10d02ade1027adc28ed210adce82d210d2e81e10aebae54ac699010ee81e1470a3b8410eac1e1473a0b84b43a0784008df4cf0ed0e81e1002b625b1a9461ab52942b652b1a9461ab2594a26b159594ac6a50946ada502b562b1a9451ab2694a25b169558ac6a5096e85a50a52b169558ac6a514ae85a515886ea5562a1b945621ab9400,0x176d33cb1c3895216ab0743a000174cf2c70e2588696c11ce8000b1c946ae5909cb52a1b964004d32c7251ab9640133cb1c38915a2b64307a000f2c70e2456ac990c1e800b52a1b96400f0cd02ae1d08cf43a0b8740f43a0b874209718354a86e5910e82e1d0004d32c7251ab9640133cb1c3891a52b64037a000f2c70e24a96c5900de800b52a1b96400f0cd02ade107cf43a0b7840f43a0b784209817354a86e5910e82de1000f0cd2e81e104cf73a0b4840f73a0b484209814354a86e591ce82d21000d0ee81e110eac1e1b43a0784030c491580e69e2d811c28ee111ce82e100174cf0cd02ae1d004cf0cd02ade100f0cd2e81e103c3b43a0784004cf2c70e2688596c1d0e8003cb1c389a1b6520743a003d0e82e1d00f2c70eea61d950c842800f43a0b7840f73a0b484251a39651ce82e1002b61ab259462ab1594946ada506cb52a1b6940b52a1b694206718354a86da510e82e1d00b52a1b694206817354a86da510e82de10206814354a86da51ce82d210481590e69e2d91c28ee111ce82e1000ad46ac9a514aac5a525ba1694172d8a86d6502d8a86d650815c60d62a1b59443a0b87402d8a86d65081605cd62a1b59443a0b7840816050d62a1b59473a0b48412056379a48b6470a3b84473a0b8400a52b16954ae85a514aac5a5b52a1694071c4a50158e2add807129075638ab4604a40d5922addaea61d950c84180561a2b94562a1b9400]
def c11_0 : Holds (lvl 7 11 2 GE L12 L11_0 B11_0 = true) := ⟨by decide +kernel⟩
theorem g11_0 : AllGood 7 8757838336 13 11 L11_0 :=
  lvl_sound (by norm_num) geq g12 L11_0 B11_0 c11_0.out
noncomputable def B11_1 : List Nat := [0x3c33cf3cfac000eb237d33e9d026e1000030c30eb008df34ba078400e37d30e9d0e6e1001a09d669672859a4d2e81e100032cb2cfac000c30c3ac0237cd2e81e1000eb237d33e9d026e100237d30e9d0e6e100685729a59d60a6934ba0784009e89ac655249ac695a291b6542b26b91a5447390a849ae4695047093a849ae469521915e69867549a4d02ae1d0768549a4d02ade10d2e81e1000032cb2cfac000c30c3ac0237cd2e81e1000eb237d33e9d026e100237d30e9d0e6e100586729a55da0a6934ba0784009e896c6592496c699a291b5642b25b91a6447390a8496e4699047093a8496e469921519e69857649a4d02ae1d0758649a4d02ade10d2e81e10009e94ac659254ac699a2b195642b52b91a6447390a854ae4699047093a854ae469920919e69827649a4d02ae1d0728649a4d02ade10d2e81e10028a6c5599521ba64952b1a66ca86559047390a851c24ea11ab475683920609521ab64a5219b6400,0x2b9e37e92ce5e1003c38df34ba0784003c38df34ba07840033cf3cfa7409b84000c30c3a7439b8401f4cd02ae1d04cd02ade10d2e81e1000ae78df89754ba400b0c30cd2e81e1008df4cf9743ab84008df4cfa7439b8401f4de5162e904e2515ee9225d52e900070c30cd2e81e1008df4cf9743ab84008df4cfa7439b8401f4de5162e904e2515ee9225d52e9000c36db89754ba4011ce42a1473a0985b6de5162e906e2515ee9225d52e90011c24ea1470a3985b6de5162e906e2515ee9225d52e900864579a619d5269340ab8741da15269340ab78434ba0784000ae78df89764ba400b0c30cd2e81e1008df4cf9743ab84008df4cfa7439b8401f4de51a2e904e2519ee9225d92e900070c30cd2e81e1008df4cf9743ab84008df4cfa7439b8401f4de51a2e904e2519ee9225d92e9000c35d789764ba4011ce42a1473a098575de51a2e905e2519ee9225d92e90011c24ea1470a398575de51a2e905e2519ee9225d92e900854679a615d9269340ab8741d619269340ab78434ba078400278df4eb9743ab84008df4e7a7439b8401f4de51a2e904e2519ee9225d92e9003c32cb34ba078400b2eb48ba397402eb47ba39842b74ba39849743ba865d0eae1000b2e748b93a7402e747b93a842774b93a84974b3a869d0e6e100342a0784d0289e179468ba40d028a1d89467ba489764ba4003c31c734ba07840071eb48ba397401eb47ba39842b74ba39849743ba865d0eae100071e748b93a7401e747b93a842774b93a84974b3a869d0e6e100341a0784d0285e179468ba40d02861d89467ba489764ba4011ce42a147093a85049a40d69e2d811ce42a147093a85049a40d69e2d80473a09851c28e6141269035a78b604ab5687923016000,0x237d33dc2e90e1008df4cf47390b84003e30df0a718b340033c0ed29e100cc2d29e113430a7b84730a4b8400ae7619ba2540b7d32d1ce42e10034a90784d0269e1318506a524ca2dd1ca1526d00073c31dcc292e1008c71e349328b74008669d59219a4564f728549b4739a48b400439028744aa6d9500614da931850ba47285469429c62cd0c6142ad000ae7519ba2640b7d32d1ce42e10034a90784d0269e1318605a524ca2dd1ca1926d00073c31dcc292e1008c71e349328b74008669d95219a4654f728649b4739a48b400439028744aa6d5900618d6931860ba47286459429c62cd0c6182ad0027a19b256492ab1565466e89902df4cb47390b8401466ac990d2a41e13409a785061680ee5c999ca1926d02c6689590073c31dcc292e10051b9a2641c72d22c8e5d001e9060d04a7183520ace5d739a48b4014aa46d90709a4385c12a4e156047128a39b631860ab40519a2b64b2a9156400,0x6d72c79c0071e703e77342b89401b5cb9d894ee25004d39e368572b940278dcec922509dcd0ae2500071c79c03e737b8094403e734b809740f43b809749dcd0ae25004d32c76253b894000ea451d03a9b74400ea45d103a9b474263518950268edd2cea411d00030c39c02e726b8195402e725b819640b52b819649d894ee25005d33c37342b894004aa415912a9b65404aa419512a9b564372408954668ad92caa455900836427960d509e5724638950ea025d6253b89400f3cb9d894ee2500427638950ea025d3724b89407342a8950ee025d10ea025d7342b894020d909e583542795c918e2561502ab40824536960918d65427638958540aad018d5ca2553672894491c194e2a6e81c104ead000,0x1a05d669917506a572cfb254638400f4cb32754b84070314a958481669b275438400917506a477cb1c9518ee10032764585a542e850234d3ad4d9cae100704139a412e8e5d004ab897412ace5d43980b74012ace5db04a397400917506a645d81691cb52a81b64100a8e5db1592a6401ce481210cf6cd15cae101419c6692d4aa06d914d9cae1001c05dae6910228e5d308a4b741e6c52810245d41a9176059a586dd6690c9d9161b16059a40076b4a95c2d92a50369571ba4160b59a5a55c6e9091760ba401c6d2a5b17609a4b0714a9400]
def c11_1 : Holds (lvl 7 11 2 GE L12 L11_1 B11_1 = true) := ⟨by decide +kernel⟩
theorem g11_1 : AllGood 7 8757838336 13 11 L11_1 :=
  lvl_sound (by norm_num) geq g12 L11_1 B11_1 c11_1.out
noncomputable def B11_2 : List Nat := [0x12018e5d04a639741e98e5126318a544a4da9543608975d8d522d00004a639741e98e5140639875bb46089740a04da9549806b740012936a54564da8948063974fb2318a5412018e5d2a813b5401c1a9065406a7195018e61d46b08976d18225d00706a419501ac5e5218a63541e90e6d00502931a484ec169408936745649aad0158d09e1263457850e6019d53102ab419506ab404572368501ace5d09317ab4241a9c6d101ace5d09317ab4760149b4000]
def c11_2 : Holds (lvl 7 11 2 GE L12 L11_2 B11_2 = true) := ⟨by decide +kernel⟩
theorem g11_2 : AllGood 7 8757838336 13 11 L11_2 :=
  lvl_sound (by norm_num) geq g12 L11_2 B11_2 c11_2.out
theorem g11 : AllGood 7 8757838336 13 11 L11 := (allGood_append (allGood_append g11_0 g11_1) g11_2)
noncomputable def B10_0 : List Nat := [0x172c74cf0e8048dd5a124e0002c74cf0e8049ce5a114e00072cb0e804a1d94d24e001c70e80491e5a0d4e0279e7a1035687924280009e74cb1e841c98e2550e00b1e881184e255ce01e805a1c94d24e280651c9a0d4ea10856379242800273cb1e841c990e560e00b1e881185ce560e01e80961d84d24e280991e460d4ea107598362428000c30e841c992254ce0030e881185e254ce00e841259e094ce2881159e244cea1375984620280238e3a01938257462808e3a01973258462823a019782534628a31978524062a8054e1a51c8600009e74cb1e860098de550e00b1e8a0184d255ce01e818a1c54d24e282451c9a0d4ea17056389242800273cb1e8600990e55ce00b1e8a0185ce550e01e8149e184d24e282491d860d4ea170568392428000c30e8600991e54ce0030e8a0185d254ce00e8501a5e094ce28a0159d244cea17356849202801f7dfa06138257492807dfa0617325849281fa061782534928a36178524092a8144dda52086000273cb1e861c980e550e00b1e8a11840e55ce01e8159e084d24e282591c860d4ea178560392428000c30e861c981254ce0030e8a11841e54ce00e851da42094ce28a11581e44cea1785634920280134d3a06938157422804d3a06973158422813a069781534228a36978124052a8158dc6520860000c30e861c990254ce0030e8a1185c254ce00e851da60094ce28a1159c244cea14769835202800f3cfa06938217452803cfa0697321845280fa069782134528a36978514022a81a51d44e08600030c3a06938257412800c3a06973258412803a069782534128a36978524012a84d1a5e09406001056342978a08008df4cf0c4158d0a5e28200237d33c31056342978a0800237d33c31056342978a08004cf0e9c480da6114e00f0e981084e255ce00e981085ce560e2981085e254cea71903528462800f0e9a0084d255ce00e9a0085ce550e29a0085d254cea76103528492800e9a10840e55ce29a10841e54cea76903128452829a1085c254cea769035184228a7690352841284158d0a5e282000237d33c31056342978a08002cb0e9c482194d24e00b0e9c542098d24e00e9c542188d24e29810a5e054cea71908523462800b0e9d442098d24e00e9d442188d24e29900a5e054cea76108523492800e9d582048d24e2991ca42054cea7690812345282991ca60054cea769085134228a7690852341284158d0a5e2820001c70e90481da60d4e0070e90981c660d4e00e90641d8a0d4e2941099e244cea4193852706280070e92481c5a0d4e00e92441d8a0d4e2960099d244cea46138527092800e92581c4a0d4e29610981e44cea4693812705282961099c244cea469385170228a4693852701284158d0a5e282001b6dba50316849272806dba5071934628281ba504198362728a50719846232a941065e188c6006dba5401937628281ba540168392728a54019876232a950059e248c601ba547190362828a54719386202a91581c64e0860a54719836202a8da41d452086294d065e098061056342978a08000237d33c31056342978a08002cb0e9c4a0194d24e00b0e9c560098d24e00e9c560188d24e2981249e054cea71980253462800b0e9d4a0058d24e00e9d4a0184d24e2990245e094cea76180253492800e9d5a0084d24e2991e442094cea7698015342282991e460094cea769802134528a7698025341284158d0a5e2820001c70e9049c25a0d4e0070e9065c09a0d4e00e9099c2460d4e2941189e244cea4197352806280070e9245c09a0d4e00e9249c1860d4e2960189d244cea46173528092800e9259c0860d4e29611881e44cea4697312805282961189c244cea469735180228a4697352801284158d0a5e28200175d7a50361849272805d7a50761349282817a504918362728a50761849232a941085e1a4c6005d7a54061379282817a540618392728a54061879232a950085e258c6017a547610392828a54761389202a9158c065e0860a54761839202a8da50145e086294d185e0a4061056342978a080001c70e9c4a11a40d4e0070e9c5a10a40d4e00e9c5a12480d4e2981255e084cea4197852306280070e9d8a10640d4e00e9d8a12440d4e2990165e084cea46178523092800e9259e0840d4e2991d642084cea4697812305282a61d950c840ea469785130228a4697852301284158d0a5e282000b2cba50369841272802cba5076934128280ba507698312428a50769841232a9410a5e058c6002cba5406937128280ba540698312728a54069871232a950099e064c600ba547690312828a54769081232a951c982064c60a54769801232a89e1590064c6294d1a5e048061056342978a0800071c7a50326879142801c7a50826379142807a507298361428a53729846102a9410a5e184c6001c7a57026389142807a570268391428a57326849102a950099e244c6007a578260391428a57826349102a951c982244c60a98765432102a89e1590244c62a61d950c84061056342978a0800a98765432100800]
def c10_0 : Holds (lvl 7 10 4 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 7 8757838336 13 10 L10_0 :=
  lvl_sound (by norm_num) geq g11 L10_0 B10_0 c10_0.out
noncomputable def B10_1 : List Nat := [0x278df473a089409e37d1ce8225009e37d1ce82250237d3943a078407d3843a079413743a0894473a0894009e37d1ce82250237d3943a078407d3843a079413743a0894473a08940237d3943a078407d3843a079413743a0894473a0894047360895d0d8225734608964e2811d0210d81e5834607964de81210837604964d281e1250e81e10250d81e1934607860de81250937604860d281e5210e81e5093860475cd282251d0e822511ce82250009e37d1ce82250237d3943a078407d3843a079413743a0894473a08940237d3943a078407d3843a079413743a0894473a0894047350895d0d4225734508964e2811d0210d41e5834507964de81210837504964d281e1250e81e10250d41e1934507860de81250937504860d281e5210e81e5093850475cd282251d0e822511ce822500237d3943a078407d3843a079413743a0894473a0894047320895d0c8225734208964e2811d0210c81e5834207964de81210837204964d281e1250e81e10250c81e1934207860de81250937204860d281e5210e81e5093820475cd282251d0e822511ce82250047310895d0c4225734108964e2811d0210c41e5834107964de81210837104964d281e1250e81e10250c41e1934107860de81250937104860d281e5210e81e5093810475cd282251d0e822511ce8225000958d065e28200,0x270e37d0268de1008df4cf0d1cc26a100030c30c39c007d3809a347413709a3484409a3784008df4cf0d1cc26a100030c30c39c007d3809a347413709a3484409a37840279e7473a098409e79d1ce8261011cd8261743609860268d1d084360975c268d2110268de10008df4cf0d1cc26a100030c30c39c007d3809a347413709a3484409a37840279e7473a098409e79d1ce8261011cd4261743509860268d1d084350975c268d2110268de100279e7473a098409e79d1ce8261011cc8261743209860268d1d084320975c268d2110268de1009e79e79d1cc26a100279e10e825d09dd0e826111ce8261000958d065e2820a697852431282a3469785101800,0x237d33c3a4390784009e37d33d1ce42a100033cf3cf47093a84000c30c347390a8401f4cd026a1d04cd0269e10d2a41e10009e37d33d1ce42a100033cf3cf47093a84000c30c347390a8401f4cd026a1d04cd0269e10d2a41e100071c73c3a4390784001c78d0e42a1d0077d0e429e104dce429212747093a8447390a84000cf3d0268de10030d0e681e100e680c561d891a268e0541189da3409a87426a0c541d891a3409a78434a9078401b6db9a0315876246806db9a381504627681b4093a8744390a87406db9a831507624681b4093a7844390a7841b7093a4847390a4840384527916a591c24ea111ce42a100009e37d33d1ce42a100033cf3cf47093a84000c30c347390a8401f4cd026a1d04cd0269e10d2a41e100071c73c3a4390784001c78d0e42a1d0077d0e429e104dce429212747093a8447390a84000cf3d0268de10030d0e681e100ea51d4a0184da2a52149c184da3409a8742a61d490184da3409a78434a907840175d7a94752806136805d7a948527061368174093a8744390a87405d7a987524061368174093a7844390a784177093a4847390a4840384157926a591c24ea111ce42a1000071c73c3a4390784001c78d0e42a1d0077d0e429e104dce429212747093a8447390a84000cf3d0268de10030d0e681e100ea51d5a0084da2a52159c084da3409a8742a61d590084da3409a78434a9078400b2cba94756802136802cba9485670213680b4093a8744390a87402cba9876543210680b4093a7844390a7840b7093a4847390a484a9876543210591c24ea111ce42a10001c71c73409a8740071c73409a78401c734a90784279e90e41e1000d0641e1340917844a0158d269ce034091874481158e269ce0480d59e2690ea9876543210480270a697852431280a697851432286a1159c248ce02a4769835102800,0x30c30c39c008df4cf0d1cc26a10008df4cf0d1cc26a100030c3809a347403709a3484409a3784009e37d1ce82610237d33c347309a84007d3843a097413743a0984473a09840237d33c347309a84007d3843a097413743a0984473a098400c30e10e825d00dd0e826111ce8261011cd8261743609860268d1d084360975c268d2110268de10009e37d1ce82610237d33c347309a84007d3843a097413743a0984473a09840237d33c347309a84007d3843a097413743a0984473a098400c30e10e825d00dd0e826111ce8261011cd4261743509860268d1d084350975c268d2110268de100277d3843a097413743a0984473a098402cb2c33409a87400b2c33409a78402c334a907840343a907849d1cc26a10010248de17092348610e825d080923475d0e826111ce8261001c71c33409a8740071c33409a78401c334a907840343a907849d1cc26a10010244de17091348610e825d080913475d0e826111ce8261000958d065e2824169035287a284a6978253012800]
def c10_1 : Holds (lvl 7 10 4 GE L11 L10_1 B10_1 = true) := ⟨by decide +kernel⟩
theorem g10_1 : AllGood 7 8757838336 13 10 L10_1 :=
  lvl_sound (by norm_num) geq g11 L10_1 B10_1 c10_1.out
noncomputable def B10_2 : List Nat := [0x1b5cb8e7008e39c239c9e3a3908474001d34cb1e7000f3cb1e7009cdea025100f3cb1e7009cd2a025d09d0ea025d2384309a7494308a74000d74cf0e7000b2cb0e7009c9aa065500b2cb0e7009c96a065909d4aa06592385219a6495218a64019c9162567542895d8d522576453896a608dd95005e0057642895d4d922575463896a609cd59005e01c8d922572463896a6091d58c05e009a274568314804675389515d8e25427638942689d15a0c5201909d62564572896a618dc95005e054672896a615cc99005e2a6191c94c05e09a2745683148018c9d62563572896a618dd49005e053672896a615cd89005e2a61d950c841e09a2745683148009a425876134800,0x1f7df7d33d20d9ea50003d34cd2a025d00f3d0ea025d09e3a39084742794308a74000df4cf9e50c229d00030db4de114ea5004cf7cdea025100f4cd2a025d03d0ea025d2384309a7494308a7400030d74de118ea5004cf7cdea025100f4cd2a025d03d0ea025d2384309a7494308a74000cb2cb09a425876134800b2e337a9084402e334a908742343a908749e10c269d000b2e337a8094402e334a809742343a809748e50c229d002ce6191d4a805e0e6191c96805e48367a940e6091d5a805e78364a9478463a940000df4cf9e50c229d00030db4de114ea5004cf7cdea025100f4cd2a025d03d0ea025d2384309a7494308a7400030d74de118ea5004cf7cdea025100f4cd2a025d03d0ea025d2384309a7494308a74000c71c709a75648123480071e337a9084401e334a908742343a908749e10c269d00071e337a8094401e334a809742343a809748e50c229d001ce6191d48285e0e6191c94285e48367a940e6091d58285e78364a9478463a9400030c30c3a3908474004cf5784309a126580f5789304a12658578930a41265a40dc4a115a96000c30e50e821d0030e10e825d06db48357a941b78354a9478453a9401d8d5225764538945d2248c15a9a0467538945d0e4a015a9a05d0e48215a9a9037128456a58000c30e50e821d0030e10e825d05d748367a941778364a9478463a9401d4d9225754638945d20a4c15a9a0457638945d0ca6015a9a05d0ca4215a9a9037128456a58000958d065e28245a97826301284a69782530129269a1c94c05204126035987a3800,0x133c37c0e629d1007cb0cb6c0e629d100071c76cc2269d1008c862699504a62995007cb0cb5c0e629d100071c75cc2269d1008c862695904a6295900b1c71cb03987a44002d46268990c22491d5604217839a391c540c9aa25a001d46a249900e6051d5064218a9373808d51c6a259a01462a499a1892564a2981564009db5c72e8a6055900073cf2e3a18925640003981744f4c4a6299504c4a6295911c480d5aa25a615029a400030c31e3a2981564003089274434c862699504c8626959008c51d6a259a625318a400408a9374c22691d00e6291d0233cf2cfa1892564000c31c3a29815640030cf12986a5400cf12985a642351892a6452981a64009d02268dd071c49140e6a1d8e040893a74560147238a9391c4d4829a61a11c4c9429a61a89a7564012378008d02a24dd030c50940da61e8e043980a7450914726a833808dd45229a5a008dc55229a5a8a9647523017801022a4dda0893474a398047400,0x172df8cf28136a54002d75c862695900b2d462689901c7a28136540f26318a54a2631854008db5cb3d4d9ca2900073cf2cfa263185400408a9374c22691d0233cf2cfa26318540030c8d9d6a100d4d9caa1116244e9c0996536728a400908a347502268dd1022a4dda0893474001db4cb3ea61d950c8426001b0c30cf28136a54001c0e629d114d909e13c5526009ce99a00e629d100075c71c0e61e91001c71d4d90aa10071c98c6a1501e8a04d9500e6051d536428a4000cb568397a0421680c22551d52071348a696985008e5e16a200c22491d52071a483696824990c561ea204a158062379382a561189cc5a146249a900130c30cf28136a54001d32c7536728a400c2255d13089274528560188de4e518926a4001c0e6291d071c0e6291d01c0e6129d098e861553672a84014d9c9213c94061e8d259a00e6291d05689a0743126985248c1e16a22a61d950c84220a95846273168000d02a24dd230c690d641c9a1a0a41d450e9a1a4a158062379380030cf26a31854043980a740cf21895a6410e6029d0f51892a64263a185546249a9053672a840070364198a5272840893a74560147238a9391c4c9429a61a0a398047400]
def c10_2 : Holds (lvl 7 10 4 GE L11 L10_2 B10_2 = true) := ⟨by decide +kernel⟩
theorem g10_2 : AllGood 7 8757838336 13 10 L10_2 :=
  lvl_sound (by norm_num) geq g11 L10_2 B10_2 c10_2.out
noncomputable def B10_3 : List Nat := [0x172c71c30e1584a68d1c1a0002c71c30e15864a8d1c1a000b1cf0d0494c1a9e2560003c32c70e15a4689c0d1a215a68490c1da4125306a7895800032c73cf4126035987a38000c30c34126035a87938007412056379a83841209537a6839048d582269d60007db3cb1c3856129a34706800173cb1c3856192a347068001cb2cb390147a5682980071c7390147a58629809e06940d891e5a20a551da80c5a4125306a7895800133cb1c385691a2703468003cb1c38569a124307680072cb31a025976849801c731a02597864982781a50362479688295476a031690494c1a9e2560000c39e754a796802133800f3cf39071a465289803cf31a2095674898273685472190a9836872549a109a06940d891e5a00030c339071a485269800c331a2095874698273685472a9019836872540a199a0a551da80c5a0046a795802133a068d5810a5da20a5d590284da412356089a7580007db3cb1c3856129a34706800173cb1c3856192a347068001cb2cb309147a5682980071c7309147a58629808e28540d891e5a224951da80c5a4125306a7895800133cb1c385691a2703468003cb1c38569a124307680072cb3a1025976849801c73a10259786498238a150362479688925476a031690494c1a9e2560000c38e35a4769802133800f3cf30941a765289803cf3a15092674898233862475190a9838642579a109a28540d891e5a00030c330941a785269800c33a15092874698233862475a9019838642570a199a24951da80c5a004a9765802133a284d581ca51a2249d590284da412356089a75800133c37df469521a803738002c76db46925a108733801b6db352168a97409807db35261a84907981b37469085a12983749680a5219a1584a68d1c1a0002c75d74691a520873380175d7352186a97409807d73526a187904981737460982a15983749860a5219a15864a8d1c1a0007512096348a73851209634a783900c61c9669960569421a80373a0c051e94a59a21d080e56859a403187259a658003c34d3469a2158037380134db352a68197409804d335281a64907981337489065a12983740689a5219a15a4689c0d1a00134d7352a86197409804d33528a167904981337480962a15983740869a5219a15a68490c1da00569a21780343a0c291c54a59a21d240c96859a403187259a6580035126039487a385126039a8743900dc4a255a96056914a208733a1d0ca4055a9a20c1c6925589a4037128956a5805691a7208433a1d0e48055a9a20c1e8525589a4037128956a5811e24c2944996000,0x12018e5d439508750208e5d40819374f0c48d8169045a97826301294608da904a6973218052886541a918a065690007806394572c73c3123605a4001e018e5145763984b1d16a5e098c04a0439a087401e018e5142760895ce542113719084529a5cc86014a206719a400480a397403908a3474839a0475022a4dd0943a08750e6821d0840a39750228e5d12028e5d00,0xb1df6c96a459d001cb2cb2e594629d00071c71e594a29d007db25a91674008df6d72e194a69d001f6d72e594a29d007db78635a940071d34de18d6a5005628197558a461d4d368537a941378536a9478635a9400561829755864a1d4d368537a941378536a9478635a9401d14da257463589494669d9064735894946699d096a459d0008df6d72e194a69d001f6d72e594a29d007db78645a940071cf3de1916a5005628197558a461d3cf68547a940f78546a9478645a9400561829755864a1d3cf68547a940f78546a9478645a9401cd51a257364589494669d9063745894946699d096a459d000b1c30c96a459d000c35d5ea4a190035d5aa4a1d05d96a4a1d2786529a74000c35d5ea0a590035d5aa0a5d05d96a0a5d2396528a7400942459d25190675a151ea5025190765e151aa51e1916a500562819755860a5d503784219a658158a065d5618297540de108669960158a461d5619287540de10866996029a478563014800,0x278db5cb1c944de990003db5cb56281a7401b5cb58237a64a5823764000cb1c362195a7401f6d72d8a255e929608dd9000b1dfa196072402c71c6581e89286581c9021508dd9537a468645181c958237a6402e46981c914dd29a121688dd90008cb1c71c96a059d00030c32d86a549d00261859749461a5d269518745a54a1d25137a64000f6d72d58a069d003cf2d5e8ca1900966059d251896755ce8a1956281a74006d720549a16783498dd162900966059d25189675408e2459d29e00032c70d886569d000c30c325137a64005a541c915960725862549d26951a74007c5a541c9159607255ce8a19628957a400942059d2518067481526859e0d20169507258dd16a1002c7250478139a64881d0669014c6099d532816749411e04e699205281376481d06a501862549d61598275480d1c6a619e05a9847623016800]
def c10_3 : Holds (lvl 7 10 4 GE L11 L10_3 B10_3 = true) := ⟨by decide +kernel⟩
theorem g10_3 : AllGood 7 8757838336 13 10 L10_3 :=
  lvl_sound (by norm_num) geq g11 L10_3 B10_3 c10_3.out
noncomputable def B10_4 : List Nat := [0x131c71d34e9d916610004d32cb2d58dc629000b2cb2cb859176a4007463958609c192572806495d164da1563718a40001d31c74da09d66900071c71c7857236a4007459368558e45e156391875d929661682759a4001b5d75cf563718a40470639858a06569007459368577364598448d816901d164da1a195062400470639852018e5d736459857a5463784011c18e6148063975ba7463984a645978401cd9166167145985a05165d9e0dc1529019c9166168245975d518e61837145a407546398441508e90067245985a09165d3e1181e691201ce690158e45e156391875d1a8e61480739a4864279a40739546848d1c261a856608190669000,0x35c5cb1c71d4518ca90005d33cb1d4c9c529001747063894dc1926126071895518c9e90004cb0c30d0160ca9000b563817951c18e25a460582401356381794dc6165926071895160c9e900563817951c18e25a6495874003c70c30cc165069000756492784dc19261a360591400f564927851ca561916072984d6505e90056492784dc19261a638597400347295864dc61659a381490402649587458e165da8172964047295864dc61659a83649740b1da05ca6901327054658e05e902417053619249e91e0d92690241705359ca56291d8e16691d925629000]
def c10_4 : Holds (lvl 7 10 4 GE L11 L10_4 B10_4 = true) := ⟨by decide +kernel⟩
theorem g10_4 : AllGood 7 8757838336 13 10 L10_4 :=
  lvl_sound (by norm_num) geq g11 L10_4 B10_4 c10_4.out
theorem g10 : AllGood 7 8757838336 13 10 L10 := (allGood_append (allGood_append (allGood_append (allGood_append g10_0 g10_1) g10_2) g10_3) g10_4)
noncomputable def B9_0 : List Nat := [0x237d33c3034129756818008df4cf0c0d04a5d5a060008df4cf0c0d04a5d5a06001f4cf0c25d5a0c8512004cf0c1255a0c85d200f0c11d5a4c861200c11d5a2484d2011d5a0c86520341297568180008df4cf0c0d04a5d5a06001f4cf0c25d48e18512004cf0c12548e185d200f0c11d4a6184d200c11d48e58612011d48e18652034129756818001f4cf0c25d860c9512004cf0c125860c95d200f0c11d864c961200c11d862494d2011d860c9652034129756818006db6e40c55e0990e01b6e42054dc990e06e42055cc990e24e0551c980e90716842532801b6e5c054e0990e06e5c0560c990e25cc5520980e94016872532806e5e0540c990e25e054d0980e94715086232825e0550c980e9471580623289471683250280d04a5d5a0600008df4cf0c0d04a5d5a06001f4cf0c25c960d8512004cf0c124960d85d200f0c11c964d861200c11c962584d2011c960d8652034129756818001f4cf0c25c58e09512004cf0c12458e095d200f0c11c5a6094d200c11c58e49612011c58e09652034129756818005d75e40c85e1590e0175e42084dd590e05e42085cd590e24e0851d580e9075184263280175e5c084e1590e05e5c0860d590e25cc8521580e94051872632805e5e0840d590e25e084d1580e94721086532825e0850d580e9472180653289475183260280d04a5d5a060001f4cf0c25c4a0d9512004cf0c1244a0d95d200f0c11c4a4d961200c11c4a2594d2261d950c8412034129756818002cb2e40c95e0590e00b2e42094dc590e02e42095cc590e24e0951c580e90756841232800b2e5c094e0590e02e5c0960c590e25cc9520580e94056871232802e5e0940c590e25e094d0580e94725081632825e0950c580e9472580163289475683120280d04a5d5a060001c71e40c95e1850e0071e42094dd850e01e42095cd850e24e0951d840e9075684213280071e5c094e1850e01e5c0960d850e25cc9521840e94056872132801e5e0940d850e25e094d1840e947250861328261d950c840e94725806132898765432102a61d950c840600261d950c840200,0x133c37df138745209688007c32cb1387052496880078c0e31b13482705698813482075698a24055d188de0007c32cb1380452796880078c0e31713428705698813428075698a24185d148de00078c0e30b13452708698813452078698a24195d048de008e38e244dd59009a023092485673138392875640128006d72c78e300071c71e3003cb1308574269880b1305874269881305274869882492159cc4e00238e38e3392875640128008e38e389637154026801313274850968813240857968a2541059cc9e013204857968a259c0550c9e2251941c48de09248567313800238e38e3392875640128008e38e389637514026800f13274580968813270584968a2541185cc9e098765432108a255c1850c9e261d950c841e092485673138008e38e30127856349080238e25c58d1481a08e25d84d1481a261d950c841a987654321058004c9e158124209825476133839756842102800,0x133df0c30e0840d95d2660007cb2cb0c0e1451d8a6a00071c70e0c0551d8a6a000c30e0840d59d25e003025836147978026831547978c5a4149d2220007cb2cb0c0e0551d8a6a00071c70e0c1451d8a6a000c30e0c0851d965e003025386174978025381674978c582549d22200071c712803657499802cb0e24195d048de00b385746290178385742690178e19d14a4062001c70e245d194c09e007284657319078284653719078e19d148246200049e158d242412035678938492785603138006d72c70d0480d59e24e000f2c70c0860d951e5e002c70c084e195d25e007382746590178283657419079249e1580c4e00030c30c049e158d242000c30e251941c48de0030e255d058c09e00cc4a4195d2220c482595d222412035678938000c30e01084dd5a660130c0d1461d8a6a00e0d0541d8a6a20940c59d25e3129065748880130c0d0561d8a6a00e0d1441d8a6a2094c059d25e3120965748880125038674998e15d18a40620e09d194246249278560313800030c30c049e158d242000c30e25195c048de0030e255d184c09e00cc4a4159d2220c482559d222412035678938000c30e01085cd966600f0c0d145e18a6a00e0d055c18a6a20940d85d25e31290567488800f0c0d055e18a6a00e61d950c842a2094c185d25e3120956748880987654321098e09d15a40620e09d1582462492785603138000c38e301278563490802309825476133809825471633a01c48d1965a00303821475693803815472693a25d58d0481a030712846594800,0x237db5629178408df6d58a45e1008df6d58a45e101b5cb8279156405cb826915740b825916748529167405cb726915840b72591684752916840b625917846529178456291784008df6d58a45e101b5cb8279156405cb826915740b825916748529167405cb726915840b72591684752916840b62591784652917845629178401b5cb8279156405cb826915740b825916748529167405cb726915840b72591684752916840b62591784652917845629178401347825906180,0x1f6d72c756218974001df6d462499d008df6d58a461d0078e356291874056241875949061d718925641d4906196189257451892674008df6d58a461d0078e356291874056231875948c61d718925641d48c61961892574518926740238e38e356218974008e375291864236529187456291874013478259061941e0c4925920a5e0d59004a00]
def c9_0 : Holds (lvl 7 9 4 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 7 8757838336 13 9 L9_0 :=
  lvl_sound (by norm_num) geq g10 L9_0 B9_0 c9_0.out
noncomputable def B9_1 : List Nat := [0x237db5cb56281974002c77db25981674000c30cb1e54a059d001f6d71d5860a5d158a065d000b1c71c94625d901c946259d0966059d004cb1e2449c1194f200b1e245c81194f201d460a5d914a065d900b1e25c841194f201d460a59d14a0659d01d860a55d18a0655d049d590224ee56182974562819740000c30cb1e54a059d001f6d71d5860a5d158a065d000b1c71c94625d901c946259d0966059d003cb1e6159d0c483200b1e615d90c483201d460a5d914a065d900b1e61d950c843201d460a59d14a0659d01d860a55d18a0655d049d581224ee561829745628197400030c30c94625d9000c30c946259d0030c966059d08e3952816740025081674946019d567891243068094601d956839124706856894123706a61d950c842e008d41e0c492592141e0c8651925073412986680a611d58c04e00,0x76d72cb8c001e31b5cb8e1485e590001e31b5cb8e1485e59001f7df7df75218964007df7df8521796401f7d5c91a6107d9c9166119d50a610001c71c78c01b5cb1896734520b80237df7d9d4ca610064235785914c9e10657283194c81518c9e10652783194c80652183794c86259cd1482e00237df7d9d50a6100632457858d509e10657238194c814d909e10652738194c80652138794c86259cd1482e007c9260d59c04a0a5e0d59004a2893465701580624d195c09a00,0x72cb2cb2ce251d58409a0001c71c71ce251d58049a001b5d75d6259cd0482e006d7356891274068000c30cb1d0a5e158c04e00030cb1d249e1580c4e006d74dd9484e025321c8594260d325896734120b800071d34cd1e2441949a002cb2cd961c86503600b2cd5a1c86503604ce1d965084360e1d5a5084367652138094c8001c71cd961c8524360071cd5a1c85243604ce1d965048360e1d5a5048367216509834c80051e24c1949a674380952188052386174988d5a2449d01a0000c30cb1d0a5e158c04e00030cb1d249e1580c4e006d73dd94860c25321c8596420d325896734120b800071cf3cd1e2405949a002cb2cd961c4a503600b2cd5a1c4a503603ce1d952484360e1d592484367652183094c8001c71cd961c4924360071cd5a1c49243603ce1d95244836261d950c84367216590834c80051e240d949a674389025188052381647988d5a2449d01a00030c30c049e158d242000c30e0480d59d25e0030e00c851d965e08e3429785630138000c30e0840d59d25e0030e0c0851d965e07df492785603138000d049e15a4247829035613847895032613959e2448d02e001c624d195c09a06251d580c9a8210365749982363874520918863874529018a0840d95d26601f03852746198803852741698a0840d95d266038956471206800,0x236d71c792871564001c71c71e45e095900076d73458912670698540a250000c30c71e4a1c559000b6d7357891046269894c5e5000b1c75179826402cb1c85e259501c85e25590d5e2441189a62531794001c71d9c8e005526201c150e1a5c86225921c40d4b6528719640071648790352d86543809721884a1e59500723861549884a1e5590d1624499c1a615028940007cf3cb1e45e095900030c70e4a1c559006d71d45e0a5914a1c65900233cb1c85e259500b1c85e255908c08d2055e58e91782564001c85e0d592178365558e1c4124b60094de041258e25073194868825034197868958084d25e32001f0c30c4a1e5950030c4a1e55900c0c91c56618e1f92871564002c4a1c159128706554da1c4a5036008d51c5a600e20573168498820534168798941884e1e532008df6034715892a808e51d5a004e4135207869880a4de184114e43152096878848965701237800,0x1b5cb1c70c48d81650004cf1c70c4c9c16500172c74297856301380791723654002c30c30c4160ca5000b1c3918506240749573618023886141a5000f0c30d21485a4c1de006c70d1608d9c425e00c4091618de7a1b13270594002c70e61d950c843a0035682374109785c981c62500b58621793047958e05e5092718564000c30c30d0840d5a1e4e00030c30d048dd64218e001c320974163858829073154868841508e5000f8cf8d0a5e158c04e005e342865371907803502381647978410539728689c0c55209a7602053816479894d905e500037c37d255cd86008e002c3401529638788250341987688819062501f583702149678402153896779cc049255a36006cf568742390178035867921403784835170629a803473820156978470329185689e0d45018a7605268419370791c18e2504073896251899c916251ce159244836000,0x133cf8c02e3237d5a509e1003cb1e30237db4d9d4ca6100237db3d9d50a61007db463598741b4635978446953784002cb0e30237db5d9d08e6100237db2d9d50a61007db562498741b56249784569427840194c91e165423784d9d4624812e0645327858d509e13675189204b80d9d644a102e00]
def c9_1 : Holds (lvl 7 9 4 GE L10 L9_1 B9_1 = true) := ⟨by decide +kernel⟩
theorem g9_1 : AllGood 7 8757838336 13 9 L9_1 :=
  lvl_sound (by norm_num) geq g10 L9_1 B9_1 c9_1.out
theorem g9 : AllGood 7 8757838336 13 9 L9 := (allGood_append g9_0 g9_1)
noncomputable def B8_0 : List Nat := [0x133c37df08567321428007cb2c3085237614280071c30861732542806db058462731281b058726431280584127362a00491d58c60007cb2c3082573614280071c30816372542805d70578624312817057826431280578124362a01851d48c600071c30812736542802cb057461832280b057416832280574218362a01891c54c6001c70574623812807057326481280673124852a01891d44c600051c960d82006d72c70147258360800f2c70184567322802c701785643228070174658322802735648128051c960d8200030c30187624352800c301786243528030174528362801736248528051c960d82004d30456832172813045287613280461832572a140c59d086013042583617280416872532a15c058d08600412836572a11881c54c6211881d44c60147258360800030c30184267352800c301782643528030174258362801742638528051c960d82003cf045678213280f045238617280461782532a141184dc8600f042578613280416382572a14c1851c8600412786532a1095c058c621095c184c601472583608000c30456732182803045237618280461732582a0c551c9806003042573618280416372582a0d851c940608765432102a0d951c480621d950c840601472583608021d950c840200,0x1f6d72c712560378438007db5cb1c49580de10e0007db5cb1c49580de10e00132c78126047535802c78172046535807817604253588275046135a059c1148d2002c78612047535807861704253588625047135a145c1188d2007867104253588672045135a158411c8d208675042135a159c1048d22159c1084d2125603784380007db5cb1c49580de10e000f2c78126307545802c78172306545807817630254588275306145a059d0148d2002c78612307545807861730254588625307145a145d0188d2007867130254588672305145a158501c8d208675302145a159d0048d22159d0084d21256037843800030c38126347505800c38172346505803817634250588275346105a059cd14812000c38612347505803861734250588625347105a145cd18812003867134250588672345105a1584d1c81208765432105a159cd0481221d950c84128765432103800134725806080,0x1b5cb1c77c001db5cb18753462058007db5cb7ca19cd1441200077df7c49d4c1a116001c0959cc612200985cd61227816045238800859cd6122785104623887856041238861d4d188160007db5cb7ca19cd1441200077df7c49d411a0d6001c0958dc612200984dd61227816405238800858dd6122785140623888765432108861d4d18816001f7df7c051c960d82007df563721840781f567312840788765432107a1d950c841a001347258060941cc49218a0e1891d440600,0x1b5cb1c350123476858006d72c758763421058000c30c30147258360800b1c320814365788201843657894048d1da1600030c33256107847801c37315042689803035174268986c82050d95e2001c37351042689803031574268985c80610d95e2004958c1e11e185640723881856402738961d8d084160000c30c30147258360800b1c320813465788201834657894048d1da1600030c33256017847801c38012435679803302148567986c8204d195e2001c38021435679803876543210985c8060d195e20049580de11e185604723881856042738961d8d0841600030df7c051c960d82007d41cc49218a141cc86118a7012345687800c49c1590e0a0480d591e0a567812340780c049d1960a00,0x133c37c00df1f6db6e1d950c842a0001c71df01f6d34d59c4e08116001f6cf3d59c60c8116006cd6091d84060e1891d440627846530168000c30df01f6d75d59cc861016001f6cb2d59e084d016006c8e151d84060a0d91d4406278543610680174d19449e00e203d1945ca00e20d949e0411e02d19609c40e211961c840e2365278104780d95c86101e00,0x133c30c360341578298007db7db58024316798003cb1c36410352879800f0cd405d09a0a0c5d412188a5023167488800b7cb3501742682803cd41049e18a0c5c161098a5021376848854687210388004d75d3254730861980035c33175048622803cd05409a1ca0c1492185ca52031847688578461032880076c73052486172804c731705842628031230574869810523768498105326748995e11840ca2151a1c840e2000cb150234867980d041949e0a564780321880c15c5a108a520134867885786401238800,0x1f6d74538067406d74dd0e01590174d90e015d04d50e019d114e019d006d74dd0e01590174d90e015d04d50e019d114e019d000959e0d04e0,0x1f6d74538076400c30d14e01d90030d81e0d1500d41e0d19101e0d59006d74cf0d14c1e1900174d90e01d504d50e01d9114e01d9000959e0d04e31672504848386725401480,0x37c5d33cf74306854006d74cf3d90c1e1500174cf3dd0c1a15004cf463258740f5632487456423874000c35d3738064540133cd589e0411a03cd59ca0411a0d59e08411a234786015a80033587264014838672540148de0995005a0312675048580]
def c8_0 : Holds (lvl 7 8 4 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 7 8757838336 13 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
theorem g8 : AllGood 7 8757838336 13 8 L8 := g8_0
noncomputable def B7_0 : List Nat := [0x1b5cb1c4940d9d06006d72c71250367418006d72c7125036741800b1c195cc850e01c149cd850e0185cc950e716045232801c095cd850e0059cc950e75104623280085cd950e756041232875604213284940d9d060006d72c7125036741800b1c194dc490e01c184dd490e0148dc590e716405232801c058dd490e0094dc590e75140623280084dd590e756401232875640213284940d9d0600030c194d049ce00c184d149ce0148d059ce716345202800c058d149ce0094d059ce75134620281d950c840e75634120287654321029d950c84060076543210080,0x175d34c09944d1d6005cf3c09854d1d60030d58c85d00e06d40c851d8e09d158c04a006d33db27456301280032cb120653473802c4c90195d61d950c841650321476380071db025346170801d584dc810e04940d9d0e765432104801053462709404d099ce09d8d1440a00,0x1b5d33c30345612768005d33c370563124780133c3740631257803c3745031267803745601237874563120780d15849da0005d33c307563124780133c3047631257803c304573126780304567123787654321079d950c841a0000959cd0460,0x1b5d33c33056412778000c30c312567034180030c8d1d8055200c8dd1805520919cc05526053412788005d33c310567342180133cd09d8055203cd189c05520d19c805527654321088000959cd046316250472837625401280,0x36c4cf3cf3674521088005d33cf23756401280133cf274563012803c958dc410a0959d040ca3456701288000c32cb125670341800b356271042835672104288d1d8055200335726401283762540128dd9490052036521740380,0x1b5d33427156401345670268]
def c7_0 : Holds (lvl 7 7 4 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 7 8757838336 13 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 7 8757838336 13 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d360154323002e79ec0a268460030d84d0940c020ac68420133c31056342100596ca08246602d890054cc329a090184158d0840038eca08426601d890144cc32a1908184158d084032a1908080,0x174cf0c0d1449940099e1b0298923803c364031257006c8a0246e1914c481c068a24ca00133c3065312470078608c624ae00c115848dc32a190839950c84140004ac68220,0x174cf0cc150499c001861892b01a0800c90d8054c11b200a9940d049a40038e1882b1a10801cd098054c1a3280919950c84240012b1a08880d0558c131a288180,0x5d33cb1d950c842c0009a2b0128]
def c6_0 : Holds (lvl 7 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 7 8757838336 13 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 7 8757838336 13 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x133cb1d50c8438004d14098]
def c5_0 : Holds (lvl 7 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 7 8757838336 13 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 7 8757838336 13 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 7 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 7 8757838336 13 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 7 8757838336 13 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 7 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 7 8757838336 13 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 7 8757838336 13 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 7 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 7 8757838336 13 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 7 8757838336 13 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 7 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 7 8757838336 13 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 7 8757838336 13 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 7 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 7 8757838336 13 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 7 8757838336 13 0 L0 := g0_0
end Case7_0

end SparsePeel

open DenseValue SparsePeel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2.H2 := by
  exact value7 (found_of Case7_0.g0)
