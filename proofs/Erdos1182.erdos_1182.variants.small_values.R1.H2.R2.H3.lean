import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Dense triangle-good graphs of order 8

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

/-- A common edge bound for the 2 specified hosts on 15 vertices. -/
def pairBound : Prop :=
  let masks := (![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val*15+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  ∀ f : Fin 2 → Fin 8 ↪ Fin 15,
    let D := ⨅ a, (C a)ᶜ.comap (f a)
    D.Connected → D.edgeSet.ncard ≤ 20

theorem triangleFree {h : ℕ} (C : SimpleGraph (Fin h))
    (ht : ∀ i j l, C.Adj i j → C.Adj i l → ¬C.Adj j l) : C.CliqueFree 3 := by
  intro S hS
  obtain ⟨x,y,z,hxy,hxz,hyz,_⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact ht x y z hxy hxz hyz


lemma common {n h r q : ℕ} (C : Fin r → SimpleGraph (Fin h)) (tri : ∀ a, (C a).CliqueFree 3)
    (cap : ∀ f : Fin r → Fin n ↪ Fin h,
      let D := ⨅ a, (C a)ᶜ.comap (f a)
      D.Connected → D.edgeSet.ncard ≤ q)
    (G : SimpleGraph (Fin n)) (gc : G.Connected) (ge : q < G.edgeSet.ncard) :
    ∃ B : SimpleGraph (Fin h), B.CliqueFree 3 ∧ ¬ G ⊑ Bᶜ := by
  classical
  by_contra! no
  let e (a) : G.Copy (C a)ᶜ := Classical.choice (no (C a) (tri a))
  let f (a) := (e a).toEmbedding
  let D := ⨅ a, (C a)ᶜ.comap (f a)
  have sub : G ≤ D := le_iInf fun a i j hij => (e a).toHom.map_rel' hij
  have ecount := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono sub)
  exact (Nat.not_le_of_lt ge) (ecount.trans (cap f (SimpleGraph.Connected.mono sub gc)))

end DenseOrder

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4da091232d507f7575ebecb3894d51a476cb61a9/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H2.R1.H1.lean

/-! # Common edge bound for the two 15-vertex hosts (Erdos 1182, order 8)

We prove `DenseOrder.pairBound`:
for the two explicit 15-vertex graphs `C 0, C 1` and any pair of embeddings
`f : Fin 2 → Fin 8 ↪ Fin 15`, the intersection `D := ⨅ a, (C a)ᶜ.comap (f a)`
satisfies `D.edgeSet.ncard ≤ 20` (in fact without needing `D.Connected`).

Let `B0 := (C 0)ᶜ` and `B1 := (C 1)ᶜ`. Using fast pattern-matched adjacency
tables and incremental kernel-checked enumeration:
1. Every 8-vertex induced subgraph of `B0` with at least 21 edges has at most 22
   edges and contains one of the 5 explicit 6-cliques of `B0`.
2. Every 5-clique of `B1` has vertex set equal to one of 11 explicit 5-element
   lists, and any two distinct 5-cliques of `B1` intersect in at most 2 vertices.
3. If `D` had at least 21 edges, then `G0 := B0.comap (f 0)` would have at most
   22 edges, so `D` omits at most one edge of `G0`. Deleting at most one edge
   from a 6-clique `K` of `G0` leaves two distinct 5-cliques `K.erase u` and
   `K.erase v` in `D` intersecting in 4 vertices, contradicting (2) via `f 1`.
-/

namespace Erdos1182H1

open SimpleGraph Finset

private def mask0 : ℕ := 822777387642256703234551838076830900798754331299012273175546532
private def mask1 : ℕ := 822764833055638660808762661315316885505752648441781026290401700

/-- Fast pattern-matched adjacency predicate for `B0 = (C 0)ᶜ`. -/
private def adj0 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 1 => match j with | 0 | 2 | 3 | 5 | 7 | 10 | 12 | 13 => true | _ => false
  | 2 => match j with | 1 | 5 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 1 | 4 | 6 | 8 | 10 | 12 | 13 => true | _ => false
  | 4 => match j with | 0 | 3 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 7 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 9 | 10 | 11 | 13 | 14 => true | _ => false
  | 8 => match j with | 0 | 3 | 4 | 6 | 9 | 11 | 12 | 14 => true | _ => false
  | 9 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 11 | 14 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 12 | 13 => true | _ => false
  | 11 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 3 | 4 | 6 | 8 | 10 | 13 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 5 | 7 | 10 | 12 => true | _ => false
  | 14 => match j with | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 11 => true | _ => false
  | _ => false

/-- Fast pattern-matched adjacency predicate for `B1 = (C 1)ᶜ`. -/
private def adj1 (i j : ℕ) : Bool :=
  match i with
  | 0 => match j with | 1 | 3 | 4 | 6 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 1 => match j with | 0 | 2 | 5 | 7 | 9 | 10 | 11 | 12 | 13 | 14 => true | _ => false
  | 2 => match j with | 1 | 3 | 5 | 7 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 3 => match j with | 0 | 2 | 4 | 6 | 8 | 10 | 11 | 13 | 14 => true | _ => false
  | 4 => match j with | 0 | 3 | 5 | 6 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 5 => match j with | 1 | 2 | 4 | 7 | 8 | 9 | 11 | 12 | 14 => true | _ => false
  | 6 => match j with | 0 | 3 | 4 | 7 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 7 => match j with | 1 | 2 | 5 | 6 | 8 | 9 | 10 | 12 | 13 => true | _ => false
  | 8 => match j with | 2 | 3 | 4 | 5 | 6 | 7 | 10 | 12 | 14 => true | _ => false
  | 9 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 11 | 12 | 13 => true | _ => false
  | 10 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 8 | 12 | 13 | 14 => true | _ => false
  | 11 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 9 | 13 | 14 => true | _ => false
  | 12 => match j with | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 14 => true | _ => false
  | 13 => match j with | 0 | 1 | 2 | 3 | 6 | 7 | 9 | 10 | 11 => true | _ => false
  | 14 => match j with | 0 | 1 | 2 | 3 | 4 | 5 | 8 | 10 | 11 | 12 => true | _ => false
  | _ => false

private def k6List0 : List (List ℕ) :=
  [[0, 1, 3, 10, 12, 13], [0, 3, 4, 6, 8, 12], [1, 2, 5, 7, 10, 13],
   [2, 5, 7, 9, 11, 14], [4, 6, 8, 9, 11, 14]]

private def k5List1 : List (List ℕ) :=
  [[0, 1, 9, 11, 13], [0, 1, 10, 12, 14], [0, 3, 4, 11, 14], [0, 3, 6, 10, 13],
   [0, 4, 6, 9, 12], [1, 2, 5, 11, 14], [1, 2, 7, 10, 13], [1, 5, 7, 9, 12],
   [2, 3, 8, 10, 14], [4, 5, 8, 12, 14], [6, 7, 8, 10, 12]]

private def countAdj (adj : ℕ → ℕ → Bool) (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | w :: ws => (if adj v w then 1 else 0) + countAdj adj v ws

private def edgeCount (adj : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | v :: vs => countAdj adj v vs + edgeCount adj vs

private def checkB0 : ℕ → ℕ → List ℕ → ℕ → Bool
  | _, 0, sel, edges =>
    decide (edges < 21) ||
      (decide (edges ≤ 22) && k6List0.any (fun K => K.all (fun v => sel.contains v)))
  | 0, _ + 1, _, _ => true
  | n + 1, k + 1, sel, edges =>
    checkB0 n (k + 1) sel edges && checkB0 n k (n :: sel) (edges + countAdj adj0 n sel)

private def checkB1 : ℕ → ℕ → List ℕ → Bool
  | _, 0, sel => k5List1.contains sel
  | 0, _ + 1, _ => true
  | n + 1, k + 1, sel =>
    checkB1 n (k + 1) sel &&
      (if sel.all (fun v => adj1 n v) then checkB1 n k (n :: sel) else true)

/- ### Fast kernel-checked finite facts -/

private lemma check_adj0 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask0.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj0 i.val j.val = true := by
  decide

private lemma check_adj1 :
    ∀ i j : Fin 15,
      (i ≠ j ∧ !(mask1.testBit ((min i j).val * 15 + (max i j).val))) ↔
        adj1 i.val j.val = true := by
  decide

private lemma adj0_of_ge_left {i j : ℕ} (hi : 15 ≤ i) : adj0 i j = false := by
  unfold adj0
  split <;> first | omega | rfl

private lemma adj0_of_ge_right {i j : ℕ} (hj : 15 ≤ j) : adj0 i j = false := by
  unfold adj0
  split <;> first | rfl | (split <;> first | omega | rfl)

private lemma adj0_symm : ∀ i j : ℕ, adj0 i j = adj0 j i := by
  intro i j
  by_cases hi : i < 15
  · by_cases hj : j < 15
    · have h : ∀ a b : Fin 15, adj0 a.val b.val = adj0 b.val a.val := by decide
      exact h ⟨i, hi⟩ ⟨j, hj⟩
    · rw [adj0_of_ge_right (by omega), adj0_of_ge_left (by omega)]
  · rw [adj0_of_ge_left (by omega), adj0_of_ge_right (by omega)]

private lemma adj0_irrefl : ∀ i : ℕ, adj0 i i = false := by
  intro i
  by_cases hi : i < 15
  · have h : ∀ a : Fin 15, adj0 a.val a.val = false := by decide
    exact h ⟨i, hi⟩
  · exact adj0_of_ge_left (by omega)

private lemma check_k6List0 :
    k6List0.all (fun K =>
      K.length == 6 && K.Nodup && K.all (fun v => decide (v < 15)) &&
        K.all (fun u => K.all (fun w => u == w || adj0 u w))) = true := by
  decide

private lemma check_k5Pairs1 :
    k5List1.all (fun t₁ =>
      k5List1.all (fun t₂ =>
        (t₁ == t₂) || decide (t₁.countP (fun x => t₂.contains x) ≤ 2))) = true := by
  decide

private lemma check_k5Nodup :
    k5List1.all (fun t => decide t.Nodup) = true := by
  decide

private lemma check_B0_dense8 : checkB0 15 8 [] 0 = true := by
  decide +kernel

private lemma check_B1_k5 : checkB1 15 5 [] = true := by
  decide +kernel

/- ### Soundness lemmas for list enumeration -/

private lemma countAdj_eq_card_filter (adj : ℕ → ℕ → Bool) (v : ℕ) (L : List ℕ)
    (hnd : L.Nodup) :
    countAdj adj v L = (L.toFinset.filter (fun w => adj v w = true)).card := by
  induction L with
  | nil => simp [countAdj]
  | cons w ws ih =>
    obtain ⟨hw, hws⟩ := List.nodup_cons.1 hnd
    rw [countAdj, ih hws, List.toFinset_cons, filter_insert]
    have hwnot : w ∉ ws.toFinset := by simpa using hw
    by_cases hadj : adj v w = true
    · rw [if_pos hadj, if_pos hadj, card_insert_of_notMem]
      · omega
      · intro hmem
        exact hwnot (mem_filter.1 hmem).1
    · rw [if_neg hadj, if_neg hadj, zero_add]

private lemma two_mul_edgeCount_eq_degSum (L : List ℕ) (hnd : L.Nodup) :
    2 * edgeCount adj0 L = ∑ v ∈ L.toFinset, (L.toFinset.filter (fun w => adj0 v w = true)).card := by
  induction L with
  | nil => simp [edgeCount]
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.nodup_cons.1 hnd
    have hvnot : v ∉ vs.toFinset := by simpa using hv
    rw [edgeCount, Nat.mul_add, ih hvs, List.toFinset_cons, sum_insert hvnot]
    have hv_term :
        ((insert v vs.toFinset).filter (fun w => adj0 v w = true)).card = countAdj adj0 v vs := by
      rw [filter_insert, if_neg (by simp [adj0_irrefl]),
        countAdj_eq_card_filter adj0 v vs hvs]
    have hrest :
        ∑ x ∈ vs.toFinset, ((insert v vs.toFinset).filter (fun w => adj0 x w = true)).card =
          countAdj adj0 v vs +
            ∑ x ∈ vs.toFinset, (vs.toFinset.filter (fun w => adj0 x w = true)).card := by
      have hterm : ∀ x ∈ vs.toFinset,
          ((insert v vs.toFinset).filter (fun w => adj0 x w = true)).card =
            (if adj0 x v = true then 1 else 0) +
              (vs.toFinset.filter (fun w => adj0 x w = true)).card := by
        intro x _
        rw [filter_insert]
        by_cases hxv : adj0 x v = true
        · rw [if_pos hxv, if_pos hxv, card_insert_of_notMem]
          · omega
          · intro hmem
            exact hvnot (mem_filter.1 hmem).1
        · rw [if_neg hxv, if_neg hxv, zero_add]
      rw [sum_congr rfl hterm, sum_add_distrib]
      congr 1
      rw [countAdj_eq_card_filter adj0 v vs hvs, card_filter]
      apply sum_congr rfl
      intro x _
      rw [adj0_symm x v]
    rw [hv_term, hrest]
    omega

private lemma checkB0_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB0 n k sel (edgeCount adj0 sel) = true →
    sel.Nodup →
    (∀ w ∈ sel, n ≤ w) →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      ∃ L : List ℕ, L.Nodup ∧ (∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x) ∧
        (edgeCount adj0 L < 21 ∨
          (edgeCount adj0 L ≤ 22 ∧ ∃ K ∈ k6List0, ∀ v ∈ K, v ∈ L)) := by
  induction n with
  | zero =>
    intro k sel h hnd _ S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h hnd hge S hS hcard
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      simp only [checkB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
        List.all_eq_true, List.elem_iff] at h
      refine ⟨sel, hnd, by simp, ?_⟩
      rcases h with hlt | ⟨hle, K, hK, hsub⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, K, hK, hsub⟩
    | succ k =>
      dsimp [checkB0] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hn_not_sel : n ∉ sel := fun hmem => by have := hge n hmem; omega
          have hnd' : (n :: sel).Nodup := List.nodup_cons.2 ⟨hn_not_sel, hnd⟩
          have hge' : ∀ w ∈ n :: sel, n ≤ w := by
            intro w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact le_rfl
            · have := hge w hws; omega
          have hedge : edgeCount adj0 sel + countAdj adj0 n sel = edgeCount adj0 (n :: sel) := by
            rw [edgeCount, add_comm]
          have h2 := h.2
          rw [hedge] at h2
          obtain ⟨L, hLnd, hLmem, hLprop⟩ := ih k (n :: sel) h2 hnd' hge' S' hS' hS'card
          refine ⟨L, hLnd, fun x => ?_, hLprop⟩
          rw [hLmem]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
          exact ih (k + 1) sel h.1 hnd hge' S hS' hcard
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        have hge' : ∀ w ∈ sel, n ≤ w := fun w hw => by have := hge w hw; omega
        exact ih (k + 1) sel h.1 hnd hge' S hS' hcard

private lemma checkB1_spec (n : ℕ) : ∀ (k : ℕ) (sel : List ℕ),
    checkB1 n k sel = true →
    ∀ S : Finset (Fin 15), (∀ v ∈ S, v.val < n) → S.card = k →
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → adj1 u.val v.val = true) →
      (∀ u ∈ S, ∀ w ∈ sel, adj1 u.val w = true) →
      ∃ L ∈ k5List1, ∀ x, x ∈ L ↔ x ∈ sel ∨ ∃ v ∈ S, v.val = x := by
  induction n with
  | zero =>
    intro k sel h S hS hcard _ _
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < S.card)
      have := hS v hv
      omega
  | succ n ih =>
    intro k sel h S hS hcard hclq hcross
    cases k with
    | zero =>
      have hSe : S = ∅ := card_eq_zero.1 hcard
      subst hSe
      exact ⟨sel, List.elem_iff.1 h, by simp⟩
    | succ k =>
      dsimp [checkB1] at h
      rw [Bool.and_eq_true] at h
      by_cases hn15 : n < 15
      · let v₀ : Fin 15 := ⟨n, hn15⟩
        by_cases hv₀ : v₀ ∈ S
        · let S' := S.erase v₀
          have hS' : ∀ v ∈ S', v.val < n := by
            intro v hv
            obtain ⟨hne, hvS⟩ := mem_erase.1 hv
            have hvlt := hS v hvS
            have hne' : v.val ≠ n := fun heq => hne (Fin.ext heq)
            omega
          have hS'card : S'.card = k := by
            rw [card_erase_of_mem hv₀, hcard]
            omega
          have hall_n : sel.all (fun v => adj1 n v) = true :=
            List.all_eq_true.2 fun w hw => hcross v₀ hv₀ w hw
          have h2 : checkB1 n k (n :: sel) = true := by
            simpa [hall_n] using h.2
          have hclq' : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → adj1 u.val v.val = true := fun u hu v hv =>
            hclq u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
          have hcross' : ∀ u ∈ S', ∀ w ∈ n :: sel, adj1 u.val w = true := by
            intro u hu w hw
            rcases List.mem_cons.1 hw with rfl | hws
            · exact hclq u (mem_of_mem_erase hu) v₀ hv₀ (mem_erase.1 hu).1
            · exact hcross u (mem_of_mem_erase hu) w hws
          obtain ⟨L, hLmem, hLiff⟩ := ih k (n :: sel) h2 S' hS' hS'card hclq' hcross'
          refine ⟨L, hLmem, fun x => ?_⟩
          rw [hLiff]
          constructor
          · rintro (hcons | ⟨v, hv, rfl⟩)
            · rcases List.mem_cons.1 hcons with rfl | hxsel
              · exact Or.inr ⟨v₀, hv₀, rfl⟩
              · exact Or.inl hxsel
            · exact Or.inr ⟨v, mem_of_mem_erase hv, rfl⟩
          · rintro (hxsel | ⟨v, hv, rfl⟩)
            · exact Or.inl (List.mem_cons_of_mem n hxsel)
            · by_cases hveq : v = v₀
              · subst hveq
                exact Or.inl List.mem_cons_self
              · exact Or.inr ⟨v, mem_erase.2 ⟨hveq, hv⟩, rfl⟩
        · have hS' : ∀ v ∈ S, v.val < n := by
            intro v hv
            have hvlt := hS v hv
            have hne' : v.val ≠ n := fun heq => hv₀ (by convert hv using 1; exact Fin.ext heq.symm)
            omega
          exact ih (k + 1) sel h.1 S hS' hcard hclq hcross
      · have hS' : ∀ v ∈ S, v.val < n := fun v _ => lt_of_lt_of_le v.isLt (by omega)
        exact ih (k + 1) sel h.1 S hS' hcard hclq hcross

/- ### Main theorem -/

theorem main_H1 : DenseOrder.pairBound := by
  classical
  dsimp only [DenseOrder.pairBound]
  intro f _
  let masks := (![mask0, mask1] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val * 15 + (max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm, by simpa [min_comm j i, max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  let B0 : SimpleGraph (Fin 15) := (C 0)ᶜ
  let B1 : SimpleGraph (Fin 15) := (C 1)ᶜ
  let G0 : SimpleGraph (Fin 8) := B0.comap (f 0)
  let G1 : SimpleGraph (Fin 8) := B1.comap (f 1)
  let D : SimpleGraph (Fin 8) := ⨅ a, (C a)ᶜ.comap (f a)
  change D.edgeSet.ncard ≤ 20
  have hB0_adj : ∀ i j : Fin 15, B0.Adj i j ↔ adj0 i.val j.val = true := by
    intro i j
    rw [← check_adj0 i j]
    simp only [B0, C, masks, SimpleGraph.compl_adj, Matrix.cons_val_zero, Bool.not_eq_true']
    constructor
    · intro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases h : mask0.testBit ((min i j).val * 15 + (max i j).val)
      · rfl
      · exact absurd ⟨hne, h⟩ hnot
    · intro ⟨hne, hfalse⟩
      refine ⟨hne, fun h => ?_⟩
      rw [h.2] at hfalse
      exact Bool.noConfusion hfalse
  have hB1_adj : ∀ i j : Fin 15, B1.Adj i j ↔ adj1 i.val j.val = true := by
    intro i j
    rw [← check_adj1 i j]
    simp only [B1, C, masks, SimpleGraph.compl_adj, Matrix.cons_val_one, Matrix.cons_val_zero,
      Bool.not_eq_true']
    constructor
    · intro ⟨hne, hnot⟩
      refine ⟨hne, ?_⟩
      cases h : mask1.testBit ((min i j).val * 15 + (max i j).val)
      · rfl
      · exact absurd ⟨hne, h⟩ hnot
    · intro ⟨hne, hfalse⟩
      refine ⟨hne, fun h => ?_⟩
      rw [h.2] at hfalse
      exact Bool.noConfusion hfalse
  by_contra hgt
  have hD_ge : 21 ≤ D.edgeFinset.card := by
    have heq : D.edgeSet.ncard = D.edgeFinset.card := by
      rw [Set.ncard_eq_toFinset_card D.edgeSet]
      congr 1
      ext e
      simp [SimpleGraph.edgeFinset]
    omega
  have hD_le_G0 : D ≤ G0 := iInf_le (fun a => (C a)ᶜ.comap (f a)) 0
  have hD_le_G1 : D ≤ G1 := iInf_le (fun a => (C a)ᶜ.comap (f a)) 1
  have hDe_sub_G0 : D.edgeFinset ⊆ G0.edgeFinset := SimpleGraph.edgeFinset_mono hD_le_G0
  have hG0_ge : 21 ≤ G0.edgeFinset.card := le_trans hD_ge (card_le_card hDe_sub_G0)
  -- Apply checkB0_spec to S0 := univ.map (f 0)
  let S0 : Finset (Fin 15) := univ.map (f 0)
  have hS0_card : S0.card = 8 := by simp [S0]
  obtain ⟨L0, hL0_nd, hL0_mem, hL0_prop⟩ :=
    checkB0_spec 15 8 [] check_B0_dense8 List.nodup_nil (by simp) S0 (fun v _ => v.isLt) hS0_card
  have hL0_toFinset : L0.toFinset = S0.image Fin.val := by
    ext x
    simp only [List.mem_toFinset, mem_image, hL0_mem, List.not_mem_nil, false_or]
  have hedge_G0 : edgeCount adj0 L0 = G0.edgeFinset.card := by
    have h2 : 2 * edgeCount adj0 L0 = 2 * G0.edgeFinset.card := by
      rw [two_mul_edgeCount_eq_degSum L0 hL0_nd, hL0_toFinset, ← G0.sum_degrees_eq_twice_card_edges]
      have hsum_img :
          ∑ x ∈ S0.image Fin.val, ((S0.image Fin.val).filter (fun w => adj0 x w = true)).card =
            ∑ v ∈ S0, (S0.filter (B0.Adj v)).card := by
        rw [sum_image (fun a _ b _ h => Fin.ext h)]
        apply sum_congr rfl
        intro v _
        refine card_bij (fun w hw => ⟨w, ?_⟩) ?_ ?_ ?_
        · obtain ⟨u, _, rfl⟩ := mem_image.1 (mem_filter.1 hw).1
          exact u.isLt
        · intro w hw
          obtain ⟨hwimg, hadj⟩ := mem_filter.1 hw
          obtain ⟨u, huS0, rfl⟩ := mem_image.1 hwimg
          exact mem_filter.2 ⟨huS0, (hB0_adj v u).2 hadj⟩
        · intro w₁ _ w₂ _ h
          exact congrArg Fin.val h
        · intro u hu
          obtain ⟨huS0, hadj⟩ := mem_filter.1 hu
          exact ⟨u.val, mem_filter.2 ⟨mem_image_of_mem _ huS0, (hB0_adj v u).1 hadj⟩, rfl⟩
      rw [hsum_img]
      dsimp [S0]
      rw [sum_map]
      apply sum_congr rfl
      intro u _
      rw [← G0.card_neighborFinset_eq_degree]
      symm
      refine card_bij (fun w _ => f 0 w) ?_ ?_ ?_
      · intro w hw
        have hadj : G0.Adj u w := (G0.mem_neighborFinset u w).1 hw
        exact mem_filter.2 ⟨mem_map.2 ⟨w, mem_univ _, rfl⟩, hadj⟩
      · intro w₁ _ w₂ _ h
        exact (f 0).injective h
      · intro y hy
        obtain ⟨hyS0, hadj⟩ := mem_filter.1 hy
        obtain ⟨w, _, rfl⟩ := mem_map.1 hyS0
        exact ⟨w, (G0.mem_neighborFinset u w).2 hadj, rfl⟩
    omega
  rcases hL0_prop with hlt21 | ⟨hle22, KL, hKL_mem, hKL_sub⟩
  · omega
  have hG0_le : G0.edgeFinset.card ≤ 22 := by omega
  -- Extract 6-clique K in G0 from KL ∈ k6List0
  have hKL_ok := List.all_eq_true.1 check_k6List0 KL hKL_mem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hKL_ok
  obtain ⟨⟨⟨hKL_len, hKL_nd⟩, hKL_lt⟩, hKL_clq⟩ := hKL_ok
  let K0 : Finset (Fin 15) := univ.filter (fun v => v.val ∈ KL)
  have hK0_card : K0.card = 6 := by
    have hbij : K0.card = KL.toFinset.card := by
      refine card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        exact List.mem_toFinset.2 (mem_filter.1 hv).2
      · intro v₁ _ v₂ _ h
        exact Fin.ext h
      · intro x hx
        have hxKL : x ∈ KL := List.mem_toFinset.1 hx
        exact ⟨⟨x, hKL_lt x hxKL⟩, mem_filter.2 ⟨mem_univ _, hxKL⟩, rfl⟩
    rw [hbij, List.toFinset_card_of_nodup hKL_nd, hKL_len]
  have hK0_sub_S0 : K0 ⊆ S0 := by
    intro v hv
    have hvKL : v.val ∈ KL := (mem_filter.1 hv).2
    have hvL0 : v.val ∈ L0 := hKL_sub v.val hvKL
    have hmem := (hL0_mem v.val).1 hvL0
    simp only [List.not_mem_nil, false_or] at hmem
    obtain ⟨w, hwS0, hwv⟩ := hmem
    exact (Fin.ext hwv) ▸ hwS0
  have hK0_clq : ∀ x ∈ K0, ∀ y ∈ K0, x ≠ y → B0.Adj x y := by
    intro x hx y hy hxy
    have hxKL : x.val ∈ KL := (mem_filter.1 hx).2
    have hyKL : y.val ∈ KL := (mem_filter.1 hy).2
    have hne : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    exact (hB0_adj x y).2 ((hKL_clq x.val hxKL y.val hyKL).resolve_left hne)
  let K : Finset (Fin 8) := univ.filter (fun u => f 0 u ∈ K0)
  have hK_map : K.map (f 0) = K0 := by
    ext v
    simp only [K, mem_map, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hv
      obtain ⟨u, _, rfl⟩ := mem_map.1 (hK0_sub_S0 hv)
      exact ⟨u, hv, rfl⟩
  have hK_card : K.card = 6 := by
    have := card_map (s := K) (f 0)
    rw [hK_map, hK0_card] at this
    exact this.symm
  have hK_clq : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G0.Adj x y := fun x hx y hy hxy =>
    hK0_clq (f 0 x) (mem_filter.1 hx).2 (f 0 y) (mem_filter.1 hy).2
      ((f 0).injective.ne hxy)
  -- Find distinct u, v ∈ K such that K.erase u and K.erase v are both cliques in D
  have hdiff_le : (G0.edgeFinset \ D.edgeFinset).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hDe_sub_G0
    omega
  have hexists_uv : ∃ u ∈ K, ∃ v ∈ K, u ≠ v ∧
      (∀ x ∈ K.erase u, ∀ y ∈ K.erase u, x ≠ y → D.Adj x y) ∧
      (∀ x ∈ K.erase v, ∀ y ∈ K.erase v, x ≠ y → D.Adj x y) := by
    have hK_two : ∃ u ∈ K, ∃ v ∈ K, u ≠ v := by
      obtain ⟨u, hu⟩ := card_pos.1 (by omega : 0 < K.card)
      obtain ⟨v, hv⟩ := card_pos.1
        (by rw [card_erase_of_mem hu]; omega : 0 < (K.erase u).card)
      exact ⟨u, hu, v, (mem_erase.1 hv).2, (mem_erase.1 hv).1.symm⟩
    by_cases h0 : (G0.edgeFinset \ D.edgeFinset).card = 0
    · have hempty : G0.edgeFinset \ D.edgeFinset = ∅ := card_eq_zero.1 h0
      have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
        intro x hx y hy hxy
        have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
        by_contra hnotD
        have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
          mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
        rw [hempty] at hmem
        exact notMem_empty _ hmem
      obtain ⟨u, hu, v, hv, huv⟩ := hK_two
      exact ⟨u, hu, v, hv, huv,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
        fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
    · have h1 : (G0.edgeFinset \ D.edgeFinset).card = 1 := by omega
      obtain ⟨e₀, he₀⟩ := card_eq_one.1 h1
      induction e₀ using Sym2.ind with
      | _ p q =>
        have hpq_mem : s(p, q) ∈ G0.edgeFinset := by
          have : s(p, q) ∈ G0.edgeFinset \ D.edgeFinset := by
            rw [he₀]; exact mem_singleton_self _
          exact (mem_sdiff.1 this).1
        have hpq_ne : p ≠ q := G0.ne_of_adj (SimpleGraph.mem_edgeFinset.1 hpq_mem)
        have hD_of_ne : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → s(x, y) ≠ s(p, q) → D.Adj x y := by
          intro x hx y hy hxy hne
          have hG0e : s(x, y) ∈ G0.edgeFinset := SimpleGraph.mem_edgeFinset.2 (hK_clq x hx y hy hxy)
          by_contra hnotD
          have hmem : s(x, y) ∈ G0.edgeFinset \ D.edgeFinset :=
            mem_sdiff.2 ⟨hG0e, fun hD => hnotD (SimpleGraph.mem_edgeFinset.1 hD)⟩
          rw [he₀, mem_singleton] at hmem
          exact hne hmem
        by_cases hboth : p ∈ K ∧ q ∈ K
        · refine ⟨p, hboth.1, q, hboth.2, hpq_ne, ?_, ?_⟩
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            rcases Sym2.mem_iff.1 hp_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
          · intro x hx y hy hxy
            refine hD_of_ne x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy ?_
            intro heq
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            rcases Sym2.mem_iff.1 hq_in with rfl | rfl
            · exact (mem_erase.1 hx).1 rfl
            · exact (mem_erase.1 hy).1 rfl
        · obtain ⟨u, hu, v, hv, huv⟩ := hK_two
          have hall : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → D.Adj x y := by
            intro x hx y hy hxy
            refine hD_of_ne x hx y hy hxy ?_
            intro heq
            have hp_in : p ∈ s(x, y) := heq ▸ Sym2.mem_mk_left p q
            have hq_in : q ∈ s(x, y) := heq ▸ Sym2.mem_mk_right p q
            have hpK : p ∈ K := by rcases Sym2.mem_iff.1 hp_in with rfl | rfl <;> assumption
            have hqK : q ∈ K := by rcases Sym2.mem_iff.1 hq_in with rfl | rfl <;> assumption
            exact hboth ⟨hpK, hqK⟩
          exact ⟨u, hu, v, hv, huv,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy,
            fun x hx y hy hxy => hall x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy⟩
  obtain ⟨u, huK, v, hvK, huv, hclq_u, hclq_v⟩ := hexists_uv
  -- Map the two 5-cliques into B1 via f 1
  let T1 : Finset (Fin 15) := (K.erase u).map (f 1)
  let T2 : Finset (Fin 15) := (K.erase v).map (f 1)
  have hT1_card : T1.card = 5 := by
    rw [card_map, card_erase_of_mem huK, hK_card]
  have hT2_card : T2.card = 5 := by
    rw [card_map, card_erase_of_mem hvK, hK_card]
  have hT1_clq : ∀ x ∈ T1, ∀ y ∈ T1, x ≠ y → adj1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_u a ha b hb fun h => hxy (congrArg (f 1) h)))
  have hT2_clq : ∀ x ∈ T2, ∀ y ∈ T2, x ≠ y → adj1 x.val y.val = true := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact (hB1_adj _ _).1 (hD_le_G1 (hclq_v a ha b hb fun h => hxy (congrArg (f 1) h)))
  obtain ⟨L1, hL1_mem, hL1_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T1 (fun w _ => w.isLt) hT1_card hT1_clq (by simp)
  obtain ⟨L2, hL2_mem, hL2_iff⟩ :=
    checkB1_spec 15 5 [] check_B1_k5 T2 (fun w _ => w.isLt) hT2_card hT2_clq (by simp)
  have hL1_ne_L2 : L1 ≠ L2 := by
    intro heq
    have hv_in : (f 1 v).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f 1 v, mem_map.2 ⟨v, mem_erase.2 ⟨huv.symm, hvK⟩, rfl⟩, rfl⟩)
    rw [heq] at hv_in
    rcases (hL2_iff _).1 hv_in with hnil | ⟨w, hwT2, hwval⟩
    · simp at hnil
    · have hw_eq : w = f 1 v := Fin.ext hwval
      subst hw_eq
      obtain ⟨z, hz, hzv⟩ := mem_map.1 hwT2
      have hzv' : z = v := (f 1).injective hzv
      exact (mem_erase.1 hz).1 hzv'
  have hpair := List.all_eq_true.1 (List.all_eq_true.1 check_k5Pairs1 L1 hL1_mem) L2 hL2_mem
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
  have hcount_le : L1.countP (fun x => L2.contains x) ≤ 2 := hpair.resolve_left hL1_ne_L2
  have hL1_nd : L1.Nodup := of_decide_eq_true (List.all_eq_true.1 check_k5Nodup L1 hL1_mem)
  -- Meanwhile ((K.erase u).erase v).map (f 1) has size 4 and embeds into L1 ∩ L2
  let I4 : Finset (Fin 15) := ((K.erase u).erase v).map (f 1)
  have hI4_card : I4.card = 4 := by
    have hv_in_Ku : v ∈ K.erase u := mem_erase.2 ⟨huv.symm, hvK⟩
    rw [card_map, card_erase_of_mem hv_in_Ku, card_erase_of_mem huK, hK_card]
  have hI4_le : I4.card ≤ L1.countP (fun x => L2.contains x) := by
    have hcount_eq : L1.countP (fun x => L2.contains x) =
        (L1.filter (fun x => L2.contains x)).toFinset.card := by
      rw [List.countP_eq_length_filter, List.toFinset_card_of_nodup (hL1_nd.filter _)]
    rw [hcount_eq]
    refine card_le_card_of_injOn Fin.val ?_ (fun a _ b _ h => Fin.ext h)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_map.1 hw
    have hz_u : z ∈ K.erase u := mem_of_mem_erase hz
    have hz_v : z ∈ K.erase v :=
      mem_erase.2 ⟨(mem_erase.1 hz).1, mem_of_mem_erase hz_u⟩
    have h1 : (f 1 z).val ∈ L1 :=
      (hL1_iff _).2 (Or.inr ⟨f 1 z, mem_map.2 ⟨z, hz_u, rfl⟩, rfl⟩)
    have h2 : (f 1 z).val ∈ L2 :=
      (hL2_iff _).2 (Or.inr ⟨f 1 z, mem_map.2 ⟨z, hz_v, rfl⟩, rfl⟩)
    exact List.mem_toFinset.2 (List.mem_filter.2 ⟨h1, List.elem_iff.2 h2⟩)
  omega

end Erdos1182H1


namespace DenseOrder
open SimpleGraph

theorem upperEight (G : SimpleGraph (Fin 8)) (gc : G.Connected) (ge : G.edgeSet.ncard = 21) :
    ∃ C : SimpleGraph (Fin 15), C.CliqueFree 3 ∧ ¬ G ⊑ Cᶜ := by
  have b := Erdos1182H1.main_H1
  let masks := (![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ)
  let C (a : Fin 2) : SimpleGraph (Fin 15) :=
    { Adj := fun i j => i ≠ j ∧ (masks a).testBit ((min i j).val*15+(max i j).val) = true
      symm := ⟨fun i j v => ⟨v.1.symm,by simpa [min_comm j i,max_comm j i] using v.2⟩⟩
      loopless := ⟨by simp⟩ }
  have tr : ∀ t : Fin 2, ∀ i j l : Fin 15, (i ≠ j ∧ ((![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ) t).testBit ((min i j).val*15+(max i j).val) = true) → (i ≠ l ∧ ((![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ) t).testBit ((min i l).val*15+(max i l).val) = true) → ¬ (j ≠ l ∧ ((![822777387642256703234551838076830900798754331299012273175546532,822764833055638660808762661315316885505752648441781026290401700] : Fin 2 → ℕ) t).testBit ((min j l).val*15+(max j l).val) = true) := by decide
  exact common C (fun t => triangleFree _ (tr t)) b G gc (by omega)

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

theorem value8
    (lo : ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 →
      ∃ g : Fin 8 ↪ Fin 15, ∀ i j, i < j → (36169948434793600 : ℕ).testBit (i.val*8+j.val) = false →
        ¬ C.Adj (g i) (g j)) :
    Erdos1182.f 8 = 20 := by
  exact threshold (m := 36169948434793600) (by decide) (by decide)
    lo (upperEight) (by decide +kernel)

end DenseValue

namespace SparsePeel

namespace Case8_0
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(0,20),(0,24),(4,12),(4,16),(4,20),(4,24),(4,28),(8,12),(8,16),(8,20),(8,24),(8,28),(12,16),(12,28),(16,28),(20,24)]
theorem geq : GE = gEdges 8 36169948434793600 := by decide +kernel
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
noncomputable def L8_0 : List Nat := [0x660099009900660066009900990066,0x190019001900e600e60019001900e6,0x300190019006600660019009800e4,0x700190019006600660098009800e0,0x30003001900260026001900d800e4,0x4c00830019002600a2009100580064,0x6000600060006000600f900f90006,0x30006000600060006007900f80084]
noncomputable def L8_1 : List Nat := [0x30003000600060006003900f800c4,0x100010001000100010001000100fe]
noncomputable def L8 : List Nat := L8_0 ++ L8_1
noncomputable def L9_0 : List Nat := [0x6600660199019900660066019901990066,0x300660099009900660066009901980164,0x700660099009900660066019801980160]
noncomputable def L9_1 : List Nat := [0x1900190019001901e601e60019001901e6,0x300190019001900e600e60019011801e4,0x700190019001900e600e60118011801e0,0x3000300190019006600660019019801e4,0x7000700190019006600660198019801e0]
noncomputable def L9_2 : List Nat := [0x8c010300190019006601620111009800e4,0x2a000700190111006601440098019000e0,0x300030003001900260026001901d801e4,0x60006000600060006000601f901f90006,0x30006000600060006000600f901f80104,0x300030006000600060006007901f80184,0x300030003000600060006003901f801c4]
noncomputable def L9 : List Nat := L9_0 ++ L9_1 ++ L9_2
noncomputable def L10_0 : List Nat := [0x199026602660199019902660266019901990266]
noncomputable def L10_1 : List Nat := [0x66006600660399039900660066039903990066]
noncomputable def L10_2 : List Nat := [0x3006600660199019900660066019903980264,0xb006600660199019900660264019903900264]
noncomputable def L10_3 : List Nat := [0x7006600660199019900660066039803980260,0x3000300660099009900660066009903980364,0x7000700660099009900660066039803980360]
noncomputable def L10_4 : List Nat := [0x10c020300660099009900660262029101980164,0x12c020300660099029100660242029101980164]
noncomputable def L10_5 : List Nat := [0xf000f00660099009900660360039003900360,0x2a000700660099029100660244019803900160,0x19001900190019001903e603e60019001903e6]
noncomputable def L10_6 : List Nat := [0x3001900190019001901e601e60019021803e4,0x7001900190019001901e601e60218021803e0,0x3000300190019001900e600e60019031803e4,0x7000700190019001900e600e60318031803e0,0x10c020300190019001900e602e20211011801e4]
noncomputable def L10_7 : List Nat := [0x12c020300190019021100e602c20211011801e4,0x2a000700190019021100e602c40118031001e0,0x168020700190211021100e602860118011801e0]
noncomputable def L10_8 : List Nat := [0x118020700190019001902e602e60118011801e0,0x2a0007000700190211006602440198039001e0,0xb0008c030300190209024601620111009800e4]
noncomputable def L10_9 : List Nat := [0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0 ++ L10_1 ++ L10_2 ++ L10_3 ++ L10_4 ++ L10_5 ++ L10_6 ++ L10_7 ++ L10_8 ++ L10_9
noncomputable def L11_0 : List Nat := [0x1990199066606660199019906660666019901990666]
noncomputable def L11_1 : List Nat := [0x30199026602660199019902660266019905980664]
noncomputable def L11_2 : List Nat := [0xb0199026602660199019902660664019905900664]
noncomputable def L11_3 : List Nat := [0xf0199026602660199019902660660059005900660]
noncomputable def L11_4 : List Nat := [0x660066006600660799079900660066079907990066,0x30066006600660399039900660066039907980464]
noncomputable def L11_5 : List Nat := [0xb0066006600660399039900660464039907900464,0x1b0066006600660399039904640464039907800464]
noncomputable def L11_6 : List Nat := [0x70066006600660399039900660066079807980460,0x30003006600660199019900660066019907980664,0xb000b006600660199019900660664019907900664]
noncomputable def L11_7 : List Nat := [0x20c0403006600660199019900660462059103980264,0x21c0403006600660199019904620462058103980264]
noncomputable def L11_8 : List Nat := [0x70007006600660199019900660066079807980660,0x22c0403006600660199059100660442059103980264]
noncomputable def L11_9 : List Nat := [0xf000f006600660199019900660660079007900660,0x15000b006600660199019904620264058803900660]
noncomputable def L11_10 : List Nat := [0x294040b006604620199019904620264050903900264,0x2a0007006600660199059100660444039807900260]
noncomputable def L11_11 : List Nat := [0x30c0403040300660099009900660462049103980364,0x10a0007040500660099009900660464039806900360,0x2a0007000700660099049100660444039807900360]
noncomputable def L11_12 : List Nat := [0x29010c022300660099059000660642029101980544,0x130010c060300660099048904460262029101980164]
noncomputable def L11_13 : List Nat := [0x134011c060300660099048906420262068101980164,0x7012c020300660099029100660242069005980560]
noncomputable def L11_14 : List Nat := [0x49012c024300660590029100660602029101980524,0x34002a000700660099068104420244058803900160,0x10a0007040500190019001900e604e40318061003e0]
noncomputable def L11_15 : List Nat := [0x170010c0603001904090409048602e20211011801e4,0x27012c020300190019061000e602c20610051805c0,0xb012c020300190019021100e606c00211051005e4,0x310042a040700190019021104e602c40118031001e0,0x34002a000700190019060104c202c40508031001e0]
noncomputable def L11_16 : List Nat := [0x20c04b0008c030300190209024605620511009800e4]
noncomputable def L11 : List Nat := L11_0 ++ L11_1 ++ L11_2 ++ L11_3 ++ L11_4 ++ L11_5 ++ L11_6 ++ L11_7 ++ L11_8 ++ L11_9 ++ L11_10 ++ L11_11 ++ L11_12 ++ L11_13 ++ L11_14 ++ L11_15 ++ L11_16
noncomputable def L12_0 : List Nat := [0x66609990999066606660999099906660666099909990666]
noncomputable def L12_1 : List Nat := [0x199019901990e660e66019901990e660e66019901990e66]
noncomputable def L12_2 : List Nat := [0x301990199066606660199019906660666019909980e64,0x701990199066606660199019906660666099809980e60]
noncomputable def L12_3 : List Nat := [0x2701990199066606660199099806660666099809980e40]
noncomputable def L12_4 : List Nat := [0xb01990199066606660199019906660e64019909900e64]
noncomputable def L12_5 : List Nat := [0xf01990199066606660199019906660e60099009900e60,0x30003019902660266019901990266026601990d980e64]
noncomputable def L12_6 : List Nat := [0xb000b0199026602660199019902660e6401990d900e64,0x40c08030199026602660199019902660a62099105980664,0x41c0803019902660266019901990a620a62098105980664]
noncomputable def L12_7 : List Nat := [0x7000b019902660266019901990266066409980d900e60,0xf000f0199026602660199019902660e600d900d900e60,0x15000b019902660266019901990a620664098805900e60]
noncomputable def L12_8 : List Nat := [0x494080b019902660a62019901990a620664090905900664]
noncomputable def L12_9 : List Nat := [0x434080b019902660266019909890a420664098905900664,0x31000f019902660266019909880a460660059005900e40]
noncomputable def L12_10 : List Nat := [0x33000f019902660266019909880a44066005900d800e40,0x4f0080f019902660a06090909090a060660059005900660]
noncomputable def L12_11 : List Nat := [0x85001b00660066086203990399046404640b1807800c60,0x8d001b0066006608620399039904640c600b1007800c60]
noncomputable def L12_12 : List Nat := [0x2b0020c0c03006608460199090908460462059103980264,0x29020c04230066006601990b9000660c42059103980a44,0xb021c0403006600660199019904620c6005810b900a64,0x1b021c040300660066019901990c600c6005810b800a64]
noncomputable def L12_13 : List Nat := [0x7021c04030066006601990199046204620d800b980a60,0x2a8021c0c03006608460199091104620c42058103980264]
noncomputable def L12_14 : List Nat := [0x3a0021c0c03084608460199081904620462058103980264,0x2e0021c0c03006608060919091904620462058103980264]
noncomputable def L12_15 : List Nat := [0x7a00815080b084608460199081904620264058803900660,0x4a80815000b006608460199091104620a44058803900660,0x380015000b00660066019909810c420a44058803900660,0xa10015000b006608460199091804620264058803900e40]
noncomputable def L12_16 : List Nat := [0x170294040b00660462019901990c6002640d080b800a60,0x630090a0807040500660099088908460464039806900360]
noncomputable def L12_17 : List Nat := [0x6500829090c022300660889059008260642029101980544]
noncomputable def L12_18 : List Nat := [0x2700039090c0223006608890d800c060642029101980544,0x40c0930010c060300660099048904460a620a9101980164]
noncomputable def L12_19 : List Nat := [0x1c00130010c0e0308260819048904460262029101980164]
noncomputable def L12 : List Nat := L12_0 ++ L12_1 ++ L12_2 ++ L12_3 ++ L12_4 ++ L12_5 ++ L12_6 ++ L12_7 ++ L12_8 ++ L12_9 ++ L12_10 ++ L12_11 ++ L12_12 ++ L12_13 ++ L12_14 ++ L12_15 ++ L12_16 ++ L12_17 ++ L12_18 ++ L12_19
noncomputable def L13_0 : List Nat := [0x666066619991999066606661999199906660666199919990666]
noncomputable def L13_1 : List Nat := [0x3066609990999066606660999099906660666099919981664,0x7066609990999066606660999099906660666199819981660,0x27066609990999066606660999199806660666199819981640]
noncomputable def L13_2 : List Nat := [0xf066609990999066606660999099906661660199019901660,0x4a002701990199066606661191099806661624099819900e40,0x4e002701990199066606661191099806661620199019900e40,0x5a002701990199066606661181099816241624099819800e40]
noncomputable def L13_3 : List Nat := [0x4e0041c1803019902661206111911190a620a62098105980664,0x170494080b019902660a62019901991a600664190815801660,0xc50434080b019902661222111809890a420664190805901620,0xa50033000f019902661242019919080a44066015100d801e40,0xc30033000f019902661224111809880a44066005901d001e00]
noncomputable def L13_4 : List Nat := [0xc50033000f019902661222111809880a44066015100d801e00,0x8cc1033000f019902661222111109880a44162015100d800e40,0xb1008d001b0066006618420399130814440c600b1007801c40,0x131008d001b0066104608620399128814440c600b1007801c40,0x55002b0120c0c03102608461089090918060462059103980264]
noncomputable def L13_5 : List Nat := [0xa307a00815080b084618440199181804620264058813101640,0x7806500829090c022300661881158018061602029101980544,0x2c02700039090c0223006608891d800c061642129101980544]
noncomputable def L13 : List Nat := L13_0 ++ L13_1 ++ L13_2 ++ L13_3 ++ L13_4 ++ L13_5
noncomputable def L14_0 : List Nat := [0x19992666266619991999266626661999199926662666199919992666]
noncomputable def L14 : List Nat := L14_0
noncomputable def L15 : List Nat := []
theorem g15 : AllGood 8 36169948434793600 15 15 L15 := allGood_nil _ _ _ _
noncomputable def B14_0 : List Nat := [0xb2d5a6b52cb596ad4b2da56b55cb692ad786899675002cb5a69d4b2da96755cb6a29d7864996b500b2e695b55cb9a26d7858a56b506cb9a25d7854a5ab5384965ab500df7df9e010ef1037df9201cef10df8e01d2f13820dd2f1037df91c20ef10df8dc212f1381ce12f10df8d021ef13810e1ef1380d21ef100df7ddf822cd31037dd3822cdf10dcf822d1f1038e2d1f1037dd381ece310dcf81ed231038ded2310dcf812de31038d2de310390ede31037dd381e0ef10dcf81e12f1038de12f10dcf8121ef1038d21ef10390e1ef10dcf811e2f1038d1e2f10390de2f1039cd22f100cef8df0e7348bc4033be37c39cd22f10033be37c39cd22f100cef8df0e7348bc40033be37c39cd22f100cef8df0e7348bc400cef8df0e7348bc401b8668975033be37c39cd22f100cef8df0e7348bc400cef8df0e7348bc401786689b50cef8df0e7348bc400b86695b5078a695b5033be37c39cd22f100cef8df0e7348bc400cef8df0e7348bc401785a8a750cef8df0e7348bc400b85a96750789a96750cef8df0e7348bc400b8569a75078969a750794a9a75033be37c39cd22f100cef8df0e7348bc400cef8df0e7348bc401785a4ab50cef8df0e7348bc400b85a56b50789a56b50cef8df0e7348bc400b8565ab5078965ab50794a5ab50cef8df0e7348bc400b855a6b507895a6b507949a6b50798966b500]
def c14_0 : Holds (lvl 8 14 0 GE L15 L14_0 B14_0 = true) := ⟨by decide +kernel⟩
theorem g14_0 : AllGood 8 36169948434793600 15 14 L14_0 :=
  lvl_sound (by norm_num) geq g15 L14_0 B14_0 c14_0.out
theorem g14 : AllGood 8 36169948434793600 15 14 L14 := g14_0
noncomputable def B13_0 : List Nat := [0x33be37c35cd22f100cef8df0d7348bc400cef8df0d7348bc4033be37c35cd22f1000cef8df0d7348bc4033be37c35cd22f10033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc4000cef8df0d7348bc4033be37c35cd22f10033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc40033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400ea51e2f13a9487bc4ea5e12f14a9783bc742cdd231003a94b78c4ea5ed2314a97b38c7420dd2f100ea62d1f14a98b37c741ce12f107a98b34c7410e1ef1340d21ef1003a94c78b4ea5f122d4a97c38b434e2d1f100ea6311ed4a98c37b434ded23107a98c34b434d2de310350ede3100ea6f11e14a9bc378434de12f107a9bc348434d21ef10350e1ef108a9bc347434d1e2f10350de2f1035cd22f10000cef8df0d7348bc4033be37c35cd22f10033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc40033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e991e2f13a6487bc4e99e12f14a6783bc742cdd231003a64b78c4e99ed2314a67b38c7420dd2f100e9a2d1f14a68b37c741ce12f107a68b34c7410e1ef1340d21ef1003a64c78b4e99f122d4a67c38b434e2d1f100e9a311ed4a68c37b434ded23107a68c34b434d2de310350ede3100e9af11e14a6bc378434de12f107a6bc348434d21ef10350e1ef108a6bc347434d1e2f10350de2f1035cd22f100033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e951e2f13a5487bc4e95e12f14a5783bc742cdd231003a54b78c4e95ed2314a57b38c7420dd2f100e962d1f14a58b37c741ce12f107a58b34c7410e1ef1340d21ef1003a54c78b4e95f122d4a57c38b434e2d1f100e96311ed4a58c37b434ded23107a58c34b434d2de310350ede3100e96f11e14a5bc378434de12f107a5bc348434d21ef10350e1ef108a5bc347434d1e2f10350de2f1035cd22f1000be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e891e2f13a2487bc4e89e12f14a2783bc742cdd231003a24b78c4e89ed2314a27b38c7420dd2f100e8a2d1f14a28b37c741ce12f107a28b34c7410e1ef1340d21ef1003a24c78b4e89f122d4a27c38b434e2d1f100e8a311ed4a28c37b434ded23107a28c34b434d2de310350ede3100e8af11e14a2bc378434de12f107a2bc348434d21ef10350e1ef108a2bc347434d1e2f10350de2f1035cd22f1000e851e2f13a1487bc4e85e12f14a1783bc742cdd231003a14b78c4e85ed2314a17b38c7420dd2f100e862d1f14a18b37c741ce12f107a18b34c7410e1ef1340d21ef1003a14c78b4e85f122d4a17c38b434e2d1f100e86311ed4a18c37b434ded23107a18c34b434d2de310350ede3100e86f11e14a1bc378434de12f107a1bc348434d21ef10350e1ef108a1bc347434d1e2f10350de2f1035cd22f100aebaebd8b0437c402baebd7b0438c40aebd4b0738c42bd3b0748c4d0b3748c402baebd78043bc40aebd48073bc42bd38074bc4d08374bc40aebd47083bc42bd37084bc4d07384bc42bd34087bc4d04387bc4d03487bc402baeb7d08b34c40aeb4d08b37c42b3d08b47c40d38b47c40aeb4d07b38c42b3d07b48c40d37b48c42b3d04b78c40d34b78c40d43b78c40aeb4d0783bc42b3d0784bc40d3784bc42b3d0487bc40d3487bc40d4387bc42b3d0478bc40d3478bc40d4378bc40d7348bc40000cef8df0d7348bc4033be37c35cd22f10033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc40033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e591e2f1396487bc4e59e12f1496783bc742cdd231003964b78c4e59ed2314967b38c7420dd2f100e5a2d1f14968b37c741ce12f107968b34c7410e1ef1340d21ef1003964c78b4e59f122d4967c38b434e2d1f100e5a311ed4968c37b434ded23107968c34b434d2de310350ede3100e5af11e1496bc378434de12f10796bc348434d21ef10350e1ef10896bc347434d1e2f10350de2f1035cd22f100033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e551e2f1395487bc4e55e12f1495783bc742cdd231003954b78c4e55ed2314957b38c7420dd2f100e562d1f14958b37c741ce12f107958b34c7410e1ef1340d21ef1003954c78b4e55f122d4957c38b434e2d1f100e56311ed4958c37b434ded23107958c34b434d2de310350ede3100e56f11e1495bc378434de12f10795bc348434d21ef10350e1ef10895bc347434d1e2f10350de2f1035cd22f1000be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400e491e2f1392487bc4e49e12f1492783bc742cdd231003924b78c4e49ed2314927b38c7420dd2f100e4a2d1f14928b37c741ce12f107928b34c7410e1ef1340d21ef1003924c78b4e49f122d4927c38b434e2d1f100e4a311ed4928c37b434ded23107928c34b434d2de310350ede3100e4af11e1492bc378434de12f10792bc348434d21ef10350e1ef10892bc347434d1e2f10350de2f1035cd22f1000e451e2f1391487bc4e45e12f1491783bc742cdd231003914b78c4e45ed2314917b38c7420dd2f100e462d1f14918b37c741ce12f107918b34c7410e1ef1340d21ef1003914c78b4e45f122d4917c38b434e2d1f100e46311ed4918c37b434ded23107918c34b434d2de310350ede3100e46f11e1491bc378434de12f10791bc348434d21ef10350e1ef10891bc347434d1e2f10350de2f1035cd22f1009e79e7d8b0437c40279e7d7b0438c409e7d4b0738c427d3b0748c4d0b3748c40279e7d78043bc409e7d48073bc427d38074bc4d08374bc409e7d47083bc427d37084bc4d07384bc427d34087bc4d04387bc4d03487bc40279e77d08b34c409e74d08b37c4273d08b47c40d38b47c409e74d07b38c4273d07b48c40d37b48c4273d04b78c40d34b78c40d43b78c409e74d0783bc4273d0784bc40d3784bc4273d0487bc40d3487bc40d4387bc4273d0478bc40d3478bc40d4378bc40d7348bc400033be37c35cd22f100be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400d951e2f1365487bc4d95e12f1465783bc742cdd231003654b78c4d95ed2314657b38c7420dd2f100d962d1f14658b37c741ce12f107658b34c7410e1ef1340d21ef1003654c78b4d95f122d4657c38b434e2d1f100d96311ed4658c37b434ded23107658c34b434d2de310350ede3100d96f11e1465bc378434de12f10765bc348434d21ef10350e1ef10865bc347434d1e2f10350de2f1035cd22f1000be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400d891e2f1362487bc4d89e12f1462783bc742cdd231003624b78c4d89ed2314627b38c7420dd2f100d8a2d1f14628b37c741ce12f107628b34c7410e1ef1340d21ef1003624c78b4d89f122d4627c38b434e2d1f100d8a311ed4628c37b434ded23107628c34b434d2de310350ede3100d8af11e1462bc378434de12f10762bc348434d21ef10350e1ef10862bc347434d1e2f10350de2f1035cd22f1000d851e2f1361487bc4d85e12f1461783bc742cdd231003614b78c4d85ed2314617b38c7420dd2f100d862d1f14618b37c741ce12f107618b34c7410e1ef1340d21ef1003614c78b4d85f122d4617c38b434e2d1f100d86311ed4618c37b434ded23107618c34b434d2de310350ede3100d86f11e1461bc378434de12f10761bc348434d21ef10350e1ef10861bc347434d1e2f10350de2f1035cd22f1006db6dbd8b0437c401b6dbd7b0438c406dbd4b0738c41bd3b0748c4d0b3748c401b6dbd78043bc406dbd48073bc41bd38074bc4d08374bc406dbd47083bc41bd37084bc4d07384bc41bd34087bc4d04387bc4d03487bc401b6db7d08b34c406db4d08b37c41b3d08b47c40d38b47c406db4d07b38c41b3d07b48c40d37b48c41b3d04b78c40d34b78c40d43b78c406db4d0783bc41b3d0784bc40d3784bc41b3d0487bc40d3487bc40d4387bc41b3d0478bc40d3478bc40d4378bc40d7348bc4000be37d3d03487bc40237d30d43b78c407d30d4387bc4130d4378bc40d7348bc400d491e2f1352487bc4d49e12f1452783bc742cdd231003524b78c4d49ed2314527b38c7420dd2f100d4a2d1f14528b37c741ce12f107528b34c7410e1ef1340d21ef1003524c78b4d49f122d4527c38b434e2d1f100d4a311ed4528c37b434ded23107528c34b434d2de310350ede3100d4af11e1452bc378434de12f10752bc348434d21ef10350e1ef10852bc347434d1e2f10350de2f1035cd22f1000d451e2f1351487bc4d45e12f1451783bc742cdd231003514b78c4d45ed2314517b38c7420dd2f100d462d1f14518b37c741ce12f107518b34c7410e1ef1340d21ef1003514c78b4d45f122d4517c38b434e2d1f100d46311ed4518c37b434ded23107518c34b434d2de310350ede3100d46f11e1451bc378434de12f10751bc348434d21ef10350e1ef10851bc347434d1e2f10350de2f1035cd22f1005d75d7d8b0437c40175d7d7b0438c405d7d4b0738c417d3b0748c4d0b3748c40175d7d78043bc405d7d48073bc417d38074bc4d08374bc405d7d47083bc417d37084bc4d07384bc417d34087bc4d04387bc4d03487bc40175d77d08b34c405d74d08b37c4173d08b47c40d38b47c405d74d07b38c4173d07b48c40d37b48c4173d04b78c40d34b78c40d43b78c405d74d0783bc4173d0784bc40d3784bc4173d0487bc40d3487bc40d4387bc4173d0478bc40d3478bc40d4378bc40d7348bc4000c851e2f1321487bc4c85e12f1421783bc742cdd231003214b78c4c85ed2314217b38c7420dd2f100c862d1f14218b37c741ce12f107218b34c7410e1ef1340d21ef1003214c78b4c85f122d4217c38b434e2d1f100c86311ed4218c37b434ded23107218c34b434d2de310350ede3100c86f11e1421bc378434de12f10721bc348434d21ef10350e1ef10821bc347434d1e2f10350de2f1035cd22f1002cb2cbd8b0437c400b2cbd7b0438c402cbd4b0738c40bd3b0748c4d0b3748c400b2cbd78043bc402cbd48073bc40bd38074bc4d08374bc402cbd47083bc40bd37084bc4d07384bc40bd34087bc4d04387bc4d03487bc400b2cb7d08b34c402cb4d08b37c40b3d08b47c40d38b47c402cb4d07b38c40b3d07b48c40d37b48c40b3d04b78c40d34b78c40d43b78c402cb4d0783bc40b3d0784bc40d3784bc40b3d0487bc40d3487bc40d4387bc40b3d0478bc40d3478bc40d4378bc40d7348bc4001c71c7d8b0437c40071c7d7b0438c401c7d4b0738c407d3b0748c4d0b3748c40071c7d78043bc401c7d48073bc407d38074bc4d08374bc401c7d47083bc407d37084bc4d07384bc407d34087bc4d04387bc4d03487bc40071c77d08b34c401c74d08b37c4073d08b47c40d38b47c401c74d07b38c4073d07b48c40d37b48c4073d04b78c40d34b78c40d43b78c401c74d0783bc4073d0784bc40d3784bc4073d0487bc40d3487bc40d4387bc4073d0478bc40d3478bc40d4378bc40d7348bc40372ea61d950c842000]
def c13_0 : Holds (lvl 8 13 0 GE L14 L13_0 B13_0 = true) := ⟨by decide +kernel⟩
theorem g13_0 : AllGood 8 36169948434793600 15 13 L13_0 :=
  lvl_sound (by norm_num) geq g14 L13_0 B13_0 c13_0.out
noncomputable def B13_1 : List Nat := [0x33cf3cf3d3c0748b400cf3cf5b054a69033cf57058a690cf4b05966933ccd2c1659a400cf3cdb4670969033cd746709a90ccb46715a933cc1c92d56a4033cd745b0a690ccb45b166933cc1c62d59a40ccb4571a6933cc1c52d69a433cc1c25d69a4cc4b15a6b530495a6b5000cf3cf3cf32d15c69a40033cf3cf32d15c69a400cf3cf3cf3c12596ad4001f4230d2d033cf3cf32d15c69a400cf3cf3cf3c12596ad400134230ded0cf3cf3cf3c12596ad4000f42311ed3303d487bc40c83d47b4033cf3cf32d15c69a400cf3cf3cf3c12596ad4001341f0e2d0cf3cf3cf3c12596ad4000f41f122d3303d784bc40c73d48b40cf3cf3cf3c12596ad4000f4131e2d3303d487bc40c43d78b43304d387bc40c34d78b4d03487bc40f11e2f5300d1e2f5000,0xea51e2f13a9487bc4ea5e12f14a9783bc52a5e032dd3c0748b4001cb2956a6f8df4cf0f4f01d22d0008df4cf0f4f01d22d0035b04966902f8df4cf0f4f01d22d0008df4cf0f4f01d22d00357049a690bf333d216c59a433d216c59a4d5c1269a400b215c69a6f8df4cf0f4f01d22d0008df4cf0f4f01d22d0035b0496a502f8df4cf0f4f01d22d0008df4cf0f4f01d22d00357049aa50bf3331dc2956a4331dc2956a41c92d56a402f8df4cf0f4f01d22d0008df4cf0f4f01d22d0035704a6990bf3331dc2659a4331dc2659a41c62d59a40bf3331dc2569a4331dc2569a41c52d69a433521cd69a41c25d69a49705a6b502c15d69a45709a6b530495a6b5000ae76d72c7c12596ad4002b9db5cb1f04965ab500023c0478b44f011e2d04a3b78c4124ede31d5c129a64002b9db5cb1f04965ab500024c0378b45300de2d03a4b78c40e52de31d5c129a6400cc0f5e12f11f4230d2d02b9db5cb1f04965ab500027c0348b45f00d22d03a7b48c40e5ed231d5c129a6400cc0f521ef1134230ded0cc134e1ef10f42311ed3420dd2f103d487bc40c83d47b402b9db5cb1f04965ab500028c0347b46300d1ed03a8b47c40e62d1f1d5c129a6400cc0f51e2f11341f0e2d0cc134de2f10f41f122d341ce12f103d784bc40c73d48b40cc1f4d22f10f4131e2d3410e1ef103d487bc40c43d78b4340d21ef104d387bc40c34d78b4d03487bc40f11e2f5300d1e2f5000,0xea51e2f13a9487bc4ea5e12f14a9783bc43d3c0748b403d7b48c400bef8df4cf0f4f01d22d0002f8df4cf0f4f01d22d0008df4cf0f4f01d22d00030a61d259402fbe37d304d3b78c400be37d304d3b78c40357049a695d75c0f62d1f10175c0f5ed23105c0f52de310134ede31000be37d304d3b78c4034b055a692cb2c0f62d1f100b2c0f5ed23102c0f52de310134ede3100347095a691c71c0f62d1f10071c0f5ed23101c0f52de310134ede3100d016925a6805a4975000bef8df4cf0f4f01d22d0002f8df4cf0f4f01d22d0008df4cf0f4f01d22d00030961d25a402fbe37d304d3b78c400be37d304d3b78c40357049aa55d75c0f62d1f10175c0f5ed23105c0f52de310134ede31000be37d304d3b78c4034b055aa52cb2c0f62d1f100b2c0f5ed23102c0f52de310134ede3100347095aa51c71c0f62d1f10071c0f5ed23101c0f52de310134ede310006d1925a6405a8975002fbe37d304d3b78c400be37d304d3b78c4035704a6995d75c0f62d1f10175c0f5ed23105c0f52de310134ede31000be37d304d3b78c4034b0566992cb2c0f62d1f100b2c0f5ed23102c0f52de310134ede31003470966991c71c0f62d1f10071c0f5ed23101c0f52de310134ede310009d1625a580668975006b09a125731dc2569a4331dc2569a41c52d69a55b04a6b50331dc2569a41c25d69a49b0566b502c15d69a45b0966b50049e158d26af366109a25d41c6259ad4000ae76d72c70c30718966b50002b9db5cb1c36109a25d400004a3b78c4124ede310463b78c477095a69002b9db5cb1c36109a25d400003a4b78c40e52de310364b78c477095a69000c30c30c30127856349abcd8001f4230d2d00f5e12f102b9db5cb1c36109a25d400003a7b48c40e5ed2310367b48c477095a69000c30c30c30127856349abcd800134230ded00f521ef100c30c30c30127856349abcd8000f42311ed0134e1ef13420dd2f10c83d47b403d487bc402b9db5cb1c36109a25d400003a8b47c40e62d1f10368b47c477095a69000c30c30c30127856349abcd8001341f0e2d00f51e2f100c30c30c30127856349abcd8000f41f122d0134de2f1341ce12f10c73d48b403d784bc400c30c30c30127856349abcd8000f4131e2d01f4d22f13410e1ef10c43d78b403d487bc4340d21ef10c34d78b404d387bc4d03487bc700d1e2f500f11e2f5000]
def c13_1 : Holds (lvl 8 13 0 GE L14 L13_1 B13_1 = true) := ⟨by decide +kernel⟩
theorem g13_1 : AllGood 8 36169948434793600 15 13 L13_1 :=
  lvl_sound (by norm_num) geq g14 L13_1 B13_1 c13_1.out
noncomputable def B13_2 : List Nat := [0xe691e2f139a487bc4e69e12f14a9783cb52a5e032dd4c0378b4001cb2956a6f2cb2cbd307c48b4001c71c7d307c48b4035b04966902f2cb2cbd307c48b4001c71c7d307c48b40357049a6904217803b74b059669d216c59a4347099669d216c59a4d5c1269a400b215c69a6f2cb2cbd307c48b4001c71c7d307c48b4035b0496a502f2cb2cbd307c48b4001c71c7d307c48b40357049aa504217803b4b46715a91dc2956a4074a715a91dc2956a41c92d56a402f2cb2cbd307c48b4001c71c7d307c48b4035704a69904217803b4b45b16691dc2659a40749b16691dc2659a41c62d59a404217803b4b4571a691dc2569a4074971a691dc2569a41c52d69a41085e00ed1c25d69a49705a6b502c15d69a45709a6b530495a6b5000a304c78b64c131e2d6304c78b54c131e2d2c7c12596ad4148735a690033ae76c77095a69003cf3cf2c7c12596ad4000f3cfd216c59a403cf1dc2956a40f1dc2659a41dc2569a4000c30c32c7c12596ad400030c3d216c59a400c31dc2956a4031dc2659a41dc2569a4035f00d2e1033ae76c77095a69003cf3cf2c7c12596ad4000f3cfd216c59a403cf1dc2956a40f1dc2659a41dc2569a4000c30c32c7c12596ad400030c3d216c59a400c31dc2956a4031dc2659a41dc2569a4035300dee10cc370e11ed0f42311ed0dc3847b4034e311ed0dc3847b40c83d47b4033ae76c77095a69003cf3cf2c7c12596ad4000f3cfd216c59a403cf1dc2956a40f1dc2659a41dc2569a4000c30c32c7c12596ad400030c3d216c59a400c31dc2956a4031dc2659a41dc2569a4035300e2dd0cc370dd22d0f41f122d0dc3748b4034df122d0dc3748b40c73d48b40cc370d1e2d0f4131e2d0dc3478b4034d31e2d0dc3478b40c43d78b4340d21ef1430cd78b40c34d78b4d301e2f503c04d78b4130de2f5300d1e2f5000,0x2b9db5cb1f058966b5000ae76d72c7c16295ad4002b9d5e269b2d1db2569a4015e269b2d1c61c942b11872509c734496699005789a6cb461c942b11872509c476c95a69000ae76d72c7c16295ad4002b9d52269b2d1db2569a40152269b2d1c610942b11842509c734496699005489a6cb4610942b11842509c476c95a690003ccccf422d1f10cf3cc76c95a6900f6c211f100ef0c3cd1259a640372c0d1e1034e311ed00ae76d72c7c16295ad4002b9d51e69b2d1db2569a40151e69b2d1c5d0942b11742509c734496699005479a6cb45d0942b11742509c476c95a690003ccccf41ed2310cf3cc76c95a6900f6c1d23100ef0c3cd1259a640372c0d21d034df122d003ccccf412de310cf3cc76c95a6900f6c11e3100ef0c3cd1259a640372c0de11034d31e2d0ccd342de3134ec1d2313d07b48c4340ded2313db0748c43430dd22d0cb3d47840d37c48b400,0x2b9db5cb1c33c1b6259ad41c5269ad4000ae76d72c73d4c6689b50000ee811e313b90478c5b1db2569a400ee811e313b90478c571dc2659a403ba0478c4ee411e315879a6cb476c95a69000ae76d72c73d4c6689b50000ee81d2313b90748c5b1db2569a400ee81d2313b90748c571dc2659a403ba0748c4ee41d2315849a6cb476c95a6900030c30db4268495000c30d74e684990372c0d1e103cfcc76c95a690034e311ed00c3bc7709966900f422d1f10f6c211f100ae76d72c73d4c6689b50000ee8211f13b90847c5b1db2569a400ee8211f13b90847c571dc2659a403ba0847c4ee4211f15749a6cb476c95a6900030c30db4268495000c30d74e684990372c0d21d03cfcc76c95a690034df122d00c3bc7709966900f41ed2310f6c1d2310030c30db4268495000c30d74e684990372c0de1103cfcc76c95a690034d31e2d00c3bc7709966900f412de310f6c11e3100c30c30c30127856349abcd80034ec1d2313430dd22d0cb3d4784340ded2310d37c48b40d342de313d07b48c43db0748c400,0x61c942b11872509c5a1e696f16879a2bc5b1f058966b50261cd59a400ceb9d71dc2659a40ae76bd259ac4002a4d06d90c30db42684950172d8366897100184250ac4610942716c76c95a690114a2e6b10a63748b754a6db2900963748b4b6d65b291af4966b10002a4d06d90c30db42684950172d8366897100183250ac460c942716c76c95a6900d4a2e6b10a64738b754a6db2900964738b4b6d65b291af4966b1000a9341b654d2685ad1b80d34742148d01850d67834b400ceb9d71dc2659a40ae76bd259ac4002a4d06d90c30db42684950172d8366897100174250ac45d0942716c76c95a6901149ee6b10a63847b754a6db2900963847b4b6d65b291af4966b10002a4d06d90c30db42684950172d8366897100173250ac45cc942716c76c95a6900d49ee6b10a64837b754a6db2900964837b4b6d65b291af4966b1000a9341b654d2685ad1b70d34841d48d01850d67834b4014d269b2d0a9341b66f70d1e010370d1e2d00a9341b6772c0de11cb40d7834034d31e2d0dc3478b400a9341b67340ede11cb30d78440350f1e2d0dc3478b43430d1e2d6529b1ac6c05e0d352c30d1e35016b259ac41ade0d3502f0d1e3530d1e02f5000]
def c13_2 : Holds (lvl 8 13 0 GE L14 L13_2 B13_2 = true) := ⟨by decide +kernel⟩
theorem g13_2 : AllGood 8 36169948434793600 15 13 L13_2 :=
  lvl_sound (by norm_num) geq g14 L13_2 B13_2 c13_2.out
noncomputable def B13_3 : List Nat := [0x3258d0a29c953428a6a44d0a312ca9c655addb12a569436886d5a500a802934c4b015866d7c71158ae5cdb340874369c30e1100b015866d7c70d58ae5cdb340874369c3120d02c05619b682cd1e31d2a0834c71e80d23500a7cd348400ce34cf0c29f34d21008c9c0655ad7db3408c40286c99671a1c5629b6f71586490b715866d02ba1c5629b76c4a96590ca21b6955ec4d0231ac9c1645ad68759abd41f6cd023100a1c5629b772c94659ca61d295436886d65902ba1c5629b76c4a9a550ca21b5965ec4d0231ac9c1a456d58769abd41f6cd023100a1c5629b73496c659ca51d296436886da550257196ab687158a6d2b1ad5694076ca95a5a719d56b469e6d5b50287158a6dd7a1956b6ca855a7501a2bd569400,0xa1d5a6b19e7284569ac519626af11a85b69c46a1ad6712db9a56c400060d5a6f1180569bc419626af10a58b69c429a2d6711da9b56c40161da4b29583691cb6084dc1350001745629a6758769abc5d94e472d096387bc4254e1ef1ad19c56b400530691cb561da6af11705629a5761a6af10161da6af1465271a95ec5200f50027465391cb490d5866d58369abc5761a6af100b405619255d1a4b29065142b9532c1ce35002305619b560da6af1065132b94e88211f5014c1a472d465021a94328d1e3502ca1659b4b0a23847d40ac5a96714b17803d40b285966d0ca3478d40cb4738d4000ae37d33c32c288e11f500006a26d5b1465783ac43065387bc532b16a59c52c5e00f50000b285966d1a89b56c5f4f0c2b5e11001a89b56c5195e0eb1065387bc6d0334e1d000b285966d2ef49b166902b16a59c6b45b166d02ca1659b4769ad6710b6da967100b285966d2ef4971a6902b16a59c6b4571a6d02ca1659b47696da710b6d69a7102ca1659b44a9ad671bd26c59a40ac5a9671ad16c59b40b285966d1da6b59c42db6a59c400,0x254ec6316cb1c30a91d265401b2df1d75926a400710996692835a49c472cb561a975c0f12e1001c42659a4a0d692712871609b76cd29f210003df4ef680de1101f0db4d63807b402b795483ac532316709b52ceb5f21002c3561a948c59c26d1c42659a4e922df35001f4c32cb561a96d280de35000a43b78c5a0c642f11c42659a701ce12f5000953b14c6f701ce1113701ce2d00170592b65b4c10738b6b6c95a4500c57834a5f6cb1d75926a400290ede317b14803c4ac569a7146b3807d40005c164ad9683195bc53041ce2d0546728a4696f5b2500315e0d291746925a5185e00ed391072b6475d649a90e922df35004dc0738b400ac569a716a41925c7470996692cb561a9686c95a75002b15a69c5a90649710a43b78c45e9649b53099646b500184260a76b709964507709966900,0x258d06311d7175d30ea0d751c1000b2cb7a92d5b6407d72d7695ba40071c74a91d5c6405d31d4695ca403cb1d3692cb41f5a26af14da387cb4004a6015c95e98096e57b6052a962591c2954a9387cb661db2af50012a4e1f2d7a9384bc5ee520eb13c75008d5d132df4ea10f29f52e10ee935f210001d7037d74cf1d402357400175d30ea0d751c1007d74d4c2b51e1000b2cb7a62d5b9407cf2c902f4de1007d72d7695ba402e8d1e312ba1569c4b5da56e900071c74a61d5c9404cf1c5c334d21005d31d4695ca4090da46f14a6387cb4f522df29003cb1d3692cb41e58e2af14a6387cb534e29f2d01f65a2af14da387cb44a6387cb5a1e72af500172c70c2e8d1e311706925d4007835a4bc56e849a712cb5d69a407842b3ac4ae855a715ca2d69b41e5a296f1b21ad6954d8769abc721da6af5007318a4bc5746ada715ba1d69c4125a2972dc21ad6954d52ac69b7086b5a5501a0e68b2dc51bd692479638abc6a0da6f350184695ca704ab5a55172d1cea16839abcd46849bacd458b69adc46879cabd4000,0x37c7db5d368055d9007db3cb6c04d9d01f6daa0a56f12d69c5ba4005d33cb7004d510174d2a4e1f2d3d48b7ca400f2d2a4e1f2d4d38a7cb404a9387cb5368e1f2d007d33c30c33614807d4001f4c7680d1e101f3c76c10de106839a7bc46e895a717a9384bc4f5e312e900133c7701cd2106a4295bc52a4e1f2d3d48b7ca407928a3bc52a4e1f2d4d38a7cb412a4e1f2d4da387cb4006d72c70c32705916d40002e8d1e311ba2569c470e358d01c5001b5c368495a500ba3478c46e895a717a5384bc4368495a5001b2c36c549a500ba3478c46e895a716b3592ac476c10de1007928a6bc42e8d1e316a8295bc4b5a716e9002e8d1e311ba2569c58ca696f14d78c3ab449678adb458769adb400172c3705896507a5384bc5a90a56f16b3592ac47701cd21006a8295bc56a0a5b2d2d59b6ca41e94e12f16a4295bc54ca69b2d7d48b3ac468459adc479548adc4006839a2bc56a0a5b2d5d29a6cb41acd64ab17b2483ac4d522df296d29a5bc468329bdc479238bdc4016a0a5b2d5da296cb43548b7ca5b68a56f11768a5b2d1368e1f2d000]
def c13_3 : Holds (lvl 8 13 0 GE L14 L13_3 B13_3 = true) := ⟨by decide +kernel⟩
theorem g13_3 : AllGood 8 36169948434793600 15 13 L13_3 :=
  lvl_sound (by norm_num) geq g14 L13_3 B13_3 c13_3.out
noncomputable def B13_4 : List Nat := [0x37c7db5d3420ad5764007db2cb1db02367401f6cb5d7692ab4005d31c72dc0135440174c76d4591ac400f7518a49c534e29f2d07518a49c5368e1f2d007d33c30d75c0490d001f4dee520eb14cb7d3a8401f3dea4e12f13ca7d4b8406839a7bc4ae855a717a9384bc4f5e312e900133d2a4e1f2d3ba4d7c8407a9384bc52a4e1f2d3d48b7ca40643591ac52a4e1f2d4d38a7cb412a4e1f2d4da387cb4006d72c70c31705926d40002e8d1e312ba1569c4b0e75c54981001b5c368495a500ba3478c4ae855a717a5384bc4368495a5001b2c36c549a500ba3478c4ae855a717842b3ac5d46f49a5007958b6ac42e8d1e317958b2ac55eda4ab5002e8d1e312ba1569c50ca29f2d57b692ad400171c3709856507a5384bc4328dd22d7318a4bc518b34565007a5384bc46e165b290da1256941e94e12f10ca3748b5cc6292f164c591ad4001b8596ca4b21a56e95839a2cb698a716f50190d646b12cd46f4b251f4e292f1134e29f2d006e165b291db596ca43548b7ca4b71a56e9076d65b291368e1f2d000,0x37c7db5d33cb5d70124340007d33c30d75c0490d001f4cf6d47b3a84006d72c71e5ec7498d000ee811e312ba1569c4f2e4e09af5d001b5cb7d56b2a9403ba0478c4ae855a711ca2659b4328dd22d7513804c6e119ceb500007db3cb1c901b45cd001f6cf4d6783ab401f3c901a4571640bd378406409a57c4901a4571832ad7b6401b2cd45e0131751bd269403517804c4901a4571643591ac5902f4de1007518a46c4d45e0131932ad6b740d45e01312406915c64cab5add0005d31c30f1e07410d00174c76d4591ac401d46292716409a58c4f2c72406d1734007518a49c5902696313590418c492054271496783ab62d91ceb5000130cd45ec9a57518d04c400624837b4d45ec9a5c30ad487403517b269418930565537692ab518a34ded00d45ec9a50624c15970c2b521d00171c901acde16409d15c401735926b418920ded751480ac518b34565004628a57b4901acde1c21ad596405cd649ad0624837b6042b5315002406b37845cd70121587692ab55ce749ad0050098d5d0513724647462cd15940140263575189e0ead5739d26b400513724655cda4aad4628d37b415cda4aad640bd378400901acde11735c0487086b56590140263574144dc919810ad4c54050098d5dc21ad59640144dc919c30ad4874932ad6b74000,0x278df4cf0c33508947d40008df5d35b97d4a8401f5d35b87d4a9407c368d1e25008d34d35a94d7b840134d35a84d7b9404c36cdd2250175d35625ee907d74d5897ba407d74d5897ba41661a9ef10da347894008cf3cf0c30d1e761000f3cf0c30d1e365003c3711ce2500b2cf4a25f2907cf2e4ca29f35007cf2e0ca69f3500a61a9f2d0da3478940071cb45a972d04cf1e4c62d335004cf1e0c66d335021866932d0db37489405cb685972d0d8a25f295d869abc4b685972d00d8a25f295d968abc4b685972d0362897ca4368d1e25000351894cb508624ef159816abc437cf48105d5000d462532d421893bc5585e8af10ca617429d0b2d74699000d462532d59816abc55892c6b10c661742d1072974ad900351894cb678f19626af502d56c1ab41d56c2ba40108624ef159816abc4f0c660b430d01ba2d5c640421893bc678ed8a26b3505d26b1ac41d26b5ca4059816abc678e98626f3505d16a2bc42d16a5cb4175a26af15986dabc42a9165cb659632af502a8165cb619672af5309624e9d36a89cdb446a89bdc48659cabd476b89adc4000,0x278df4cf0c33507948d40000a63729c637c368d1e25000a63729c634c36cdd22500298dca715976b8ac531a25ee90da347894000a63729c5f3c37120de500298dca715a7162bc4ed9e63290da34789400298dca713b6798ca531a25ee97619a4cb6a1271ef5000a63729c4ed9e63293db798ca4000ca4859b42e8dca71821793ac434df540c9050003292166d0ba3729c637c902b55e102cb5d1a64003292166d821793ac55892c6b14ab3789c4f6c10615000ca4859b52acde2712416a5cb5f56252ad03692166d0002e8dca71821793ac4f7c903345cd01ba2d5c6400ba3729c569c58af12a9165cb4749ad7290368dca7100821793ac674c5cef532505d16a2bc42d16a5cb40aa45972d2da165cb41726b5ca4b685972d137225ee90f6de6329000,0x2b8df4c3093ad478400ae34c18a06b533d6084ba4009df4b27935c530d5374c9401085e4d714218a06b64408e32dc74bd038400ad306281ad4b27935c53ca0397b85f55226990020ac1ceb14c18a06b52c9e4e314218a06b506e281b50012c9e4d71752489a662482cdf17b05dac1404218a06b5d4922699a62475894f6d1c2290009d306281ad4b27935c53c740b3a85f5522699001306281adc740b3a85a4c6ca31751489a657591e6a100206cdc2714b27935c530e281ed4217935c50b1e4d75004217935c5d45226999614758a6545219e90973b8cd4001306281ad4b27935c71d02cea1ca0397b85f5522699004c18a06b71d02cea14b07938c52481cd7141b8a06d431a8496f5004b27935c7280e5ee16b35927c5284e01ad42c7935d42d6449b3501ac0944f14920735c4d95e126991023cdb4a3201bdc40adc165b24195bd6c2400]
def c13_4 : Holds (lvl 8 13 0 GE L14 L13_4 B13_4 = true) := ⟨by decide +kernel⟩
theorem g13_4 : AllGood 8 36169948434793600 15 13 L13_4 :=
  lvl_sound (by norm_num) geq g14 L13_4 B13_4 c13_4.out
noncomputable def B13_5 : List Nat := [0x1ece252b17b48a39c637d7796384ac4f5e312a50007b3894ac5ed228e710964b28c5500589ed4d9387ca4007b3894ac5ed228e717628a59c6e940c61d5439a78c6084d032d761895ad4001ece252b17b48a39c6e940c61d675cd9a8400796384ac5e9920e71143260bc4194dc629583697ac6084d032d2370b14d4001e58e12b17a64839c4194dc629b70cd348402084d032d792384ac5d8a296717da607569d061db56a500821340cb5d8a296717b23804c550e69e31b70261d540951b2d64d83150a7400792384ac5d0a28e714718c39a4a8dac73508104c23b59d7366a10250c9872d0c93748a4dd6312a59516c2ad409104c23b5043348ed00c93748a477158aa51710048ed7d48a39c45b4692dc4b8426cd947d9384ac4000,0x169c066f1b647c89a5b4d32d4165a944c76d89a4042178abc5b3d94867a418726abc7119ea2750005e4c80572d5c71629a5b1e0548daf50024c80572d491780ac4c40a16f19db045734024c80572d5c71629a4c85e1af11d8256b340932015cb52081cf2d5d8034b74005a7019bc6d91f22696b72a18c5885e2af11829d6ca41085e2af1491780ac6025e93350764cd89a40171c58a69697281ac579d2015cb41872dabc40491780ac561c066f15d7019bc405c71629a4c85e2af12708d3cb42718dabc5c4a32af500c85e2af108712abc481e2cf3500a1ecf3507218dabc400,0x169c066f1ad69d1a2717f39dc42b66f10005a7019bc4e45ec2b15a74689c56a1259f1cdb6068b2d0005a7019bc569d1a271290ab17c561da52b1cd3601cf2d00169c066f15a74689c561da52b13c72d8ba4002701a9bc4ea5219f1297684ac4ea42c5f15c06d149400ea5219f13a90b17c4e45ec2b15c92d16a400a5da12b12971b0ac49c06a6f13c75d049401706a9bc4a1069af17108a9bc4a5a2c6b12ca5d1694005c1aa6f12841a6bc4a4629af1da74689c4d97684ac400a5a2c6b17918b0ac5c422a6f1da7019bc4d971b0ac402871a6bc7704a1ae90b28f62dd0f1cb62e9000]
def c13_5 : Holds (lvl 8 13 0 GE L14 L13_5 B13_5 = true) := ⟨by decide +kernel⟩
theorem g13_5 : AllGood 8 36169948434793600 15 13 L13_5 :=
  lvl_sound (by norm_num) geq g14 L13_5 B13_5 c13_5.out
theorem g13 : AllGood 8 36169948434793600 15 13 L13 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g13_0 g13_1) g13_2) g13_3) g13_4) g13_5)
noncomputable def B12_0 : List Nat := [0x9e79e78e38e3c0123b9a785642400013cf3befbefe00959cd3c2b212000279d34d34f0049ee68e195090004e79e79f80251734e6ca848000c30c3c2039a8b5647124017df78634dbd11c28a0e02fbc31a6dca8e1450705e18d3664af1428380c9ab312785641d802567350eca8280000bef8df4cf0c318ade68e1450700017c6fa678618c5672af14283800237d33c30c91b3a2875641c0036db6de082151db4bc292006db6f041288eda5e14900db7802cf654712a8481bc0168b2a73954246103cd1dab24092c016b32a879541400017c6fa678618c566b2f14283800237d33c30c91b32a875641c002ebaebe0821541b4bda92005d75f04128a0da5ed4900baf802cf724714a84817c0168b9273a54246103cd41ab25892c016b39287a541400046fa67861923704a6f4c838002cb2cbc1042a8b6937524005965e0825145b49ba9200b2f041daa2ca4d149017820f3516c468a48c2079a8b5634125802d67350e4a82800071c71f0410aa2da5cd49000e38f82094516d2e6a4801c7c1076a8b294352403e083cd45b121a923081e6a2d590c4960135bcd41a8a0a002baeb06c89ab4257311c05758364513dcaa188e0ac1b2255d06acc8700d9142f64a8723b0420a5d296cd85005758364153a4ad988e0ac1b2165ec690c8700d9034e84b6723b042249ee950d85015836412dbcd2188e01b2049ee950e4760844d3d92a1b0a006c825b41a7391d8210d36f4486a28c10869b4a57321580328f4516ac61800002fbe37d33c30c26b89a375141c0005f1be99e1861359cac3d0a0e0008df4cf0c3066ce89e15907000db6db782805276d4f0a4801b6dbc140923b6a78524036de030bc151dcaa1206f01462ca9ce5909184813476acf024b0186cca9e2550500005f1be99e1861359acc3d0a0e0008df4cf0c3066cca9e15907000baebaf82805306d4f6a480175d7c14092836a7b52402ebe030bc491dd2a1205f01462e49ce9909184813506acf624b0186ce49e2950500011be99e1860cdb929c5320e000b2cb2f0500a62da8dd49001659782812516d46ea4802cbc170698b2a3452405e0a04d45b11ba92309026a2d58dc496030d9cd3c12a0a0001c71c7c140298b6a735240038e3e0a04945b539a920071f05c1a62ca90d4900f82813516c4e6a48c2409a8b567312580a56f3506c2828009e79c19f26ad0960c47013ce0cf945172a8623827067c95841ab321c033e50c592a1c8ec1702984a5b3614013ce0cf855092b6623827067c598b1a4321c033e0d4212d9c8ec170928ba54361404e0cf84b713486238067c128ba54391d82e135164a86c28019f096d06a0e4760b834dc5121a8a305c1a6d2960c856030a3d145ac98600002f8df4cf0c3096cda5e2850700046fa678618256734f0ac838005d75d7c1472a03698b52400baebe0a3c901b545a920175f01a5e048ee950902f80ad1624e752848c2479a03568b12580d366250f4a8280008df4cf0c304ade54e29907000596597828e5416d270a4800b2cbc147920b6a385240165e0bc3485951a29202f051e682d88e1491848f3416ac7024b01a6cc6a1c95050000e38e3e0a39505b4c1a92001c71f051e482daa0d490038f82f0d2165486a4807c1479a0b62835246123cd05ab41892c056b72a83914140036db60cf135884b6623806db067891c4a5b321c0d833c49620d59a8e019e2472c950e8760bc130252d9c8a006db06781ac495b321c0d833c14e58d21a8e019e0671096ce8760bc3105d2a1c8a01b067812cb9a4351c033c0965caa1d0ec178690425b3a1400cf04b88356723b05e1582e890e45182f0d2094b6642b01a51c4a2d68c3000046fa678618256eb2714c838002cb2cbc1472a80693b524005965e0a3c940351da9200b2f062da500a8dd49017828f3500c476a48c2479a80563b12580d36742f04a82800071c71f051caa01a6cd49000e38f828f2500d566a4801c7c18b69402a7352403e0a3cd403159a923091e6a015acc49602b5bc941d0a0a00175d706789abc254311c02eb833c48de52a190e05c19e249306acd4700cf123784a8743b05e0990296ce45002eb833c0d5e4aa190e05c19e0a6f0690d4700cf032984b6743b05e18ac2950e4500b833c095e4d21a8e019e04af2550e8760bc34d812a1d0a0067825bc1a4391d82f0ad614487228c17869b0a54321580d28f4316a46180001c71c7c1472a8b69035240038e3e0a3c945b501a920071f051e6a2c980d4900f828f3516c406a48c2479a8b560312580ad6f350642828002cb2c19e26ad04b0d47005960cf123694586a380b067891b42ac351c033c4ada0961d0ec17829b4a503614005960cf035692586a380b06781ab429c351c033c14da0ae1d0ec17862b4a5039140160cf025693586a38067825b491c3a1d82f0d3684a07428019e096d0670e8760bc34da5101a8a305e1a6d2940c856034a3d1458a9860001c71c19e26ad094f0470038e12f14496ca7823807067895432abc11c04bc50a5929e30ec1782943a6b05140038e12f05486cb78238070678594b2a3c11c04bc0d2192de30ec178924ba63051400e0cf04b6734982380978124ba53c61d82f134964c60a28025e096cc69318760bc34d9d12028a309e1a6ce9500456034a3d145a8986000051c970da62e81000573b6b96380a392e1b4c5d02000ae76d72c7014725c3698ba04000573b6b96380a392e1b4c5d020009db5cb1c07226ad195cc87000dae58e02f93568cb064380172c701789ac465b321c016380bc4d5e32a190e01c05e26ad18b0d47004f13566ca98238051c970da62e810000573b6b96380a392e1b4c5d020009db5cb1c0721a5ed690c87000dae58e02f8d316b4864380172c7017869cb2a4351c016380bc34de1521a8e01c05e26ad09b0d47004f0d296b478238051c970da62e8100013b6b96380e44d5b92a1b0e001b5cb1c05f26ae0950d87002e58e02f0d3964a8743802c7017869bc2543a1c0380bc34da12e1d0e005e26acc95318700a392e1b4c5d020007df7dfc712039a8b5642400fbefe302091dcd3c29201f7f18104a0e69ed4903f8c082517346ea48c604128b9a735258a1024f75286c28007df7f190048eea5e14900fbf8c80250752f6a481fc640128ba93752463200945d4b9a92c570128ba94361400fbf8c8e24073516a481fc647120b9a3852463238905cd41a92c578120ba64391403f8c8e25013476a48c64712809ab35258af025614c872283191c4a2e680d4962bc095a5301c8a319e0492ea4c14500a392e1b4c5d0200002b9db5cb1c051c970da62e810004edae58e0390cae93566438006d72c7017c65849ab321c00b96380bc31624d59a8e00b1c05e189326acd4700e02f12568d586a38027865439abc11c028e4b86d3174080009db5cb1c072289ed950e47000dae58e02f94516ca872380172c7017892cb6543a1c016380bc495e32a1d0e01c05e196d24b0e87002f144972a78c38051c970da62e81000269a69e389044d1db2a12004d34f1c582ca8e25509009a78e2c1724714a84813c6071a8b293452463038d4594a1a92c5081a7b294361400269a78ea21654712c84804d3c7510b9238a642409e3200d45949ba92319006a2ca5cd4962b80d4594a1b0a004d3c7560b1238a942409e3238d05949c2923191c682ca60d4962bc0c821359d0a013c68b19702a3452463458cb81521a92c57819b02643a1418c8e35165206a4b15e066d0980e8518cf034965260a28051c970da62e8100004edae58e03912ae85566c38006d72c7017c95842ab361c00b96380bc32e21559c8e00b1c05e196f0a90e4700e02f0cb685387438027895431abc61c028e4b86d317408000f3cf3f1c482e6a0d9509001e79f8e2a1655072c84803cfc7150b9283a642407e3020d45c91ba92318106a2e49cd4962840cba5159b0a000f3cfc751082ab39642401e7e3a8844959d321203f1900662e88dd4918c80331744e6a4b15c066128acd85001e7e3ab058941d4a1203f191c682e48e14918c8e34172506a4b15e058128ace45007e3238d40491da923191c6a024acd4962bc0b205159c8a0c6471a8b92035258af033694406c28c6781943a2b0514028e4b86d3174080000c30c3c7123b9a4856024001861e302151dacbc0920030f1810aa0d65ec490078c085516b26e248c6042a8b59731258a1052e94d66228000c30f1900a4ed69e049001878c805306b4f624803c640298b5a37124632014c5ad39892c5702984a6b3114001878c8e5406b31624803c6472a0b593812463239505acc1892c5781904a6b32140078c8e5500b276248c6472a8059b31258af033614c864283191caa2d640c4962bc0cda530190a319e0a50e96c04500a392e1b4c5d020008e38c11a71e88e146c7011c608d38e5470a3638230469c32578a1b1c024d61893c2b58ec412039a8765b14011c608c58f3470a3638230462c39578a1b1c0248e1d143ab58ec416032a8795b1404608c586b2f1436380491c32a8756b1d882c07250f4b628012472094de9ac7620b01cd4392d8a310981e6a0d46c562840b21cd3d90600238c109b2268dd46c7046084d872b0f436380419c3a27856b1d88c20654f12b62808c109b0d661e86c7008338654f0ad63b11840e49e296c50020ce3929c5358ec461039a7825b14622903cd41b0d8ac57016439a8b20c0118212e1b4bc50d8e0104b0e69e15ac76234818943d2d8a00412c79538a6b1d88d206350e4b628c456072a8391b1588d20e25174a61800412c75938a6b1d88d20742f04b628c456079283a1b1588d20ea31744618311581e6a0c86c5623483a9458d186311a41d4a2e84c300a392e1b4c5d0200000ae76d72c7014725c3698ba040013b6b96380e42b3dcd2190e001b5cb1c05f15a2e690c87002e58e02f04d973486a3802c7017826bc9a4351c0380bc155a34e1a8e009e1592e68f04700a392e1b4c5d02000276d72c701c82a7465b391c0036b96380be154232d9c8e005cb1c05e0a71196ce870058e02f05298cb6743807017826b495c3a1c00bc1521cade30e014725c3698ba040009a69a78e25013476ca8480134d3c716802a3b954240269e38b40491dd2a1204f181e462ca8d14918c0f23165486a4b142245eca90d850009a69e3a8c0151dcb2120134f1d460248ee99090278c812316546ea48c640918b2a735258ae123165486c280134f1d5a0048eea5090278c8f22165470a48c647910b2a835258af0c208536742804f1a2e4500a8dd4918d17228054e6a4b15e186c0a50e8506323c8c59501a92c57861b42903a14633c48a5951828a014725c3698ba0400013b6b96380e42cbd9521b0e001b5cb1c05f1662ca90d87002e58e02f04d88b56723802c7017826bc5a4391c0380bc135a2ce1d0e009e1652c68f18700a392e1b4c5d020003cf3cfc712b09a83654240079e7e38ad81541cb21200f3f1c56c24a0e990901f8c094317246ea48c604a18b92735258a1122f74486c28003cf3f1d4600aace59090079f8ea30125674c8480fc640918ba237524632048c5d139a92c570918ba2436140079f8ead002567528480fc647910ba2385246323c885d141a92c578610ba24391401f8c8f23014476a48c6479180a2b35258af0c36144872283191e462e880d4962bc30da5101c8a319e2452e88c14500a392e1b4c5d02000030c30f1c4ace6921580900061878c094476b2f024800c3c604a283597b12401e3025145ac9b892318128a2d65cc496284493dd32188a00030c3c640923b5a781240061e3204941ad3d89200f19024a2d68dc4918c812516b4e624b15c24a2e990c4500061e323c901ad4589200f191e482d68e04918c8f2416b50624b15e18412a6cc85001e323c9402d1d8923191e4a016acc4962bc30d854a190a0c647928b5a031258af0c3695206428c678924ba530114028e4b86d317408001f7df0469bca2385171c03ef8234de151c28b8e07c11a6f095e284c7009357824f0ac63b104ac26a1d94c5003ef82315e4d1c28b8e07c118af255e284c70092379450eac63b105ac0aa1e54c500f82315e2cbc5098e01246f0aa1d58c7620b584943d298a00491bc2537a681d882d61350e4a628c426b09a83517158a10c29734e6418007df0426bc9a375181c0f82135e4ac3d098e01066f289e158c76230d8153c4a98a01f0426bc5987a131c020cde153c2b18ec461b09278a531400833784a714ce3b1186c269e094c5188a5613506c2e2b15c1852e6a0c83003e084b78d2f1426380412bc9a785631d88d360250f4a6280104af254e299c76234d80d439298a3115ac0aa0e45c56234b80d459298600104af164e299c76234d850bc1298a3115ac24a0e85c56234b828c5951860c456b09a832171588d2e0b51624618c469705a8b2130c028e4b86d31740800009db5cb1c072096d269cd87000dae58e02f84b693506c380172c7017825c49ab361c016380bc12de4d21b0e01c05e096d1a70e87002f04b693478c38051c970da62e810001e79e7e38945cd01ab212003cf3f1c5a2ca80d65090079f8e2d172406b48480fc6079a8b12345246303cd458921a92c5089a7b1243614001e79f8ea3165406d284803cfc7518b92036a42407e3204d45891ba92319026a2c49cd4962b84d458921b0a003cfc7568b12039a42407e323cd05891c2923191e682c4a0d4962bc34820959d0a00fc6479a80123b5246323cd400959a92c57869b01243a1418c8f35162406a4b15e1a6d0480e8518cf134962460a28051c970da62e8100001861878e24973470ca0480030c3c7164b2a38950240061e38b25c91c5281200f181d6a2ca4d04918c0eb516528624b142269ec990c450001861e3b0a4151dca8120030f1d852248ee94090078ce0b3165468248c670598b2a431258ae135164c862280030f1da52048ee94090078cf0b2165468248c678590b2a431258af0d208556622800f162da5c0a8d04918b16d2e0548624b15e1a6c0a90c4506323cd459281892c57869b41a03214633c4d25929808a014725c3698ba040009a698234dbd1642898e0134c11a6dcab2144c702608d3664b9142e38049ab312c85671d882567340ecb0280134c118ade6b2144c702608c5672b9142e380491b3a2c75681d882d66540f2b02804c118acd672285c70092366558ead03b105ace481e960500248dc12e3d318ec416b39a072581462135bcd01a8c0ac508694b1a7320c0026982135c4d63a898e04c109ace571e860700833674590ace3b1186cca82255c5009821359ace3d0c0e01066ccab2159c76230d9c90452b8a00419b725c8a631d88c36734104ae28c452b79a03618158ae0d29635064180130425b369c8a171c020959cd642b38ec469b31207a5814008256f2b914c63b11a6cc681c9605188ad6e54072302b15e1a42c690c830008256eb3914c63b11a6ce842095c5188ad6f24074302b15e1a5006acc830622b5bcd0190c0ac469785a0b1230c6234bc2d0590986014725c3698ba0400001861878e25173486ca0480030c3c7168b2a43950240061e38b45c921d281200f181e6a2d48d04918c0f3516a48624b1421a6d289cc450001861e3a8c59521cb0120030f1d462e490e98090078c813516a46e248c6409a8b52731258ae0d36945062280030f1d5a2c490ea4090078c8f3416a470248c6479a0b52831258af0d209456622800f191e6a0148ec4918c8f3500a56624b15e1a6c2890c45065d4c3b2a190812c57869b4a10321462bc34da511808a014725c3698ba0400079e78234dbd11e28c0e00f3c11a6dca8f1460701e08d3664af943038049ab3127c5681d8825673500cae2800f3c118ade68f1460701e08c5672af9430380491b3a28c5671d882d6655012ae2803c118acd65f2860700923665518ace3b105ace4a0295c500248dc129e5338ec416b39a802571462135bcd402898ac504a678913b20c001e782135c4d1e28b8e03c109ace563285c7008336744f8ad03b1186cca9c25605007821359acc650b8e01066cca9f15a076230d9c93852c0a00419b7253ca681d88c36734e04b028c452b79a80613158a614cf1229641800f0425b3697ca181c020959cd3e2b40ec469b31280a5714008256f2a794d03b11a6cc6a0095c5188ad6e55012262b14d2982245ec830008256eb2794d03b11a6ce85c09605188ad6f25014262b14d299c2462c830622b5bcd401098ac425b769801a30c6212dbb4c050986014725c3698ba040000618608d36f4470a383800c30469b72a3851c1c018234d992bc50e0e0126acc49e15b07620959cd43b280a000c30462b79a3851c1c01823159cabc50e0e01246ce8a1d5b07620b599543ca80a0030462b35978a1c1c0248d99543ab60ec416b39287a501400923704a6f4d83b105ace6a1c94051884d6f3506a202b0c651e962c9803000186084d71346ea3838030426b39587a1c1c020cd9d13c2b60ec461b32a7895014006084d66b30f438380419b32a7856c1d88c36724f14a02801066dc94e29b076230d9cd3c1280a3114ade6a0d840561b0a3d2c594806000c1096cda5e28707008256734f0ad83b11a6cc4a1e9405002095bca9c5360ec469b31a8725014622b5b9541c880ac36947158b2a00c065d4c3b2a19080ec469b3a17825014622b5bc941d080ac36947a18b2500c197530eca864202b0da51e962c4803197530eca8642018051c970da62e8100065d4c3b2a190802000]
def c12_0 : Holds (lvl 8 12 5 GE L13 L12_0 B12_0 = true) := ⟨by decide +kernel⟩
theorem g12_0 : AllGood 8 36169948434793600 15 12 L12_0 :=
  lvl_sound (by norm_num) geq g13 L12_0 B12_0 c12_0.out
noncomputable def B12_1 : List Nat := [0x5f5ced8e312cd5a017d73b638c4b3568017d73b638c4b356805f5ced8e312cd5a0017d73b638c4b356805f5ced8e312cd5a005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b35680017d73b638c4b356805f5ced8e312cd5a005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b3568005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b3568013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b35680471c71e4d0a935a011c71e350a94da0471e2d0b14da11e150b2cda60d132cda011c71e348a955a0471e2c8b155a11e148b2d5a60c932d5a0471e2b0c955a11e130cad5a60b14ad5a11e128cb55a60a94b55a6092b4d5a011c71b60cd12da0471ae0cd135a11960cd2b5a0e14d2b5a0471ae0b514da11960b52cda0e1352cda11960ad34da0e12d34da0e29534da0471ae0b4955a11960b4ad5a0e134ad5a11960acb55a0e12cb55a0e294b55a11960ab4d5a0e12b4d5a0e2934d5a0e312cd5a00017d73b638c4b356805f5ced8e312cd5a005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b3568005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b3568013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b356803efbefe4d0a935a00fbefe350a94da03efe2d0b14da0fe150b2cda60d132cda00fbefe348a955a03efe2c8b155a0fe148b2d5a60c932d5a03efe2b0c955a0fe130cad5a60b14ad5a0fe128cb55a60a94b55a6092b4d5a00fbefb60cd12da03efae0cd135a0f960cd2b5a0e14d2b5a03efae0b514da0f960b52cda0e1352cda0f960ad34da0e12d34da0e29534da03efae0b4955a0f960b4ad5a0e134ad5a0f960acb55a0e12cb55a0e294b55a0f960ab4d5a0e12b4d5a0e2934d5a0e312cd5a0005f5ced8e312cd5a013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b3568013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b35680269a69e4d0a935a009a69e350a94da0269e2d0b14da09e150b2cda60d132cda009a69e348a955a0269e2c8b155a09e148b2d5a60c932d5a0269e2b0c955a09e130cad5a60b14ad5a09e128cb55a60a94b55a6092b4d5a009a69b60cd12da0269ae0cd135a09960cd2b5a0e14d2b5a0269ae0b514da09960b52cda0e1352cda09960ad34da0e12d34da0e29534da0269ae0b4955a09960b4ad5a0e134ad5a09960acb55a0e12cb55a0e294b55a09960ab4d5a0e12b4d5a0e2934d5a0e312cd5a0013b6b978344cb368036b978324cb5680b9782c52b5681782a52d569824ad3568036b9638534ad680b96384d4b36816384b4d36838a54d3680b96384d2b56816384b2d56838a52d56816384ad356838a4d356838c4b356801e79e7e4d0a935a0079e7e350a94da01e7e2d0b14da07e150b2cda60d132cda0079e7e348a955a01e7e2c8b155a07e148b2d5a60c932d5a01e7e2b0c955a07e130cad5a60b14ad5a07e128cb55a60a94b55a6092b4d5a0079e7b60cd12da01e7ae0cd135a07960cd2b5a0e14d2b5a01e7ae0b514da07960b52cda0e1352cda07960ad34da0e12d34da0e29534da01e7ae0b4955a07960b4ad5a0e134ad5a07960acb55a0e12cb55a0e294b55a07960ab4d5a0e12b4d5a0e2934d5a0e312cd5a00061861e4d0a935a001861e350a94da0061e2d0b14da01e150b2cda60d132cda001861e348a955a0061e2c8b155a01e148b2d5a60c932d5a0061e2b0c955a01e130cad5a60b14ad5a01e128cb55a60a94b55a6092b4d5a001861b60cd12da0061ae0cd135a01960cd2b5a0e14d2b5a0061ae0b514da01960b52cda0e1352cda01960ad34da0e12d34da0e29534da0061ae0b4955a01960b4ad5a0e134ad5a01960acb55a0e12cb55a0e294b55a01960ab4d5a0e12b4d5a0e2934d5a0e312cd5a00268e4b80d31740800]
def c12_1 : Holds (lvl 8 12 5 GE L13 L12_1 B12_1 = true) := ⟨by decide +kernel⟩
theorem g12_1 : AllGood 8 36169948434793600 15 12 L12_1 :=
  lvl_sound (by norm_num) geq g13 L12_1 B12_1 c12_1.out
noncomputable def B12_2 : List Nat := [0x17de3d73b6582b6d348005e3d73b6582b6d348015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d20005e3d73b6582b6d348015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d20015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d2005f7df78b612cd5a017df7de2d84b356805f7df9362a4d4817df8d62a53485f8b62c53498562cb34817ded83364b485eb83364d4858336ad485eb82d65348582d6b348582b6d3480005e3d73b6582b6d348015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d20015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d2005f7df78b612cd5a017df7de2d84b356805f7df9362a4d4817df8d62a53485f8b62c53498562cb34817ded83364b485eb83364d4858336ad485eb82d65348582d6b348582b6d3480015cedae5df624b2d588005f7df7de3de0017df7e158b2cd205f7960cdab5217960b5acd2160adb4d2005f7df78b612cd5a017df7de2d84b356805f7df9362a4d4817df8d62a53485f8b62c53498562cb34817ded83364b485eb83364d4858336ad485eb82d65348582d6b348582b6d348005f7df78b612cd5a017df7de2d84b356805f7df9362a4d4817df8d62a53485f8b62c53498562cb34817ded83364b485eb83364d4858336ad485eb82d65348582d6b348582b6d348017df7df7df624b2d588005f7de2b854d36817de2b852d5685e2b84d35682d84b3568009a392e034c5d021c7869b3a5402141e34a3d145a8806000,0x2b9db5cb1ec495a6b1000ae76d72c7b12596ac4000b1eb9f16c4a699000ae76d72c7b12596ac4000b1eb9f16c4a699002fae76c72c95a6900b2134780561da4ae95876a2b9561e68ad96879a2b54b25b196ac400161da46e95876a1b9561e686d96879a1b54715b296ac400278569ab49e165aadc5b1269a409e169a6dc5b126a94c5b129a64000ae76d72c7b12596ac4000b1eb9f16c4a699002fae76c72c95a6900b21374805611a4ae95846a2b9561268ad96849a2b54b25b196ac4001611a46e95846a1b95612686d96849a1b54715b296ac400248569ab492165aadc5b1269a4092169a6dc5b126a94c5b129a64002fae76c72c95a6900b2147380560da4ae95836a2b9560e68ad96839a2b54b25b196ac400160da46e95836a1b9560e686d96839a1b54715b296ac400238569ab48e165aadc5b1269a408e169a6dc5b126a94c5b129a6400befbefbefb12596ac4002fbefc216b59a40bef1cb2956a42f1cb2659a41cb2569a402fbefbcb056da6900befbc7096da690238f26c495a908f1ac49669316c49a6908f1ac496a5316c49aa5316c4a69900befbefc9b1256a402fbefc6b1259a40befc5b1269a43085ad66902fbefc6b125a940befc5b126a94072ca55a90befc5b129a64072c99669072c95a690000ae76d72c7b12596ac4000b1eb9f16c4a699002fae76c72c95a6900b213847055d1a4ae95746a2b955d268ad96749a2b54b25b196ac40015d1a46e95746a1b955d2686d96749a1b54715b296ac400247569ab491d65aadc5b1269a4091d69a6dc5b126a94c5b129a64002fae76c72c95a6900b214837055cda4ae95736a2b955ce68ad96739a2b54b25b196ac40015cda46e95736a1b955ce686d96739a1b54715b296ac400237569ab48dd65aadc5b1269a408dd69a6dc5b126a94c5b129a6400befbefbefb12596ac4002fbefc216b59a40bef1cb2956a42f1cb2659a41cb2569a402fbefbcb056da6900befbc7096da6901f7f26c495a907f1ac49669316c49a6907f1ac496a5316c49aa5316c4a69900befbefc9b1256a402fbefc6b1259a40befc5b1269a43085ad66902fbefc6b125a940befc5b126a94072ca55a90befc5b129a64072c99669072c95a690002fae76c72c95a6900b2178340550da4ae95436a2b9550e68ad96439a2b54b25b196ac400150da46e95436a1b9550e686d96439a1b54715b296ac400234569ab48d165aadc5b1269a408d169a6dc5b126a94c5b129a6400befbefbefb12596ac4002fbefc216b59a40bef1cb2956a42f1cb2659a41cb2569a402fbefbcb056da6900befbc7096da690134f26c495a904f1ac49669316c49a6904f1ac496a5316c49aa5316c4a69900befbefc9b1256a402fbefc6b1259a40befc5b1269a43085ad66902fbefc6b125a940befc5b126a94072ca55a90befc5b129a64072c99669072c95a69000befbefbefb12596ac4002fbefc216b59a40bef1cb2956a42f1cb2659a41cb2569a402fbefbcb056da6900befbc7096da6900f3f26c495a903f1ac49669316c49a6903f1ac496a5316c49aa5316c4a69900befbefc9b1256a402fbefc6b1259a40befc5b1269a43085ad66902fbefc6b125a940befc5b126a94072ca55a90befc5b129a64072c99669072c95a6900030c3befc5b1269a4000c3bef1b92c56a4003bef1b62c59a40bef1b52c69a42fbec4965ab100005b129a6416c49aa506b125a970856da690016c49a6906b1259a472ca55a9009b1256a472c99669072c95a6900bc71e1a6ce950085038f0d3674a08428711e6a2d580c8901e2b5bcd421080a000]
def c12_2 : Holds (lvl 8 12 5 GE L13 L12_2 B12_2 = true) := ⟨by decide +kernel⟩
theorem g12_2 : AllGood 8 36169948434793600 15 12 L12_2 :=
  lvl_sound (by norm_num) geq g13 L12_2 B12_2 c12_2.out
noncomputable def B12_3 : List Nat := [0xae76d72c70c306d8966b10002b9db5cb1c36109a25c4000ae76c72c95a69002b9db5cb1c36109a25c4000ae76c72c95a69000c30c30c3014725c3698ba04000b963b604d092a0015268f168531a3c5a58e1e00a9a133c54d9e0070f0054d0a9e1a6cf007802a6852f14d6781b625ac94000963478b4b1c3c021345678a9b3c00e1e0109a2d3c34d9e00f0084d165e29acf036c4b3948016387804a682cf15367801c3cb9a3465781203c01e5cd1a313c2881e06e495b290072c95a69000ae76d72c70d842689710002b9db1cb2569a40030c30c30c051c970da62e810002e58ed813424a800549ba45a14c6e91696387802a6e4c913567801c3c0153729486ab3c01e00a9b95244b59e06d896b25000258dd22d2c70f0084dd59226acf0038780426eb290d567803c021375a4896b3c0db12ce520058e1e0129b8b244d59e0070f2e68dd8920540f00797346eca90420781b9256ca401cb2569a4000c30c30c3014725c3698ba04000b963b604d092a001528e716853239c5a58e1e00a9b93424d59e0070f0054dca611aacf007802a6e55092d6781b625ac94000964738b4b1c3c0213756849ab3c00e1e0109bacc23559e00f0084dd6a125acf036c4b3948016387804a6e2d093567801c3cb9a3762841503c01e5cd1bb2c21081e06e495b290072c95a69000c30efbef014725c3698ba040017de1878b624d348078b624d5298b62534c805e1878562ad348078562ad5298562b34c801878364ad348078364ad5298364b34c83604d092a0018618780ad2254807804d22b49802d24b480061860d8b22548060d8522b480d8324b480186138ac2548061384c2b481382c4b480e592b4d200dc12b4d2187662408caf13586803b3120469785ac3459890234bc52e1a0a92c15640030ecc981055e2a70d007662c0852f0b5868b316042978a5c3414c582b280181b15a0cbc52e1a00d8ad065e16b0d65b49bd0c22901600362b415789ac3596d26f4b0824058cb6937a5842102d402d24b880018766c4082af13586803b3620419785ac3459b1020cbc52e1a0962c15a400c0c5ad0a5e2970d0062d6852f0b586b2e58e285d1480b001935a0abc54e1acb9638a5741202c65cb1c52ba108169016a25c40030312b46978a5c3401895a34bc2d61acb9a3761845202c0062568caf13586b2e68dd9610480b197346ecb0842059806689710072c95a690000ae76d72c70d842689710002b9db1cb2569a40030c30c30c051c970da62e810002e58ed813424a800549c23da14c708f696387802ae64c913567801c3c015732a4869b3c01e00ab995244b59e06d896b25000258e11ed2c70f0085cd59226acf003878042e6b490d367803c021735a4896b3c0db12ce520058e1e012b98b244d59e0070f2e69cd9520480f0079734e6ca90420781b9256ca401cb2569a4000c30c30c3014725c3698ba04000b963b604d092a00152906f6853241bda58e1e00ab9934254d9e0070f0055ccaa11a6cf007802ae653094d6781b625ac94000964837b4b1c3c021735684a9b3c00e1e010b9ad4234d9e00f0085cd66129acf036c4b3948016387804ae62d095367801c3cb9a7365841203c01e5cd39b1422881e06e495b290072c95a69000c30efbef014725c3698ba040017de1878b624d348078b624d5298b62534c805e1878562ad348078562ad5298562b34c801878364ad348078364ad5298364b34c83604d092a0018618780ad2254807804d22b49802d24b480061860d8b22548060d8522b480d8324b480186138ac2548061384c2b481382c4b480e592b4d200db92b4d2187662480caf13586803b3124069785ac34598920353c4ae1a0a92c15640030ecc590095e26b0d007664c8034f0b3868b316402a7895c3414c582b280181b1258d3c4ae1a00d892c65e16b0d65b4c1d0ba29016003624b15789ac3596d3074ae824058cb6983a5742102d402d24b880018766c4802af13586803b3624019785ac3459b1200d3c4ae1a0962c15a400c0c592ca9e2570d0064c9634f0b386b2e59ce8611480b0018b2592bc4d61acb9673a5841202c65cb39d2c2108169016a25c400303124b6a7895c34018925b4bc2d61acb9a8361745202c0062496caf13586b2e6a0d95d0480b1973506cae842059806689710072c95a69000030c30c30c051c970da62e810002e58ed813424a80054bc1a5a14cf069696387802af04c693567801c3c015782a3469b3c01e00abc151a4b59e06d896b25000259e0d2d2c70f0085e158d26acf003878042f0b468d367803c021785a3496b3c0db12ce520058e1e012bc0b1a4d59e0070f2e69e194d0480f00797530eca86420781b9256ca401cb2569a40030c3befbc051c970da62e810005f7861e2d8934d201e2d89354a62d894d32017861e158ab4d201e158ab54a6158acd320061e0d92b4d201e0d92b54a60d92cd320d813424a80061861e02b4895201e01348ad2600b492d20018618362c895201836148ad20360c92d2006184e2b09520184e130ad204e0b12d203964ad34803684ad34861d98923b2844d61a00ecc491da821670d166248ed4112b8682a4b0559000c3b3164725089ac3401d993238c842d61a2cc591ca822570d053160aca00606c48e35712b8680362471ab859c3596d30f4268a405800d891c56e26b0d65b4c3d29a0901632da61e94d0840b500b492e200061d9b1238a844d61a00ecd891c6821670d166c48e34112b868258b05690030316472ab895c340193238cdc2d61acb9678a1345202c0062c8e4b713586b2e59e294d0480b1972cf14a684205a405a8971000c0c491daae2570d006248ed570b386b2e6a1d84d1480b0018923b2dc4d61acb9a8765341202c65cd43b29a108166019a25c401cb2569a400030c3befbc051c970da62e810005f7861e2d8934d201e2d89354a62d894d32017861e158ab4d201e158ab54a6158acd320061e0d92b4d201e0d92b54a60d92cd320d813424a80061861e02b4895201e01348ad2600b492d20018618362c895201836148ad20360c92d2006184e2b09520184e130ad204e0b12d203964ad34803664ad348619dcd23b2c60901a00cee691d8a31440d077348ec5182a0682a4b0559000c33b9647a58c12034019dd323c8c62901a0ee591e8a30540d053160aca00660a48e35192d6683052471a8c69b3596d2e943064a0580c1491c5a326acd65b4ba51418a81632da5d28a0d440b500b492e2000619db523cac60901a00ceda91e4a31440d076d48f25182a068258b05690033015472a8c96b341812a38cc63559acb9678a1432502c0602a8e4d193566b2e59e2890c540b1972cf14486a205a405a8971000cc0491d6a325acd060248eb518d366b2e69e1850c940b065d4c3b2a19081acb9a7862431502c65d4c3b2a1908166019a25c401cb2569a4000c30c3c016925a40030c306c1925a400c309c1625a42fbc6d4b1a690bc6c971a690ac571a69014725c3698ba0400178e3c34d9d2a010a071e1a6ce9410850e23cd45ab0191201c7869b0a534214388f3500ad664481c479a80563b224d813424a800624f0d2074a97828127069b3a548c1424813476acf184804821a6ce951f050903cd1dab246120480e6a2d591f090e592b4d2018095baca45360e000]
def c12_3 : Holds (lvl 8 12 5 GE L13 L12_3 B12_3 = true) := ⟨by decide +kernel⟩
theorem g12_3 : AllGood 8 36169948434793600 15 12 L12_3 :=
  lvl_sound (by norm_num) geq g13 L12_3 B12_3 c12_3.out
noncomputable def B12_4 : List Nat := [0x17d73b6b963d892cb562000573b6b963d892cb5620003d73b6582b6d34800573b6b977de0015cedae58f624b2d5880015cedae58f624b2d588000e38e38e3895acb56200050ead356943acb55a50ed2b56e158b2cd20143ad34da50ed4b36960cdab52050f34ad6960b5acd2160adb4d2000573b6b977de0015cedae58f624b2d5880015cedae58f624b2d588000e38e38e3895acb562000508ad3569422cb55a508d2b56e158b2cd201422d34da508d4b36960cdab52050934ad6960b5acd2160adb4d20017d73b62d84b356805f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a005f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a0038e38f824b2d56805f7de2b854d36817de2b852d5685e2b84d35682d84b356800b412cd5a2b04d3568942b4d5b9362a4d4802b052d568942cb55b8d62a534809434ad5b8b62c53498562cb34802b054d368942d34dad83364b48094352cdab83364d4858336ad480944d2b5ab82d65348582d6b348582b6d348000573b6b977de0015cedae58f624b2d5880015cedae58f624b2d588000e38e38e3895acb5620004e8ad35693a2cb55a4e8d2b56e158b2cd2013a2d34da4e8d4b36960cdab5204e934ad6960b5acd2160adb4d20017d73b62d84b356805f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a005f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a0038e38f824b2d56805f7de2b854d36817de2b852d5685e2b84d35682d84b356800b392cd5a2ae4d356893ab4d5b9362a4d4802ae52d56893acb55b8d62a5348093b4ad5b8b62c53498562cb34802ae54d36893ad34dad83364b48093b52cdab83364d4858336ad48093cd2b5ab82d65348582d6b348582b6d3480017d73b62d84b356805f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a005f7df7de3d892cb5620017df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a0038e38f824b2d56805f7de2b854d36817de2b852d5685e2b84d35682d84b356800a312cd5a28a4d3568922b4d5b9362a4d48028a52d568922cb55b8d62a534809234ad5b8b62c53498562cb348028a54d368922d34dad83364b48092352cdab83364d4858336ad480924d2b5ab82d65348582d6b348582b6d348005f7df78ae1534da05f78ae14b55a178ae134d5a0b612cd5a017df7df7e158b2cd2005f7df78dc962b52017df78db162cd205f78da9634d2178d92e34d25f624b2d588005f7de25934ad6817de258d4b3685e258b4d3682b854d36817de258d2b5685e258b2d5682b852d5685e258ad35682b84d35682d84b3568017df7df7e158b2cd2005f7df78dc962b52017df78db162cd205f78da9634d2178d92e34d25f624b2d588005f7de25934ad6817de258d4b3685e258b4d3682b854d36817de258d2b5685e258b2d5682b852d5685e258ad35682b84d35682d84b3568009a392e034c5d02607825b31a4c91c2e3c34d9d12008a000]
def c12_4 : Holds (lvl 8 12 5 GE L13 L12_4 B12_4 = true) := ⟨by decide +kernel⟩
theorem g12_4 : AllGood 8 36169948434793600 15 12 L12_4 :=
  lvl_sound (by norm_num) geq g13 L12_4 B12_4 c12_4.out
noncomputable def B12_5 : List Nat := [0x2b9db5cb1ec495a6b10521bc69a400beb9db1cb2569a400f3cf3cb1ec4965ab1000ae76c72c95a6900030c30cb1ec4965ab1000ae76c72c95a69001cb2cb6309a2c140071c76309a1c240278569ab49e165aada036912c409e169a6d9036a12c46039a12c4000beb9db1cb2569a400f3cf3cb1ec4965ab1000ae76c72c95a6900030c30cb1ec4965ab1000ae76c72c95a69001cb2cb6309a2c140071c76309a1c240248569ab492165aada036912c4092169a6d9036a12c46039a12c4002fae76c72c95a69003cf3cb1f16c49a69000f3cb1c6e4b15a9003cb1c6d8b166900b1c6d4b1a6902c7b12596ac4000d6c4a69935b126a94dac496a5c216b59a4035b1269a4dac496691cb2956a40e6c495a91cb2659a41cb2569a4000c30c30f16c49a6900030c30c6e4b15a9000c30c6d8b16690030c6d4b1a6902c7b12596ac400016c4a69905b126a941ac496a5c216b59a4005b1269a41ac496691cb2956a4026c495a91cb2659a41cb2569a40072cb2cb056da69001c71c7096da69020851c0f101b82569a46e0996691ef0941e6a1058cf019356e4b082c67a0851c0f1001b82956a47bc5a0729841633c0652dbc9420b19e8214703c401ef0a81e561058cf0192b6e55082c67a0851c0f10c216b59a408216b59a47bc95072a841633c06155bcac20b19e8214703c401ef2941e4a1058cf018b56e53082c67a0851c0f101cb2956a407bc9a0725841633c0612dbcd420b19e8214703c4072c99669072c95a690000beb9db1cb2569a400f3cf3cb1ec4965ab1000ae76c72c95a6900030c30cb1ec4965ab1000ae76c72c95a69001cb2cb6309a2c140071c76309a1c240247569ab491d65aada036912c4091d69a6d9036a12c46039a12c4002fae76c72c95a69003cf3cb1f16c49a69000f3cb1c6e4b15a9003cb1c6d8b166900b1c6d4b1a6902c7b12596ac4000d6c4a69935b126a94dac496a5c216b59a4035b1269a4dac496691cb2956a40e6c495a91cb2659a41cb2569a4000c30c30f16c49a6900030c30c6e4b15a9000c30c6d8b16690030c6d4b1a6902c7b12596ac400016c4a69905b126a941ac496a5c216b59a4005b1269a41ac496691cb2956a4026c495a91cb2659a41cb2569a40072cb2cb056da69001c71c7096da6901c85200f101b72569a46dc996691c3269ec961184cf01934f64b082c679c85200f1001b72956a470ca57b92846133c0652bdc9420b19e7214803c401c3255ecaa1184cf0192af655082c679c85200f10c216b59a407216b59a470c2a7b95846133c06153dcac20b19e7214803c401c3169eca61184cf018b4f653082c679c85200f101cb2956a4070c257b9a846133c0612bdcd420b19e7214803c4072c99669072c95a690002fae76c72c95a69003cf3cb1f16c49a69000f3cb1c6e4b15a9003cb1c6d8b166900b1c6d4b1a6902c7b12596ac4000d6c4a69935b126a94dac496a5c216b59a4035b1269a4dac496691cb2956a40e6c495a91cb2659a41cb2569a4000c30c30f16c49a6900030c30c6e4b15a9000c30c6d8b16690030c6d4b1a6902c7b12596ac400016c4a69905b126a941ac496a5c216b59a4005b1269a41ac496691cb2956a4026c495a91cb2659a41cb2569a40072cb2cb056da69001c71c7096da6901085e00f101b42569a46d0996691c3269e096d184cf1784af13408c2679085e00f1001b42956a470ca57892b46133c5e2d3c14823099e4217803c401c3255e0aad184cf17854f12a08c2679085e00f10c216b59a404216b59a470c2a7895b46133c5e4abc15023099e4217803c401c3169e0a6d184cf1794af12408c2679085e00f101cb2956a4070c25789ab46133c5e4d3c12823099e4217803c4072c99669072c95a69000befbefbefb12596ac40014c1a44a95306a12954c2684991cb2569a400f3cfbefc5b1269a4003cfbef1b92c56a400fbef1b62c59a40bef1b52c69a42f1b25c69a42b15c69a6c4965ab100035b129a64d6c49aa536b125a970856da6900d6c49a6936b1259a472ca55a9039b1256a472c99669072c95a6900030c3befc5b1269a4000c3bef1b92c56a4003bef1b62c59a40bef1b52c69a42f1b25c69a42b15c69a6c4965ab100005b129a6416c49aa506b125a970856da690016c49a6906b1259a472ca55a9009b1256a472c99669072c95a6900134725c0698ba04c0f04b663499238607825b319c4a1c842f007882e23cd45b101892000,0x2baebaebbc00aebaef02baef0aef2fac6ac95a71000aebaebaebaef0002baebaebaef000aebaebaef0032e810de102baebaebaef000aebaebaef001f02acd210aebaebaef001302acde10f02ad1e100aebaebaebaef0002baebaebaef000aebaebaef0032e8549a502baebaebaef000aebaebaef001b06ac9650aebaebaef001706ac9a50b06ad5a500a1d5a6ad284569ab4a0d5a6adcba0437840274569ab49cd5a6ad7c0ab3484090d5a6ad4c0ab37843c0ab478408df4cf02ad1e100d951e2ad365487ab4d95e12ad3c0ab478400d891e2ad362487ab4d89e12ad3c0ab478406c1ab25940d491e2ad352487ab4d49e12ad3c0ab478405c1ab26942c1ab569400]
def c12_5 : Holds (lvl 8 12 5 GE L13 L12_5 B12_5 = true) := ⟨by decide +kernel⟩
theorem g12_5 : AllGood 8 36169948434793600 15 12 L12_5 :=
  lvl_sound (by norm_num) geq g13 L12_5 B12_5 c12_5.out
noncomputable def B12_6 : List Nat := [0x279e7beba30bc478400b03295616c0d649856ef1b06ac96502c0da49455ef1706ac9a502ef0b06ad5a52fac6ac95a7101ba2c5694001e76d72c1ab5694006e80de119db5cb06ad5a50006e80d21d9db5cb06ad5a500bebc30ab4784062895a6d18a2659b462958a6dcba152694018a2956b4629649ad6c1ab25940629a496d5c1ab26942c1ab56940006e80d1e19db5cb06ad5a500bebc30ab487405e895a6d17a2659b45e958a6dcba152694017a2956b45e9649ad6c1ab259405e9a496d5c1ab26942c1ab569400bebc30ab7844052895a6d14a2659b452958a6dcba152694014a2956b4529649ad6c1ab25940529a496d5c1ab26942c1ab569400f02ad1e1aeb46578bca42b49578bca449678bca40aeb46578acb42b49578acb449678acb40ee811e310001e76d72c1ab5694006e80de119db5cb06ad5a50006e80d21d9db5cb06ad5a500bebc30ab4784062895a6d18a2659b462958a6dcba152694018a2956b4629649ad6c1ab25940629a496d5c1ab26942c1ab56940006e80d1e19db5cb06ad5a500bebc30ab487405e895a6d17a2659b45e958a6dcba152694017a2956b45e9649ad6c1ab259405e9a496d5c1ab26942c1ab569400bebc30ab7844052895a6d14a2659b452958a6dcba152694014a2956b4529649ad6c1ab25940529a496d5c1ab26942c1ab56940030ead1e1aeb46578bca42b49578bca449678bca40aeb46578acb42b49578acb449678acb402e8d1e3100079db5cb06ad5a5001ba037844a1d5a6ad287596ab4a1da56ad2c1ab5694001ba034874a115a6ad284596ab4a11a56ad2c1ab5694032e80d1e101ba0347849d15a6ad274596ab49d1a56ad2c1ab5694032e80d21d32e80de1100,0x1195e2ae576548ab967bf28c2d1e10af2c0e91e12bcb03a4784ca30b47840086547ab967bf28c2d21d0af2c0e921d2bcb03a4874ca30b4874027bf28c2de110af2c0e9e112bcb03a7844ca30b78440bebaeb46578abc402b0ca3b47840a3bc47842b0cb3a47843b0ac47840ba3c4786ce811e31282cd1e310008df4cf0ebbc0003be37f28c2de11000fae37f2c0e9e11003b12a56942886d5a597456ab866115aadd98756ab46bb3a0748c4a0b3748c40002f8df4ef0a3bc478400befbefbebb3a0748c40032886d6590aebaebaeba0b3748c40032c4a965932e849659cb12a5964ca21b596402f8df4ef0a3bc478400befbefbebb3a0748c40032886da550aebaebaeba0b3748c40032c4a9a5532e849a55cb12a6954ca21b69540ac728ad5a5072ca95a5aeb57469abc42b58469abc458769abc402f1ca2b56941a2bc56942b1cb2a56942b1ac56941ba2c5696ca855a71286c95a71000,0x2945e1a6da617859b4a1d5866d2cbac32886d5a5009e776548ab94a11586a51842569a461099669ca21b5694002776538ab94a0d586a51832569a460c99669ca21b569400acb0c27834a42b2e2881cd310acec12a31d238ef290a4e159c05104779485306ace0288ca21b5694000279e1951eae5274561a945d095a691742659a72886d5a50009e194deae5273561a945cc95a691732659a72886d5a5002b2c309e0d290acb7a20834c42b3b04a7c847dfbca4923865701440fde524941b2b80a232886d5a5000050d58a690eb2baeb98756abc402bcb03a7844ba40c783400eb2baeb98756abc402bbca037844ba30c78442b0c30e158d2b09002c30e61d5aaf1000a9e0d310aeb60c72584a9b312c0638d6f3508a4028289e0d310a0b3478c400237d33c3aeb0008df0a21b5696b2cd1e01000cb2cb2cbac00133c2886d5a52cbac0bacac289e0d3100002886d5a52871956b4194dd2290654738a63bca829345670144000ca708f4832a41bd2fe5d4c3b2a19082202b2cd1e01000bacaf2c4a965902875916b4a01645ad284591a64a0d64699acec12a31d0009c1645ad274591a649cd64699acec129f2100ada1d66af12b2cd1e01002cb2efbeb143592ca40032e849659cb12a596432886d65900bacaf2c4a9a5502876915b4a01a456d284691a54a0da4695acec12a31d0009c1a456d274691a549cda4695acec129f2100ad61da6af12b2cd1e01002cb2efbeb143692ca40032e849a55cb12a695432886da550ac728ad5a52b2b1ac5694072ca95a52ebad50da4b2902bad50da4b29058769abc401cb2a56946896da71030a85966d1ca2b56941ba2c5696ca855a7101a2bc569400]
def c12_6 : Holds (lvl 8 12 5 GE L13 L12_6 B12_6 = true) := ⟨by decide +kernel⟩
theorem g12_6 : AllGood 8 36169948434793600 15 12 L12_6 :=
  lvl_sound (by norm_num) geq g13 L12_6 B12_6 c12_6.out
noncomputable def B12_7 : List Nat := [0xa1d5a6ad284569ab67274893ab47ac674893ab55d224eadcba12569400beb0ca3847b432e80d1e100274569ab67284793ab47ac684793ab5611e4eadcba12569400beb0ca3748b432e80d21d027287493ab47ac487693ab521d64eadcba12569400beb0ca3478b432e80de110beb0ca3748b42baebad195e2f29000a34c78b4ee811e31003c307a48b40c37a48b42acd1e3100ba3c4784008df4cf0c2e8f11e1000f0ba12569637f2e80de110002e8495a58df4d195e0ead0ba3c4784000ba125695195e0ead365478ba4d9521ee9cba037844002fac72c996690a305926149d1a0ead284673ab4a1d18eadbd255e2b2d002fbefbd255e2b2d00287596ab4a1165aadcba03478409d165aadcba034874cba03784400aebaebac2e8f11e1000709ad6691cb2659a432e84965902fac72c95a690a306925149d160ead284573ab4a1d14eadbd259e2b2d002fbefbd259e2b2d00287695ab4a11a56adcba03478409d1a56adcba034874cba03784400aebaebac2e8f11e10007096da691cb2569a432e849a550bf085ad6691cb2659a40b06ad5a5aeb58769acb42fbd5d1a6b2d0bd611a6b2d161da6b2d00ae855a710306c99669c216b59a41c26b59a46ac95a7101ba2c569400,0x1195e2ae576548ab9673cf3cb1f2e8495a5000f3cb1f2e8495a500c30ab478400c30c30f2e8495a500030c30f2e8495a500c30ab478432e80d1e10086547ab9673cf3cb1f2e8495a5000f3cb1f2e8495a500c30ab487400c30c30f2e8495a500030c30f2e8495a500c30ab487432e80d21d0273cf3cb1f2e8495a5000f3cb1f2e8495a500c30ab784400c30c30f2e8495a500030c30f2e8495a500c30ab784432e80de110beba30bc47840f3cf46578bca403cf46578acb40ee811e310030c346578bca400c346578acb402e8d1e3100ba3c478400beb8dfc30ab784400ee8495a50ba12569637f2e80de11000ee8495a50ba12569637f2e80de11003ba1256942e8495a5821ab5695c86ad5a54217803c4002faf086ad65902c32cbcba03784400b2cb0f2e80d1e1002cb0f2e80d21d00b0f2e80de11049578bca400b2cb0f2e80d1e1002cb0f2e80d21d00b0f2e80de11049578acb40c21ab596401c31c7cba0378440071c70f2e80d1e1001c70f2e80d21d0070f2e80de11049578bca40071c70f2e80d1e1001c70f2e80d21d0070f2e80de11049578acb40c21ab596432e84965902faf086ada5502c32cbcba03784400b2cb0f2e80d1e1002cb0f2e80d21d00b0f2e80de11049678bca400b2cb0f2e80d1e1002cb0f2e80d21d00b0f2e80de11049678acb40c21ab695401c31c7cba0378440071c70f2e80d1e1001c70f2e80d21d0070f2e80de11049678bca40071c70f2e80d1e1001c70f2e80d21d0070f2e80de11049678acb40c21ab695432e849a550af085a966d3085ad669a21bc56940b06ad5a52cb57469bca40b58469bca458769bca402cb57469acb40b58469acb458769acb40ae855a710070aad5a51c757469bca40758469bca458769bca401c757469acb40758469acb458769acb406e895a7101ba2c569400,0xa1d5a6ad9e71efbef2c19a56b400272ebaeb1c29b56a400bebaeb2ca1956b40062558ae9289561ab4aa055a6d2a81659b72e8495a500009e71efbef2c19a56b400272ebaeb1c29b56a400bebaeb2ca1956b4005e558ae9279561ab4a9c55a6d2a71659b72e8495a500027bebaeb98756abc400beba40bc7834052558ae95426b1a94e59e12e9395784ba4b06695ad000aebb30ac784408e5586ad5316a2b95259e0ead495783ab470a6d5a9001441a8ae55206b1a942e8d1e310beb9034217865bca340a990d36744e022a4310961e86cd8b02e3c34d98d0210a9c0425871a3b62c05d1a3c620001540cab5a54e32ad69b2bc25d28caf075685d092b4a58f206842f0cb794682b90c42587a1b362c15ce0212c38d1db1602e8d1e310002facb285966d02ef2cbbd902096cc69f247000582d4b3680f58e3d6c0f04b672389438001c26b59a4cba1259640beb2ca1569b40bbcb2ef640825b31a7c91c00160ad34da03d638f5b03c12d9c8e250e0007096da6932e849a550af049a966d097069a6d2ca1659b430a85966d2c16a59b4306c996691c26b59a41ba2c569400]
def c12_7 : Holds (lvl 8 12 5 GE L13 L12_7 B12_7 = true) := ⟨by decide +kernel⟩
theorem g12_7 : AllGood 8 36169948434793600 15 12 L12_7 :=
  lvl_sound (by norm_num) geq g13 L12_7 B12_7 c12_7.out
noncomputable def B12_8 : List Nat := [0x1872569a461c996697cbcb12a569407ca21b56940279c71c71c7cb12a5694001c61095a691842659a64c1586f10009cb2cb1c7ca21b5694002ca0c55a6d2831659b65d158ab100030c30c3ca21b5694002ca0055a6d2801659b65d158ab1002c71c7cba12569400b8a20347c432c51c0e18b14703c40005d158a699cf3cf2f2c4a95a5003cf1f2886d5a500e886da553a21b59647ca21b5694cb12a569400030c30f2c4a95a5000c30f2886d5a5002886da550a21b59643ca21b5694cb12a569400bdf7efcb12a56940077df2ac89b34150764403d8a401e2004e79e79796254ad2801e78f94436ad28074436d2a9d10dacb23e510dab4a658952b4a00018618796254ad2800618794436ad28014436d2a8510dacb21e510dab4a658952b4a005e9a77e58952b4a003a699564489a5a83b22012c5e00f1002305619b6b3cf3e1951eb09002cf3cb2a258d16dc05100744108f8815861870ca8f5848016186f75306ac804388800a23847c42fad6cd185e0a4328d02863cd45b1218920a23847c41701e462ca8d189258bc01e25a501c63a00046fa678658eb668c2f052194680005d32cb0e2880d1f1001f4ce886d5a50a21b5695431e6a2d890c490511c23e20001418cab5b19400cab5a30e52ad48c214ab531628e07880074436ad28510dab4af6254ad2a58952b4ab80f23165468c492c5e00f12d280e31d0002faf2e84965902efbcb2d431e6a2d890c4900196254b2c80f5d638eb80f23165468c48008f2c4a9659071f2c4a965903cb12a59642ac49b83150764400f96254b2c81e58952cb2156248c1da83b2200cb2925a0d6dc0510ce8b25588f74b072c80438899d164ab12d280e31d000ca21b59640bebcba1269540bbef2cb50c79a8b6243124006589534aa03d758e3ae03c8c5951a3120023cb12a69541c7cb12a69540f2c4a9a550ab126ce0541d91003e589534aa0796254d2a8558922716a0ec88032ca496385b701442ba3495623dd2c1b4a010e22574692ac4b4a038c740032886da550af0a85966d306c996691ba2c56940728ad5a52b1ac5694072ca95a51c7574692ca4071c6c941da522b0d30364a0ed287590994c1a472d0071b25046978ac34c65d4c3b2a190826530691cb415d1a4b29006896da7101a2bc569400]
def c12_8 : Holds (lvl 8 12 5 GE L13 L12_8 B12_8 = true) := ⟨by decide +kernel⟩
theorem g12_8 : AllGood 8 36169948434793600 15 12 L12_8 :=
  lvl_sound (by norm_num) geq g13 L12_8 B12_8 c12_8.out
noncomputable def B12_9 : List Nat := [0x28c1a5e2d1872659a461d58a691c71c34c17803b40271c46925a4009d33cf2c711a4969004960738b52441ce2d1c71f050094de9a2e550038f82804a714cf72a807bca238967451044158ad4e320002618618e23492d20092c6e116a489b845a1861e20901ab5c4d3aa0030f050094e2a5ed950077944712ce0a28882b15a9c6400134cb1c7abc019842637544005a63dd6214c18b03aa200b1eeb10a60058dd5100e23492d2003a60bc01da240be01db1628e0788004e99e796388d24b48024b041bda922106f68e38f8280a46f4d172a801c7c1405238a67b95403de5141caba308220ac56a719000130c30c711a4969004963807b5244e01ed0c30f1048c15ae269d5001878280a47152f6ca803bca283957061444158ad4e320009a658e3d5e048c2131baa2002d31eeb124a0c541d910058f758925002a6ec880711a4969001d305e00ed11c6300ed7b14803c4004917803b53aef280de110ca40b783533c7b1745603a28c94403d8ba2b04511e4a20149e132900ba30c7844e902de31004ebbca0378442b2c11e0d4c30f0098d056a26dd1007804c683350b6e88352784ca402e80f1e110a43b78c404d34d3325784ca402fbeb6c0725831a4b93c05a501bc6203a62c10a46f9297458106de00f10c18ad1672285c7258bc01e20521dbc620005f1be7863a0dbc01e20e962f0078814876f18800038e38e18e60c568b39142e38002f3c34c17803b40061ca55a91842956a433c7c1432507a68b9540061e20a81935c4d3aa01eeb20a4d0581d5101487718e8002e852ad48678f8286a40f4d172a800c3c4153026b89a75403dd64491a0a83b220290edf21004c31ec5c158d28a3251007804268ad5136e884d06de00f100bca037844001c71c70c73062b459c8a171c00179e1a60bc01da0030eb24d48c22c93521963e0a19284533dcaa0030f050c9422a5ed9500f759052602c8ea880a43b8c74001745926a432c7c1435208a67b9540061e5d4c3b2a19082a01eeb22490058dd51014876f90802618f62e0ac91447928803c0213459a86b74426836f0078805e501bc220038e3cc392d6220275d63d5e40c82129bb222af22441094dd914c392d622005638f7952704ae8c208807bca98425736104465205bc1a0061de549c12b830a2200ef2a61095c184d1159608f068260bc01da003928c4b48b24e12d20e23492d2017df7df79406f08800e38e18e60c568b39142e38008df0c73a40b78c4030a43b78c416032547ca8b93c14876f1880056592b48a158e3d75918348e5a0065d0934ab74a38d2486589534aa38e3e102289bdb454a23081144dee62991118348e5a0038f84082c6f6b15288c2041637b98a544460d2396803d13a2b1858c64a2289d158c2e63051118348e5a179406f08806589534aab6254d38805638f5d6a60d239680178254d2add10e34aa179424d2a8e38f8408a2716cf5288c2045138b97a644a60d2396800e3e1020b1c5abd4a23081058e2e5e951298348e5a00f44e8ac716219288a2745638b90c144a60d239685e501bc220179424d2a958ad34e2060d92b4d238e38ea06d2396800e38ea06d239681828d24b4cbc12d622015d60d8f3516a4862482b60c28459b7a132c30613a2cd9d0c161bca7892045633c050d92b4e2038e2e4a073490d9648071062835ab79c42c08311a2d5bce41610653429b7ac83c00a53492e21b0412da0d3e48e1a46925c42b15a69c4000,0x1c8629a6d5d72c70c2e57049900179cb1e70b95c12640004d3bc108629a6dbefc216a5b9400f0c6a0996e52c78214703c4005a81269b46a0996e5987120b3560c58a6d5832619b72cd584a508c532294ee49c195029914a77240ecaa0851c0f10000134ef04217a69b6fbf085a96e5003c31a7265b94b1dc85200f100169c49a6d1a7265b9661c482cd5731629b55cc9866dcb35612941f14c85a3b92706540a642d1dc903b2a7214803c40000f0ef7218c0b3401a4265b94e59e12e93f085a96e52902f1e0d000ef00e9e112885e02cdbc39304127c568ba344982093e2b5c51a4217803c407218c0b340187290b346988d6e5496783ab40b24d06e2995d10130e24166ac389059b218e4b174286c780ba3478c40005d72c70c2d9704a50013bc8216a5b9433cb1e0851c0f100013bc7216a5b9433cb1dc85200f1000bcf2c75c36912b4003bc03a7844a21780b36f0e4c1049f15a2e8d1260824f8ad71469085e00f101c86302cd0005db2c76c2d9704a5002fbc728996e508216a5b95a1c482cd5831926b560ca45ad0b65c12942314c3a58b92706540a61d2c5c903b2a8214703c4000bef1ca265b941c85a96e5687120b355cc649ad5732916b42d9704a507c530d6a2e49c19502986b517240eca9c85200f10004216a5b94f1ca265b94a40bc7834161c482cd4217803b40b04d26e2995d1486392c5d0a1b1e02cc2b1e11002bbd704a9a6d0bd70869a6d316849a6d36a125b954eda44b100421783ab6f04a9a552f0869a554217803b6c15a44b12849a56f100587120b3572849a6d2f2849a5500]
def c12_9 : Holds (lvl 8 12 5 GE L13 L12_9 B12_9 = true) := ⟨by decide +kernel⟩
theorem g12_9 : AllGood 8 36169948434793600 15 12 L12_9 :=
  lvl_sound (by norm_num) geq g13 L12_9 B12_9 c12_9.out
noncomputable def B12_10 : List Nat := [0x36dae99e58e19cb06092a00013ae98e3872804c2b88001658e387260ac258800b9638dd12ce320011ae98e1870a26e098800269861870a26e098800ba63861ca0130ae24289b82620001e7861870428e0788007963861c10a381e24982b096200099e185d1a463a01e58e1c54ab5e093a01ba003e38eeb152244dd881b410a381e200173877588b3062ce04d81ba259c6401c389a56bc4721037401e5d3b4c229180b606e89671908ef2952259cc481b4289b826215784712a8ec20c82e8d231d06e89671900001f5d31c30dd44e01310004d30c30dd44e013100174c70c39402615c47513804c40003cf0c30dc85200f1000f2c70c37214803c49305612c400133c30ba347c8403cb1c38a95b6c12740374007befdd62c2489bb10367214803c4002e70eeb12560c59c09b03744b38c80387134b6d88e4206e803cba79684523016c0dd12ce320fde52c24b39890367513804c42af0a0e551d841905d1a3e420dd12ce32000099e18e1a10bc01e21a8bc026200269869e5d01bc220019e781649a0dc532ba23517804c402f280de11bc5e80d3212431c962e850d8f1a8bc026200079e1de01d3c220065a61852862d516ae89085e00f100ba03c7846b17b043c849c0752841ab363c842f007880072cf0974d98563c221e9cea426d20996f14b80a40bc7834b30ac7844001b5d31c30e144dc1310005d31c30dd44e013100133c31c34217803c43517804c40005d31c70d900a457100174c70c36402915c48513704c400174c70c36402915c47513804c4004c34f2e80de1100f0ef17a034c840bca0378440b04d26e2995d11a8bc0262486392c5d0a1b1e3517804c40000b2c71c36305912c4003cb1c30e0851c0f118c1644b10003cb1c30dc85200f118c1644b1000f0ef00e9e1102c30c214396a8b5744842f00788174078f08d62f6087909380ea5083566c79085e00f1000172c71ba256c9403cb1c38a9b5c621473074007c71dd64a4289bb10368214703c4002db0eeb21650c59c09b03744ad92803871356b8ce82460e803cba86974523016c0dd12b64a11de54a42b39890368513704c42af20a4d159c05905d1a463a0dd12b64a00079638715378ac428e60e800f7dfbac98451376206ce42900788005b61dd644aa18b3813606e895b250070f2ea61d950c841d00797512ce8a4602d81ba256c941fcba98765432106cea270098865d4c3b2a1908320ba347c841ba256c94003d36d4841a4d32de2970148178f06966158f0880038e38e386824a0734f0d96480007cba12695407bc12a6954bc21a695430e40c91c5af16a0d020902d1db4bc6125306912c42406915c4005d71d75f2e849a5500171d75f2e849a55005ce59e2f290a1c540d139678bca402f2849a55396041254b02c49138b5a7644480d22b8801620c9c5ad3b222406915c4bca037844901a4571002f2849a55496031b241a8497250af29e2541184cf120348ae20005963de09534aa0163de09534aa07ac3b4d65a1cb02092a92cf1596805658ab493860d224aae18492274b70ec894c1a44b100c24193a5b87644a60d2258959608f06a10bc01e2005d09634aa72c0834a8358a964a165d3c4b202899e5306912c400287695ba6c86b1a550b5e32156409a73cb85c0528de3492590d634aa05aefe5d4c3b2a19082e02946f1a492c86b1a550a1c540d139678bca449678acb458769acb4000,0x1f6d74cf2c7a214756c40007d33c35306912b58c1644ad0653847c40006d72c74217803b5c85200ed1742956c4001085e00ed5306912b58c1644ad7214803b65215ab1d0007db5d30653b12945d0ac0e12741b0385085e95b10001085e00ed7214803b54c1a44ad630ac4784014c1a44ad6305912b5085e00ed721ac569404217803b54c1a44ad6305912b5c86b15a50003cb1c34217a56954c1a91e16305a4784194ec4b10001085e95a55306a47858c1691e17214a5694194ec4a51742b03849d06c0e14217a56c40000194e11e93650847a5085e95a57218c03b404217a5695c85295a50653b1294d96311e90005d0a55a92741956a54c1a91e16309c12b400653847a45d0a55a92741956a4d96f04a5005306a47858c1691e11742b03849d2715a900f2c7365bc129403c34218c03b402c75309c12b4070ea26f049940dd1d0075137824ca0e68e85309c12b41fa89bc1265437074508360788544de0932a3983a1842b03c40953b12c4002c76309c12b4070ea26f058940dd1d007513782c4a0e68e86309c12b41fa89bc1625437074508360788544de0b12a3983a1842b03c40963b12c400b251d5a92749c56a4421ac569403c37218c03b40f21591e93658c47a4070ea26f149840dd1d00751378a4c20e68e85309c12b413a89bc526143707450e360788544de2930a3983a1872b03c40953b12c40530ac4784070ea26f158840dd1d00751378ac420e68e86309c12b413a89bc562143707450e360788544de2b10a3983a1872b03c40963b12c40630ac4784721ac5694000]
def c12_10 : Holds (lvl 8 12 5 GE L13 L12_10 B12_10 = true) := ⟨by decide +kernel⟩
theorem g12_10 : AllGood 8 36169948434793600 15 12 L12_10 :=
  lvl_sound (by norm_num) geq g13 L12_10 B12_10 c12_10.out
noncomputable def B12_11 : List Nat := [0x9e37d33c3b073489c400278df0ca34789401f0e78ef00d225d00456897ba4194d066d0653418b4328d1e250007bcbd33dc7224d2d009e37c328d1e250239f10e29ee508cf2921ee51eb0d226d001c31c7bc034897400628d02e54cf7c189034402e8dd2250ba47389722c1cd25000628d1ee507a3489b4e9921ee56438a7b95eb0d226d0076a3489b43c438a7b947168934b712c1ce2530ec1d2250033ca487b947168934b712c1ce6130ec1d26100ca3478940007bcbd33dc7224d2d009e37c328d1e250239f10e29ee508cf2921ee51eb0d226d001c31c7bc034897400628d02e54cf7c189034402e8dd2250ba47389722c1cd25000628d1ee507a3489b4e9521ee55438a7b95eb0d226d0075a3489b43c438a7b947158934b712c1ce2530ec1d2250033ca487b947158934b712c1ce6130ec1d26100ca34789400bc71d30cb3748940133c37c189034400ba3748942e91ce2571c8934b40278df0ca34789403a2487b9490e29ee519856bca400b17834945c0ed2257ac3489b4066158ae923b07498492c1ce6171c8934b4023b07489492c1ce2571c8934b41eb0d226d00070c71ef00d225d0009a3418b4228d066d29856acb407438a09b41e8d226d0ba3748942e91ce25c8b073494002e8dd2250ba47389490d5872d0007a3489b42c5e0d251703b4894328d1e25002c5e0d251704b3894a615ab2d001e8d226d7018934b4f01485e2a52d8f0260128c3d49db16000,0x9e37d33c30d08224df1000278df0ca3478940278d30cb37489408df4cf3ba479c8401f4cf3ba478c940465897ba4328d1e2500071c70df06240d1001c70d30a240dd00f0df1982c0374002cb7c328d1e25002e8d1e252c70c660b00dd00f0ca5030de100f0ca1030de500ca347894001c74c32cdd225002e8dd2251c70ca60700d100f0c65c30d2100f0c61c30d2500cb37489400b1c298d1e250b637489431bc983a6472507c1564c1db380aa3e9124703c4000b1c70ec5411c98e6b21f000e38642a8116c7358f0827ab548016972c3852249007880058e18dac20534b961c209ec5412098e6b1e14893c01e2013ce42a80f6c73590f82e91e72100ee91e721002c71c3b154072639ac87c0038e190a8245b1cd63c208ead61005a5cb0e14092481e2001638636a9014d2e5870823b154082639ac785024f20788047190a823db1cd643e0ba478c9403ba478c9402c70eeb260c99c0551f009bf5793062c8e4a0f9eac0e271000cb3748940ca34789400071c70df06240d1001c70d30a240dd00f0df1982c0374002cb7c328d1e25002e8d1e252c70c660b00dd00f0ca5030de100f0ca1030de500ca347894001c74c32cdd225002e8dd2251c70ca60700d100f0c65c30d2100f0c61c30d2500cb37489400b1c294d1e250b537489431bc9836a472507c1564c1b5b80aa3e9124703c4000b1c70ec5411d88e6b21f000e38642a810d67358f0827ab548061972c3852249007880058e18dac20354b961c209ec5412188e6b1e14893c01e2013ce42a80ed673590f82e91e72100ee91e721002c71c3b154076239ac87c0038e190a824359cd63c208ead6101865cb0e14092481e2001638636a900d52e5870823cba987654321085024f20788047190a823b59cd643e0ba478c9403ba478c9402c70eeb260d89c0551f009bf97530eca86420f9eac0e271000cb3748940ca347894001c71c71c301278b564c9a30400059e1be0c481a20039e1a614481ba005d239c4a7748e11285d1a3c4a3305806e800596f8651a3c4a005d1b944a1746e5308cc2b5e52005d1a3c4a3858bc1a4a762f0092e0a3c01ca00b81da44a2e616912942061bca019468f128017468f12b80c49a5a780a42f15296c783c052178a64b93c3305806e8000e3a61966e912801746831285d1a0cc2530ad596801746e91296144906f29d12403cb84e900728048074f12921853c4a30e1869280659ba44a005d1ba44a805126f49862953c0cda31e0c314a9e05ad24f14c0e01a200210bc01ca842f2070a10c481baecb1359680330ac5748539a144a680a24f0d397478029cd0a613401527869cba3c0cc2b5e52014c2b0d5a1686e31298228b3c14de51e00b4371984c10499e166f28f0530ad596820190b3c2cde51a000]
def c12_11 : Holds (lvl 8 12 5 GE L13 L12_11 B12_11 = true) := ⟨by decide +kernel⟩
theorem g12_11 : AllGood 8 36169948434793600 15 12 L12_11 :=
  lvl_sound (by norm_num) geq g13 L12_11 B12_11 c12_11.out
noncomputable def B12_12 : List Nat := [0x4f1be99e741388f080119e1d65a3841a001875856fa678a108f48013a0b02d30c48f34ad3123ac4a7968e11480139e79f94072f0880fa618a708f28038b041d5b0c28f34acb0a3ac526c210f74e501cbc22005e7aefe501cbc22013be99e28423d205c9853c237261490e8629c23ca00a168e750ac98523c31e3a059d42565a3841a01ca8423d32168e7149e1de4d3a2b40091c600f2ea61d950c8423018a708f281b28423d39407290e994072f08804b0a382d372434d8a8db78e8167508378e81675091628e15881e5a384520004ebae99e741388f0803e98629c23ca010c48f34a9d8a384521be1a32bc4d6201e5a3845201586bbf92614f088043123cd2afa678a108f4846323cd2a043123cd2ab26148f0c71c58a3856207968e114806186962f01948118c8f34a854072f089501ca43b1628e15882c00b565a0010c28f34a9ebbf94072f0880942700f6bd09c025a18a708f280430a3cd2a2e8167509d8a384526a2108f4e501ca43a6501cbc2200ba059d427628e1149a88423d39407290e994072f0880045b23cd2a7628e0b4a58bc02d26ae10974e501cbc22006e916134a49853c5af261491693a0b2e5205c9853c237261490e8ba132e4a118c8f34a8072a108f4c85a39c52bbc592b00cd21e26164c291e1acb4708340164c291e14b0573a871d02cea10a005af2900e54211e990b4738a56f2a0e491d8411020632d45c89b9165a0261cb4b921a6c54000,0x4f1be99f586f69128001d71bf38096f1480139f1bf58696f1280228bc05d33c6f9e524bc5a03e9864c523da09864bd245a064a53c5a0007871bf97406f0880230bc05d28c4f13569b123c4da6c490f36a28bc0562002313c1dca8c2f1356830a3c55a0c290f56d61a5bc4a008c4f0772a30bc05d27720e91484b253c5a12cf491685c1e23ca012d148f685b9e244a05a1e3c4a0262bc1d020013df1be19294f1680228bc05d28c4f1356c6fa30bc55e2098cf135680230bc4d5a8a2f01749a8a384526a2900f4a313c4de2008a2f01749dc83a452baf0c28f57882eec29157888c2f1578817df0c48f37885eec49137888c4f137882633c4d5a002313c4d5a18698cf135683e9ce045a3d209ce03da4524e025bc52008c4f13569d03ca45b460f6912a633c4d5a15d70a28e158856ea29015888a2f01588260bc05d2008c2f1356a28bc1d0212834f1684b8d245b587168f2804c0d23db586f6912958696f1282613c1dca01dc83a452072f49169d03ca45ae3652a10d48789803a07948b424de922d4c5783a0403b90748a64c1ed2294c2783b9428c1ed2252506b1ca45921a6cb4000,0x1195e02e98df4cf0b93c47840237e728d1e0100465780ba4f8dfcb903784403654789b4d9521e6d9ca34780400287569ab6f9d33c27849b402f8df3ca4978b407e34e30947a8cb401f4df0948a7cb409ca34780400a1d5a6ad365789ab674c309e0d250465789ab5195e26e90c2783494000cb2cf2925e2d00e8125e2d065789ab464969b2d00e9925e2d462783b94d89e126dcb90347840462783b94d89e126dcb90348742728d1e01000287569ab6f9d33c27849b402f8df3ca4978b407e34e30947a8cb401f4df0948a7cb409ca34780400a1d5a6ad365789ab674c309e0d250465789ab5195e26e90c2783494000cb2cf2925e2d00e8125e2d065789ab4649a972d00e9525e2d452783b94d49e126dcb90347840452783b94d49e126dcb90348742728d1e01000a1d5a6ad9f284a55ad27465789ab4f09e126d00be37e728d1e010061d5a6adc87569ab4061d5a6ad5876c9ab4187569ab561db26ad00287569ab5195e26e9365789ab5195e26adb435629c401a92c56b5195e26ad149562cb400d09e026d192ac56b43654829b4d951ca6d9ca347804064ab15ad0ab91c562400,0x30c30e70237c37658c9ab4008df4cf9e70b93478c400150daca255436b2796728d1e0100287569ab550dac6494cf9ba347804a1c70d0100150dac6499ba347806949e1ae54cf1980c347404cf1970c34842728d1e01000a1d5a6ad287569ba674cf6435b29c404cf6435b29c41a1c966f100a52786b9672db6d90d6ca71001b6342895b8e9ec098e055325b0474f604c70a2992d80ba348c74009cb6db6435b29c4006d8d09e56dfa7b06238154c96c0fd3d8311c28a64b602e8d1f2100065789ab5a1d6e6b12d0eb1e01000287569ab550dac6494cf9ba347804a1c70d0100150dac6499ba347806989e16e54cf1980c347404cf1970c34842728d1e01000a1d5a6ad287569ba674cf5436b29c404cf5436b29c4161c9a6f100a62785b9672d75d50daca71001b534289578e9ec09a0c55325b0474f604d06a2992d80ba348c74009cb5d75436b29c4006d4d09e55dfa7b06283154c96c0fd3d83141a8a64b602e8d1f2100065789ab561dae6b12d0eb1e01000a1d5a6ad5436b1924a1d5a6e95436c192405436b19249ecd02612cd9520a6d4653829b72481cd2100d951ca6d4653729b465c30d2109ca3478040ab91c56240287569ab4a1d5a6e9865341925d94d0649287569bc4150db06490061d5a6ad5876c9ab4192ac56b4187569ab561db26ad2684ad5b1000]
def c12_12 : Holds (lvl 8 12 5 GE L13 L12_12 B12_12 = true) := ⟨by decide +kernel⟩
theorem g12_12 : AllGood 8 36169948434793600 15 12 L12_12 :=
  lvl_sound (by norm_num) geq g13 L12_12 B12_12 c12_12.out
noncomputable def B12_13 : List Nat := [0x46fa6786172788f08011be1dd61a3c020050ead356ce99ef8516692800a1ab15cafc6984e1c23da03e984e1ba45a079492f1680050ead356ce99ef8516692800a1ab15cafc6984e1c23da03e984e1ba45a079492f1680143ab4d5b38a1ab15caa86d857280286ac5728c3ab4d5ab0ed935680050ead3568699f658f06808022b3c05d26ca8f1369b2a43cdb75868f0080143ab4d5a1a67be1459a4a0232bc4d5a6caf1356d963c1a02001c6f9e524bc5a01b2a415ca6ca8e572dd61a3c02013c1a04da0caf13569d32385c2c86f4170b43adcd620074c92f168349ba45a0d28e716e5c821bc200349c23da0d2906f695c861a42175868f00800143ab4d5a1a67be1459a4a0232bc4d5a6caf1356d963c1a02001c6f9e524bc5a01b2a415ca6ca8e572dd61a3c02013c1a04da0caf13569d2a385c2a86f4170ac3b5cd620074a92f1682c9ba45a0b28e716e5c821bc2002c9c23da0b2906f695c861a42175868f0080050ead35684d1a3c5a8caf13569b2bc4d5a286ac59282a1b615ca0014bc1a5a6ca905729b2a395ca30ead59682c3b64d5a04f068136e21ab15ca3883291a4d5c61e000,0x278df4cf0c30954837c40008df0c30c31520de502728d1e01008d30c30c30297834c40272cdd2010237d33ed0c2a31d007d30cf3ba470c840118421ee9b43ac0874002cb2cb0c278349400b2cb0c548379409cf7c31520de500035df9ca3478040a930b784430c31520de50f0c548379403c30e6f281c561188e30062a41bca139468f008001969ce59ba4020261c73966e9008099e1873974102ce8a4718b970c483402e4c2921d3cf452783c940309e0d2500030c3b921a6c5400c30ee4869b150037a1480cb40de852032d1b3b1780ca47a1480cb4008cb6db437926ba15c806c009c792a086f08371ba1c8965ab5403608cd1daad4b24421716861518e8026dbea4d00f7469922c80a73bc0844b43ac087400272cb2c309e0d2500b2c31520de503df0c5483794009d77d33d73a04978c4001f9cf9ea5031e0d003a14807b4f0c54837943ef240d21d031520de50009cb4cb3cb3b07948c400274cf9da109670d004e33c309e0d2500ec5e01293cf452783c940309e0d2500238d38e30c2783494008cb8e30c54837940071c7462379c540b431a08769cc6c2117ab06283514c95d0a48e7388004e1cf39dd2386420018618613c1a4a0163bdd032c2109e4b21ee81961084f25b3a9241ce2009874ca08e3907653183ba470c84037ab06283514c96c062a41bca52b0240db9e14c6452783c940594837c4001d31d680e5f21029cef02112d0eb021d000b2cb2cb0cda42d049e16b070004e99e184f0692804e59e18a906f2807748e130dca051c3b52616f088b9932e4a0006bbf39468f00800a4907729d8bc02d352616f088293c1a4b7920690e814bc1a62000f861646e912ce51a3c020029241bca1bdc12d023489e26031520de50a5c2cd21bca3408740c548379400e8125e2d7920834b4f02885d25ae14f360a182943d4daa02a4c2de113bca928456701442e64cb92800065a73966e900800a4f07529d0a4015a0a4906f2dc985243b0c46f34a82ca41be200098614a68f12ce59ba40200293c1a4a1bc592b00d4a1e260309e0d25165028de1acb3708440c278349400ec1e52294950837a4c328a5ec59214f30e21c2d0394daa02e4c2921d5bca83927461044286ac5928005086a12e829239c4a0a4906f2bb084565a00619a05093e34dc29e0280165ba4149e0d252614035c78a9b540012bc1a4aac406838f17348828016bca400c3304a167b29c853c0b002c556829241bca42c80eb471936a800254837954980dc6d2326910b002d596821850abe34dc11a5a0261cb4b921a6c54000]
def c12_13 : Holds (lvl 8 12 5 GE L13 L12_13 B12_13 = true) := ⟨by decide +kernel⟩
theorem g12_13 : AllGood 8 36169948434793600 15 12 L12_13 :=
  lvl_sound (by norm_num) geq g13 L12_13 B12_13 c12_13.out
noncomputable def B12_14 : List Nat := [0x9e37d70c53478940237c39ca3478049e90d71e2500133c39cb7834049ee1cb0d25008df0c3a435c78940050d58a25143562796728d1e01000b2cb2c309e0d25002cb2c314d1e250278df0c5347894000e37e728d1e0102d94d0a25b653427943a435c7894543ac7804000d33e72de0d010133c3287bc340400a5347896989e1165a62783596e1cb0d2500150c580ad2871605a6584d00adb921a6c540a4356789533de84d032d06e3347962ab51c806c119a3cb1558ae40361e84d032d004cf8a1340cb41b7cd1e49aad47201b03e68f24d562b900d88a1340cb409ca34780400272cb2c309e0d2500b2c314d1e2508df0c5347894009e37d33d73a04978c400150c58a6d7a13408b6284d01eda435c7894009cb2cb2c37b08934c4002cb0c534789400a1c596694cfb872c34940ec5e01294b17803a6d94d0b2500038df9ca34780404cf0ca1ef0d01016c5e12815b1783a06e1cb0d25008df0d50eb1e0100a84d22c12a1347b0690d71e250071c7765349c2401c7865349c2407362789c54462789c5405431a780473bc05184627a96c1de028c2133d4b68b27934c401cef00561189ea5b077802b084cf52d9eca24d310a62785c940002cb2cb2c33690b412785ac1c0013a678613c1a4a0139658629a3c4a00529a3c4b7dc985243b7281470e8a1ab164a05c98523c3728146f08a1ab164a030e4cb928001c6fce51a3c0200a1ab15ca14a68f708529a45bb2c2f0b94800593c1a4a596f704b408d2278980b7b82a9046513c4c4b0bc2e5200593c1a4b21468f169de549422b380a20ef28a61195c0514b0bc2e520001a67ce5bc1a0200c3932d4b14268056bd09a015a18a68f12800529a3c4a7a6f164ac0334878980f78b25601a943c4c4b09a165a00529a3c4aa862c556ade521c943b082216f290e49e184112a18b165a0012b9a04c258291ba44a0a48e712bd09a065a00291c23ca0a4906f2c509a065a0d0e375808134a68f00812bc1a4aac4068390f734885620341c78b9a454862d784804d93c1a0204a68f12a930438d9a64d2214981e06d0f2691030bc562a021dacd3e108431a5a0261cb4b921a6c54000,0xbdf4cf0c25ef0d21008c37ca3408b40115821ee9a4356279533df0820d2d00d952025da43567895f28d022d0027a4356279533c309e0d25009e37d3bc903487401e84d022d0df0ca347b841f28d022d00a4356279674cf0c278349404cf7c20834b42e4c2921db940a3876600b0d2d00038dfbca34087407920834b4298d1ee190a3478b5bbc9043874bc903487400065342794d95209e57ca3408b4030c33a1480cb40ba6340875b59ca70b1846238c2ce53858a4311c60928b34c402e580d21db96043876284d02f107ca3408b40009e90d589e54cf0c27834940278df4ef240d21d007a13408b437c328d1ee107ca3408b40290d589e59d33c309e0d250133df0820d2d0b930a4876e5028e1d9802c34b4000e37ef28d021d01e4820d2d0a5347b86428d1e2d5ef2410e1d2f240d21d000194d09e5365482795f28d022d00c30ce852032d02e94d021d5d6729c06e1188e30b394e03690c471824a2cd3100b95034876e5410e1d8a1340bc41f28d022d0009e74cf7c20834b40290d589e514356279550db09e50050d589e57a13408b46015a69dbca3408740143562795e84d022d7210834b5194e1e710d9521e7100290d589e57438a09b4d9521e694653879a5f0820d2d02428d1e2d5436c2794b930a4876e5028e1d9802c34b4007920834b5f365482794194d09e5980567ca400194d09e5365482795f28d022d01e4820d2d90a3478b550db09e507c0651349ab823c560ac394917952486ace0288000]
def c12_14 : Holds (lvl 8 12 5 GE L13 L12_14 B12_14 = true) := ⟨by decide +kernel⟩
theorem g12_14 : AllGood 8 36169948434793600 15 12 L12_14 :=
  lvl_sound (by norm_num) geq g13 L12_14 B12_14 c12_14.out
noncomputable def B12_15 : List Nat := [0x11beba6786186855912d66e2a0f8000237d33ce9531e2504d4c271e1100237cf3d254f1e2903d502b1e0d007e38e3495378ca401f7df495387ca404e8c271e110b1c376438910cb25a7c0482563c1a501ce3c220017d73877df5a313c4e2a000569df78614a98f1280030e4cb52c6fd313c2ce217d75b8e22d1c1485b2a02badc71294e0a42d9505313c2ce200139f7de184a9e3c52001438b2cd31bf2c2f0b5885f3cee298b4712560ca809e7714ca53892b065412c2f0b588017aebc7194b8b2e52002ebbef94c0b2e5201460b2f08d184e3c2201650ed8b3491c30bcad624313d2ce20fbb0c4ad623b1452ce20c39581a2ec514b3886acf159288acf139480007a6d9e99f75224d8a8000c39322ca1b6d86a8158f0680271be962f00788012a68f14b69b2841da3e0d14aa04d9422cd1f068a550962f0078800050e2c6b486db61a984e3c22007c6f9d93c026203b0c49ad2d9ecb00768e38552a80f6580b3471c2a9541d93c0262000d8618692a6f194800618692a70f948092a06f14a4a9e3c5201650f7808691c58a381e24591b82620fbd8a401e23d91c02620c3932d4a764f009886b498f1288b278f148000c3932d4a50e2cb34c6fa746138f088038e5a4a9bc65200e5a4a9c3e52050e36086a2b3c4e5200030e4cb528c39581a21861e321bc5854892ca00c580de2d2970a650ec312b948059182ca43b1628e07881182ca3c2f62900788962f0078800529a3c4a59d2823c4a7052a36d814e8e80e9411e25382915b6c0a74744b0bc2d6200c3b62d4a0050e2cb34d182cbc221861e31a3c584d10aca00f2ea61d950c8425050ed2b948038a02d1c3b1646e09880a02d1bc2f64700988764f00988004a9a3c523a4a81bc527124a36c18f48e812540de29389215b60c7a4745313c2ce20143b62cd2024a81bc5274a08f129d4823c2a95206f0aa06534c5a8b992e00a3059784650169e0d187bc034404950378a4254d1e29540162cb40254d1e294950378a550058b2d00294d1e253a50478954c09872d02876c59a4000,0x36b9e78618728e605162d94ad80007d33c30c30dc6d521a824b0e10058e961308003eb9f1bb12404da1ac3058b91ca562a229410df10005406927b5500588ed4c30e4f0095e0692d8f0a90f473880a81586f080118eda6da6dac3058b91ca562a00009cda56297624809b477c24809b44657839a635680b3741c2a9544591b8262000ec490136b63a69bea8cf566512038e8004657839a49cda51692a54b1964d95e12a54a50837c4001d892026d4657839a418921ee57b23804c41195e0e690e70c085d15a2e8f0764f009884f09613896740918e800014a90f729d93c254b3be9cf3d422b9ce2001e1df5865d4b43a9218b6002ba5c19640275df4e8c271e11005b47a3984ec9e116518756ab95d492026d3b47a58964f0095e0692d8f000390a404daf64b432cce98af07348b68f4730a2d3c1ce200b68f47309c90423db3a816218cc55b3a22d689867109732b48049cc597291502b0de11315e0e690009cb4cbb309c487401c852026d8a52b1965ec9686594ecc27121d1294ac659465789ca400032d32cb9c302174568ba3c00161965c309bd62a00596b432c84678618562bc8921b5c4603295d05a60ace359d02463a004a02d3c1b3968eb1873484e990ae73496613890e80052a41bcb2e656900ce38566f2d014a8d8540ac378402a56b19c401c852026d198354a7450168e1d0e7762489cb41cad2027101294ac6591e78b24709c416109a72d02875619a5ec96a7191ec968659287569ca4004517803a4ec9e01255b26a19c40254e11e95e721bc389a475606c0b64d433884a02d3c1a4e7780908f8490136808ae10734cea41890366f2d488540162cb428ad58671029520de53b25a1c642a56b19c4000,0x2edb658edb3a1c480e592d3e000062784b94185e0ee9361780ab4a60596e9598162ab56a09866d8562109b37ca4640000313c25ca0c2f07749b0bc055a52e2cb74acb8b155ab4e4c336c2b100cd9be5232000062784b94185e0ee9361780ab430c30bac8962371547c01d5a63c4a24d9e3c5224d063c5a0017d73c6fce8d4f1396800028bc1dd2642f0156c6fcb0bc55e20b944c33680028bc1dd2b0e2d356c6fd313c4de20b922c556800a2f0774854892db37ded0e2578082e1350cda2e0b4955a00190bc055ab0e2d356c6fdb2bc4d620b0ed935680642f01569dc8a95335d6d0e2b5868162b58cd2160b4add200b0e2d356a5d128cb33ced0e4b38880e2b5954a0e1352dca0267861794d308a2e64b802ba5c19641b95c2a641a92c5b6400,0x92c70f7494c0b2dd2186d9e3c5a54a03cb1c255af4c90736acc0b155ab504c336b21b8145a8d64ae0001258e1ee9796384ab5e9920e6d761380ab4ea531ee1030c38215046b73ac97c025d3e1cc21dcbe25421d4a63dc20017d73c6fa649c3dd20024a9c3dd2f2470956a98b4955aac312556d6ec2715968f949073680024a9c3dd2f4290736b98c4a55aac514336ceec4913968f927095680092a70f74a67870426817880b84d43368b82d2556803c91c255af4290736a18c4bdd2b02d2556ce8caf1394899270f74800f2470956be7870a26e1588058ad63348582d2b7480f4290736be9870a48e1388038ad65528384d4b7280549a3dc235258b6c97d738dd6424a9b9303200ae97065906e570a9906a4b16d9000]
def c12_15 : Holds (lvl 8 12 5 GE L13 L12_15 B12_15 = true) := ⟨by decide +kernel⟩
theorem g12_15 : AllGood 8 36169948434793600 15 12 L12_15 :=
  lvl_sound (by norm_num) geq g13 L12_15 B12_15 c12_15.out
noncomputable def B12_16 : List Nat := [0x13c6fa678618491c23e200046786fa61d2481c63a250bc01e200046f9e786191d823e420011be9d984e3c22008ca06314a32bc1cda0ca70f56d205e1c3a001638e1863065808e8005be98e18c196023a0461388f080038e3a639184e23c2074920718e800161a67863065808e86c3952570a80f28e48211f10000c30c31743a0c84013a871c0344174ac0384006cf3cb1c38213704c4001f3d30eb23b047c84001f2d31c31832c0474233160572b8a4c995124068f880026fbe68516f92809d65821c3a5984e3c220078e18750e38068819e234d15ac083ca22851c0f1000f0cf0ba473c8401c3174ac03842902f0e1d01b1db8dba871c0344002db8db1832c04740238db0973a8cb404a3798cb406cf7db4b8013ca401f6c5d2b00e107dee810e3129645c098e2f1253dd021c62007b74a32f04c81967282cc271e112902f0e1d0000b1c70c31832c0474002df4c70c60cb011d02309c4784001c71d31c8c2711e103a49038c74000b0d33c31832c0474361ca9b28540794724108f88000618618ba1d0642009d438e01a20ba5601c2002e79e58e1c109b8262000f9e987591d823e42000f9698e18c196023a1198b02bd945264ca8920347c400137df3428b7c9404eb2c10e1d2cc271e11003c70c3a871c03440cf11a6ac96041e511428e078800786785d239e4200e18ba5601c214817870e80b8ebc6bd438e01a20016bc6b8c196023a011c6b84b9d465a0251bcc65a02e7beba5c009e5200fae2e95807083ef740871894b22e0c47178929ee810e31003d7a519786240cb394166138f0894817870e800163a61d63065808e8005965962e8ac592800e98e461388f08012e74916bb0dcd1a614029e940562c14174562c94001c31c71e1951e70900071ea1d5af250065381ab6900ec61da8756bc9400b0cb174ac038404657829b4248e11ed0b934287660d5af29004a37908b5c418a8d256e30f1182b0e525202b0e1208ca06374cbdd422b1810e2220ab2450ed81d515202b0e1200139658c1ab565a00e3943ab4e5a097206f1485c9a3d436e8ad38480543ab15ca50ead356b909c02528caf139680970026f4a32bc4d5b144eac6972182881c060b0d256da8f46100d9a34bd2a22dd15a7090a1d5a72d00983561ba460d5a6ad065471295d94e2f29002e090de5065389ab6689d21580ec71103840929a5635c9eb3056ac148c0219346ba7544460ac39480c1ab565a00c901a43a6caf0572c3852b1a4d960a20765381ba64a84f19412de110a364092ce7590981e02f28d255848f403e589a4a95322246cb1158c29e1128d9024b39d6426098356bca4a8756bc94000,0x276d72e30133e38e33654789c40005832619b5f5d38dd59262b1004d34d195e62b100f5e280e51f10583ac4974008624957a42506cde14213708b4f7df7b14938c402cb8dec4d0231015cc58a2d3951b8c64000f9cf8cf465798ac400365478a94b3cb3d195e62b1003951b286420eb11e5001943b087634d34b17938c4238cd951e2710b4a387c9400a1c052cd4213708b506cdc2310b980c374400beb4613708b533ef8e3b741308c40002dd15a2a5174568a9420de92e5520681ab6680e11ed294165c8400035d3bc20eb11e5004c30c313647895a02cb8c08c2f2716de0449ba200a60d0296b6dbe8c6eb42113659280583ac497401194de26d4b1793584d951e6e14513708b420eb11e5004613789b54c1a066d294165b856e9c21890e471501220f0696c72054e6ac90378885746c8a9402506cde1194265ca427456ac94756498ac4001184dc22d174568a94691a15e5173564896dd058e25083ac4794b980c3744004613708b4d951e2a53a57846941951cea5b4a386795062d8e69cb141d00469826e1168a60d02f6d39ab24c2c3708794e12a4d803654789a506cdc23129cd59261421370cb40005d15a2a50d70e3574698ac4002506cde11dd84d2255b980c3744056c1eb0e10a5a3020acb93545e1ca020eb11e500b74130896d94dc6250943b1785280995cc662f1d00128366f0c6b420e8c471378d827456ac9415d1b22a5000cf0d74b17938c402d14dc225065478a953195e2a50834a57952c5e4e310021c164d293654789a5304dc22d0273165b8612e49b05680dd10a58608370f2d4a9d880ef05003654789a4d951e2a5583261cb42951b6c840650ec21dba9126c540a51b2c64000]
def c12_16 : Holds (lvl 8 12 5 GE L13 L12_16 B12_16 = true) := ⟨by decide +kernel⟩
theorem g12_16 : AllGood 8 36169948434793600 15 12 L12_16 :=
  lvl_sound (by norm_num) geq g13 L12_16 B12_16 c12_16.out
noncomputable def B12_17 : List Nat := [0xb0432d74b6b8e186187246eb69402d1938000c30cdaa16503049ed5015df5bb59890262d44c6000161049ae9482073ab66cc596895ef5b7a064c21389546a28e1928014c6e970a293c1d5af6d350b880247180001141e0e6d6ef2e71e18c805172dea5110a0c62f578852a961049b29000351470b94f9db86c2041537b9a4402289b84da8a40e7369b123c6520008a4f06d68e9961928350e4a2c10cb652003ae18520ace322ca09365203efac20cb6520f8f02f2188c774a51815e6c81a052b0d32c20cb65200178e9a69260c2f85570a68941a87250005d09aae17a63b48246cda8921ba605149560865b2900036c386c024153a9b74440d391ada64b022351470c940238c73a6074c9408d5d05a72901851e729026cd299e10e40a85521af0dd10ae364c11348789803086794ca486147ac9496247ac84396784ca40005d71d75d7932015cb400070c30c3ba6051c94001db1c35a0b48163729c4c13dd4928e320006396f9cb05ae0a0010cf2294861d598b162a08e4cb43138076698c04972d24c80572d0000e30c30c3ba9251c640031e3574169ca4000298dd2615d71e2acd9c540a7115030a3ce5200b4c762509e1ad05a40b1b94e262dd05432500dc16471a0ae90e316e82a192974c0a392800229039c5a8a4f0076b18092c5ab08320d49d303a44b2e62a19680172070ae8aca1d843a366d44b0dd481be220163b9081de2a0b0824d34a29039e5a03cb463da102d18a225cc5432d1650ec31d0002cb1c70c38a1095c3b624744000d9658efac20cb6520007ae39f5ad05a40b1b94e26000d451c1a53a607149478b427531a60c9442eaf3640d029586982ea054b19000b2d70a43b7c8400a6372485144dc0ad9731502b6e40e1f11003a6074596e98145e5274165a952cdaa309006cda89e1a514769060408ef1501d5a0e9f050a6c15438952d9b2064c605a63b2c84683152cb4000c30c30e6cca329901d4510007ae39f5ad05a40b1b94e260003c3ac3452783cb400f3d141e0f2d0ab0261354d451c2a5450783cb4002c70c3514a3c768b0295400e9dd40a96320039e1e5d4c3b2a19084e160865b2902ea40c5d18c764a01253b9557502a58c916934cf8a20651960865b290025891cea13624789a6dd0540e517426ac840810236b545d098ea1863094c1752ba8c084f6079502b2c68219e532921851eb2525891eb21000290ec9e12506a1495610649a9963ca28b45701452e62a196805d481aba21cb1c1565a2883a2683152cb4158206d28e49f1340811de2a026618b092d4f624a9d304c09ae256a304b640da50291ba256081b4a3927c4c0c392de1a0f4c7718480b28240d4aba0b04d2ce82b340a293c1e5a05d302894b36694f9085487718e8258a9b950434e1a482073cb4450783cb4b90387c440a43b7c84000]
def c12_17 : Holds (lvl 8 12 5 GE L13 L12_17 B12_17 = true) := ⟨by decide +kernel⟩
theorem g12_17 : AllGood 8 36169948434793600 15 12 L12_17 :=
  lvl_sound (by norm_num) geq g13 L12_17 B12_17 c12_17.out
noncomputable def B12_18 : List Nat := [0x9db4d33cb1c3726c1ba830594940002678618702ac8156e7924d805ef9d2c728165e188e3000036ba61861868246d72f14b81180030c341b3628795a0c8c0064802cb9286c208b92800269a69a66ca0e992800186bd61bb122c81c50de4a00175d73b9ac826401574401e7bb0824e2a019a8a3864a1b283a64a2c184a63a0002dc0b14d2d9638e3c08322bdd6194b6017be74b0ca179568328c00179f3ded8511bde4200173de9990bc5e52013ce79d8360a514c3aa20272cec5b00a92255d102c10cb5d2f92508a2074d7280006d76db6c95069b2500071d77c77694528301acb94002ebae7715928a420ec8802cb0a1459c64032506a1c942541a6c94582196ca400bc35db4a639b107c528346a28e1928003ae9a11d8b3e4a8451a2506a1c9402e44a16998c7365074c94032541a6c940a1459c64006d3bd3582196ca401b6cf58760b421c3a9440361b89581b5422ce2e0362ca49b8751044b061298e8026996b16c0e24879348804c7714a058b623c95c06a9945172ce028960865b290070dc82054f29ad2650411e3da2d300cb64b89a67c510328c10396874ce0b24d92da6a171c048e30f94306a4092d7280341576a938b2c08c20d3b2c1c9586460a1459c641da8d46100a72e52c10cb6520ec26b4091257928d941d32530c05ee5aa114a90000058e38e38619200b2e4a0000618618619b0822e4a000b8e1861b8b615cc202d1ca00d1440b2e0e5a9e308d66240f8b513189005972500000cfad71cf761049c5400030c35b3490c7400c30e1158426c8f29db00b8e9ba9234d9e50844a005e78d2872c0a4e195e300badc564a19083b2216cd2431d0002cb2cb1c346275908ca13b3400078eb9f7225158c800586b9772070f88802e387063204b4ce996d8037de9ae70812144e5002ebae876ce552a1182b801eb73c64b95208a19410052637588ecad9e5aeb040e149250e98c774a211252b048d961d26ac29000099e3b4389565a01e1d619ed0e2559680079eb700878e81eb700878e879e305c12bd48a2e16e010f1d000941a8525482073ab5334517069b8a2c441c5b03892a64d2247c13026b895a8c009446e11686616b0f254982c8852306178b9a4c448782e0ad51257180402a3769b815c349040e7968b700878e972070f888000e5beb865850a2ce3200038e3ad9348e5200e387080c2a57386f4d805c36dd6518b0ec6a025002f3c6941962724d0eb1805d6e6b2090c059d10b64d239480138e7c71ad8a60151c4b3a200032e38d6c1304e8a61d91004718e9446f196801b3995465a2d9348c52f12588c3674a128000c78c75b3490c740071c7705a149bc32685c00e3a83b45d14e1a0a203a2c541b0769844b669218e80061866098a356c4f12b800c350b68792a4c134407498a4162cf12896c9a47290030de2870d8ad25425045d233a8814e1b6495ac71b032688c01bad1b0e2594c04a1d44daad32482256542131828dbcd2046571ac30b2988c6a28e1928116e8d402b2478d925eb142c48e1a30e2104a992d6752846a71503c2b898cb64d239481428b38c8000d961a5401be5a0163be39695006f968005adc0b1652165a2840b1de493d2e05b8162ca400c85e1ae96831a27b5b561024c83a9b7441c3b05a90e254a247013cb6298a58c00ce6543168ea420c770f53888830758ba29c461448602f94cb3165180437a01c9528b634d06345968b702c59497225158c801e59e59b83240ce5295ae001c3837a0469512bc6c019ee60a904d396352801cb738540962bca194100f46973824cad9d014e05ab2ca650e90a614c379252b2ea61d950c8429000d0e247569ead3055806836e8838420c651b7a9448f0c73625814b1801d4a61aac1cc711106085194b36ec2890e19e685702ca3034389565a02540193da59a54bc28d8316220e30810559ee6912452838961db4c600352a86970b134c4428dbcb4251601a243967851a0c2b8c095006f968239b4592d600c9a0a237bc8432178bca44a2378cb46732a8cb4000,0x3e9861de00dae5de0277aeb211896e800d8f3af38b83655ca004e1cf3830bcd5e20138e3695812e97830be55ca00078e3de02e3d71ce4922cb968002e9dedac84625ba002e0ad572de52318ad6917258ac280230839cd20ca8e7709b2a3c4db4e82c1369b083d5cad40b63388002e8ad1368e79e3aba35c4e2014e802736948c62b5a01b2a3c4da56b582d29572582ca8005861de0261d71ce6b20e99680026bdefa48c62db2000c28f572de721188f69172788e0802b80b14d22e8ac57093a2b44db4ca0e3369380b55caf42961388000ca8f136865961a32bdc4e2014ca025369c84623da013a2b44da769580f29572780e88052a33c4dab8f5c739248b2e5a0014ca8f136832a3c4da720f09569cc0623db4e8ad1369ac83a65a000ba77beda615058cb9ab4520029d05966d06147ab951841e6e92918c56b4001851eae517056ab951841e6e93908c47b4001c39df6d2830ac5a0d65e90014ca0e336c30a3adcb572582ca800ca8f1368ba2b44da0ca8f3709da5603ca1572780e8814ca122f6d3a0c835b4ca0e336d2883b4da4f903460ad69328021851d6e5a650719b6ae4b0595021c1592e5a741609b6ae4f01d10670159b45d84126d55713a648b9c02740ec20936ad5c9e03a20ce02b368d5c960b2a305212b98cdc63a0000]
def c12_18 : Holds (lvl 8 12 5 GE L13 L12_18 B12_18 = true) := ⟨by decide +kernel⟩
theorem g12_18 : AllGood 8 36169948434793600 15 12 L12_18 :=
  lvl_sound (by norm_num) geq g13 L12_18 B12_18 c12_18.out
noncomputable def B12_19 : List Nat := [0xd5029ee52541a6b96f9c74a05c9b14003540a7b950c825ee9491037ba6fac2196b54002541a6b954c865ae9590126ba6fac3097b4402e0c2529db840a397432c61b5a946b17c9a047b06c9a14003540a7b9495069ae5532196ba50c825ee9bd2440dee9590126ba6b1008d46e1a5e900006a814f72a1904bdd292206f74a489b85d358432d6a8004a834d72a990cb5d2b2024d74ac8130dd358612f68803190cad5ae6412956d6f2206956b48092d5b41884d06a36f34800632195ab5808656ad690251ab6f0c2529d0690251ab6f0c2529d00732094ab5c4c252ad791340ab6f08656990791340ab6f086569901a8c54a6d6a02519b591ce6c8729421703d0821cdad402a536d206158b41acbd20bc51a2964bc40a3974000]
def c12_19 : Holds (lvl 8 12 5 GE L13 L12_19 B12_19 = true) := ⟨by decide +kernel⟩
theorem g12_19 : AllGood 8 36169948434793600 15 12 L12_19 :=
  lvl_sound (by norm_num) geq g13 L12_19 B12_19 c12_19.out
theorem g12 : AllGood 8 36169948434793600 15 12 L12 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g12_0 g12_1) g12_2) g12_3) g12_4) g12_5) g12_6) g12_7) g12_8) g12_9) g12_10) g12_11) g12_12) g12_13) g12_14) g12_15) g12_16) g12_17) g12_18) g12_19)
noncomputable def B11_0 : List Nat := [0xae76d72c712503ab4769806000ae76d72c712503ab47698060002b9db5cb1c4940ead1da6018002b9db5cb1c4940ead1da60180002b9db5cb1c4940ead1da6018002b9db5cb1c4940ead1da6018000ae76d72c712503ab47698060006d72c7b12039a476581a005cb1ec640ca91d9606802c7b1903a2476581a01ec640da91c96068b29036a475181ab16035987a241600172c7b61032a479581a00b1ed840e891e5606807b61039a472581a2d880e691d4606ad440da61e8905800b1eda40c851e9606807b69032a471581a2da40ca91d4606ad580c661289c5801eda40e851c96068b6903a2475181ab56039184a27160b69035a472181ab56039a84127162d580ca61e850584940ead1da60180000ae76d72c712503ab4769806000ae76d72c712503ab47698060002b9db5cb1c4940ead1da601800134cb1ec481268dd960680132c7b19042a376581a00b1ec641288dd9606807b19046a372581a2ca411a8dd4606ac582164de89058004cb1ed8410a8de5606802c7b6104a2379581a01ed841268dc96068b62049a375181ab51086937a2416002c7b69042137a581a01eda410a8dc56068b69042a375181ab56071a3492816007b6904a1372581a2da41288dd4606ad581e44d28a0582da41168dc8606ad581e68d04a058b56082937a141612503ab47698060000ae76d72c712503ab47698060003cf2c7b12049a736581a003cb1ec6410a9cd9606802c7b1904a2736581a01ec6411a9cc96068b29046a735181ab16075a8392416000f2c7b61042a739581a00b1ed841289ce5606807b61049a732581a2d881269cd4606ad441daa0e4905800b1eda41085ce9606807b69042a731581a2da410a9cd4606ad58106a0e49c5801eda41285cc96068b6904a2735181ab5604a183927160b69045a732181ab56079a83124162d581caa0e450584940ead1da60180000c30c3b12049a786531a000c30ec6410a9e194c6800c3b1904a2786531a00ec6411a9e094c68b29046a785131ab16375a849201600030c3b61042a789531a0030ed841289e254c6803b61049a782531a2d881269e144c6ad44ddaa12480580030eda41085e294c6803b69042a781531a2da410a9e144c6ad581c6a1248c5800eda41285e094c68b6904a2785131ab56079184a23160b69045a782131ab56079a84123162d58dcaa12440584940ead1da601800238e3069b4a237518120238c1a6d0a8dd4604823069b32547a1812026acc491d5a04ac481d961268c380238c18ad268dd4604823062b39547a18120246ce89d15a04ac641c961298c3808c18acd651e86048091b32a7456812b19076284a530e0091b72534a6812b190765842a30e2c641d961288c3ac5810a9e164c28008e3026b79a345181208c09ace55d286048019b3a24756812b61072584a930e023026b35974a18120066cca91d5a04ad841e4a1294c380066d094de9a04ad841e5610a8c38b61079584a230eb51042a786930a008c096cda51e86048012b39a4756812b69071284a530e0012b49537a6812b690715842a30e2da41c561288c3ad581069e0a4c280012b45937a6812b6907a1842530e2da41e861148c3ad581085e2a4c282da41e961048c3ad5810a9e064c28b56042a789130a12503ab476980600000ae76d72c712503ab4769806000ae76d72c712503ab47698060002b9db5cb1c4940ead1da601800134cb1ec490258de960680132c7b19402637a581a00b1ec650188de9606807b1940a6372581a2ca50194de8606ac59c164e289058004cb1ed8500a4de9606802c7b61409237a581a01ed8502a4dc96068b62409537a181ab51706938a2416002c7b69402137a581a01eda500a8dc56068b69402537a181ab56401a3792816007b6940a2371581a2da50148de8606ad590244de8a0582da50294dc8606ad590268dc4a058b56702938a141612503ab47698060000ae76d72c712503ab47698060003cf2c7b12439a706581a003cb1ec650ca9c19606802c7b1943a2706581a01ec650da9c096068b29436a705181ab16705983a2416000f2c7b61432a709581a00b1ed850e89c25606807b61439a702581a2d890e69c14606ad45c1a60e8905800b1eda50c85c29606807b69432a701581a2da50ca9c14606ad5900660e89c5801eda50e85c096068b6943a2705181ab56409183a27160b69435a702181ab56409a83127162d59c0a60e850584940ead1da60180000c30c3b12439a786501a000c30ec650ca9e19406800c3b1943a2786501a00ec650da9e094068b29436a785101ab16735984a201600030c3b61432a789501a0030ed850e89e25406803b61439a782501a2d890e69e14406ad45cda612880580030eda50c85e29406803b69432a781501a2da50ca9e14406ad59006a1e48c5800eda50e85e094068b6943a2785101ab56409187a23160b69435a782101ab56409a87123162d59cca612840584940ead1da6018001f7df0698ba2375141201f7c1a62ca8dd450481f0698b2547a1312026a2c491d58c4ac49c1aa1254c3801f7c18a2e68dd450481f0628b9547a131202462e89d158c4ac65c0aa1158c3807c18a2d651e84c480918b2a7456312b197062845a30e00918b2534a6712b19706a842530e2c65c1aa1148c3ac5900a5e168c28007df0268b9a345171207c09a2e55d284c480198ba24756312b61702a845930e01f0268b5974a131200662ca91d58c4ad85c24a1168c3800662c94de9904ad85c26a1094c38b61709a845230eb514029786a30a007c0962da51e84c480128b9a4756312b69401287a530e00128b9537a6412b694015872a30e2da500561e88c3ad590065e0a8c2800128b5937a6412b6940a1872530e2da502861d48c3ad590085e268c282da502961c48c3ad5900a5e068c28b56402978a130a12503ab476980600002b9db5cb1c4940ead1da6018000f3cb1ec491e68c19606800f2c7b19472a306581a00b1ec651e88c19606807b19476a302581a2ca51da8c14606ac59e1640e89058003cb1ed851ca8c25606802c7b6147a2309581a01ed851e68c096068b62479a305181ab51786903a2416002c7b69472130a581a01eda51ca8c056068b69472a305181ab56471a0392816007b6947a1302581a2da51e88c14606ad591e440e8a0582da51d68c08606ad591e680c4a058b56782903a141612503ab4769806000030c30ec491e68e1940680030c3b19472a386501a0030ec651e88e19406803b19476a382501a2ca51da8e14406ac59e164d288058000c30ed851ca8e25406800c3b6147a2389501a00ed851e68e094068b62479a385101ab51786934a2016000c3b69472138a501a00eda51ca8e054068b69472a385101ab56471a3892016003b6947a1382501a2da51e88e14406ad591e44e2880582da51d68e08406ad591e682048c58b56782934a101612503ab47698060004d34c1a6128add44c4804d3069842ab75131204c1a60c96de8504809a8312b756412b12786a049530e004d3062849ab75131204c18a0e56de8504809183a2b456712b19782a046530e0130628359b7a141202460caad159c4ac65e1881294c3802461c96d298c4ac65e1a81094c38b19786a045230eb164729085a30a00134c09a1e6ad144c48130268395b4a171200660e8add5904ad85e0a81254c3804c09a0d66d285c48019832ab756412b61789204a530e00198425b7a6312b61789a042530e2d85e2681148c3ad451ca421a8c280130258369b7a1412004a0e6add5904ada51c482168c38004a1256de98c4ada51c5420a8c38b69471508a230eb564719082a30a0004a1166de98c4ada51e842094c38b6947a1085230eb564721089a30a0b6947a5081230eb564729081a30a2d591ca42284c284940ead1da6018000030c30ec491e6a0194c680030c3b19472a806531a0030ec651e8a0194c6803b19476a802531a2ca51daa0144c6ac591e6a0d48058000c30ed851caa0254c6800c3b6147a2809531a00ed851e6a0094c68b62479a805131ab51479a8362016000c3b69472180a531a00eda51caa0054c68b69472a805131ab56471a8392016003b6947a1802531a2da51e8a0144c6ad591e460e880582ea61d950c8406ad591e6a0048c58ba98765432101612503ab47698060003cf3c1a61288ed45c4803cf069842a3b5171203c1a60c952e85c4809a83124b56712b1247a5809630e003cf062849a3b5171203c18a0e552e85c4809183a27b56412b19472580a630e00f06283594ba171202460ca9ed5904ac651e8a0158c3802461c94ee9904ac651e960098c38b1947a5806230eb164729805a30a000f3c09a1e68ed450480f02683957ba141200660e892d59c4ad851c9602a4c3803c09a0d65ee85048019832a4b56712b6147a2805930e001984253ba6712b6147a5802930e2d851e960248c3ad451ca601a8c2800f02583694ba1712004a0e692d59c4ada51c4a0168c38004a1254ee99c4ada51c5600a8c38b69471580a230eb564719802a30a0004a1164ee99c4ada51e860094c38b6947a1805230eb564721809a30a0b6947a5801230eb564729801a30a2d591ca60284c284940ead1da60180000c30c1a61288dd46c4800c3069842a3751b1200c1a60c951e86c4809a83124756b12b1247a5836900e000c3062849a3751b1200c18a0e551e86c4809183a27456b12b194725836a00e003062835947a1b1202460ca9d15ac4ac651e8a0d9403802461c94d29ac4ac651e960c98038b1947a5836200eb16349a785200a00030c09a1e68d146c4803026839574a1b1200660e891d5ac4ad851c960e6803800c09a0d65d286c48019832a4756b12b6147a2839500e0019842537a6b12b6147a5832900e2d851e960e4803ad44d269e188028003025836947a1b12004a0e691d5ac4ada51c4a0e94038004a1254de9ac4ada51c560ca8038b69471583a200eb56341a789200a02ea61d950c8404ada51e860c94038b6947a1835200eb56349178a200a0ba98765432100eb56349a781200a2ea61d950c8402aea61d950c84018002ea61d950c8400800]
def c11_0 : Holds (lvl 8 11 6 GE L12 L11_0 B11_0 = true) := ⟨by decide +kernel⟩
theorem g11_0 : AllGood 8 36169948434793600 15 11 L11_0 :=
  lvl_sound (by norm_num) geq g12 L11_0 B11_0 c11_0.out
noncomputable def B11_1 : List Nat := [0xaebaeb9e79ee88d159e2440a80009e7aebaebba24865379102a0009ebaebaee892159ce440a800aeb2bac8e3ba32948567012a08ee8ca5d15a004a8ba32978564012aab01584697322600009e7aebaebba28456379102a0009ebaebaee8a1195ce440a800aeb2bac7dfba39248567012a07ee8e49d15a004a8ba39278564012aab05184697322600027aebaebba27856349102a002bacaeb134ee9164e099c04a813ba35984267012a2e9165e098c04aaac15a1065cc898002bacaeb0f3ee91a4e149c04a80fba36984527012a2e91a5e148c04aaac1661185cc89800aebaebab09578264312200ac6d299e254c08382b49a78563010a000ac38df4cf1b4a678953020e0008df4cfaebac002baebac3ac00aebaee9ca4d15a004a80aebba79234568012a0aeea164d099c04a8ba86934527012a1b4a678953020e000237d33ebaeb000aebaeb0eb002baebba72938564012a02baee9e48e159004a82bba75948263012a2e9da52148c04a86d299e254c0838002baebaebacad269e158c0428002baebaebab795082643122001b6eea4d099e1440a81bba94825376102a2ea52099cd440aaad82055d248c9806eea61098dd440a8ba98425736102aab6401578923260ba97826345102aab8560419732262add6411860c8986d299e254c0838000237d33ebaeb000aebaeb0eb002baebba72984563012a02baee9e4a1158c04a82bba85974263012a2ea1a5d148c04a86d299e254c0838002baebaebacad269e158c0428002baebaebab79580264312200175eea4d149e1840a817ba94862375102a2ea52149cd840aaad82245d148c9805eea61148dd840a8ba98462735102aab6409178523260ba97852346102aab7698015432262add6601850c8986d299e254c0838000aebaebaeb2b49a78563010a000aebaebaead259e0940c488002cbba93456782102a02eea52194dc840a8ba94856732102aab60895741232600bba98456372102a2ea61195cc840aaad90255e048c982ea61d950c840aaad922541c48c98ba9876543210261b4a678953020e000aebaebac094d285e1a6c0800aebaead822491d44c880aebab6709248513220aead9e2481144c88ba987654321022ba98765432101e000414d289e1a6c086e51e960d880382b6349a785100a000]
def c11_1 : Holds (lvl 8 11 6 GE L12 L11_1 B11_1 = true) := ⟨by decide +kernel⟩
theorem g11_1 : AllGood 8 36169948434793600 15 11 L11_1 :=
  lvl_sound (by norm_num) geq g12 L11_1 B11_1 c11_1.out
noncomputable def B11_2 : List Nat := [0x1872569a461c996691875629a471c31eac40d5a1249ce809e79eac40d5a1249ce8000279c71842569a4610996691845629a6ac4e1941e490e80027aebaebaeac4e159c2490d8002baebaebab13856749203600078e38e8841254e1adca80238c51e8a0164ed8f823147a208593b63e051e88c1662d8faac421a5d148ca8000279c71742569a45d0996691745629a6ac60d581e490e80027aebaebaeac60d59c2490d8002baebaebab18356749203600077df7e8850164e1adca801f7c51caa0164ed8f81f1472a08593b63e051ca8c1662d8faac60195d248ca80009ebaebaebab178563092436000aebaebaeac5e158d2480d8001d34d3a213459086b72a004d31475283a90b63e04c51d4822a4ed8f81475203a98b63eab17859046232a000aebaebab248567391032003cf3ebab059846173226003cf2a859746b3012a03ca9d6521acc04a82a859346b7012aab35984617022e00030c3aeac52255cd880980030caa165d184c2ca8032a759486130b2a0aa164d185c2caaacd661189c04b800094d285e1a6c0981c960c692e4485b4a678923010e0008df4cf0c760725831a4b91216d299e248c0438002b8df4ebad6d299e248c04380028c0a55851c71eb0071eb01eb0f2a459786b3012a00030c3ac00c3ac03ac0ca9165e184c2ca80061ca55a91842956a45028a1d64ed8f805d0a55a91402a87593b63e050149e2a4ed8f981c960c692e448000ae37d3aeb5b4a678923010e000a3059261471c7ac01c7ac07ac3ca8d6611adc04a8000c30eb0030eb00eb032a359846170b2a001875926a4611649a9143a270598b63e01745926a4500a9cd662d8f81405273a98b63e60725831a4b9120001c71ebac094d285e1a6c08001c7aeba290415386b72a001ebae8a4c05521adca80aeba293415086b72a0aeadd64d186008b8ab75934628012e5b4a678923010e000aebaebab75904618322600aebaead92055ce4809801eae40c5a1149ce8ab93815076243aab90815746232a0ab98316075243aab98016745232a2ae5e0541188ca981c960c692e448006db6eae40c5a1149ce806dbab93815076243a06eae4e059c1490d8ab938167452036ab90815746232a006dbab98316075243a06eae5cc5a01490d8ab973168452036ab98016745232a01bab9781630524362ae5e058d1480daae5e0541188ca82ad52099ce440caadd64d186008b8ab75934628012e5b4a678923010e00002b8df4ebad6d299e248c04380028c1a49451c71eb0071eb01eb0f2a459386b7012a00030c3ac00c3ac03ac0ca9164e185c2ca80061da49691846925a450288dd662d8f805d1a49691402a37598b63e2ea61d950c840f981c960c692e44800071c7aeb02534a17869b0200071ebae8a41144e1adca8007aeba293051486b72a02bae8a4d14421adca82bab75983614022e2add660d89004b96d299e248c0438002baebaeadd6601850c89802baebab648917352026007ab90351846273a2ae4e1841d490eaae42185d148ca82ae60d441d890eaae60145d188ca8ab97851046232a60725831a4b91200175d7ab90351846273a0175eae4e1841d490e817ab9385170624362ae4e145d1880daae42185d148ca80175eae60d441d890e817ab9735180624362ae5cd4611880daae60145d188ca805eae5e144c1890d8ab978513462036ab97851046232a0ab648527391032ab75983614022e2add660d89004b96d299e248c0438000071c7aeb02534a17869b0200071ebae8a41194e06dca8007aeba294056381b72a02bae8a4d158206dca82bab75984613022e2add661188c04b96d299e248c0438002baebaead92255c048c9802baebab648957312026007ab90356841273a2ae4e1941c490eaae42195d048ca82ae60d581c490eaae60159d048ca8ab97856041232a60725831a4b912000b2cbab90356841273a00b2eae4e1941c490e80bab9385670124362ae4e159d0480daae42195d048ca800b2eea61d950c840e80bab9735680124362ae5cd5a10480daae60159d048ca802eae5e158c0490d8ba987654321036ab97856041232a0ba987654321032ab75984613022e2ea61d950c840b96d299e248c04380001c71c7b19076584a230e001c71ec65c1aa1148c3801c7b19786a045230e0aeb02534a17869b02000712947a5036b80e04a502960dadc384a50194deae06804a41e960dad0384a411a8dd6e068129036a475b81aab67892405132200ac6e51e960d880381b947a6805230e1b9476a805231a02b6479a8351016000]
def c11_2 : Holds (lvl 8 11 6 GE L12 L11_2 B11_2 = true) := ⟨by decide +kernel⟩
theorem g11_2 : AllGood 8 36169948434793600 15 11 L11_2 :=
  lvl_sound (by norm_num) geq g12 L11_2 B11_2 c11_2.out
noncomputable def B11_3 : List Nat := [0x5db4cf2c70e25485aac1d0d280005d33cb1c389621a5b04734a0002c71c39305612b40272c79e79305612b4000134cb1c70e4c1584ad0004cf2c70e24568ad90c1d28003cb1c38915ab2643074a002c79e79305612b40003c32c78214703b40233c38e38214703b4003c38e38214703b40070eacc99e2441151803ab32678914054627ba547698012342023ab326789504146ba4567892031420ab326789540146ba4567892301422e951e5a0c4810a0851c0ed0000134cb1c70e4c1584ad0004cf2c70e24694ad900dd28003cb1c3892a5b1640374a002c79e79305612b40003c32c77214803b401f3c37df7214803b4003c37df7214803b40070eacd89e2441151803ab36278914054627ba57469802134201fab362789504146ba4658792031420ab362789540146ba4658792301422e95d1a60c84109c85200ed00003c32c74217803b40133c34d34217803b4003c34d34217803b40070eac9e1a4c05511803ab27869305144627ba587694012342013ab278693415046ba4967852031420ab278693451046ba4967852301422e961da50c48109085e00ed000033cf3cf421783b04000c30c3421780b3402b60725831a4b912181c960c66d2849085e00ed000c312456039a78b3203c6e165c1a90c8a81b759086a4322a1b869035a7423a0031b859706243a2a06dd6421890e8a8aa1a51d44c2ce816d299e248c046800174cf0c30e0851c0ed0004cf0c30dc85200ed000f0c30d085e00ed003c30d81c960c692e448607258319b4a124217803b40004cf2c70e2688596c1d0d28003cb1c389a1b65207434a003c38e38214703b4000f2c70eea61d950c8412800f0df7dc85200ed000f0d34d085e00ed000c6c165e1a90c8a81b059786243a2a5b4a678923011a000acb2cb3c360725831a4b9120001c71cf0d81c960c66d2848000cf3cf421783b040030c3421780b3406305912b401b2c76db6305912b4002c76db6305912b40070eadc98e2441151803ab7263891405461bba947568021342023ab726389504146ba7564892031420ab726389540146ba7564892301422ea51d5a0c8410a0851c0ed0002c76db6305912b40070eadd88e2441151803ab7623891405461bba67459802134201fab762389504146ba8654792031420ab762389540146ba8654792301422e99d1660c84109c85200ed00070ead9e0a4c05511803ab6782930514461bba687594012342013ab678293415046ba7964852031420ab678293451046ba7964852301422e9a1d650c48109085e00ed0012056439a78b321b069835a7423a0a91a61d44c2ce96d299e248c0468000acb2cb3c360725831a4b9120001c71cf0d81c960c66d2848000cf3cf421783b040030c3421780b3405306912b40172c75d75306912b4002c75d75306912b40070eadc9a0e441151803ab72683914054617ba947658012342023ab726839504146ba7568492031420ab726839540146ba7568492301422ea51d960c4810a0851c0ed0002c75d75306912b40070eadd8a0e441151803ab76283914054617ba97465802134201fab762839504146ba8657492031420ab762839540146ba8657492301422ea5d1960c84109c85200ed00070ead9e248c05511803ab67892305144617ba687954021342013ab678923415046ba7968452031420ba987654321046ba7968452301422ea61d950c84109085e00ed0012056379a48b321b369085a7423a0a9da52144c2ce96d299e248c046800071c7aeb02534a17869b02000b2cb2d4c1a4ac5002cb2d4c1a4ac500b2d4c1a4ac50aead92255c048c98ab648957312026530692b1400071c71d4c1a46c9001c71d4c1a46c90071d4c1a46c90aeadd661184c0898ab759846230126530691b240010534a27869b02601872534a9b1218061c94eea50494c1a44ad001c7129405638ab73201c4a41d58e2ad0c8129035648ab732ab75984623013200b1b9785603a242a06e60159ce890a86e60d581e890e806e42195ce890a86e4e1941e890e81b9035684a273aab759846230132001c6e5e1580ca90a81b98056732a42a2a98756401b33a01b90865732a42a2a97865401b33a0aa51d5a0c6c0eaadd661188c04c805b9476a802131a000]
def c11_3 : Holds (lvl 8 11 6 GE L12 L11_3 B11_3 = true) := ⟨by decide +kernel⟩
theorem g11_3 : AllGood 8 36169948434793600 15 11 L11_3 :=
  lvl_sound (by norm_num) geq g12 L11_3 B11_3 c11_3.out
noncomputable def B11_4 : List Nat := [0xae78df0b73489a402b9e37c2dcd2269002b9e37c2dcd2269009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a4002b9e37c2dcd2269009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a4009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a401b4cf0ee2410de9004cf0ede410e2900f0ed241ce2900ece41d2292c24d1e29004cf0ede010e6900f0ed201ce6900ece01d2692c20d1e6900f0ed1c20e6900ecdc212692c1cd226900ecd021e692c10de2692c0d1e269004cf0dec224d2900f0d2c224de900cec2251e902ce251e900f0d2c1e4e2900cec1e522902cde522900cec125e2902cd25e2902d0e5e2900f0d2c1e0e6900cec1e126902cde126900cec121e6902cd21e6902d0e1e6900cec11e26902cd1e26902d0de26902dcd22690002b9e37c2dcd2269009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a4009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a40174cf0ee2410de9004cf0ede410e2900f0ed241ce2900ece41d2292c24d1e29004cf0ede010e6900f0ed201ce6900ece01d2692c20d1e6900f0ed1c20e6900ecdc212692c1cd226900ecd021e692c10de2692c0d1e269004cf0dec224d2900f0d2c224de900cec2251e902ce251e900f0d2c1e4e2900cec1e522902cde522900cec125e2902cd25e2902d0e5e2900f0d2c1e0e6900cec1e126902cde126900cec121e6902cd21e6902d0e1e6900cec11e26902cd1e26902d0de26902dcd22690009e37d3b034789a40237d30b43978a407d30b43879a4130b43789a40b73489a400b2cb0ee2410de9002cb0ede410e2900b0ed241ce2900ece41d2292c24d1e29002cb0ede010e6900b0ed201ce6900ece01d2692c20d1e6900b0ed1c20e6900ecdc212692c1cd226900ecd021e692c10de2692c0d1e269002cb0dec224d2900b0d2c224de900cec2251e902ce251e900b0d2c1e4e2900cec1e522902cde522900cec125e2902cd25e2902d0e5e2900b0d2c1e0e6900cec1e126902cde126900cec121e6902cd21e6902d0e1e6900cec11e26902cd1e26902d0de26902dcd226900071c70ee2410de9001c70ede410e290070ed241ce2900ece41d2292c24d1e29001c70ede010e690070ed201ce6900ece01d2692c20d1e690070ed1c20e6900ecdc212692c1cd226900ecd021e692c10de2692c0d1e269001c70dec224d290070d2c224de900cec2251e902ce251e90070d2c1e4e2900cec1e522902cde522900cec125e2902cd25e2902d0e5e290070d2c1e0e6900cec1e126902cde126900cec121e6902cd21e6902d0e1e6900cec11e26902cd1e26902d0de26902dcd22690002569341a78b0600,0xac39e37cec129e2500278df4cf0e80d1e26d0000c30c30c3ac00237d3b3a04789407d33b08a4794133b07a48943b04a789400278df4cf0e80d1e26d0000c30c30c3ac00237d3b3a04789407d33b08a4794133b07a48943b04a789400aebaeb07b3489a402baebac1ecd226900aebaee2810de502baede810e250aed281ce252ce811e2502badec228d250ad2c228de50ec2291e50ad2c1e8e250ec1e92250ec129e25000278df4cf0e80d1e26d0000c30c30c3ac00237d3b3a04789407d33b08a4794133b07a48943b04a789400aebaeb07b3489a402baebac1ecd226900aebaee2810de502baede810e250aed281ce252ce811e2502badec228d250ad2c228de50ec2291e50ad2c1e8e250ec1e92250ec129e25000aebaeb07b3489a402baebac1ecd226900aebaee2810de502baede810e250aed281ce252ce811e2502badec228d250ad2c228de50ec2291e50ad2c1e8e250ec1e92250ec129e25002baebaebae80d1e26d000aebac12ce5e2902bac12ce1e690ac12cde26901ecd22690002569341a78b060b69a7852431160eda69e0950042800]
def c11_4 : Holds (lvl 8 11 6 GE L12 L11_4 B11_4 = true) := ⟨by decide +kernel⟩
theorem g11_4 : AllGood 8 36169948434793600 15 11 L11_4 :=
  lvl_sound (by norm_num) geq g12 L11_4 B11_4 c11_4.out
noncomputable def B11_5 : List Nat := [0x278df4cf0e80d1e26d0003c39e3b4a03897400ae78df0ba3478940033cf3cf3cd2821e6d0000c30c30c128e1e6d00237ed280de2507ed280de612d280e25d000ae78df0ba3478940033cf3cf3cd2821e6d0000c30c30c128e1e6d00237ed280de2507ed280de612d280e25d00278df4cf0e80d1e26d0008df4ecc129e2501f4c2e8e11e504c2e8dd22502e8d1e25000cf3cf3b04a78940030c30b34a789400c3b8a03479403b7a034894b4a03789403b7a034984b4a037984b4a03897402baebaee280d1e500aebaede80d22502baed280de250b304a78940aebaede80d26102baed280de6100ba3847942baed280e25d00ba3748940ba347894000ae78df0ba3478940033cf3cf3cd2821e6d0000c30c30c128e1e6d00237ed280de2507ed280de612d280e25d00278df4cf0e80d1e26d0008df4ecc129e2501f4c2e8e11e504c2e8dd22502e8d1e25000cf3cf3b04a78940030c30b34a789400c3b8a03479403b7a034894b4a03789403b7a034984b4a037984b4a03897402baebaee280d1e500aebaede80d22502baed280de250b304a78940aebaede80d26102baed280de6100ba3847942baed280e25d00ba3748940ba34789400278df4cf0e80d1e26d0008df4ecc129e2501f4c2e8e11e504c2e8dd22502e8d1e25000cf3cf3b04a78940030c30b34a789400c3b8a03479403b7a034894b4a03789403b7a034984b4a037984b4a03897402baebaee280d1e500aebaede80d22502baed280de250b304a78940aebaede80d26102baed280de6100ba3847942baed280e25d00ba3748940ba347894001c71ebaed280de2500071ebac2a0ed1e5001ebac29ced22502bac290ede250aeba034789b40005280e25d14a0379845e80d261b304a7894014a0378945e80d2250ba38479406280d1e50ba3748940ba34789402b0b69a78524311602da69e1450c8582e6951d8a0c4680ee695e1890043800,0x9e37d33c30dc4224d2d000278df0ba3478940071c71c70c415a4d0a9e2c1800133c37b18903440237d33c30a7349b84007d33c30a7348b940133c30a8347b9400ba347894001c71c71c310569342a78b060004cf0dec6240d1008df4cf0c29cd26e1001f4cf0c29cd22e5004cf0c2a0d1ee5002e8d1e25001c71d33c310569342a78b060003c34d3b4a0389740033cfb3a04897400c3b0a3489741ec6240d1001c79e7b017834940078e317b08349407df18b07349402e8d1e2500298d1e251c3a203715496b85200e880dc5651ae148a203715896b4521983b04740070e88dc05521ae54803a237015846b952288dc05661ad14865cec12100312730a5896b452049cc29651ae14ac410c95e1aa538049cc29525ae14ac410c961daa538b104325986a74e9017834b4001c3a273015496b85200e89cc05651ae148a273015896b4521873b049400c48dc29661ad14812370a5846b952b140325796a84e012370a5486b952b140325976a84e2c500c9625a9d3a005e4d2d000c480de9625ad14812037a5946b852b134025786a94e012037a5496b852b134025876a94e2c4d009661a9d39c0624d2d002e8d1e25000071c71c70c415a4d0a9e2c1800133c37b18903440237d33c30a7349b84007d33c30a7348b940133c30a8347b9400ba3478940071c74cf0c415a4d0a9e2c18000f0d34ed280e25d000cf3ece81225d0030ec28d225d07b18903440071e79ec05e0d25001e38c5ec20d2501f7c62c1cd2500ba34789400a534789470caa25d6d0184d48032a8975b34610520aa25d6cc185148660ec11d001c32a8795b406135200caa5e16c1184d482a8795b30614521973b048400c850c16e61a9d48214305b976a852b104352796a84e0214305b786a952b104352976a84e2c410d4a25a9d3a405e0d2d00070ca9e616d0184d48032a7985b34610520a9e616cc18514861cec125003210435b986a752084d016e1daa54ac500d49e1aa53808410d6de1aa54ac500d4a1daa538b140352986a74e8017934b4003210345b986a7520840d16e5daa14ac4d0149e5aa1380840d16de1aa54ac4d014a5daa138b134052896a74e7018934b400ba34789400071c74cf0c415a4d0a9e2c18000f0d34ed280e25d000cf3ece81225d0030ec28d225d07b18903440071e79ec05e0d25001e38c5ec20d2501f7c62c1cd2500ba34789400a234789470caa25d5902c4d48032a8975634b10520aa25d58c2c5148660ec11d001c32a8795640b135200caa5e15812c4d482a8795630b14521973b048400c850c15a62e9d48214305697ba852b104356792a84e0214305678ba952b104356972a84e2c410d5a24a9d3a405e0d2d00070ca9e615902c4d48032a7985634b10520a9e6158c2c514861cec125003210435698ba752084d015a1eea54ac500d59e0aa53808410d59e2ea54ac500d5a1caa538b140356982a74e8017934b4003210345698ba7520840d15a5eea14ac4d0159e4aa1382ea61d950c8414ac4d015a5caa138ba98765432104e7018934b400ba347894001c71c7b017834940071c717b08349401c718b0734942bac290ede250ac28d2de250e812de2510569342a78b06000ac2da69e1490c4580b69a7851432160b9a547628311a00b69a7812435160b9a547268311a02e6991c4a0d469ec6240d1001c0da45e1492e8580361a78524b91603912476a8b51a00319a78524b616031a247698b51a00c4a51daa2d4682e8d1e2500c04961e692d84800]
def c11_5 : Holds (lvl 8 11 6 GE L12 L11_5 B11_5 = true) := ⟨by decide +kernel⟩
theorem g11_5 : AllGood 8 36169948434793600 15 11 L11_5 :=
  lvl_sound (by norm_num) geq g12 L11_5 B11_5 c11_5.out
noncomputable def B11_6 : List Nat := [0xc30c30c3ac00278df4cf0e80d1e26d000278df4cf0e80d1e26d0000c30c3b3a04789400c33b08a4794033b07a48943b04a7894002b9e37c1ecd2269009e37d33c3a034789b400237d304b3978a407d304b3879a41304b3789a407b3489a4009e37d33c3a034789b400237d304b3978a407d304b3879a41304b3789a407b3489a40030c30c12ce5e290030c12ce1e6900c12cde26901ecd2269000c30ee2810de50030ede810e2500ed281ce252ce811e250030dec228d2500d2c228de50ec2291e500d2c1e8e250ec1e92250ec129e250002b9e37c1ecd2269009e37d33c3a034789b400237d304b3978a407d304b3879a41304b3789a407b3489a4009e37d33c3a034789b400237d304b3978a407d304b3879a41304b3789a407b3489a40030c30c12ce5e290030c12ce1e6900c12cde26901ecd2269000c30ee2810de50030ede810e2500ed281ce252ce811e250030dec228d2500d2c228de50ec2291e500d2c1e8e250ec1e92250ec129e25000ae37d304b3978a407d304b3879a41304b3789a407b3489a402baebac3b3a07489400aebac30a83b479402bac30a73b48940ac30a43b7894030a34b7894ae80d1e26d000aebac0ee251e902bac0ede52290ac0ed25e29012ce5e2902bac0ede12690ac0ed21e69012ce1e690ac0ed1e269012cde26901ecd2269002baebac3b3a07489400aebac30a83b479402bac30a73b48940ac30a43b7894030a34b7894ae80d1e26d000aebac0ee251e902bac0ede52290ac0ed25e29012ce5e2902bac0ede12690ac0ed21e69012ce1e690ac0ed1e269012cde26901ecd22690002569341a78b064169a035287b1612da69e094c045800,0x279e37d33b09a4784009e37d33b09a4784027ac7d33eea410de10133dec268d2103d2c268de10ec2691e10009e37d33b09a4784027ac7d33eea410de10133dec268d2103d2c268de10ec2691e10027ac7d33eea410de10133dec268d2103d2c268de10ec2691e1009e79ca1d5aae50279ca1d5a6e909e7865479ab427765489ab4465789ab40000e37d33b09a47840237d33c3ac003654789a4d9521e693657849a4ec2691e100237d33c3ac003624789a4d8921e693627849a4ec2691e100ae79e7425789ab4001a4d1e290693748a41a51ce29ba904378400693847a41a520de97b09a348401a5e0d294b09a37843b09a478400237d33c3ac003524789a4d4921e693527849a4ec2691e100ae79e7426789ab400164d1e290593748a41651ce29ba904378400593847a416520de97b09a34840165e0d294b09a37843b09a478400ae79e7456789ab4000a4d1e290293748a40a51ce29ba904378400293847a40a520de97b09a348400a5e0d294b09a37843b09a478402735b9a78264010a0eda69e09500428ead5a1249c047802ae59e1490c48800,0xf0cf3cf3eb0003ac8df4cf3cea41d22d00000c30c3ac0237eea40de110038df4c30c2a4dd22d000274569a84a115a69dba9037844000cb2cb3eb00030c30eb008dfba9037844003ac8df4cf3cea41d22d0008df4c30c2a4dd22d0015d09a6a1584269a76ea40de1100278df4d149e2ae5008df4d149e26e901f4e1491e6ad04dd49226ad1149e26ad00ae76db452789ab400f9e79d149e2ae5009e79d149e26e901b6e1491e6ad06dd49226ad1149e26ad00039e79d149e2ae5009e79d149e26e901b6e1491e6ad06dd49226ad1149e26ad00452789a658c26921dba903478418c2691e1ba9034874ba90378440000cb2cb3eb00030c30eb008dfba9037844003ac8df4cf3cea41d22d0008df4c30c2a4dd22d0019d0966a1684259a76ea40de1100278df4d189e2ae5008df4d189e26e901f4e1891e6ad04dd89226ad1189e26ad00ae75d7462789ab400f9e79d189e2ae5009e79d189e26e90175e1891e6ad05dd89226ad1189e26ad00039e79d189e2ae5009e79d189e26e90175e1891e6ad05dd89226ad1189e26ad00462789a554c26921dba903478414c2691e1ba9034874ba903784400278df4d195e2ae5008df4d195e26e901f4e1951e6ad04dd95226ad1195e26ad00ae72cb465789ab400f9e79d195e2ae5009e79d195e26e900b2e1951e6ad02dd95226ad1195e26ad00039e79d195e2ae5009e79d195e26e900b2e1951e6ad02dd95226ad1195e26ad002309a78448c26921dba903478408c2691e1ba9034874ba9037844009e71c7ba90378440071c9d15aae501ca115aae50a1d5aae50071c9d15a6e901ca115a6e90a1d5a6e901a90378446a40d21d865479ab406a40d1e1765489ab4465789ab40270ab9678524312202ae59e1450c8886ad1d5a0e480c82b3ab5687924012e0ead661185c08b86ad1d5a0e480c809caad1e5a0d440b82ab4895706132e1ab4756839203202ab78954061322000]
def c11_6 : Holds (lvl 8 11 6 GE L12 L11_6 B11_6 = true) := ⟨by decide +kernel⟩
theorem g11_6 : AllGood 8 36169948434793600 15 11 L11_6 :=
  lvl_sound (by norm_num) geq g12 L11_6 B11_6 c11_6.out
noncomputable def B11_7 : List Nat := [0x237d33c30eb0000eb8dfb930a7844003e78dfba03978440033cf3ee4c29e11000c30ee80e5e1101f4e3b930a478404dfb930a487413b930a78449e8e41d22d2428dd22d0000ae37d30c24ead1e100038df4cf9e8e41d22d0000c30c30c24de922d001f4ee4c291e104ee4c2921d2e4c29e11000f8df4c39e428dd22d0003cf3cf3ce81e522d001f4ee80e51e104ee80e521d2e80e5e11003c39e7ba903784400f3cf0b93a478409e7ba039478427ba0394874ba03978440030c30ba39478406db6ee80e51e101b6ee80e521d06ee80e5e112ac1d0860d5a56824de922d001b6eea5d15a0c841581bba9785643210562e4c291e106eea61159cc84158b930a4874b930a7844000ae37d30c24ead1e100038df4cf9e8e41d22d0000c30c30c24de922d001f4ee4c291e104ee4c2921d2e4c29e11000f8df4c39e428dd22d0003cf3cf3ce81e522d001f4ee80e51e104ee80e521d2e80e5e11003c39e7ba903784400f3cf0b93a478409e7ba039478427ba0394874ba03978440030c30ba39478405d75ee80e51e10175ee80e521d05ee80e5e112ea61d950c8416824de922d00175eea5d1960c8415817ba9786543210562e4c291e105eea61d950c84158b930a4874b930a784400278df4cf3a09b4784008df4c3093ab478401f4e1951e6ad04dd95226ad1195e26ad00acb2e7ba039478402e7ba039487427ba0397844ace826d1e100030c30ba39478402cb865479ab40b765489ab4465789ab402a0397844a80e521db930a47840a80e51e1b930a4874b930a7844009c71c79ee4c291e1001c79ee4c2921d0079ee4c29e1109c24ead1e12790a3748b4000f3cf0b93a478401c7865479ab407765489ab4465789ab401930a784464c2921dba0394784064c291e1ba0394874ba039784402b9c2ada5e144d08d80c6e95e25900838ee965e189004a80ec695e24811838ead65e184108a85ab47968012326000,0x237d33c30e70008df0e6e8d1e01000c30c30c39c00133c38df9c249e0d2d000030c30c30c0a5e0d2d0007d33e3ba978563421072004cf7eea61d950c841c809ba347804002e7274cf0b278349401f8d33e33a0498b74007d33df3a0497b840034cf0c0a5e0d2d009ba3478040032cb4cf9c82e69e1950c45800133c39e771b435689a204e000f4d3ba039784403cfab903784402c9e0d25000c30c30c05d0d4a269ad38002e38ee481cd2101f7cac1e4d2109ba34780400c30c3b17432698a504e006db6c2c9e0d2501b6c2c9e0d2506e941d084e2da558a50742183b69560297834b4006db25087a143b696e06c941ce8612da5a825073a148b696aab93826745105601b25037a184b696a0940de8522da5aaae60c991d4415826e8d1e010000b9c9d33c2c9e0d25007e34cf8ce81262dd001f4cf7ce8125ee1000d33c30297834b4026e8d1e01000cb2d33e720b9a7865431160004cf0e79dc6d0d5a2688138003d34ee80e5e1100f3eae40de1100b27834940030c30c3017432689a5b4e000b8e3b9207348407df2b079348426e8d1e010030c30ee8261890c55d380175d70b278349405d70b278349417a50741238b69562941d04a0eda5580a5e0d2d00175eea61d950c841b817520431b87a696a14810c6de29a5aaae4e189d14415805d480d06e1e9a5a8ba98765432106aab98362475105609ba34780400272cb4cf2c82e69e1950c45800273d34ee80e5e1100f3eae40de1100b27834940237c39ba34780402e38cb0827b349401f7cb0728b349409e74a03978b4273a04978b4ba9876543210663a04978b400071c7765349b2401c7865349b24079ea502de0d09ea4c2de112158d26c9009a134780474a06578213b946128195e048ee5182c9e0d250074a05678213b946128159e048ee5182c9e0d250ba987654321062ba97856342105e2ea61d950c841780a5e0d2d000032cb9e713ba678954020e000b2cb143562b9402cb143562b9427ba0397844ab903784450d58ae500279c2ada5e144d08d8270ab69781534236270ab9678123454200c6e95e25900838ee965e189004a83ba5678294012a143562b940030c0e4491daae14680b30b917856a42360c2c65e15a908d8c2c85e1a6915080472a6039518b1a032514796a8b3a00c8591e56a2cea6e8d1e0100c184a1e6ad14498500c95e2a6cf85ba7869342102a000]
def c11_7 : Holds (lvl 8 11 6 GE L12 L11_7 B11_7 = true) := ⟨by decide +kernel⟩
theorem g11_7 : AllGood 8 36169948434793600 15 11 L11_7 :=
  lvl_sound (by norm_num) geq g12 L11_7 B11_7 c11_7.out
noncomputable def B11_8 : List Nat := [0x8df4cf0c2a4ed1e1002b9e37c26cd1e29002b9e37c26cd1e2900ae77d3856479ab413756489ab4456789ab400038df4cec2691e1000c38df09b3478a401f4cfba904378404cf7b09a34840f4b09a37843b09a4784000c38df09b3478a401f4cfba904378404cf7b09a34840f4b09a37843b09a47840039e79cec2691e1009e79cd951eae50279cd9522ae509cd95e2ae51195e2ae5009e79cd951e6e90279cd95226e909cd95e26e91195e26e90279e158d26ad09e158de6ad21591e6ad09dd58e26ad1d59226ad1159e26ad000038df4cec2691e1000c38df09b3478a401f4cfba904378404cf7b09a34840f4b09a37843b09a4784000c38df09b3478a401f4cfba904378404cf7b09a34840f4b09a37843b09a47840039e79cec2691e1009e79cd951eae50279cd9522ae509cd95e2ae51195e2ae5009e79cd951e6e90279cd95226e909cd95e26e91195e26e90279e158d26ad09e158de6ad21591e6ad09dd58e26ad1d59226ad1159e26ad0000c30c30c309a3478b4000d951e2693654879a4d95e12693b09a47840030c30ec0de5229000c30c12ce5e2901b6c26ce11e906c26cdd229026cd1e29000693478a41a4dd2290694738a6ea410de1001a4e11e90694837a5ec268d2100697834a52c268de10ec2691e100030c30ec0de5229000c30c12ce5e290175c26ce11e905c26cdd229026cd1e29000593478a4164dd2290594738a6ea410de100164e11e90594837a5ec268d2100597834a52c268de10ec2691e10002569341a78b0645b9a78263011612da69e094c04592ae49e1580c488104a980e55e2c6800,0x3cf3cf0c24ead1e1002b0e37ee4c29e11000f9c8df4c3093ab4784000e37d33cfa390748b400030c30c30937a48b4007d3b930a478413b930a4874b930a7844000f9c8df4c3093ab4784000e37d33cfa390748b400030c30c30937a48b4007d3b930a478413b930a4874b930a7844003cf3cf452789b3400f3cf8524739b40f7524839b44527839b400f0cf3eea40de11003cf3e1491ce6d03dd4920e6d1149e0e6d000c30c2e8e51e101b6cf8524739b406cf7524839b40f4527839b4452783b9401b3eae50c961d841c80fab9482537610722e4c291e103eae60c951d841c8b930a4874b930a7844000ae37d30c24ead1e100038df4e73e8e41d22d0004527809341491ce25052483796e4c29e1100278df4cf3a09b4784008df4c3093ab478401f4cfba039478404cfba03948740fba03978443ce81e522d024de922d0000e79e73c2a4ed1e100175cfba039478405cfba03948740fba03978440b93a4784e826d1e100030c30ba39478405d759a846b701235605d669e1ad0048d5859a746b8012356a0b7812496535a005a0397845680e521db930a47841680e51e1b930a4874b930a784400278df4cf3a09b4784008df4c3093ab478401f4cfba039478404cfba03948740fba03978443ce81e522d024de922d0000e79e73c2a4ed1e1000b2cfba039478402cfba03948740fba03978440b93a4784e826d1e100030c30ba39478402cb59a846170b235602d669e18502c8d5859a746180b2356a0b4716892535a002a0397844a80e521db930a47840a80e51e1b930a4874b930a7844009c71c7674259b3401c7684259b3407687259b343c24ead1e11149e26cd000f1c705391472b8a64201c14c591cae2a50805321476b8a942452783b940064c29e111930a48761491ce6d01930a4785d4920e6d1149e0e6d003c16e69e1890c4589d06da4e169c08d80c6e95e259008394291c9a2e44cb812ca95ce44218692ad660d841c8e87ba5984623012a000]
def c11_8 : Holds (lvl 8 11 6 GE L12 L11_8 B11_8 = true) := ⟨by decide +kernel⟩
theorem g11_8 : AllGood 8 36169948434793600 15 11 L11_8 :=
  lvl_sound (by norm_num) geq g12 L11_8 B11_8 c11_8.out
noncomputable def B11_9 : List Nat := [0x2b9e37ecc269e11003c38dfba9037844003c38dfba90378440033cf3d085e0ec1000c30d085e02cd01f4e0851c0ed04dc85200ed1085e00ed000ae78dfb309a784400b0c30eea40de11008df4cf0e8c1e522d0008df4cf0e4c1e922d001f4ecc2691e104ecc26921d2cc269e1100070c30eea40de11008df4cf0e8c1e522d0008df4cf0e4c1e922d001f4ecc2691e104ecc26921d2cc269e11000c36dbb309a784400f3cf3d085e0ec1003cf3d085e0ec101b6ecc2691e106ecc26921d2cc269e1100030c30d085e02cd000c30d085e02cd01b6ecc2691e106ecc26921d2cc269e11006309a78458c26921d8214703b418c2691e17214803b44217803b4000ae78dfb309a784400b0c30eea40de11008df4cf0e8c1e522d0008df4cf0e4c1e922d001f4ecc2691e104ecc26921d2cc269e1100070c30eea40de11008df4cf0e8c1e522d0008df4cf0e4c1e922d001f4ecc2691e104ecc26921d2cc269e11000c35d7b309a784400f3cf3d085e0ec1003cf3d085e0ec10175ecc2691e105ecc26921d2cc269e1100030c30d085e02cd000c30d085e02cd0175ecc2691e105ecc26921d2cc269e11005309a78454c26921d8214703b414c2691e17214803b44217803b400278df4d195e2ae5008df4d195e26e901f4e1951e6ad04dd95226ad1195e26ad003c32cbba903784400b2ebaeea40d1e1002ebaeea40d21d02baeea40de11046578ab9400b2e79eea40d1e1002e79eea40d21d0279eea40de110465789ba402a9037844aa40d21d865479ab40aa40d1e1765489ab4465789ab4003c31c7ba90378440071ebaeea40d1e1001ebaeea40d21d02baeea40de11046578ab940071e79eea40d1e1001e79eea40d21d0279eea40de110465789ba401a90378446a40d21d865479ab406a40d1e1765489ab4465789ab4003412a6039578b1a104a980e6de1469049a40d69e2cc811ae95e244c086a0a9651d840ece881b59036a4723a41269035a78b32012e695e184c086a289651d840ece88b156039a4723a41269035a78b3204ab56879230132000,0x1f4cf0e38d90c05e096ea51800133c37df643107825ba946000d95e12a54657839a430c2a4d1e2d00c3821305647ba95209e06d0d5a4289d38273ba9856742104e02a4d1e2d0002b9e37d3a309b7844002c32cb4d900960c69ee448003cb2cfa309b784400b8e392b041683a576a01f7e4ad005a0e95da803940ab78340a57461982b3563ba9856742104e000070c71cf607258391b4a1200131c74e502ade0d001e38e6941c58e0ad1a807df9a57016382b46a00e8c26de110169d18626c8d5a06d0d5a4289d3800030c30eae40de11000c30e6e811e0d01b6dba9b4826371508201b6ea6e1098dc542081b940ab7834a309b7844004cf6dba9b8726041537e004d3ba90378441bb9a7856341207a2e6a1d58d0481e8295d18660acd5800f3eac0e5e1106eea5e1590c841e8ba98756432107a05a746189b2356018d21c2e68855da6ac20591c94da89ab8016472536a821305647ba9520000ae78df4e8c26de11000b0cb2d364025831a7b912000f2cb3e8c26de11002e38c2965c58e0ad1a807df0a57916382b46a00e502ade0d0295d05a60acd58eea6159d0841380001c31c73d81c960e46d2848004c71d3940ab78340078e302b941683a576a01f7c0ad245a0e95da803a309b784405a741689b235681b435690a274e0000c30c3ab90378440030c39ba04783405d75ea6d2188dc5420805d7ba98765432108205e502ade0d28c26de1100133d75eea61d950c841f80134eea40de1105ee69e194d0481e8b9a8765341207a0a57416982b356003cfab039784417ba97865432107a2ea61d950c841e8169d05a26c8d580ba987654321076025931674ab86a0094e459d2ae1aa084c1591eea5480009cb2d32cd95e2ae500071cf1d195e26e9001c72c10d85e096ea51801cb043167825ba94609cd95e2ae51195e26e9000b0cb2eb64025831a7b912000b2cb2c5d288c1662d8f800b2cb1742a30598b63e0061d5aae500b2cf03b217869a454200b9c12995e246cc9182704a567891b324626e811e0d9ba8756041235e00187562a95e10a80d586e4f84adce5a02951081e1288c1586e4f84acde5a029510818756ab94001c31c79d81c960e46d2848001c71c7148a23095b763e001c71c520a80e56dd8f80287569ba401c74c2cc85e1a52950801e70a46578193b24609c29159e064ec918ab90378466ae1d590084d7800a1d586692a57469381b03e1b27396085a44202a54796381b03e1b23796085a4420a1d5a6e9000c30ab6978123453609c0a9651d860ece80a256471938b3a1ab7869342504602b72a56349180b2a1c51480e9a2e4f86ae1da4d09410809de8964d05822ca874125309ab863e1ba8769435204205ab78693412036000]
def c11_9 : Holds (lvl 8 11 6 GE L12 L11_9 B11_9 = true) := ⟨by decide +kernel⟩
theorem g11_9 : AllGood 8 36169948434793600 15 11 L11_9 :=
  lvl_sound (by norm_num) geq g12 L11_9 B11_9 c11_9.out
noncomputable def B11_10 : List Nat := [0x8df4cf0c30d0a9e15a42c4d480008df4cf0d42e991e4a0c468248e11ed0000f8c37d38a14703b4000cf3cf3ce48211ed00030c30c248e11ed004df7a14803b4134a17803b45b0a247193861a4a17803b4a49038b74000ae77d33c39ab0416372586e42a785690b13520000b7d32c350ba647928311a00137df7df230497b84004d34d3230794b840070cd925cae14069d823364972b8a015768920347b402309b4784001cf0c71d6c2891c64e1868008c71e38e2480d1ed00077df39b8a6207154560134ce6e018a9c551580f2309b47840c248e11ed29240e2dd0000cb3cf3c5d028ee100033cf3c5d028ee1006db6cd925cae14069d806db9ab8016432577a06e6ae10580c95de82309b4784000c36db364972b8a01576000c31743a0b841b0e6ae00591c94de8039ba8716345207a05d0e82e1006e3436a51b982077608d0daa46d6081dd88a14703b405d2ac0e1000ae77d33c3025981673ab46e42a785690b13520000b7d32c350ba647928311a00137df7df230497b84004d34d3230794b840070cd925eca14069d82336497b28a015768920347b402309b4784001cf0c71d6c2891c64e1868008c71e38e2480d1ed00077df39b8a2607154560134ce6e009a9c551580f2309b47840c248e11ed29240e2dd0000cb3cf3c5d028ee100033cf3c5d028ee1005d75cd925eca14069d805d79ab8061432577a05e6ae11840c95de82309b4784000c35d736497b28a01576000c31743a0b84170e6ae01851c94de8039ba8761345207a05d0e82e1005e3436a5b1972087608d0daa6c55c821d88a14703b405d2ac0e100272c32e1940eac5001c71e1951e6c902b9e70ba967851432420279c2e9961e450c908270ab6178293454202ae45e094d190a4681d5a12c8d88000b7d32cb50ba647928311a000b2c5d158ae50acb2e1940eac500b2e1940eac50174562b940071d05ca40e962d8e8074172a03598b63a1061680ee5c98c88c26d1e100d80961069ee449c51480e9a2e4f87142a30568b93e174562b94001cf0c71d6c2891c64e1868001c71c7230561ba40071c7230561ba401c7230561ba421951e6c9001c72cbb920347840070c4a82158dee521812a085634b978679a8b56041237200312a035687b94862ea61d950c84219e6a015ad048dc80b7a983564b210721ea60d590086dca9240e2dd00078a09147b53263a228dad1c540a4e9061680ee5c98c8128145e0a4ed90928149e058ee5184a05178263b9462309b4784000cb032164795a8b3a00d1c4980d6ae24e856047128a39b32174ab038402e029a51d448ece884b69035a1723a56047128a39b32040a567891b324240a567892b3146102959e246cc9185d2ac0e1003061a8792b4512614072583a9b3e1d0498c26ae14f88c1586e905ab8369071243a000,0x30c30eb008df4cf0c2a4ed1e1000ae37d30cec125e2900030c30c30a93b47840030cec2251e900cec1e52290ec125e290009e37d33c2cd29e25000f3cf3c30a93b478400f3c2ce291e503c2cde922502cd29e2500278df4cf0b34a7894008df4c33b04978a401f4cee4211e904cee41d2290ee411e29000c30c33b90478a400f068473a9419d20ea53b04978a40033684709a4d9d202690b34a789403960478a4e581d229ba90347840e58211e9ba9034874ba9037844000ae78df3b90478a40278df4cf0b37a4894008df4c33b07948a401f4cee4211e904cee41d2290ee411e29002b8df4c33b07948a401f4cee4211e904cee41d2290ee411e29000c30c30c2cde92250001611cea5057483a94115e0ea5ac2a4ed1e100034537a0985528dc2613b90478a400534a789414de92253b08947a4014e291e53b07948a43b04978a400278df4cf0b37a489401f4cee4211e904cee41d2290ee411e29003cb2cb0cec1e5229000ca11c2693274809a4c91e02699c2a4ed1e1000f420793a849241cea13b90478a403204978a4c81e52290b38a47940c82251e90b37a48940b34a7894001c71cf0c2a4ed1e1001041e4ea1149073a845e410ea1ac2cde92250010c5e826114a3709845e8d02619cec1e5229001a90378446a40d21d3b90847a406a40d1e13b90748a43b90478a40034519a036287b16105a6820acdd459c49581268e2cd8116e69e098c0459c6d64e1a8108d812da69cc8601459ec558c24a128d87ab56839140236000]
def c11_10 : Holds (lvl 8 11 6 GE L12 L11_10 B11_10 = true) := ⟨by decide +kernel⟩
theorem g11_10 : AllGood 8 36169948434793600 15 11 L11_10 :=
  lvl_sound (by norm_num) geq g12 L11_10 B11_10 c11_10.out
noncomputable def B11_11 : List Nat := [0x1b5cb1e7001c79c0f9e32dd58ee2490006d72e78e38c90d5a26d000134e78cb8d194de26d0009e33cf3654789b40278e38cd491e26d08cd891e26d0d951e26d00001c71e700f9e32d194ee249000f9e32dd94ee249003cfba0894734278c82ae5e1950c4880a11cee50004d32c71c76472b8934000f3c71df7289530ab4165200077df7c90d5a6e1007df7c90d5a2e500e8225ed1003cf1c74dca268c16d05948001d34d3273569b840134d3273568b9403a0894b7401cf3cc1adc862a5510803cf30b67218a9544203a08947b42a602d1cd00030c39c02e78cf5742b8934002e78cf6742b893400b2ee862558909e320ab8657491322138562b9400174cf0c30dd58ee2490002cb0c36dca24168d2d8548000db6db352479b8401b6db352478b9402a1896b5400b2c30d772890a534b615200035d75cd891e6e1005d75cd891e2e500a86256d90032cb306b17829a454200b2cc2d85e0a6915080a86255ad0a981b562401f2cf9e35742b8934002cf9e36742b893401194de2498e33ab9578624015e08cea6d61d890057820ab8657491322138562b94000f3cb9e320ab8657491322001d94d22498e38c9cd5a6e10238c9cd5a2e507653b892400d951e2a5365479a86e82251cd03654789a49d15a2a53ab9856742105e0274569a84ea6dd5a108417820ab9786543122028473b9400090d5a25d352478965148de25954326897449e12540e9add800d891e25546237895590c9625d127845903a6b7601194de249a981b56240273568945d48d225957326894449e02550e9add807623489559cc96251127805943a6b760765348926a606d589015d09a24d674258934491c194e2a6d282a602d1cd000,0x7df7cf7d36dda0d46e5082a280007df3df4d776835b19420a8a0001c77d5d1ae2a5009d15a2a52cb8c168da1c6e509d803d5d1ae2a518ee5c4a2815109d94d226d0000bac3cb3cf2d195e62ad0009e34d34653789b40071d30837a4b940274568a9534c168c61dae509d813768391b5420a8a1da0e6c55082a29194de26d0000f9e34657b8a940365478a94bb65478a94083ab479409e38e33654789b41195ee2a50231d80ec5e0a52950823174568a95ca6cd5920681980a980b4734000eb7d33ea602d1cd000d951c269065473a9690d59e61a7356498630297356481ab722a602d1cd000174568a9436d30d9d1662ad001c76d5a0dec65082a2801d356839b17420a8a09ea602d1cd020ead1e500033c36db0a739528461b5200030c3b65478a940065478a95b6e69cc056118ada81b9a738150462b6a19d1662ad000d951e2a53654789a5b50387b14926a8a140e12c5e49aa280a5cd59206adc801b6a8340b7912556069ce254118ada965022c9cd869e8069cc256118ada96501eca0d869e804957628ab1376a980b4734000174568a9435d30d5d1a62ad001c75d5a0dc6e5082a2801d3568391b7420a8a09ea602d1cd020ead1e500033c35d70a739258461b5200030c3b65478a940065478a9575e6d0c0861d969a8179a738510462b6a15d1a62ad000d951e2a53654789a57503871b4926a8a2ea61d950c842280a5cd59206adc80176a834b07912556069ce164118ada965020adcd869e8069cc166118ada96501cae0d869e803a571689b2476a980b47340005d15a2a59d194de245765348914491c194e26ad2801e37892543b601a6208cd26ca1d582858827456ab9415d1ae2a500d951e269365478a94ee695e188104a9c4a54d1ac229880d951e2a54ab9587620315e001951e2a5b74568a94065478a955d1ae2a506b307218495a42000,0x7df7df7d5d1ae26900134d34d33b64789a400ae78e336a4789b400fab08947343b08947a40037d33eac2251cd003c30ead51e24d03cf3ee98d225d00f3d690ee25d0ab0894734005c30ced91e26900d951e2694df7ced91e2690134ced91e26903b08947a400d891e2693cb2d5d1a26e900b3c5261d58ee882280f14983567ba208a0d951e6e1003cb2d5d1a62e900b3c5225d58ee882280f14893567ba208a0d951e2e500f5746b89a46745b89340003adf4cec2251e900ac30db4cf089473ab4001f4cfab089473404df7cf704893ab40134cf407893ab403b08947a400ac30ced91e26904df7ced91e2690134ced91e26903b08947a40071c73cd951e6e1001c73cd951e2e50104224e9d198043a769591e26d00a5147893478d94e106e5c82a2823653891b4720a8a15d1a26e90078d960d06e5c82a2823658391b4720a8a15d1a62e905746b89a4000c30c30c3089473ab4000d951e2694cfb98043a740f4b0893a743b08947a4001a11cea53694708a4da11c269ab54789340068473a954224de92c985384d1e254289ad5813470958a26b56ab0894734003654789a514de82254537a0984ed91e26900d951e2695b893a7406214e1a478590362b560691c1660d8ad58ec2251e9000cf719b5386a0423603dc6d64e1a8108d845ab2786903122321895b6404b69a7321805167a9b68351402361ead5a0e45008d95d1ae26901184a40e95e2c69d44980e6d229087b126309584a42000]
def c11_11 : Holds (lvl 8 11 6 GE L12 L11_11 B11_11 = true) := ⟨by decide +kernel⟩
theorem g11_11 : AllGood 8 36169948434793600 15 11 L11_11 :=
  lvl_sound (by norm_num) geq g12 L11_11 B11_11 c11_11.out
noncomputable def B11_12 : List Nat := [0x176df1c39db7682154b0a938a000171d75d75e10084d6da5e9a800072c39cb4a7160352b895600071c71d5242de884e19e80270e73a7150462b89720278dc495822690ed1816ad2185c0a4cd8941a86e500003ac9d71db9e72506a1b940005c30c70e35ab486170293360005c75d34e100acd45a5e9a8002c79dc495822690ed1801c7549027ab13867a04dda0ad5042a4e283a7150462b896a3a7150462b8972000038c31e3574169ba4009d71cf674159b0401c779823ba416506209e9451e6c101851e6e900030c30c3351470b94000c3362478ba421851c2a50cd891e2e903574169ba4362478ba4005e38cea6dd8a00551f809c9d05a2a505a976b842137601736ab859701242a15d05a2698a05412796b356063b027a1548942351470b940006cb4c76c5241cda2ac95b8003db1cf6d60865ae900037cb7d8c9e016e9065180170dfab02534168798e01f6c14921a8de46e481b534a08916b72861651ae0c869c1eaac094d05a1e6380005eb2c32df3a7160452b896a0005741629a4b2cb2d412ade45a0c9a801f1cb852406a3791b9200b034a58916b7286201285e6d94c9a929c580d4ae255800175d75d500ace05a5e9a80073e7541702638a9b3a007ad610a8c186de63819029d4a2e44d19e86d4d1a600a180071dcca1816e906518071e12409eac4d59e8165c8ee905a018920658c169eca2805e78420135ba7966a0274165a951ea5a2d48c05581452cda82249ce8dea562d89005c8582196ba4000fad71cf9d505c098e2a6ce800131cf4d60865ae9002c74cb4a7150362b8956001c78490b7a213567a09d452cda82249ce847a958b6230156582196ba400030cb2cb804ab79165326a00132d34c0d286255adca1800b2d41285e6da0c9a8136327b058a4194621490da81e46e48e9c54118ae25a8004c34eac084d15a1e63804d75402138b697a6a0ad61098c286de638640a7528b913467a1b5346980286004d3ba98765432109204d4d286241adca185946283b1a707aba98765432108e01cca2c15a90651a1082cd469e59a848195306a7b28a37a958b6240172000acf3cf3c5d09aae1003cf5497a02b8316320ae9451ce4186147ab9400962473a8674758a02b93163217426ab8400cf789035641ab2620174263a861c24d4509aadc827807b3a5421697221851eae525891eae1000c30c2acdc4a115a5f805741609a6b530a712896b4760033a948217056b2a09d0582a580a34b6792155606b3927415a8042362478ba409dc850158e2a6cf80a947218356b3e7b2041538a696e057ab684910322a85a946b732105605a729306148b2a8a5041273b695612ac1c4a0d5a568000,0x7db9c70e76dfba98765432109a00007c75e70d7347150a62b89720001cb9c32cdd0542c9aa25c8001c71c71d640986e900239e38502134b697a6a0278e00944e5a9d2da816ac2184d0a5cd9640986e900003acae71db9d5c05a6e90008c30c78c35ab08613429736000acb1e77812056b49a3760071c4ad24e2941d908133471056ab298720d841eae50008c30c78c35ab086134297360009d71e7718250496b3a760071c6c924c16a1d9080f3741052ba6987211841e6e900230c30e37146238a9b053e00030c38d851c0aa2e54cf80030c3491370ba400c3491370ba403491370ba4ba908624315782491370ba400238e30a9b862431578202b714635a8b9203e850231b496a76a0276147238a9b053e805231694ba76a05ab06731248936491370ba40006cf7c35dfa40253b168798e0002db1d36dcca55a84122e38006c73db723956401a8b8e000cb7e81094e186de63806c5d1a24ae94c1a8147698a52b036a0a248653791b920002d70d72ea0c25ed100075cf5d5850c9c22a6ce80175d75802b341697a6a0075da1c92c2944e62809c0596a5741b53a698028600072cb2d46500aa0ddace800b2cbb93a580167426a0072c5209d5ac2a4e2815c058a69094a58316b7286001c77b146305a8294201dcad18e294065087528603ba419460ae78520134ba7966a053ab869701242a4ba9687523015605a4b791086232a4ab968325701562a0865ad50003d31d33ea0865ad5000bac5c73d727016ab94002c74cb570169ba40071ceac061095e5a082753ab869701242a1692de442188caaa0865ad50002c32c32de4e96005ad09a8002d34d336107ab9400b2d00a9d5ae244d181356142037a8b93a12008ec565a9da8d841eae500134d328053a1796b46a02b46172035a8b93a79142305a8b63e0034c61095c29ace6280d841d2a5831945627ba0860ace14104a9eda628385014a2b7968a9b8a7623015496049502731b8a67a4ab968325701560003c35c33d200acd45a5e9a8003cf3cf461079ba400f3d0829d5a2e44d180f5194208a73b63a124ee0842995da91841e6e9000f3cfa93b821046576a0274197208a53b63a7164238a50b93e0033d9e0ad1442a4e2811841ce694b713520a6988609cd60106de89a6283580147b2a968aba98765432109604590278b13a67a4ba9687523015600030c33ab08124756982003461702538a9b3a1ec50d9422a49092541c84e2da9e800d065c0aa0d5ace872b436a8059142459072b8316a7a0752806b34a9146712805943a6b76027791405238a6b3e1c5900aa0d66cfa1480c6d1e9a5a814ead9e244108a92ea6195cc84158168ee60059d08a92ae6188dd44158a83097b44000]
def c11_12 : Holds (lvl 8 11 6 GE L12 L11_12 B11_12 = true) := ⟨by decide +kernel⟩
theorem g11_12 : AllGood 8 36169948434793600 15 11 L11_12 :=
  lvl_sound (by norm_num) geq g12 L11_12 B11_12 c11_12.out
noncomputable def B11_13 : List Nat := [0x234e38cb8e30a5976248b137a000174cb2c70d059e96600cada800172d31d40c9c6691ae0e858490a21b6733a143562b8400132d34d379142305a8b63e000f2cf3d40c9c6691ae0e800b2dc5900aa0d66cf817503214769a8b3a1421adea4490ce8148dd2e119cc962d1000177cb1c30c2909a0d46de63804db6d059e96600cada80005cb5d7491285b640072c71d61242886d9cce800b2cb2a607513849b4602b8dec0850d5a629a8152ae2580c49ce9244a16d90000c38c38c29249cc5ae14f8000d36c35086b7a912433a005d70c8c145225a9ecf802d354ab896031273a02c1450cae1e5a9e841b3208957a66a491285b64673258b4400074d7aeb54ab896031273a00074cd841eae504d3052374b842b4cd841eae504cd841eae50148dd2e100171c3205439687a1b8e2b7b021435698a6a003d73d244a16d9003025436978a1b8e0f82145039a7b68a0852436a7091b8e803514962a7b8a106cc82255e99a9244a16d9002b8c90295e1a6cc5182309ba861375247a0aad1a0c541e51a02e9c9a5144e280091432578a6b3e503214769a8b3a11480c6e1e9a5a8148dd2e100003db4c30c3237904a1568b8e00b7df4167a598032b6a000077cb1c758490a21b6733a000b1c30c0e18928565ee3803c3830654912a7b8e17812405a7396b8a000b2cb143562b8409e78e2c289d15a4c62809dd4804d2ea259a85032719a46b83a143562b840008cf3e72cf5032719a46b83a0001cf9cf570169ba40073cf570169ba403cf2a0483b740f2a0483b743d5c05a6e90a8120edd0008c30c3673258b440132c3903654821a7b8e137520134ba8966a000c34a607513829b4600d421adea4490ce84b130257896a6a673258b44001d39c1255c9a8c6e1e804d356b0278314a94604d00a9d5ae244d1803ab816942577a8305412a96b78a008d84108de962e4f86a4027319b853e70b2416935a86a05a4b983160723a2a0483b74001b1c71e61029ecd000c30ea0865ad500f6df08769a52b1347a01b6d589ecc229065181b0786a9b152437a0959d2acc22451a1d082946da4e2800171c71e61029ecd001c71c72a0561b940071cb9840a7b3401d145d80eea0a51827460a51b9833e58490a21b6733a00030d7037254961b8a7a017730214596a8b3e00dc992a4562cf90dc54298ae25a800c8590169ce26cf8519402a8376b3a1688de4422d90e8a81586e52a0865ad5000f0c36c3a82196b54000c30c3491370ba40030d3a82196b5400de881184e2e54f8415706a83b92465086b7a912433a00031c70d9cc962d1003c38a6342507b198e034b130257896a6a0078472a3b165098e81b9637a54028a0951406a7382b8e41b3208957a66a22c64d951e882299cc962d100030c855c1aa0ee5118033782b056914a4601206ce9895e5ea25054c09adea2802a5046137b983e5a2379108b643a1e4e96005ad09aaa0865ad500071cf0732451b96a87a0071c945d80eea125180747850a6129b34602104ec969a5dea1cda6c5688122800f7302419a56b83e01cc91856a6e0f91cc414ae9a61a815a62acdd0048e95c05a6e900778460a21b9533e0a45140dea2d8f92008ec565a9da81585080dea2e4e8d841eae5051b7638a24093a491370ba49840a7b34000,0x1f5cb8e33c9d16ce290000eb0f2cf3cf4527a38b4002b8cf3cf365478ab4003cf2cfa524738b408cf792b35648a106601611cee9000136df3cf083497ba4007cb1c71cf3a17608594b26a0004df3cf3c20d25ee900071cf243568ba402c72745b38a40f80a4173b29566a1d94d22ad000ad38d33d194de2ad00132c74c73b14208697a56a000f3c20de52e904c73c9cd5a2e900f083794ba43e0292dcc4a559a8465378ab4002b8cf0e4d51eae103cd025c962d86998365478ab40073cf0a3b716892547e026a02d1cd020e6d1e900270d74cf3c249cd592286dc80003ac2cb3cb3c1611cee90000cf0c9d16ce2900f3cf9b08a47340f41296a05b73896104a5681adce25a9491ce2d00009d15a2690c35d73c68c996e10001611ce695cf530871b4962a8a03d4c2106de58aa283654789a4249cd592286dc80019d09628d2cb3cd951e2e900b2dd94d22ad02d194de2ad0d951e2ad008d064980e95e2c69c94580e6e129080f721a6349580b2a15c2a0992e44cb9c8654d1ae02978128ada1d64c04b89d16ce290000db0c36cf7524a38b400030c33cf4527a38b4000c30ee40e11e9002e4e11e96742508349d158e2993547ab840009d160da92df3cad4250c69e1a6803d50a0ec25e859c82745638a45025e94e18ae2800b4cf6950147ba3829a00f54289b037a167209d158e2914093a57862b8a009d158e299a80b47340839b47a40035d30c22dce9525849c800b2d5da12824ec49c80b57689a043b127219d09628d0839b47a4009d0d4229935470a857b3084157962a8a2cc21c55258aa2822dce9525849c8015ca42a0d2d854852ce0a41d5a9a814b30298756a6a0a35716892b47600674258a34b8c62e5d94d2882282318b936574a208a02e4e11e90839b47a40365472a856e25d850288e585b8946170a2396365478ab4011ac95ce8422469dae961248c04a87ba168392045427ba9584623015e063b07218459a46000]
def c11_13 : Holds (lvl 8 11 6 GE L12 L11_13 B11_13 = true) := ⟨by decide +kernel⟩
theorem g11_13 : AllGood 8 36169948434793600 15 11 L11_13 :=
  lvl_sound (by norm_num) geq g12 L11_13 B11_13 c11_13.out
noncomputable def B11_14 : List Nat := [0x6d72c71cf0fb74253a8400236cf3cb1d810de4a2c5690800030cfb52473a840452793a84fb52473a843cf503476b8921a7603d40d1d8a26c69d81487095326ab4a60437928b15a4200005d72cf3cf3eac0950c5a1e6380002cb2cb2cb63087124ab598e0006cf3cf8219503674ba72007c72745b3a841b3dd4920ead0952473a849d16cea10005cf2cf3cf8219503674ba720002cf3cf3eac0850d5a1e638002cb2cb63084127ab598e00952473a85149e0ead003c1491cea1674253a84f3a5082174b696e0e9420add05a5b81491cee10025491cea14527b3a84952473a849d160ead0001db6d32db03142975a8b63e0006db5cb7cd080562e9e59b8006c77c73dd4920ead0019d094ea16db5964b37208a17607dd0e549806a2e38743952a0168b8e3420158ba7966e000172eb1c71dd4920ead0001c71c7640a7128953b3e00174253a8471c14658dc922add80f543972a0168b8e150e5c9806a2e39c86581160ee9b800030c35cec085295a1e6380030cb3b0214856a798e001491cea16ba3751802944287a95b36240172002d77b3624915a804203cf8106275b9a347a07b86901a5234428946235b1a707a00b3e04189eae54d1e81ecd8928566010a25188eac55c1e811418a2866dccc8e4095ac52a40946d9000052473a8476c30dae8dd4600a51080034d33b0254a168798e00b2cec095205a9e638131d149e0ead03420b571a8966e87a95b362401720004c74c73d149e0ead0019d094ea14d35a63147b08927604dd0e409946a2e38743902a5168b8e3420b571a8966e0005d094ea11c70519237648ab7603d50e40a9c5a2e38543902671a8b8e3519208647ab6e003cf8106b7529a347a03d1418a2866dccc88106b7a295347a390256b1407b86a0295134428946b3521a707a2251ace8855c1eaa40946d9000052473a8630c7b52473a8400c34782095316ab4a00c10e5c5a14ae9d80439712856ba766ba37518029442000cf7809316425ab6e04527b3a843de024c5509aadb895247ab84274583ab4009d158ea11d525e882e0c58c860532a71b84942361470b940acf5497a20b8316320674253a860ae4e951d841c801ed491cea105d094ea1b52473a841ae4c91c422950a9851e6c10174253a861c24c5509aadc84527b3a84000,0x7df0c30c33b0784a94001f2cb2cf0b3794a84001c71cf0b47a398400e181d2a54860739a5258dc2296743801ba259820007cb5cb2d2e01ce6900075c71cee01d2a500053794a84151e8e613a9450875a6d2080dc56a08001cb1c73b8074a9400c81e12a53427a08942a090e5d6a3b8124905782004107839a50c5e4229098134a758eae04a5141e0800d3133dc86d822a4d15f804c372b1603a58497e076ab983514023681ba637954028200f0dec4981164e29f81ea6da0c54108da2c698dd6410a081ead5a0048d24da2ac58c0951e60879ba683150427e000030d305cb1d33c30526187a934b9a000174cf3cf0cea52c21d0004705839a4f1cf761b5389a0423600b3dc66d4e299008d80c81e12a54107839a5c86d822a4d15f80004cb0c30c2a12ce5d0011cca4229053794a8470ddac64c14a128d810c5e422971b5934a28063672b1603a58497e0004c14de52a14860739a42d1e8e610014de52a1ad376ab98351402360320784a9416e451e98e0a68000f1c30c30983b4a74004107839a4151e8e612c37b915302648a3603427a0895ec564d0a8218d9ec4981164e29f8000f0547a3984e181d2a50b3794a8400547a398673dea6da0c54108d81041e0e690b591476a8329a0003386074a94ec1e12a503427a08950c5e42290dead5a0048d24d809b51482637a9a00386074a94ee01d2a50f4c34b93708a404b80739a43b8074a942a80439746600d29d79ba683150427e04b80739a43b8074a94000,0xbadf6e2c9659e9002cb2cb1b92567a40150d9e2a57db8b25967a4008c71c7ab15967840237db1b92567a407db2b85a67940150d9c661a21695784689a15e55b36719840543671984660995e91c72971b5684072961b57842951b678405b0671a2400543678a94b7db8b25967a407db1b92567a416d19e2a50150d9e2a51a2685796885a55e15b4678a941b5e2c9e55a905e2c9a55e922c9659e902835a6794a0da95e58b27956a40a0de95a58b26957a48b25967a40015019e2a59c30eac5e55a100eac5a55e12ac5659e1008c30c6e49d5a900c6e4995e906e4959e901b5dd0d5a26d05d90d5e26d150d9e26d05b4678a9401982657a471a26857958c2a11d466c96801982657a6085a55e95b367198401a2685794a05a95e55b0671a242885a55e11ab9847620355a16d19e2a5000]
def c11_14 : Holds (lvl 8 11 6 GE L12 L11_14 B11_14 = true) := ⟨by decide +kernel⟩
theorem g11_14 : AllGood 8 36169948434793600 15 11 L11_14 :=
  lvl_sound (by norm_num) geq g12 L11_14 B11_14 c11_14.out
noncomputable def B11_15 : List Nat := [0x8c77c6d71b42756840237cb2ee44a19d5007c71c71c611e55ad002ba5617940271c71ee08659d5008db5c6d09d5a101b5cad05d5a506d78714b5694001c71e6e9585c90271a3562974f2ee44a15d902ee44a19d506d09d5a100077cae9585e501e68d585c91ed85e10c2a54a28b6178340a9528a1847956b400e44a19d5391285765e815866d02ba56179400238db5cad05d5a5002cb2ee44a19d501b5c6d09d5a1002cb1e6e9585c900a105d5a52a056179430c6e958a5d00c6e958a5d0ad05d5a5000b7cbb91285764b9128675400651a2974a81585e5240175696e44a15d92e44a19d50008c71c7b8219675400a81585255a06714949185d6a5b9128675400995e86255821967a5a08655e92b41756940a82196756a08655d91b42756842a08659d5a821957661c52d5a5000a105d5a52c7169047835ab25a12086559d9ba561724012086559d4a1562976d9468a5d0ae9585e500a105d5a581a5627956ae610c99c05c8146dce2688119394ac11e284e59786ba98475230156000,0x1c30d70038c5cb1cdd82c9450022a4959c50c38b92567141b5cb0871b256405cb0861b257422e4959c500233cf1ba25678401a9256785b5cb1b367258405cb1b367258406e8959e1009524a678471d32e549a9ee1007d72ea45158c1e0ae481f2514968037ab927301625b400071d32e549e9ae1006d72cd4192684a1ee481b2514698037ab926301725b4001c71e268959ed0254aad9e1294a6d9c500038c1d72e2c19c945000d72c6cd9c961006a4959e15cb0763b2584001c30e2e4959c5004c19c9611a92506746a4941d994367ab8400da89461d3d72ee0c5895d0172c2186c95d08b925671408a92567144e19c9695b204381a7967216c810dc6a259c8dd82c9450001a9256786549e8da19526a37846e8959e1006a4959e10d72c6cd9c9610172c6cd9c96101ba25678420059c965705312948b6a421c14c86d225a90829094ee10004c19c9617db952ab678408306725144e8959e15a608741b3927216981e106ce49ca94a6d9c5001306725864a0059d578a36b140295421e28ed8500a550a50d9eae10144900e5ae1e94856a5e0d8902db852193476b80a62000,0x7ac8d72dacde8961007db1ea6c959c501f6cae5619e9003e33cf1b82567a40235cb6b37a2584172cdd8ad629002b1c71ea6c959c500a415869d052691a74b1d48d9c62d01c8d59c62d288d9d62d0006d75cb1dd49a46ad00175cb1d949e46ad002b95867a42824959c55cb18b5726a4062c9d5a905cb18b5627a4062c995e90ae5619e90001c71c72b18a56740071c76b37a258405cba3b6725140071c72b95867a407dba9b25671401c7294561a75149a469d2b95867a400a51619e91482657a4521589e9ba815267401482756a45215c9a93a81b25742a6c959c50004e19c9691892567a4698d49e11a73526846e0959e9001892567a4609a55e91856927a5acde896101826957a4615a49e93762b58a4001386725a4698d49e11a7352684ae5619e901a635278469cd49a12b95867a400d9c94629925671a8564acd21a9c05981405cd20aa6d93800,0xc3ac03acac71cacd9c569000f3d71b82a567405eb5c72b36715a4072b36715a48216b57a400030cb1b95a267402cb2cb9516b27a402b2c75b06712a4003c36d72c7703251ab400170d72c7703261ab4007cb1c66095ed901cacd9c5690a6169ed900170d72c7603271ab4006cb1c66095add01cacd9c5690a6169add002cb1d624699ed006e56899d06e0a959d0003ac9cb1d6c19c4a9008c31cacd9c56902b1c660a959d2b36715a4003cf5c6e0a959d008c19c6691985a367466168dd91982a5676085ad5e900175d71b82a5674031cacd9c56901cacd9c5692085ad5e9005206719a60499d6695802349167ba6601982a56756c08d2459e2998acd9c5690000c32c6e56899d014c19c6291982a0674660a81d92306715a46616899d1295a67b4000b2cb1b95a26740b1d6c19c4a901d6c19c4a92545ac9e9002536718a64559ca2958203471a9b66601985a26756c80d1c6a619996c19c4a9001f6c8c19c5691b82a567408123657a60495cda9586239410b7a6608125637a5618a4d042de9985306712a46e56899d009150627a64549c1a9572649b1a3806609152607a55c9a52c68e01982306715a46e0a959d0164840d1ade294800,0x2b9e37db5e84a2d9d5000140672a948c19c6697db2c4259caad01f6e50d9ca15109672ab4000140672a954c19c6297db5c4e19d6ad01f6e1019d649138675ab40005019caa5a4367185471c7813675ab405b36718a42b06719a4002306719a54c19c6297db5c9219d66d01f6e1019d6492486759b40008c19c669943672854b2cb8246759b405b46728941b0672a94014c19c62984067592575cb9456728b402b46759841b3675a8405cb1d8c11e2496e85f805d660499e99b467285402ca60559e98b46759240a60559e92b467598401c6a0959e58b3675a1406a0959e51b3675a8406a4959e11b0672a9469ba783150427e000]
def c11_15 : Holds (lvl 8 11 6 GE L12 L11_15 B11_15 = true) := ⟨by decide +kernel⟩
theorem g11_15 : AllGood 8 36169948434793600 15 11 L11_15 :=
  lvl_sound (by norm_num) geq g12 L11_15 B11_15 c11_15.out
noncomputable def B11_16 : List Nat := [0x9df9df5c1852e29500134d75ca05ed5a900ad75d205ed6991d852d6a1000b0c71c30e55c61ae90008c71e5942c6290ac71c7174685ab409650b18a4001c31c79650b18a40078ca966c5a10170cf3c79650b18a4006cf1e5c861ad501e69c49ad51d852d6a1001c71ca119d6e90072a59b16841e240a9d584d2de85928a16b401c782a9074b13567a02817b56a49a82b165400137c71c71c7208561ba40000c35d70c7248165ba4000a059d6692a56917869c8615a50614b8a54002cb2d34c770156ab8400259420529140569a84920596692817b56a400b0cb7614b5a840ad75b082496137a5e16ce6a1d8410979d852d6a1005c821586696a305741298b5605d9cd04294ae2558583769ba12405e16411a2c869cd79ec940650e9a2582817b56a400030c30c30e5145a2e90000cb2c31e55c61ae900259404a29701562a84920581692a51906845d1a16ad000761452a84a055d1a99451628a65942c6290239571826a5aa5ee0048d155807582b047a13965e19eea61148c055859ab384210765e9650b18a4698ba7012345960005d1a01691405678a4821585e92a59b168401c75867394012ba5e151a421cc6ac978a966c5a100920595e9671430892ba55618168de2ca50559d42c85a0ea525801b701564a85a0425d0c96ad58251458229609817ab25435614252a0c5adca18076857ba0321495616092adc05a4d79d8062d48d26a5819ee16924840d594252a0c5adca18152a0ae4c59c17a6a0ac5951821c6e68950e58000]
def c11_16 : Holds (lvl 8 11 6 GE L12 L11_16 B11_16 = true) := ⟨by decide +kernel⟩
theorem g11_16 : AllGood 8 36169948434793600 15 11 L11_16 :=
  lvl_sound (by norm_num) geq g12 L11_16 B11_16 c11_16.out
theorem g11 : AllGood 8 36169948434793600 15 11 L11 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g11_0 g11_1) g11_2) g11_3) g11_4) g11_5) g11_6) g11_7) g11_8) g11_9) g11_10) g11_11) g11_12) g11_13) g11_14) g11_15) g11_16)
noncomputable def B10_0 : List Nat := [0x172c74cf0e8048dd5a12438000b1d33c3a01273968450e00072cb0e804a1d94d24380071c3a01247968350e0279e7a10356879240a000279d32c7a10726389540e00b1e881184e255c3807a01687253490e280651c9a0d43a842158de4902800273cb1e841c990e5603802c7a20461739580e01e80961d84d2438a02647918350ea10759836240a00030c3a10726489530e0030e881185e254c3803a10496782530e2881159e244c3a84dd6611880280238e3a01938257460a0238e8065cc961182823a01978253460a28c65e1490182a8054e1a51c818000279d32c7a18026379540e00b1e8a0184d255c3807a06287153490e282451c9a0d43a85c158e24902800273cb1e8600990e55c3802c7a28061739540e01e8149e184d2438a09247618350ea17056839240a00030c3a18026479530e0030e8a0185d254c3803a14069782530e28a0159d244c3a85cd5a124802801f7dfa06138257490a01f7e8185cc96124281fa06178253490a28d85e1490242a8144dda5208180009cf2c7a18726039540e00b1e8a11840e55c3807a05678213490e282591c860d43a85e1580e49028000c30e861c981254c3800c3a28461079530e00e851da42094c38a28456079130ea17856349200a004d34e81a4e055d082804d3a06973158420a04e81a5e054d0828a36978124050aa0563719482060000c30e861c990254c3800c3a28461709530e00e851da60094c38a28456709130ea14769835200a003cf3e81a4e085d142803cfa06973218450a03e81a5e084d1428a36978514020aa06947513820600030c3a06938257410a0030e81a5cc961042803a06978253410a28da5e1490042a84d1a5e094018004158d0a5e2808008df4cf0c4158d0a5e2808008df4cf0c4158d0a5e280800237d33c31056342978a0200133c3a71203698450e00f0e981084e255c3803a60421739580e2981085e254c3a9c640d4a1182800f0e9a0084d255c3803a68021739540e29a0085d254c3a9d840d4a1242800e9a10840e55c38a68421079530ea76903128450a0a68421709530ea76903518420a29da40d4a104284158d0a5e28080008df4cf0c4158d0a5e2808002cb0e9c482194d243802c3a71508263490e00e9c542188d2438a60429781530ea71908523460a002c3a75108263490e00e9d442188d2438a64029781530ea76108523490a003a75608123490e2991ca42054c3a9da42048d14282991ca60054c3a9da42144d0828a76908523410a1056342978a020001c70e90481da60d43801c3a42607198350e00e90641d8a0d438a50426789130ea41938527060a001c3a49207168350e00e92441d8a0d438a58026749130ea46138527090a003a49607128350e29610981e44c3a91a4e049c14282961099c244c3a91a4e145c0828a46938527010a1056342978a02001b6dba50316849270a01b6e941c64d18a0281ba50419836270a2941c661188c2a941065e188c1801b6e950064dd8a0281ba54016839270a29500661d88c2a950059e248c1806e951c640d8a028a54719386200aa4560719382060a54719836200aa369075148206294d065e0980184158d0a5e2808000237d33c31056342978a02000b2c3a71280653490e00b0e9c560098d243803a71580623490e2981249e054c3a9c660094d182800b0e9d4a0058d243803a75280613490e2990245e094c3a9d860094d242800e9d5a0084d2438a64791082530ea76980153420a0a64791802530ea76980213450a29da60094d04284158d0a5e280800071c3a41270968350e0070e9065c09a0d43803a42670918350e2941189e244c3a9065cd4a018280070e9245c09a0d43803a49270618350e2960189d244c3a9185cd4a0242800e9259c0860d438a58462079130ea46973128050a0a58462709130ea46973518020a291a5cd4a004284158d0a5e2808005d75e940d861249c2805d7a50761349280a05e9412460d89c28a50761849230aa504217869306005d7a54061379280a05e9501860e49c28a54061879230aa540217896306017a54761039280a2951d84e24802a9158c065e08182951d860e4802a8da50145e0818a5346178290061056342978a02000071c3a71284690350e0070e9c5a10a40d43803a71684920350e2981255e084c3a9065e148c18280070e9d8a10640d43803a76284910350e2990165e084c3a9185e148c242800e9259e0840d438a64759082130ea46978123050a0a98765432100ea46978513020a291a5e148c04284158d0a5e2808002cb2e940da61049c2802cba50769341280a02e941da60c49028a50769841230aa504297816306002cba54069371280a02e9501a60c49c28a54069871230aa54026781930600ba54769031280a2951da42048c2a951c982064c182951da60048c2a89e1590064c18a5346978120061056342978a020001c71e940c9a1e4502801c7a50826379140a01e941ca60d85028a53729846100aa504297861306001c7a57026389140a01e95c09a0e45028a57326849100aa540267891306007a57826039140a295e098d24402a951c982244c182a61d950c8402a89e1590244c18a9876543210061056342978a02002a61d950c8400800]
def c10_0 : Holds (lvl 8 10 6 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 8 36169948434793600 15 10 L10_0 :=
  lvl_sound (by norm_num) geq g11 L10_0 B10_0 c10_0.out
noncomputable def B10_1 : List Nat := [0x278df4cf0c0d1c4aa15a44800278df4cf0c0d1c4aa15a4480009e37d33c3034712a8569120008df4cf0c29e15a4c85088007d33c304a8569321722004cf0c11e95a4c8608803c3047856a32192200c11e15a6884c880478569321a22034712a85691200009e37d33c3034712a8569120008df4cf0c29e148e585088007d33c304a8523961722004cf0c11e948e58608803c3047852a96132200c11e148e9864880478523961a22034712a856912000237d33c30a78619325422001f4cf0c12a1864c95c880133c3047a61932582200f0c11e1868c96488030478619a25322011e1864c968880d1c4aa15a44800133c31897a2035641e00f0c624289cd59078031893a2075641e05e0e88115a47a80e45a1d4906800f0c602689cd59078031837a2095641e05d22880d5a47a820c5a5d4906800c600e89e5590781840a2735691ea08915376241a01743a2085691ea08916735241a28224591d48c6a81e05a5094c58003c31098a2735641e00c4e5e8821590781378a2045691ea70316985241a0031093a2785641e04e0289d15a47a9c2454e18906804dd288215a47a9c245a0d49068a70916485231aa408169725316000c40e289e5590781348a2705691ea78015396241a01347a2085691ea78016935241a29e00592548c6a91c05a6094c5801340a2785691ea78915036241a29e2454d18806a91e0542588c5829e24590d4806a91e0564188c58a478169325016034712a8569120000278df4cf0c0d1c4aa15a44800237d33c30a78259361422001f4cf0c12a0964d85c880133c3047a25936182200f0c11e0968d86488030478259a61322011e0964d868880d1c4aa15a4480008df4cf0c29e058e495088007d33c304a8163925722004cf0c11e858e49608803c3047816a92532200c11e058e8964880478163925a22034712a8569120004cf0c625ca81158c7803c318902a745631e00c5e0ca8255907818932a045671ea03961475281a003c318092a745631e00c5d20a82558c7818372a045691ea08361475291a00318402a795631e0600ca9d15a47a822544dd8906805d0ca8255a07a8225850d49c68a08951476231aa078519426316000f0c4260a9d158c780313782a095641e04e5ca8115a07a9c0d85214a46800c4e00a9e55907810932a745681ea70951386241a013742a095681ea70961435281a29c25452188c6a9021465c98c5800313482a795601e040e0a9d15a47a9e0144e58906804d1ca8255a07a9e01850d4a468a78051496231aa470519826316004d00a9e55a07a9e25440d89068a78951346201aa4782109653160a78951436201aa478219065316291e1464c980580d1c4aa15a448000237d33c30a78129365422001f4cf0c12a04a4d95c880133c3047a12936582200f0c11e04a8d96488030478129a653222a61d950c840880d1c4aa15a448000b2c318972503a641e00b0c624095ce990780318932507a641e05e0c94129a47a80e5591c4a06800b0c602495ce990780318372509a641e05d20940e9a47a820d591c4a46800c600c95e69907818402573a691ea08956371241a017432508a691ea08956431271a28225591c48c6a81e15a5048c58002c310982573a641e00c4e5c94229907813782504a691ea70356481291a00310932578a641e04e0095d29a47a9c2558e04906804dd094229a47a9c25590c4a068a70956481231aa408569712316000c40e095e69907813482570a691ea78056391241a013472508a691ea78056431291a29e01592448c6a91c15a6048c58013402578a691ea78956031241a29e25581048c6a91e0942458c5829e25590048c6a91e0964058c58a478569312016034712a856912000071c3189725046a31e0070c624095d1a8c7803178325096a41e0624c9411a9c7a80e55a1c850680070c602495d1a8c7803174825096a31e060dc9411aa47a820d5a5c8506800c610095e5a8c78180325746a91ea08925376141a0174325096a81ea08956732141a28e2559d08406a81e15a5084c58001c3109825746a31e00c4de09425a9078139725046a81ea70356982141a003138025796a41e0424c95d1aa07a9c2494e18506804dd09425aa07a9c255a0c85068a73956842101aa408569721316000c4d2095e5a8078103825746a91ea78025396141a0134725096a81ea78056932141a29e0d5a508406a91c15a6084c580a98765432101ea78925036141a29e2494d18406a91e0942584c582a61d950c8406a91e0964184c58a987654321016a9876543210120000256341978a0200]
def c10_1 : Holds (lvl 8 10 6 GE L11 L10_1 B10_1 = true) := ⟨by decide +kernel⟩
theorem g10_1 : AllGood 8 36169948434793600 15 10 L10_1 :=
  lvl_sound (by norm_num) geq g11 L10_1 B10_1 c10_1.out
noncomputable def B10_2 : List Nat := [0x270e37d33c2a2559d084c6800237d33c39e70000c30c30e7001f4cfa93852476103a0133ea60d491d840e80fa98452376103a2a61d490d840e82a2559d084c680008df4cf0e79c00030c30c39c007d33ea4dd5920840e804cfa98356472103a03ea61d58d0840e8a98756432103a0a8956742131a0009e79e79e73a785694210160009e79e79e69e058d1480d8006dba93426785103206ea52098dd440c8a9382674510329a0716845232e01ba9742638510322a61099cd440ca6a0059d148cb82a5e098d1440ca6a1c581148cb89a8415706232e0a8956742131a00008df4cf0e79c00030c30c39c007d33ea4dd9520840e804cfa98365472103a03ea61188dd440e8a98765432103a0a8956742131a0009e79e79e73a785694210160009e79e79e69e144d1880d8005d7a93452786103205ea52148dd840c8a9385274610329a0761845232e017a9745238610322a61149cd840ca6a0185d148cb82a5e148d1840ca6a1d841148cb89a8761405232e0a8956742131a000279e79e79ce9e15a508405800279e79e7a987654321036000b2ea4d159e0840c80ba9485637210322a4e159d0840ca682195d048cb802ea5d158e0840c8a9845673210329a8065741232e0a9876543210329a8765041232e2a61d950c840b82a2559d084c6800279e79e71056342978a0200279e79a3725846102a0279e6a0c95d1840a8279a8752346102a2a61d950c840aaa61d950c84098000256341978a020a6978524310a0a8d1a5e14401800,0x237d33c30dc50094e5aa0784a8956732101a0009e37d33c34a8956732101a0000cf3cf3ce61d9528840b8000c30c33987654021a2e007d3029456381a73204c092558dc6a0c8023456981a732714025396a81e000278df4cf0d2a2559cc8406800033cf3cf3984627a5102e00030c30ce61189c1468b801f4c0a5184dd6a0c813023961475a832008d1865d6a0c9c50094e5aa07800071c73c31056342978a0200071e38e481058e169cc80077df923016485a7320134e48d0582169cc8273984657a2103a0e61195c0868e92a2559cc8406800033cf3e6a1055c188cb80030c39a8416735202e0039a03158762446268e0541189d1a682059d148cc826a0c541d8911a69c05a1148cc89a78160452332714025396a81e001b6db9a0315876244601b6e68e0541189d181b9a38157062442268e055d18810a682059d148cc801b6e6a0c541d891181b9a73158062442269cc56118810a69c05a1148cc806e69e054c1891089a781534620429a7816045233200384527916a3e3984657a2103a0e61195c0868e92a2559cc8406800009e37d33c34a8956732101a0000cf3cf3ce61099e9440b8000c30c33984267051a2e007d3029416375a83204c08e4591d6a0c8023416975a832714025396a81e0001c71cf0c4158d0a5e2808001c78e3920461385a732001df7e48c1852169cc804d3923461085a73209ce61159e8840e83984567021a3a4a8956732101a0000cf3cf9a8761405232e000c30e6a1185cd480b800ea51d4a0184d18a9485270613469a085174623320a9875240613469a70518462332269e1441188cc9c50094e5aa078005d75ea51d4a0184d1805d7a94852706134605ea52149c184d08a9485273610429a08517462332005d7a98752406134605ea5d14a0184d08a9745283610429a70518462332017a9785240613422a5e1490d8410a69e1441188cc800e1055e49a8f8e61159e8840e83984567021a3a4a8956732101a00001c71cf0c4158d0a5e2808001c78e3920456381a732001df7e48c1592069cc804d3923456081a73209ce61149e9840e83984527061a3a4a8956732101a0000cf3cf9a8465701232e000c30e6a1d950c480b800ea51d5a0084d18a9485670213469a085674123320a9875640213469a70568412332269e1581048cc9c50094e5aa078002cb2ea51d5a0084d1802cba94856702134602ea52159c084d08a9485673210429a08567412332002cba98765432104602ea5d15a0084d08a9745683210429a7056841233200ba9785640213422a61d950c8410a69e1581048cc82a61d950c840f8e61149e9840e83984527061a3a4a8956732101a000071c71e8c65e149018280071c7a36178524090a0071e8da5e04901428279c4158d0a5e2808001c0da5e04929428036178524a90a128056349a70e0031978524a60a120456389a70e0480d59e26903a6a1095c184ca80270a6978524310a029a5e1450c8286a1159c248c380a91da60d4402800]
def c10_2 : Holds (lvl 8 10 6 GE L11 L10_2 B10_2 = true) := ⟨by decide +kernel⟩
theorem g10_2 : AllGood 8 36169948434793600 15 10 L10_2 :=
  lvl_sound (by norm_num) geq g11 L10_2 B10_2 c10_2.out
noncomputable def B10_3 : List Nat := [0xc30c30e700237d33c30cc1e04a51968880008df4cf0c33078129465a220000c30c39037128456a3e0030e420c49d15a8f8039087123456a3e24e1049c15a8fa41e0490d5a8d80009e37d33c33078129465a220008df4cf0c2a2559d084c68007d33c39304157826a4a004cf0e4d0055e09a92803c3a94756381204a00e691c9a0054d280389517426a1a3078129465a22000237d33c30a8956741231a001f4cf0c0e5145e09a9280133c30349517826a4a00f0ea51d58e084128039a4726805134a00e2545d09a868c1e04a519688800030c30e4c1c4a115a8b800c39380127456a2e00e4e1c48115a8b89384127065a2e0389517426a1a00030c81e284d15a4c8032084a17356932081d284e15a4ca681059e094ce800c80e285d15a4c82048a137569329a8016742533a02034a178569329a8416072533a26a1059c094cea41e0490d5a8d8000278df4cf0cc1e04a519688800237d33c30a8956742131a001f4cf0e4c1145e09a9280133c39340517826a4a00f0ce51d5aa084128030a4726895134a00e2459d096868c1e04a51968880008df4cf0c2a2559d048c68007d33c30394157826a4a004cf0c0d2455e09a92803c3394756a81204a00ea61d950c841280389167425a1a3078129465a220000c30c39307218456a2e0030e4e0085d15a8b8039387210456a2e24e1c85015a8b80e2459d096868000c320781a345693200c821069cd5a4c820741a38569329a0461782533a00320381a74569320812068dd5a4ca6a0185d094ce8080d069e15a4ca6a11841c94ce89a8461702533a9078124356a36000277d33c0e5049e15a8f804cf0389127456a3e03c0e104a5d5a8f80384127956a3e9a78563412036000b2cb0e682195d048cb800b2c39a8065741232e00b0e6a1d941048cb8039a8465701232e270a8956742131a000b2ca5e158d2840c80b29845673a10320a5d158e2840ca4c21491c5a8e802ca4e159d2840c829485637a10329380524716a3a029345678a10329384520716a3a24e1d49005a8ea69e158d0480d800071c70e682195d084cb80071c39a8065742132e0070e6a1d941084cb8039a8465702132e270a8956741231a00071ca5e158d0680c807298456731a0320a5d158e0680ca4c21491d868e801ca4e159d0680c8294856371a0329380524761a3a0293456781a0329384520761a3a24e1d4901868ea69e158d0480d8000256341978a024169035287a0a129a5e094c042800,0x1b5cb8e7008e39c239c9e38e33654789a40001d34cb1e7000f3cb1e7009e38e32435689a4000f3cb1e7009e38e34653789a4009e38e33654789a402335a42978610060e990a5e144018e6a159d08409800035d33c39c002cb2c39c0278e38cd491e2690002cb2c39c0278e38cd891e26900278e38cd951e269008c8e9165e1840182a3469785100639a548627012600090d5a25d543268974d491e259452378966a608dd95005380190c9625d362478955188de255a98273564014e00d951e249465378926a6091d58c053802689d15a0c4a80752348965d88d22557653489242689d15a0c4a802735689455cc9a251a98637254014e0673258946a615cc9900538a98647253014e09a274568312a002745689355d09a24da98637524014e0674258936a615cd8900538a98765432104e09a274568312a002690961d84ca800,0x7df7df4cf7653489a4000f4d34d34d194de2690003cf3cf3cd951e26900278e38cd951e269009e339a85647120360000df4cf9e339a85647120360000c36d33de240a8d158478004cf7dfa983564712056003d34ea61d58d04815803cfa98756431205608c24d149e1868e80394528761a3a39a8564712036000030d74cf0347128956a1e00133df7ea60d95d04815800f4d3a98765341205600f3ea61d950c48158230934527861a3a00e514a1d868e8e6a1591c480d800032cb2c2690961d84ca800b2e3a89365471205200b8ea25d94d04814823a8976543120520d951e6a1002cb8ea60d951c4814802e3a98765341205208ea61d950c48148365478a9402ce6191d4a8053839864725a014e7653489a40e6091d5a80539194de2690d951e269000037d33e78ce6a1591c480d800030db4cf78902a345611e00133df7ce629951c4815800f4d3398765a41205600f3ce61d952848158230934527816a3a00e514a1c5a8e8e6a1591c480d80000c35d33c0d1c4a255a878004cf7df398a567412056003d34ce61d5a904815803cfa98765432105608c24d149e05a8e80394528716a3a39a85647120360000c71c709a756481232a001c78ea24d951c8414801e3a89765342105208ea25d950c84148365479a840071e3a9836547210520078ea61d94d08414823a9876543210520d951e2a5007398647520a14e0e6191c9428539d94d22690398247560a14e4653789a43654789a400030c30c31256039a4780200133d5e10c268498f80f5789304a1263e15e24c290498fa40dc4a115a8f80030c30e40dc4a11968b80030c39307128456a2e01b6e50c049e1968c81b9438120765a32250e049c1968c9e240a8d158478006c50e249c1968c81438920765a321748923056a4601430927865a321743928056a4605d0e48215a91a40dc4a115a8f8000c30c39038217456a2e000c30e4c1c86115a8b805d79430217856a3205e50e0841d5a8c89438217056a320347128956a1e00171438297065a32050e0a41d968c85d20a4c15a918050c0a5e1968c85d0ca6015a9181743290856a469037128456a3e000256341978a0245a978263010a129a5e094c0429269a1c94c04a8104980d661e83800]
def c10_3 : Holds (lvl 8 10 6 GE L11 L10_3 B10_3 = true) := ⟨by decide +kernel⟩
theorem g10_3 : AllGood 8 36169948434793600 15 10 L10_3 :=
  lvl_sound (by norm_num) geq g11 L10_3 B10_3 c10_3.out
noncomputable def B10_4 : List Nat := [0x133c37df7d66291d88c0568001f2c32db9143250786a6200071c76cc525481e1a9880233db6e6288dd84115780036db2059741683a6201b5987a6432105a1c144925a0e98a6a08dd95005780007cb0cb5e450d481e1a988001c71d73149250786a62008cf5d798a273610455e000d75c81651c5a0e98805d661da90c841687051429683a629a8273654015e0002c71c72e6809d054e1968002cb2cb90a1875634242000cb30a578169424205604217839a0e47150326a8946001c71c79a01785243642001c73a0578124964205064218a9370e0235471a896460238c2a55e1890c5080829d661184c28ea561d89004c80a81da60c55028e6961d84108c849a678510322e0009db5c72e349a678510322e0001cf3cb8c829d661184c28001c71c73a01785249642003d37059241683a6204dc165085a0e98847120356a894639a58761042320000c30c78ca81da60c55028000c32cb30a1785694242000d32051749683a6204c81451e5a0e9880231475a896463a95876240132000b1e38c2a55e1890c50800b2cb90a58716342420134e6298dc84115781398a673210455e008c51d6a25918ea561d89004c8001c71e6815e0490d90804d33140529786a6204cc500965e1a9889a0174253865a0231475a89646004d66191e88c05689140253786a629a8637254015e0a987654321062a98765432105e11c480d5aa2518e6961d84108c80008cf3cb3c829d661184c28000c31c32a0769831540a000c33e681c850d5a16800cfa98765432105a08e62991d480c5489a8647513025249a678510322e0009cf3cf90a715836244200f3e825d4a1184d0827172056349a80e20a759846130a00071c49140e6a1d8380f4097528a613420c29c56258910a629d590084d480560147238a90e4713520a6984611c4c9429a611a269d590048d38008c30c39a081574263420030e682145d098d080312406937a580e232a0769831540a00030c50940da61e838033a085174269420e82055d09a50a6a1d590c48148050914726a830e02375148a6946008dc55229a51a2a591d48c05380278c2a6159d084d08082a5e1950c428ea6159d0840c80a825e144d1828e6a159c0490c849a765801232e000,0x5cb7e33cf3e84c81161e59980002d75d73cf98a273610455e0002cb2cb2e6289c184d1578001c71cc5141ca6298c803cf41a5386970242020a759846130a413207598a63a0008db5cb3cf413207598a63a0001cf3cb3c829d661184c28003cb1cf41a5386970242002cf3e6299cc841157802cb98a670213455e03e84d410a1e5998314207598a632413207598a63a000233cf2cf20a759846130a000c302371548a694600d05cca4215a918458913a70263e674258a34001cf3cf05a978624310a003cf3e825d4a1184d080fa09756842134201491cea1003cf0a9856742134203c2a6149d184d088e029c992544d48020a978654310a3a985674210320ea6149d1840c81491cea1000076d32cf1087354a2696a001b0c30cf850127a34964600071cf3c161a528dc851800f3cd0655828a1d780f154980273a6460d0654829a1d7a5608dda90056800075c71cf9413520a6875e00071c72e504d5828a1d780071c7a1423759806420072064198a5370a00514e0a5e9908c5141ca6298c8000cb568397a04214600d748967a510325e052071348a69467051429683a620032d2259c1468c9781481c6920da518651d480e1a988128560188de4382a561189cc5187a9583624013200130c30cf854913270a64600074cb1cc5081d66298c80030d2255e9840c9780348957061a325e128560188de439ea560d89004c8001c73cf4589a06731246001c71e8514e0a5c190801cf9410523a6875e01c0508dd66299089410563a2875e314207598a632000f3cd0415a68a1d780f250187a3496460d0414a69a1d7a5618dca90056805689a074312467059421683a620650149ce1a9882a561189cc518000c30c3a087164952352008c31a435907268460a41d450e9a11928560188de4380030cfa98765432106a00389075143a62462290d641c9851916244e9c098f800cf90a712486535a03087164952a523084267a5196603e429c592094d688196375a402527a958362401320a987654321066674258a34001c0d90662949c283cc29c562589108158051c8e2a4391c4c9429a61180852421a9cd429c09058e56a0c84a9865732103a000]
def c10_4 : Holds (lvl 8 10 6 GE L11 L10_4 B10_4 = true) := ⟨by decide +kernel⟩
theorem g10_4 : AllGood 8 36169948434793600 15 10 L10_4 :=
  lvl_sound (by norm_num) geq g11 L10_4 B10_4 c10_4.out
noncomputable def B10_5 : List Nat := [0x172c71c30e1584a68d1c118000b1c70c3856192a347046000b1cf0d0494c1a9e24f8000f0cb1c385691a2703446215a68490c1d190494c1a9e24f800032c73cf4126035987a0e00030c30d04980d6a1e438007412056379a80e1048254de9a039048d582269cf8001f6cf2c70e1584a68d1c11800173cb1c3856192a34704600072cb2ce4051d96a09a80071c7390147658a26a02781a503624794620a551da80c5190494c1a9e24f800133cb1c385691a2703446000f2c70e15a68490c1d180072cb31602597a846a0071cc580965e291a82781a503624794620a551da80c5190494c1a9e24f800030e79d529e5a0084c3800f3cf3907164a5286a00f3cc5882569d21a8273a8547219066a0ea1c9525841aa06940d891e518000c30ce41c59214a9a800c33162095874a6a09cea151c9a405a83a8725406196a8295476a031460046a795802130e81a356042974620a5d590284d19048d582269cf80007db3cb1c3856129a3470460005cf2c70e15864a8d1c118001cb2cb30914765a826a001c71cc2451d96289a808e28540d891e5188925476a031464125306a7893e0004cf2c70e15a4689c0d118003cb1c38569a12430746001cb2cd840965ea11a801c7361025978a46a08e28540d891e5188925476a031464125306a7893e0000c38e35a4769802130e003cf3cc25059e94a1a803cf3615092a7486a08ce2891d46419a838a425796106a8a1503624794600030c33094167852a6a0030cd85424a1d29a82338a247569016a0e29095c1865aa24951da80c518012a5d960084c3a284d581ca511889275640a1346412356089a73e0004cf0df7d1a5486a00dc38002c76db46925a108730e006db6cd486a1a5d01a807db352a16849076a06cdd2a4215849a83749a8065216a856129a3470460002c75d74691a5208730e005d75cd48629a5d01a807d7352a61879046a05cdd282609855a837498a065216a856192a3470460007512096348a70e1448258d29e03900c61c96698f815a5086a00dc3a0c051e94a591887420395a1646403187259a63e000f0d34d1a6885600dc380134db3526a8197406a0134cd4a05a9241da813374890a56126a0dd02a259485aa15a4689c0d118004d35cd49a2865d01a804d3352861a79046a04cdd202689855a837408a965216a8569a1243074600569a21780340e830a47152964621d240c968591900c61c96698f80035126039487a0e144980e6a1d03900dc4a255a8f815a4528821cc3a1d0ca4055a91883071a49562464037128956a3e015a469c8210c3a1d0e48055a9188307a149562464037128956a3e0478930a51263e000,0x135df3c30c32347098a6156a0001f2cb2c32437068591a6a00071c73c3430a12795686e00030c39043257816a620030c811e54e05a988150dc06289a508095a1064de978001f5cb2cb0e8c1049e55a1b800071c70d1cd41a0a469a80030c30256481937a620030ca11d64c1869881652081cd86908651d600d8a978001c71cb4375098a6126a002cb0c4d1c94261a98802cb8340257916a6205497268a013421497560a8235e001c71c81652058de98801c31947520368a62059a861732044219a762035845e00f0dc49411a4e2908116a5e098c0429c694e1a410908129a5cc8601429e854c18a125087a958462301420000c33c172c73c37125046938a420004cf1cf0c094611a4de978003c73c30251486937a62002c745a978263010a01c81452258de9881490567a8235e71a53869042420002c30c30c094611a4de978002c72c31340257986a62001c31940587362a5e00c650149cda29884a6973218050a7a15306284942000f0c30c8d2025e9855a800b3c39047253816a6200f0c90e019d6469a803430712a95686e0810e55e05a988094611a4de978002cf0ea61d950c841b800d1ce0194a469a82843597061a621940587362a5e00b8347250916a6210de02569849a8524159ea08d780668189cd61179ea561188c050800030c30c34519036287a0a00030c30d05a420a8dd4280030c26a145cc991080341a35608297461284d481da611a025059e894d98003e73e745a978263010a000c30a3815746294209dca5158e0680c80372041a38569320261d690d8491a00dc55249a958105cca4215a91a00d095e85a598000e30e34a6973218050a000c303a715896244200c225d590a84d1803271549a68468304217956a66023792461305a8321c09058e6960ca0c1c49295a5580030c10e145e89a5080f78945632a103200de611a8c1448c840a726891534a00de01284c9964c84783950a261468937514062a5607084a5391623240a726891534a04873920156a4683a456792106620e5d592848158000,0x9e37db1a62578940278df6c69895e2500278df6c69895e25007db5cba1825679401b5cba1725689405cba162578940ba15267894a1256789401b5cb1a278569405cb1a26857940b1a25867941a528679405cb1a26758940b1a25768941a52768940b1a25678941a52678941a625789400278df6c69895e25007db5cba1825679401b5cba1725689405cba162578940ba15267894a1256789401b5cb1a278569405cb1a26857940b1a25867941a528679405cb1a26758940b1a25768941a52768940b1a25678941a52678941a6257894007db5cba1825679401b5cba1725689405cba162578940ba15267894a1256789401b5cb1a278569405cb1a26857940b1a25867941a528679405cb1a26758940b1a25768941a52768940b1a25678941a52678941a6257894004d1e2496818480]
def c10_5 : Holds (lvl 8 10 6 GE L11 L10_5 B10_5 = true) := ⟨by decide +kernel⟩
theorem g10_5 : AllGood 8 36169948434793600 15 10 L10_5 :=
  lvl_sound (by norm_num) geq g11 L10_5 B10_5 c10_5.out
noncomputable def B10_6 : List Nat := [0x8df6d72c79125678a400078df6ca85659e100278df6c5a895e25001e79e716a2578940071c7a7912568401c7a6912578407a59126784a2915678401c76a1792584075a17926842a1795684075a16927842a16957842a159678400278df6c5a895e25001e79e716a2578940071c7a7912568401c7a6912578407a59126784a2915678401c76a1792584075a17926842a1795684075a16927842a16957842a1596784009e79e79e79125678a400279e715a28679409e715a2768942715a26789416a257894004d1e24968184941e24c49298882a7893564011600,0x278df6c6a4959e1002c78dfa59127864008df6d72c79125678a400237db1a925678400b1c71e964499e101e96449a1d296449e19006d72c7a791256840172c7a6912578402c7a591267842885659e10172c7a6912587402c7a5912687406a49d5a102c7a5912786406a4995e106a4959e10008df6d72c79125678a400237db1a925678400b1c71e964499e101e96449a1d296449e19006d72c7a791256840172c7a6912578402c7a591267842885659e10172c7a6912587402c7a5912687406a49d5a102c7a5912786406a4995e106a4959e100030c32c7a59126784000c32c71972a56840032c71962a578402c71952a6784279e44959e2900005912786416449a1d069125876885659e100164499e10691257846a49d5a100791256846a4995e106a4959e1009d41e24c492988850789321a462250783412a963602a8947653011a00,0x77db5ca862559d001e71f6d72a1895674001e71f6d72a18956740238e38d50d9e6a1008e38d50d9e2a50238dcd15a26908d8d15e26914d19e2690001c71c71e7001f6d72a18956740278e38c628959e500148256794520995e5148562796a604959d005209d5a5148572695a862495d01486725956862499d0a862559d00278e38c628959e5001382567944e0995e5138562796a604959d004e09d5a5138572695a862495d01386725956862499d0a862559d008c92a24d59c04582a7893564011629a8346570126019a847563023600,0xb1df6ea60499d5001cb2cb2cb2981567a400071c71c71982567a4007dba98126754008df6d72c79215867a4001f6d72c78215967a4007dba218967540071d34e886259d5002cb2cba895673412072002cb2ea6159cd0481c804d3a2189567413a21895764a21896754001c71c7a895673421072001c71ea6159cd0841c804d3a2189567413a21895764a2189675401086259d5421895766a604959d0421895676a60495d92a60499d50008df6d72c79215867a4001f6d72c78215967a4007dba218967540071cf3e886259d5002cb2cb19856734a2072002cb2c62559cd2881c803cfa218956740fa21895764a21896754001c71c7198567342a072001c71ea61d950c841c803cfa218956740fa21895764a2189675400c86259d5321895766a604959d0321895676a60495d92a60499d5000b1c30ea60499d5000c35d7a981256740035d7a9812576405d7a98126754150d9e6a1000c35d7a981256740035d7a9812576405d7a98126754150d9e2a500260499d5098125765d0d5a269009812567590d5e269150d9e269001c66a11d58c08d819a8475603236503784219a63e09d8e521d48284e863948752a013a503784219a63e023693487250a13a1a4d21c96804e940de1086698f80a691e158c04a800,0x277db5c71829a5674001c71c71c79281567a400077dba82196754002cb2cb1c78192567a4000b7dba9128675400b1c71ea60499d5002cb2ea44a159d02ea44a15d92a44a19d5001c71c7a9128567401c7a9128576407a9128675418256740a93721825967a4001c7a98657432107601ea619d50c841d8a8219567407a9876543210762a08655d92a08659d50008df6d72ca462959d001f6d71c60a6959d007db5c72915867a41825967a400273cf2ea44a159d00f2ea44a15d902ea44a19d5272918a5674001c71d58de60412895807563978104a256158e61041e895a24559cc0a91c800e44a19d5391285766a086559d0391285676a08655d92a08659d500230c30c7a821956740030c7a8219576400c7a82196754071829a56748e064959e90002c30d4d9e604a901580353694812a705614da2504a9c15a06559cd2881c800208659d5082195766a44a159d0082195676a44a15d92a44a19d5009e350a478269314a020a947658311a2a9487653013a02a0948613751a29a487610353a16691e1840c8b800]
def c10_6 : Holds (lvl 8 10 6 GE L11 L10_6 B10_6 = true) := ⟨by decide +kernel⟩
theorem g10_6 : AllGood 8 36169948434793600 15 10 L10_6 :=
  lvl_sound (by norm_num) geq g11 L10_6 B10_6 c10_6.out
noncomputable def B10_7 : List Nat := [0x78c8d72c68d9c961007db1c71c71386725a4022a4959c5001c71c71c7350894127a6220005cb1c71e8c549c25a11f8005cb1a36725840077db8a925671401c71c71a367258401c71a367258407a679831045256299e61040d49584e19c96900071e8c549c25a11e80762438709a51661890e2825d459a6a09d8d1441d801d8920dc269459862483a09751669a8726345107608a925671400233cf5cb1cd4225049e988800235cb1a367258401f6c78a925671407db2c75912867a4072915867a4a98765432107e2915867a400030c31cc1a924561c9580030c73067a915842560031e614699c901e608699d5238192567a400890256714320543a168796608150e05a9e59868d9c96100320534a16879660814d205a9e59868d9c9610a98765432107a9416520a78376250595c28a0dd84e19c969000071c71c705a947628311a000f3cb1c5cda8961003cb1c58de896100ba912867549a812675414e51c4a29868d4225049e9888000b1d4291e09a4c5280723947a568014a23603748159a2560082a51d960c468aa521d94c04e82a9473658013a1a36725840071d4650ddaa009285193476a8024a563984107a2560094251c4e298689410e069e58e82503781a4963a8a925671402180495a7361e5204371a8963216a61d188c04c800,0x9e37db5e486299d5000b1c71c77210345689a1e000b7db1e146699c910d625849e815984d4a011ea5f80000c70c31dc480e56921878005df6c79218a6754453987106a256631527098a47e0001c71c71e28c1d056499b801c78a3704159266e01e146699c92486299d500071c71ea61d950c842180171da5c28d2049578697a03481255e435896127a056002c76790a1453285e19e680514ca17914e61c41a8958053478902a614242658a1937066109a16864dc19aa61d950c842080008cf3d72c742a978653011a0000c32c31d2965cd8600868007db2e146699c92486299d5000b1c71c77210345689a1e000f3cb1c14a4d059e28c800f2c70524931678a320271cd65e109a804b89d0aa5e194c0468000b2c7520437198a66601d480d1c66299988a91567246519600dca9d800b56947823a012e158924c421e8c95a9e50820c548158a4d0421e8c95aa51c820c5484739820165a4e8519a672400031c30c77120395a4861e00030c30c0964e0691d8c80030c30254971a386320030ce59e2885014b8238d2965cd860086800170c7502438167a96601d408d2059ea5989a812675452595c2a08dd800359648a217032e149926068dc0c9699e60850c148149a4e0691c0c969a5e0850c1484378960a2514e9218a6754001c720a487163953a0a8120c55e58e94251e858e099809d4e521c98284b85024391687a3250a7492638152023593470218a62e14810e06a5d8c9681d0c866194816a61d188c050800,0x9e36d72c71c8e159d26842080003db5cb1cd4211c4aa58d8006d72c77831256a40c862959d00032c70c330589a1647236001f6d72c7958127a640c862959d000b1df0659a127402c71c77905612a401966849d0132c7435a69127804200b1d0d6a584a1c10807453a7810692420d525e08298509e0c495a9002c70659a127407976a21853045e25da886140d179a415c4a9007976a12853045e25da84a140d1796419c4a903218a56740008cb1c71c77210345689a1e0000c30cb1dc48225690d878005cb1d8c1d284a2555802c76307a4129855601d80de60552895860379815a42568091764a2537a0003db5cb1cd4211c4aa58d8003cf2c7a831256740172c73607a4128955600b1cd81d284a615580702a784169353a00a9e1058e54e8d4211c4aa58d8001b5c81526859e0ca8c862959d00a040d159e68794090e45a1e8c85024931687a325023891674a4e00032c70c330589a164723600030c30ea415849d000c30c29524c4a1d8e800c30a5439128763a01cc19e245690958306789154a25630589a16472360007c32c728a791306547600b1ca29c64c1951d8072a875634910760aa1d58d0641da56049e9900036a5439128703a1a9524c4a1c0e881526859e0ca80414e2499d2958814ea0591e59820538a16479663218a5674002c7250478139a62a0659a127401d8a9e1040e54e862a784109353a250478139a62a01503742a9865625034719a86660940d1c66299981966849d002174895a0361e5204781a39632148121c6a4d8c9480d1c6a6193816a611d88c051800]
def c10_7 : Holds (lvl 8 10 6 GE L11 L10_7 B10_7 = true) := ⟨by decide +kernel⟩
theorem g10_7 : AllGood 8 36169948434793600 15 10 L10_7 :=
  lvl_sound (by norm_num) geq g11 L10_7 B10_7 c10_7.out
noncomputable def B10_8 : List Nat := [0x39c9cb1d6819c4a5007db5c6a0a559d008c30c32c703178925a46120009cb1d6819c4a5007db5c6a0a559d01b5cb1c68e095019e5f80172c71a3582406797e00b1c68d4a1019e5f806a0a559d0172c75a067129402c75a06712940717382540a697e05ce09501aa5f9c0558a69002c75a06712940717358240a697e05cd60901aa5f98055ca6900717352840a697e05cd4a101aa5f94059ca6908216a57940008c30c32c703178925a46120009cb1d6819c4a5007db5c6a0a559d01b5cb1c68e094119e5f80172c71a3582046797e00b1c68d4a0119e5f806a0a559d0172c75a067129402c75a06712940717382504a697e05ce09411aa5f9c0558a69002c75a06712940717358204a697e05cd60811aa5f98055ca6900717352804a697e05cd4a011aa5f94059ca6908216a579400030c32c7a58126794000c30e80558a5d0030c16858a5d00c1a854a5d0781a26579482a1657940c5e2496918480007540893127a622150224c869d8895020dc4aa58d8042a24d59d08896820d049e58d859084712a36365a06712940031428905673a22050a00d59e688951a26849cc0d8050824d59e288951a62849cc0d85469a812730361a829567402810345679a1e00,0x131c71d34cb4987306a2152e000134cb2cb4589376a10256000b2cb2cb793480216a532000f2cb3d499c6a600d21800b2d9c268514ca1780b6790a1453285e15e24c918069391624dda8409580001d31c74d2a25cd9404958001c71c71cd5e25280984c8001c74cf92671a5803486001c765091a472385e01d9640691c8e1784789325601a4e4a897365012560006d75d73cc85e16990037a598462301421ea561188c050a485e1a9500133d41e124e898508174612035987a0e4156892a3705200f5984307a2162e1b5078493a2614205978a340612424a569821730520000cf0c70cf715a3869042420003c31c33dc694e1a410908003cf3cf429a87563012a005cf3a7859046213211a1e4e81484e9d15a460828dd800030c30d29a5cc86014280030c30c81d254e05a9880230ca1d164c1869888de9661188c0508000c30c32047953816a62007c32847593061a621f7a95846230142006ca9a5cd4601029261da8c1448b80f3478960a2513210e1e5828944b8408739a65213a72561984a0376169da60850c1c8000f9cf9d18480d661e8380071c735901a472685e0071cd424691c9a178277134290865a3200b3d1465a81ca0d680f45916a072835a14e251c98285398094e05d2a5e8058470392a16466347098a5125a002c7593480217a63202cb3790a1456285e08de469880d6117802cb3709a1456285e07de685880d611780f7834920156a3210e2559e84815801d59e252808c4c83dd065582a08d784719a6058235a03dd245582a08d784791a6058235a15a251c8e805390e2559e84815825678a193407a01440d1ea0a59188d1c2629855a81947a8036255a000,0xe7278c71c71d600986a50001f0c31c70d2815cc5a6092800272c71d1c9a14668c19801c747825610a93521e0d64869900c9588068d25e1d80007c30c71c34a0573169824a0008d71c7467283015a9660071d21c96805a4d48738596a12403252601943a78760007c30c31dc814e29a504c8000c30c77025396a84132000c30ce28a40551d9b800c37891326a0453200de604c298914c838a270154966e4a0573169824a0005cb1c6251c094e99b809d40a0e5a9d04c98c502561e897808d4820de9a504c984d01e1668978166820c491d90928c54825a1d98001b2cb1c71d1c14c85a628e8002c71c74082396157a3a001c7429a78610353a124aa0059cd4ea5c861a950002cb2cb1e04251d588e91800b1d1c1485aa4e038561490387a25e7835921a64032000b1c7361490587a25e0275706214a9380e7520341a8963201b5139478620a46168047359a25a01c650aa0d59c1684a503219786661670a4398528a04a5398107625259a87234610760005cf3cb1e00650959ce9180171d02149aa44dc38516497830a25e738596a124032000b1c7316497850a25e023504629a81370e725038a14963201b5319426870a46186049537a25a01c5e4a994e1016845a0379128666a98765432108a046a39701852525a9876432107600030c31a3204569786e017597130a6248326972a3851045e00b5891326a047326792a1583045e054368a129704246278309a516600b5802341697a3214208e5851e8c9c940650e9a17815269e1840c8c91661a9cc841681652a0059cc8c9256188de8416869a873254015e000]
def c10_8 : Holds (lvl 8 10 6 GE L11 L10_8 B10_8 = true) := ⟨by decide +kernel⟩
theorem g10_8 : AllGood 8 36169948434793600 15 10 L10_8 :=
  lvl_sound (by norm_num) geq g11 L10_8 B10_8 c10_8.out
noncomputable def B10_9 : List Nat := [0xd7172c71c70dc495a10e681b80005d33cb1c3712568439a06e0005cf1c7751a38690424200b1dc568e25900908077513a804692421c54ea1025890980e85e25492180004cb0c30c3712568439a06e0002cb0c37531a602894420070dd684c18a12508037135a942860421c694d24a01909828c5611ca61800133c30dd5249a2804d0802c3713a59864204200dd650820d8690871a3548092642601a38795428600279d77589a642310420274dd6a61188c05080b7598a340612421ca500e16859b8000f1c30c30dc495a10e681b800071c30dcd4698826110801c37a5130264894200dcc56a491a01087a153429086426a031548279860003cf0c3735a1698204420070dcc6965a090108037a531048269421e84d5020a59098428e25d14a18008e35de16a584c9010808cf795a83160424201de962500c985087920431a5866e00030c30dce8549825210800c37a3152064984200dce944a51821087a351249068426a10342958786001f7cb7895a1206344201f1de6168408d91080379a58012346421e8c40959261b801b6d3789a51632044201b3dea25491804d08037a985043216421e8c049255a1b802c70de8c40959261b800de10c05689a5087803451a296426751203a49886003748301a5629421c210d64a8590995c4828e522181cd20166885909e8c049255a1b801dd00e2855a490870348952a614265217a039848607308495a261427920431a5866e070483a956124272940385a166e1949c6a600d218000]
def c10_9 : Holds (lvl 8 10 6 GE L11 L10_9 B10_9 = true) := ⟨by decide +kernel⟩
theorem g10_9 : AllGood 8 36169948434793600 15 10 L10_9 :=
  lvl_sound (by norm_num) geq g11 L10_9 B10_9 c10_9.out
theorem g10 : AllGood 8 36169948434793600 15 10 L10 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g10_0 g10_1) g10_2) g10_3) g10_4) g10_5) g10_6) g10_7) g10_8) g10_9)
noncomputable def B9_0 : List Nat := [0x8df4cf0c0d04a5d5a030011be99e181a094bab4060008df4cf0c0d04a5d5a03000fa678612ead06428480133c304956832172401e1823ab4990c1200c11d5a2484c9008ead06432480d04a5d5a0300011be99e181a094bab406001f4cf0c25d48e185090026786092a470c2e4803c304752986132401823a91cb0c12011d48e1864901a094bab4060007d33c30976183254240099e1824b0c192b9200f0c11d864c960900608ec3124a648047618325924068252ead018006db6e40c55e0990700db72102a6e4c8381b90815732641c49c0aa39300e90716842531400db72e02a704c8381b97015832641c4b98aa41300e9401687253140372f02a064c83897815342601d28e2a10c462825e0550c98074a38ac03118a251c5a0c940501a094bab40600008df4cf0c0d04a5d5a03000fa678612e4b06c28480133c304925836172401e182392c9b0c1200c11c962584c9008e4b06c32480d04a5d5a030003e99e184b8b1c12a12004cf0c12458e095c90078608e2d304a648030471639258240238b1c12c9203412975680c002ebaf20642f0ac83805d790821375641c0bc8410b9ab20e24e0851d5807483a8c21318a005d797021385641c0bcb810c1ab20e25cc852158074a028c39318a01797821035641c4bc109a2b00e94721086531412f04286ac03a51c860194c5128ea3064c0280d04a5d5a030000fa678612e2506ca8480133c304912836572401e18238949b2c1200c11c4a2594c9130eca86420480d04a5d5a030005965c8192bc0b20e00b2e42094dc59070172104ae62c83893825471601d20ead082462800b2e5c094e059070172e04b062c83897325481601d280ad0e2462802e5e0940c590712f04a682c03a51c942058c504bc12a18b00e9472580163144a3ab418900a03412975680c00038e3c8192bc30a0e0071e42094dd850700f2104ae6c283893825476101d20ead08426280071e5c094e1850700f2e04b06c283897325486101d280ad0e4262801e5e0940d850712f04a68c203a51c942184c504c3b2a19080e9472580613144c3b2a19080a98765432100c004c3b2a19080200,0x26786fbe270e8a412c88007c32cb138705249644003c60718d89a41382b4a204d2081d5a514480aba3119e0007c32cb138045279644003c60718b89a14382b4a204d0a01d5a5144830ba2919e00078c0e30b13452708694409a2903c34a289065741233c011c71c489bab2011a02309248567311c1c943ab2008a001b5cb1e38c001c71c78c00f2c4c215d09a51016260b0e84d28813052748694412490ace6238008e38e38ce4a1d5900450011c71c712c6e2a804680131327485096440992042bcb2289504167323c0264090af2c8a259c0550c8f1128ca0e246782492159cc47000471c71c67250eac80228008e38e38963751402340078993a2c04b2204c9c161259144a8230b991e098765432104512ae0c28647898765432103c12490ace6238008e38e3012785634904011c712e2c68a4068238976134520344c3b2a19081a98765432102c00264f0ac09208260951d84c7072ead084202800,0x267be1861c1081b2ba4a60007cb2cb0c0e1451d8a5500038e3870602a8ec52a80030c382103567493c00604b06c28f27802683154793c62d20a4e9088001f2cb2c3038154762954000e38e1c1828a3b14aa000c30e0c0851d964f0018129c30ba49e0094e059d24f18b04a93a42200071c712803657494c016587120cae82467802ce15d18a404f070ae84d20278e19d14a4051000e387122e8ca6047801ca1195cc640f0508ca6e32078e19d148245100024f0ac692090480d59e2470924f0ac06238006d72c70d0480d59e24700079638604306ca8f27800b1c302138657493c00e704e8cb2027828365741903c924f0ac06238000c30c3012785634904001861c4a32838919e0030e255d058c08f00662520cae908831209657484482406acf1238000c30e01084dd5a5300986068a30ec52a803834150762954412818b3a49e312906574844009860682b0ec52a803834510762954412980b3a49e312096574844009281c33a4a63857462901441c13a32848a249278560311c000186186024f0ac692080030c389465701233c0061c4aba309811e00cc4a4159d211062412ace90890480d59e2470001861c0210b9b2ca600f0c0d145e18a550070682ae0c52a882503617493c62520ace908800f0c0d055e18a5500730eca86420a882530617493c62412ace9088098765432104c704e8ad20288382745609144924f0ac06238000c38e301278563490401184c12a3b098e0260951c58c7403891a32c9a00303821475691c01c0aa39348e897563412034060e2508cb24800]
def c9_0 : Holds (lvl 8 9 5 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 8 36169948434793600 15 9 L9_0 :=
  lvl_sound (by norm_num) geq g10 L9_0 B9_0 c9_0.out
noncomputable def B9_1 : List Nat := [0x11bedae58e24ace07128b800237db5cb1c4959c0e251700011bedae58e24ace07128b8001b5cb1e44a1811d4db002e58f22e4c090a6d802c791782046536c03c8bc302129b6249e141184db48b3c02291b200172c796127048536c0163cb0c1023a9b601e5861c1094db12c50a08e26da545e01188d900163cb38902429b601e59c601094db12ce4a09026da5586011c8d9003cb3c082129b6259e081144db4ab3882411b2096785042136d2acf008246c895678042136424ace07128b8000237db5cb1c4959c0e251700036b963c8943183aa36005cb1e45c98c2151b0058f22f0460ca8d80791786302546c493c29830a36916784052364002e58f2c24e610a8d802c796182307546c03cb0c39812a36258a14c1c51b4a8bc20311b2002c796712308546c03cb38c1812a36259c94c2051b4ab0c20391b200796781302546c4b3c11828a3695671408236412cf0a60428da559e10048d912acf080426c84959c0e25170000dae58f2250c68ea0d80172c791726348506c0163c8bc11a3283601e45e18d0941b124f0a68c20da459e0d14819000b963cb0939a4283600b1e58608d1d41b00f2c30e684a0d896285347106d2a2f068c40c800b1e59c48d2141b00f2ce30684a0d896725348106d2ac3068e40c801e59e04d0941b12cf0468a20da559c4d2081904c3b2a1908369567834120644c3b2a19083298765432105c000268f04b20c180,0x1f6d72c71e30001df6d72c65e14d1881b00046fb6b97194b3c1a288320001e38e38c49e14c1a51b00038e62ceb20509180731657902848c18ba9483424689156047238400e62aed205091831275906848d12e2c08a47080c495e41a12344ba882311c2225d581048e10cbc29a31036000237db5cb8ca59e0d144190000f1c71c624f0a08d26d8001c731675092848c0398b2b84942460c5d4825a123448ab20391c200731576092848c1893a84b4246897164052384130eca864211a25d450188e1130eca864210865e14d1881b000471c71c6028f04b26c18008e38e24558d1c81f011c712e2c68a40f82389751346207c4c3b2a19083e9876543210740009a3c12c830650783124962414bc1ab2008a00,0x46fb6b963acbc31a108360002c77db5d42448d19e290000618658e028f04b26c18007db5c71975640823840cbab20141c259786342106c00058e38f122ec084a7180789716045238c44b3882129c65091234678a4002658f1224e08ca73802c789172046539c03c493b020a9ca2249d81144e5448bb02129c6002c789721046539c03c4b13820a9ca22589c1144e544b8b02291c600789672041539444b3902289ca89671042538c024eac81126f865d590208e1032eac805070965e18d0841b00000618658e028f04b26c18007db5c71975604823840cbab02141c259786342106c00058e38e270a408cf3180713582047698c0992c0233cc69876543210a4001e58f30ace862413802c798576431209c03cc2bb218904a2615d90c842509c290233cc6002c798765432109c03cc32ba18904a26195d0c842509ac1023b4c60079867543120944c3b2a19084a13258046798c024eac09126f865d581208e1032eac085070965e18d0841b00001861860b30824e6c480030c3057941283624006182bc48921b1208e301478259360c000624f00ac87248127035648924acf12248606804820d591e492b41c892381a15a25048dc0d44bab1a0903e008d41e0c4925890a0f064328c4941cd04a618d014c23ab1808e00,0x3b6b965c6000f18dae5c6f944ba9a3083a000078c6d72e37ca25d4d1841d0003efbef921ab44ba00fbef921ab3cc203efb2192bc4a0faa1933c4a121ab3c4a00038e38f18036b96312ce68a40f80237df7df5671238904a400160a4ed063291805271836948c0cae5063293801485e0da52303293c18ca4e0194860de5270c4b39a2903e00237df7df1295603784a400160a4ec703291805271386948c0cae4703293801485ce1a523032939c0ca4e019484e1e5270c4b39a2903e007c9260d59c045052f06ac80228a24d195c04b00c49a32b811a00,0xe59659659c4a3ab0811a0001c71c71ce251d58048d000daebaeb12ce68240f801b5cd5a2449d00d0001861963a14bc2b1808e00030cb1d249e1580c470036ba6eca42701293872165098349cb12ce68240f800071d34cd1e2441948d00165966cb0e432815802cb3568721940ac099c3b2ca108560e1d5a50842b3b2909c04a4e00071c73658721490ac00e39ab4390a485604ce1d9650482b070ead2824159c8594260d27000a3c4983291a6743809521440291c30ba4a23568912740340001861963a14bc2b1808e00030cb1d249e1580c470036b9eeca43061293872165908349cb12ce68240f800071cf3cd1e2405948d00165966cb0e252815802cb3568712940ac079c3b2a4908560e1d5924842b3b290c184a4e00071c73658712490ac00e39ab43892485603ce1d9524482b130eca8642159c8596420d27000a3c481b291a6743890251440291c0b23ca2356891274034000618618093c2b1a482000c30e0480d59d24f00187006428ecb278238d0a5e158c0470001861c1081ab3a49e0030e0c0851d964f03efa493c2b0188e000341278569048f05206ac23847895032611cacf1224680f80071893465702340c4a3ab0191a82103657494c11b1c3a29048a218e1d14a405141081b2ba4a601f03852746194401c293a0b4a282103657494c0712ac8e2406800]
def c9_1 : Holds (lvl 8 9 5 GE L10 L9_1 B9_1 = true) := ⟨by decide +kernel⟩
theorem g9_1 : AllGood 8 36169948434793600 15 9 L9_1 :=
  lvl_sound (by norm_num) geq g10 L9_1 B9_1 c9_1.out
noncomputable def B9_2 : List Nat := [0x236d71c71d6259d0048e10000e38e38e6a10824f2c48001db5cd1624499c0d309a90243cc60000c30c71cc161c5a50890005b6b9abc4882311a63152097848c001638e38cc3b21a904a002cb1d40a44dda12d00ea04326ed0968357891046234c62a412f0918001c71d9c8e005525100e0a870d2e42889648710352ac6af12208c4680071648790352ac32a1c04b90a25209134867b400e470c2a928a61d950c842d068b1224ce06984d48121e630000f9e79639a842093cb1200030c70cc161c5a50890036b8e432ec090a728291760358494b12ce802470800233cb1e08c1145e5950058f04680a2f2ca82302348157961c6a10824f2c48001c7123405879654091822c3cb2a5638710492ac0129bc0824b0e2507319486441281a0cbc32256021349789c003e186181b42094baaa0030c0d9204a5d550060648e2b30c387cc161c5a508900058620a864d0f2a8105372684954a6d0e2528158023547169801c40ae62d09288205341687944a0c4270f29380237d80d1c562495011ca3ab4008e4135207869440526f0c208a390c54825a1d10912cae02467800,0x6d72c71c360315482799400099e38e1a1289b403caa00172c742978563011c03a29c3883492a6092748153940005861861a1289b403caa000b1c348531627095403a4ab9b0c010e690214375894001e1861a4290b49839e006c70d1608d9c424f0062048b0c6f3786d0944da01e5500058e1cc3b2a19085e00356823741093c2e90a62c4e12a802d61885e4c10f229c3883492a0483705192654d30ea864212800030c30c342103568791c00061861a091bac8430e001c3209741638544148398aa43226340875912b4001f19f1a14bc2b1808e005e342865371903c01a811c0b23c9e10414e5ca1913818aa4134d60205381647944c6522ea10968000df0df49573618021c00586802a52c70e88250341987644c4720e830b6807d60dc085258f08042a712ce79cc049255a2b00367ab43a11c809e00d619e48500cf0906a2e0c52a80347382015693c2381948c2b227835140629ac0a4d08326e07920d45c18a5502039c4b128a26521973804b439c2b2489056000,0x99e7c6017191bf2864af0c801e58f1811beda69a291b3c4a0011bed9e79a9233c4a003edca91a33c20dca91a343a4a91a3c3200165871811bedaebaa1933c4a0011bed965921ab3c4a003edca192b3c20dca192b43a4a192bc3200ba68cea251207080f4675182903841b3a8c49023e02d19d64a040e108ceb30420708d9d4624811f01b3ac894203e00,0x46fb6b84a9a33c200fb6ba72068acf08036ba61286ead080ba61286caf08261286acf0812a68cf0800fb6ba72068acf08036ba61286ead080ba61286caf08261286acf0812a68cf080012b3c49a0ae0,0x11bedae0b268cf08006186182c9a33c2001861c9c022b3a00619c83422ba019c82c233a1c8242b3a003edae99e1c01a2b3ca000dae98249bab4202e98249b2bc2098249ab3c202c9a33c20004acf12682b8c59e0941259072cf04a802c80,0x38c6d74ce41e1159007db5d33cf803475694001b5d33cf703485694005d307936458413079354684079345684000c36d70793456840174cf98703456404cf5907834640f4907835643907845640033597826401641cb3c12a00b238975624017406250cea092d80,0x38c5d33da41e0d15008df6ce49159e101f6d74cf803674594006d74cf7036845940174cf6037845940392456784008df6d74cf12567890345c00099e6ace530208e80f3567928104741ab3c490823a69078345401f6cd6259c9005d03670d2ae4802e83897562401747248acf0806cea523081480]
def c9_2 : Holds (lvl 8 9 5 GE L10 L9_2 B9_2 = true) := ⟨by decide +kernel⟩
theorem g9_2 : AllGood 8 36169948434793600 15 9 L9_2 :=
  lvl_sound (by norm_num) geq g10 L9_2 B9_2 c9_2.out
theorem g9 : AllGood 8 36169948434793600 15 9 L9 := (allGood_append (allGood_append g9_0 g9_1) g9_2)
noncomputable def B8_0 : List Nat := [0x133c37df08567321428007cb2c3085237614280071c30861732542806db058462731281b058726431280584127362a00491d58c60007cb2c3082573614280071c30816372542805d70578624312817057826431280578124362a01851d48c600071c30812736542802cb057461832280b057416832280574218362a01891c54c6001c70574623812807057326481280673124852a01891d44c600051c960d82006d72c70147258360800f2c70184567322802c701785643228070174658322802735648128051c960d8200030c30187624352800c301786243528030174528362801736248528051c960d82004d30456832172813045287613280461832572a140c59d086013042583617280416872532a15c058d08600412836572a11881c54c6211881d44c60147258360800030c30184267352800c301782643528030174258362801742638528051c960d82003cf045678213280f045238617280461782532a141184dc8600f042578613280416382572a14c1851c8600412786532a1095c058c621095c184c601472583608000c30456732182803045237618280461732582a0c551c9806003042573618280416372582a0d851c940608765432102a0d951c480621d950c840601472583608021d950c840200,0x1f6d72c712560378438007db5cb1c49580de10e0007db5cb1c49580de10e00132c78126047535802c78172046535807817604253588275046135a059c1148d2002c78612047535807861704253588625047135a145c1188d2007867104253588672045135a158411c8d208675042135a159c1048d22159c1084d2125603784380007db5cb1c49580de10e000f2c78126307545802c78172306545807817630254588275306145a059d0148d2002c78612307545807861730254588625307145a145d0188d2007867130254588672305145a158501c8d208675302145a159d0048d22159d0084d21256037843800030c38126347505800c38172346505803817634250588275346105a059cd14812000c38612347505803861734250588625347105a145cd18812003867134250588672345105a1584d1c81208765432105a159cd0481221d950c84128765432103800134725806080,0x1b5cb1c77c001db5cb18753462058007db5cb7ca19cd1441200077df7c49d4c1a116001c0959cc612200985cd61227816045238800859cd6122785104623887856041238861d4d188160007db5cb7ca19cd1441200077df7c49d411a0d6001c0958dc612200984dd61227816405238800858dd6122785140623888765432108861d4d18816001f7df7c051c960d82007df563721840781f567312840788765432107a1d950c841a001347258060941cc49218a0e1891d440600,0x1b5cb1c350123476858006d72c758763421058000c30c30147258360800b1c320814365788201843657894048d1da1600030c33256107847801c37315042689803035174268986c82050d95e2001c37351042689803031574268985c80610d95e2004958c1e11e185640723881856402738961d8d084160000c30c30147258360800b1c320813465788201834657894048d1da1600030c33256017847801c38012435679803302148567986c8204d195e2001c38021435679803876543210985c8060d195e20049580de11e185604723881856042738961d8d0841600030df7c051c960d82007d41cc49218a141cc86118a7012345687800c49c1590e0a0480d591e0a567812340780c049d1960a00,0x133c37c00df1f6db6e1d950c842a0001c71df01f6d34d59c4e08116001f6cf3d59c60c8116006cd6091d84060e1891d440627846530168000c30df01f6d75d59cc861016001f6cb2d59e084d016006c8e151d84060a0d91d4406278543610680174d19449e00e203d1945ca00e20d949e0411e02d19609c40e211961c840e2365278104780d95c86101e00,0x133c30c360341578298007db7db58024316798003cb1c36410352879800f0cd405d09a0a0c5d412188a5023167488800b7cb3501742682803cd41049e18a0c5c161098a5021376848854687210388004d75d3254730861980035c33175048622803cd05409a1ca0c1492185ca52031847688578461032880076c73052486172804c731705842628031230574869810523768498105326748995e11840ca2151a1c840e2000cb150234867980d041949e0a564780321880c15c5a108a520134867885786401238800,0x1f6d74cf0c0d159c4a2e0006d74cf0e0159cc493200174cf0e1019cc4972004cf0e1141cc49b200f0e11580c49f200e1159c048f221159cc4832034567128b80006d74cf0c2159cc493200174cf0c1219cc4972004cf0c1161cc49b200f0c115a0c49f200c1159e048f221d950c8432876543210b80000959e0d04e0,0x1f6d74cf0cc159d04a320000c30c30c4959e00d0e00030c3234786015a800c3238476015a803238746015a8248673015a9c158d04a360006d74cf0c4159e0d08e00174cf342678015a804cf348276015a80f348627015a8348672015aa1d950c84360000959e0d04e31672504848386725401480]
def c8_0 : Holds (lvl 8 8 4 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 8 36169948434793600 15 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
noncomputable def B8_1 : List Nat := [0x37c5d33cf3cde191484360006d74cf3c8e1d59005200174cf3ca11d58c052004cf256378104680f256748103682567831046a1d950c843a0000c35d33c4959e00d0e00133cd589e0411a03cd59ca0411a0d59e08411a234786015a80033587264014838672540148de0995005a0312675048580,0x1f6d74c6108d59d00134567802b8]
def c8_1 : Holds (lvl 8 8 4 GE L9 L8_1 B8_1 = true) := ⟨by decide +kernel⟩
theorem g8_1 : AllGood 8 36169948434793600 15 8 L8_1 :=
  lvl_sound (by norm_num) geq g9 L8_1 B8_1 c8_1.out
theorem g8 : AllGood 8 36169948434793600 15 8 L8 := (allGood_append g8_0 g8_1)
noncomputable def B7_0 : List Nat := [0x1b5cb1c4940d9d06006d72c71250367418006d72c7125036741800b1c195cc850e01c149cd850e0185cc950e716045232801c095cd850e0059cc950e75104623280085cd950e756041232875604213284940d9d060006d72c7125036741800b1c194dc490e01c184dd490e0148dc590e716405232801c058dd490e0094dc590e75140623280084dd590e756401232875640213284940d9d0600030c194d049ce00c184d149ce0148d059ce716345202800c058d149ce0094d059ce75134620281d950c840e75634120287654321029d950c84060076543210080,0x175d34c09944d1d6005cf3c09854d1d60030d58c85d00e06d40c851d8e09d158c04a006d33db27456301280032cb120653473802c4c90195d61d950c841650321476380071db025346170801d584dc810e04940d9d0e765432104801053462709404d099ce09d8d1440a00,0x1b5d33c30345612768005d33c370563124780133c3740631257803c3745031267803745601237874563120780d15849da0005d33c307563124780133c3047631257803c304573126780304567123787654321079d950c841a0000959cd0460,0x1b5d33c33056412778000c30c312567034180030c8d1d8055200c8dd1805520919cc05526053412788005d33c310567342180133cd09d8055203cd189c05520d19c805527654321088000959cd046316250472837625401280,0x36c4cf3cf3674521088005d33cf23756401280133cf274563012803c958dc410a0959d040ca3456701288000c32cb125670341800b356271042835672104288d1d8055200335726401283762540128dd9490052036521740380,0x1b5d33cb1dd950c84260001345670268]
def c7_0 : Holds (lvl 8 7 4 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 8 36169948434793600 15 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 8 36169948434793600 15 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d360154323002e79ec0a268460030d84d0940c020ac68420133c31056342100596ca08246602d890054cc329a090184158d0840038eca08426601d890144cc32a1908184158d084032a1908080,0x174cf0c0d1449940099e1b0298923803c364031257006c8a0246e1914c481c068a24ca00133c3065312470078608c624ae00c115848dc32a190839950c84140004ac68220,0x174cf0cc150499c001861892b01a0800c90d8054c11b200a9940d049a40038e1882b1a10801cd098054c1a3280919950c84240012b1a08880d0558c131a288180,0x5d33cb1d950c842c0009a2b0128]
def c6_0 : Holds (lvl 8 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 8 36169948434793600 15 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 8 36169948434793600 15 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x133cb1d50c8438004d14098]
def c5_0 : Holds (lvl 8 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 8 36169948434793600 15 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 8 36169948434793600 15 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 8 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 8 36169948434793600 15 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 8 36169948434793600 15 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 8 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 8 36169948434793600 15 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 8 36169948434793600 15 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 8 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 8 36169948434793600 15 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 8 36169948434793600 15 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 8 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 8 36169948434793600 15 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 8 36169948434793600 15 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 8 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 8 36169948434793600 15 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 8 36169948434793600 15 0 L0 := g0_0
end Case8_0

end SparsePeel

open DenseValue SparsePeel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R2.H3 := by
  exact value8 (found_of Case8_0.g0)
