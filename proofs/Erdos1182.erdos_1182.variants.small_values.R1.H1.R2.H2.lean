import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fintype

/-!
# Sparse triangle goodness at order 7

Credit: @kimihiro64. For the table of Brandt, Brinkmann and Harmuth (1998).
An obstruction at one more edge proves each upper bound. For the reverse
inequality, place the sparse graph in one of the listed dense patterns.
Peel minimum-degree vertices from an arbitrary triangle-free host. In
reverse order, cover every possible neighbourhood by branching on its
membership bits. Each terminal box gives an embedding, a permutation
into a retained host or a degree contradiction. The generator saturated
the intermediate graphs greedily and merged isomorphic hosts. Neither
heuristic is assumed by the kernel. The placements and the host checks
are composed here to obtain the exact bound.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f08b57778d4bdf6e156e66a48ba19c2bd46d57c/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.lean
-- The upper obstructions, placements and Ramsey conversion are from the sparse reduction.
namespace SparseBounds
open SimpleGraph Finset

lemma eraseTail {A : Type} [DecidableEq A] {x : A} {xs ys : List A}
    (h : (x::xs).Subperm ys) : xs.Subperm (ys.erase x) := by
  apply List.subperm_iff_count.mpr
  intro a
  have ha := List.subperm_iff_count.mp h a
  by_cases he : a = x
  · subst a
    simp only [List.count_cons_self,List.count_erase_self] at *
    omega
  · simpa [List.count_cons,List.count_erase_of_ne he,he,Ne.symm he] using ha

theorem search_complete {V A : Type} [DecidableEq A] (edge : V → V → Bool) (red : A → A → Bool)
    (colors : List A) (allColors : ∀ c, c ∈ colors) (label : V → A)
    (valid : ∀ v w, edge v w = true → red (label v) (label w) = false)
    (order : List V) (used : List (V × A)) (supply : List A)
    (prior : ∀ p ∈ used, p.2=label p.1) (enough : (order.map label).Subperm supply) :
    (order.foldr (fun v cont seen stock => colors.any (fun c =>
      stock.contains c && (seen.all fun p => !(edge v p.1 && red c p.2)) &&
        cont ((v,c)::seen) (stock.erase c))) (fun _ _ => true)) used supply=true := by
  induction order generalizing used supply with
  | nil => rfl
  | cons v vs ih =>
    apply List.any_eq_true.mpr
    refine ⟨label v,allColors _,?_⟩
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply List.contains_iff_mem.mpr
      obtain ⟨l,hp,hs⟩ := enough
      exact hs.subset (hp.mem_iff.mpr (by simp))
    · apply List.all_eq_true.mpr
      intro p hp
      rw [prior p hp]
      cases he : edge v p.1 with
      | false => simp
      | true => simp [valid _ _ he]
    · apply ih _ _ _ (eraseTail enough)
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · rfl
      · exact prior p h
theorem excludes {n h t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : SimpleGraph (Fin t)) [DecidableRel R.Adj] (group : Fin h → Fin t)
    (check : ((List.finRange n).foldr (fun v cont seen stock => (List.finRange t).any (fun c =>
      stock.contains c && (seen.all fun p => !(decide (G.Adj v p.1) && decide (R.Adj c p.2))) &&
        cont ((v,c)::seen) (stock.erase c))) (fun _ _ => true)) ([] : List (Fin n × Fin t)) ((List.finRange h).map group) = false) :
    ¬ G ⊑ (R.comap group)ᶜ := by
  rintro ⟨e⟩
  let label (i : Fin n) := group (e i)
  have enoughVertices : ((List.finRange n).map (fun v => e v)).Subperm (List.finRange h) :=
    ((List.nodup_finRange _).map e.injective).subperm (by intro x _; simp)
  obtain ⟨l,hp,hs⟩ := enoughVertices
  have en : ((List.finRange n).map label).Subperm ((List.finRange h).map group) := by
    refine ⟨l.map group,?_,hs.map group⟩
    simpa [List.map_map,label,Function.comp_def] using hp.map group
  have ok := search_complete (fun i j => decide (G.Adj i j)) (fun i j => decide (R.Adj i j))
    (List.finRange t) (by simp) label (by
      intro i j hij
      apply decide_eq_false
      exact (e.toHom.map_rel' (of_decide_eq_true hij)).2) (List.finRange n) [] _ (by simp) en
  exact Bool.noConfusion (ok.symm.trans check)

lemma forces_copy {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (good : Erdos1182.IsTriangleGood G)
    (C : SimpleGraph (Fin (2*n-1))) (ht : C.CliqueFree 3) : G ⊑ Cᶜ := by
  classical
  let S : Set ℕ := {m | ∀ B : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ B ∨ G ⊑ Bᶜ}
  change sInf S = 2*n-1 at good
  have ne : S.Nonempty := by
    by_contra hs
    rw [Set.not_nonempty_iff_eq_empty.mp hs,Nat.sInf_empty] at good
    omega
  have hit := Nat.sInf_mem ne
  rw [good] at hit
  exact (hit C).resolve_left (by simpa only [← completeGraph_eq_top,← not_cliqueFree_iff_top_isContained] using not_not_intro ht)

lemma blocks_upper {n q : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (size : G.edgeSet.ncard=q+1) (C : SimpleGraph (Fin (2*n-1))) (tr : C.CliqueFree 3)
    (no : ¬ G ⊑ Cᶜ) : Erdos1182.F n ≤ q := by
  unfold Erdos1182.F
  apply csSup_le'
  rintro z ⟨_,hz⟩
  by_contra! hlt
  exact no (forces_copy hn G (hz G gc (by omega)) C tr)

lemma triangle_free_comap {h t : ℕ} (R : SimpleGraph (Fin t)) (group : Fin h → Fin t)
    (tr : ∀ i j k, R.Adj i j → R.Adj i k → ¬R.Adj j k) : (R.comap group).CliqueFree 3 := by
  intro S hs
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact tr (group a) (group b) (group c) hab hac hbc

lemma radius {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (ball : ∀ w, v=w ∨ G.Adj v w ∨ ∃ k, G.Adj v k ∧ G.Adj k w) : G.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  refine ⟨v,?_⟩
  intro w
  rcases ball w with h|a|⟨k,b,c⟩
  · subst w; exact Reachable.refl _
  · exact a.reachable
  · exact b.reachable.trans c.reachable

lemma edgeNumber {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    G.edgeSet.ncard=G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

lemma sufficient {n : ℕ} (hn : 2≤n) (G : SimpleGraph (Fin n)) (gc : G.Connected)
    (all : ∀ C : SimpleGraph (Fin (2*n-1)), C.CliqueFree 3 → G ⊑ Cᶜ) : Erdos1182.IsTriangleGood G := by
  classical
  let S : Set ℕ := {m | ∀ C : SimpleGraph (Fin m), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  change sInf S=2*n-1
  have hm : 2*n-1 ∈ S := by
    intro C
    by_cases ht : C.CliqueFree 3
    · exact Or.inr (all C ht)
    · exact Or.inl (by simpa only [completeGraph_eq_top] using (not_cliqueFree_iff_top_isContained 3).mp ht)
  apply le_antisymm (Nat.sInf_le hm)
  apply le_csInf ⟨_,hm⟩
  intro m hh
  by_contra! hl
  obtain ⟨C,ht,no⟩ := OMA.tree_ramsey_lower_witness n m hn hl G gc
  exact (hh C).elim ht no

end SparseBounds

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f08b57778d4bdf6e156e66a48ba19c2bd46d57c/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.lean
namespace SparseBounds
open SimpleGraph Finset

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem upper7 : Erdos1182.F 7 ≤ 11 := by
  let G : SimpleGraph (Fin 7) :=
    { Adj := fun i j => i≠j ∧ (235277854 : ℕ).testBit ((min i j).val*7+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i≠j ∧ (45674713929892103111903021731849029443312095648 : ℕ).testBit ((min i j).val*13+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 13 → Fin 13 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  apply blocks_upper (by decide) G (radius G 3 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f08b57778d4bdf6e156e66a48ba19c2bd46d57c/reductions/Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H1.R1.lean
open List

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 30000 in
theorem certifiedSeven (G : SimpleGraph (Fin 7)) (connected : G.Connected)
    (size : G.edgeSet.ncard = 11) :
    ∃ m ∈ [8757838336,33688088], ∃ e : Fin 7 ↪ Fin 7, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val * 7 + (max (e i) (e j)).val) = false := by
  let Bit (a j : Nat) := a.testBit j = true
  let ones (w : Nat) := (1 <<< w) - 1
  let join (w l r : Nat) := (l &&& ones w) ||| (r <<< w)

  have ones_bit {w j} : Bit (ones w) j ↔ j < w := by
    simp [Bit, ones, Nat.shiftLeft_eq]
  have and_bit {a b j} : Bit (a &&& b) j ↔ Bit a j ∧ Bit b j := by simp [Bit]
  have or_bit {a b j} : Bit (a ||| b) j ↔ Bit a j ∨ Bit b j := by simp [Bit]
  have up_bit {a w j} : Bit (a <<< w) j ↔ w ≤ j ∧ Bit a (j-w) := by simp [Bit]
  have join_low {w l r j} (h : j < w) : Bit (join w l r) j ↔ Bit l j := by
    simp [join, or_bit, and_bit, ones_bit, up_bit, h, Nat.not_le_of_gt h]
  have join_high {w l r j} (h : w ≤ j) : Bit (join w l r) j ↔ Bit r (j-w) := by
    simp [join, or_bit, and_bit, ones_bit, up_bit, h, Nat.not_lt_of_ge h]


  let plane (k j : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun k v =>
    if j = k then join (2^k) 0 (ones (2^k)) else join (2^k) v v) k
  have planeStep (k j : Nat) : plane (k+1) j =
      (if j = k then join (2^k) 0 (ones (2^k)) else join (2^k) (plane k j) (plane k j)) := rfl

  have realizes (f : Nat → Prop) (k : Nat) :
      ∃ t < 2^k, ∀ j < k, Bit (plane k j) t ↔ f j := by
    induction k with
    | zero => exact ⟨0, by decide, by simp⟩
    | succ k ih =>
      obtain ⟨t, ht, H⟩ := ih
      by_cases hk : f k
      · refine ⟨2^k+t, by rw [Nat.pow_succ]; omega, ?_⟩
        intro j hj
        have ht' : 2^k ≤ 2^k+t := by omega
        by_cases hjk : j = k
        · subst j
          simpa [planeStep, ones_bit, join_high ht', hk] using ht
        · simpa [planeStep, ones_bit, hjk, join_high ht'] using H j (by omega)
      · refine ⟨t, by rw [Nat.pow_succ]; omega, ?_⟩
        intro j hj
        by_cases hjk : j = k
        · subst j
          rw [planeStep, if_pos rfl, join_low ht]
          simp [Bit, hk]
        · simpa [planeStep, ones_bit, hjk, join_low ht] using H j (by omega)

  let meet (u : Nat) (p : Nat → Nat) (s : List Nat) := s.foldr (fun x a => p x &&& a) u
  let union {α : Type} (f : α → Nat) (s : List α) := s.foldr (fun x a => f x ||| a) 0
  have meet_bit {u p s j} (hu : Bit u j) :
      Bit (meet u p s) j ↔ ∀ x ∈ s, Bit (p x) j := by
    induction s with
    | nil => simp [meet, hu]
    | cons x s ih => simpa [meet, and_bit] using and_congr_right (fun _ : Bit (p x) j => ih)
  have union_bit {α : Type} {f : α → Nat} {s j} :
      Bit (union f s) j ↔ ∃ x ∈ s, Bit (f x) j := by
    induction s with
    | nil => simp [union, Bit]
    | cons x s ih => simpa [union,or_bit] using or_congr_right ih

  let entries (k mask : Nat) : List Nat := (List.range k).filter mask.testBit
  let positive (k mask : Nat) := meet (ones (2^k)) (plane k) (entries k mask)
  let negative (k mask : Nat) := meet (ones (2^k)) (fun i => ones (2^k) ^^^ plane k i) (entries k mask)

  have positive_at {k t m} (ht : t < 2^k) :
      Bit (positive k m) t ↔ ∀ i ∈ entries k m, Bit (plane k i) t :=
    meet_bit (ones_bit.mpr ht)
  have negative_at {k t m} (ht : t < 2^k) :
      Bit (negative k m) t ↔ ∀ i ∈ entries k m, ¬Bit (plane k i) t := by
    simp only [negative]
    rw [meet_bit (ones_bit.mpr ht)]
    have hU := ones_bit.mpr ht
    simp only [Bit] at hU ⊢
    simp [hU]
  let V := Fin 7
  let ends : Fin 21 → V × V :=
    ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(1,2),(1,3),(1,4),(1,5),(1,6),(2,3),(2,4),(2,5),(2,6),(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
  let edgeAt (t : Fin 21) : Sym2 V := s((ends t).1,(ends t).2)
  have edges_inj : Function.Injective edgeAt := by decide
  have edges_onto : ∀ i j : V, i ≠ j → ∃ t : Fin 21, ends t = (i,j) ∨ ends t = (j,i) := by decide

  let packedPerm (code : Nat) (i : V) : V := Fin.ofNat 7 ((code >>> (3*i.val)) % 8)
  let maskBit (m : Nat) (i j : V) := m.testBit ((min i j).val*7+(max i j).val)
  have maskSymm (m) (i j : V) : maskBit m i j = maskBit m j i := by
    simp [maskBit,min_comm i j,max_comm i j]

  let Witness := Nat × Nat × Nat
  let validWitness (w : Witness) : Prop :=
    w.2.1 ∈ [8757838336,33688088] ∧ Function.Injective (packedPerm w.2.2) ∧ ∀ t : Fin 21,
    maskBit w.2.1 (packedPerm w.2.2 (ends t).1) (packedPerm w.2.2 (ends t).2) = (w.1 <<< 4).testBit t.val


  let validCut (w : Nat × Nat) : Prop :=
    (∃ a b : V, w.2.testBit a.val ≠ w.2.testBit b.val) ∧
    ∀ t : Fin 21, w.2.testBit (ends t).1.val ≠ w.2.testBit (ends t).2.val → (w.1 <<< 4).testBit t.val = true


  let selected (m : Nat) := Finset.univ.filter (fun t : Fin 21 => ((m <<< 4) ||| 15).testBit t.val)
  let validLarge (m : Nat) : Prop := 12 ≤ (selected m).card
  have normalizedCover (G : SimpleGraph V) (hc : G.Connected) (he : G.edgeSet.ncard = 11)
      (fixed : ∀ t : Fin 21, t.val < 4 → G.Adj (ends t).1 (ends t).2)
      (ws : List Witness) (ls : List Nat) (cs : List (Nat × Nat))
      (hw : ∀ w ∈ ws, validWitness w) (hl : ∀ l ∈ ls, validLarge l)
      (hcut : ∀ c ∈ cs, validCut c)
      (all : union (positive 17) ls ||| union (fun w => negative 17 w.1) cs ||| union (fun w => negative 17 w.1) ws = ones (2^17)) :
      ∃ m ∈ [8757838336,33688088], ∃ e : V ↪ V, ∀ i j, G.Adj i j → maskBit m (e i) (e j) = false := by
    classical
    let adj (j : Nat) := let t := Fin.ofNat 21 (j+4); G.Adj (ends t).1 (ends t).2
    obtain ⟨lane, low, atLane⟩ := realizes adj 17
    have residual (t : Fin 21) (ht : 4 ≤ t.val) : adj (t.val-4) ↔ G.Adj (ends t).1 (ends t).2 := by
      have h : Fin.ofNat 21 (t.val-4+4) = t := by
        apply Fin.ext; simp [Nat.sub_add_cancel ht]
      simp only [adj, h]
    have bit := (ones_bit.mpr low)
    rw [← all] at bit
    simp only [or_bit, union_bit] at bit
    have absent (m : Nat) (h : Bit (negative 17 m) lane) (t : Fin 21)
        (hit : (m <<< 4).testBit t.val = true) : ¬G.Adj (ends t).1 (ends t).2 := by
      simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
      have hlt : t.val-4 < 17 := by omega
      have hmem : t.val-4 ∈ entries 17 m := by simp [entries, hlt, hit.2]
      exact fun hrel => (negative_at low |>.1 h _ hmem) ((atLane _ hlt).2 ((residual t hit.1).2 hrel))
    rcases bit with ((⟨m,hm,hpos⟩ | ⟨w,hw',hneg⟩) | ⟨w,hw',hneg⟩)
    · have hs : Set.MapsTo edgeAt (selected m : Set (Fin 21)) G.edgeFinset := by
        intro t ht
        apply mem_edgeFinset.mpr
        change G.Adj (ends t).1 (ends t).2
        by_cases hb : t.val < 4
        · exact fixed t hb
        have hg : 4 ≤ t.val := by omega
        have outside : (15 : Nat).testBit t.val = false := by
          have hh : ∀ z : Fin 21, 4 ≤ z.val → (15 : Nat).testBit z.val = false := by decide
          exact hh t hg
        have ht' : ((m <<< 4) ||| 15).testBit t.val = true := (Finset.mem_filter.mp ht).2
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, outside, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at ht'
        have hlt : t.val-4 < 17 := by omega
        apply (residual t hg).1
        apply (atLane _ hlt).1
        apply (positive_at low).1 hpos
        simp [entries, hlt, ht'.2]
      have hh := Finset.card_le_card_of_injOn (s := selected m) (t := G.edgeFinset) edgeAt hs edges_inj.injOn
      rw [edgeNumber] at he
      have hlarge := hl m hm
      change 12 ≤ (selected m).card at hlarge
      omega
    · obtain ⟨⟨u,v,huv⟩, cross⟩ := hcut w hw'
      have same (i j : V) (ha : G.Adj i j) : w.2.testBit i.val = w.2.testBit j.val := by
        by_contra h
        obtain ⟨t,ht|ht⟩ := edges_onto i j ha.ne
        · apply absent _ hneg t _; simpa [ht] using ha
          apply cross; simpa [ht] using h
        · apply absent _ hneg t _; simpa [ht] using ha.symm
          apply cross; simpa [ht] using Ne.symm h
      have reachable {i j : V} (p : G.Walk i j) : w.2.testBit i.val = w.2.testBit j.val := by
        induction p with
        | nil => rfl
        | cons edge _ ih => exact (same _ _ edge).trans ih
      exact (huv (reachable (hc.preconnected u v).some)).elim
    · obtain ⟨hm,hinj,hbits⟩ := hw w hw'
      refine ⟨w.2.1, hm, ⟨packedPerm w.2.2, hinj⟩, ?_⟩
      intro i j ha
      change maskBit _ (packedPerm _ i) (packedPerm _ j) = false
      apply Bool.eq_false_iff.mpr
      intro hf
      obtain ⟨t,ht|ht⟩ := edges_onto i j ha.ne
      · apply absent _ hneg t _; simpa [ht] using ha
        simpa [← hbits t,ht] using hf
      · apply absent _ hneg t _; simpa [ht] using ha.symm
        simpa [← hbits t,ht,maskSymm _ (packedPerm _ j) (packedPerm _ i)] using hf


  have normalizeSeven (G : SimpleGraph V) (he : G.edgeSet.ncard = 11) :
      ∃ π : V ≃ V, ∀ t : Fin 21, t.val < 4 → (G.comap π).Adj (ends t).1 (ends t).2 := by
    classical
    have high : ∃ v, 4 ≤ G.degree v := by
      by_contra! hall
      have upper : ∑ v, G.degree v ≤ ∑ _ : V, 3 := Finset.sum_le_sum fun v _ => by have := hall v; omega
      rw [G.sum_degrees_eq_twice_card_edges] at upper
      rw [edgeNumber] at he
      simp [he, V] at upper
    obtain ⟨v,hv⟩ := high
    obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 4)
      (s := G.neighborFinset v) (by simpa using hv)
    have isAdj (a : Fin 4) := (G.mem_neighborFinset v (g a)).mp (hg ⟨a,rfl⟩)
    let star : Fin 5 → V := Fin.cases v g
    have sinj : Function.Injective star := by
      intro i j
      refine Fin.cases ?_ (fun x => ?_) i <;> refine Fin.cases ?_ (fun y => ?_) j
      · simp
      · exact fun h => ((isAdj y).ne h).elim
      · exact fun h => ((isAdj x).ne h.symm).elim
      · intro h; exact congrArg Fin.succ (g.injective h)
    let incl := Fin.castLEEmb (by decide : 5 ≤ 7)
    obtain ⟨π,hπ⟩ := Equiv.Perm.exists_extending_pair incl star incl.injective sinj
    have at0 : π 0 = v := hπ 0
    have atS (a : Fin 4) : π (incl a.succ) = g a := hπ a.succ
    have coords : ∀ t : Fin 21, t.val < 4 → ∃ a : Fin 4, ends t = (0,incl a.succ) := by decide
    refine ⟨π, ?_⟩
    intro t ht
    obtain ⟨a,ha⟩ := coords t ht
    simpa [SimpleGraph.comap_adj, ha, at0, atS] using isAdj a
  have rowSeven_of_data
      (ws : List Witness) (ls : List Nat) (cs : List (Nat × Nat))
      (hw : ∀ w ∈ ws, validWitness w) (hl : ∀ l ∈ ls, validLarge l)
      (hcut : ∀ c ∈ cs, validCut c)
      (all : union (positive 17) ls ||| union (fun w => negative 17 w.1) cs ||| union (fun w => negative 17 w.1) ws = ones (2^17))
      (G : SimpleGraph (Fin 7)) (connected : G.Connected) (size : G.edgeSet.ncard = 11) :
      ∃ m ∈ [8757838336,33688088], ∃ e : Fin 7 ↪ Fin 7, ∀ i j, G.Adj i j →
        m.testBit ((min (e i) (e j)).val * 7 + (max (e i) (e j)).val) = false := by
    classical
    obtain ⟨π, hπ⟩ := normalizeSeven G size
    let iso := Iso.comap π G
    have conn : (G.comap π).Connected := iso.connected_iff.mpr connected
    have ncard : (G.comap π).edgeSet.ncard = 11 := by
      rw [edgeNumber, iso.card_edgeFinset_eq, ← edgeNumber G, size]
    obtain ⟨m,hm,e,he⟩ := normalizedCover _ conn ncard hπ ws ls cs hw hl hcut all
    refine ⟨m,hm,π.symm.toEmbedding.trans e, ?_⟩
    intro i j hij
    apply he (π.symm i) (π.symm j)
    simpa only [SimpleGraph.comap_adj, π.apply_symm_apply] using hij
  let W0 : List (Witness) := [
  (12314, 8757838336, 1250837),
  (2860, 33688088, 1319654),
  (18469, 8757838336, 107366),
  (20780, 33688088, 1417318),
  (65752, 8757838336, 584024),
  (26912, 8757838336, 406952),
  (9624, 33688088, 169750),
  (38921, 8757838336, 402997),
  (61520, 33688088, 836934),
  (15376, 8757838336, 738920),
  (34984, 8757838336, 436128),
  (76804, 8757838336, 988456),
  (20816, 8757838336, 1389472),
  (34838, 8757838336, 1064021),
  (83220, 33688088, 342790),
  (45376, 8757838336, 836976),
  (35916, 33688088, 959014),
  (2744, 33688088, 1345190),
  (106625, 8757838336, 943173),
  (75788, 8757838336, 583520),
  (16903, 8757838336, 1433740),
  (8548, 8757838336, 742168),
  (73088, 33688088, 329518),
  (70824, 33688088, 415366),
  (50528, 33688088, 838166),
  (67376, 33688088, 105238),
  (2756, 8757838336, 1512672),
  (2740, 33688088, 1316070),
  (102468, 8757838336, 877408),
  (59432, 33688088, 51030),
  (1174, 8757838336, 1055957),
  (71768, 33688088, 329574),
  (71812, 8757838336, 354088),
  (32996, 8757838336, 727832),
  (71745, 8757838336, 1152046),
  (11267, 8757838336, 955780),
  (49688, 8757838336, 1653344),
  (17320, 33688088, 1409814),
  (36168, 33688088, 967190),
  (3364, 8757838336, 1745632)]
  have W0_ok : ∀ x ∈ W0, validWitness x := by decide +kernel
  let W1 : List (Witness) := [
  (98625, 8757838336, 925813),
  (44052, 33688088, 1224790),
  (82950, 8757838336, 856366),
  (20499, 8757838336, 1420300),
  (8732, 8757838336, 451864),
  (1607, 33688088, 843010),
  (11840, 8757838336, 955696),
  (34433, 8757838336, 662725),
  (45074, 8757838336, 836654),
  (28760, 33688088, 71526),
  (9089, 8757838336, 419013),
  (42512, 8757838336, 838824),
  (3124, 8757838336, 1516312),
  (9227, 8757838336, 951692),
  (103428, 8757838336, 877352),
  (41312, 8757838336, 961632),
  (99632, 33688088, 1096214),
  (66641, 8757838336, 922005),
  (39432, 8757838336, 403312),
  (2636, 8757838336, 1742104),
  (7297, 8757838336, 419461),
  (75888, 33688088, 791910),
  (78020, 33688088, 809046),
  (17794, 8757838336, 1092805),
  (8299, 33688088, 840098),
  (5952, 8757838336, 1139432),
  (9482, 8757838336, 792750),
  (51329, 8757838336, 1717317),
  (598, 8757838336, 1106077),
  (8402, 8757838336, 808038),
  (737, 8757838336, 1409702),
  (82961, 8757838336, 639086),
  (74284, 33688088, 643622),
  (2153, 8757838336, 1709085),
  (24604, 8757838336, 1354136),
  (25860, 8757838336, 1092336),
  (82241, 8757838336, 1155182),
  (20680, 8757838336, 1382304),
  (99860, 33688088, 1055446),
  (20912, 33688088, 1454726)]
  have W1_ok : ∀ x ∈ W1, validWitness x := by decide +kernel
  let W2 : List (Witness) := [
  (74245, 8757838336, 623406),
  (83988, 8757838336, 343392),
  (17436, 8757838336, 1355032),
  (122920, 33688088, 1147734),
  (45068, 8757838336, 726880),
  (17304, 33688088, 1323798),
  (837, 8757838336, 418005),
  (13336, 8757838336, 743008),
  (234, 8757838336, 1246301),
  (57872, 8757838336, 668528),
  (29200, 8757838336, 378280),
  (45952, 33688088, 530222),
  (34322, 8757838336, 835758),
  (6277, 8757838336, 157325),
  (69784, 8757838336, 350112),
  (72705, 8757838336, 1152326),
  (75832, 33688088, 558950),
  (28708, 8757838336, 386400),
  (49988, 33688088, 281302),
  (84232, 8757838336, 342440),
  (7712, 8757838336, 1414448),
  (33188, 8757838336, 437472),
  (86034, 8757838336, 1158157),
  (101248, 33688088, 569646),
  (49824, 8757838336, 371504),
  (98868, 33688088, 629286),
  (6708, 33688088, 1414182),
  (13860, 33688088, 382214),
  (74464, 33688088, 1168006),
  (5257, 8757838336, 394933),
  (68740, 8757838336, 579824),
  (90129, 8757838336, 639534),
  (82216, 8757838336, 1682016),
  (8612, 8757838336, 451808),
  (66252, 33688088, 348390),
  (3236, 8757838336, 1742048),
  (13412, 33688088, 840742),
  (30800, 33688088, 276822),
  (67636, 8757838336, 347032),
  (14401, 8757838336, 681485)]
  have W2_ok : ∀ x ∈ W2, validWitness x := by decide +kernel
  let W3 : List (Witness) := [
  (66753, 8757838336, 918197),
  (8275, 8757838336, 957460),
  (19084, 33688088, 1353478),
  (53568, 8757838336, 1127336),
  (3536, 33688088, 438550),
  (71792, 33688088, 103782),
  (6472, 8757838336, 1517152),
  (10282, 8757838336, 1107477),
  (116776, 33688088, 115542),
  (6952, 33688088, 1415302),
  (8560, 8757838336, 738136),
  (76040, 8757838336, 575344),
  (13632, 8757838336, 841008),
  (4920, 33688088, 1413286),
  (99488, 8757838336, 942760),
  (35028, 33688088, 177254),
  (70880, 33688088, 938630),
  (82260, 33688088, 342566),
  (8249, 8757838336, 418845),
  (45124, 8757838336, 845152),
  (84002, 8757838336, 1155637),
  (2126, 8757838336, 1054109),
  (86280, 8757838336, 1681512),
  (66196, 8757838336, 351456),
  (4873, 8757838336, 104622),
  (16737, 8757838336, 1417318),
  (905, 8757838336, 156877),
  (65748, 8757838336, 584472),
  (28784, 33688088, 361830),
  (9104, 8757838336, 476392),
  (59008, 33688088, 827694),
  (77988, 33688088, 120918),
  (72256, 8757838336, 1152424),
  (7312, 8757838336, 476840),
  (69670, 8757838336, 1150037),
  (28960, 8757838336, 378224),
  (92232, 33688088, 858438),
  (115012, 33688088, 805462),
  (86160, 8757838336, 1688680),
  (49203, 33688088, 379778)]
  have W3_ok : ∀ x ∈ W3, validWitness x := by decide +kernel
  let W4 : List (Witness) := [
  (5736, 33688088, 381094),
  (66388, 33688088, 330470),
  (18467, 8757838336, 1417780),
  (45112, 33688088, 530278),
  (47152, 33688088, 47446),
  (78860, 33688088, 1070678),
  (13536, 33688088, 841750),
  (6289, 8757838336, 141197),
  (49600, 8757838336, 1258152),
  (16423, 8757838336, 1433684),
  (10307, 8757838336, 955444),
  (67272, 33688088, 807702),
  (17926, 8757838336, 1118453),
  (90304, 8757838336, 858480),
  (57361, 8757838336, 668213),
  (70665, 8757838336, 624750),
  (28684, 8757838336, 1644384),
  (18513, 8757838336, 408597),
  (12302, 8757838336, 1246805),
  (84056, 33688088, 340326),
  (4440, 8757838336, 1623384),
  (39232, 8757838336, 1095080),
  (34416, 33688088, 821926),
  (33799, 8757838336, 974988),
  (34656, 33688088, 822038),
  (3714, 8757838336, 1250501),
  (2672, 8757838336, 1712984),
  (20611, 8757838336, 1434692),
  (66768, 8757838336, 1004192),
  (41356, 33688088, 694022),
  (185, 8757838336, 156765),
  (39041, 8757838336, 403333),
  (11592, 33688088, 956550),
  (1809, 8757838336, 1712333),
  (8616, 8757838336, 1742496),
  (119168, 33688088, 144046),
  (346, 8757838336, 1059933),
  (50193, 8757838336, 667765),
  (10704, 33688088, 440342),
  (8346, 8757838336, 1054613)]
  have W4_ok : ∀ x ∈ W4, validWitness x := by decide +kernel
  let W5 : List (Witness) := [
  (13864, 33688088, 383110),
  (214, 8757838336, 1073821),
  (106753, 8757838336, 928837),
  (41226, 8757838336, 796782),
  (26756, 8757838336, 1615656),
  (16681, 8757838336, 109158),
  (3872, 8757838336, 1712872),
  (41744, 8757838336, 701232),
  (69808, 8757838336, 1692768),
  (12824, 8757838336, 1660512),
  (117888, 33688088, 803502),
  (6661, 8757838336, 103726),
  (62592, 33688088, 829486),
  (9568, 8757838336, 957600),
  (70154, 8757838336, 1148301),
  (69702, 8757838336, 852838),
  (30816, 33688088, 362838),
  (10944, 8757838336, 1107624),
  (102418, 8757838336, 868910),
  (66338, 8757838336, 1151157),
  (12810, 8757838336, 1115765),
  (1354, 8757838336, 793254),
  (82276, 33688088, 109158),
  (20704, 8757838336, 1434720),
  (82200, 8757838336, 342944),
  (50756, 33688088, 830214),
  (66280, 33688088, 119462),
  (53266, 8757838336, 1126965),
  (12422, 8757838336, 1246861),
  (14353, 8757838336, 1713677),
  (2872, 33688088, 1355942),
  (7440, 8757838336, 1357104),
  (3116, 8757838336, 1512728),
  (73921, 8757838336, 918645),
  (22032, 8757838336, 380072),
  (1127, 33688088, 842786),
  (74497, 8757838336, 643846),
  (66344, 8757838336, 1677984),
  (4536, 33688088, 1316518),
  (5641, 8757838336, 362670)]
  have W5_ok : ∀ x ∈ W5, validWitness x := by decide +kernel
  let W6 : List (Witness) := [
  (14593, 8757838336, 1713733),
  (49704, 8757838336, 371616),
  (70402, 8757838336, 1154181),
  (18632, 8757838336, 1353632),
  (1729, 8757838336, 658637),
  (123264, 33688088, 1061550),
  (70787, 33688088, 938672),
  (24660, 8757838336, 1092504),
  (2760, 8757838336, 1369760),
  (33636, 33688088, 273126),
  (47200, 33688088, 821590),
  (8362, 8757838336, 1083285),
  (82438, 8757838336, 1171597),
  (6804, 33688088, 1317078),
  (49538, 8757838336, 1258117),
  (33554, 8757838336, 1093813),
  (82996, 33688088, 625254),
  (49413, 8757838336, 1716365),
  (51209, 8757838336, 1717261),
  (99092, 33688088, 572166),
  (33923, 8757838336, 975492),
  (1190, 8757838336, 1084629),
  (1857, 8757838336, 680141),
  (58240, 33688088, 537390),
  (22692, 33688088, 1411158),
  (17776, 33688088, 277158),
  (98355, 33688088, 1153936),
  (102409, 8757838336, 628782),
  (104544, 33688088, 1152326),
  (66888, 8757838336, 989856),
  (41416, 33688088, 1218182),
  (8660, 33688088, 427238),
  (33384, 8757838336, 662872),
  (78404, 33688088, 938070),
  (36916, 8757838336, 404376),
  (865, 8757838336, 1413286),
  (9120, 8757838336, 419048),
  (71240, 33688088, 938518),
  (84482, 8757838336, 1155973),
  (14850, 8757838336, 1140293)]
  have W6_ok : ∀ x ∈ W6, validWitness x := by decide +kernel
  let W7 : List (Witness) := [
  (21260, 33688088, 1442518),
  (1294, 8757838336, 1073877),
  (590, 8757838336, 1084573),
  (53764, 8757838336, 372008),
  (34992, 8757838336, 1750112),
  (12805, 8757838336, 361774),
  (78884, 33688088, 1167446),
  (91008, 33688088, 623406),
  (50724, 33688088, 371462),
  (42136, 33688088, 1218070),
  (32000, 33688088, 276654),
  (4489, 8757838336, 136885),
  (4619, 8757838336, 1410444),
  (18577, 8757838336, 144501),
  (15361, 8757838336, 681541),
  (41364, 33688088, 701190),
  (106760, 8757838336, 993384),
  (17512, 8757838336, 1121624),
  (93696, 33688088, 922670),
  (6157, 8757838336, 157269),
  (84033, 8757838336, 1155630),
  (73880, 8757838336, 579488),
  (99075, 33688088, 1153712),
  (74404, 33688088, 643846),
  (75304, 33688088, 1167894),
  (30080, 33688088, 71470),
  (5763, 33688088, 381234),
  (35020, 33688088, 435750),
  (98373, 8757838336, 942165),
  (55299, 33688088, 377202),
  (2896, 8757838336, 1359008),
  (17681, 8757838336, 405685),
  (17670, 8757838336, 1089781),
  (9733, 8757838336, 656117),
  (14912, 8757838336, 1140328),
  (41106, 8757838336, 803950),
  (17496, 8757838336, 1092952),
  (1137, 8757838336, 680029),
  (233, 8757838336, 1705053),
  (70344, 33688088, 415254)]
  have W7_ok : ∀ x ∈ W7, validWitness x := by decide +kernel
  let W8 : List (Witness) := [
  (16499, 33688088, 363426),
  (10544, 8757838336, 439712),
  (72194, 8757838336, 1152389),
  (34962, 8757838336, 1062005),
  (74761, 8757838336, 918925),
  (82756, 33688088, 395990),
  (3842, 8757838336, 1254085),
  (86146, 8757838336, 1172549),
  (98834, 8757838336, 868462),
  (32843, 8757838336, 975380),
  (9832, 33688088, 839846),
  (82768, 33688088, 408086),
  (334, 8757838336, 1055901),
  (103440, 8757838336, 869288),
  (21140, 33688088, 1446102),
  (33548, 8757838336, 469728),
  (56832, 33688088, 377006),
  (100928, 8757838336, 926576),
  (50468, 33688088, 51926),
  (16812, 33688088, 1351910),
  (49235, 33688088, 838530),
  (4203, 33688088, 381346),
  (50768, 33688088, 838278),
  (2664, 8757838336, 1709400),
  (82576, 8757838336, 1688232),
  (11292, 33688088, 689766),
  (6576, 33688088, 1357846),
  (45188, 8757838336, 726824),
  (74316, 33688088, 872550),
  (66792, 33688088, 807590),
  (1826, 8757838336, 1138893),
  (8387, 8757838336, 951412),
  (18988, 33688088, 1417766),
  (13057, 8757838336, 382214),
  (73890, 8757838336, 918638),
  (18032, 33688088, 363174),
  (26644, 8757838336, 472416),
  (100408, 33688088, 569702),
  (74250, 8757838336, 854126),
  (41608, 8757838336, 694064)]
  have W8_ok : ∀ x ∈ W8, validWitness x := by decide +kernel
  let W9 : List (Witness) := [
  (107024, 8757838336, 871528),
  (33811, 8757838336, 958860),
  (34248, 33688088, 951062),
  (35843, 8757838336, 959364),
  (9738, 8757838336, 821422),
  (45065, 8757838336, 661045),
  (71716, 8757838336, 1676640),
  (8932, 33688088, 283878),
  (98704, 8757838336, 572208),
  (99152, 33688088, 1096326),
  (115748, 33688088, 1149526),
  (104472, 33688088, 571718),
  (104451, 33688088, 1152368),
  (53408, 8757838336, 371056),
  (16600, 8757838336, 1616216),
  (100417, 8757838336, 926261),
  (5652, 8757838336, 1659616),
  (4867, 8757838336, 1416324),
  (34316, 8757838336, 727776),
  (33696, 8757838336, 404712),
  (5254, 8757838336, 1082613),
  (37636, 8757838336, 404208),
  (3376, 8757838336, 441504),
  (82210, 8757838336, 1155189),
  (6728, 8757838336, 1402464),
  (20636, 33688088, 1381926),
  (86026, 8757838336, 1172493),
  (18056, 8757838336, 1644776),
  (15392, 8757838336, 681576),
  (75016, 8757838336, 989352),
  (9772, 33688088, 545510),
  (75040, 8757838336, 924840),
  (39072, 8757838336, 403368),
  (2093, 8757838336, 136605),
  (57632, 8757838336, 668584),
  (57400, 33688088, 537446),
  (72196, 8757838336, 1676584),
  (38930, 8757838336, 1094709),
  (6480, 8757838336, 1357216),
  (66130, 8757838336, 872550)]
  have W9_ok : ∀ x ∈ W9, validWitness x := by decide +kernel
  let W10 : List (Witness) := [
  (16848, 8757838336, 1520288),
  (21640, 8757838336, 1382192),
  (75810, 8757838336, 922670),
  (3184, 8757838336, 1254232),
  (36940, 8757838336, 694680),
  (83268, 33688088, 858886),
  (17120, 8757838336, 1434272),
  (76352, 8757838336, 922992),
  (18050, 8757838336, 1121477),
  (8263, 8757838336, 953428),
  (1557, 8757838336, 1708245),
  (28416, 33688088, 275758),
  (13570, 8757838336, 840966),
  (35992, 33688088, 444038),
  (98584, 8757838336, 572320),
  (70464, 8757838336, 1154216),
  (3288, 33688088, 427686),
  (49764, 33688088, 371238),
  (69707, 33688088, 938896),
  (1426, 8757838336, 1060045),
  (104832, 33688088, 571438),
  (12325, 8757838336, 361830),
  (18004, 33688088, 72422),
  (32821, 8757838336, 401821),
  (75009, 8757838336, 924805),
  (33074, 8757838336, 1094037),
  (34016, 8757838336, 975520),
  (100420, 8757838336, 992096),
  (51392, 8757838336, 1258600),
  (12450, 8757838336, 1116045),
  (70024, 8757838336, 350000),
  (103808, 33688088, 852782),
  (82003, 33688088, 924560),
  (9680, 33688088, 954646),
  (6684, 33688088, 1377894),
  (54288, 8757838336, 1127280),
  (84004, 8757838336, 1680224),
  (5506, 8757838336, 1107141),
  (66828, 8757838336, 584416),
  (16612, 8757838336, 1645336)]
  have W10_ok : ∀ x ∈ W10, validWitness x := by decide +kernel
  let W11 : List (Witness) := [
  (9859, 33688088, 839986),
  (33672, 8757838336, 469224),
  (313, 8757838336, 142429),
  (33560, 8757838336, 1620640),
  (16490, 8757838336, 1121309),
  (13356, 33688088, 546406),
  (80640, 33688088, 104622),
  (70408, 8757838336, 1677480),
  (20904, 33688088, 1447558),
  (53508, 8757838336, 1651496),
  (98632, 8757838336, 993888),
  (101380, 8757838336, 992040),
  (10882, 8757838336, 1107589),
  (86336, 8757838336, 1158248),
  (18693, 8757838336, 146573),
  (57354, 8757838336, 829486),
  (24676, 8757838336, 1121176),
  (33050, 8757838336, 1061781),
  (6179, 8757838336, 1414196),
  (91144, 8757838336, 858536),
  (4198, 8757838336, 1115037),
  (83536, 33688088, 924182),
  (7681, 8757838336, 1414406),
  (3334, 8757838336, 1057525),
  (2162, 8757838336, 1253917),
  (22820, 33688088, 1425494),
  (76290, 8757838336, 922950),
  (92544, 33688088, 342062),
  (5040, 33688088, 1413398),
  (5904, 8757838336, 1655528),
  (19024, 8757838336, 1391712),
  (98888, 8757838336, 879200),
  (5708, 33688088, 86758),
  (18272, 33688088, 363286),
  (102720, 8757838336, 869232),
  (6832, 33688088, 1415190),
  (1673, 8757838336, 1705165),
  (49173, 8757838336, 1716309),
  (4249, 8757838336, 137109),
  (90369, 8757838336, 639814)]
  have W11_ok : ∀ x ∈ W11, validWitness x := by decide +kernel
  let W12 : List (Witness) := [
  (66369, 8757838336, 1151150),
  (74120, 8757838336, 579376),
  (181, 8757838336, 156317),
  (9896, 33688088, 55062),
  (1318, 8757838336, 1106133),
  (709, 8757838336, 396501),
  (71714, 8757838336, 1152053),
  (3744, 8757838336, 1709288),
  (52225, 8757838336, 670789),
  (45314, 8757838336, 836934),
  (66098, 8757838336, 1151381),
  (89216, 33688088, 394926),
  (118856, 33688088, 918358),
  (5680, 8757838336, 384160),
  (1558, 8757838336, 1249493),
  (110976, 33688088, 1054382),
  (16596, 8757838336, 1616664),
  (98945, 8757838336, 629510),
  (85376, 33688088, 340270),
  (82624, 8757838336, 1172136),
  (3776, 8757838336, 1250536),
  (19713, 8757838336, 408709),
  (53336, 33688088, 78694),
  (26634, 8757838336, 1091125),
  (12363, 33688088, 842114),
  (33541, 8757838336, 401653),
  (35846, 8757838336, 795438),
  (49669, 8757838336, 368942),
  (70852, 33688088, 873222),
  (49442, 8757838336, 1126797),
  (27152, 8757838336, 406896),
  (71824, 8757838336, 346024),
  (18640, 8757838336, 1520736),
  (13321, 8757838336, 657013),
  (12301, 8757838336, 1705557),
  (51360, 8757838336, 1717352),
  (8418, 8757838336, 951398),
  (53352, 33688088, 368998),
  (1347, 8757838336, 954548),
  (28804, 8757838336, 1644328)]
  have W12_ok : ∀ x ∈ W12, validWitness x := by decide +kernel
  let W13 : List (Witness) := [
  (21144, 33688088, 1447446),
  (82320, 8757838336, 342832),
  (230, 8757838336, 1245853),
  (94232, 33688088, 137046),
  (12673, 8757838336, 1709701),
  (5638, 8757838336, 1114869),
  (41172, 33688088, 951398),
  (57474, 8757838336, 829766),
  (14594, 8757838336, 1254981),
  (3176, 8757838336, 1250648),
  (66850, 8757838336, 921774),
  (51234, 8757838336, 1129485),
  (49189, 8757838336, 368998),
  (6659, 8757838336, 1414532),
  (1610, 8757838336, 821926),
  (75908, 8757838336, 583464),
  (12421, 8757838336, 1705613),
  (4297, 8757838336, 395157),
  (57448, 33688088, 827750),
  (2161, 8757838336, 1712669),
  (29704, 8757838336, 1120112),
  (75844, 8757838336, 988512),
  (19592, 8757838336, 1353520),
  (1418, 8757838336, 1074381),
  (25220, 8757838336, 1382640),
  (85024, 8757838336, 1155952),
  (626, 8757838336, 1138781),
  (35648, 8757838336, 1096872),
  (8816, 8757838336, 680792),
  (9985, 8757838336, 680645),
  (74757, 8757838336, 920717),
  (54912, 33688088, 368942),
  (33098, 8757838336, 797286),
  (20491, 8757838336, 1434636),
  (28288, 33688088, 42798),
  (86274, 8757838336, 1158213),
  (32883, 33688088, 822178),
  (28682, 8757838336, 1119797),
  (12358, 8757838336, 820582),
  (52256, 8757838336, 670824)]
  have W13_ok : ∀ x ∈ W13, validWitness x := by decide +kernel
  let W14 : List (Witness) := [
  (18697, 8757838336, 144781),
  (34883, 8757838336, 959028),
  (73936, 8757838336, 1004640),
  (106656, 8757838336, 943208),
  (35078, 8757838336, 1064077),
  (4960, 8757838336, 1416352),
  (9748, 8757838336, 742112),
  (6181, 8757838336, 103782),
  (69860, 33688088, 119910),
  (74371, 33688088, 1168048),
  (117376, 33688088, 115374),
  (102529, 8757838336, 629062),
  (100612, 8757838336, 572712),
  (11348, 33688088, 955430),
  (53257, 8757838336, 370734),
  (106784, 8757838336, 928872),
  (3713, 8757838336, 1709253),
  (50435, 33688088, 838194),
  (301, 8757838336, 138397),
  (49568, 8757838336, 1716904),
  (33648, 33688088, 47782),
  (1549, 8757838336, 1704661),
  (26884, 8757838336, 472360),
  (71944, 8757838336, 345968),
  (49923, 33688088, 379442),
  (3404, 33688088, 172774),
  (4615, 8757838336, 1412236),
  (16915, 8757838336, 1417612),
  (35082, 8757838336, 1062285),
  (218, 8757838336, 1074269),
  (5856, 33688088, 381206),
  (39024, 33688088, 46438),
  (2693, 8757838336, 136437),
  (33122, 8757838336, 958566),
  (69825, 8757838336, 1148014),
  (39016, 33688088, 272230),
  (6452, 33688088, 1356838),
  (12736, 8757838336, 1250984),
  (74528, 8757838336, 643888),
  (66224, 8757838336, 1692320)]
  have W14_ok : ∀ x ∈ W14, validWitness x := by decide +kernel
  let W15 : List (Witness) := [
  (82450, 8757838336, 1155469),
  (50228, 33688088, 539238),
  (66960, 8757838336, 576744),
  (53268, 8757838336, 1651552),
  (17932, 8757838336, 1645280),
  (14624, 8757838336, 1713768),
  (81990, 8757838336, 856422),
  (18949, 8757838336, 107310),
  (10896, 8757838336, 1623720),
  (19108, 33688088, 1417990),
  (16721, 8757838336, 405909),
  (9952, 33688088, 839958),
  (17092, 8757838336, 1383648),
  (19969, 8757838336, 1417990),
  (11024, 8757838336, 439600),
  (9500, 33688088, 688870),
  (49174, 8757838336, 1257557),
  (675, 8757838336, 1409716),
  (2644, 8757838336, 1745688),
  (28929, 8757838336, 378182),
  (33091, 8757838336, 958580),
  (16824, 33688088, 1323686),
  (73797, 8757838336, 920661),
  (12876, 33688088, 87654),
  (6444, 33688088, 1320550),
  (69794, 8757838336, 1148021),
  (11472, 33688088, 956438),
  (39044, 8757838336, 468776),
  (2884, 8757838336, 1516256),
  (33000, 8757838336, 727384),
  (67668, 8757838336, 576408),
  (98377, 8757838336, 942613),
  (8492, 8757838336, 480536),
  (56448, 33688088, 280238),
  (18453, 8757838336, 146517),
  (28689, 8757838336, 377902),
  (809, 8757838336, 105126),
  (16665, 8757838336, 144277),
  (10310, 8757838336, 791910),
  (27656, 8757838336, 1091440)]
  have W15_ok : ∀ x ∈ W15, validWitness x := by decide +kernel
  let W16 : List (Witness) := [
  (24620, 8757838336, 1382808),
  (82984, 8757838336, 649824),
  (50736, 33688088, 379526),
  (11270, 8757838336, 791854),
  (12331, 33688088, 383362),
  (38924, 8757838336, 468832),
  (26116, 8757838336, 1121008),
  (6564, 33688088, 1345750),
  (20745, 8757838336, 108654),
  (22676, 33688088, 1325142),
  (43276, 33688088, 181846),
  (8852, 8757838336, 480480),
  (102920, 8757838336, 629160),
  (33948, 33688088, 692454),
  (12674, 8757838336, 1250949),
  (913, 8757838336, 142541),
  (4452, 8757838336, 1659672),
  (5520, 8757838336, 1623272),
  (33308, 8757838336, 437528),
  (1810, 8757838336, 1253581),
  (8788, 8757838336, 713496),
  (75841, 8757838336, 922677),
  (66633, 8757838336, 918421),
  (66952, 8757838336, 583912),
  (49537, 8757838336, 1716869),
  (48640, 33688088, 821422),
  (13443, 33688088, 841778),
  (21272, 33688088, 1454614),
  (39170, 8757838336, 1095045),
  (20739, 8757838336, 1420356),
  (9808, 8757838336, 842912),
  (18256, 33688088, 277270),
  (2134, 8757838336, 1057693),
  (83136, 8757838336, 858928),
  (62208, 33688088, 377902),
  (12900, 33688088, 381990),
  (20832, 8757838336, 1420384),
  (34464, 8757838336, 662760),
  (70662, 8757838336, 852782),
  (17452, 8757838336, 1383704)]
  have W16_ok : ∀ x ∈ W16, validWitness x := by decide +kernel
  let W17 : List (Witness) := [
  (16785, 8757838336, 144053),
  (4321, 8757838336, 1410150),
  (8504, 8757838336, 476504),
  (66722, 8757838336, 918190),
  (3841, 8757838336, 1712837),
  (74288, 8757838336, 644000),
  (41128, 8757838336, 694176),
  (3904, 8757838336, 1254120),
  (99333, 8757838336, 942221),
  (4273, 8757838336, 119910),
  (66601, 8757838336, 625254),
  (5352, 33688088, 284326),
  (50306, 8757838336, 830214),
  (5832, 33688088, 284438),
  (6948, 33688088, 1414406),
  (8856, 8757838336, 1627808),
  (4464, 8757838336, 1655640),
  (41219, 8757838336, 961604),
  (46084, 8757838336, 845096),
  (105728, 33688088, 1094702),
  (33336, 8757838336, 404824),
  (70732, 33688088, 872998),
  (3240, 8757838336, 452256),
  (18972, 33688088, 1388646),
  (40576, 33688088, 272174),
  (66868, 33688088, 559846),
  (6936, 33688088, 1357958),
  (5268, 8757838336, 1627360),
  (3284, 33688088, 169190),
  (99888, 33688088, 1153558),
  (3206, 8757838336, 1053941),
  (43204, 33688088, 952406),
  (17937, 8757838336, 377006),
  (8586, 8757838336, 1054389),
  (8293, 8757838336, 656285),
  (51776, 8757838336, 1129576),
  (36964, 8757838336, 662424),
  (35868, 33688088, 700518),
  (44044, 33688088, 1214038),
  (563, 8757838336, 1413524)]
  have W17_ok : ∀ x ∈ W17, validWitness x := by decide +kernel
  let W18 : List (Witness) := [
  (18604, 33688088, 1353254),
  (66119, 33688088, 941136),
  (6241, 8757838336, 1414182),
  (98341, 8757838336, 627046),
  (32839, 8757838336, 974932),
  (10016, 8757838336, 680680),
  (101408, 8757838336, 926632),
  (10338, 8757838336, 955430),
  (11412, 33688088, 170198),
  (1575, 33688088, 384258),
  (16474, 8757838336, 1092637),
  (7328, 8757838336, 419496),
  (358, 8757838336, 1249437),
  (68356, 8757838336, 346864),
  (42252, 33688088, 1213142),
  (19744, 8757838336, 408744),
  (84112, 8757838336, 342384),
  (26636, 8757838336, 1615712),
  (17027, 8757838336, 1434244),
  (28864, 8757838336, 1120168),
  (369, 8757838336, 1712221),
  (4135, 8757838336, 1412180),
  (19096, 33688088, 1361542),
  (1234, 8757838336, 807590),
  (17800, 8757838336, 1616104),
  (8664, 33688088, 169638),
  (4186, 8757838336, 1106973),
  (1129, 8757838336, 658525),
  (781, 8757838336, 156373),
  (49222, 8757838336, 827750),
  (34914, 8757838336, 959014),
  (4428, 8757838336, 1627416),
  (689, 8757838336, 119462),
  (10506, 8757838336, 1058421),
  (32825, 8757838336, 404509),
  (13088, 8757838336, 382256),
  (33938, 8757838336, 803502),
  (18856, 33688088, 1361430),
  (70976, 8757838336, 873264),
  (370, 8757838336, 1253469)]
  have W18_ok : ∀ x ∈ W18, validWitness x := by decide +kernel
  let W19 : List (Witness) := [
  (1250, 8757838336, 950950),
  (5348, 33688088, 54502),
  (26641, 8757838336, 406581),
  (9475, 8757838336, 957572),
  (43156, 33688088, 178262),
  (26816, 8757838336, 1091496),
  (5568, 8757838336, 1107176),
  (14370, 8757838336, 1140237),
  (50248, 8757838336, 830368),
  (6932, 33688088, 1357062),
  (53506, 8757838336, 1127301),
  (13476, 33688088, 55510),
  (26881, 8757838336, 406917),
  (51720, 8757838336, 1652840),
  (36354, 8757838336, 959238),
  (6752, 8757838336, 1414560),
  (43332, 33688088, 966742),
  (38020, 8757838336, 694512),
  (4892, 33688088, 1376998),
  (12848, 8757838336, 382368),
  (98856, 8757838336, 629664),
  (32869, 8757838336, 659869),
  (40704, 33688088, 46382),
  (10692, 33688088, 428246),
  (41184, 8757838336, 975968),
  (10536, 8757838336, 1746528),
  (35592, 8757838336, 1620136),
  (20884, 33688088, 1389318),
  (5232, 8757838336, 1139544),
  (45216, 8757838336, 661416),
  (8237, 8757838336, 394653),
  (20625, 8757838336, 115822),
  (9508, 8757838336, 713440),
  (22024, 8757838336, 387240),
  (19120, 33688088, 1426054),
  (36108, 33688088, 180950),
  (50200, 8757838336, 735840),
  (75920, 8757838336, 575400),
  (661, 8757838336, 138453),
  (615, 33688088, 384034)]
  have W19_ok : ∀ x ∈ W19, validWitness x := by decide +kernel
  let W20 : List (Witness) := [
  (11544, 33688088, 440454),
  (100496, 8757838336, 571760),
  (11540, 33688088, 439558),
  (12370, 8757838336, 840742),
  (57412, 8757838336, 830816),
  (58372, 8757838336, 830760),
  (10580, 33688088, 439334),
  (35980, 33688088, 435974),
  (17856, 8757838336, 1092840),
  (20000, 8757838336, 1418032),
  (53377, 8757838336, 371014),
  (3416, 33688088, 438438),
  (1577, 8757838336, 363174),
  (69714, 8757838336, 872998),
  (4174, 8757838336, 1082781),
  (66881, 8757838336, 921781),
  (18947, 8757838336, 1418116),
  (4147, 8757838336, 1416212),
  (100866, 8757838336, 926534),
  (12996, 33688088, 284886),
  (1219, 8757838336, 950964),
  (60032, 33688088, 50862),
  (4552, 8757838336, 1513120),
  (17960, 8757838336, 387744),
  (66122, 8757838336, 854630),
  (1107, 8757838336, 954772),
  (41116, 33688088, 693798),
  (1069, 8757838336, 396445),
  (33240, 33688088, 176806),
  (35936, 8757838336, 959392),
  (33956, 8757838336, 695520),
  (32948, 8757838336, 469784),
  (70704, 8757838336, 646240),
  (10374, 8757838336, 1074829),
  (9223, 8757838336, 953484),
  (26736, 33688088, 275814),
  (17688, 8757838336, 473760),
  (33665, 8757838336, 404677),
  (11360, 8757838336, 955808),
  (8760, 8757838336, 419160)]
  have W20_ok : ∀ x ∈ W20, validWitness x := by decide +kernel
  let W21 : List (Witness) := [
  (34440, 8757838336, 727272),
  (12931, 33688088, 383026),
  (16675, 8757838336, 1417332),
  (65868, 8757838336, 580888),
  (16836, 8757838336, 1354976),
  (803, 8757838336, 1413300),
  (8842, 8757838336, 1083061),
  (22796, 33688088, 1328726),
  (13392, 8757838336, 841120),
  (555, 8757838336, 1409940),
  (11304, 8757838336, 714336),
  (1077, 8757838336, 417949),
  (2101, 8757838336, 140189),
  (35464, 8757838336, 436016),
  (90242, 8757838336, 858438),
  (16427, 8757838336, 1434132),
  (4548, 8757838336, 1369312),
  (20876, 33688088, 1382150),
  (71692, 8757838336, 354144),
  (45185, 8757838336, 661381),
  (8936, 33688088, 54950),
  (40971, 8757838336, 975884),
  (20660, 33688088, 1410150),
  (73809, 8757838336, 924693),
  (34008, 33688088, 950950),
  (33200, 8757838336, 1749664),
  (38932, 8757838336, 1619296),
  (18852, 33688088, 1360086),
  (6409, 8757838336, 140917),
  (1698, 8757838336, 1117389),
  (35888, 8757838336, 703584),
  (6217, 8757838336, 419349),
  (357, 8757838336, 1708189),
  (41264, 8757838336, 701344),
  (19720, 8757838336, 473256),
  (18529, 8757838336, 1417766),
  (229, 8757838336, 1704605),
  (28802, 8757838336, 1120133),
  (17676, 8757838336, 1616608),
  (26754, 8757838336, 1091461)]
  have W21_ok : ∀ x ∈ W21, validWitness x := by decide +kernel
  let W22 : List (Witness) := [
  (2992, 33688088, 1356054),
  (47872, 33688088, 47278),
  (16616, 8757838336, 1644888),
  (14864, 8757838336, 1656424),
  (11778, 8757838336, 955654),
  (17764, 33688088, 43750),
  (46848, 33688088, 820526),
  (14354, 8757838336, 1254925),
  (33356, 8757838336, 695576),
  (1550, 8757838336, 1245909),
  (23052, 33688088, 1443414),
  (10254, 8757838336, 1074773),
  (34608, 33688088, 47894),
  (12313, 8757838336, 1709589),
  (8837, 8757838336, 394485),
  (4932, 8757838336, 1401568),
  (5016, 33688088, 1316630),
  (19212, 33688088, 1327830),
  (17080, 33688088, 1409702),
  (1618, 8757838336, 839846),
  (16486, 8757838336, 1118621),
  (4259, 8757838336, 1410164),
  (1585, 8757838336, 381094),
  (3528, 33688088, 427798),
  (9560, 33688088, 954534),
  (32952, 8757838336, 469336),
  (12704, 8757838336, 1709736),
  (13892, 33688088, 840966),
  (10386, 8757838336, 1058701),
  (34200, 33688088, 176918),
  (17052, 33688088, 1380582),
  (13318, 8757838336, 820526),
  (18612, 33688088, 1324134),
  (34376, 8757838336, 846496),
  (20764, 33688088, 1389094),
  (16470, 8757838336, 1089949),
  (26728, 33688088, 42854),
  (24964, 8757838336, 1353968),
  (2984, 33688088, 1345302),
  (46096, 8757838336, 837032)]
  have W22_ok : ∀ x ∈ W22, validWitness x := by decide +kernel
  let W23 : List (Witness) := [
  (5148, 8757838336, 1369368),
  (19040, 8757838336, 1418144),
  (2154, 8757838336, 1250333),
  (618, 8757838336, 1117277),
  (4532, 33688088, 1344742),
  (11588, 33688088, 955654),
  (21776, 8757838336, 1389360),
  (4210, 8757838336, 1139229),
  (39952, 8757838336, 1095024),
  (12481, 8757838336, 657293),
  (70736, 8757838336, 873376),
  (14656, 8757838336, 1255016),
  (12337, 8757838336, 381990),
  (1378, 8757838336, 954534),
  (29188, 8757838336, 386344),
  (10000, 8757838336, 738024),
  (5208, 8757838336, 1107288),
  (5272, 8757838336, 480928),
  (1674, 8757838336, 1246413),
  (1099, 8757838336, 951188),
  (37252, 8757838336, 436464),
  (36892, 8757838336, 436632),
  (2821, 8757838336, 140021),
  (10572, 33688088, 173670),
  (5890, 8757838336, 1139397),
  (5172, 8757838336, 1401624),
  (33228, 33688088, 434406)]
  have W23_ok : ∀ x ∈ W23, validWitness x := by decide +kernel
  let Wall := W0 ++ W1 ++ W2 ++ W3 ++ W4 ++ W5 ++ W6 ++ W7 ++ W8 ++ W9 ++ W10 ++ W11 ++ W12 ++ W13 ++ W14 ++ W15 ++ W16 ++ W17 ++ W18 ++ W19 ++ W20 ++ W21 ++ W22 ++ W23
  have Wall_ok : ∀ x ∈ Wall, validWitness x := by
    simp only [Wall, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨W0_ok, W1_ok⟩, W2_ok⟩, W3_ok⟩, W4_ok⟩, W5_ok⟩, W6_ok⟩, W7_ok⟩, W8_ok⟩, W9_ok⟩, W10_ok⟩, W11_ok⟩, W12_ok⟩, W13_ok⟩, W14_ok⟩, W15_ok⟩, W16_ok⟩, W17_ok⟩, W18_ok⟩, W19_ok⟩, W20_ok⟩, W21_ok⟩, W22_ok⟩, W23_ok⟩
  let L0 : List (Nat) := [
  2463,
  2494,
  2525,
  2556,
  2974,
  3036,
  3485,
  3516,
  3996,
  4783,
  4845,
  5805,
  6558,
  6620,
  7580,
  9423,
  9454,
  9934,
  10653,
  10684,
  11164,
  12973,
  13518,
  14748,
  17207,
  17269,
  18229,
  18846,
  18908,
  19868,
  22587,
  22649,
  23427,
  23489,
  23609,
  24449,
  25397,
  25806,
  27036,
  30777]
  have L0_ok : ∀ x ∈ L0, validLarge x := by decide +kernel
  let L1 : List (Nat) := [
  31617,
  34135,
  34166,
  34646,
  35229,
  35260,
  35740,
  37549,
  38230,
  39324,
  43099,
  43130,
  43610,
  44419,
  44450,
  44930,
  47194,
  48514,
  49973,
  50518,
  51612,
  55353,
  56193,
  59482,
  60802,
  63072,
  67175,
  67997,
  67998,
  68028,
  68060,
  68508,
  69020,
  70317,
  72092,
  74958,
  76188,
  77931,
  79491,
  82741]
  have L1_ok : ∀ x ∈ L1, validLarge x := by decide +kernel
  let L2 : List (Nat) := [
  84380,
  88121,
  88961,
  99670,
  100764,
  108634,
  109954,
  114803,
  116483,
  129027,
  447,
  509,
  479,
  510,
  751,
  887,
  957,
  990,
  1017,
  1018,
  2040,
  1502,
  2239,
  2301,
  2959,
  3021,
  3261,
  3981,
  2271,
  2302,
  2782,
  3471,
  3502,
  3982,
  4335,
  5775,
  5868,
  6267,
  6333,
  6366]
  have L2_ok : ∀ x ∈ L2, validLarge x := by decide +kernel
  let L3 : List (Nat) := [
  6389,
  6390,
  6644,
  7053,
  7566,
  7949,
  7950,
  7964,
  8048,
  8067,
  2367,
  2429,
  2967,
  3029,
  3389,
  3989,
  4671,
  4733,
  5031,
  5093,
  5693,
  6053,
  6555,
  6617,
  6827,
  6889,
  6963,
  7025,
  7577,
  7849,
  7985,
  10462,
  10557,
  11157,
  11662,
  12861,
  13221,
  14192,
  14745,
  15017]
  have L3_ok : ∀ x ∈ L3, validLarge x := by decide +kernel
  let L4 : List (Nat) := [
  15153,
  15984,
  16224,
  2399,
  2430,
  2910,
  3479,
  3510,
  3990,
  6494,
  7574,
  9311,
  9342,
  9671,
  9702,
  9822,
  10182,
  10651,
  10682,
  11162,
  11467,
  11498,
  11603,
  11634,
  11978,
  12114,
  13406,
  13766,
  14746,
  15562,
  15698,
  16759,
  18199,
  18292,
  18555,
  18749,
  18782,
  18797,
  18798,
  18924]
  have L4_ok : ∀ x ∈ L4, validLarge x := by decide +kernel
  let L5 : List (Nat) := [
  19349,
  19862,
  20117,
  20118,
  20124,
  20200,
  20355,
  21053,
  21413,
  22248,
  22937,
  23209,
  23345,
  24168,
  24288,
  25694,
  26054,
  26344,
  27034,
  27850,
  27986,
  28264,
  28384,
  29081,
  29082,
  29084,
  29156,
  29412,
  29540,
  29664,
  29924,
  30052,
  30176,
  30236,
  30252,
  30260,
  30264,
  30284,
  30292,
  30296]
  have L5_ok : ∀ x ∈ L5, validLarge x := by decide +kernel
  let L6 : List (Nat) := [
  30747,
  30840,
  31107,
  32640,
  4719,
  5799,
  9327,
  9927,
  12971,
  13515,
  13923,
  17015,
  18215,
  20603,
  21054,
  21085,
  21086,
  21102,
  21110,
  21114,
  21166,
  21302,
  21414,
  21925,
  21926,
  21976,
  22118,
  22182,
  22310,
  22403,
  22434,
  23098,
  23210,
  23346,
  23458,
  27305,
  27306,
  27348,
  27948,
  27985]
  have L6_ok : ∀ x ∈ L6, validLarge x := by decide +kernel
  let L7 : List (Nat) := [
  29290,
  29354,
  30306,
  30370,
  30763,
  31274,
  31363,
  31394,
  33911,
  34631,
  35166,
  36246,
  39729,
  39730,
  39756,
  40116,
  40137,
  40138,
  41083,
  41912,
  41925,
  41926,
  42045,
  42046,
  42077,
  42078,
  42093,
  42101,
  42105,
  42189,
  42325,
  42437,
  42438,
  42597,
  42693,
  42821,
  42883,
  42945,
  43418,
  44121]
  have L7_ok : ∀ x ∈ L7, validLarge x := by decide +kernel
  let L8 : List (Nat) := [
  44233,
  44234,
  44369,
  44370,
  44481,
  46185,
  46281,
  46689,
  46785,
  47179,
  48201,
  48259,
  48321,
  49971,
  50515,
  50787,
  53874,
  54066,
  54882,
  55074,
  55347,
  55858,
  56067,
  56098,
  58481,
  58705,
  58977,
  59201,
  59475,
  60497,
  60675,
  60737,
  61539,
  62050,
  62561,
  62979,
  63010,
  63041,
  64034,
  64577]
  have L8_ok : ∀ x ∈ L8, validLarge x := by decide +kernel
  let L9 : List (Nat) := [
  1771,
  4583,
  5663,
  5756,
  6116,
  7912,
  2795,
  3307,
  3755,
  3787,
  3828,
  3948,
  8679,
  9759,
  9852,
  10212,
  12144,
  12711,
  12743,
  12792,
  12831,
  12924,
  13343,
  13436,
  14232,
  14244,
  14276,
  14580,
  14700,
  15080,
  15216,
  15592,
  15728,
  16020,
  16040,
  16072,
  16140,
  16176,
  16208,
  1499]
  have L9_ok : ∀ x ∈ L9, validLarge x := by decide +kernel
  let L10 : List (Nat) := [
  2895,
  3255,
  955,
  2775,
  3375,
  3545,
  4571,
  4574,
  5050,
  5082,
  5339,
  5342,
  5467,
  5470,
  5531,
  5534,
  5562,
  5579,
  5582,
  5587,
  5590,
  5610,
  5618,
  5850,
  5978,
  6002,
  6838,
  6870,
  6958,
  6990,
  7350,
  7385,
  7470,
  7513,
  7625,
  7633,
  8919,
  8926,
  9146,
  9173]
  have L10_ok : ∀ x ∈ L10, validLarge x := by decide +kernel
  let L11 : List (Nat) := [
  9519,
  9533,
  9646,
  9689,
  10455,
  10543,
  10670,
  10709,
  10839,
  10846,
  10903,
  10910,
  10934,
  10951,
  10958,
  10963,
  10970,
  10982,
  10994,
  11054,
  11093,
  11205,
  11217,
  11311,
  11325,
  11438,
  11477,
  11535,
  11549,
  11559,
  11563,
  11573,
  11577,
  11597,
  11621,
  11625,
  11686,
  11690,
  11822,
  11861]
  have L11_ok : ∀ x ∈ L11, validLarge x := by decide +kernel
  let L12 : List (Nat) := [
  11985,
  12074,
  13014,
  13614,
  13657,
  13777,
  14934,
  14962,
  15654,
  16162,
  3002,
  3817,
  4943,
  4958,
  5069,
  5303,
  5309,
  5558,
  5593,
  6327,
  6479,
  6582,
  6605,
  6735,
  6750,
  6861,
  6927,
  6942,
  6983,
  6987,
  6998,
  7002,
  7014,
  7018,
  7109,
  7113,
  7223,
  7229,
  7319,
  7325]
  have L12_ok : ∀ x ∈ L12, validLarge x := by decide +kernel
  let L13 : List (Nat) := [
  7335,
  7341,
  7347,
  7353,
  7381,
  7397,
  7409,
  7478,
  7501,
  7590,
  7602,
  7734,
  7757,
  7858,
  7920,
  8009,
  8040,
  8635,
  8637,
  8891,
  8893,
  9019,
  9021,
  9115,
  9117,
  9131,
  9133,
  9139,
  9141,
  9177,
  9193,
  9201,
  9657,
  9913,
  9961,
  10041,
  10097,
  10938,
  10965,
  11066]
  have L13_ok : ∀ x ∈ L13, validLarge x := by decide +kernel
  let L14 : List (Nat) := [
  11085,
  11178,
  11186,
  11445,
  11565,
  12773,
  13114,
  13133,
  13234,
  13284,
  13296,
  13493,
  13541,
  13853,
  13884,
  13901,
  14136,
  15173,
  15204,
  15413,
  15473,
  15924,
  16193,
  19178,
  19689,
  20138,
  20169,
  20966,
  21326,
  21350,
  21686,
  21721,
  21961,
  21988,
  21992,
  22046,
  22070,
  22108,
  22232,
  23118]
  have L14_ok : ∀ x ∈ L14, validLarge x := by decide +kernel
  let L15 : List (Nat) := [
  23146,
  23718,
  23780,
  23784,
  24140,
  24226,
  24264,
  25061,
  25274,
  25301,
  25514,
  25572,
  25576,
  25901,
  25957,
  26141,
  26172,
  26197,
  26296,
  27333,
  27364,
  27368,
  27693,
  27753,
  28204,
  28328,
  28353,
  29094,
  29125,
  29214,
  29242,
  29276,
  29396,
  29516,
  29602,
  29636,
  29725,
  29756,
  29785,
  29876]
  have L15_ok : ∀ x ∈ L15, validLarge x := by decide +kernel
  let L16 : List (Nat) := [
  29996,
  30116,
  30145,
  951,
  6331,
  7051,
  2767,
  2903,
  3247,
  3383,
  4559,
  5098,
  5279,
  5372,
  5818,
  6092,
  6491,
  6886,
  7532,
  7571,
  7664,
  7726,
  7892,
  8024,
  8623,
  8863,
  8956,
  9705,
  9945,
  10156,
  10555,
  11116,
  11155,
  11248,
  11493,
  11853,
  11956,
  12088,
  12982,
  13102]
  have L16_ok : ∀ x ∈ L16, validLarge x := by decide +kernel
  let L17 : List (Nat) := [
  13272,
  13525,
  13645,
  13752,
  15052,
  15188,
  15532,
  15668,
  987,
  1467,
  2519,
  3359,
  2487,
  2847]
  have L17_ok : ∀ x ∈ L17, validLarge x := by decide +kernel
  let Lall := L0 ++ L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7 ++ L8 ++ L9 ++ L10 ++ L11 ++ L12 ++ L13 ++ L14 ++ L15 ++ L16 ++ L17
  have Lall_ok : ∀ x ∈ Lall, validLarge x := by
    simp only [Lall, List.forall_mem_append]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨L0_ok, L1_ok⟩, L2_ok⟩, L3_ok⟩, L4_ok⟩, L5_ok⟩, L6_ok⟩, L7_ok⟩, L8_ok⟩, L9_ok⟩, L10_ok⟩, L11_ok⟩, L12_ok⟩, L13_ok⟩, L14_ok⟩, L15_ok⟩, L16_ok⟩, L17_ok⟩
  let C0 : List (Nat × Nat) := [
  (63075, 31),
  (86561, 32),
  (107586, 63)]
  have C0_ok : ∀ x ∈ C0, validCut x := by decide +kernel
  let Call := C0
  have Call_ok : ∀ x ∈ Call, validCut x := by
    simp only [Call]
    exact C0_ok
  have allCubes : union (positive 17) Lall ||| union (fun w => negative 17 w.1) Call ||| union (fun w => negative 17 w.1) Wall = ones (2^17) := by decide +kernel
  exact rowSeven_of_data Wall Lall Call Wall_ok Lall_ok Call_ok allCubes G connected size

end SparseBounds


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

namespace SparseBounds
open SimpleGraph Finset SparsePeel

lemma use_pattern {n N m : ℕ} (G : SimpleGraph (Fin n)) (C : SimpleGraph (Fin N))
    (e : Fin n ↪ Fin n)
    (he : ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val*n+(max (e i) (e j)).val) = false)
    (h : Found n m C) : G ⊑ Cᶜ := by
  obtain ⟨f,hf⟩ := h
  refine ⟨⟨⟨fun i => f (e i),?_⟩,f.injective.comp e.injective⟩⟩
  intro i j hij
  refine ⟨(f.injective.comp e.injective).ne hij.ne, ?_⟩
  have h0 := he i j hij
  rcases lt_or_gt_of_ne (e.injective.ne hij.ne) with hlt | hgt
  · rw [min_eq_left hlt.le,max_eq_right hlt.le] at h0
    exact hf _ _ hlt h0
  · rw [min_eq_right hgt.le,max_eq_left hgt.le] at h0
    exact fun ha => hf _ _ hgt h0 ha.symm

lemma enlarge {n q : ℕ} (G : SimpleGraph (Fin n)) (lo : G.edgeSet.ncard≤q) (hi : q≤n.choose 2) :
    ∃ D : SimpleGraph (Fin n), G≤D ∧ D.edgeSet.ncard=q := by
  classical
  obtain ⟨W,hG,hT,hq⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G≤⊤ from le_top))
    ((Set.ncard_eq_toFinset_card' _ : G.edgeSet.ncard=G.edgeFinset.card) ▸ lo)
    (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; exact hi)
  let D := fromEdgeSet (W : Set (Sym2 (Fin n)))
  have eD : D.edgeSet = (W : Set (Sym2 (Fin n))) := by
    rw [show D.edgeSet=_ from edgeSet_fromEdgeSet (W : Set (Sym2 (Fin n)))]
    ext e
    refine ⟨And.left,fun he => ⟨he,?_⟩⟩
    exact (⊤ : SimpleGraph (Fin n)).not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hT he))
  refine ⟨D,edgeSet_subset_edgeSet.mp ?_,by simpa [eD] using hq⟩
  rw [eD]
  exact fun e he => hG (SimpleGraph.mem_edgeFinset.mpr he)
theorem value7 (ha : ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 → Found 7 8757838336 C)
    (hb : ∀ C : SimpleGraph (Fin 13), C.CliqueFree 3 → Found 7 33688088 C) :
    Erdos1182.F 7 = 11 := by
  classical
  refine le_antisymm upper7 (Erdos1182.le_F (by decide) ?_)
  intro G gc ge
  obtain ⟨D,sub,eq⟩ := enlarge G ge (by decide)
  obtain ⟨m,hm,e,he⟩ := certifiedSeven D (gc.mono sub) eq
  have hm' : m = 8757838336 ∨ m = 33688088 := by simpa using hm
  apply sufficient (by decide) G gc
  intro C ht
  apply use_pattern G C e (fun i j hij => he i j (sub hij))
  rcases hm' with rfl | rfl
  · exact ha C ht
  · exact hb C ht

end SparseBounds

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

namespace Case7_1
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,20),(0,24),(4,12),(4,20),(4,24),(8,16),(8,20),(8,24),(12,20),(12,24),(16,20),(16,24),(20,24)]
theorem geq : GE = gEdges 7 33688088 := by decide +kernel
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
noncomputable def L9_1 : List Nat := [0x700190019001900e600e60118011801e0,0x3000300190019006600660019019801e4,0x7000700190019006600660198019801e0,0x8c010300190019006601620111009800e4,0x2a000700190111006601440098019000e0]
noncomputable def L9 : List Nat := L9_0 ++ L9_1
noncomputable def L10_0 : List Nat := [0x199026602660199019902660266019901990266]
noncomputable def L10_1 : List Nat := [0x66006600660399039900660066039903990066,0x3006600660199019900660066019903980264,0xb006600660199019900660264019903900264,0x7006600660199019900660066039803980260,0x3000300660099009900660066009903980364,0x7000700660099009900660066039803980360]
noncomputable def L10_2 : List Nat := [0x10c020300660099009900660262029101980164,0x12c020300660099029100660242029101980164,0xf000f00660099009900660360039003900360,0x2a000700660099029100660244019803900160,0xb0008c030300190209024601620111009800e4,0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0 ++ L10_1 ++ L10_2
noncomputable def L11_0 : List Nat := [0x1990199066606660199019906660666019901990666,0x30199026602660199019902660266019905980664,0xb0199026602660199019902660664019905900664,0xf0199026602660199019902660660059005900660,0x130010c060300660099048904460262029101980164,0x134011c060300660099048906420262068101980164,0x34002a000700660099068104420244058803900160]
noncomputable def L11 : List Nat := L11_0
noncomputable def L12_0 : List Nat := [0x66609990999066606660999099906660666099909990666,0x6c00930090c060308260819048904460262029101980164]
noncomputable def L12 : List Nat := L12_0
noncomputable def L13 : List Nat := []
theorem g13 : AllGood 7 33688088 13 13 L13 := allGood_nil _ _ _ _
noncomputable def B12_0 : List Nat := [0x279e7470cb38409e7480cb37427780cb344780cb43406a1b9525a86e495591ca2641686e499691ca254691ca5240691ba525a46e8955a1c92641646e8996a1c92546a1c95241586e8a59a1c62549a1c65249ac162540ae76e6b0589502b9db9ac1625402b9db9ac1625403b4c80742b9db9ac1625404b3c80744b0c83742b9db9ac1625407b3c80447b0c83447b0c84342b9db9ac1625408b3c70448b0c73448b0c74348bc073440,0xec12a095b1298462cc9d519ac0716405b4182352d420c93b0c428416d0608d34c0b78412d420c925c1b6845bc1428416d0608d8b2c53448bc342548bc253440]
def c12_0 : Holds (lvl 7 12 0 GE L13 L12_0 B12_0 = true) := ⟨by decide +kernel⟩
theorem g12_0 : AllGood 7 33688088 13 12 L12_0 :=
  lvl_sound (by norm_num) geq g13 L12_0 B12_0 c12_0.out
theorem g12 : AllGood 7 33688088 13 12 L12 := g12_0
noncomputable def B11_0 : List Nat := [0x573b73562c4a815cedcd58b12a015cedcd58b12a0573b73562c4a8015cedcd58b12a0573b73562c4a80573b73562c4a80dae5ab0dd14a02e5ac8dd13205b48dd12a348dd29202e5ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a0015cedcd58b12a0573b73562c4a80573b73562c4a809a65ab0dd14a0265ac8dd13205b48dd12a348dd2920265ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a00573b73562c4a8079e5ab0dd14a01e5ac8dd13205b48dd12a348dd29201e5ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a001861ab0dd14a0061ac8dd13201b48dd12a348dd2920061ad0dc93201b50dc92a350dca9201cd0db12a4d0db2924d58b12a04d40b12b3430ca4cd0c312aac3745280d4312a4b50c492ab23744c82d0c4932d23744a8d2374a480d2314a4b48c512ab43724c82c8c5132d43724a8d4372a482b0c514b3436c4a93436ca493562c4a80015cedcd58b12a0573b73562c4a80573b73562c4a809a65ab0dd14a0265ac8dd13205b48dd12a348dd2920265ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a00573b73562c4a8079e5ab0dd14a01e5ac8dd13205b48dd12a348dd29201e5ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a001861ab0dd14a0061ac8dd13201b48dd12a348dd2920061ad0dc93201b50dc92a350dca9201cd0db12a4d0db2924d58b12a04d38b12b342eca4cd0bb12aac3745280d42f2a4b50bc92ab23744c82d0bc932d23744a8d2374a480d22f4a4b48bd12ab43724c82c8bd132d43724a8d4372a482b0bd14b3436c4a93436ca493562c4a800573b73562c4a8079e5ab0dd14a01e5ac8dd13205b48dd12a348dd29201e5ad0dc93205b50dc92a350dca9205cd0db12a4d0db2924d58b12a001861ab0dd14a0061ac8dd13201b48dd12a348dd2920061ad0dc93201b50dc92a350dca9201cd0db12a4d0db2924d58b12a04d20b12b3428ca4cd0a312aac3745280d4292a4b50a492ab23744c82d0a4932d23744a8d2374a480d2294a4b48a512ab43724c82c8a5132d43724a8d4372a482b0a514b3436c4a93436ca493562c4a8001861ab0dd14a0061ac8dd13201b48dd12a348dd2920061ad0dc93201b50dc92a350dca9201cd0db12a4d0db2924d58b12a04d18b12b3426ca4cd09b12aac3745280d4272a4b509c92ab23744c82d09c932d23744a8d2374a480d2274a4b489d12ab43724c82c89d132d43724a8d4372a482b09d14b3436c4a93436ca493562c4a804d00b12b3420ca4cd08312aac3745280d4212a4b508492ab23744c82d084932d23744a8d2374a480d2214a4b488512ab43724c82c885132d43724a8d4372a482b08514b3436c4a93436ca493562c4a817530eca86420800,0x1e2428d14890a374e24291d470b83a404790a384de42921480b73a40d2429e1780b43a478b043a40ac38df783ba0440237d378b043a40295ba164237d378b043a40592ba164591b62a4237d378b043a40692ba154691b52a469b152a40,0x1e2428d14890a376747ab803447ab830404790a386748ab703448ab73042778ab403478ab4304ade282cd11e28d02d1e2810ed008df4cf78a043b402b29b1a564295ba1642b59b1a264592ba164591b62a42b69b1a254692ba154691b52a469b152a40,0x1e2428d14890a374f47ab830447b0a38404790a384f48ab730448b0a3740f78ab430478b0a34478b043a5e2810ed1e282cd1005681a29559c68a55641a294f78a043b4015a068a55671a295e2c28d102b592ba16459ab621459b1a2642b692ba15469ab521469b1a25469b152a5a6854ad1a686c9500,0x3edce38c85d2b2008e0730a9b8254123404ed2ab4490da000e71492d60f674928039c524a0e972748039c524a0e7749288f72610a3c4985a00f2094acb48ad23ad42526ebd01c932f4c7202b53948837530eca8642180011c0e61556b981241584a611251364849aea05515ae6049037ba804447b980340,0x2698601d5d348b753241756b9812426919c4148b5723405df190ba56426805d9556b892140284e61d0a317696685d8155682b194007b493a403db0a1b937406415da916b2a594268d9c4137b8a4041e98e4059a0b71649ab760149ab671040,0x1e9824e17835a495e40a9217a01938434c4d6d0609904cad065591ac8656103c6cca9591ac4a9611ac568a50000c34c172c74cf5b13642400174de0ee92509a057686698211d783ba494013790ba4849a62807629964dd9a608475e42e9210079b480a40f7a0b93849a618076259691d9a608375e82e4e1007ab380947ab093840]
def c11_0 : Holds (lvl 7 11 1 GE L12 L11_0 B11_0 = true) := ⟨by decide +kernel⟩
theorem g11_0 : AllGood 7 33688088 13 11 L11_0 :=
  lvl_sound (by norm_num) geq g12 L11_0 B11_0 c11_0.out
theorem g11 : AllGood 7 33688088 13 11 L11 := g11_0
noncomputable def B10_0 : List Nat := [0x5cb1d33c3a01237568497000163a67874024e72d08ae00072cb0e804a1d94d25c0038e1d00923cb41ab809e79e840d5a1e49140004f3a658f420e4c712a8e00b1e881184e255dc03d00b43929a4b8a0194726835750842b1bc922800273cb1e841c990e561c0163d10230b9cac3807a025876134971404c8f2306aea107598362450001861d08393244a9b800c3a2046178953700742092cf04a6e2881159e244dd426eb308c40a008e38e8064e095d1940471d00cb992c232823a0197825346514632f0a480caa0153869472300004f3a658f43004c6f2a8e00b1e8a0184d255dc03d031438a9a4b8a0914726835750b82b1c4922800273cb1e8600990e55dc0163d14030b9caa3807a05278613497141248ec306aea170568392450001861d0c01323ca9b800c3a280617495370074280d2f04a6e28a0159d244dd42e6ad09240a007df7e8184e095d25403efd030b992c24a81fa06178253495146c2f0a4812aa05137694823000139e58f430e4c072a8e00b1e8a11840e55dc03d02b3c109a4b8a0964721835750bc2b01c9228000c30e861c981254dc0061d1423083ca9b803a1476908253714508ac0f226ea1785634920500269a740d2702ae84a0134e81a5cc56109409d034bc0a9a128a36978124055502b1b8ca411800030c3a18726409537001874508c2e12a6e00e851da60094dc51422b38489ba851da60d48140079e7d0349c10ba2a803cfa0697321845501f40d2f04268aa28da5e145009540d28ea2704600030c3a069382574150018740d2e64b082a00e81a5e094d05451b4bc29200aa84d1a5e0940c0020ac6852f14200237d33c31056342978a10011be99e1882b1a14bc50800237d33c31056342978a100099e1d38901b4c22b803c3a604213895770074c0842e72b0e2981085e254dd4e3206a508ca003c3a680213495770074d0042e72a8e29a0085d254dd4ec206a5092a003a6842103957714d08420f2a6ea769031284550534210b84a9ba9da40d46109453b481a9420a84158d0a5e28400046fa678620ac6852f142000b2c3a71208653497005874e2a104c692e00e9c542188d25c530214bc0a9ba9c642148d194005874ea2104c692e00e9d442188d25c532014bc0a9ba9d842148d2540074eac1024692e2991ca42054dd4ed2102468aa0a6472980153753b484289a128a76908523415082b1a14bc50800071c3a4120769835700387484c0e3306ae00e90641d8a0d5c5282133c489ba9064e149c1940038749240e2d06ae00e92441d8a0d5c52c0133a489ba9184e149c254007492c0e2506ae29610981e44dd48d27024e0aa0a5842670913752349c28b8128a46938527015082b1a14bc508006db6e940c5a1249d4036dd2838c9a314281ba5041983627514a0e3308c46aa504197862330036dd2a00c9bb14281ba5401683927514a80330ec46aa5401678923300dd2a38c81b1428a54719386205522b038c9c1182951c660d881546d20ea29046294d065e0980c20ac6852f14200008df4cf0c4158d0a5e28400165874e2500ca692e00b0e9c560098d25c01d38ac0311a4b8a60492781537538cc0129a32800b0e9d4a0058d25c01d3a940309a4b8a6409178253753b0c0129a4a800e9d5a0084d25c5323c884129ba9da60054d09414c8f23004a6ea7698021345514ed3004a682a1056342978a10000e3874824e12d06ae0070e9065c09a0d5c01d2133848c1ab8a50462789137520cb9a9403280070e9245c09a0d5c01d2493830c1ab8a580627491375230b9a9404a800e9259c0860d5c52c23103c89ba91a5cc4a015414b08c4e1226ea46973518025148d2e6a5002a1056342978a1000baebd281b0c2493a805d7a5076134928502f4a092306c4ea2941d861248d54a0842f0d266005d7a5406137928502f4a80c30724ea29501861e48d54a8042f12c66017a5476103928514a8ec271240aa45630197823052a3b0c1c902a8da50145e08c529a30bc148184158d0a5e2840000e3874e2508d206ae0070e9c5a10a40d5c01d38b424901ab8a60495782137520cbc29183280070e9d8a10640d5c01d3b1424881ab8a640597821375230bc29184a800e9259e0840d5c5323ac84109ba91a5e048c1541530eca86420ea46978513025148d2f0a4602a1056342978a10005965d281b4c2093a802cba507693412850174a0ed306248a2941da61048d54a0852f02c66002cba540693712850174a80d30624ea29501a61c48d54a804cf0326600ba5476903128514a8ed210246aa54726081933052a3b4c0091aa89e1590064cc529a34bc090184158d0a5e28400038e3d2819343c8a2801c7a5082637914500f4a0e5306c28a294dca61184154a0852f0c266001c7a5702638914500f4ae04d07228a295cc9a1244154a804cf12266007a5782603914514af04c69220aa54726089133054c3b2a19082a89e1590244cc54c3b2a1908184158d0a5e2840054c3b2a19080800]
def c10_0 : Holds (lvl 7 10 3 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 7 33688088 13 10 L10_0 :=
  lvl_sound (by norm_num) geq g11 L10_0 B10_0 c10_0.out
noncomputable def B10_1 : List Nat := [0x13c6fc4d039a204f1bf1340e68804f1bf1340e68811be9bc054a1a03e9bc85421a09c4853a1a44d039a2004f1bf1340e68811be9bc054a1a03e9bc85421a09c4853a1a44d039a2011be9bc054a1a03e9bc85421a09c4853a1a44d039a2044b039a3120ce86c48339a28e1527080f20d086bc8341a2901526e8248341baf0152688f01528680f00d286bc0349a2921506e8240349baf2150688f2150868238349c31214e6891214e8691340e688004f1bf1340e68811be9bc054a1a03e9bc85421a09c4853a1a44d039a2011be9bc054a1a03e9bc85421a09c4853a1a44d039a2044a839a3120ae86c482b9a28e1527080f20b086bc82c1a2901526e82482c1baf0152688f01528680f00b286bc02c9a2921506e82402c9baf2150688f21508682382c9c31214e6891214e8691340e688011be9bc054a1a03e9bc85421a09c4853a1a44d039a20449039a31204e86c48139a28e1527080f205086bc8141a2901526e8248141baf0152688f01528680f005286bc0149a2921506e8240149baf2150688f2150868238149c31214e6891214e8691340e6880448839a31202e86c480b9a28e1527080f203086bc80c1a2901526e82480c1baf0152688f01528680f003286bc00c9a2921506e82400c9baf2150688f21508682380c9c31214e6891214e8691340e688004ac6832f14200,0x4e1c6fbc1d4822011be9bc5021ca006186f14087280fa68e75210826907520e8f0752088011be9bc5021ca006186f14087280fa68e75210826907520e8f075208804f3cef141268813cf3bc5049a203c3049a290c126ea39d484208ec1270a41d483a3c1d48220011be9bc5021ca006186f14087280fa68e75210826907520e8f075208804f3cef141268813cf3bc5049a203c2849a290a126ea39d484208ea1270a41d483a3c1d4822004f3cef141268813cf3bc5049a203c1049a2904126ea39d484208e41270a41d483a3c1d4822013cf3bc5021ca04f3a3d049c213a45049ba3c5049a20012b1a0cbc50829a5e1490c54151a34bc2881800,0x237d33de2410e9009e37de2824d10033cf789a403400c3789a43041f0314a8740314a784009e37de2824d10033cf789a403400c3789a43041f0314a8740314a7840071c73de2410e9001c747a093840748a0937478a0934400cf3de0ea4110030de02a4d10786093440c52a1d00c529e101e1824d1486093751e824e104760938522824dd1e2824d10009e37de2824d10033cf789a403400c3789a43041f0314a8740314a7840071c73de2410e9001c747a093840748a0937478a0934400cf3de0ea4110030de02a4d10785093440c52a1d00c529e101e1424d1485093751e824e104750938522824dd1e2824d100071c73de2410e9001c747a093840748a0937478a0934400cf3de0ea4110030de02a4d10782093440c52a1d00c529e101e0824d1482093751e824e104720938522824dd1e2824d1001c71d1e6a0c10071d2269cc101de2690c127789043a401e24104d489071351e824e104790813522824dd1e2824d10270a6978524315014d2f0a2864a1a845670923701523b4c1a882800,0x6186f140872811be9bc5021ca011be9bc5021ca0061868e75210806907520e8f0752088013c6fbc5049a2046fa6f14087280fa68f41270826914126e8f1412688046fa6f14087280fa68f41270826914126e8f141268801861a3d049c201a45049ba3c5049a203c3049a290c126ea39d484208ec1270a41d483a3c1d48220013c6fbc5049a2046fa6f14087280fa68f41270826914126e8f1412688046fa6f14087280fa68f41270826914126e8f141268801861a3d049c201a45049ba3c5049a203c2849a290a126ea39d484208ea1270a41d483a3c1d4822004efa68f41270826914126e8f141268805965a38541ca0165a40539ca05bc0521ca3c5021ca03c194822906520ea3d049c208e65210a45049ba3c5049a20038e3a38541ca00e3a40539ca03bc0521ca3c5021ca03c18c822906320ea3d049c208e63210a45049ba3c5049a20012b1a0cbc50905a40d4a1e942534bc12980a800,0x1b5cb8e7008e39c239c9d1e024e90047819034de06411348a90740d20641d378a9044478a90340568091249a02455258a916409602459268a9154568a912422509d59894276555a2a44908935764624d9d51568a91240de2a41111e2a40d00,0x7df7df4e258e9d1000f4cde2a41103d1e2a40d27478093a44708a9340037d3478a903400c36e254e91d02254d91d893576451e2a40d000c35e258e91d02258d51d893675451e2a40d015a2a449568291a40037d3478a903400c36e254e91d02254d91d893576451e2a40d000c35e258e91d02258d51d893675451e2a40d015a2a485568192a400c30c3478093a402254d91d893576451e2a40d0030c3470a983400c347a0938422529d598953a47408953647624d5d91478a90340030c3470a983400c347a0938422529d958963a47408963547624d9d51478a903400256341978a12b48c1522b40c952209301acc3d3800]
def c10_1 : Holds (lvl 7 10 3 GE L11 L10_1 B10_1 = true) := ⟨by decide +kernel⟩
theorem g10_1 : AllGood 7 33688088 13 10 L10_1 :=
  lvl_sound (by norm_num) geq g11 L10_1 B10_1 c10_1.out
noncomputable def B10_2 : List Nat := [0x1584a61d7cb0cb6e450c941e1aac000e38ed98a4a903c35580233db6e6288dd841164001b6d902cba0b41d58047039865c144925a0ead35046eca80320001f2c32d79143520786ab00038e3ae62924a0f0d56008cf5d798a2736104590006bae40b28e2d0756011c0e6157051429683ab4d4139b2a00c8000b56a89214568a21955a62885056a921855a2684915a24869009db5d5aa24850073cf2d5a24869001c756a892140f4dc164905a0eac09b82ca10b41d589a576014000c30c7568921a40030d5aa604900d32051749683ab02640a28f2d07562295d8c9002c78e35619a82400b2d586a60904d398a637210459027314ce64208b22295d8c9001c756a29814134cc5014a5e1aac0998a012cbc35585682a194056129846450094de1aad350c6e4a80320a9876543210b54c3b2a1908489a5760140023470a983447a89304478a30951e628c1047a930851e2680d11e24c2900,0x172df253a816402d75d73ce0969d1000b2cb2ce11e895001c94c61a90944ea19008db5cb253186a40073cf2c944ea19003cb251a63840e289d51384275a402347a98034478a30951e24c290047039865b0c3253a816401c73ce09d52900f3cd0655828a1e407084eac9a0ca905343c8945aa0d0001d71c7382a54740071c73847a2540253a861494c61a900dc815210d748967a51032902c23391ae0a2852d07560032d2259c1468ca40508cea68ca3a901c35580944ea19004c30c94ea0590074cb253186a400c348957a610329006912ae0c346520944ea19001c73ce109d690071c72531a86401ce289d51072561a384384275a400f3cd0415a68a1e40704ea8c9a08294d343c8945aa0d00944d9217059421683ab03280a4e70d561a0295640047a893040,0x172c71c49814e9002c71c49418e900b1cf125063a4003c32c0d05ca9003478a9034478a93047034271a4034172a4007db3cb1c49814e900173cb1c49418e90056a182955a460a90133cb1c49814e9003cb1c49418e9015a860a5569182a4047a083951e420e9007db3cb1c49814e900173cb1c49418e90056a192855a064a90133cb1c49814e9003cb1c49418e9015a864a1568192a4047a093851e024e9013895a6474894a7564894a76547568291a4568192a4895764a4089a576462515da903478390a4478093a4894675a4894576a400,0x3c21cab2f28104c8e38e786861424f2ad1a00030c39043257816ab00186408f2a702d56047609384095a1064dea4000fae596587460824f2ad1a0003740815430c30256481937ab00186508eb260c356047039584651d600d8aa4000390c9a2596189a39284c355802cb8340257916ab0239049c2292eac150472001c71c81652058deac00e18ca3a901b455811c064e119a762035849007863440c6a822d4bc13180a968c609904a69732180551500cab23510cac2000186782e58e7863440c6a8002678e78674a300e80078e78604a290d26f56002c745a97826301500e40a2912c6f560524159ea08e4b46304c80016186186144326e80058e58626804af30d56001c31940587362a90063280a4e6d156129a5cc86015454032ac80090cb26e96787208e4a702d5601258a01d0d0c1c4aa55a341021cabc0b558e94601d000b3c3a9876543210d0068a300e9421acb830d5a698a01d00b8347250916ab114cb26e83340c4e6b0926a2195840003478a9034470a938447a3809447a093840,0x39c9e31c640a9a1007c30c9a9e5450272c71908a624071902a684007c30d5a9e0850235c71809a654071902a68401f0c356a7821400c326a795140580a5610c9a9e54515a9e085005cb1c6251c094e9b404e32050ec8c04d32a046300b2ec8c84531202c4f2b08509ca42000d964d52e2a8ad50e248165965ab3950c2016ac250e88c024ab334c7002800ac250e89354b8aa2b0943a24ceb432802e79e5933ad0ca02eac70e248c81c13314c92028004c2b2e6ab543892130acb9aace54308018618d19022b4bc6805c20525592675a19402c244e0995672a1840580a5617a236454019028564600a55972501943a68900c8142b294070ea80c014ab274092e48d350e64a8032000,0x35c5cb1c71d684d9090005d33cb1d68c5c9100173c71d68c5c9900b1d6905c9901d690dc59168d1c990004cb0c30d280e149000b2c30ca9020590070ca80615900ca8121590a90615900133c30d28820dd00b0d280a15d00d280e15d1288e15d009e75e2901c990274da88615d02de90e1591ca500e1685b400078e18619d024a8a000e38618d18493200e18d014ab2018d01cab20d194ab2001e78619d084a3a00e19d00caba019d024aba1d0a4aba011c6bcd1838b20467b5094aba03bd1a4ab23c90218d2c368000c30c30a31928400c30a129484030a1394840a32948401f7cb9a03816407c78a049264036a1592847a310256498d0036da7340306e80d9f140528e806f46b2908f4602492ad1a00b1da9c64a100e69820dd269860dd00e298251d2298a51d1e98e52101da8565e11a9d64a11e8d65a11e996521000]
def c10_2 : Holds (lvl 7 10 3 GE L11 L10_2 B10_2 = true) := ⟨by decide +kernel⟩
theorem g10_2 : AllGood 7 33688088 13 10 L10_2 :=
  lvl_sound (by norm_num) geq g11 L10_2 B10_2 c10_2.out
theorem g10 : AllGood 7 33688088 13 10 L10 := (allGood_append (allGood_append g10_0 g10_1) g10_2)
noncomputable def B9_0 : List Nat := [0x237d33c3034129756818008df4cf0c0d04a5d5a060008df4cf0c0d04a5d5a06001f4cf0c25d5a0c8512004cf0c1255a0c85d200f0c11d5a4c861200c11d5a2484d2011d5a0c86520341297568180008df4cf0c0d04a5d5a06001f4cf0c25d48e18512004cf0c12548e185d200f0c11d4a6184d200c11d48e58612011d48e18652034129756818001f4cf0c25d860c9512004cf0c125860c95d200f0c11d864c961200c11d862494d2011d860c9652034129756818006db6e40c55e0990e01b6e42054dc990e06e42055cc990e24e0551c980e90716842532801b6e5c054e0990e06e5c0560c990e25cc5520980e94016872532806e5e0540c990e25e054d0980e94715086232825e0550c980e9471580623289471683250280d04a5d5a0600008df4cf0c0d04a5d5a06001f4cf0c25c960d8512004cf0c124960d85d200f0c11c964d861200c11c962584d2011c960d8652034129756818001f4cf0c25c58e09512004cf0c12458e095d200f0c11c5a6094d200c11c58e49612011c58e09652034129756818005d75e40c85e1590e0175e42084dd590e05e42085cd590e24e0851d580e9075184263280175e5c084e1590e05e5c0860d590e25cc8521580e94051872632805e5e0840d590e25e084d1580e94721086532825e0850d580e9472180653289475183260280d04a5d5a060001f4cf0c25c4a0d9512004cf0c1244a0d95d200f0c11c4a4d961200c11c4a2594d2261d950c8412034129756818002cb2e40c95e0590e00b2e42094dc590e02e42095cc590e24e0951c580e90756841232800b2e5c094e0590e02e5c0960c590e25cc9520580e94056871232802e5e0940c590e25e094d0580e94725081632825e0950c580e9472580163289475683120280d04a5d5a060001c71e40c95e1850e0071e42094dd850e01e42095cd850e24e0951d840e9075684213280071e5c094e1850e01e5c0960d850e25cc9521840e94056872132801e5e0940d850e25e094d1840e947250861328261d950c840e94725806132898765432102a61d950c840600261d950c840200,0x133c37df138745209688007c32cb1387052496880078c0e31b13482705698813482075698a24055d188de0007c32cb1380452796880078c0e31713428705698813428075698a24185d148de00078c0e30b13452708698813452078698a24195d048de008e38e244dd59009a023092485673138392875640128006d72c78e300071c71e3003cb1308574269880b1305874269881305274869882492159cc4e00238e38e3392875640128008e38e389637154026801313274850968813240857968a2541059cc9e013204857968a259c0550c9e2251941c48de09248567313800238e38e3392875640128008e38e389637514026800f13274580968813270584968a2541185cc9e098765432108a255c1850c9e261d950c841e092485673138008e38e30127856349080238e25c58d1481a08e25d84d1481a261d950c841a987654321058004c9e158124209825476133839756842102800,0x133df0c30e0840d95d2660007cb2cb0c0e1451d8a6a00071c70e0c0551d8a6a000c30e0840d59d25e003025836147978026831547978c5a4149d2220007cb2cb0c0e0551d8a6a00071c70e0c1451d8a6a000c30e0c0851d965e003025386174978025381674978c582549d22200071c712803657499802cb0e24195d048de00b385746290178385742690178e19d14a4062001c70e245d194c09e007284657319078284653719078e19d148246200049e158d242412035678938492785603138006d72c70d0480d59e24e000f2c70c0860d951e5e002c70c084e195d25e007382746590178283657419079249e1580c4e00030c30c049e158d242000c30e251941c48de0030e255d058c09e00cc4a4195d2220c482595d222412035678938000c30e01084dd5a660130c0d1461d8a6a00e0d0541d8a6a20940c59d25e3129065748880130c0d0561d8a6a00e0d1441d8a6a2094c059d25e3120965748880125038674998e15d18a40620e09d194246249278560313800030c30c049e158d242000c30e25195c048de0030e255d184c09e00cc4a4159d2220c482559d222412035678938000c30e01085cd966600f0c0d145e18a6a00e0d055c18a6a20940d85d25e31290567488800f0c0d055e18a6a00e61d950c842a2094c185d25e3120956748880987654321098e09d15a40620e09d1582462492785603138000c38e301278563490802309825476133809825471633a01c48d1965a00303821475693803815472693a25d58d0481a030712846594800,0x237db7891625408df6de245895008df6de24589501b5cb5619827405cb571982640b671982546719852405cb581972640b68197254681975240b781962547819652478916254008df6de24589501b5cb5619827405cb571982640b671982546719852405cb581972640b68197254681975240b78196254781965247891625401b5cb5619827405cb571982640b671982546719852405cb581972640b68197254681975240b78196254781965247891625401347825906180,0x1f6d76791528401df6d9ca6055008df6d9e460950078e3679182540674182555d06099562981741590609d5729816467298154008df6d9e460950078e3679182540673182555cc609956298174158c609d57298164672981540238e36791528408e356918274235791826467918254013478259061941e0c4925920a5e0d59004a00]
def c9_0 : Holds (lvl 7 9 4 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 7 33688088 13 9 L9_0 :=
  lvl_sound (by norm_num) geq g10 L9_0 B9_0 c9_0.out
noncomputable def B9_1 : List Nat := [0x237db6791825402c77c481659d000c30cb6781529401f6d9e4609500b1c712059764120596740674182555d06099569182741590609d5791826467918254000c30cb6781529401f6d9e4609500b1c712059764120596740673182555cc609956918274158c609d57918264679182540030c35689721400c35789621403678952148d9e054a500678051255e018495691827415a01c49579182646791825408d41e0c492592141e0c8651925073412986680a611d58c04e00,0x76d75679812401e31b5d59e6049001e31b5d59e604901f7df5691728407df569182741f7842965478429564001c71c78c01b5d59e60490237df78329564078235465e08d915567981240237df78429564078245365e0918d55679812407c9260d59c04a0a5e0d59004a2893465701580624d195c09a00,0x72cb2cb56728194001c71c75671829401b5d75671829406d7356891274068000c30cb568172940030cb5671829406de1518e50071d37854639402cb2d584a61d00b2d584a5e1078596345e1518e5001c71d588661d0071d58865e1078596345e1518e50051e24c1949a674380952188052386174988d5a2449d01a0000c30cb568172940030cb5671829406de14d9250071cf7853649402cb2d584a61d00b2d584a5e1078596435e14d925001c71d588661d0071d58865e1078596435e14d9250051e240d949a674389025188052381647988d5a2449d01a00030c30c049e158d242000c30e0480d59d25e0030e00c851d965e08d5a05ca5000c30e0840d59d25e0030e0c0851d965e07d59c60a5000d049e15a42786354947853649401c624d195c09a06251d580c9a8210365749982363874520918863874529018a0840d95d26601f03852746198803852741698a0840d95d266038956471206800,0x236d75697821401c71c7567821940076d756879214000c30c75678219400b6d75678912400b1c71d58625c9002cb1d40a44dda12e01d40864dda12e159e2449001c71d9c8e005526201c150e1a5c862159ca46101584a1d165438097218948244d219ee007238615498a61d950c842e15a1e4850007cf3d5a61c490030d5a5e08506d7567291840233cb1e08c1145e5aa00b1e08d0145e5aa05698712401c71234058796a81230458796a959ca4610158e1c4925073194868825034197868a2551805001f0c30c0da104a5d6a0030c0d9204a5d6a05697821402c31054326879a81053726849a959ca46101581e085205731684988205341687989e5518c9008df6034715892a808e51d5a004e4135207869880a4de184114e43152096878848965701237800,0x1b5cb1c70c64818d50004cf1c70d0944da01e6a00172c7429785630138074538710692a964c5c990002c30c30d0944da01e6a000b1c34853162709a807495736180238a406159000f0c30d21485a4c1de006c70d1608d9c425e00c4091618de721b4251368079a8002c70e61d950c84320035682374109785d214c589c26a00b58621793047914e1c41a4aa04837051926a9a48615d0000c30c30d0840d5a1e4e00030c30d048dd64218e001c32097416385882907315486898d021d644ae000f8cf8d0a5e158c04e005e342865371907803502381647978410539728688e501c5502053816479898ca45d4212e00037c37d255cd86008e002c340152963878825034198768988e41d0616e01f58370214967840215389677824860d1006cf568742390178035867921403784835170629a80347382015697847032918568a2501c99052684193707920d45c18a6a040738962518994865ce012e1e50e159000]
def c9_1 : Holds (lvl 7 9 4 GE L10 L9_1 B9_1 = true) := ⟨by decide +kernel⟩
theorem g9_1 : AllGood 7 33688088 13 9 L9_1 :=
  lvl_sound (by norm_num) geq g10 L9_1 B9_1 c9_1.out
theorem g9 : AllGood 7 33688088 13 9 L9 := (allGood_append g9_0 g9_1)
noncomputable def B8_0 : List Nat := [0x133c37df08567321428007cb2c3085237614280071c30861732542806db058462731281b058726431280584127362a00491d58c60007cb2c3082573614280071c30816372542805d70578624312817057826431280578124362a01851d48c600071c30812736542802cb057461832280b057416832280574218362a01891c54c6001c70574623812807057326481280673124852a01891d44c600051c960d82006d72c70147258360800f2c70184567322802c701785643228070174658322802735648128051c960d8200030c30187624352800c301786243528030174528362801736248528051c960d82004d30456832172813045287613280461832572a140c59d086013042583617280416872532a15c058d08600412836572a11881c54c6211881d44c60147258360800030c30184267352800c301782643528030174258362801742638528051c960d82003cf045678213280f045238617280461782532a141184dc8600f042578613280416382572a14c1851c8600412786532a1095c058c621095c184c601472583608000c30456732182803045237618280461732582a0c551c9806003042573618280416372582a0d851c940608765432102a0d951c480621d950c840601472583608021d950c840200,0x1f6d72c712560378438007db5cb1c49580de10e0007db5cb1c49580de10e00132c78126047535802c78172046535807817604253588275046135a059c1148d2002c78612047535807861704253588625047135a145c1188d2007867104253588672045135a158411c8d208675042135a159c1048d22159c1084d2125603784380007db5cb1c49580de10e000f2c78126307545802c78172306545807817630254588275306145a059d0148d2002c78612307545807861730254588625307145a145d0188d2007867130254588672305145a158501c8d208675302145a159d0048d22159d0084d21256037843800030c38126347505800c38172346505803817634250588275346105a059cd14812000c38612347505803861734250588625347105a145cd18812003867134250588672345105a1584d1c81208765432105a159cd0481221d950c84128765432103800134725806080,0x1b5cb1c77c001db5cb18753462058007db5cb7ca19cd1441200077df7c49d4c1a116001c0959cc612200985cd61227816045238800859cd6122785104623887856041238861d4d188160007db5cb7ca19cd1441200077df7c49d411a0d6001c0958dc612200984dd61227816405238800858dd6122785140623888765432108861d4d18816001f7df7c051c960d82007df563721840781f567312840788765432107a1d950c841a001347258060941cc49218a0e1891d440600,0x1b5cb1c350123476858006d72c758763421058000c30c30147258360800b1c320814365788201843657894048d1da1600030c33256107847801c37315042689803035174268986c82050d95e2001c37351042689803031574268985c80610d95e2004958c1e11e185640723881856402738961d8d084160000c30c30147258360800b1c320813465788201834657894048d1da1600030c33256017847801c38012435679803302148567986c8204d195e2001c38021435679803876543210985c8060d195e20049580de11e185604723881856042738961d8d0841600030df7c051c960d82007d41cc49218a141cc86118a7012345687800c49c1590e0a0480d591e0a567812340780c049d1960a00,0x133c37c00df1f6db67235484001c71df01f6d36724538401f6cf6723548406cd6091d84060e1891d440627846530168000c30df01f6d76735428401f6cb6723548406c8e151d84060a0d91d4406278543610680174d19449e00e203d1945ca00e20d949e0411e02d19609c40e211961c840e2365278104780d95c86101e00,0x133c30c360341578298007db7db58024316798003cb1c36410352879800f0cd405d09a0a0c5d412188a5023167488800b7cb3501742682803cd41049e18a0c5c161098a5021376848854687210388004d75d3254730861980035c33175048622803cd05409a1ca0c1492185ca52031847688578461032880076c73052486172804c731705842628031230574869810523768498105326748995e11840ca2151a1c840e2000cb150234867980d041949e0a564780321880c15c5a108a520134867885786401238800,0x1f6d76780534406d74d5821d0d0174d5c2190d04d9c2150d19e014d1006d74d5821d0d0174d5c2190d04d9c2150d19e014d1000959e0d04e0,0x1f6d75680734400c30d5a01cd10030d14e1c1900d18e1c15158e1c11006d74d5a010dd0174d1601cd904d1a01cd515a01cd1000959e0d04e31672504848386725401480,0x37c5d34568703406d74d16018dd0174d1601cd904d9c8e15119c8e115000c35d3456083740133cd1a1c1503cd5a1c11115a1c0d0033587264014838672540148de0995005a0312675048580]
def c8_0 : Holds (lvl 7 8 4 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 7 33688088 13 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
theorem g8 : AllGood 7 33688088 13 8 L8 := g8_0
noncomputable def B7_0 : List Nat := [0x1b5cb1c4940d9d06006d72c71250367418006d72c7125036741800b1c195cc850e01c149cd850e0185cc950e716045232801c095cd850e0059cc950e75104623280085cd950e756041232875604213284940d9d060006d72c7125036741800b1c194dc490e01c184dd490e0148dc590e716405232801c058dd490e0094dc590e75140623280084dd590e756401232875640213284940d9d0600030c194d049ce00c184d149ce0148d059ce716345202800c058d149ce0094d059ce75134620281d950c840e75634120287654321029d950c84060076543210080,0x175d34c09944d1d6005cf3c09854d1d60030d58c85d00e06d40c851d8e09d158c04a006d33db27456301280032cb120653473802c4c90195d61d950c841650321476380071db025346170801d584dc810e04940d9d0e765432104801053462709404d099ce09d8d1440a00,0x1b5d33c30345612768005d33c370563124780133c3740631257803c3745031267803745601237874563120780d15849da0005d33c307563124780133c3047631257803c304573126780304567123787654321079d950c841a0000959cd0460,0x1b5d33c33056412778000c30c312567034180030c8d1d8055200c8dd1805520919cc05526053412788005d33c310567342180133cd09d8055203cd189c05520d19c805527654321088000959cd046316250472837625401280,0x36c4cf3cf3674521088005d33cf23756401280133cf274563012803c958dc410a0959d040ca3456701288000c32cb125670341800b356271042835672104288d1d8055200335726401283762540128dd9490052036521740380,0x1b5d35671423401345670268]
def c7_0 : Holds (lvl 7 7 4 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 7 33688088 13 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 7 33688088 13 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d360154323002e79ec0a268460030d84d0940c020ac68420133c31056342100596ca08246602d890054cc329a090184158d0840038eca08426601d890144cc32a1908184158d084032a1908080,0x174cf0c0d1449940099e1b0298923803c364031257006c8a0246e1914c481c068a24ca00133c3065312470078608c624ae00c115848dc32a190839950c84140004ac68220,0x174cf0cc150499c001861892b01a0800c90d8054c11b200a9940d049a40038e1882b1a10801cd098054c1a3280919950c84240012b1a08880d0558c131a288180,0x5d33cb1d950c842c0009a2b0128]
def c6_0 : Holds (lvl 7 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 7 33688088 13 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 7 33688088 13 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x133cb1d50c8438004d14098]
def c5_0 : Holds (lvl 7 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 7 33688088 13 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 7 33688088 13 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 7 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 7 33688088 13 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 7 33688088 13 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 7 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 7 33688088 13 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 7 33688088 13 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 7 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 7 33688088 13 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 7 33688088 13 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 7 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 7 33688088 13 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 7 33688088 13 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 7 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 7 33688088 13 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 7 33688088 13 0 L0 := g0_0
end Case7_1

end SparsePeel

open SparsePeel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H2 := by
  exact SparseBounds.value7 (found_of Case7_0.g0) (found_of Case7_1.g0)
