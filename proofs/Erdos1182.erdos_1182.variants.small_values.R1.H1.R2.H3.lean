import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
import Mathlib.Data.Fin.VecNotation

/-!
# Sparse triangle goodness at order 8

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
theorem upper8 : Erdos1182.F 8 ≤ 11 := by
  let G : SimpleGraph (Fin 8) :=
    { Adj := fun i j => i≠j ∧ (36099853235266634 : ℕ).testBit ((min i j).val*8+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (532626 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 15 → Fin 5 := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

end SparseBounds

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f08b57778d4bdf6e156e66a48ba19c2bd46d57c/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H1.R1.H1.R1.H1.lean
namespace OMA.EightVertexCover

private abbrev V := Fin 8

private def ends : Fin 28 → V × V :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private def edgeEnds (i : ℕ) : V × V := ends (Fin.ofNat 28 i)

private def ones (n : ℕ) : ℕ := (1 <<< n) - 1

private def join (width low high : ℕ) : ℕ :=
  (low &&& ones width) ||| (high <<< width)

private def plane (depth index : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun previous bits =>
      if index = previous then join (2 ^ previous) 0 (ones (2 ^ previous))
      else join (2 ^ previous) bits bits) depth

private def exactWeight : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => if k > n+1 then 0 else
      join (2 ^ n) (exactWeight n k) (if k = 0 then 0 else exactWeight n (k-1))

private def forbidden (host : ℕ) (p q : V) : Bool :=
  host.testBit ((min p q).val * 8 + (max p q).val)

private def permOf (code : ℕ) (i : V) : V :=
  Fin.ofNat 8 ((code >>> (3*i.val)) % 8)

private structure Witness where
  absent : ℕ
  host : ℕ
  code : ℕ

private structure Packet where
  d : ℕ
  link : Bool
  k : ℕ
  fixed : ℕ
  residual : ℕ
  rows : List Witness

private def forbiddenEdge (row : Witness) (index : ℕ) : Bool :=
  let pair := edgeEnds index
  forbidden row.host (permOf row.code pair.1) (permOf row.code pair.2)

private abbrev hostA : ℕ := 36169948434793600
private abbrev hostB : ℕ := 70781333153792

private def valid (packet : Packet) (row : Witness) : Prop :=
  row.host ∈ [hostA, hostB] ∧
  Function.Injective (permOf row.code) ∧
  (∀ i : Fin 13, packet.fixed.testBit i.val = true → forbiddenEdge row i.val = false) ∧
  (∀ i : Fin 15, forbiddenEdge row (i.val+13) = row.absent.testBit i.val)

private instance (packet : Packet) (row : Witness) : Decidable (valid packet row) := by
  unfold valid
  infer_instance

private def allowedLanes (row : Witness) : ℕ :=
  ((List.range 15).filter row.absent.testBit).foldr
    (fun i rest => (ones (2^15) ^^^ plane 15 i) &&& rest) (ones (2^15))

private def coveredLanes (packet : Packet) : ℕ :=
  packet.rows.foldr (fun row rest => allowedLanes row ||| rest) 0

private def covers (packet : Packet) : Prop :=
  coveredLanes packet &&& exactWeight 15 packet.residual = exactWeight 15 packet.residual

private instance (packet : Packet) : Decidable (covers packet) := by
  unfold covers
  infer_instance

private abbrev Bit (m j : ℕ) := m.testBit j = true

private theorem ones_bit {n j} : Bit (ones n) j ↔ j < n := by
  simp [Bit, ones, Nat.shiftLeft_eq]

private theorem up_bit {a w j} : Bit (a <<< w) j ↔ w ≤ j ∧ Bit a (j-w) := by
  simp [Bit]

private theorem and_bit {a b j} : Bit (a &&& b) j ↔ Bit a j ∧ Bit b j := by simp [Bit]
private theorem or_bit {a b j} : Bit (a ||| b) j ↔ Bit a j ∨ Bit b j := by simp [Bit]

private theorem join_low {w l r j} (h : j < w) : Bit (join w l r) j ↔ Bit l j := by
  simp [join, or_bit, and_bit, ones_bit, up_bit, h, Nat.not_le_of_gt h]

private theorem join_high {w l r j} (h : w ≤ j) : Bit (join w l r) j ↔ Bit r (j-w) := by
  simp [join, or_bit, and_bit, ones_bit, up_bit, h, Nat.not_lt_of_ge h]

private theorem plane_step (k j : ℕ) : plane (k+1) j =
    (if j = k then join (2^k) 0 (ones (2^k)) else join (2^k) (plane k j) (plane k j)) := rfl

private theorem realizes (f : ℕ → Prop) (k : ℕ) :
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
        simpa [plane_step, ones_bit, join_high ht', hk] using ht
      · simpa [plane_step, hjk, join_high ht'] using H j (by omega)
    · refine ⟨t, by rw [Nat.pow_succ]; omega, ?_⟩
      intro j hj
      by_cases hjk : j = k
      · subst j
        rw [plane_step, if_pos rfl, join_low ht]
        simp [Bit, hk]
      · simpa [plane_step, hjk, join_low ht] using H j (by omega)

private def laneCount (n t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if Bit (plane n j) t then 1 else 0

private theorem laneCount_le (n t : ℕ) : laneCount n t ≤ n := by
  unfold laneCount
  calc
    _ ≤ ∑ _j ∈ Finset.range n, (1 : ℕ) :=
      Finset.sum_le_sum fun j _ => by split <;> omega
    _ = n := by simp

private theorem laneCount_succ_low {n t : ℕ} (ht : t < 2^n) :
    laneCount (n+1) t = laneCount n t := by
  unfold laneCount
  rw [Finset.sum_range_succ, plane_step, if_pos rfl]
  have hn : ¬ Bit (join (2^n) 0 (ones (2^n))) t := by rw [join_low ht]; simp [Bit]
  simp only [hn, if_false, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ n := by have := Finset.mem_range.mp hj; omega
  simp only [plane_step, if_neg hne, join_low ht]

private theorem laneCount_succ_high {n t : ℕ} (ht : 2^n ≤ t) (hu : t < 2^(n+1)) :
    laneCount (n+1) t = laneCount n (t-2^n) + 1 := by
  have hsub : t-2^n < 2^n := by rw [Nat.pow_succ] at hu; omega
  unfold laneCount
  rw [Finset.sum_range_succ, plane_step, if_pos rfl]
  have hn : Bit (join (2^n) 0 (ones (2^n))) t := by
    rw [join_high ht, ones_bit]
    exact hsub
  rw [if_pos hn]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ n := by have := Finset.mem_range.mp hj; omega
  simp only [plane_step, if_neg hne, join_high ht]

private theorem exactWeight_at {n k t : ℕ} (ht : t < 2^n) :
    Bit (exactWeight n k) t ↔ laneCount n t = k := by
  induction n generalizing k t with
  | zero =>
    have h : t = 0 := by simpa using ht
    subst t
    by_cases hk : k = 0 <;> simp [exactWeight, laneCount, Bit, hk, eq_comm]
  | succ n ih =>
    rw [exactWeight]
    by_cases hk : k > n+1
    · rw [if_pos hk]
      simp only [Bit, Nat.zero_testBit, Bool.false_eq_true, false_iff]
      have := laneCount_le (n+1) t
      omega
    · rw [if_neg hk]
      by_cases hl : t < 2^n
      · rw [join_low hl, laneCount_succ_low hl]
        exact ih hl
      · have hh : 2^n ≤ t := by omega
        have hs : t-2^n < 2^n := by rw [Nat.pow_succ] at ht; omega
        rw [join_high hh, laneCount_succ_high hh ht]
        by_cases h0 : k = 0
        · rw [if_pos h0, h0]; simp [Bit]
        · rw [if_neg h0, ih hs]
          omega

private theorem cover_at {packet : Packet} {lane : ℕ} (hc : covers packet)
    (h : Bit (exactWeight 15 packet.residual) lane) :
    ∃ row ∈ packet.rows, Bit (allowedLanes row) lane := by
  unfold covers at hc
  have hb : Bit (coveredLanes packet &&& exactWeight 15 packet.residual) lane := by rw [hc]; exact h
  have hf : Bit (coveredLanes packet) lane := by
    exact (by simpa only [Bit, Nat.testBit_and, Bool.and_eq_true] using hb :
      Bit (coveredLanes packet) lane ∧ Bit (exactWeight 15 packet.residual) lane).1
  change Bit (packet.rows.foldr (fun row rest => allowedLanes row ||| rest) 0) lane at hf
  generalize packet.rows = rows at hf ⊢
  induction rows with
  | nil => simp [Bit] at hf
  | cons row rows ih =>
    simp only [List.foldr_cons, Bit, Nat.testBit_or, Bool.or_eq_true] at hf
    rcases hf with h | h
    · exact ⟨row, List.mem_cons_self, h⟩
    · obtain ⟨w, hm, hw⟩ := ih h
      exact ⟨w, List.mem_cons_of_mem _ hm, hw⟩

private theorem allowed_at {row : Witness} {t j : ℕ} (ht : t < 2^15)
    (hj : j < 15) (ha : Bit row.absent j) (h : Bit (allowedLanes row) t) :
    ¬ Bit (plane 15 j) t := by
  have hm : j ∈ (List.range 15).filter row.absent.testBit := by simp [hj, ha]
  let mask (i : ℕ) := ones (2^15) ^^^ plane 15 i
  change Bit (((List.range 15).filter row.absent.testBit).foldr
    (fun i rest => mask i &&& rest) (ones (2^15))) t at h
  generalize (List.range 15).filter row.absent.testBit = ls at hm h
  have hb : Bit (mask j) t := by
    induction ls with
    | nil => simp at hm
    | cons i ls ih =>
      simp only [List.foldr_cons, Bit, Nat.testBit_and, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hm with he | he
      · subst i; exact h.1
      · exact ih he h.2
  have hu := ones_bit.mpr ht
  change (ones (2^15)).testBit t = true at hu
  change (ones (2^15) ^^^ plane 15 j).testBit t = true at hb
  rw [Nat.testBit_xor, hu] at hb
  intro hh
  change (plane 15 j).testBit t = true at hh
  rw [hh] at hb
  contradiction

private theorem inLeft {L R : List V} (h : (L ++ R).Nodup) (i : ℕ)
    (hi : i < (L ++ R).length) : (L ++ R)[i] ∈ L ↔ i < L.length := by
  by_cases hL : i < L.length
  · rw [List.getElem_append_left hL]
    exact ⟨fun _ => hL, fun _ => List.getElem_mem (h := hL)⟩
  · have hR : L.length ≤ i := by omega
    rw [List.getElem_append_right hR]
    have hmem : R[i-L.length]'(by simp only [List.length_append] at hi; omega) ∈ R := List.getElem_mem _
    exact ⟨fun hm => (List.disjoint_left.mp h.disjoint hm hmem).elim,
      fun hh => (hL hh).elim⟩

private theorem pivot_normalization (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (hsize : G.edgeFinset.card = 11) :
    ∃ (π : Equiv.Perm V) (d k : ℕ), (d = 1 ∨ d = 2) ∧ k ≤ 7-d ∧
      (∀ j : V, 0 < j.val → (G.Adj (π 0) (π j) ↔ j.val ≤ d)) ∧
      (∀ j : V, d < j.val → (G.Adj (π 1) (π j) ↔ j.val ≤ d+k)) := by
  have havg : ∑ v, G.degree v = 22 := by rw [G.sum_degrees_eq_twice_card_edges, hsize]
  have hsmall : ∃ v, G.degree v ≤ 2 := by
    by_contra! hh
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (f := fun _ => (3 : ℕ)) (g := fun v => G.degree v) (fun v _ => by have := hh v; omega)
    rw [havg] at h
    norm_num [V] at h
  obtain ⟨v, hv⟩ := hsmall
  let N := G.neighborFinset v
  let d := N.card
  have hpos : 0 < d := connected.preconnected.degree_pos_of_nontrivial v
  have hd : d = 1 ∨ d = 2 := by change d ≤ 2 at hv; omega
  have hNv : v ∉ N := by simp [N]
  have hnL : 0 < N.toList.length := by rw [Finset.length_toList]; exact hpos
  let u : V := N.toList[0]
  let P : List V := v :: N.toList
  let R := Finset.univ \ insert v N
  let A := R.filter (G.Adj u)
  let B := R.filter (fun w => ¬G.Adj u w)
  let k := A.card
  let Q : List V := A.toList ++ B.toList
  let L : List V := P ++ Q
  have hR : R.card = 7-d := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_insert_of_notMem hNv]
    simp only [Finset.card_univ, Fintype.card_fin, V]
    change 8 - (d+1) = 7-d
    omega
  have hk : k ≤ 7-d := hR ▸ Finset.card_filter_le _ _
  have hAB : A.card + B.card = R.card := Finset.card_filter_add_card_filter_not (s := R) (G.Adj u)
  have hP : P.length = d+1 := by simp [P, d]
  have hQ : Q.length = 7-d := by simpa [Q, hR] using hAB
  have hL : L.length = 8 := by simp only [L, List.length_append, hP, hQ]; omega
  have hPmem (w : V) : w ∈ P ↔ w = v ∨ w ∈ N := by simp [P]
  have hRmem (w : V) : w ∈ R ↔ w ≠ v ∧ w ∉ N := by simp [R, not_or]
  have hQnodup : Q.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, List.disjoint_left.mpr ?_⟩
    intro w hA hB
    simp only [Finset.mem_toList, A, B, Finset.mem_filter] at hA hB
    exact hB.2 hA.2
  have hLnodup : L.Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨by simp [P, hNv, Finset.nodup_toList], hQnodup, List.disjoint_left.mpr ?_⟩
    intro w hw hw'
    have hr : w ∈ R := by
      simp only [Q, List.mem_append, Finset.mem_toList, A, B, Finset.mem_filter] at hw'
      exact hw'.elim And.left And.left
    exact (hPmem w).mp hw |>.elim ((hRmem w).mp hr).1 ((hRmem w).mp hr).2
  let f (i : V) : V := L[i.val]'(by rw [hL]; exact i.isLt)
  let π : Equiv.Perm V := Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp (fun _ _ h => Fin.ext (hLnodup.getElem_inj_iff.mp h)))
  have hπ (i : V) : π i = f i := rfl
  have h0 : π 0 = v := by
    rw [hπ]
    dsimp [f, L]
    rw [List.getElem_append_left (by rw [hP]; omega)]
    rfl
  have h1 : π 1 = u := by
    rw [hπ]
    dsimp [f, L]
    rw [List.getElem_append_left (by rw [hP]; omega)]
    rfl
  refine ⟨π, d, k, hd, hk, ?_, ?_⟩
  · intro j hj
    have hne : π j ≠ v := fun h => by
      have eq := π.injective (h.trans h0.symm)
      have : j.val = 0 := congrArg Fin.val eq
      omega
    have hm : (π j ∈ P) ↔ j.val < d+1 := by
      rw [hπ]
      simpa only [hP] using inLeft hLnodup j.val (by rw [hL]; exact j.isLt)
    have hmem : π j ∈ N ↔ j.val < d+1 := by simpa [hPmem, hne] using hm
    rw [h0, ← G.mem_neighborFinset]
    change π j ∈ N ↔ j.val ≤ d
    exact hmem.trans (by omega)
  · intro j hj
    have hj' : P.length ≤ j.val := by rw [hP]; omega
    have hq : j.val-P.length < Q.length := by rw [hQ, hP]; have := j.isLt; omega
    have hf : π j = Q[j.val-P.length] := by
      rw [hπ]
      dsimp [f, L]
      exact List.getElem_append_right hj'
    have hp : π j ∈ Q := hf ▸ List.getElem_mem hq
    have hr : π j ∈ R := by
      simp only [Q, List.mem_append, Finset.mem_toList, A, B, Finset.mem_filter] at hp
      exact hp.elim And.left And.left
    have hm : (π j ∈ A) ↔ j.val-P.length < k := by
      rw [hf]
      simpa only [Finset.mem_toList, Finset.length_toList] using
        inLeft hQnodup (j.val-P.length) hq
    rw [h1]
    have hmem : π j ∈ A ↔ G.Adj u (π j) := by simp [A, hr]
    exact hmem.symm.trans (hm.trans (by rw [hP]; omega))

private def edgeAt (t : Fin 28) : Sym2 V := s((ends t).1, (ends t).2)

private theorem edges_inj : Function.Injective edgeAt := by decide

private theorem edges_onto : ∀ i j : V, i ≠ j →
    ∃ t : Fin 28, ends t = (i,j) ∨ ends t = (j,i) := by decide

private theorem fixed_pairs : ∀ t : Fin 13,
    ((edgeEnds t.val).1 = 0 ∨ (edgeEnds t.val).1 = 1) ∧
      (edgeEnds t.val).1 < (edgeEnds t.val).2 := by decide

private theorem forbidden_symm (m : ℕ) (p q : V) :
    forbidden m p q = forbidden m q p := by simp [forbidden, min_comm, max_comm]

private abbrev adjAt (G : SimpleGraph V) (i : ℕ) : Prop :=
  G.Adj (edgeEnds i).1 (edgeEnds i).2

private theorem edge_sum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ j ∈ Finset.range 28, if adjAt G j then 1 else 0) = G.edgeFinset.card := by
  let selected := Finset.univ.filter fun t : Fin 28 => G.Adj (ends t).1 (ends t).2
  have himage : selected.image edgeAt = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h i j =>
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨t, ht, he⟩
        rw [← he]
        exact (Finset.mem_filter.mp ht).2
      · intro ha
        have ha' : G.Adj i j := ha
        obtain ⟨t, ht | ht⟩ := edges_onto i j ha'.ne
        · exact ⟨t, by simpa [selected, ht] using ha', by simp [edgeAt, ht]⟩
        · exact ⟨t, by simpa [selected, ht] using ha'.symm, by simp [edgeAt, ht, Sym2.eq_swap]⟩
  have hcount : (∑ t : Fin 28, if G.Adj (ends t).1 (ends t).2 then 1 else 0) =
      G.edgeFinset.card := by
    rw [Finset.sum_boole]
    change selected.card = _
    rw [← Finset.card_image_of_injective _ edges_inj, himage]
  rw [← hcount, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : Fin.ofNat 28 i.val = i := by apply Fin.ext; simp
  simp only [adjAt, edgeEnds, h]

private theorem sum_range_shift (a b : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (a+b), f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.range b, f (i+a) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+(b+1) = a+b+1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    rw [Nat.add_comm a b, Nat.add_assoc]

private def pattern (d k : ℕ) (link : Bool) (p : V × V) : Bool :=
  if p.1 = 0 then decide (p.2.val ≤ d)
  else if d = 2 ∧ p.2 = 2 then link
  else decide (d < p.2.val ∧ p.2.val ≤ d+k)

private def shape (p : Packet) : Prop :=
  (∀ t : Fin 13, p.fixed.testBit t.val = pattern p.d p.k p.link (edgeEnds t.val)) ∧
    (∑ i ∈ Finset.range 13, if Bit p.fixed i then 1 else 0) + p.residual = 11

private instance (p : Packet) : Decidable (shape p) := by unfold shape; infer_instance

private theorem packet_cover (G : SimpleGraph V) [DecidableRel G.Adj] (size : G.edgeFinset.card = 11)
    (p : Packet) (count : (∑ i ∈ Finset.range 13, if Bit p.fixed i then 1 else 0) + p.residual = 11)
    (fixed : ∀ t : Fin 13, adjAt G t.val ↔ Bit p.fixed t.val)
    (pairs : ∀ w ∈ p.rows, valid p w) (cover : covers p) :
    ∃ m ∈ [hostA, hostB], ∃ e : V ↪ V,
      ∀ i j, G.Adj i j → forbidden m (e i) (e j) = false := by
  obtain ⟨t, ht, ht'⟩ := realizes (fun j => adjAt G (j+13)) 15
  have hfix : (∑ j ∈ Finset.range 13, if adjAt G j then 1 else 0) =
      ∑ j ∈ Finset.range 13, if Bit p.fixed j then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [fixed ⟨j, Finset.mem_range.mp hj⟩]
  have hfree : (∑ j ∈ Finset.range 15, if adjAt G (j+13) then 1 else 0) = laneCount 15 t := by
    unfold laneCount
    apply Finset.sum_congr rfl
    intro j hj
    simp only [ht' j (Finset.mem_range.mp hj)]
  have he := edge_sum G
  change (∑ j ∈ Finset.range (13+15), if adjAt G j then 1 else 0) = _ at he
  rw [sum_range_shift, hfix, hfree, size] at he
  have hl : laneCount 15 t = p.residual := by omega
  obtain ⟨w, hw, hwL⟩ := cover_at cover ((exactWeight_at ht).mpr hl)
  obtain ⟨hm, hinj, hknown, hunk⟩ := pairs w hw
  refine ⟨w.host, hm, ⟨permOf w.code, hinj⟩, ?_⟩
  have hrow (j : Fin 28) (h : G.Adj (ends j).1 (ends j).2) : forbiddenEdge w j.val = false := by
    have hh : Fin.ofNat 28 j.val = j := by apply Fin.ext; simp
    have he' : adjAt G j.val := by simpa only [adjAt, edgeEnds, hh] using h
    by_cases hj : j.val < 13
    · exact hknown ⟨j.val, hj⟩ ((fixed ⟨j.val, hj⟩).mp he')
    · let i : Fin 15 := ⟨j.val-13, by have := j.isLt; omega⟩
      have hi : i.val+13 = j.val := by dsimp [i]; omega
      rw [← hi, hunk i]
      apply Bool.eq_false_iff.mpr
      intro hb
      apply allowed_at ht i.isLt hb hwL
      exact (ht' _ i.isLt).mpr (hi ▸ he')
  intro i j ha
  obtain ⟨a, h | h⟩ := edges_onto i j ha.ne
  · have hr := hrow a (by simpa only [h] using ha)
    have hh : Fin.ofNat 28 a.val = a := by apply Fin.ext; simp
    simpa only [forbiddenEdge, edgeEnds, hh, h, Function.Embedding.coeFn_mk] using hr
  · have hr := hrow a (by simpa only [h] using ha.symm)
    have hh : Fin.ofNat 28 a.val = a := by apply Fin.ext; simp
    simpa only [forbiddenEdge, edgeEnds, hh, h, Function.Embedding.coeFn_mk,
      forbidden_symm w.host (permOf w.code j) (permOf w.code i)] using hr

private def packet0 : Packet :=
  ⟨1, false, 0, 1, 10, [
    ⟨3, hostB, 14968107⟩,
    ⟨12, hostB, 16322859⟩,
    ⟨48, hostA, 15835701⟩,
    ⟨192, hostB, 16324651⟩,
    ⟨768, hostA, 15798517⟩,
    ⟨3072, hostB, 13353515⟩,
    ⟨12288, hostB, 13267499⟩,
    ⟨16385, hostA, 4603445⟩,
    ⟨16386, hostA, 4617781⟩,
    ⟨20, hostB, 14487851⟩,
    ⟨24, hostB, 13340971⟩,
    ⟨36, hostA, 9413173⟩,
    ⟨40, hostA, 10330677⟩,
    ⟨320, hostB, 14489643⟩,
    ⟨384, hostB, 13342763⟩,
    ⟨576, hostB, 15098923⟩,
    ⟨640, hostA, 10293493⟩,
    ⟨5120, hostB, 15933995⟩,
    ⟨6144, hostA, 15239413⟩,
    ⟨9216, hostA, 6064373⟩,
    ⟨10240, hostB, 10428971⟩]⟩

private def packet1 : Packet :=
  ⟨1, false, 1, 129, 9, [
    ⟨33, hostB, 14952861⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨132, hostA, 9155125⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨528, hostA, 15799861⟩,
    ⟨3072, hostB, 13353515⟩,
    ⟨12288, hostB, 13267499⟩,
    ⟨16385, hostA, 4603445⟩,
    ⟨34, hostB, 14960029⟩,
    ⟨96, hostB, 15149099⟩,
    ⟨16388, hostA, 4703797⟩,
    ⟨16512, hostB, 13866027⟩,
    ⟨65, hostB, 15010205⟩,
    ⟨258, hostA, 5370421⟩,
    ⟨520, hostA, 10294837⟩,
    ⟨1040, hostA, 15341109⟩,
    ⟨2064, hostB, 10264989⟩,
    ⟨1536, hostB, 16335403⟩,
    ⟨2560, hostB, 14500395⟩,
    ⟨129, hostB, 15239581⟩,
    ⟨4097, hostA, 8961589⟩,
    ⟨8193, hostA, 5291573⟩]⟩

private def packet2 : Packet :=
  ⟨1, false, 2, 385, 8, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨144, hostA, 15348277⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨3072, hostB, 13159979⟩,
    ⟨12288, hostB, 13245995⟩,
    ⟨16385, hostA, 14824565⟩,
    ⟨514, hostB, 15024541⟩,
    ⟨576, hostB, 15084573⟩,
    ⟨16392, hostB, 5476765⟩,
    ⟨16640, hostB, 9149469⟩,
    ⟨1025, hostA, 10323061⟩,
    ⟨2049, hostA, 15828085⟩]⟩

private def packet3 : Packet :=
  ⟨1, false, 3, 897, 7, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9412725⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨4104, hostB, 3240349⟩,
    ⟨8208, hostB, 8745373⟩,
    ⟨16512, hostB, 5307421⟩,
    ⟨3328, hostB, 11512844⟩,
    ⟨258, hostA, 15835253⟩,
    ⟨1025, hostA, 10323061⟩,
    ⟨4160, hostB, 2784285⟩,
    ⟨328, hostA, 13273183⟩,
    ⟨1544, hostB, 16097676⟩,
    ⟨4608, hostB, 2780701⟩]⟩

private def packet4 : Packet :=
  ⟨1, false, 4, 1921, 6, [
    ⟨56, hostA, 13902623⟩,
    ⟨386, hostA, 13903967⟩,
    ⟨3073, hostA, 13911135⟩,
    ⟨12289, hostA, 14025823⟩,
    ⟨3076, hostA, 13975647⟩,
    ⟨88, hostA, 13959967⟩,
    ⟨12320, hostA, 14033439⟩,
    ⟨896, hostA, 13965343⟩,
    ⟨102, hostA, 4413647⟩,
    ⟨23040, hostB, 11640370⟩,
    ⟨26112, hostB, 9805362⟩,
    ⟨523, hostA, 5273485⟩,
    ⟨165, hostA, 5258701⟩,
    ⟨20800, hostB, 11661874⟩,
    ⟨531, hostA, 8943501⟩,
    ⟨24588, hostB, 9826418⟩,
    ⟨10336, hostA, 9131535⟩,
    ⟨5250, hostA, 5928461⟩,
    ⟨293, hostA, 8928717⟩,
    ⟨2626, hostA, 9167053⟩,
    ⟨16529, hostB, 11765362⟩,
    ⟨4120, hostB, 7827596⟩,
    ⟨1121, hostA, 4357325⟩,
    ⟨8262, hostA, 9111501⟩,
    ⟨22020, hostB, 13741637⟩,
    ⟨2580, hostA, 13287631⟩,
    ⟨75, hostA, 5259149⟩,
    ⟨388, hostA, 13961311⟩]⟩

private def packet5 : Packet :=
  ⟨1, false, 5, 3969, 5, [
    ⟨45, hostA, 5345165⟩,
    ⟨450, hostA, 15838277⟩,
    ⟨3585, hostA, 15852613⟩,
    ⟨4618, hostA, 5918927⟩,
    ⟨9284, hostA, 15407301⟩,
    ⟨4768, hostA, 5920271⟩,
    ⟨4115, hostA, 15255429⟩,
    ⟨17480, hostA, 16335557⟩,
    ⟨17540, hostA, 16336453⟩,
    ⟨10290, hostB, 10433157⟩,
    ⟨8600, hostB, 11498564⟩,
    ⟨27140, hostB, 10071621⟩,
    ⟨4385, hostA, 15256773⟩,
    ⟨2388, hostB, 12444740⟩,
    ⟨537, hostA, 15800197⟩,
    ⟨170, hostA, 5789903⟩,
    ⟨30784, hostB, 9036741⟩,
    ⟨9008, hostB, 12399492⟩,
    ⟨23808, hostB, 7545797⟩,
    ⟨705, hostA, 5475533⟩,
    ⟨310, hostB, 6231876⟩,
    ⟨2315, hostB, 8102724⟩,
    ⟨2225, hostB, 8104516⟩,
    ⟨150, hostA, 15348613⟩,
    ⟨102, hostA, 4413647⟩]⟩

private def packet6 : Packet :=
  ⟨1, false, 6, 8065, 4, [
    ⟨107, hostB, 16295685⟩,
    ⟨2836, hostB, 12430404⟩,
    ⟨13504, hostB, 13505989⟩,
    ⟨16525, hostB, 13694149⟩,
    ⟨17458, hostB, 7068740⟩,
    ⟨29440, hostB, 6972357⟩,
    ⟨14342, hostB, 5946948⟩,
    ⟨1984, hostB, 13155268⟩,
    ⟨3097, hostB, 4701508⟩,
    ⟨18656, hostB, 7019460⟩,
    ⟨1573, hostB, 16339652⟩,
    ⟨12568, hostB, 11369540⟩,
    ⟨18954, hostB, 5201476⟩,
    ⟨342, hostB, 6088516⟩,
    ⟨10529, hostB, 10430021⟩,
    ⟨598, hostB, 14525189⟩,
    ⟨2588, hostB, 5816132⟩]⟩

private def packet7 : Packet :=
  ⟨2, false, 0, 3, 9, [
    ⟨33, hostB, 14952875⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨132, hostA, 9155125⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨528, hostA, 15799861⟩,
    ⟨3072, hostB, 13353515⟩,
    ⟨12288, hostB, 13267499⟩,
    ⟨16385, hostA, 4603445⟩,
    ⟨34, hostB, 14960043⟩,
    ⟨96, hostB, 15149099⟩,
    ⟨16388, hostA, 4703797⟩,
    ⟨16512, hostB, 13866027⟩,
    ⟨65, hostB, 15010219⟩,
    ⟨258, hostA, 5370421⟩,
    ⟨520, hostA, 10294837⟩,
    ⟨1040, hostA, 15341109⟩,
    ⟨2064, hostB, 10265003⟩,
    ⟨1536, hostB, 16335403⟩,
    ⟨2560, hostB, 14500395⟩,
    ⟨129, hostB, 15239595⟩,
    ⟨4097, hostA, 8961589⟩,
    ⟨8193, hostA, 5291573⟩]⟩

private def packet8 : Packet :=
  ⟨2, false, 1, 259, 8, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨144, hostA, 15348277⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨3072, hostB, 13159979⟩,
    ⟨12288, hostB, 13245995⟩,
    ⟨16385, hostA, 14824565⟩,
    ⟨514, hostB, 15024555⟩,
    ⟨576, hostB, 15084573⟩,
    ⟨16392, hostB, 5476779⟩,
    ⟨16640, hostB, 9149469⟩,
    ⟨1025, hostA, 10323061⟩,
    ⟨2049, hostA, 15828085⟩]⟩

private def packet9 : Packet :=
  ⟨2, false, 2, 771, 7, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9412725⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨4104, hostB, 3240363⟩,
    ⟨8208, hostB, 8745387⟩,
    ⟨16512, hostB, 5307421⟩,
    ⟨3328, hostB, 11512844⟩,
    ⟨258, hostA, 15835253⟩,
    ⟨1025, hostA, 10323061⟩,
    ⟨4160, hostB, 2784285⟩,
    ⟨328, hostA, 13273183⟩,
    ⟨2568, hostA, 13287519⟩,
    ⟨4608, hostB, 2780701⟩]⟩

private def packet10 : Packet :=
  ⟨2, false, 3, 1795, 6, [
    ⟨56, hostA, 13902623⟩,
    ⟨386, hostA, 13903967⟩,
    ⟨3073, hostA, 13911135⟩,
    ⟨12289, hostA, 14025823⟩,
    ⟨3076, hostA, 13975647⟩,
    ⟨21056, hostA, 2049677⟩,
    ⟨88, hostA, 13959967⟩,
    ⟨896, hostA, 13965371⟩,
    ⟨102, hostA, 4413647⟩,
    ⟨12290, hostA, 14032991⟩,
    ⟨523, hostA, 5273485⟩,
    ⟨16608, hostA, 1981581⟩,
    ⟨533, hostA, 9144205⟩,
    ⟨24864, hostA, 13733517⟩,
    ⟨24588, hostB, 9826418⟩,
    ⟨17426, hostB, 11776114⟩,
    ⟨6688, hostA, 8644237⟩,
    ⟨388, hostA, 13961311⟩,
    ⟨8770, hostA, 9139725⟩,
    ⟨1572, hostA, 5498381⟩,
    ⟨22784, hostA, 14435981⟩,
    ⟨135, hostA, 4341645⟩,
    ⟨1376, hostA, 8518797⟩,
    ⟨2593, hostA, 9039373⟩,
    ⟨263, hostA, 671629⟩,
    ⟨26752, hostA, 14561421⟩,
    ⟨536, hostA, 13963551⟩,
    ⟨83, hostA, 8929165⟩]⟩

private def packet11 : Packet :=
  ⟨2, false, 4, 3843, 5, [
    ⟨45, hostA, 5345165⟩,
    ⟨450, hostA, 15838277⟩,
    ⟨15360, hostA, 14037135⟩,
    ⟨16410, hostB, 9146739⟩,
    ⟨17952, hostA, 1992333⟩,
    ⟨4673, hostA, 5455373⟩,
    ⟨277, hostB, 10257779⟩,
    ⟨26752, hostA, 14561421⟩,
    ⟨5252, hostA, 6014477⟩,
    ⟨8992, hostA, 12736143⟩,
    ⟨2070, hostB, 10264947⟩,
    ⟨360, hostA, 15350853⟩,
    ⟨8776, hostA, 15418949⟩,
    ⟨1155, hostA, 5270223⟩,
    ⟨22784, hostA, 14435981⟩,
    ⟨25856, hostA, 14550669⟩,
    ⟨4115, hostA, 15255429⟩,
    ⟨3712, hostA, 10346637⟩,
    ⟨16608, hostA, 1981581⟩,
    ⟨523, hostA, 5273485⟩]⟩

private def packet12 : Packet :=
  ⟨2, false, 5, 7939, 4, [
    ⟨928, hostA, 9206925⟩,
    ⟨13376, hostA, 10421901⟩,
    ⟨18752, hostA, 13647501⟩,
    ⟨22656, hostA, 16385677⟩,
    ⟨1063, hostB, 16303301⟩,
    ⟨8732, hostB, 4615877⟩,
    ⟨203, hostB, 15407301⟩,
    ⟨8467, hostB, 10425541⟩,
    ⟨18976, hostA, 14837389⟩,
    ⟨5148, hostB, 3239621⟩,
    ⟨8416, hostA, 1293453⟩,
    ⟨1547, hostB, 15418053⟩,
    ⟨4167, hostB, 16389317⟩,
    ⟨25728, hostA, 16270989⟩]⟩

private def packet13 : Packet :=
  ⟨2, true, 0, 131, 8, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨144, hostA, 15348277⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨513, hostA, 9248309⟩,
    ⟨3072, hostB, 13353515⟩,
    ⟨12288, hostB, 13267499⟩,
    ⟨16385, hostA, 4603445⟩,
    ⟨520, hostA, 10294837⟩,
    ⟨16640, hostB, 10196011⟩,
    ⟨48, hostA, 15835701⟩,
    ⟨130, hostA, 9040437⟩,
    ⟨192, hostB, 16324651⟩,
    ⟨80, hostA, 15807029⟩,
    ⟨1028, hostA, 9147957⟩,
    ⟨2052, hostA, 5477941⟩]⟩

private def packet14 : Packet :=
  ⟨2, true, 1, 387, 7, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9269813⟩,
    ⟨144, hostA, 15348277⟩,
    ⟨264, hostA, 6173237⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨3072, hostB, 13159979⟩,
    ⟨12288, hostB, 13245995⟩,
    ⟨16385, hostA, 14824565⟩,
    ⟨544, hostB, 15027229⟩,
    ⟨132, hostA, 9155125⟩,
    ⟨80, hostA, 15807029⟩,
    ⟨16390, hostA, 4673823⟩]⟩

private def packet15 : Packet :=
  ⟨2, true, 2, 899, 6, [
    ⟨36, hostA, 9413173⟩,
    ⟨66, hostA, 9412725⟩,
    ⟨513, hostA, 9405557⟩,
    ⟨4224, hostB, 3243037⟩,
    ⟨8448, hostB, 8748061⟩,
    ⟨17408, hostB, 5303837⟩,
    ⟨40, hostA, 10330677⟩,
    ⟨2060, hostA, 5935391⟩]⟩

private def packet16 : Packet :=
  ⟨2, true, 3, 1923, 5, [
    ⟨56, hostA, 13902623⟩,
    ⟨386, hostA, 13903967⟩,
    ⟨3073, hostA, 13911135⟩,
    ⟨12289, hostA, 14025823⟩,
    ⟨3076, hostA, 13975647⟩,
    ⟨4674, hostA, 5469709⟩,
    ⟨24768, hostB, 9826866⟩,
    ⟨525, hostA, 5474189⟩,
    ⟨340, hostA, 13273295⟩,
    ⟨23040, hostB, 11640370⟩,
    ⟨17696, hostB, 11776562⟩,
    ⟨102, hostA, 4413647⟩,
    ⟨13312, hostB, 7695884⟩,
    ⟨16529, hostB, 11765362⟩,
    ⟨24834, hostA, 14558789⟩,
    ⟨388, hostA, 13961311⟩]⟩

private def packet17 : Packet :=
  ⟨2, true, 4, 3971, 4, [
    ⟨45, hostA, 5345165⟩,
    ⟨450, hostA, 15838277⟩,
    ⟨3585, hostA, 15852613⟩,
    ⟨4618, hostA, 5918927⟩,
    ⟨17540, hostA, 16336453⟩,
    ⟨30784, hostB, 9036741⟩,
    ⟨8498, hostB, 12530756⟩,
    ⟨8776, hostA, 15418949⟩,
    ⟨4115, hostA, 15255429⟩,
    ⟨4504, hostB, 7828548⟩,
    ⟨228, hostA, 5487629⟩,
    ⟨17760, hostB, 5184452⟩,
    ⟨26784, hostB, 11212740⟩,
    ⟨8476, hostB, 8748229⟩]⟩

private def packet18 : Packet :=
  ⟨2, true, 5, 8067, 3, [
    ⟨107, hostB, 15149253⟩,
    ⟨2836, hostB, 12430404⟩,
    ⟨13504, hostB, 13505989⟩,
    ⟨16525, hostB, 13694149⟩,
    ⟨17458, hostB, 7068740⟩,
    ⟨23296, hostB, 11115972⟩,
    ⟨12309, hostB, 5927621⟩,
    ⟨3968, hostB, 4675524⟩,
    ⟨4174, hostB, 15342789⟩]⟩

private def bank : Fin 19 → Packet := ![packet0, packet1, packet2, packet3, packet4, packet5, packet6, packet7, packet8, packet9, packet10, packet11, packet12, packet13, packet14, packet15, packet16, packet17, packet18]

set_option maxRecDepth 40000 in
section
set_option maxHeartbeats 0 in
section

private def check0 :
    PLift (shape packet0 ∧ (∀ w ∈ packet0.rows, valid packet0 w) ∧ covers packet0) :=
  ⟨by decide +kernel⟩

private def check1 :
    PLift (shape packet1 ∧ (∀ w ∈ packet1.rows, valid packet1 w) ∧ covers packet1) :=
  ⟨by decide +kernel⟩

private def check2 :
    PLift (shape packet2 ∧ (∀ w ∈ packet2.rows, valid packet2 w) ∧ covers packet2) :=
  ⟨by decide +kernel⟩

private def check3 :
    PLift (shape packet3 ∧ (∀ w ∈ packet3.rows, valid packet3 w) ∧ covers packet3) :=
  ⟨by decide +kernel⟩

private def check4 :
    PLift (shape packet4 ∧ (∀ w ∈ packet4.rows, valid packet4 w) ∧ covers packet4) :=
  ⟨by decide +kernel⟩

private def check5 :
    PLift (shape packet5 ∧ (∀ w ∈ packet5.rows, valid packet5 w) ∧ covers packet5) :=
  ⟨by decide +kernel⟩

private def check6 :
    PLift (shape packet6 ∧ (∀ w ∈ packet6.rows, valid packet6 w) ∧ covers packet6) :=
  ⟨by decide +kernel⟩

private def check7 :
    PLift (shape packet7 ∧ (∀ w ∈ packet7.rows, valid packet7 w) ∧ covers packet7) :=
  ⟨by decide +kernel⟩

private def check8 :
    PLift (shape packet8 ∧ (∀ w ∈ packet8.rows, valid packet8 w) ∧ covers packet8) :=
  ⟨by decide +kernel⟩

private def check9 :
    PLift (shape packet9 ∧ (∀ w ∈ packet9.rows, valid packet9 w) ∧ covers packet9) :=
  ⟨by decide +kernel⟩

private def check10 :
    PLift (shape packet10 ∧ (∀ w ∈ packet10.rows, valid packet10 w) ∧ covers packet10) :=
  ⟨by decide +kernel⟩

private def check11 :
    PLift (shape packet11 ∧ (∀ w ∈ packet11.rows, valid packet11 w) ∧ covers packet11) :=
  ⟨by decide +kernel⟩

private def check12 :
    PLift (shape packet12 ∧ (∀ w ∈ packet12.rows, valid packet12 w) ∧ covers packet12) :=
  ⟨by decide +kernel⟩

private def check13 :
    PLift (shape packet13 ∧ (∀ w ∈ packet13.rows, valid packet13 w) ∧ covers packet13) :=
  ⟨by decide +kernel⟩

private def check14 :
    PLift (shape packet14 ∧ (∀ w ∈ packet14.rows, valid packet14 w) ∧ covers packet14) :=
  ⟨by decide +kernel⟩

private def check15 :
    PLift (shape packet15 ∧ (∀ w ∈ packet15.rows, valid packet15 w) ∧ covers packet15) :=
  ⟨by decide +kernel⟩

private def check16 :
    PLift (shape packet16 ∧ (∀ w ∈ packet16.rows, valid packet16 w) ∧ covers packet16) :=
  ⟨by decide +kernel⟩

private def check17 :
    PLift (shape packet17 ∧ (∀ w ∈ packet17.rows, valid packet17 w) ∧ covers packet17) :=
  ⟨by decide +kernel⟩

private def check18 :
    PLift (shape packet18 ∧ (∀ w ∈ packet18.rows, valid packet18 w) ∧ covers packet18) :=
  ⟨by decide +kernel⟩

end
end

private theorem bank_checked (i : Fin 19) :
    shape (bank i) ∧ (∀ w ∈ (bank i).rows, valid (bank i) w) ∧ covers (bank i) := by
  fin_cases i
  · exact check0.down
  · exact check1.down
  · exact check2.down
  · exact check3.down
  · exact check4.down
  · exact check5.down
  · exact check6.down
  · exact check7.down
  · exact check8.down
  · exact check9.down
  · exact check10.down
  · exact check11.down
  · exact check12.down
  · exact check13.down
  · exact check14.down
  · exact check15.down
  · exact check16.down
  · exact check17.down
  · exact check18.down

set_option maxRecDepth 12000 in
private theorem packet_exists :
    ∀ (d : Fin 3) (a : Bool) (k : Fin 7),
      (d.val = 1 ∨ d.val = 2) → (a = true → d.val = 2) → k.val ≤ 7-d.val →
      ∃ i : Fin 19, (bank i).d = d.val ∧ (bank i).link = a ∧ (bank i).k = k.val := by decide

theorem eight_vertex_cover (G : SimpleGraph V) (connected : G.Connected)
    [DecidableRel G.Adj] (size : G.edgeFinset.card = 11) :
    ∃ m ∈ [hostA, hostB], ∃ e : V ↪ V, ∀ i j, G.Adj i j →
      m.testBit ((min (e i) (e j)).val*8+(max (e i) (e j)).val) = false := by
  obtain ⟨π,d,k,hd,hk,root,pivot⟩ := pivot_normalization G connected size
  let a := if d = 2 then decide (G.Adj (π 1) (π 2)) else false
  have hda : a = true → d = 2 := by
    dsimp [a]
    split <;> simp_all
  obtain ⟨i, hd', ha', hk'⟩ := packet_exists ⟨d, by omega⟩ a ⟨k, by omega⟩ hd hda hk
  let H := G.comap π
  have hcard : H.edgeFinset.card = 11 := ((SimpleGraph.Iso.comap π G).card_edgeFinset_eq).trans size
  obtain ⟨⟨bits,count⟩, witnesses, cover⟩ := bank_checked i
  have hfixed (t : Fin 13) : adjAt H t.val ↔ Bit (bank i).fixed t.val := by
    change G.Adj (π (edgeEnds t.val).1) (π (edgeEnds t.val).2) ↔ (bank i).fixed.testBit t.val = true
    rw [bits t, hd', hk', ha']
    unfold pattern
    obtain ⟨h0 | h1, hlt⟩ := fixed_pairs t
    · have hpos : 0 < (edgeEnds t.val).2.val := by
        rw [h0] at hlt
        exact hlt
      have h := root (edgeEnds t.val).2 hpos
      simpa only [h0, if_pos, decide_eq_true_eq] using h
    · rw [h1, if_neg (by decide : (1 : V) ≠ 0)]
      by_cases hh : d = 2 ∧ (edgeEnds t.val).2 = 2
      · rw [if_pos hh, hh.2]
        simp [a, hh.1]
      · have hlo : 1 < (edgeEnds t.val).2.val := by
          rw [h1] at hlt
          exact hlt
        have hgt : d < (edgeEnds t.val).2.val := by
          by_contra! hc
          apply hh
          refine ⟨by omega, Fin.ext ?_⟩
          change (edgeEnds t.val).2.val = 2
          omega
        simpa only [if_neg hh, decide_eq_true_eq, hgt, true_and] using pivot (edgeEnds t.val).2 hgt
  obtain ⟨m, hm, emb, avoid⟩ := packet_cover H hcard (bank i) count hfixed witnesses cover
  refine ⟨m, hm, π.symm.toEmbedding.trans emb, ?_⟩
  intro u v huv
  apply avoid (π.symm u) (π.symm v)
  simpa only [H, SimpleGraph.comap_adj, π.apply_symm_apply] using huv

end OMA.EightVertexCover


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
theorem value8 (ha : ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 → Found 8 36169948434793600 C)
    (hb : ∀ C : SimpleGraph (Fin 15), C.CliqueFree 3 → Found 8 70781333153792 C) :
    Erdos1182.F 8 = 11 := by
  classical
  refine le_antisymm upper8 (Erdos1182.le_F (by decide) ?_)
  intro G gc ge
  obtain ⟨D,sub,eq⟩ := enlarge G ge (by decide)
  rw [edgeNumber] at eq
  obtain ⟨m,hm,e,he⟩ := OMA.EightVertexCover.eight_vertex_cover D (gc.mono sub) eq
  have hm' : m = 36169948434793600 ∨ m = 70781333153792 := by simpa using hm
  apply sufficient (by decide) G gc
  intro C ht
  apply use_pattern G C e (fun i j hij => he i j (sub hij))
  rcases hm' with rfl | rfl
  · exact ha C ht
  · exact hb C ht

end SparseBounds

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

namespace Case8_1
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(0,20),(0,24),(0,28),(4,8),(4,16),(4,24),(4,28),(8,24),(8,28),(12,20),(12,24),(12,28),(16,28),(20,28),(24,28)]
theorem geq : GE = gEdges 8 70781333153792 := by decide +kernel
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
noncomputable def L10_5 : List Nat := [0xf000f00660099009900660360039003900360,0x2a000700660099029100660244019803900160,0x19001900190019001903e603e60019001903e6,0x3001900190019001901e601e60019021803e4]
noncomputable def L10_6 : List Nat := [0x7001900190019001901e601e60218021803e0,0x3000300190019001900e600e60019031803e4,0x7000700190019001900e600e60318031803e0,0x10c020300190019001900e602e20211011801e4,0x12c020300190019021100e602c20211011801e4,0x2a000700190019021100e602c40118031001e0]
noncomputable def L10_7 : List Nat := [0x168020700190211021100e602860118011801e0,0x118020700190019001902e602e60118011801e0,0x2a0007000700190211006602440198039001e0,0xb0008c030300190209024601620111009800e4]
noncomputable def L10_8 : List Nat := [0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0 ++ L10_1 ++ L10_2 ++ L10_3 ++ L10_4 ++ L10_5 ++ L10_6 ++ L10_7 ++ L10_8
noncomputable def L11_0 : List Nat := [0x1990199066606660199019906660666019901990666]
noncomputable def L11_1 : List Nat := [0x30199026602660199019902660266019905980664]
noncomputable def L11_2 : List Nat := [0xb0199026602660199019902660664019905900664]
noncomputable def L11_3 : List Nat := [0xf0199026602660199019902660660059005900660,0x660066006600660799079900660066079907990066]
noncomputable def L11_4 : List Nat := [0x30066006600660399039900660066039907980464,0xb0066006600660399039900660464039907900464,0x1b0066006600660399039904640464039907800464,0x70066006600660399039900660066079807980460,0x30003006600660199019900660066019907980664]
noncomputable def L11_5 : List Nat := [0xb000b006600660199019900660664019907900664,0x20c0403006600660199019900660462059103980264,0x21c0403006600660199019904620462058103980264]
noncomputable def L11_6 : List Nat := [0x70007006600660199019900660066079807980660,0x22c0403006600660199059100660442059103980264,0xf000f006600660199019900660660079007900660]
noncomputable def L11_7 : List Nat := [0x15000b006600660199019904620264058803900660,0x294040b006604620199019904620264050903900264]
noncomputable def L11_8 : List Nat := [0x2a0007006600660199059100660444039807900260,0x30c0403040300660099009900660462049103980364,0x10a0007040500660099009900660464039806900360,0x29010c022300660099059000660642029101980544]
noncomputable def L11_9 : List Nat := [0x130010c060300660099048904460262029101980164]
noncomputable def L11_10 : List Nat := [0x134011c060300660099048906420262068101980164,0x7012c020300660099029100660242069005980560]
noncomputable def L11_11 : List Nat := [0x49012c024300660590029100660602029101980524,0x34002a000700660099068104420244058803900160,0x20c04b0008c030300190209024605620511009800e4]
noncomputable def L11 : List Nat := L11_0 ++ L11_1 ++ L11_2 ++ L11_3 ++ L11_4 ++ L11_5 ++ L11_6 ++ L11_7 ++ L11_8 ++ L11_9 ++ L11_10 ++ L11_11
noncomputable def L12_0 : List Nat := [0x66609990999066606660999099906660666099909990666]
noncomputable def L12_1 : List Nat := [0x199019901990e660e66019901990e660e66019901990e66,0x301990199066606660199019906660666019909980e64]
noncomputable def L12_2 : List Nat := [0x701990199066606660199019906660666099809980e60,0x2701990199066606660199099806660666099809980e40]
noncomputable def L12_3 : List Nat := [0xb01990199066606660199019906660e64019909900e64,0xf01990199066606660199019906660e60099009900e60,0x30003019902660266019901990266026601990d980e64,0xb000b0199026602660199019902660e6401990d900e64,0x40c08030199026602660199019902660a62099105980664,0x41c0803019902660266019901990a620a62098105980664]
noncomputable def L12_4 : List Nat := [0x7000b019902660266019901990266066409980d900e60,0xf000f0199026602660199019902660e600d900d900e60,0x15000b019902660266019901990a620664098805900e60,0x494080b019902660a62019901990a620664090905900664,0x434080b019902660266019909890a420664098905900664,0x33000f019902660266019909880a44066005900d800e40,0x4f0080f019902660a06090909090a060660059005900660]
noncomputable def L12_5 : List Nat := [0x2a8021c0c03006608460199091104620c42058103980264,0x4a80815000b006608460199091104620a44058803900660,0xa10015000b006608460199091804620264058803900e40,0x170294040b00660462019901990c6002640d080b800a60,0x630090a0807040500660099088908460464039806900360,0x6500829090c022300660889059008260642029101980544]
noncomputable def L12_6 : List Nat := [0x2700039090c0223006608890d800c060642029101980544,0x1c00130010c0e0308260819048904460262029101980164]
noncomputable def L12 : List Nat := L12_0 ++ L12_1 ++ L12_2 ++ L12_3 ++ L12_4 ++ L12_5 ++ L12_6
noncomputable def L13_0 : List Nat := [0x666066619991999066606661999199906660666199919990666]
noncomputable def L13_1 : List Nat := [0x3066609990999066606660999099906660666099919981664,0x7066609990999066606660999099906660666199819981660,0x27066609990999066606660999199806660666199819981640,0xf066609990999066606660999099906661660199019901660,0x7806500829090c022300661881158018061602029101980544]
noncomputable def L13 : List Nat := L13_0 ++ L13_1
noncomputable def L14_0 : List Nat := [0x19992666266619991999266626661999199926662666199919992666]
noncomputable def L14 : List Nat := L14_0
noncomputable def L15 : List Nat := []
theorem g15 : AllGood 8 70781333153792 15 15 L15 := allGood_nil _ _ _ _
noncomputable def B14_0 : List Nat := [0x2a6cb15b5a91c256d6a70549b56de152a9409a1c256d66b0549b56de1529a41ab054a759de1526a49d1e256a408b0d347c62f410df17ce0438b41ef410e318ce0437b48c0e347b408c0d347b633410ded7be0438c41f3410e2d8be0437c48b0e347c41f3410ee1b8e0437c4b80e347c4b70e348c40cef8edc38d231033be3b70e348c4033be3b70e348c402ae5169d433be3b70e348c405ae2169d45ae1269d433be3b70e348c406ae2159d46ae1259d46ae1529d433be3b70e348c409ae2156d49ae1256d49ae1526d49a1e256d433be3b70e348c40a9e2156d4a9e1256d4a9e1526d4a91e256d4a61e259d40]
def c14_0 : Holds (lvl 8 14 0 GE L15 L14_0 B14_0 = true) := ⟨by decide +kernel⟩
theorem g14_0 : AllGood 8 70781333153792 15 14 L14_0 :=
  lvl_sound (by norm_num) geq g15 L14_0 B14_0 c14_0.out
theorem g14 : AllGood 8 70781333153792 15 14 L14 := g14_0
noncomputable def B13_0 : List Nat := [0x33be3b70d348c40cef8edc34d23100cef8edc34d231033be3b70d348c400cef8edc34d231033be3b70d348c4033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d231000cef8edc34d231033be3b70d348c4033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d2310033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e24e91f1b80a347c6e2810df17cd043b8408b0a347c62e810df17cd0438b41ee810e318cd0437b48c0d347b408c0a347b632810ded7bd0438c41f2810e2d8bd0437c48b0d347c41f2810ee1b8d0437c4b80d347c4b70d348c4000cef8edc34d231033be3b70d348c4033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d2310033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e18e91f1b80a347c6e2810df17cd043b8408b0a347c62e810df17cd0438b41ee810e318cd0437b48c0d347b408c0a347b632810ded7bd0438c41f2810e2d8bd0437c48b0d347c41f2810ee1b8d0437c4b80d347c4b70d348c40033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e14e91f1b80a347c6e2810df17cd043b8408b0a347c62e810df17cd0438b41ee810e318cd0437b48c0d347b408c0a347b632810ded7bd0438c41f2810e2d8bd0437c48b0d347c41f2810ee1b8d0437c4b80d347c4b70d348c400be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e08e91f1b80a347c6e2810df17cd043b8408b0a347c62e810df17cd0438b41ee810e318cd0437b48c0d347b408c0a347b632810ded7bd0438c41f2810e2d8bd0437c48b0d347c41f2810ee1b8d0437c4b80d347c4b70d348c402e04e91f1b80a347c6e2810df17cd043b8408b0a347c62e810df17cd0438b41ee810e318cd0437b48c0d347b408c0a347b632810ded7bd0438c41f2810e2d8bd0437c48b0d347c41f2810ee1b8d0437c4b80d347c4b70d348c40b70a348c6e028d1f1b8a0437c5f3410ee1022c28d1f18ba0437c5f3410e2d07ba0438c633410ded23034d1ed023028d1ed8ca0437b5ef410e3107ca0438b62f410df122c34d1f107ca043b86e3410df12e034d1f12dc34d2310000cef8edc34d231033be3b70d348c4033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d2310033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e18e51f1b809347c6e2410df17cd043b8408b09347c62e410df17cd0438b41ee410e318cd0437b48c0d347b408c09347b632410ded7bd0438c41f2410e2d8bd0437c48b0d347c41f2410ee1b8d0437c4b80d347c4b70d348c40033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e14e51f1b809347c6e2410df17cd043b8408b09347c62e410df17cd0438b41ee410e318cd0437b48c0d347b408c09347b632410ded7bd0438c41f2410e2d8bd0437c48b0d347c41f2410ee1b8d0437c4b80d347c4b70d348c400be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e08e51f1b809347c6e2410df17cd043b8408b09347c62e410df17cd0438b41ee410e318cd0437b48c0d347b408c09347b632410ded7bd0438c41f2410e2d8bd0437c48b0d347c41f2410ee1b8d0437c4b80d347c4b70d348c402e04e51f1b809347c6e2410df17cd043b8408b09347c62e410df17cd0438b41ee410e318cd0437b48c0d347b408c09347b632410ded7bd0438c41f2410e2d8bd0437c48b0d347c41f2410ee1b8d0437c4b80d347c4b70d348c40b709348c6e024d1f1b890437c5f3410ee1022c24d1f18b90437c5f3410e2d07b90438c633410ded23034d1ed023024d1ed8c90437b5ef410e3107c90438b62f410df122c34d1f107c9043b86e3410df12e034d1f12dc34d23100033be3b70d348c40be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23100be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e14d91f1b806347c6e1810df17cd043b8408b06347c62d810df17cd0438b41ed810e318cd0437b48c0d347b408c06347b631810ded7bd0438c41f1810e2d8bd0437c48b0d347c41f1810ee1b8d0437c4b80d347c4b70d348c400be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e08d91f1b806347c6e1810df17cd043b8408b06347c62d810df17cd0438b41ed810e318cd0437b48c0d347b408c06347b631810ded7bd0438c41f1810e2d8bd0437c48b0d347c41f1810ee1b8d0437c4b80d347c4b70d348c402e04d91f1b806347c6e1810df17cd043b8408b06347c62d810df17cd0438b41ed810e318cd0437b48c0d347b408c06347b631810ded7bd0438c41f1810e2d8bd0437c48b0d347c41f1810ee1b8d0437c4b80d347c4b70d348c40b706348c6e018d1f1b860437c5f3410ee1022c18d1f18b60437c5f3410e2d07b60438c633410ded23034d1ed023018d1ed8c60437b5ef410e3107c60438b62f410df122c34d1f107c6043b86e3410df12e034d1f12dc34d231000be37e3034d1ed0237e2c34d1f107ee034d1f12dc34d23102e08d51f1b805347c6e1410df17cd043b8408b05347c62d410df17cd0438b41ed410e318cd0437b48c0d347b408c05347b631410ded7bd0438c41f1410e2d8bd0437c48b0d347c41f1410ee1b8d0437c4b80d347c4b70d348c402e04d51f1b805347c6e1410df17cd043b8408b05347c62d410df17cd0438b41ed410e318cd0437b48c0d347b408c05347b631410ded7bd0438c41f1410e2d8bd0437c48b0d347c41f1410ee1b8d0437c4b80d347c4b70d348c40b705348c6e014d1f1b850437c5f3410ee1022c14d1f18b50437c5f3410e2d07b50438c633410ded23034d1ed023014d1ed8c50437b5ef410e3107c50438b62f410df122c34d1f107c5043b86e3410df12e034d1f12dc34d231002e04c91f1b802347c6e0810df17cd043b8408b02347c62c810df17cd0438b41ec810e318cd0437b48c0d347b408c02347b630810ded7bd0438c41f0810e2d8bd0437c48b0d347c41f0810ee1b8d0437c4b80d347c4b70d348c40b702348c6e008d1f1b820437c5f3410ee1022c08d1f18b20437c5f3410e2d07b20438c633410ded23034d1ed023008d1ed8c20437b5ef410e3107c20438b62f410df122c34d1f107c2043b86e3410df12e034d1f12dc34d23100b701348c6e004d1f1b810437c5f3410ee1022c04d1f18b10437c5f3410e2d07b10438c633410ded23034d1ed023004d1ed8c10437b5ef410e3107c10438b62f410df122c34d1f107c1043b86e3410df12e034d1f12dc34d2310372ea61d950c842000]
def c13_0 : Holds (lvl 8 13 0 GE L14 L13_0 B13_0 = true) := ⟨by decide +kernel⟩
theorem g13_0 : AllGood 8 70781333153792 15 13 L13_0 :=
  lvl_sound (by norm_num) geq g14 L13_0 B13_0 c13_0.out
noncomputable def B13_1 : List Nat := [0x2586c9729691b25ca5646c9b296cd152a9406a1b25c95686c9b256cd1529a41686ca7199cd1526a49c1d256a40cf338d407cb43348d307cb44cd0378b43378d304cb47cd0348b47cd0438b43387d304cb48cd0347b48cd0437b48c0d347b40,0x2586c9729691b25ca5646c9b296a1d2c59406a1b25c95686c9b25691d2c5a41686ca719961d2c5a4951d2c6a40ae76e5474b1a902b9db951d2c6a4038d407cb42b9db951d2c6a4048d307cb44cd0378b42b9db951d2c6a4078d304cb47cd0348b47cd0438b42b9db951d2c6a4087d304cb48cd0347b48cd0437b48c0d347b40,0x25ac7096969b1c25a4a806da5565dc21a9462dc51a9406ab1c2594a82c5a5565dc219a462dc519a40a82c659595dc216a492dc516a421b609a56577085a925470b5a900ae76d7951c2d6a402b9db5e5470b5a900380d47cb42b9db5e5470b5a900480d37cb44cd0378b42b9db5e5470b5a900780d34cb47cd0348b47cd0438b42b9db5e5470b5a900870d34cb48cd0347b48cd0437b48c0d347b40,0x2586c9729691b25ca5646c9b296a1d2c59406a1b25c95686c9b25691d2c5a41686ca719961d2c5a4951d2c6a407c03ba485f00ee5217c03b64865474b1a9033480d37cb448d30c7b448d03c7b433780d34cb478d30c4b478d03c4b4780d3c4b433870d34cb487d30c4b487d03c4b4870d3c4b4840d3c7b40,0x2e8085e31b928107c5b4e5b1c75290b810247c65c5b3529005ee0408df17b9a028c4d5e034ad02e0408df1385d207b4dc96342d02e0408df17b9a028c4e015f4ad0b810237c4e140b5ed00ba02178c6e4a041f1a72d819c6a609f4712a4a075f101ee680a31b8d0217c6c9c234710b81d207c6dc8634310b71d028c6e005f4b12e040b5f100]
def c13_1 : Holds (lvl 8 13 0 GE L14 L13_1 B13_1 = true) := ⟨by decide +kernel⟩
theorem g13_1 : AllGood 8 70781333153792 15 13 L13_1 :=
  lvl_sound (by norm_num) geq g14 L13_1 B13_1 c13_1.out
theorem g13 : AllGood 8 70781333153792 15 13 L13 := (allGood_append g13_0 g13_1)
noncomputable def B12_0 : List Nat := [0x9e79e78e38e3c0123b9a78564900004f3cefbefbf80256734f0ac92000279d34d34f0049ee68e1952400139e79e7e00945cd39b2a48000c30c3c2039a8b564719005f7de18d36f4470a28e02fbc31a6dca8e1451c178634d992bc50a380c9ab312785647600959cd43b2a280000bef8df4cf0c318ade68e1451c0005f1be99e1863159cabc50a3800237d33c30c91b3a2875647000db6db782085476d2f0b2006db6f041288eda5e164036de00b3d951c4aa481bc0168b2a7395491840f3476ac9032c016b32a87954500005f1be99e1863159acbc50a3800237d33c30c91b32a875647000baebaf82085506d2f6b2005d75f04128a0da5ed6402ebe00b3dc91c52a4817c0168b9273a5491840f3506ac9632c016b39287a54500011be99e18648dc129bd3238002cb2cbc1042a8b693759001659782094516d26eb200b2f041daa2ca4d16405e083cd45b11a2c8c2079a8b563419600b59cd4392a2800071c71f0410aa2da5cd640038e3e0825145b4b9ac801c7c1076a8b29435900f820f3516c486b23081e6a2d590c65804d6f3506a28a002baeb06c89ab4257317015d60d9144f72a862e0ac1b2255d06acc9c036450bd92a1cbb0420a5d296cd94015d60d9054e92b662e0ac1b2165ec690c9c03640d3a12d9cbb042249ee950d940560d904b6f34862e01b2049ee950e5d821134f64a86ca006c825b41a7397608434dbd121aa8c10869b4a57325600ca3d145ab19800002fbe37d33c30c26b89a37514700017c6fa6786184d672b0f428e0008df4cf0c3066ce89e1591c0036db6de0a0149db53c2c801b6dbc140923b6a785900db780c2f054772a9206f01462ca9ce592461204d1dab3c0cb0186cca9e2551400017c6fa6786184d66b30f428e0008df4cf0c3066cca9e1591c002ebaebe0a014c1b53dac80175d7c14092836a7b5900baf80c2f124774a9205f01462e49ce992461204d41ab3d8cb0186ce49e2951400046fa678618336e4a714c8e000b2cb2f0500a62da8dd64005965e0a04945b51bac802cbc170698b2a345901782813516c46eb2309026a2d58dc6580c36734f04a8a0001c71c7c140298b6a7359000e38f82812516d4e6b20071f05c1a62ca90d6403e0a04d45b139ac8c2409a8b56731960295bcd41b0a28009e79c19f26ad0960c5c04f3833e5145caa18b827067c95841ab32700cf943164a872ec1702984a5b365004f3833e15424ad98b827067c598b1a432700cf835084b672ec170928ba54365013833e12dc4d218b8067c128ba5439760b84d4592a1b28019f096d06a0e5d82e0d3714486aa305c1a6d2960c9580c28f4516b26600002f8df4cf0c3096cda5e2851c0011be99e1860959cd3c2b238005d75d7c1472a03698b59002ebaf828f2406d516b20175f01a5e048ee95240be02b458939d4a48c2479a03568b196034d98943d2a280008df4cf0c304ade54e2991c00165965e0a39505b49c2c800b2cbc147920b6a38590059782f0d2165468b202f051e682d88e1646123cd05ab1c0cb01a6cc6a1c951400038e38f828e5416d306b2001c71f051e482daa0d6400e3e0bc34859521ac807c1479a0b6283591848f3416ad0632c056b72a839145000db6d833c4d6212d98b806db067891c4a5b3270360cf125883566ae019e2472c950e9d82f04c094b672a006db06781ac495b3270360cf053963486ae019e0671096ce9d82f0c4174a872a01b067812cb9a435700cf025972a874ec178690425b3a50033c12e20d59cbb05e1582e890e5460bc348252d992b01a51c4a2d68cc00011be99e186095bac9c53238002cb2cbc1472a80693b590016597828f2500d476b200b2f062da500a8dd6405e0a3cd40311dac8c2479a80563b196034d9d0bc12a2800071c71f051caa01a6cd640038e3e0a3c9403559ac801c7c18b69402a735900f828f3500c566b23091e6a015acc6580ad6f2507428a00175d706789abc25431700bae0cf123794a864e05c19e249306acd5c033c48de12a1d3b05e0990296ce5400bae0cf035792a864e05c19e0a6f0690d5c033c0ca612d9d3b05e18ac2950e5402e0cf025793486ae019e04af2550e9d82f0d3604a874a0067825bc1a439760bc2b585121ca8c17869b0a543256034a3d0c5a91980001c71c7c1472a8b690359000e38f828f2516d406b20071f051e6a2c980d6403e0a3cd45b101ac8c2479a8b560319602b5bcd4190a28002cb2c19e26ad04b0d5c0165833c48da5161ab80b067891b42ac35700cf12b6825874ec17829b4a5036500165833c0d5a4961ab80b06781ab429c35700cf053682b874ec17862b4a50395005833c095a4d61ab8067825b491c3a760bc34da1281d28019e096d0670e9d82f0d3694406aa305e1a6d2940c9580d28f45162a660001c71c19e26ad094f05c00e384bc5125b29e0b807067895432abc17012f142964a78cec1782943a6b055000e384bc1521b2de0b8070678594b2a3c17012f034864b78cec178924ba63055003833c12d9cd260b80978124ba53c6760bc4d2593182a8025e096cc69319d82f0d3674480aa309e1a6ce95005580d28f4516a266000051c970da62e840015cedae58e028e4b86d31742000ae76d72c7014725c3698ba100015cedae58e028e4b86d317420009db5cb1c07226ad195cc9c0036b96380be4d5a32c19380172c701789ac465b3270058e02f13578ca864e01c05e26ad18b0d5c013c4d59b2a60b8051c970da62e8400015cedae58e028e4b86d317420009db5cb1c0721a5ed690c9c0036b96380be34c5ad219380172c7017869cb2a43570058e02f0d3785486ae01c05e26ad09b0d5c013c34a5ad1e0b8051c970da62e840004edae58e0391356e4a86ce001b5cb1c05f26ae0950d9c00b96380bc34e592a1d3802c7017869bc2543a700e02f0d3684b874e005e26acc95319c028e4b86d317420007df7dfc712039a8b5649003efbf8c08247734f0b201f7f18104a0e69ed640fe3020945cd1bac8c604128b9a73596284093dd4a1b28007df7f190048eea5e16403efe3200941d4bdac81fc640128ba9375918c80251752e6b2c570128ba94365003efe3238901cd45ac81fc647120b9a385918c8e24173506b2c578120ba6439500fe32389404d1dac8c64712809ab35962bc09585321ca83191c4a2e680d658af025694c072a319e0492ea4c154028e4b86d3174200002b9db5cb1c051c970da62e840013b6b96380e432ba4d59938006d72c7017c65849ab327002e58e02f0c5893566ae00b1c05e189326acd5c0380bc495a3561ab8027865439abc1700a392e1b4c5d080009db5cb1c072289ed950e5c0036b96380be5145b2a1cb80172c7017892cb6543a70058e02f12578ca874e01c05e196d24b0e9c00bc5125ca9e338051c970da62e840009a69a78e24113476ca92004d34f1c582ca8e255240269e38b05c91c52a4813c6071a8b29345918c0e35165286b2c5081a7b2943650009a69e3a885951c4b24804d3c7510b9238a6490278c803516526eb2319006a2ca5cd658ae035165286ca004d3c7560b1238a9490278c8e34165270b23191c682ca60d658af032084d674a013c68b19702a345918d1632e05486b2c57819b02643a5063238d459481acb15e066d0980e94633c0d2594982a8051c970da62e8400013b6b96380e44aba1559b38006d72c7017c95842ab367002e58e02f0cb8855672e00b1c05e196f0a90e5c0380bc32da14e1d38027895431abc6700a392e1b4c5d08000f3cf3f1c482e6a0d95240079e7e38a859541cb24803cfc7150b9283a64901f8c083517246eb2318106a2e49cd658a1032e94566ca000f3cfc751082ab396490079f8ea21125674c9203f1900662e88dd6463200cc5d139acb15c066128acd940079f8eac162507529203f191c682e48e16463238d05c941acb15e058128ace5401f8c8e35012476b23191c6a024acd658af02c8145672a0c6471a8b92035962bc0cda5101b28c6781943a2b05500a392e1b4c5d080000c30c3c7123b9a48560900061878c085476b2f0320030f1810aa0d65ec6401e3021545ac9b8c8c6042a8b597319628414ba53598a8000c30f1900a4ed69e0640061e32014c1ad3d8c803c640298b5a371918c805316b4e632c5702984a6b31500061e3239501acc58c803c6472a0b59381918c8e5416b30632c5781904a6b325001e32395402c9d8c8c6472a8059b31962bc0cd853219283191caa2d640c658af033694c064a319e0a50e96c054028e4b86d317420008e38c11a71e88e146dc04718234e3951c28db8230469c32578a1b7009358624f0ad6ec412039a8765b500471823163cd1c28db8230462c39578a1b70092387450ead6ec416032a8795b5011823161acbc50db80491c32a8756b7620b01c943d2da8012472094de9add882c07350e4b6a310981e6a0d46d58a102c8734f64600238c109b2268dd46dc11821361cac3d0db80419c3a27856b7623081953c4ada808c109b0d661e86dc020ce1953c2b5bb11840e49e296d4008338e4a714d6ec461039a7825b5188a40f3506c36ac57016439a8b230046084b86d2f1436e0104b0e69e15add88d206250f4b6a00412c79538a6b76234818d4392da8c456072a8391b56234838945d299800412c75938a6b7623481d0bc12da8c456079283a1b5623483a8c5d1198311581e6a0c86d588d20ea5163466311a41d4a2e84cc028e4b86d3174200000ae76d72c7014725c3698ba10004edae58e0390acf734864e001b5cb1c05f15a2e690c9c00b96380bc1365cd21ab802c7017826bc9a435700e02f05568d386ae009e1592e68f05c028e4b86d31742000276d72c701c82a7465b397000dae58e02f85508cb672e005cb1c05e0a71196ce9c016380bc14a632d9d3807017826b495c3a7002f054872b78ce014725c3698ba1000269a69e389404d1db2a480134d3c716802a3b9549009a78e2d0124774a9204f181e462ca8d1646303c8c59521acb142245eca90d9400269a78ea30054772c920134f1d460248ee992409e32048c5951bac8c640918b2a735962b848c59521b280134f1d5a0048eea52409e323c885951c2c8c647910b2a835962bc308214d9d2804f1a2e4500a8dd646345c8a01539acb15e186c0a50e9418c8f23165406b2c57861b42903a518cf122965460aa014725c3698ba100004edae58e0390b2f65486ce001b5cb1c05f1662ca90d9c00b96380bc13622d59cb802c7017826bc5a439700e02f04d68b3874e009e1652c68f19c028e4b86d317420003cf3cfc712b09a836549001e79f8e2b6055072c9200f3f1c56c24a0e992407e30250c5c91bac8c604a18b927359628448bdd121b28003cf3f1d4600aace592401e7e3a8c04959d32480fc640918ba2375918c81231744e6b2c570918ba24365001e7e3ab400959d4a480fc647910ba2385918c8f22174506b2c578610ba24395007e323c8c0511dac8c6479180a2b35962bc30d85121ca83191e462e880d658af0c36944072a319e2452e88c154028e4b86d31742000030c30f1c4ace69215824001861e302511dacbc0c800c3c604a283597b190078c094516b26e32318128a2d65cc658a1124f74c862a00030c3c640923b5a7819001878c812506b4f63200f19024a2d68dc6463204945ad398cb15c24a2e990c54001878c8f2406b5163200f191e482d68e0646323c905ad418cb15e18412a6cc940078c8f2500b476323191e4a016acc658af0c36152864a0c647928b5a031962bc30da5481928c678924ba5301500a392e1b4c5d08001f7df0469bca238517700fbe08d3785470a2ee07c11a6f095e284dc024d5e093c2b1bb104ac26a1d94d400fbe08c5793470a2ee07c118af255e284dc0248de5143ab1bb105ac0aa1e54d403e08c578b2f1426e01246f0aa1d58dd882d61250f4a6a00491bc2537a687620b584d43929a8c426b09a835175628430a5cd39918007df0426bc9a37518703e084d792b0f426e01066f289e158dd88c36054f12a6a01f0426bc5987a137008337854f0ac6ec461b09278a5350020cde129c533bb1186c269e094d46229584d41b0bab15c1852e6a0c8c00f8212de34bc509b80412bc9a7856376234d80943d29a80104af254e299dd88d360350e4a6a3115ac0aa0e45d588d2e035164a6600104af164e299dd88d36142f04a6a3115ac24a0e85d588d2e0a31654660c456b09a8321756234b82d4589198c469705a8b213300a392e1b4c5d0800009db5cb1c072096d269cd9c0036b96380be12da4d41b380172c7017825c49ab3670058e02f04b793486ce01c05e096d1a70e9c00bc12da4d1e338051c970da62e8400079e79f8e25173406ac92003cf3f1c5a2ca80d652401e7e38b45c901ad2480fc6079a8b12345918c0f35162486b2c5089a7b12436500079e7e3a8c59501b4a4803cfc7518b92036a4901f8c813516246eb2319026a2c49cd658ae135162486ca003cfc7568b12039a4901f8c8f34162470b23191e682c4a0d658af0d20825674a00fc6479a80123b5918c8f35002566b2c57869b01243a506323cd458901acb15e1a6d0480e94633c4d2589182a8051c970da62e84000061861e38925cd1c328480030c3c7164b2a389509001878e2c9724714a1200f181d6a2ca4d0646303ad4594a18cb142269ec990c5400061878ec29054772a120030f1d852248ee942401e3382cc5951a0c8c670598b2a431962b84d4593218a80030f1da52048ee942401e33c2c85951a0c8c678590b2a431962bc348215598a800f162da5c0a8d06462c5b4b815218cb15e1a6c0a90c5418c8f35164a0632c57869b41a032518cf134964a602a014725c3698ba1000269a608d36f4590a26e0134c11a6dcab2144dc098234d992e450bb8049ab312c85677620959cd03b2c280134c118ade6b2144dc09823159cae450bb80491b3a2c75687620b599503cac2804c118acd672285dc0248d99563ab43b105ace481e961400923704b8f4c6ec416b39a0725851884d6f3406a30ac508694b1a73230009a6084d71358ea26e04c109ace571e861c020cd9d1642b3bb1186cca82255d4026084d66b38f430e01066ccab2159dd88c36724114aea00419b725c8a6376230d9cd0412ba8c452b79a03618562b834a58d419180130425b369c8a17700825673590aceec469b31207a585002095bcae4531bb11a6cc681c9614622b5b9501c8c2b15e1a42c690c8c002095bace4531bb11a6ce842095d4622b5bc901d0c2b15e1a5006acc8c188ad6f3406430ac469785a0b1233188d2f0b4164266014725c3698ba10000061861e38945cd21b28480030c3c7168b2a439509001878e2d1724874a1200f181e6a2d48d0646303cd45a9218cb1421a6d289cc5400061878ea31654872c120030f1d462e490e982401e3204d45a91b8c8c6409a8b52731962b834da51418a80030f1d5a2c490ea42401e323cd05a91c0c8c6479a0b52831962bc348251598a800f191e6a0148ec646323cd4029598cb15e1a6c2890c54197530eca864212c57869b4a1032518af0d36944602a014725c3698ba10001e79e08d36f4478a30e00f3c11a6dca8f1461c078234d992be50c38049ab3127c5687620959cd4032ba800f3c118ade68f1461c07823159cabe50c380491b3a28c5677620b5995404aba803c118acd65f2861c0248d995462b3bb105ace4a0295d400923704a794ceec416b39a8025751884d6f3500a26ac504a678913b2300079e084d713478a2ee03c109ace563285dc020cd9d13e2b43b1186cca9c2561401e084d66b31942ee01066cca9f15a1d88c36724e14b0a00419b7253ca6876230d9cd3812c28c452b79a8061356298533c48a591800f0425b3697ca187008256734f8ad0ec469b31280a575002095bca9e5343b11a6cc6a0095d4622b5b9540489ab14d2982245ec8c002095bac9e5343b11a6ce85c09614622b5bc940509ab14d299c2462c8c188ad6f3500426ac425b769801a331884b6ed3014266014725c3698ba1000018618234dbd11c28e3800c30469b72a3851c700608d3664af1438e0126acc49e15b1d882567350eca0a000c30462b79a3851c700608c5672af1438e01246ce8a1d5b1d882d66550f2a0a0030462b35978a1c70092366550ead8ec416b39287a50500248dc129bd363b105ace6a1c941462135bcd41a882b0c651e962c980c0006182135c4d1ba8e38030426b39587a1c7008336744f0ad8ec461b32a789505001821359acc3d0e380419b32a7856c76230d9c93c5282801066dc94e29b1d88c36734f04a0a3114ade6a0d841586c28f4b165206000c1096cda5e2871c020959cd3c2b63b11a6cc4a1e9414008256f2a714d8ec469b31a872505188ad6e5507220ac36947158b2a030197530eca86420ec469b3a1782505188ad6f2507420ac36947a18b2503065d4c3b2a19082b0da51e962c480c65d4c3b2a190818051c970da62e8400197530eca864202000]
def c12_0 : Holds (lvl 8 12 3 GE L13 L12_0 B12_0 = true) := ⟨by decide +kernel⟩
theorem g12_0 : AllGood 8 70781333153792 15 12 L12_0 :=
  lvl_sound (by norm_num) geq g13 L12_0 B12_0 c12_0.out
noncomputable def B12_1 : List Nat := [0x17d73d30e12cda05f5cf4c384b36805f5cf4c384b36817d73d30e12cda005f5cf4c384b36817d73d30e12cda017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b368005f5cf4c384b36817d73d30e12cda017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b368017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36804edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36814c304b36d48c12b5b5302a4d6b5e0a954a04d0c12b5b3502a4d6b5e0a94d20d502a536cde0a93524d8e12b5204d8c12b533702a4d4b560a94da0d702a534cd60a935a4d0e12b5a0d702a552d4e0a935a548e12b5a530e12cda0005f5cf4c384b36817d73d30e12cda017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b368017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36804edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36814c2e4b36d48b92b5b52e2a4d6b5e0a954a04d0b92b5b34e2a4d6b5e0a94d20d4e2a536cde0a93524d8e12b5204d8b92b5336e2a4d4b560a94da0d6e2a534cd60a935a4d0e12b5a0d6e2a552d4e0a935a548e12b5a530e12cda0017d73d30e12cda04edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36804edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36814c284b36d48a12b5b5282a4d6b5e0a954a04d0a12b5b3482a4d6b5e0a94d20d482a536cde0a93524d8e12b5204d8a12b533682a4d4b560a94da0d682a534cd60a935a4d0e12b5a0d682a552d4e0a935a548e12b5a530e12cda004edaed782a55280daed782a53482f3782a4d4936384ad480daed582a53682f3582a4d6934384ad682f5382a4d6952384ad694c384b36814c264b36d48992b5b5262a4d6b5e0a954a04d0992b5b3462a4d6b5e0a94d20d462a536cde0a93524d8e12b5204d8992b533662a4d4b560a94da0d662a534cd60a935a4d0e12b5a0d662a552d4e0a935a548e12b5a530e12cda014c204b36d48812b5b5202a4d6b5e0a954a04d0812b5b3402a4d6b5e0a94d20d402a536cde0a93524d8e12b5204d8812b533602a4d4b560a94da0d602a534cd60a935a4d0e12b5a0d602a552d4e0a935a548e12b5a530e12cda009a392e034c5d0800,0x5f78f5cf2d842b7480178f5cf2d842b7480573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add200178f5cf2d842b7480573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add200573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add2017df7cb0e12dd205f7df2c384b74812c304b74b48c12dd2d5842b728350c12dcad3842b7492d842b74800178f5cf2d842b7480573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add200573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add2017df7cb0e12dd205f7df2c384b74812c2e4b74b48b92dd2d5842b728350b92dcad3842b7492d842b74800573b736384ad4817df7cd8e12b5205f7b5610adca17b4e10add24b610add2017df7cb0e12dd205f7df2c384b74812c284b74b48a12dd2d5842b728350a12dcad3842b7492d842b748017df7cb0e12dd205f7df2c384b74812c264b74b48992dd2d5842b728350992dcad3842b7492d842b74805f7df36384ad4817ded4384b7285ed2384b7492c384b7480268e4b80d317421c7869b3a54025078d28f4516a206000]
def c12_1 : Holds (lvl 8 12 3 GE L13 L12_1 B12_1 = true) := ⟨by decide +kernel⟩
theorem g12_1 : AllGood 8 70781333153792 15 12 L12_1 :=
  lvl_sound (by norm_num) geq g13 L12_1 B12_1 c12_1.out
noncomputable def B12_2 : List Nat := [0x2b9db951c2b6a40ae76e5470ada900b1eb1a05c692400ae76e5470ada900b1eb1a05c692402fae7961c25ba40701b23485ec828d217b20934865b086d6901ec428d217b10934865b04ad6909b72856a464171a89068171a49000ae76e5470ada900b1eb1a05c692402fae7961c25ba40401b237852c828de14b20937865b086d69012c428de14b10937865b04ad6909b42856a464171a89068171a49002fae7961c25ba40301b24784ec8291e13b20947865b086d6900ec4291e13b10947865b04ad6909b32856a464171a89068171a4900befbe5470ada902fbda87096e50bda47096e92587096e902fbef96c215ba40bef96c125ba42586096e91905c6a241a05c69240961825ba5a46096e96a1c25b941a86096e5691c25ba4961c25ba4000ae76e5470ada900b1eb1a05c692402fae7961c25ba40401b238752c828e1d4b20938765b086d69012c428e1d4b10938765b04ad6909b42756a464171a89068171a49002fae7961c25ba40301b24874ec82921d3b20948765b086d6900ec42921d3b10948765b04ad6909b32756a464171a89068171a4900befbe5470ada902fbda87096e50bda47096e92587096e902fbef96c215ba40bef96c125ba42585c96e91905c6a241a05c69240961725ba5a45c96e96a1c25b941a85c96e5691c25ba4961c25ba4002fae7961c25ba40301b27844ec829e113b20978465b086d6900ec429e113b10978465b04ad6909b32456a464171a89068171a4900befbe5470ada902fbda87096e50bda47096e92587096e902fbef96c215ba40bef96c125ba42585096e91905c6a241a05c69240961425ba5a45096e96a1c25b941a85096e5691c25ba4961c25ba400befbe5470ada902fbda87096e50bda47096e92587096e902fbef96c215ba40bef96c125ba42584c96e91905c6a241a05c69240961325ba5a44c96e96a1c25b941a84c96e5691c25ba4961c25ba40030c36a1c2b59400c3691c2b5a403961c2b5a4951c2b6a4096012b5a5a404ad696a1c25b941a804ad65691c25ba4961c25ba40bc71e1a6ce9500940e3c34d9d282128711e6a2d580ca4078ad6f3508420a000,0x15cedaf2a3658d480573b6bca8d96352015cf2d8364b480573b6bca8d96352015cf2d8364b4801861872a3658d4802e590e304d2a04b40d92d2d30364b4b560d92ca0d50364b2b4e0d92d24b60d92d200573b6bca8d96352015cf2d8364b4801861872a3658d4802e590e304d2a04b40d92d2d30364b4b560d92ca0d50364b2b4e0d92d24b60d92d2001861872a3658d4802e590e304d2a04b40d92d2d30364b4b560d92ca0d50364b2b4e0d92d24b60d92d20061877ca8d96352017de2b8c134485e258c134a8438c134a80186d58364b2806d38364b492d8364b484b40d92d2d30364b4b560d92ca0d50364b2b4e0d92d24b60d92d2000573b6bca8d96352015cf2d8364b4801861872a3658d4802e590e304d2a04b38d92d2d2e364b4b560d92ca0d4e364b2b4e0d92d24b60d92d2001861872a3658d4802e590e304d2a04b38d92d2d2e364b4b560d92ca0d4e364b2b4e0d92d24b60d92d20061877ca8d96352017de2b8c134485e258c134a8438c134a80186d58364b2806d38364b492d8364b484b38d92d2d2e364b4b560d92ca0d4e364b2b4e0d92d24b60d92d20001861872a3658d4802e590e304d2a04b20d92d2d28364b4b560d92ca0d48364b2b4e0d92d24b60d92d20061877ca8d96352017de2b8c134485e258c134a8438c134a80186d58364b2806d38364b492d8364b484b20d92d2d28364b4b560d92ca0d48364b2b4e0d92d24b60d92d200061877ca8d96352017de2b8c134485e258c134a8438c134a80186d58364b2806d38364b492d8364b484b18d92d2d26364b4b560d92ca0d46364b2b4e0d92d24b60d92d2001861b165a8d4a0061b165a8cd201c965a8b524a8e15b532a3658d48015030cdaa340c536a8ae304d120340cb364896304d2a10e304d2a04a8589352ca162534b560d92ca0ca162552b4e0d92d24b60d92d2060256eb2914d8e000]
def c12_2 : Holds (lvl 8 12 3 GE L13 L12_2 B12_2 = true) := ⟨by decide +kernel⟩
theorem g12_2 : AllGood 8 70781333153792 15 12 L12_2 :=
  lvl_sound (by norm_num) geq g13 L12_2 B12_2 c12_2.out
noncomputable def B12_3 : List Nat := [0x5f5cedcd8e12b52015cedcd8e12b5200f5cf2d842b748015cedcd8e12b520573b736384ad480573b736384ad48038e3cd8e12b52054b942b5b4ce50b36b5610adca12ce50b56b4e10add24b610add20015cedcd8e12b520573b736384ad480573b736384ad48038e3cd8e12b52054a142b5b4c850b36b5610adca12c850b56b4e10add24b610add2005f5cf2c384b74817df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd2017df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd200e38f36384ad4817ded4384b7285ed2384b7492c384b74812c304b74b48c12dd2d5842b728350c12dcad3842b7492d842b7480015cedcd8e12b520573b736384ad480573b736384ad48038e3cd8e12b52054a13ab5b4c84eb36b5610adca12c84eb56b4e10add24b610add2005f5cf2c384b74817df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd2017df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd200e38f36384ad4817ded4384b7285ed2384b7492c384b74812c2e4b74b48b92dd2d5842b728350b92dcad3842b7492d842b748005f5cf2c384b74817df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd2017df7cd8e12b5205f7b50e12dca17b48e12dd24b0e12dd200e38f36384ad4817ded4384b7285ed2384b7492c384b74812c284b74b48a12dd2d5842b728350a12dcad3842b7492d842b748017df7b50e12dca17b48e12dd24b0e12dd205f7ded782a552817ded782a53485f3782a4d4936384ad4812c642b74b4990add2d4384b72835190adcad2384b7492c384b74805f7ded782a552817ded782a53485f3782a4d4936384ad4812c042b74b4810add2d4384b72835010adcad2384b7492c384b7480268e4b80d31742607825b31a4c970b8f0d36744802a000,0xae76e5470ada902fae7961c25ba403cf3e5470ada902b9e587096e9000c30e5470ada902b9e587096e90020709d0d082c174366dca15a91935c6a241a35c6924002fae7961c25ba403cf3e5470ada902b9e587096e9000c30e5470ada902b9e587096e900207091cd082c147366d0a15a91935c6a241a35c692400beb9e587096e9006814da49190536a245814e689951c2b6a401a05369246414da89961c25ba40068d41a49193506a2458d42689951c2b6a401a350692464d41a89961c25ba40081c24734306091cd2586096e9691825ba5a87096e506a1825b95a47096e92587096e90002fae7961c25ba403cf3e5470ada902b9e587096e9000c30e5470ada902b9e587096e9001c70920d0821c47366d09d5a91935c6a241a35c692400beb9e587096e9006814da49190536a245814e689951c2b6a401a05369246414da89961c25ba40068d41a49193506a2458d42689951c2b6a401a350692464d41a89961c25ba40071c24834305c920d2585c96e9691725ba5a87096e506a1725b95a47096e92587096e9000beb9e587096e9006814da49190536a245814e689951c2b6a401a05369246414da89961c25ba40068d41a49193506a2458d42689951c2b6a401a350692464d41a89961c25ba40041c2783430509e0d2585096e9691425ba5a87096e506a1425b95a47096e92587096e9002fbef951c2b6a402105369a48414daa5961c25ba401a05369246414da89160539a265470ada9006814da49190536a26587096e9001a350692464d41a89163509a265470ada90068d41a49193506a26587096e9004d1c9701a62e8418482f06818284f068b88f3516c40632000,0x2baeb7b0c3a4840aeb5bc12a6942b6bc12a5946b1c2a594074130ab851c4c2ae148c30ab741204c2add47c30ab8474c30ab84065021ab9558086ae559c21ab64164086ad956c21ab9465c21ab942a5ca15ada982756b5d30c2ae108df74c30ab8409b146ae515b086ae5197086ae500,0x279e7bdd028f2e10059321ab64a4d46ad95bc12a6940a4d86ad56bc12a5946b1c2a59401e76d97086ae501d286c0e19db65c21ab94011e86c0e19db65c21ab94048acb307412286c0dd9db65c21ab94047acb308474acb308401e76d97086ae501d286c0e19db65c21ab94011e86c0e19db65c21ab94048acb037412286c0dd9db65c21ab94047acb038474acb0384079db65c21ab94074a1b0386a5519e2da672859b597086ae50047a1b0386a55d922da672859b597086ae50122b2c0dd048a1b0376a56191eda682759b597086ae5011eb2c0e11d2b2c0e100,0x1ee8e41214ba3907867483cab074480cba37404ba3908767473cab084470cba38427743cab084740cba38473bc0a48408df4dcef02921003be37dee8d3021000fae37deac130e1005ab1932656e8a40595ba2819656e89c659740cba384002f562ca1b94562cab194561cba2942f652ca1b94652cab194651cba29462bc1a5940,0x1eac24d219e74ba3907846d0a15a54937268a524dc96295ba29c16400273ba4907846cca15a53947268a4e51c96295ba29c16400382ca074409e74ba3908746d09d5a54938267a524e095e95ba29c16400273ba4908746cc9d5a53948267a4e52095e95ba29c16400372ca08440a8c515a574bc0a38473bc0a48408df4dcef029210237dc32acd210032cb2dd0eeb021004cf3ac02784405ba2901656e8a06595ba271965c2eb0d21000bac561cba294562ca1b94562cab1940bac651cba294652ca1b94652cab19462bc1a5940]
def c12_3 : Holds (lvl 8 12 3 GE L13 L12_3 B12_3 = true) := ⟨by decide +kernel⟩
theorem g12_3 : AllGood 8 70781333153792 15 12 L12_3 :=
  lvl_sound (by norm_num) geq g13 L12_3 B12_3 c12_3.out
noncomputable def B12_4 : List Nat := [0x2a5519e2da957648b6748c30ab744bc03a8740a958647b6747c30ab844bc03a7842774c30ab847bc03a4847b0c3a48408df4dec30e92100f5a012b96637def00e9210016804ae598df74c30ab8405a012b9656c48e699a849756b69d2615ad7bc03a484002f5a1c26b9456c21ba945ac12b6942f6a1c25b9465c21ba946ac12b5946a1c2b5940,0x2a5519e2da957648b6748acb307448acb03740a958647b6747acb308447acb03842774acb308474acb0384bdd028f2e11d28ef0211d282f0e100beb8dfac64978b401668ec49959a0b126637dd2b2c0e1001668ec49959a0b126637dd2b2c0e10059a3b12656682c499a849756b69d2615ad74acb0384002f561c2ab9456acb219456acb12942f651c2ab9465acb219465acb12946b1c2a5959468b2e51968af06519686f0a500,0x269c615ad9b42856a668c615adbebaea5f215ad0232e38d6c4b2699001e38d6cb0669901ac4962a55b1268a956f08669900009b42756a668c5d5adbebaea631d5ad01f2df7d6c4b2699001df7d6cb0669901ac495ea55b1267a956f0866990002774bca308474bca038473acb048405b2819a656c9c66995b2419a65ceb2c12102f5a1c26b945bc216a945ac126b942f6a1c25b946bc215a946ac125b946b2c1a5940,0x1adea05655b7a81695ee9240e1592ca1b6409e7081cb473427482ca3074482ca037402a417569673cf3d6472ca9900f3d64b286d906b7a315956de8c5a55ba2c1964000c30d6472ca990030d64b286d906b7a015956de805a55ba2c196400205ef10d0273cf3d6472ca9900f3d64b286d906b4a315956d28c5a55ba2c1964000c30d6472ca990030d64b286d906b4a015956d2805a55ba2c1964002052f1cd01b0235695208eb01d12082b0dd008df4cf4820ac374016e8a06597d348023ca74016e8a06595ba2931656e8a405908417cb3402f5ac126b94561cb2a94562ca1b942f6ac125b94651cb2a94652ca1b9462bc1a5940,0x1ee9240e19d33cf2ca9071a55003907168b4ec5241e15a3182694a8c615a529c416a5400130c30ca9071a55000937168b42c524de15a0182694a80615a529c416a5400081cb473409d33cf2ca9071a55003908167b4ec52421d5a3172694a8c5d5a529c416a5400130c30ca9071a55000938167b42c524e1d5a0172694a805d5a529c416a5400071cb483402c525e0d73ac4b08470ac4b3840be37dceb102e10071c773ac40b840bcf0c2c531e0d005829476a569060a593b54607842d518de108c147b34016905ca593b54608742d518e1d0841c7b34074cba03840071c773ac40b840bcf0c2c531e0d002859476a4a90616593b24607842c918de108c147b3400a905d6593b24608742c918e1d0841c7b34074cba03840264ca19540a5069ad561cab259465bc1a29462bc1a5940,0x1ec10e6a18d74c71640c925401ac54a2a55d31c59032495001ac54a2a53cb1c58c32549006b1528a956885a1253e38c58c32549002e74791a03846431099500ad45a0e53791b04847025099508c59032495024d209450c18537441c094265400007d74c71640c925401ac549ea55d31c59032495001ac549ea53cb1c58c32549006b1527a9568859d253df7c58c32549002e74891a03746431099500ad459ce53891b04747025099507c59032495024d1c9450c17538441c09426540001373acb048474cba038473cab048406d74c71940c62540174c71940c625404dceb2c12101ec10daa15d31c65031895005d31c6503189501d32e80e101ec10daa13cb1c64c31949003cb1c64c3194901cf2ac12107b0436a8528c1d9613e38c64c31949002db4761a03846501b09500ed01d8a13761b048470190a5508c65031895020958d050c18537441c064295400128c2195d3df7c64c31949002db4861a03746501b09500ed02189d3861b047470190a5507c6503189501c958d050c17538441c0642954007b043ca8400a4186ad56bc12a59462acb159465cba129462cab15940,0x1f6d75a2c9476407d33d2182b0dd006d72d65c6b099002c509e0d1b05369246c18d6495a2c94764007db5d689271d90164509e99591724a65294db21d012014da9d480635a756909f25900b14278346c14da491b063592570925e990003cb1c6d8270c90164509e99480536a752018d69d5a249c7640129418e1d4a53608742c5cb20d0591427a65645c92994a536c874016905ca595a42719646c18f24904a50638756905ca595a427196471824ec900480536a752018d69d5a427c9640f2c71c6093b2403c30c7248b3402c71c6359b241280e159d5a1294765688651d91c6359b24002c71c5369b241280e195d5a1294765688651d91c5369b24016909f25903c30c4278b341294db21d1280e159d5a129746568865d191c6359b2404c3685a741280e195d5a129746568865d191c5369b2404c3586a745c2497a64000]
def c12_4 : Holds (lvl 8 12 3 GE L13 L12_4 B12_4 = true) := ⟨by decide +kernel⟩
theorem g12_4 : AllGood 8 70781333153792 15 12 L12_4 :=
  lvl_sound (by norm_num) geq g13 L12_4 B12_4 c12_4.out
noncomputable def B12_5 : List Nat := [0x278df74ac0398408df70c9a348408d340c9b378402cdd06a17dc3268d2102cdd32a1002cb2cb372c5849400b2cb37428c59409cf37c2584940035c1f2e8d2107b934a08430b3746a85e6830d2103ce701521d1c2a70d2100032c132acde104c38d02e70de10133ce7009e1104a937b084dd89612529b1435c4000b3746a8430c36d26c30de10070c9a34841e6818d21790a4358526c18de13825647942cdd06b1000b374ca84009cb2cb372c5849402cb37428c5940f37c2584940275df79a0c348402b3541695ee4d28210b3741a85e6830d2100272d349b0c378405a327169538d26c30de104a937b084ea51421d293b456c4000b3741a84e09501e50a4381574b1cf11e0965126c30de101e6830d2100b374ca8402860815ad9d33cdcb16125009cb3cdd0a316500f9ce701521d03b9740a84df096125000d707cba3484035c1f2e8d210790a435869d85602d79a0c348401f0cad4d9225a761580c407b934a08526c08de179a0c348407b03a4984ed5c92255a32716c41ee4d28215a92716c4000cb04cab3784032c132acde1049b023784e481521d74ac039840130d688d9e25b461280c404a937b085e4290d6149b0c378404a03b7984e8915e252b35416c412a4dec212b95416c40030c379a0c34840790a435842cdd32a10382540795e4290d61392057846e90a05b101e4290d61ba02816c4038250479526c08de1392054876add605b10126c08de1ab05816c40e09501e51b5026ac46b9521ac4000,0x1b5cf3ce172811d007d3739ca048407d73d5d8670e901ed69922573c9a048406b5a24894a441922d20c9416b49186702d00ac14525967b24a595d2b24c21040c9b378409a42856b4a8105a6d9df4e79762584c400f0ef385ca407409a24678b66d5d92299ca40515b1164c5c9b10000a40515ad593c716a564c5f1a9159ce70690164c5c9a91c773c9a04840a441922d3a4085175e810f261005931726a633c30d31e4c2e11f1240ea1002910648b674b370c9847a043c984056739c1a40290c416b4a40531ad09902706d00,0x1ad5c62698b75369a430e6315eda906a24189b5a848e26d8a42369b62850da6d0712534c40006b57a2495ad5e44e947bc903841a89244ed74ac90384739ca04840beb9ea4c631ad02a4c615ada931826b69a0e706d02a4c615ad9a42816b65a12b0ad0a931856b533c3bed184a0f1009684ac2b4a6839c1b402a4c609ad9a42816b65a1ef1690a931826b5f3c3ae9d8560f1009687bc5a4a6839c1b409a42816b5f4c39e5d896131009687bc5a49684ac2b42a18640ed9862a04b65a1ef16909865b07a65a12b0ad29a0e706d0beb9c1c494d3102a44d9e2d5901726c42a44d9e2d5a02716c45a02169c42a44d922d2b05416c42b05169c41b0526ac4000,0x278df74cb9038408cf30cba478408df73c9b0484237dec10f2610229e4d5ad3b01856a4ed01f2a1002c71c307c12834400b7d349308c2740071c774cb9038402c34c1f04a0d1002d05e28d0a748c13401b3cf482c9037407dcf26c12107cb4d24c2309d01ed024ea17b043c98403c70c29d2304d00ec129e613b407ca841ec10da613b4076a8638db0c4871a340482c9037406cf7db0c378124400ed01f2a11ec10f2610002c71c307c12834400b7d349308c2740071c774cb9038402c34c1f04a0d1002d05e28d0a748c1340173cf482c9037407dcf26c12107cb4d24c2309d01ed024ea17b043c98403c70c29d2304d00ec129e613b407ca841ec10d6613b4075a8638d70c4871a340482c9037405cf7d70c378124400ed01f2a11ec10f261000b59c12ba645bc192a656686f09905b2c91a656a4af05905a2c19b656c4ab25916c86729900,0x276d72e301348ac5379408b5463795f5d6860b25904ba9038752a0d71e5003df6c4d8a302d0060818ded180c326b46008f1ad00f9cf8e1d970d25003ab804974b3cb8765c349404a839c074038c0b94740beb0a31726b533ef48ca537940006008d5ad1a38026b54a62b059006008d5ad8b546379528e1d5a54a387c59401802356b56a067099006d6a00996c30d34c835a794001cf3b948c074060818ded4a38756952a0e701d00163c802b44a0db02d05640912a473cee52301d016a324499035c38765c349401820637b615cd1865391b54784f12242dd2a48191f1005a819c264058c230ad00,0x9efbcf4890ac37401b5c70c30c392375b4a0168cb000336418ca8070a048f6a51e404ba9307580e804f3a49e0453a0dded032589481c28123da9407390e80d25028f49c28123dad250389481c28123da9461192e802c0811bda38636d2580a80e372c184a819602c3da6af01856801c6186d304983482518464ba02501bb44aba4c1d603a1c02b895a38c5216a801c2e103da6e4b1816807694050eb65b40c9625201eb8e3920c56a80d25028f4b448a615201bae0145a700af85682414b1bd27ae38e48315aa009419270e8595298a432d123885480e78797530eca864216071824ad501a24530a904a039c8740e140b1ed00]
def c12_5 : Holds (lvl 8 12 3 GE L13 L12_5 B12_5 = true) := ⟨by decide +kernel⟩
theorem g12_5 : AllGood 8 70781333153792 15 12 L12_5 :=
  lvl_sound (by norm_num) geq g13 L12_5 B12_5 c12_5.out
noncomputable def B12_6 : List Nat := [0x276d34cf2c70d580d04b1000133ea4a041ed5ef4850637c40006d74c30c34938056c400c36982415c4035902146c45931046c40012c24e29d0c35eb4938756c4006e580a953cf9670415c4030913547c44953607c44938507c40009e79d79e78e35603412c40001b2de8c2066d5ef6a54128c400a982716b5e60e812d0b54137946d580aa58a34726c4001ae485e291c75df6a54928c4002e504dd52cb9610a45c4031a50269c46a54219c46a25819c400bc35db8a31726b65c56813100075d38720a34b66815c5b1005d79a04716c4239765a04c49a45716c40228d1c9ad2b5138a646d640a997983a04c403b52078442d644dd1a982716c4070e6811c5b103578012b6a609c5b1025a8103b5e60e8131228d1c9b100e5d96813126915c5b11a9524a31124e1d5b100002c71c71c319b2056c400030c30c309b3145c4005c70c30d580d04b100d648c4131164c805b1000033eb5c7091b547c4000b4938a7624ad91e95c70b59137c405e73b54207c4168920659093b547c4000ad8c5e293c75cfada60905710002c35cb7d24e015b100176928147a433b54028c405a047169472b56138c41b69207a4ed500a310ad584e310008b64237a6a0408ded3b4908a74ed19caa12b56138a5256181f100032d34c2d644df1000eb4cad584e3101a60905693b52078c400c30d24e1d5b1002915c5a58b64237c40a6e055a93b42078c43b54078c47b94038c400072df5c31a05b69c4001b96728a5a9505e255c31b5902ac405e72b5631ac41260d81d51a25b69c400485063795a9504a258b96712a5ee5280e1ba03712c402280dc4ad1a54928646d58e2897b94a03c400938756442d509e0dab96712c4030ee80dc4b1036b725485ee5280f100c6d640ab102d644df125c568131026b3a4586ae59c4b126811c5b126815c5b10007b4632a85e80c4a2d2b96178a4ed500a1d2b4637a85a916067100073db6c6d640ab1007c76ced500a310124e0159d2b5138ac401c71da9524a310026cc515d2b5638ac415c580d252b3681ac42b5618ac4ab96128c401580d04a52815a346437b4908ac407ab96178c40b4571235ed2422b12ae585e31003c73ded2422b100e56181d1ab92178c40246d51cdab96728c4ab16278c402c32eae585e3100a91606597b0938ac406816da497b4938ac47b043a8c4064829159ba03728c4ba13278c48b4237ac48b2637ac4000,0x133c30ef002c71ef02f9e5680712d007c75c6f1882690072c6f1942a501b67209a6f1ac5209b4006c34c2f1cc6690033c2f1d06a500b76319a6f0ac4319b4025ec421a9aeb1b86209a46f1942a5009e71b8650a946f188269025ec431a900493805674f7df0c2b10c66d000b6db1c6b14826d003a4802675b1c6b14826d01f0c2b10c66d0bc6d9c82691ac5209b4000b5c37c2b10c66d001d71bc6209a42a4c8056d1b67209a46f188269001cb1bc650a942691404ad7932016a46f1942a5006d9c8269a923107b46b14826d000f4c76c6b14826d000d30bc7319a42a48c412d0b76319a42f1cc669000cf0bc741a942695040ed6923107a42f1d06a5002dd8c669a932016b42b10c66d002b681345571c6f1882690130c2f1cc6690ac6950826d1bc6209a402695040ed5923104b42f1d06a500a45319b6a4c8056d7a84603c42a4c8056d0a45319b5ea1180f1002691404ad4932015b46f1942a501a45309b6a48c412d6a85712c42a48c412d1a54209b5aa15c4b1009a54103b6691404ad8725634c406894c26d1bc650a941a25309b5a609c57100a24319b5e60d813121c958d310000]
def c12_6 : Holds (lvl 8 12 3 GE L13 L12_6 B12_6 = true) := ⟨by decide +kernel⟩
theorem g12_6 : AllGood 8 70781333153792 15 12 L12_6 :=
  lvl_sound (by norm_num) geq g13 L12_6 B12_6 c12_6.out
theorem g12 : AllGood 8 70781333153792 15 12 L12 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g12_0 g12_1) g12_2) g12_3) g12_4) g12_5) g12_6)
noncomputable def B11_0 : List Nat := [0x15cedae58e24a07568ed3018002b9db5cb1c4940ead1da60300015cedae58e24a07568ed3018002b9db5cb1c4940ead1da6030000573b6b96389281d5a3b4c06000ae76d72c712503ab476980c000573b6b96389281d5a3b4c060006d72c7b12039a476583400b963d8c819523b2c1a00b1ec640e891d960d00f63206d48e4b068b29036a475183562c06b30f44858005cb1ed840ca91e560d0058f6c207448f2b06807b61039a47258345b101cd23a8c1ab51036987a242c0058f6d206428f4b06807b69032a47158345b4819523a8c1ab56031984a272c00f6d207428e4b068b6903a247518356ac07230944e582da40d691c860d5ab01cd42093962d580ca61e850b09281d5a3b4c0600002b9db5cb1c4940ead1da603000573b6b96389281d5a3b4c060002b9db5cb1c4940ead1da603000269963d89024d1bb2c1a004cb1ec6410a8dd960d0058f63209446ecb06807b19046a372583459482351ba8c1ab16085937a242c002658f6c208546f2b06802c7b6104a2379583403db0824d1b92c1a2d881268dd460d5a884349bd1216002c7b69042137a583403db482151b8ac1a2da410a8dd460d5ab038d1a49416007b6904a137258345b482511ba8c1ab56079134a282c16d208b46e4306ad581e68d04a0b16ac10526f428584940ead1da6030000573b6b96389281d5a3b4c060003cf2c7b12049a7365834007963d8c821539b2c1a00b1ec641289cd960d00f63208d4e64b068b29046a735183562c0eb50724858003cb1ed8410a9ce560d0058f6c20944e72b06807b61049a73258345b1024d39a8c1ab51076a839242c0058f6d20842e74b06807b69042a73158345b4821539a8c1ab56041a839272c00f6d20942e64b068b6904a273518356ac09430724e582da41169cc860d5ab03cd41892162d581caa0e450b09281d5a3b4c06000030c30ec481269e194cd00061876320854f0ca66800c3b1904a2786533401d8c82353c1299a2ca411a9e144cd58b1bad424901600030c3b61042a78953340061db082513c4a99a00ed841269e094cd16c40934f0a266ad44ddaa12480b00061db48210bc5299a00eda410a9e054cd16d20854f0a266ad581c6a1248cb001db48250bc1299a2da41289e144cd5ab03c8c2511960b69045a78213356ac0f350824658b56372a849102c24a07568ed301800238e3069b4a237518240471834da151ba8c1208c1a6cc951e8609013566248ead04ac481d961268c7004718315a4d1ba8c1208c18ace551e860901236744e8ad04ac641c961298c701183159aca3d0c120246cca9d15a0958c83b1425298e0091b72534a68256320ecb0854638b19076584a231d62c0854f0b2628008e3026b79a34518241181359caba50c120066ce891d5a095b08392c25498e023026b35974a182400cd99523ab412b61079284a531c0033684a6f4d04ad841e5610a8c716c20f2b094463ad4410a9e1a4c5004604b66d28f43048012b39a47568256d20e25094a638004ad254de9a095b4838ac21518e2da41c561288c75ab020d3c1498a0004ad164de9a095b483d0c21298e2da41e861148c75ab0210bc5498a0b6907a5841231d6ac0854f032628b56042a789131424a07568ed301800002b9db5cb1c4940ead1da603000573b6b96389281d5a3b4c060002b9db5cb1c4940ead1da603000269963d89204b1bd2c1a004cb1ec650098de960d0058f63280c46f4b06807b1940a63725834594a0329bd0c1ab16705938a242c002658f6c280526f4b06802c7b61409237a583403db0a0549b92c1a2d890254de860d5a8b8349c51216002c7b69402137a583403db4a0151b8ac1a2da50094de860d5ab200d1bc9416007b6940a237158345b4a0291bd0c1ab56409137a282c16d2814a6e4306ad590268dc4a0b16ace05271428584940ead1da6030000573b6b96389281d5a3b4c060003cf2c7b12439a7065834007963d8ca1953832c1a00b1ec650e89c1960d00f63286d4e04b068b29436a705183562ce0b30744858003cb1ed850ca9c2560d0058f6c28744e12b06807b61439a70258345b121cd3828c1ab51706983a242c0058f6d28642e14b06807b69432a70158345b4a1953828c1ab56401983a272c00f6d28742e04b068b6943a270518356ac81230744e582da50d69c0860d5ab204d41893962d59c0a60e850b09281d5a3b4c06000030c30ec490e69e1940d00061876328654f0ca06800c3b1943a2786503401d8ca1b53c1281a2ca50da9e1440d58b39acc25101600030c3b61432a78950340061db0a1d13c4a81a00ed850e69e0940d16c48734f0a206ad45cda612880b00061db4a190bc5281a00eda50ca9e0540d16d28654f0a206ad59006a1e48cb001db4a1d0bc1281a2da50e89e1440d5ab2048c3d11960b69435a78210356ac81350e24658b56732984a102c24a07568ed3018001f7df0698ba2375142403ef834c5951ba8a1207c1a62c951e84c9013516248eac64ac49c1aa1254c7003ef83145cd1ba8a1207c18a2e551e84c901231744e8ac64ac65c0aa1158c700f83145aca3d099202462ca9d158c958cb831422d18e00918b2534a6725632e0d5084a638b19706a845231d62c8052f0b4628007df0268b9a34517240f81345caba5099200662e891d58c95b0b815422c98e01f0268b5974a132400cc59523ab192b617092845a31c0033164a6f4c84ad85c26a1094c716c2e13508a463ad4500a5e1a8c5003e04b16d28f426480128b9a47563256d280250f4a638004a2e54de99095b4a00ac39518e2da500561e88c75ab200cbc1518a0004a2d64de99095b4a050c39298e2da502861d48c75ab2010bc4d18a0b6940a5871231d6ac8052f034628b56402978a131424a07568ed30180000ae76d72c712503ab476980c00079e58f6248f3460cb06800f2c7b19472a30658340163d8ca3d11832c1a01ec651da8c0960d16528ed460a306ac59e1640e890b0007963db0a395184ac1a00b1ed851e88c2560d00f6c28f34604b068b62479a30518356a2f0d2074485800b1eda51c84c2960d00f6d28e54602b068b69472a30518356ac8e34072505801eda51e84c0960d16d28f4460a306ad591e440e8a0b05b4a3ad1810c1ab56479a031282c5ab3c1481d0a1612503ab476980c000061861d8923cd1c3281a000c30ec651ca8e1940d001876328f4470ca06803b19476a3825034594a3b51c2881ab16785934a202c00061876c28e54712a06800c3b6147a2389503401db0a3cd1c1281a2d891e68e1440d5a8bc349a51016000c3b69472138a503401db4a3951c0a81a2da51ca8e1440d5ab238d1c49016003b6947a138250345b4a3d11c2881ab56479138a202c16d28eb4704206ad591e682048cb16acf05269420584940ead1da603000269a60d309456ea264804d3069842ab75132409834c192dbd0a12026a0c4add59095893c35024a98e004d3062849ab7513240983141cadbd0a1202460e8ad159c958cbc15023298e0130628359b7a1424048c1955a2b392b19786204a531c01230e4b694c64ac65e1a81094c71632f0d408a463ac591ca42168c50009a604d0f3568a2648130268395b4a172400cc1d15bab212b61782a049531c02604d06b36942e48019832ab7564256c2f124094a63800661096de98c95b0bc4d021298e2d85e2681148c75a8a394843518a004c0960da6de8509002507356eac84ada51c482168c70009424adbd3192b694715082a31c5b4a38a845118eb564719082a3140009422cdbd3192b6947a1082531c5b4a3d0842918eb564721089a31416d28f4a102463ad591ca42068c516ac8e5211426284940ead1da6030000061861d8923cd403299a000c30ec651caa0194cd001876328f4500ca66803b19476a8025334594a3b5402899ab16479a835202c00061876c28e55012a66800c3b6147a2809533401db0a3cd401299a2d891e6a0144cd5a8a3cd41b1016000c3b69472180a533401db4a395400a99a2da51caa0144cd5ab238d41c9016003b6947a180253345b4a3d1402899ab56479183a202c17530eca864206ad591e6a0048cb17530eca86420584940ead1da6030001e79e0d3094476a2e4803cf069842a3b5172407834c192a5d0b92026a0c492d59c958923d2c04b18e003cf062849a3b517240783141caa5d0b9202460e89ed590958ca392c05318e00f06283594ba1724048c1953dab212b1947a2805631c01230e4a774c84ac651e960098c716328f4b00c463ac591ca60168c500079e04d0f3476a28480f02683957ba142400cc1d125ab392b61472580a931c01e04d06b2f742848019832a4b567256c28f4500b263800661094ee99c95b0a3d2c01498e2d851e960248c75a8a394c03518a003c0960da52e85c90025073496ace4ada51c4a0168c70009424a9dd3392b694715802a31c5b4a38ac05118eb564719802a3140009422c9dd3392b6947a1802531c5b4a3d0c02918eb564721809a31416d28f4b002463ad591ca60068c516ac8e5301426284940ead1da60300001861834c2511ba8d920030c1a610a8dd46c90060d3064a8f4364809a83124756b256248f4b06d20380030c18a1268dd46c90060c5072a8f4364809183a27456b256328e4b06d403800c18a0d651e86c901230654e8ad64ac651e8a0d94070048c3929a53592b1947a5832601c58ca3d2c1b100eb16349a78520140006181343cd1a28d9200c09a0e55d286c9003307448ead64ad851c960e680700181341acba50d9200660ca91d5ac95b0a3d141ca80e0019842537a6b256c28f4b0652038b6147a5839201d6a26934f0c4028003025836947a1b2400941cd23ab592b69471283a501c0025092a6f4d64ada51c560ca80716d28e2b074403ad58d069e24805017530eca864204ada51e860c940716d28f4306a403ad58d245e2880505d4c3b2a19080eb56349a78120145d4c3b2a19080aba98765432100c0017530eca864200800]
def c11_0 : Holds (lvl 8 11 5 GE L12 L11_0 B11_0 = true) := ⟨by decide +kernel⟩
theorem g11_0 : AllGood 8 70781333153792 15 11 L11_0 :=
  lvl_sound (by norm_num) geq g12 L11_0 B11_0 c11_0.out
noncomputable def B11_1 : List Nat := [0x575d75cf3cf74468acf1220a80009e7aebaebba2486537910540013d75d75dd1242b39c882a002bacaeb238ee8ca52159c05504774652e8ad002a8ba3297856401555602b08d2e6498000279ebaebaee8a1158de44150004f5d75d774508cae7220a800aeb2bac7dfba3924856701540fdd1c93a2b400aa2e8e49e159005555828c234b992600027aebaebba2785634910540057595d6269dd22c9c13380aa04ee8d661099c0551748b2f04c602aaac15a1065cc9300057595d61e7dd2349c29380aa03ee8da61149c0551748d2f0a4602aaac1661185cc930015d75d75612af04c8628802b1b4a678953021c15a4d3c2b1808a000ac38df4cf1b4a678953021c0011be99f5d75800575d758758015d75dd3949a2b400aa02baee9e48d15a0055057750b2684ce02a8ba8693452701543694cf12a604380008df4cfaebac002baebac3ac00aebaee9ca4e1590055015d774f2470ac802a82bba7594826301545d3b4a429180aa1b4a678953021c0015d75d75d656934f0ac60228002baebaebab7950826431440036ddd49a133c2882a06eea52094dd84151752904ce6a20aaad82055d248d300ddd4c2131ba882a2ea61095cd841555b200abc491a60ba978263451055570ac0832e6498ab75904618324c3694cf12a60438000237d33ebaeb000aebaeb0eb002baebba7298456301540575dd3c9422b180aa0aeea165d098c0551750d2e8a4602a86d299e254c087000575d75d7595a4d3c2b1808a000aebaebaeade5600990c51000baf75268a4f0c20a817ba9486237510545d4a42939b082aab60891745234c02f75308a46ec20a8ba98462735105556c8122f0a46982ea5e148d1841555bb4c00aa19262add6601850c930da533c4a9810e0002baebaebacad269e158c045000575d75d75692cf04a06288002cbba93456782105405dd4a4329b9082a2ea52159cc841555b044aba091a600bba9845637210545d4c232b99082aab64095781234c17530eca86420aaad922541c48d317530eca86420986d299e254c087000575d75d604a6942f0d360800aebaead822491d44d1015d756ce12490a26882bab6789204513445d4c3b2a190822ba98765432103c000829a513c34d821b947a5836201c15b1a4d3c2880a000]
def c11_1 : Holds (lvl 8 11 5 GE L12 L11_1 B11_1 = true) := ⟨by decide +kernel⟩
theorem g11_1 : AllGood 8 70781333153792 15 11 L11_1 :=
  lvl_sound (by norm_num) geq g12 L11_1 B11_1 c11_1.out
noncomputable def B11_2 : List Nat := [0x3538c12cab4e304d29538c2b4a38e18f56206ad0924ee809e79eac40d5a1249dd00004f38ed48304b2ad20c134a54830ad2d589c3283c923a0009ebaebaebab13856709246c0015d75d75d589c2b3a4903600078e38e8841254e1add5004718a3d1402c9db3e08c51e882164ed9f028f4460b316cfaac421a5d148d500004f38ed482e4b2ad20b934a5482ead2d58c1ab03c923a0009ebaebaebab18356709246c0015d75d75d58c1ab3a4903600077df7e8850164e1add5003ef8a395402c9db3e07c51ca82164ed9f028e5460b316cfaac60195d248d500013d75d75d7562f0ac61248d8002baebaebab17856349206c000e9a69d109a2c8435baa004d31475283a90b67c098a3a904549db3e051d480ea62d9f558bc2c82311aa000aebaebab2485673910640079e7d7560b308c2e649800f3caa165d1acc05501e54eb290d6602a82a859346b70155566b308c2e04b8000c30ebab14895736204c00186550b2e8c2616a8032a759486130b541542c9a30b85aaab35984627015c0004a6942f0d360981c960c692e490b694cf1246023800237d33c31d81c960c692e490b694cf12460238002b8df4ebad6d299e248c0470002885194b2b463052cad18b94b2b462852c9e548b2f0d6602a8005a01829656805ca595a014296432a459786130b5400b4e3052cad20c14b2281450eb276cf816905ca591402a87593b67c0a0293c549db3e60725831a4b924000571be9d75ada533c491808e000210a35964a8c616592a3175964a8c516593ca8d6611adc05500054030b2c9500bacb254028b2c86546b308c2e16a800a9c616592a418596450e89c1662d9f01520bacb228054e6b316cf81405273a98b67cc0e4b06349724800071c7aeb02534a17869b04000e3d75d14820a9c35baa001ebae8a4c05521add5015d7452682a10d6ea82bab75934618025c55bac9a31400ae5b4a678923011c0015d75d756eb208c30649802baebab64815739204c00f572062d08a4ee8ab938150762475572102ae8c46a82ae60c581d491d55cc00b3a291aa2ae5e0541188d530392c18d25c92001b6dbab903168452774036dd5c9c0a83b123a06eae4e059c1491b1572702ce8a40daae42055d188d50036dd5cc18b03a923a06eae5cc5a01491b1572e62d08a40daae60059d148d500dd5cbc0b18292362ae5e058d1481b55cbc0a82311aa0ab54826739106556eb268c3004b8ab75934628015cb694cf124602380000ae37d3aeb5b4a678923011c00042146d2a9518c34aa5462ed2a9518a34aa79522c9c35b80aa000a8061a552a0176954a8051a550ca9164e185c2d5001538c34aa54830d2a8a0511bacc5b3e02a4176954500a8dd662d9f17530eca86420f981c960c692e490000e38f5d604a6942f0d3608001c7aeba290451386b754003d75d149828a435baa02bae8a4d14421add505756eb306c2804b8ab75983624015cb694cf12460238002baebaeadd6601850c9300575d756c9122e6a409801eae40d461189dd157270c20ea48eaae42185d148d5055cc1a883b123aab98051746235455cbc2882311aa60725831a4b924002ebaf57206a308c4ee805d7ab9386107524740bd5c9c28b8312362ae4e145d1881b55c8430ba291aa005d7ab9835107624740bd5cb9a8c0312362ae5cd4611881b55cc028ba311aa017ab97851306246c55cbc289a31036ab978510462354156c90a4e7220caadd660d850097156eb306c4802b96d299e248c04700000e38f5d604a6942f0d3608001c7aeba290465381b754003d75d14a02b1c0dbaa02bae8a4d158206dd505756eb308c2604b8ab75984623015cb694cf12460238002baebaead92255c048d300575d756c912ae62409801eae40d5a1049dd157270ca0e248eaae42195d048d5055cc1ab038923aab98056741235455cbc2b02091aa60725831a4b924001659757206ad0824ee802cbab93865071247405d5c9c2b38092362ae4e159d0481b55c8432ba091aa002cbba98765432107405d5cb9ab40092362ae5cd5a10481b55cc02b3a091aa00bab97856301246c5d4c3b2a190836ab97856041235417530eca86420caadd661184c09717530eca86420b96d299e248c047000038e38f6320ecb09446380071c7b19706a845231c00e3d8cbc35022918e0aeb02534a17869b04000e2528f4a06d703812940a5836b71c25280ca6f5706804a41e960dad0709482351badc1a04a40da91d6e0d55b3c4920289a200ac6e51e960d880703728f4d00a46386e51daa0148cd015b23cd41a8816000]
def c11_2 : Holds (lvl 8 11 5 GE L12 L11_2 B11_2 = true) := ⟨by decide +kernel⟩
theorem g11_2 : AllGood 8 70781333153792 15 11 L11_2 :=
  lvl_sound (by norm_num) geq g12 L11_2 B11_2 c11_2.out
noncomputable def B11_3 : List Nat := [0x2eda679638712a42d560e87180005d33cb1c389621a5b04738c00058e38d849ab1204e58f38d849ab120002699638e36126ac480099e58e1c48ad15b2183c6000f2c70e2456ac990c1e300163ce36126ac48001e196163048e68119e1c6163048e6801e1c6163048e6803875664cf12208b0803ab3267891405840c859ab1211d59933c4a820c20b28147342acc99e2550061058c1239a0d849ab1200009a658e38d849ab1200267963871234a56c806f18003cb1c3892a5b1640378c0058f38d849ab120007865858b9241a03e786f858b9241a00786f858b9241a00e1d59b13c48822c200eacd89e2450161032166ac483f566c4f12a083082c9c520d0ab362789540184162e4906836126ac480007865858a13c1a0267869858a13c1a007869858a13c1a00e1d593c34980aa4200eac9e1a4c14521032166ac4827564f0d2682a1082c905e0d0ab27869345108416284f06836126ac48000679e79e36720ac480018618636126ac4805616482f06816284f0680186248ac0734f16c80f1b859706a432540dbac84352192a1b869035a74274006370b2e0c4874a81b759086243a54550d28ea2616e816d299e248c04d0002e99e186163048e680099e186162e4906801e18616284f0680786185920bc1a058a13c1a00099e58e1c4d10b2d83a1c6000f2c70e2686d9481d0e3001e1c6163048e68007963877530eca864211800f0df0b172483400f0d30b142783400c6c165e1a90c950360b2f0c4874a96d299e248c04d0005659659e185920bc1a00038e39e1858a13c1a000b059ac92360c6b2480d963b6360c6b2480163b6360c6b248038756e4c712208b0803ab7263891405840b059ac9211d5b931c4a820c20b28147342adc98e2550061058c1239a0d831ac9200163b6360c6b248038756ec4712208b0803ab7623891405840b059ac920fd5bb11c4a820c20b27148342add88e2550061058b9241a0d831ac920038756cf052602a90803ab6782930514840b059ac9209d5b3c149a0a8420b24178342ad9e0a4d14421058a13c1a0d831ac9200902b21cd3c5b21b069835a7427415234c3a8985ba5b4a67892301340005659659e185920bc1a00038e39e1858a13c1a000a859b492360a6d2480b963ae360a6d2480163ae360a6d248038756e4d072208b0803ab7268391405840a859b49211d5b9341ca820c20b28147342adc9a0e550061058c1239a0d829b49200163ae360a6d248038756ec5072208b0803ab7628391405840a859b4920fd5bb141ca820c20b27148342add8a0e550061058b9241a0d829b4920038756cf124602a90803ab6789230514840a859b49209d5b3c491a0a8420b24178342ea61d950c8421058a13c1a0d829b49200902b1bcd245b21b369085a74274153b4a428985ba5b4a678923013400038e3d758129a50bc34d82000b2cb2c2ca051cd002cb2c2c9c520d00b2c2c905e0d0aead92255c048d3156c912ae6240982c905e0d0001c71c70b18247340071c70b172483401c70b14278342bab75984613024c55bacc231180a60b14278340010534a27869b04366a0d248360a6d248038e25280ac7156ec807129075638ab46409481ab2455bb2ab759846230164016372f0ac07448a81b9805673a245437306ac0f448e806e42195ce89150dc9c3283d123a06e40d5a1289dd55bacc231180b2001c6e5e1580ca915037300ace6548a8aa61d59006cdd00dc8432b99522a2a97865401b374154a3ab418d83aab75984623016402dca3b5401099a000,0x573c72e166914815cf1cb859a452015cf1cb859a45204f1bf141668f2811bf121668f483f301668f492e1669148015cf1cb859a45204f1bf141668f2811bf121668f483f301668f492e166914804f1bf141668f2811bf121668f483f301668f492e166914812e0c6914cc031a3d330c086f4bd5821cc2044831a3d312c086f4bd5821c4a0f2c08714c55821bca45059a3ca045031a3cb14c086f2bcd821c520f4c08712c4d821bd244859a3d20f4c08730cc5821bd24c059a3d24b859a4520015cf1cb859a45204f1bf141668f2811bf121668f483f301668f492e166914804f1bf141668f2811bf121668f483f301668f492e166914812e0a6914cc029a3d330a086f4bd5821cc2044829a3d312a086f4bd5821c4a0f2a08714c55821bca45059a3ca045029a3cb14a086f2bcd821c520f4a08712c4d821bd244859a3d20f4a08730cc5821bd24c059a3d24b859a452004f1bf141668f2811bf121668f483f301668f492e166914812e046914cc011a3d3304086f4bd5821cc2044811a3d3124086f4bd5821c4a0f2408714c55821bca45059a3ca045011a3cb144086f2bcd821c520f4408712c4d821bd244859a3d20f4408730cc5821bd24c059a3d24b859a452012e026914cc009a3d3302086f4bd5821cc2044809a3d3122086f4bd5821c4a0f2208714c55821bca45059a3ca045009a3cb142086f2bcd821c520f4208712c4d821bd244859a3d20f4208730cc5821bd24c059a3d24b859a4520012b49a0d3c58600]
def c11_3 : Holds (lvl 8 11 5 GE L12 L11_3 B11_3 = true) := ⟨by decide +kernel⟩
theorem g11_3 : AllGood 8 70781333153792 15 11 L11_3 :=
  lvl_sound (by norm_num) geq g12 L11_3 B11_3 c11_3.out
noncomputable def B11_4 : List Nat := [0x15873c70f660952804f1bf141668f2801861c5059a3ca046fbcd9825420fbc598254a43d98254a004f1bf141668f2801861c5059a3ca046fbcd9825420fbc598254a43d98254a015d75c3859a54a0575d70e166952810e0c6952bc031a54af366095083c831a542f166095290f6609528004f1bf141668f2801861c5059a3ca046fbcd9825420fbc598254a43d98254a015d75c3859a54a0575d70e166952810e0a6952bc029a54af366095083c829a542f166095290f6609528015d75c3859a54a0575d70e166952810e046952bc011a54af366095083c811a542f166095290f66095280575d7141668f2815d6f2166950856f016695290e1669528004ad26834f16182da69e1490c4b076d34f04a8022800,0x278df840b3a79403c39c2452de0d00ae78e1c2cd2a50033cf87b30a49400c387b03a494230814b79340914b783400ae78e1c2cd2a50033cf87b30a49400c387b03a494230814b79340914b78340278df840b3a79408df790b34a841f780b34a94870b34a9400cf3e1ecc12a50030e1ec0d2a50870634a942052de4d02452de0d021c18d2a5780634a95e42cd2a10790634a85e02cd2a521c2cd2a5000ae78e1c2cd2a50033cf87b30a49400c387b03a494230814b79340914b78340278df840b3a79408df790b34a841f780b34a94870b34a9400cf3e1ecc12a50030e1ec0d2a50870534a942052de4d02452de0d021c14d2a5780534a95e42cd2a10790534a85e02cd2a521c2cd2a500278df840b3a79408df790b34a841f780b34a94870b34a9400cf3e1ecc12a50030e1ec0d2a50870234a942052de4d02452de0d021c08d2a5780234a95e42cd2a10790234a85e02cd2a521c2cd2a5001c71de42ce9210071de02ce92501e1c2ce9252102ce9e5021c40e92578103a495e42cd2a1079103a485e02cd2a521c2cd2a502b0b69a78524312c05b4d3c28a19160b9a547628313407734af0c48023800,0x4f1be9c2051dbca013c70f6146928038e38f081476f280267985b8c4a2046fbcd851a420fbc5851a4a43d851a4a0038e38f081476f280267985b8c4a2046fbcd851a420fbc5851a4a43d851a4a00e38e9c2051dbca00786096e3126806076e31288616e31288038ef361469080ef161469290f614692843b051a4af0c14692bcd851a420f2c14690bc5851a4a43d851a4a00038e38f081476f280267985b8c4a2046fbcd851a420fbc5851a4a43d851a4a00e38e9c2051dbca00786096e3126806076e31288616e31288038ef361469080ef161469290f614692843a851a4af0a14692bcd851a420f2a14690bc5851a4a43d851a4a000e38e9c2051dbca00786096e3126806076e31288616e31288038ef361469080ef161469290f6146928439051a4af0414692bcd851a420f2414690bc5851a4a43d851a4a0038e3b9dd204c200e3b9dd2044a03c1dd203ca42059d3cb081476f2801c8b84522122e7148825b8c49a0122e914681db8c4a2185b8c4a20420509bcae8142712bcd851a420e8142730bc5851a4a43d851a4a06024b0f3496c4800,0x1861c5059a3ca04f1bf141668f2804f1bf141668f2801861bcd98254201bc598254a43d98254a00573c70e166952813c6fc5059a3ca046fbc859a5420fbc059a54a43859a54a013c6fc5059a3ca046fbc859a5420fbc059a54a43859a54a006186f2166950806f016695290e166952810e0c6952bc031a54af366095083c831a542f166095290f660952800573c70e166952813c6fc5059a3ca046fbc859a5420fbc059a54a43859a54a013c6fc5059a3ca046fbc859a5420fbc059a54a43859a54a006186f2166950806f016695290e166952810e0a6952bc029a54af366095083c829a542f166095290f6609528015c6fbc859a5420fbc059a54a43859a54a0575d6f5608730815d6f5608712857156086f29141668f2810e460952bc118254af216695083c9182542f016695290e16695280575d6f5608730815d6f5608712857156086f29141668f2810e260952bc098254af216695083c8982542f016695290e1669528004ad26834f161905a680d4a1ecb096d34f04a6025800,0x279e37dd2cc26a1009e37dd2cc26a1027ac9853647a65d4d922974b309a84009e37dd2cc26a1027ac9863547a65d8d522974b309a84027ac9863247a65d8c922974b309a8409e79de82cd2610279de42cd2a109e6e09d5a926dca15a90000e37dd2cc26a10237d37a0b3948409853647a65d4d922974b309a840237d37a0b3948409853647a65d4d922974b309a840ae79e6dda096902614d91e99753648a5d2cc26a100237d37a0b3948409863547a65d8d522974b309a840ae79e6dd609a902618d51e99763548a5d2cc26a100ae79e6dca15a902618c91e99763248a5d2cc26a102735b9a7826401141db4d3c12a008a3ab5684927013c01572cf0a48628800]
def c11_4 : Holds (lvl 8 11 5 GE L12 L11_4 B11_4 = true) := ⟨by decide +kernel⟩
theorem g11_4 : AllGood 8 70781333153792 15 11 L11_4 :=
  lvl_sound (by norm_num) geq g12 L11_4 B11_4 c11_4.out
noncomputable def B11_5 : List Nat := [0x3c33cf749ba308400eb237dd26e8c2100030dd26e80e108df749ba038400e37dd26e80e1026109d5a99742856a5d26e80e100032cb749ba308400c3749ba0384237dd26e80e1000eb237dd26e8c210237dd26e80e109845726a65d1609a9749ba0384009e37dd02cea610237dd02ce6a10967b825a66dda096902b9db9b76825a403e79de82cd2610279de80ed2610967b825a66dda0969000e79de8ec12610279de8c2d2610967b825a66dda09690258915e299627548a5226e80dd09628547a51e6e80e11d26e80e1000032cb749ba308400c3749ba0384237dd26e80e1000eb237dd26e8c210237dd26e80e109846725a65d1a0969749ba0384009e37dd02cea610237dd02ce6a10957b826a66dd609a902b9d79b75826a403e79de82cd2610279de80ed2610957b826a66dd609a9000e79de8ec12610279de8c2d2610957b826a66dd609a90254919e299527648a5226e80dd09528647a51e6e80e11d26e80e10009e37dd02cea610237dd02ce6a10927b856a66dca15a902b9cb9b72856a403e79de82cd2610279de80ed2610927b856a66dca15a9000e79de8ec12610279de8c2d2610927b856a66dca15a90249519e299257648a5226e80dd09258647a51e6e80e11d26e80e100279c71dd26e80e1001c7480b3a97407470b3a984740b3a98401c7480b39a7407470b39a84740b39a841d24680e19b82756a49b72856a409c2ae59e1490c5101572cf0a2864886ad1d5a0e4819056756ad0f24802b83ab5984617025c3568ead07240c809caad1e5a0d44170556912ae0c26b86ad1d5a0e48190155bc4aa0309a2000,0x8df4dceac2521003ae37dea4d2c21000f9e37de6812ce1000cf3cf7a934b0840030c379a04b38407d3480ba937413470ba9384740ba9384002b8df743b90a8400e37dd0ee68210030dd0ee42a107d34a938b074134a937b0847a934b084003e37dd02ea4e100f3dd02e8e6107d349a08b3741349a07b38479a04b38400f0e79deacc1261003cf74b093a84279d26822cdd09d2681ece11e6812ce1000c3743b90a841b6d2a4ec21d06d2a4ec1e11ea4ec12101ea4d81214a93607852a4e2c1d04a93608752a4dec211ea4d2c210002b8df743b90a8400e37dd0ee68210030dd0ee42a107d34a938b074134a937b0847a934b084003e37dd02ea4e100f3dd02e8e6107d349a08b3741349a07b38479a04b38400f0e79deacc1261003cf74b093a84279d26822cdd09d2681ece11e6812ce1000c3743b90a84175d2a4ec21d05d2a4ec1e11ea4ec12101ea4d41214a93507852a4e2c1d04a93508752a4dec211ea4d2c210009e37dd02e8e610237dd0ee42a107d34a93b0874134a93b07847a93b048402b2cb480ba39740b470ba3984740ba398400c3743b90a840b2d2a4ec21d02d2a4ec1e11ea4ec12101e68108e149a0723852a4e2c1d049a0823752a4dec211ea4d2c2100271c7483b90a7407473b90a84743b90a8403cf74b093a84071d2a4ec21d01d2a4ec1e11ea4ec12101ea4d04214a937108526822cdd04a93810752681ece11e6812ce100ae70ab6978513426c06374af12c80438ee965e189005501d8d2bc490230e3ab597861042542d5a3cb40091a6000,0x11be9b9d584a42046fb85cd1a420061861ba1d4d8420099e73604f0880186e173469083e99e71640f288099e70056f2883854d9a420017393a679c905bc2200fc699e71640f28803e99e70056f2880e1734690801965a6e8753610802679cd813c2207a69bcd0259c201e7bcd01da42072416f0880061b85cd1a4205c719cd83942203ef9cd8413a20e153669080186e1674930836db67610e52880db6760f052883cd059a4203cd031a42d92839d0c25b4ca0941ce8522da651dcc103a20364a06f43096d32825037a148b6994772e410883854d9a4200017393a679c905bc2200fc699e71640f28803e99e70056f2880e1734690801965a6e8753610802679cd813c2207a69bcd0259c201e7bcd01da42072416f0880061b85cd1a4205c719cd83942203ef9cd8413a20e153669080186e167493082ebae7610e52880bae760f052883cd059a4203cd029a42ba90218dc3d34ca14810c6de29a651dcc103a202ea4068370f4d328ba987654321094772e410883854d9a420013965ba5581cc204e7a69bcd0259c201e7bcd01da42072416f088046fb85cd1a4205c719cb85942203ef9c903dc220f34166908038e39cd813c2200e39cd813c220e17346908380cd1a423a5032bc109dcc2128195e048ee61492bb1a5a00e940acf042773084a05678123b98524b0c69683cd059a420006596e97407308059659cb85942201659c903dc220e9560730813ce156d2f0a2684d8270ab6978153426c1cd813c22070412f489dd2cbc31200aa0ee959e0a500551498a2b5a00186e167493081661722f0ad484d830b197856a426cf341669080e944073081928a3cb545ba00c8591e56a2dd3854d9a4201830943cd5a292614032578a9b7c2dd3c349a1082a000]
def c11_5 : Holds (lvl 8 11 5 GE L12 L11_5 B11_5 = true) := ⟨by decide +kernel⟩
theorem g11_5 : AllGood 8 70781333153792 15 11 L11_5 :=
  lvl_sound (by norm_num) geq g12 L11_5 B11_5 c11_5.out
noncomputable def B11_6 : List Nat := [0x46fa6f4167290815cf1cc29da3d2015cf1cc31da3d20573bf2ec76914930c768f48001c6fba5984d420061c730a768f48130a6c8f4cba9b2452e966135080061c730c768f48130c6a8f4cbb1aa452e9661350801cf3ba5984d4204f3a5059c4ba13a5059bcc23d059a4c204f3a4859c53a13a4859bd423c859a5420e8461350cbb1da4524c31da3d20001c6fba5984d420061c730a768f48130a6c8f4cba9b2452e966135080061c730c768f48130c6a8f4cbb1aa452e9661350801cf3ba5984d4204f3a5059c4ba13a5059bcc23d059a4c204f3a4859c53a13a4859bd423c859a5420e8261350cbb1da4524c31da3d20006186f41672908130a6c8f4cba9b2452e9661350801861bd059a4c20061bc859a542130a6c8f4cc29da3d204c29b23d32ea6c914ba5984d42001861bd059a4c20061bc859a542130c6a8f4cc31da3d204c31aa3d32ec6a914ba5984d420012b49a0d3c58645b9a78263012c25b4d3c12980964ab9278560314408254c072af166800,0x79e7ba1dc85420561c6fbd49a5842001f391bee8772150801c6fba1dcd0420061ba1dc85420fa69527160e8269526f6108f52696108001f391bee8772150801c6fba1dcd0420061ba1dc85420fa69527160e8269526f6108f526961080079e7ba05d49c201e79e7650a8f281e764ea91287648af12801e19e7bd59824c20079e79d942a3ca079d93aa44a1d922bc4a00186e8772150836da549d843a0da549d83c23d49d824203d49b02429526c0f0a549c583a09526c10ea549bd8423d49a5842000571bee8772150801c6fba1dcd0420061ba1dc854207240a8f09c902a43af52696108013c6fba05d1cc2046fba1dc85420fa69527610e826952760f08f527609080073cef566093080bae9017472e82e8e1747308e8174730806048af12aeba549d843a0ba549d83c23d49d824203cd0229c29340ea70a549c583a093410a6ea549bd8423d49a58420013c6fba05d1cc2046fba1dc85420fa69527610e826952760f08f527609080073cef5660930805969017472e8168e1747308e81747308060a84f12965a549d843a05a549d83c23d49d824203cd0211c29340e470a549c583a09341046ea549bd8423d49a5842004e38e9077214e80e8e7721508e87721508078e3a549d843a03a549d83c23d49d824203d49a08429526e210c9a3392da09527020ec9a3412da49bb412da00782dcd3c31218962741b69385a7026c06374af12c804394291c9a2e44d7025952b9c88431a4ab598361072743dd2cc231180aa000,0x2b9e37dd02ce6a1003c38df749ba0384003c38df749ba03840033cf749ba308400c3749ba03841f4d226e80dd04d1e6e80e11d26e80e1000ae78df9b64578a400b0c30dd26e80e1008df740b3a98408df740b39a841f985b647a49856b47a66d915e2900070c30dd26e80e1008df740b3a98408df740b39a841f985b647a49856b47a66d915e29000c36db9b64578a400f3cf7a0b3498403cf7a03b49841b985b647a49856b47a66d915e2900030c37a3b0498400c37a30b49841b985b647a49856b47a66d915e2900740639a851c18e6a1489ba037412018e69d479ba0384749ba0384000ae78df9b54678a400b0c30dd26e80e1008df740b3a98408df740b39a841f986b547a49865b47a66d519e2900070c30dd26e80e1008df740b3a98408df740b39a841f986b547a49865b47a66d519e29000c35d79b54678a400f3cf7a0b3498403cf7a03b498417986b547a49865b47a66d519e2900030c37a3b0498400c37a30b498417986b547a49865b47a66d519e2900740539a851c14e6a1489ba037412014e69d479ba0384749ba038400278df740b3a98408df740b39a841f4e6d6191e904e6d5d922926d519e29003c32cb749ba038400b2d202cea5d02d1c2cea611d02cea6100b2d202ce69d02d1c2ce6a11d02ce6a107492a03851e4a80e19b58647a41224a80dd9b57648a49b54678a4003c31c7749ba03840071d202cea5d01d1c2cea611d02cea610071d202ce69d01d1c2ce6a11d02ce6a107491a03851e4680e19b58647a41224680dd9b57648a49b54678a4003412a6039578b342095301cdbc29a41269035a78b6408d74af1226046a0a9651d840edd1036b206d48e4e9049a40d69e2d9009734af0c26046a289651d840edd1162ac07348e4e9049a40d69e2d90255ab43c9180b2000]
def c11_6 : Holds (lvl 8 11 5 GE L12 L11_6 B11_6 = true) := ⟨by decide +kernel⟩
theorem g11_6 : AllGood 8 70781333153792 15 11 L11_6 :=
  lvl_sound (by norm_num) geq g12 L11_6 B11_6 c11_6.out
noncomputable def B11_7 : List Nat := [0x3e99e1c71b2180bc12dd4c20004cf0df7d90c41e096ea610007ba55c81c239cdd02420573c6fbd021dcc200586596e9572070801e596f4087730805c71c95820b41d2bca01f7e4ad005a0e95e503d204d9c2000e18e3ba51cd8420098e3bd021dcc200f1c734a0e2c705692807df9a57016382b4940f261569080061861bd5a481c2001861bd024d9c2036db7536904c6e2a14806dba9b842637150a40f408773080267b6dbda184d42009a6f5607290837734f0ac6824138b9a8756341209cf6920750801e7bcd8251c20ddd4bc2b219084e2ea61d590c84273d9d024c203d021b4c3356102c8e4a7289ab8016472539410246e968000573c6fbd021dcc200586596e9572070801e596f4087730805c71852cb8b1c15a4a01f7c295e458e0ad2503d204d9c2000e18e3ba51cd8420098e3bd021dcc200f1c6057282d074af2807df02b491683a57940f261569080061861bd5a481c2001861bd024d9c202ebaf53690c46e2a14805d7ba9876543210a40f408773080267aebbda184d42009a6f560729082f734f0ca6824138b9a8765341209cf6920750801e7bcd8251c20bdd4bc32a19084e2ea61d950c84273d9d024c203d021acc204b262ce957128025391674ab89410246e9680013965ba5d481c200e3b9dcd0242038e5821b0bc12dd4c20072c10c59e096ea6103d021dcc200586596e9572070801659658ba51182cc5b3e002cb2c5d0a8c1662d9f00e975207080596f2168750817382532bc48d994209c12959e246cca10f481367080f2614490bc21501ab0dcbea931756b41e1288c1586e5f5498c2b5a54b8c2b5a000e18e3ba51cd8420038e38e29144612b6ecf80071c71482a0395b767c039dcd024200e3bd059a4c203ce148caf03276508270a45678193b2843c9855a4203d20489c254ae8d270360fa6909d5ad02a54796381b07d34850ad6934e50ad680061855b4bc091a2b609c0a9651d860edd0144ac8e32716e86ade1a4d09421015b952b1a48c05aa1c51480e9a2e5f1480a2b5a04ef44b2682c116a874125309ab867c34046ad682d5bc349a09036000,0x46fa67a4104d9ba011be9a4011dcba007c61be1690e346800679e9047360e801869041366e80420bdd1a015cefa67a415c81ba0016fa69004772e809befbef85d38a41a00269a6985d20bc1a003869670052e82584194ba24011cdba000e7861082f7468118e3c69610652e800efbe16e29146809a61682f146824011dcba0019679e7a599044ba000679e7a5c99043a00db6da59c014ba036dcd5c00b2192bce06e6ae10580c95e709004736e800186db69610652e80061a419584ba0d87357002c8e4a738039ba8716345209c25811c4ba00d85bc20d1a05a438d1a0420bd59a0015cefa67a415c81ba0016fa69004772e809befbef85d38a41a00269a6985d20bc1a003869670052e82584194ba24011cdba000e7861082f7468118e3c69610652e800efbe16e29146809a61682f146824011dcba0019679e7a599044ba000679e7a5c99043a00baeba59c014ba02ebcd5c030a192bce05e6ae11840c95e709004736e800186bae9610652e80061a419584ba0b8735700c28e4a738039ba8761345209c25811c4ba00b85bc20d1a05a438d1a0420bd59a004e5865d617482f0680038e3ce9720470e80573ce15682f06813ce156e2906824d811c3a9057206e8005be9a4011dcba0165a405994ba1596585d38a41a016585d20bc1a09004772e800e3a0b9481d2c5b3a01d05ca80d662d9d0830b40772e4cca496191ed0120824e9d7145203a68b97c38a15182b45cbe2941756b4001cf0c2105ee8d0071c7482b9037401c71c2dc5228d0071c2d05e28d049b0238752e408e1d00071d202cca5d01c312a085637b94ac095042b1a5cbd60b7148a3400c4a80d5a1ee52b17530eca86421582d05e28d048023b97401e282451ed4c99d1146d68e2a052e9061680ee5c99902410c81ba940a4f02c773084a05178263b98524b0c8f68001960642c8f2b516e80347126035ab89742b02389451cdb2a158603b402e029a51d448edd1096d206b42e4e95811c4a28e6d9004095239a814acf1256630840a567891b328542b0c07680040a53c9ac280e4b07536f874126309ab857c34046ad682d5c1b4838923a000]
def c11_7 : Holds (lvl 8 11 5 GE L12 L11_7 B11_7 = true) := ⟨by decide +kernel⟩
theorem g11_7 : AllGood 8 70781333153792 15 11 L11_7 :=
  lvl_sound (by norm_num) geq g12 L11_7 B11_7 c11_7.out
noncomputable def B11_8 : List Nat := [0x30c37a3b0948408df4de8ec252100ae37de42cd2a10030c37ab3049842294d91e57a5364895e80ed2610009e37de8ec126100f3cf79b034a842248191e97920648a5e8ec126100278df7a3b0498408df790b34a841f4d280e2e5d04d280dee611e80d2e61000c30c37a034b98400f0c34a03b8974034a03b79847a03b49840030c34a3b08974034a3b079847a3b0498407a034698528d81e614ab308974128d8225d4ab3079847ab304984000ae78df7a034b9840278df7a3b0498408df790b34a841f4d280e2e5d04d280dee611e80d2e61002b8df790b34a840e44151e1391054875e80d2e61000c30de8ec12610030d2acc225d00d2acc1e611eacc12610030c34a038b974034a037b9847a034b98407a350498528d41e614a03b8974128d4225d4a03b79847a03b498400278df7a3b049840284c91e10a1324875e80d2e61003cb2de42cd2a100b2d26c0e29d02d26c0dea11e6c0d2a100f2cb4a038b9740b4a037b9847a034b98407a0324985280c9e614a3b089741280ca25d4a3b079847a3b04984001c71de8ec25210071d28ec225d01d28ec1e611e8ec12610071d242ce29d01d242cdea11e42cd2a107a1304985284c1e614a038b9741284c225d4a037b9847a034b9840034519a036287b2c20b4d04159ba9671256049a38b6c08b734f04c60259c6d64e1a8109b025b4d3990c02967b156309284a6c3d5ab41c8a0136000,0x36b963ce0038f381f3a1d405cba00dae5ceb631452c80269ceb343704c813a4d05c1ba4e9611472e80038e3ce01f3c706ce5692801f3c706c856f2808717340ea1c54d83a0269963ad8c514b20079e3acd0dc13200efbeb356250c80fbeb343650c841b395a4a0079e3acd0dc13200e9a6b356250c809a6b343650c841b215bca00e9727140e89707340e88715216e8001861ce0173c704ec76b280173c704ea76d280a517342ca9454d8b202e99e1a58451cba005961a4d05c1ba006db69356070e80db69341670e8413b1daca005961a4d05c1ba006bae9356070e80bae9341670e8413a9db4a006b725142c8b705342c8a515236c8043a9321cb0ec4a872c12a31bcaa515362c8079e5a9454d8b20412bb1a4b1c71add4894320471add4094b2116c846f28021c5cd03a8715360e810ea4c872c3b12a1cb04a8c6f2a94548db204339a294b0ae68c52c12bb1a4aa515236c81068ae4d2c1a3392ca248e0ca715371810e2a42dd000,0x1f7df3df875b64394007df3df876b543940071d6860ae59058ab92165628a6c59002eb0f2cf3d6860ae5900278d38b546379401c74d38b54637940232d34d6e086699004d359b18a2642116d8de58b5463794000f49b0a837443ba08974490ba837400eb7d34a839b074016a064099394175685e8e115a54a3875695242ea0dd002b1c743ba0897400db4d28e02e5d0071db56837b19420ab400e9ab41cd8ba1055a04a839b0740033c36e2d914de5000c30d2a0ec25d0030d28e02e5d06e1d6d8d2521d5acd258b6354794003cf3d2ae00e5d02294d91e56d40e1ec5249aad0a070962f24d5692ea40e1d004a380697469ce254118ae52ca045939b0d4e01a730958462b94b280f6506c35384a839b074002b1c743ba0897400d74d28e02e5d0071d7568371b9420ab400e9ab41c8dba1055a04a839b0740033c35e2d518de5000c30d2a0ec25d0030d28e02e5d05e1dad4d2521d96cd258b5364794003cf3d2ae00e5d02294d91e55d40e1c6d249aad17530eca86421692ea40e1d004a380597469ce164118ae52ca0415b9b0d4e01a730598462b94b280e5706c35384a839b074005a8b912656a066c9914a62ac5900,0xbb6f8e1cedbb410aa58549da000171d75d75e10084d6da5ea50000e587397340a82d680038e38ea9216f44270d380270e75932016b409e371256089a43b840b5690c2e0526d869409a6d00003ac9d71db9e6815c5ad0005c30c70e35ab4861702936c000b8eba69c20159a8b4bd4a000b1e771256089a43b8400e3aa4813d589c34e04dda0ad5042a4ed074e2a08c57132964c805ad0000348b9a30749d260eac1d0489ba03750ea62c1d006928147a4f6c73db6e251894ec69c2700006f96fb193c02dd20cc2005c37eac094d05a1e6f00fb60a490d46f237881b534a08916b72ac2ca35c190d384eab0253416879bc0002f596196f9d38b02295c4ca0004a0392874b2cb2d412ade45a0ca5003e3970a480d46f2378802c0d296245adcab100942f36ca652a681505ad0005d75d75402b381697a940039f3aa0b8131c54dba007ad610a8c186de6f032053a945c89c27a1b53469802ac0038ee650c0b7483308071e12409eac4d5a700d28323ca9032c60b4f656805e78420135ba796940930740aed4c120b5a0a2966d41124ee8a94c5a2d1a896066d0003eb5c73e7541702638a9b7400098e7a6dc4a35a990d384e000b1d32e6815c5ad001c78490b7a213569c13a8a59b504493ba2a609c5ad00030cb2cb804ab79165329400265a6981a50c4ab5b956002cb504a179b68329409b193d82c520cc221490da81e46f11d38a82315c4ca00130d3ab0213456879bc026baa0109c5b4bd4a0ad61098c286de6f0c814ea51722709e86d4d1a600ab00269dd4c3b2a19086204d4d286241adcab0b28c507634e13aea61d950c842f00e65160ad48330a1082cd469e5a509032a60d4f6568a94c5a2d0004a0b93875280e6e1d12242acdd00]
def c11_8 : Holds (lvl 8 11 5 GE L12 L11_8 B11_8 = true) := ⟨by decide +kernel⟩
theorem g11_8 : AllGood 8 70781333153792 15 11 L11_8 :=
  lvl_sound (by norm_num) geq g12 L11_8 B11_8 c11_8.out
noncomputable def B11_9 : List Nat := [0x1f6e71c39db7eea61d950c843300003e3af386bd49900b5a0003973865cd2280b5a000e38e38f35603084ae6d48008e78e14084d2da5ea5013c7004a272d4e972816ac2184d0a5db0d28134da00007595ce3b73cd02b8b5a00118618f1d49938b5a005658f3d1b09385a00e3d491b03da09d491883da5489b03da00118618f1cd22b8b5a004eb8f3cab8230da00e3cd2a303da07cd2a083da4d0a303da00461861c6e28c4715360af8000c30e3614702a8b9537c001861cd5840923ab1d20030ea4c9c5ad00e6915c5ad2ea421890c55e9549938b5a0011c71854dc31218abd202b714635a8b9207d0a0463692d4f2809d851c8e2a6c15f402918b4a5d3ca05ab0673124896c14826f368000d9ef86bbf4804a762d0f378000b6c74db732956a1048bbc003639edb91cab200d45de000cb7e81094e186de6f00d8ba34495d2984a051da6294ac0e505124329bc8de20002d70d72df347160a52b89940003ae7aeac2864e11536e80175d75802b341697a9400ebb4392585289cda0620a7548b91384e836a74d300558001cb2cb519402a8376b74005965dc9d2c00b3a14a0072c5209d5ac2a4ed0389d3245ca8142094a58316b72ac0034a8c0f28c91b03d2ea50c0774833082b9e14804d2e9e5a5029d5c34b80922a5982416b41692de442188d5154298b5a354290cda0007a63a67b66e820c574b3128000bac5c73d7a902716b4002c74cb9a05716b40071ceac061095e5a904ea7570d2e0248a85a4b7910862354d50a433680016196196f274b002d68528002d34d3420a57869b3184005968054ead71227081356142037a8b97424011d8acb53caa913607b4004d34ca014e85e5ad25015a30b901ad45cba79142305a8b67c00698c212b85359cda0620a57849b318506328ac4f741582b3850412a7b69b41c280a515bcb5aa361270b4125409cc6e29a7154298b5a000786b867a40159a8b4bd4a000f3cf3d44e91ade24821001e7a1053ab45c89c203d46508229ced9d0927704214caf2a685181ed000f3cfa93b821046579404e832e4114a76ce9c5908e2942e5f0019ecf0568a21527681c4e91ae16482125b89a90534c5609cd60106de89a6d06b0028f6552d6a55c1186d04590278b13a69cb30482d680018619d5840923ab4d2003461702538a9b740522b8b4a92a0e42716d53800d065c0aa0d5add01264e2d4a2c8395c18b54e0752806b34a91850ae68c56813bc8a0291c535be1c5900aa0d66df429018da3d34ca053ab67891042549306a0f682d1dcc00b3a12a3a84207b47a84309b4000]
def c11_9 : Holds (lvl 8 11 5 GE L12 L11_9 B11_9 = true) := ⟨by decide +kernel⟩
theorem g11_9 : AllGood 8 70781333153792 15 11 L11_9 :=
  lvl_sound (by norm_num) geq g12 L11_9 B11_9 c11_9.out
noncomputable def B11_10 : List Nat := [0x234e38cb8e30a5976248b139c0002e99658e1a0b3d2cc0195ca0005cb4c75032719a46b8742c248510db39ba2831456b400132d34d379142305a8b67c001e59e7a81938cd235c3a002cb716402a8359b7c0ba8190a3b4d45ba1421adea4490dd241029bda42b9a315a0002ef9638618521341a8dbcde0136db4167a598032b940002e5aebaebabc1581b48a5420001cb1c758490a21b6737400596595303a89c24dc202b8dec0850d5a62a502a55c4b01893ba5891642b400030e30e30a4927316b857c00069b61a8435bd48921ba005d70c8c145225a9edf005a6a95712c0624ee80b051432b8796a9c20d99044abd34a5891642b48573462b400074d7aeb54ab8960312774000e9d75b00a192bc54dbe004d34e449d410ea2da7015a7208a4e62d5173813420a57869b31841b5813c28a54c254ab8960312774000b8e1902a1cb43d0dde2b7b021435698a94007ae7c822939b0d45ce003025436978a1bbc1f0428a0734f6d6821490da9c246ef401a8a4b153dda106cc82255e9a52c48b215a0057192052bc34d98c208c26ea184dd492705568d062a0f30a02e9c9a5144ed00122864af14d6f940c851da6a2dd08a406370f4d32920814ded00003db4c30c3237904a1568bbc016fbe82cf4b300657280001df2c71d61242886d9cdd00058e186070c4942b2f77803c3830654912a7bbc2f02480b4e72d768002cb2cb951432b8706a9c013cf1c58513a2b498da0277520134ba89694281938cd235c3a2831456b40008cf3e72cf5032719a46b87400039f39f380b211bd2c5cbe00073cf9c8129d5ae244e1001e79e4f0a14c293670803cf9405721a36b89c07ca02b93518dc4e08c15066a1addf281938cd235c3a000230c30e34ab268315079840026587206ca90434f7784dd4804d2ea25a500061a5303a89c14dc200d421adea4490dd0962604af12d52a15cd18ad00074e70495726a31b89c0269ab5813c18a54c204d00a9d5ae244e10075702d284af3a0c1504aa5aded0046c20846f4b172f86a4027319b857ce16482d26b51281692e60c581c9d1c503925a000d8e38efbec6e409522b16f800030c36db68024315a9b77c001edbe10ed34a562693806db5627b308a419840d83c354d8a921ce0959d2acc2246143a10528db49da0005c71c77d159caacc2246100038e38f25662914ae0d380071cb98463b25a1079c00e8a2ec07750530827460a51b9837cb09214436ce6e8000c35c0dc952586e2a700bb9810a2cb545be00dc992a4562df21b8a85315c4ca003216405a7389b7c28ca01541bb5ba1688de4422d91d0d12b04da34c12d0da001e186d866c4f6a11483308000c30c39b2341578a609c001869ca4359d092b84e0037a2046138b957c20ab83541dc9425086b7a9124374000638e1cd283b124589ce003c38a6342507b19bc06962604af12d52801e11ca8ec59426f40dcb1bd2a015a0951406a7382bbc83664112af4d288b1936547a20b50ae68c5680018642ae0d50772908033782b056914a840240d9d312bcce894153026b7ab4015282309bdcc3e5a2379108b64743c9d2c00b5a14a69825a1b4001c73c1cc9146e5aa270038e4a2ec0775093080747850a6129b38404209d92d34bce87369b15a204b4007b98120cd2b5c3e01cc91856a6e1f23988295d34c4a05698ab37401275340ae2d6803bc230510dca9be0a45140dea2d9f24011d8acb53ca056142037a8b9755226c0f6828dbb1c51204ba0a41379b47a84390b4000,0xfae5c719f068ceb74800075879679d15aa3c2015a1cd8453a21dc8453a026dbe79f0eb6c694800f9638e39dbd212c20026fc3db21ad2038e79f5628470d2e0b4801284260dd8b73465a400ad38e1d96d0e90132c74c73b4a72584003cf87654b3a4131cfba1763859402a4043b2da1d2009561306e81386ba68772114e8007585968772114e8019e1c1a33dad201f12a6c8f49e76f484b087694e4b08002e5968772114e80186bc3b2da1d2044a9b23d2b9e75648eb081e7456a8f089417270e801068ce4b4c4a9b23d25c5b9a32d245a1bb2d2044a9b23d27b90d31a4ac05aa15c2a0992e44d714009ab5a09456d0eb2602b968498e2d0000db0c383b6547a40030c38756b34a404ab098374128c21a5d2df3cad4250c69e1b300f0728ad49d122b3c22812f4a70c576800b4cf6950147ba382cc0242cb1bd27484ead08a049d2bc315da012ac260dd0035d34a308b97403a0245874e809d6114ab09837400c30d28ee025d00e88151e185b4637a61d96d0e901688d91e114b38290756a940a59814c3ab54a4ab098374020d19c9692e318b976534a20b4118c5c9b2ba5105a128c22e5d04a02938762dcd196922d0dd969020d8151e976ba58492301541d102a3c2d4252b16831d8390c22cd42000]
def c11_10 : Holds (lvl 8 11 5 GE L12 L11_10 B11_10 = true) := ⟨by decide +kernel⟩
theorem g11_10 : AllGood 8 70781333153792 15 11 L11_10 :=
  lvl_sound (by norm_num) geq g12 L11_10 B11_10 c11_10.out
noncomputable def B11_11 : List Nat := [0x1b5cb1c9a28ec55008db3cf2c9aa06cd50003493b08a7449b30a87405d72cf3cf3eac0950c5a1e6f0000596596596c610e24956b378001b3cac698e1502a631b85405cf2ca05aacd500b3cf3cfab0214356879bc00165965b1842093d5acde002a631b85403d2242acdd1280e6e1d004983a0675b6d72ca98c6e15006c77c73cad84e295001b6cf3cada84e15006db2a368b1541f743952601a8bbc3a1ca9500b45dea891425b40005cbac72b3168a540128c2065d1c71c72b3168a540071ca2d8e85503d50e5ca805a2ef0a872e4c0351778e019096d0000c30d73b0214a56879bc0018659d810a42b53cde009a28ec5504a0395874f3e04189d6e68d27015318bc2b128c46b634e13802cf810627ab95349c09407250ec4a311d58ab84e0268a3b154000db0cf0cac698e1500076c30cace18695000d34cec095285a1e6f005967604a902d4f3780a98c6e15004c74c73cad84e295001b4cf3cada84e15004d32a368b15413743902651a8bbc3a1c81528b45dea891725b4001c71c72b3168a540071ca2d8e85503d50e40a9c5a2ef0a87204ce351778e019c96d003cf8106b7529a349c07955b0c1aa40835bd14a9a4e6590123b402a6314856251acd4869c271128d67442ae138681a496d0004a3b8097528c22e5d1260eac1d00,0xf4a86d30bd120344af2260d149e186c2680f50b7250800c3641307b289a58401ba900b41a5d4c219d0e006e89669000249ac013a748b002eae186ce461702934b0800c365740a831b928401b9a00c32955cc21a6d2080dc56a90001449226e96596ec463700934b0802c365470ab328918405ba018c5934d2c21a8ee0492415e9000e38eeac8350617250801c375461ab328908403b8218c5b154ac218eae04a5141e9001a6267ac0931a5a0261948ab025a0ed57306a2804da06e98de5500a900786344ac07683d4db418a821368b1a63759042a40f56ad0024692da2ac58c0951e690d4a431368000186982e58e99e182930c3d49a5e6000174cf3cf0d20814ded0004cf3cf0d90c05e096ea6100078e7bb0da9c4d0213600b3dc66d4e299009b01e634e0b308c57283b140297856a94b024c69680009961861a4a9903da0016596586ea240d67134908004c30cc5e815a2e492500386ed63260a5094d8033b410257a9689438dac9a51403362915604b400133c30d240c9e2d00b0d24149e2d00d24d41e2d1254c9e2d00aeb72830b641a95853040c8f6815a6ed57306a2804d81d5202acc9a46144a9b23da02dc8a3d31c1660003c70c30ce95041ed00071c71c3712506a84b9384001e1866e340ad705292802c37b915302648a6c019bd08295a34c4a1ec564d0a8219b0d12b01da00079e18674082f1680386740a2f16806748a0f16874a82f16804f3bc2a05309cd942a810637b409cf7a9b683150426c0e8b015646d230a29518ded02d6451daa0cb300018618614246f368018614482f3680614286f36814846f3680471bc22853094d9c2a913607b408dce082d946a5214d12303da01bd5ab40091a4b6026d452098deb30006186ca402f0697530800c3741306b289a58409d48983c5a0061b89a03542dc94203e68901e2d00e2950de6d1e810e26d00f4c3a916078b400ea4d81e2d2a44d9e2d00e69181e2d268919e2d22918de6d03cde1024ac596a50708e12a344d729a948626d08a56379b48a54679b4000,0x9df9df85b0461a40134d75ab2781640ad758b7416a400b0c71a9b0568408c71ab905684ae16c11869001c31c6ae415a100719a58b264168c9e0596cf1c6a6c1961058b7416a401c7850b416a4066962c9916ac9e05900137c71c7850b461a4000c35d62dd05a902251405a98701456a616c11869002cb2e06d01969016885d2195a29718656ac9e05900b0d62dd05a90ac6a4815a185b0461a405a2971866251405a958b7416a4000c30e16c118690032cb850b416a405872416a468a415a185b0461a4006a4815a11a09456846ae415a101a920568561c905a985b0461a40068a542191a297586466962c9901e1c0515a91ab90568421c0515a91a29758646ae415a1005a217486468a542195094a8316b72ac034128ad08cd2c59322c03a0b52a1295062d6e55816ac9e059000]
def c11_11 : Holds (lvl 8 11 5 GE L12 L11_11 B11_11 = true) := ⟨by decide +kernel⟩
theorem g11_11 : AllGood 8 70781333153792 15 11 L11_11 :=
  lvl_sound (by norm_num) geq g12 L11_11 B11_11 c11_11.out
theorem g11 : AllGood 8 70781333153792 15 11 L11 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g11_0 g11_1) g11_2) g11_3) g11_4) g11_5) g11_6) g11_7) g11_8) g11_9) g11_10) g11_11)
noncomputable def B10_0 : List Nat := [0x5cb1d33c3a01237568491c00058e99e1d00939cb4228e00072cb0e804a1d94d247000e38740248f2d06a3809e79e840d5a1e490500013ce9963d083931c4aa0e00b1e881184e255c700f402d0e4a69238a01947268351d4210ac6f2482800273cb1e841c990e56070058f4408c2e72b03807a02587613491c501323c8c1a8ea1075983624140006187420e4c912a63800c3a20461789531c01d0824b3c1298e2881159e244c7509bacc23100a008e38e8064e095d185011c74032e64b08c2823a019782534614518cbc292030aa01538694720c00013ce9963d0c0131bcaa0e00b1e8a0184d255c700f40c50e2a69238a09147268351d42e0ac712482800273cb1e8600990e55c70058f4500c2e72a83807a05278613491c504923b0c1a8ea170568392414000618743004c8f2a63800c3a28061749531c01d0a034bc1298e28a0159d244c750b9ab424900a007df7e8184e095d24500fbf40c2e64b092281fa06178253491451b0bc292048aa05137694820c0004e7963d0c39301caa0e00b1e8a11840e55c700f40acf04269238a09647218351d42f0ac0724828000c30e861c981254c7001874508c20f2a63803a14769082531c51422b03c898ea178563492014009a69d0349c0aba10a0134e81a5cc56108502740d2f02a68428a36978124051540ac6e329041800030c3a18726409531c0061d14230b84a98e00e851da60094c714508ace12263a851da60d4805001e79f40d27042e8a2803cfa06973218451407d034bc109a28a28da5e14500855034a3a89c10600030c3a0693825741140061d034b992c208a00e81a5e094d045146d2f0a48022a84d1a5e0940300082b1a14bc50200237d33c31056342978a040046fa678620ac6852f140800237d33c31056342978a0400267874e2406d308a3803c3a60421389571c01d30210b9cac0e2981085e254c7538c81a94230a003c3a68021349571c01d34010b9caa0e29a0085d254c753b081a94248a003a68421039571c53421083ca98ea76903128451414d0842e12a63a9da40d46108514ed206a5082284158d0a5e28100011be99e1882b1a14bc502000b2c3a71208653491c0161d38a84131a48e00e9c542188d24714c0852f02a63a9c642148d18500161d3a884131a48e00e9d442188d24714c8052f02a63a9d842148d245001d3ab04091a48e2991ca42054c753b484091a28a0a64729801531d4ed210a268428a76908523411420ac6852f140800071c3a41207698351c00e1d213038cc1a8e00e90641d8a0d4714a084cf12263a9064e149c185000e1d249038b41a8e00e92441d8a0d4714b004ce92263a9184e149c245001d24b038941a8e29610981e44c752349c093828a0a58426709131d48d270a2e0428a46938527011420ac6852f1408006db6e940c5a1249c500db74a0e3268c50281ba50419836271452838cc23118aa50419786230c00db74a80326ec50281ba54016839271452a00cc3b118aa54016789230c0374a8e3206c5028a54719386201548ac0e32704182951c660d880551b483a8a4106294d065e09803082b1a14bc50200008df4cf0c4158d0a5e2810005961d38940329a48e00b0e9c560098d2470074e2b00c469238a60492781531d4e33004a68c2800b0e9d4a0058d2470074ea500c269238a64091782531d4ec3004a6922800e9d5a0084d24714c8f22104a63a9da60054d08505323c8c01298ea76980213451453b4c0129a08a1056342978a0400038e1d209384b41a8e0070e9065c09a0d47007484ce12306a38a50462789131d4832e6a500c280070e9245c09a0d470074924e0c306a38a58062749131d48c2e6a50122800e9259c0860d4714b08c40f2263a91a5cc4a0145052c231384898ea4697351802145234b9a94008a1056342978a04002ebaf4a06c30924e2805d7a5076134928140bd28248c1b138a2941d861248c5528210bc34986005d7a5406137928140bd2a030c1c938a29501861e48c552a010bc4b186017a54761039281452a3b09c4900aa45630197820c14a8ec3072402a8da50145e08314a68c2f0520184158d0a5e281000038e1d389423481a8e0070e9c5a10a40d470074e2d092406a38a60495782131d4832f0a460c280070e9d8a10640d470074ec5092206a38a64059782131d48c2f0a46122800e9259e0840d4714c8eb2104263a91a5e048c145054c3b2a19080ea4697851302145234bc291808a1056342978a0400165974a06d30824e2802cba50769341281405d283b4c18920a2941da61048c5528214bc0b186002cba54069371281405d2a034c18938a29501a61c48c552a0133c0c98600ba54769031281452a3b4840918aa54726081930c14a8ed3002462a89e1590064c314a68d2f0240184158d0a5e2810000e38f4a064d0f2282801c7a50826379141403d28394c1b0a0a294dca6118405528214bc30986001c7a57026389141403d2b81341c8a0a295cc9a12440552a0133c48986007a57826039141452bc131a4880aa54726089130c1530eca864202a89e1590244c31530eca86420184158d0a5e281001530eca864200800]
def c10_0 : Holds (lvl 8 10 5 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 8 70781333153792 15 10 L10_0 :=
  lvl_sound (by norm_num) geq g11 L10_0 B10_0 c10_0.out
noncomputable def B10_1 : List Nat := [0x278df4cf0c0d1c4aa15a490004f1be99e181a389542b492000278df4cf0c0d1c4aa15a4900046fa678614f0ad2642888007d33c304a85693217440099e1823d2b4990c2200f0c11e15a8c865100608f0ad34426880478569321a44068e2550ad248000278df4cf0c0d1c4aa15a4900046fa678614f0a472c2888007d33c304a85239617440099e1823d291cb0c2200f0c11e14aa584d100608f0a474c32880478523961a44068e2550ad2480008df4cf0c29e1864c9511000fa67860950c3264ae880133c3047a61932584401e1823c30d192ca200c11e1866894d1008f0c3264b4880d1c4aa15a4900026786312f4406ac87803c31890a2735643c018c49d103ab21e05e0e88115a4f501c8b43a921a003c31809a2735643c018c1bd104ab21e05d22880d5a4f50418b4ba921a0031803a2795643c0c205139ab49ea08915376243402e874410ad27a822459cd490d141122c8ea466a81e05a5094cb000786213144e6ac878031397a2085643c09bc51022b49ea703169852434006212744f0ac8781380a2745693d4e122a70c486804dd288215a4f53848b41a921a29c24592148cd52040b4b92996000c40e289e5590f0269144e0ad27a9e0054e5890d009a3d1042b49ea78016935243453c00b24a919aa47016982532c009a0513c2b49ea78915036243453c48a9a3101aa47815096232c14f122c86a406a91e0564188cb148f02d264a0580d1c4aa15a49000013c6fa6786068e2550ad24800237d33c30a78259361444003e99e1825412c9b0ba2004cf0c11e8964d86110078608f04b46c3288030478259a61344023c12c9b0d22034712a85692400046fa678614f02c724a888007d33c304a81639257440099e1823d0b1c92c2200f0c11e05aa494d100608f02c744b2880478163925a44068e2550ad24800133c318972a045633c01e18c48153a2b19e00c5e0ca825590f031265408ace7a80e5851d4a0d001e18c04953a2b19e00c5d20a82558cf0306e5408ad27a820d851d4a4d0018c20153cab19e0600ca9d15a4f5044a89bb121a017432a095683d4112c286a4e68a08951476233540f0a3284c658003c310982a745633c0189bc1504ab21e04e5ca8115a0f5381b0a42949a00313802a795643c0849953a2b41ea709513862434026e85412ad07a9c25850d4a0d14e12a290c466a9021465c98cb0006269054f2ac07810382a745693d4f00a272c486804d1ca8255a0f53c030a1a949a29e01452588cd523828cc13196004d00a9e55a0f53c4a881b121a29e2544d1880d523c1084b29960a78951436203548f04320ca658a47851932602c068e2550ad248000237d33c30a78129365444003e99e182540949b2ba2004cf0c11e84a4d96110078608f02546cb288030478129a6534454c3b2a190822034712a85692400059618c4b9281d321e00b0c624095ce990f00631264a0f4c87817832504a693d4072ac8e2506800b0c602495ce990f006306e4a134c87817482503a693d4106ac8e2526800c600c95e6990f030804ae74d27a822558dc490d00ba192845349ea0895643127345044ab238919aa07856941232c00161884c12b9d321e00c4e5c9422990f026f04a094d27a9c0d59204a4d001884992bc5321e04e0095d29a4f5384ab1c0921a013742508a693d4e12ac8625068a7095648123354810ad2e2465800310382579a643c09a412b85349ea7805639124340268e4a114d27a9e01590c4a4d14f00ac922466a91c15a6048cb0026804af14d27a9e25580c490d14f12ac082466a91e0942458cb053c4ab200919aa47825901632c523c2b4989016034712a8569240000e386312e4a08d467801c3189025746a33c018bc19284b521e0624c9411a9cf501cab4390a1a001c3180925746a33c018ba41284b519e060dc9411aa4f5041ab4b90a1a003184025796a33c0c0192ba3549ea08925376143402e864a12d507a822559cc850d14712ace84206a81e15a5084cb00038621304ae8d467803137825096a43c09cb92823541ea70356982143400627004af2d4878109325746a83d4e124a70c286804dd09425aa0f5384ab4190a1a29ce55a10840d52042b4b90996000c4d2095e5a80f020704ae8d527a9e0094e5850d009a39284b541ea78056932143453c1ab4a1081aa47056982132c054c3b2a19081ea78925036143453c4929a3081aa47825096132c1530eca864206a91e0964184cb1530eca864205aa61d950c8409000012b1a0cbc50200]
def c10_1 : Holds (lvl 8 10 5 GE L11 L10_1 B10_1 = true) := ⟨by decide +kernel⟩
theorem g10_1 : AllGood 8 70781333153792 15 10 L10_1 :=
  lvl_sound (by norm_num) geq g11 L10_1 B10_1 c10_1.out
noncomputable def B10_2 : List Nat := [0x270e37d33c2a2559d084cd00046fa67873ce0001861861ce003e99f5270a48ec20e804cfa98352476107407d4c2291bb083a2a61d490d841d0544ab3a1099a000237d33c39e70000c30c30e7001f4cfa9375648210740267d4c1ab239083a03ea61d58d0841d1530eac86420e82a2559d084cd0004f3cf3cf39d3c2b4a108160009e79e79e69e058d1481b000db752684cf0a20c81ba948263751064549c133a288329a0716845235c03752e84c70a20c8a98426735106535002ce8a46b82a5e098d144194d438b02291ae26a1055c188d70544ab3a1099a00008df4cf0e79c00030c30c39c007d33ea4dd9520841d0099f5306ca8e420e80fa98462375107454c3b2a19083a0a895674213340013cf3cf3ce74f0ad284205800279e79e79a7851346206c002ebd49a293c3083205ea52148dd841915270a4e8c20ca681d861148d700bd4ba291c308322a61149cd84194d4030ba291ae0a978523461065350ec208a46b89a8761405235c1512ace8426680009e79e79e73a7856942102c0013cf3cf3d4c3b2a190836000b2ea4d159e084190175290ac6e420c8a9385674210653410cae8246b802ea5d158e0841915308ace6420ca6a0195d048d7054c3b2a1908329a8765041235c54c3b2a19082e0a895674213340013cf3cf3882b1a14bc50200279e79a3725846105404f3cd4192ba3082a09e6a1d48d184151530eca86420aaa61d950c841300004ac6832f140829a5e1490c4505468d2f0a201800,0x8df4cf0c3714025396a83c2544ab399081a0009e37d33c34a8956732103400019e79e79cc3b2a51082e00030c30ce61d95008697003e9814a2b1c0d3b204c092558dc6a1900468ad3034ec9c50094e5aa0f00013c6fa67869512ace64206800033cf3cf3984627a5105c000618619cc2313828d2e007d3029461375a86409811cb0a3ad432008d1865d6a1938a0129cb541e0001c71cf0c4158d0a5e28100038f1c724082c70b4ec80077df923016485a7640269c91a0b042d3b209ce61195e8841d07308cae0434e92a2559cc840d0000679e7cd420ab8311ae000c30e6a1059cd4817001cd018ac3b1246268e0541189e34d040b3a291b209a8315076248d34e02d08a46c89a78160452364e2804a72d5078006db6e680c561d892300db734702a08c4f181b9a381570624844d1c0aba310429a0816745236400db735062a0ec49181b9a731580624844d398ac2310429a7016845236403734f02a60c49089a7815346208534f02c08a46c800e1149e45a9f1cc232bd1083a0e61195c0869d2544ab399081a0000278df4cf0d2a2559cc840d0000679e79e73084cf4a20b8000c30c33984267051a5c00fa605282c6eb50c813023916475a864011a0b4bad432714025396a83c00038e39e1882b1a14bc50200071e38e481184e169d9000efbf2460c290b4ec804d3923461085a764139cc22b3d1083a0e61159c0869d2544ab399081a0000cf3cf9a8761405235c001861cd4230b9a902e003a94752806138c54a42938309c69a085174623641530ea480c271a69c1461188d9134f0a208c46c9c50094e5aa0f000baebd4a3a940309c60175ea52149c184e302f5290a4e0c2708a9485273610853410a2e8c46c80175ea61d490184e302f52e8a500c2708a97452836108534e0a308c46c805ea5e1490184e1152f0a486c210a69e1441188d9001c20abc9353e3984567a210741cc22b3810d3a4a89567321034000038e39e1882b1a14bc50200071e38e481158e069d9000efbf2460ac9034ec804d3923456081a764139cc2293d3083a0e61149c1869d2544ab399081a0000cf3cf9a8465701235c001861cd43b2a18902e003a94756802138c54a42b38109c69a085674123641530eac804271a69c15a1048d9134f0ac08246c9c50094e5aa0f0005965d4a3ab40109c600b2ea52159c084e30175290ace042708a9485673210853410ace8246c800b2ea61d950c842301752e8ad0042708a97456832108534e0ad08246c802ea5e1590084e11530eca864210a69e1581048d9054c3b2a19083e3984527a610741cc2293830d3a4a895673210340000e38e3d18cbc292030a001c71e8d85e14902450038f46d2f02480a28279c4158d0a5e281000381b4bc092528a00d85e1492a4509402b1a4d38e0031978524a6142408ac7134e38120356789a41d35084ae0c26a80270a697852431140534bc28a190a1a8456709231c0548ed306a202800]
def c10_2 : Holds (lvl 8 10 5 GE L11 L10_2 B10_2 = true) := ⟨by decide +kernel⟩
theorem g10_2 : AllGood 8 70781333153792 15 10 L10_2 :=
  lvl_sound (by norm_num) geq g11 L10_2 B10_2 c10_2.out
noncomputable def B10_3 : List Nat := [0x618618738011be99e18660f02528cb4880008df4cf0c33078129465a44000186187206e2508ad4f800c39083127456a7c01c843891a2b53e24e1049c15a9f483c0921ab536000278df4cf0cc1e04a51969100046fa67861512ace842668007d33c39304157826a940099e1c9a00abc1354a00f0ea51d58e04825007348e4d002a7280389517426a3460f02528cb4880008df4cf0c2a2559d048cd000fa67860728a2f04d5280133c30349517826a9401e1d4a3ab1c1084a00e691c9a0144e500712a2e84d468c1e04a519691000061861c98389422b52e0030e4e0049d15a97007270e2408ad4b89384127065a5c0712a2e84d468000c32078a1345696401904250b9ab4b2081d284e15a594d020b3c129ba0032038a174569641024509bab4b29a801674253740406942f0ad2ca6a10581c94dd135082ce04a6ea41e0490d5a9b00004f1be99e1983c094a32d220008df4cf0c2a2559d084cd000fa67872608a2f04d5280133c39340517826a9401e19ca3ab541084a00c291c9a2544e5007122ce84b468c1e04a51969100011be99e18544ab3a0919a001f4cf0c0e5055e09aa5002678606922af04d52803c3394756a81209401d4c3b2a19084a00e2459d0968d183c094a32d220000c30c39307218456a5c0061c9c010ba2b52e00e4e1c84115a971270e4280ad4b80e2459d0968d00018640f03468ad2c80320841a7356964103a0d1c2b4b29a04617825374006407034e8ad2c820481a37569653500c2e84a6e8080d069e15a594d423083929ba26a1185c094dd483c0921ab536000277d33c0e5049e15a9f0099e071224e8ad4f80f0384129756a7c01c2093cab53e9a7856341206c00165961cd0432ba091ae002cb0e6a0195d048d700587350eca08246b8039a8465701235c4e1512ace842668002cb29785634a10640594c22b39d08320a5d158e28419498429238b53a00b29385674a106414a42b1bd08329380524716a7405268acf1420ca4e11481c5a9d1270ea4802d4ea69e158d0481b0000e38e1cd0432ba109ae001c70e6a0195d084d700387350eca08426b8039a8465702135c4e1512ace824668001c7297856341a0640394c22b398d0320a5d158e0681949842923b0d3a007293856741a06414a42b1b8d0329380524761a7405268acf0340ca4e11481d869d1270ea480c34ea69e158d0481b00004ac6832f140905a40d4a1e85094d2f04a6022800,0x1b5cb8e7008e39c239c9e38e294d91e50001d34cb1e7000f3cb1e7009e38e295d8d25000f3cb1e7009e38e29518de5009e38e294d91e502335a429786100c1d3214bc2880639a856742104c0001ae99e1ce00165961ce013c71c523392ca00165961ce013c71c522b934a013c71c5213ab4a0464748b2f0c20182a3469785100c734a90c4e0298008732456961cd509a586235479618914de5a98237654019c010e6c84b2c291b23cb0a48c6f2d4c139ab200ce02094d91e5825463796a6091d58c067004d13a2b418aa02189d4d25852763496095d8d2509a2745683154042193ab4b086ae4d2d4c31b92a00ce0843672596a615cc9900671530c8e4a603382689d15a0c550041a13ab4b068ae4d2d4c31ba9200ce0834672596a615cd8900671530eca86421382689d15a0c550013484b0ec26a800,0xfbefbe99f14aec6928001e9a69a714a8c6f280079e79f14a6c8f2804f1c714a6c8f2813c67350ac8e240d800037d33e78ce6a1591c481b000061b69c531aa3ca0099efbf14cea692801e9a714c8a6f28079f14c6a8f28461268a4f0c34e80394528761a7514c6a8f28000186ba714a6c8f280267befc52bb1a4a007a69c52a31bca01e7c529b23ca11849a293c30d3a00e514a1d869d4529b23ca00019659613484b0ec26a800b2e3a8936547120a40171d44bb29a0905208ea25d950c482913849a293c30d3a000b2e3a9836547120a40171d4c3b29a0905208ea61d950c48291181ca2943b0d3a002ce6191d4a80670730c8e4b4033a295d8d25039824756a019d14a8c6f2914a6c8f280001be99f3c67350ac8e240d800030db4e298d51e5004cf7df8a675349400f4d38a645379403cf8a6354794230934527816a7401ca29438b53a8a63547940000c35d38a53647940133df7e295d8d25003d34e29518de500f3e294d91e508c24d149e05a9d00728a50e2d4ea294d91e50000c71c709a75648123540038f1d449b2a3908520078ea25d94d08429047512eca86421489c24d149e05a9d00038f1d4c1b2a3908520078ea61d94d08429047530eca86421488c0e514a1c5a9d000e730c8ea414338398647250a19d14aec69281cc123ab050ce8a54637948a536479400030c30c31256039a4780400267abc2184d0933e03d5e24c128499f0af12614824cfa40dc4a115a9f00061861c81b894232d2e000c30e4c1c4a115a9700dc3ad31a4a43ab51a4b14c6a8f28036287124e0cb4c81438920765a642e912460ad518050c249e196990ba1c9402b54605d0e48215aa3481b89422b53e00030c30e40e085d15a970006187260e4308ad4b805e1da94d2521d968d258a53647940171438297065a640a1c1483b2d321748293056a8c0286052f0cb4c85d0ca6015aa302e865210ad51a40dc4a115a9f00012b1a0cbc50245a97826301142534bc129808a49a68725301540824c06b30f43800]
def c10_3 : Holds (lvl 8 10 5 GE L11 L10_3 B10_3 = true) := ⟨by decide +kernel⟩
theorem g10_3 : AllGood 8 70781333153792 15 10 L10_3 :=
  lvl_sound (by norm_num) geq g11 L10_3 B10_3 c10_3.out
noncomputable def B10_4 : List Nat := [0x4cf0df7df598a4762301ac000f96196dc8a19283c355e00071c76cc525481e1aaf00467b6dcc511bb0822da000db6c8165d05a0eaf00dacc3d321908561c144925a0eaf4d411bb2a00da0001f2c32d79143520786abc000e38eb98a49283c355e008cf5d798a27361045b4001aeb902ca38b41d5e01759876a43210ac3828a14b41d5e9a827365401b400058e38e5cd013a0a9c356000b2cb2e42861d58d0a1000659852bc0b4a14205604217839a1c8e2a064d513180071c71e6805e1490da1000e39d02bc0924b4205064218a9371c046a8e3512d1808e30a957862431840414eb308c2628ea561d89005901503b4c18aa0a39a587610426424d33c288192e0009db5c72e349a678510325c00039e79719053acc23098a00071c71ce805e14925a1001e9b82c920b41d5e04dc165085a0eaf08e2406ad51318e6961d841099000061863c6540ed3062a828000c32cb30a1785694284001a640a2e92d07578132051479683abc0118a3ad44b463a9587624016400163c71854abc31218c2002cb2e42961c58d0a1009a7314c6e4208b681398a67321045b40118a3ad44b463a95876240164000e38f340af02486d0804d33140529786abc0998a012cbc355e26805d094e1ab0118a3ad44b46004d66191e88c06b122804a6f0d57a6a18dc95006d054c3b2a19085ea9876543210b4238901ab544c639a58761042640004679e59e414eb308c2628000c31c32a07698315414001867cd0390a1ab4560033ea61d950c842b047314c8ea4063489a864751302a4934cf0a2064b800273cf3e429c560d89210079f412ea508c270827172056349a81c414eb308c2628001c71245039a8761c07a04ba945309c20c29c562589214c53ab20109d20158051c8e2a472389a90534c4611c4c9429a62344d3ab20091ce00230c30e682055d098e1001873410a2e84c7080312406937a581c46540ed3062a828000c31425036987a1c019d0428ba134c20e82055d09a614d43ab21890520142451c9aa0c7011ba8a4534c6008dc55229a63454b23a9180ce009e30a9856742138404152f0ca86228ea6159d0841901504bc289a30a39a856701246424d3b2c0091ae000,0x5cb7e33cf3e84c81161e5b100005aebae79f3144e6c208b68000b2cb2cb98a27061345b4000e38e628a0e5314cc803cf41a53869702840414eb308c262904c81d66299d00046dae59e7a09903acc533a0001cf3cb3c829d661184c500079639e834a70d2e050800b3cf98a67321045b40165cc5338109a2da03e84d410a1e5b1062840eb314cc904c81d66299d000119e79679053acc23098a000c302371548a698c01a0b994842b546116244e9c099f41a3392d2000e79e782d4bc312188a003cf3e825d4a1184e101f412ead08427083c829d661184c500079e1530ace8427080f0a9852746138447014e4c92a2748020a97865431147530ace8420c83a985274610647040a8f480003b6996788439aa5134e6001b0c30cf850127a34968c000e39e782c34a51b90c6003cf3419560a287b4078aa4c0139d3460d0654829a1ed4ac11bb5200d60001d71c73e504d4829a1ed00038e3972826ac1450f680071c7a14237598068400e40c83314a6e28014538297a684628a0e5314cc8000cb568397a04218c01ae912cf4a2065681481c4d229a633828a14b41d5e0032d2259c1468cad029038d241b4c61947520386abc0942b00c46f2382a561189cc630f52b06c4802c8004c30c33e15244c9c29a30003a658e62840eb314cc80030d2255e9840cad006912ae0c3465684a1580623791cf52b06c4802c8001c73cf4589a0673128c0038e3d0a29c14b83420073e504148e9a1ed00e02846eb314d089410563a287b462840eb314cc8003cf3410569a287b4079280c3d1a4b460d0414a69a1ed4ac31b95200d6015a2681d0c4a3382ca10b41d5e0650149ce1aaf054ac231398c600030c30e821c592548e9004618d21ac83934460a41d450e9a23250ac0311bc8e000c33ea61d950c8433001c483a8a1d31462290d641c986322c489d38133e0033e429c492194eb018438b24a95523084267a519c407c8538b24129d620658dd6900a93d4ac1b1200b20a9876543210c5068ce4b4800381b20cc52938a0f30a71589624840ac028e47152391c4c9429a623010a4843539a8a702416395a864254c32b99083a000]
def c10_4 : Holds (lvl 8 10 5 GE L11 L10_4 B10_4 = true) := ⟨by decide +kernel⟩
theorem g10_4 : AllGood 8 70781333153792 15 10 L10_4 :=
  lvl_sound (by norm_num) geq g11 L10_4 B10_4 c10_4.out
noncomputable def B10_5 : List Nat := [0x172c71c30e1584a68d1c230001638e1870ac325468e118002c73c34125306a7897c00078658e1c2b48d1381a46215a68490c1e3209298353c4be0000cb1cf3d04980d661e87000186186824c06b50f238007412056379a81c20904a9bd340e412356089a77c000fb67963870ac253468e11800173cb1c3856192a34708c000e59659c80a3b2d4166001c71ce4051d9628b3013c0d281b123cc620a551da80c63209298353c4be0004cf2c70e15a4689c0d230007963870ad3424860f180072cb31602597a84cc00e398b012cbc526609e06940d891e631052a8ed4063190494c1a9e25f000061cf3aa53cb401098e003cf3ce41c59294a330079e62c412b4e9198273a854721906cc1d4392a4b086681a503624798c0006186720e2c90a559800c33162095874acc139d42a393480e60ea1c95018673414aa3b5018c60046a795802131d0346ac0852f1882975640a138c8246ac1134ef80007db3cb1c3856129a34708c000b9e58e1c2b0c951a384600072cb2cc2451d96a0b3000e38e61228ecb1459808e28540d891e631124a8ed4063190494c1a9e25f000267963870ad2344e06918003cb1c38569a1243078c0039659b0812cbd42660071cd840965e2933047142a06c48f3188925476a0318c824a60d4f12f800030e38d691da60084c7001e79e61282cf4a519803cf3615092a748cc119c5123a8c83660e29095e58433450a81b123cc600030c33094167852acc00619b0a84943a56608ce2891d5a4073071484ae0c339a24951da80c6300254bb2c01098e8a1356072948c4493ab20509c6412356089a77c00099e1befa34a90d401b8e000b1db6d1a4968421cc70036db66a4350d2e819807db352a1684907cc0d9ba54842b09660dd26a019487342b094d1a38460002c75d74691a5208731c00baeb9a90c534ba06601f5cd4a9861e413302e6e941304c2b9837498a06521cd0ac325468e118001d448258d229c70a2412c694f03900c61c96699f02b4a10d401b8e830147a52968c43a101cad0b46403187259a67c001e1a69a34d10ac01b8e004d36cd49aa065d033009a66a502d4920f9813374890a5612cc1ba0544b290e685691a270348c00269ae6a4d1432e819804d3352861a7904cc099ba404d130ae60dd022a59487342b4d092183c600569a21780341d06148e2a52d1887490325a168c80630e4b34cf80035126039487a1c289301cd43a0e4037128956a7c0ad2294410e63a1d0ca4055aa31060e3492ac51900dc4a255a9f00ad234e410863a1d0e48055aa31060f4292ac51900dc4a255a9f023c498528933e000,0x4d77cf0c30c8d1c262985730000f965961921b8342c8d6600071c73c3430a1279568d4000618720864af02d57800c32047953816abc0a86e03144d308095a1064dead0003eb965961d182093cab46a0001c71c34735068291acc001861812b240c9bd5e0030ca11d64c186af02ca41039b0d421947580362ab4000e38e5a1ba84c530966002cb0c4d1c94261aaf0059706804af22d5781525c9a2804e10a4bab05411da001c71c81652058deaf00386328ea406d1578166a185cc81210cd3b101ac25a00f0dc49411a4e2a1022d4bc131808a71a5386904284094d2e64300a29e854c18a12610f52b08c46030800030cf05cb1cf0dc49411a4e2a10002678e78604a308d26f568003c73c30251486937abc0058e8b52f04c60228072051489637abc0a482b3d411da71a538690428400058618618128c2349bd5a000b1cb0c4d0095e61aaf000e18ca02c39b155a00c650149cda2af094d2e64300a29e854c18a1261000786186469012f4c2b9800b3c39047253816abc01e1921c033ac8d6600d0c1c4aa55a35040872af02d578094611a4dead00059e1d4c3b2a19086a0034738065291acc1421acb830d5e1940587362ab4017068e4a122d5784378095a612cc2920acf5047680668189cd612d3d4ac231180c20000c30c30d14640d8a1e8500018618682d210546ea280030c26a145cc99210068346ac1052f184a1352076988d01282cf44a788003e73e745a97826301140018614702ae8c530827729456381a06401b9020d1c2b4b20261d690d84a31c082a3d2082e65210ad51a00d095e85a710001c61c694d2e64300a280030c0e9c56258921006112eac854271803271549a688d060842f2ad58808de49184c16a190e0482c734b0c8244c91e9000c30438517a2698407bc4a2b195083200de611a8c144990814e4d122a728037804a1326596423c1ca85130c69820647a41c21294e45899205393448a9ca04873920156a8d0748acf2421888953647a4000,0x4f1bf0c344af2813c6fc30d12bca013c6fc30d12bca03edaed342a50e80daed342a4f082ef342a4d08f2344ad080daed142a4f282ef142a4d28f0344ad282f0f42a4d290e344ad290c344af28013c6fc30d12bca03edaed342a50e80daed342a4f082ef342a4d08f2344ad080daed142a4f282ef142a4d28f0344ad282f0f42a4d290e344ad290c344af2803edaed342a50e80daed342a4f082ef342a4d08f2344ad080daed142a4f282ef142a4d28f0344ad282f0f42a4d290e344ad290c344af280268f124b40c480,0x11bedbc8d12b4200f1beed442b30804f1beec344b30803cf3bb0d12cc203b0a12cc2ce284b30b4510acba0d0284b2eb3d10acc23b510acc2004f1beec344b30803cf3bb0d12cc203b0992cc2ce264b30b4510acba0d0264b2eb3d10acc23b510acc2013cf3bc8d12b4204f3b40d12cba13b38d12cc23b0d12cc2009a3c492d0312507893124a644153c49ab2009600]
def c10_5 : Holds (lvl 8 10 5 GE L11 L10_5 B10_5 = true) := ⟨by decide +kernel⟩
theorem g10_5 : AllGood 8 70781333153792 15 10 L10_5 :=
  lvl_sound (by norm_num) geq g11 L10_5 B10_5 c10_5.out
noncomputable def B10_6 : List Nat := [0x278df761a2598402c78c601699c9008df6dd468a5a10237dd868966100b1c71705a68241805a672407614259859c509661681a259741a050965d671a25984761a25984008df6dd468a5a10237dd868966100b1c71705a68241805a672407613259859c4c9661681a259741a04c965d671a25984761a259840030c3681a2957400c3671a2958403761a29584751a2968407601295859c04a561681a259741a004a55d671a25984761a2598409d41e24c4929910a0f1264348c8941e0d04aa59b01544a3b29809a00,0x77db65a21897401e71f6d9688625d001e71f6d9688625d0238e3691a2587408e3681a25974238642a57948742a5694001c71da468a15d01f6d9688625d0278e38732a5694087324569618c915e565a2189740278e38742a569408742356961908d5e565a21897408c92a24d59c04b054f126ac80258a6a0d195c05300cd423ab1813600,0x2c77db658a912740072cb658a9217401c7658a912741f6d962a449d00237db651a2987407db651a289741f6e2914d9e5001c74d38a453679400b2cb691a2587402cb6912a587413873a456948734a56962914d9e500071c7692a1587401c76921a587413873a456948734a56962914d9e5006514289755850a25d578a9126415c50a259568a91274658a9127400237db651a2987407db651a289741f6e28d519e5001c73cf8a354679400b2cb691a2587402cb6912a58740f874a356948743a569628d519e500071c7692a1587401c76921a58740f874a356948743a569628d519e500651328975584ca25d578a9126415c4ca259568a91274658a91274002c70c3658a912740030d5c68a61900d5868a61d19468a61d0030d5c68a25900d5868a25d19468a25d06580912755a02449d8a374569415e0244998a36457948a354679400719a847563026c0cd423ab01936503784219a67c13b1ca43a9050ba18e521d4a805d281bc210cd33e023693487250a174349a4392d00ba503784219a67c05348f0ac602a800,0x9df6d94aa065d0071c7652a8917401df6da609685d000b2cb651a9827402df6da245689d002c71c769a21587400b2cb58917a2640b58916a27468915a2740071c75982a1764075982a16746982a157406982415756609059d59827a1641660905d959826a17469825a17400237db651a9287407db652a819741f6da60a855d009cf3d5c6a4a1903d586a4a1d1946a4a1d0071c75982a1764075982a16746982a1574068915327562458c9d59827a16416245cc9959826a17469825a174008c30d5caa065900d58aa065d194aa065d00b0c35982a1764035982a16746982a157406982501756609805d58917a26416609c05958916a27468915a2740278d4291e09a4c6501054a3b2c189a2a948765301740541290c26ea68a6921d840d5d0b348f0c2064b800,0x3c646b9650634cea803edb0d4492ba00e38e3b294c50ba00b9651426cea82e59418d33aa003bedb0cc512ba00e38e3950bb1c2a00e3950b39c2a0d12344ae80d12284ae8ec4870e134a38862438a09751c4550e62ca803b1241b84d28e218920e825d471154318baa0c33144ae8004679ecb34250e811ae59418d33aa00fb6c35124ae83edb448d12ba00618651426cea8018651426cea830d4492ba0c21124ae8640a8742d0f38820543816a79c4542ec70a8019029a50b43ce20814d205a9e71150b39c2a0d12344ae80038e3b2d48943a01e79650c346ea807965062d4ea832cd0943a0163a8523c13498ca01c8e51e95a0065051426cea81398c34aa55290eca602e82a9473658017450634cea800e3a8ca1bb54014a1464d1daa00a53448d12ba032c909c3a4a087034f2ce82503781a49674c33144ae80430092b4e6c794810dc6a25990b530e8c4602c800,0x9e37db69152a87400b1c71d966a049d002df6da546289d00031c30d964a285d005df6da086695d001c71c71e28c1d05649b50038f146e082b24da81a454aa1d001c71c76a52189740171da5c28d20496d0d2f4069024b69a9604a5d002c76790a145328b433cd00a29945a6a2915874069152487509962864dc31084d0b4326e1885c0c9969000233cf65a98127400c362a8915741f6da454aa1d002c71c7659a8127400f3cb1c14a4d059e299001e58e0a49262cf14c8065a98127402cb1d4810dc6629b100ea4068e3314d8869518a274068219357558924c421e992b53ca10418d205629341087a64ad528e410634869152a874000c70c365928a1740030c30c0964e0691d99000618604a92e3470cc8062a89157405c31d4090e059ea7100ea046902cf538868219a574069518027549926068dc192d33cc10a185205269381a47064b4d2f0428614869152a8740071c82921c58e55d05409062af2ce94251e858e0b1013a9ca4393050ae14090e45a1e992853a4931c0d2023593470218a65c29021c0d4bb325a074321986a40b530e8c46030800]
def c10_6 : Holds (lvl 8 10 5 GE L11 L10_6 B10_6 = true) := ⟨by decide +kernel⟩
theorem g10_6 : AllGood 8 70781333153792 15 10 L10_6 :=
  lvl_sound (by norm_num) geq g11 L10_6 B10_6 c10_6.out
noncomputable def B10_7 : List Nat := [0x13c6dae5ab9d40932001edaeae26550c80dae5ad0b91c322b8994532000658e2ea0d52480fb6bab89954320058ef8ba834d1201638e34aec12482ea0d3448099638d33a849201638d2bb049203ad1389c322d0b91c3201638ba834d1203cbb510c29825a25da886140d2d0d302bc9200f2ed4250a60968976a1285034b434a0cf2482b89945320004658e38e352a0ce4800186196b50264ec802e58e334a0ce48058e334c0ae482c50993b2ae75024c8007b6bab899543201e7ab8d11c320b9638d4b02b9201638d4a833920ae26550c8036b902a4d0b3c1aa571328a6405731829654090e45a1e990a049262d0f4c9408e2459d2a700019638ba835492006186ae75024c8018618d302bc9200618d2833c920b14264ecad40993b2003e19638d302bc9201638d2833c920ae26550c801b52a1c894383a1a9524c4a1c1d102a4d0b3c1aa0573081264814ea0591e71040a7142c8f3895c4ca299000b1c9411e04e69950ba834d1200ec54f082072ae862a78410935744a08f02734ca805c0e558925034719a86c41281a38cc5362175069a24005c165a095204781a396642902438d49b325203471a9869c0b5308ec46031800,0x739396434a0cf280fb6cb43052e811861b14528cba04e590d2833ca03edb2d0c14ba0daeaf43052c82ead43052e8cb43052e832a0c14baac83052eacc0d13b20ae83052cacc0d133a34c0d12ba0011861b14528cba04e590d2833ca03edb2d0c14ba0daeaf43052c82ead43052e8cb43052e83298c14baac63052eacc0d13b20ae63052cacc0d133a34c0d12ba0006186d23450ae80186a514e32c806a514c32e8c514a32e804e0a2d128b829344a334a0ce480ba843492254a0cf28434a0cf280d21024aeac840933aaf43052c82c84093b2ad43052e8cb43052e814081a2b3cd1e00,0x98e38e9bc9aa534200269965bb21cd2c200596596f26a94d0801e596eb34c87080596ce13428a651680b6790a145328b43aca351c20003a638ef26a94d0800e38e3bb21cd2c20038eec74a93080e3b2848d2391c5a01d9640691c8e2d0f26a94d0800daebaeec8734b0806f4b308c4603087a95846230184d22a4f1480099ea0f092744c308174612035987a1c82ad12546e14803d6610c1e885970da83c249d130c205978a3406128494ad3042e614800033c31c33dc568e1a410a10001e18e19ee34a70d20850800795a63485d19668e101e54d81210c30c32074953816abc0118650e8b260c35788de9661188c061000186186408f2a702d57801f0ca11d64c186af0fbd4ac231180c20079536a48403e73e74612035987a1c0038e39ac80d239345a0071cd424691c9a2d03a32cd1c2059e8a32d40e507580f45916a07283ac3a32cd1c20b08e072542d198d1c262944ab003c9aa13425966f21428ac516823791a6203584b401659b84d0a2b145a07de685880d612d03ca9b52420ec8722b09ee832ac15047684719a605823ac07ba48ab05411da11e46981608eb0f2a6d49082881a3d414b462347098a615cc0ca3d401b12d6000,0x1ce4f18e38e38ca8134520003e18638e1a502b98b4c14a0009cb1c747268519a30c400e3a3c12b08549d21e0d6486990194c1900b520003e18638e1a502b98b4c14a0008d71c7467283015a9c400e3a4392d00b49d21ce165a84901944a280b52000f861863b9029c534a0b200030c31dc094e5aa105900061867145202a8eda800c37891326a0456401bcc09853122b20e289c05525b52502b98b4c14a0005cb1c6251c094e9b5013a8141cb53a0b2631409587a2b4046a4106f4d282c984d01e1668ad02cd0418923b424a315209687c4000d9658e38e8e0a642d314e8002c71c74082396157a740038e8534f0c206ae8492a801673574d2ea43148001659658f02128eac4751800b1d1c1485aa4e070ac292070f4569e0d64869901900058e39b0a482c3d15a0275706214a9381cea40683512cc806d44e51e1882a30b40239acd15601c650aa0d59c2b094a06432f0d8859c290e614b702529cc083b1522975316a400173cf2c78019425673a8c00b8e810a4d5226e38516497830a2b4e70b2d42480c8002c71cc5925e1428ad011a82314d409b8e725038a149664036a63284d0e15186181254de8ab00e2f254ca70815845a03791286c5530eca86421b811a8e5c0614a92c3920b520006186346408ad2f1a805d65c4c298921934b951c28825a00b5891326a04764cf2542b060968150da284a5c212313c184d28e200b5802341697a6428411cb0a3d3272501943a68b40a934f0c2064c91661a9cc842b02ca5400b3993249586237a10ac34d43992a00da000]
def c10_7 : Holds (lvl 8 10 5 GE L11 L10_7 B10_7 = true) := ⟨by decide +kernel⟩
theorem g10_7 : AllGood 8 70781333153792 15 10 L10_7 :=
  lvl_sound (by norm_num) geq g11 L10_7 B10_7 c10_7.out
noncomputable def B10_8 : List Nat := [0x6b8b9638e386e24ad087341a80005d33cb1c3712568439a0d4000b9e38eea3470d20850802c7715a38964028403ba89d402349421c54ea10258a12b8931a52000265861861b892b421cd06a0002cb0c37531a6028948400e1bad09831424c200dc4d6a50a18210e34a692500d08a05581290004cf0c37549268a013840161b89d2cc32104200dd650820d86a10e346a90124d0920d5c0a900279d77589a6423108404e9bad4c231180c202dd6628d0184a10e528070b42da8000f1c30c30dc495a10e68350000e3861b9a8d3104c2420070de944c0992261006e62b5248d01087a15342908684324ac0748001e7861b9ad0b4c102420070dcc6965a09021006f4a620904d3087a13540829684728ae0348011c6bbc2d4b09920420233de56a0c5810a100ef4b128064c3087920431a586d400061861b9d0a9304a4420030de8c548192621006e74a2528c11087a3512490688412490274800fbe5bc4ad09031a4201f1de6168408d921006f34b002468d087a310256498d400db69bc4d28b19024201b3dea25491804e1006f530a08642d087a301249568d4016386f46204ac931a800de10c05689a610f0068a3452d0a604c19e9003748301a56298438421ac950b428924067a41cd20166885a13d180924ab46a00774038a1569284381a44a9530c26952178a41cc21256898613c90218d2c36a070483a9561284e528070b42da87954368a4000]
def c10_8 : Holds (lvl 8 10 5 GE L11 L10_8 B10_8 = true) := ⟨by decide +kernel⟩
theorem g10_8 : AllGood 8 70781333153792 15 10 L10_8 :=
  lvl_sound (by norm_num) geq g11 L10_8 B10_8 c10_8.out
theorem g10 : AllGood 8 70781333153792 15 10 L10 := (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append (allGood_append g10_0 g10_1) g10_2) g10_3) g10_4) g10_5) g10_6) g10_7) g10_8)
noncomputable def B9_0 : List Nat := [0x8df4cf0c0d04a5d5a030011be99e181a094bab4060008df4cf0c0d04a5d5a03000fa678612ead06428480133c304956832172401e1823ab4990c1200c11d5a2484c9008ead06432480d04a5d5a0300011be99e181a094bab406001f4cf0c25d48e185090026786092a470c2e4803c304752986132401823a91cb0c12011d48e1864901a094bab4060007d33c30976183254240099e1824b0c192b9200f0c11d864c960900608ec3124a648047618325924068252ead018006db6e40c55e0990700db72102a6e4c8381b90815732641c49c0aa39300e90716842531400db72e02a704c8381b97015832641c4b98aa41300e9401687253140372f02a064c83897815342601d28e2a10c462825e0550c98074a38ac03118a251c5a0c940501a094bab40600008df4cf0c0d04a5d5a03000fa678612e4b06c28480133c304925836172401e182392c9b0c1200c11c962584c9008e4b06c32480d04a5d5a030003e99e184b8b1c12a12004cf0c12458e095c90078608e2d304a648030471639258240238b1c12c9203412975680c002ebaf20642f0ac83805d790821375641c0bc8410b9ab20e24e0851d5807483a8c21318a005d797021385641c0bcb810c1ab20e25cc852158074a028c39318a01797821035641c4bc109a2b00e94721086531412f04286ac03a51c860194c5128ea3064c0280d04a5d5a030000fa678612e2506ca8480133c304912836572401e18238949b2c1200c11c4a2594c9130eca86420480d04a5d5a030005965c8192bc0b20e00b2e42094dc59070172104ae62c83893825471601d20ead082462800b2e5c094e059070172e04b062c83897325481601d280ad0e2462802e5e0940c590712f04a682c03a51c942058c504bc12a18b00e9472580163144a3ab418900a03412975680c00038e3c8192bc30a0e0071e42094dd850700f2104ae6c283893825476101d20ead08426280071e5c094e1850700f2e04b06c283897325486101d280ad0e4262801e5e0940d850712f04a68c203a51c942184c504c3b2a19080e9472580613144c3b2a19080a98765432100c004c3b2a19080200,0x26786fbe270e8a412c88007c32cb138705249644003c60718d89a41382b4a204d2081d5a514480aba3119e0007c32cb138045279644003c60718b89a14382b4a204d0a01d5a5144830ba2919e00078c0e30b13452708694409a2903c34a289065741233c011c71c489bab2011a02309248567311c1c943ab2008a001b5cb1e38c001c71c78c00f2c4c215d09a51016260b0e84d28813052748694412490ace6238008e38e38ce4a1d5900450011c71c712c6e2a804680131327485096440992042bcb2289504167323c0264090af2c8a259c0550c8f1128ca0e246782492159cc47000471c71c67250eac80228008e38e38963751402340078993a2c04b2204c9c161259144a8230b991e098765432104512ae0c28647898765432103c12490ace6238008e38e3012785634904011c712e2c68a4068238976134520344c3b2a19081a98765432102c00264f0ac09208260951d84c7072ead084202800,0x267be1861c1081b2ba4a60007cb2cb0c0e1451d8a5500038e3870602a8ec52a80030c382103567493c00604b06c28f27802683154793c62d20a4e9088001f2cb2c3038154762954000e38e1c1828a3b14aa000c30e0c0851d964f0018129c30ba49e0094e059d24f18b04a93a42200071c712803657494c016587120cae82467802ce15d18a404f070ae84d20278e19d14a4051000e387122e8ca6047801ca1195cc640f0508ca6e32078e19d148245100024f0ac692090480d59e2470924f0ac06238006d72c70d0480d59e24700079638604306ca8f27800b1c302138657493c00e704e8cb2027828365741903c924f0ac06238000c30c3012785634904001861c4a32838919e0030e255d058c08f00662520cae908831209657484482406acf1238000c30e01084dd5a5300986068a30ec52a803834150762954412818b3a49e312906574844009860682b0ec52a803834510762954412980b3a49e312096574844009281c33a4a63857462901441c13a32848a249278560311c000186186024f0ac692080030c389465701233c0061c4aba309811e00cc4a4159d211062412ace90890480d59e2470001861c0210b9b2ca600f0c0d145e18a550070682ae0c52a882503617493c62520ace908800f0c0d055e18a5500730eca86420a882530617493c62412ace9088098765432104c704e8ad20288382745609144924f0ac06238000c38e301278563490401184c12a3b098e0260951c58c7403891a32c9a00303821475691c01c0aa39348e897563412034060e2508cb24800]
def c9_0 : Holds (lvl 8 9 5 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 8 70781333153792 15 9 L9_0 :=
  lvl_sound (by norm_num) geq g10 L9_0 B9_0 c9_0.out
noncomputable def B9_1 : List Nat := [0x11bedae58e24ace07128b800237db5cb1c4959c0e251700011bedae58e24ace07128b8001b5cb1e44a1811d4db002e58f22e4c090a6d802c791782046536c03c8bc302129b6249e141184db48b3c02291b200172c796127048536c0163cb0c1023a9b601e5861c1094db12c50a08e26da545e01188d900163cb38902429b601e59c601094db12ce4a09026da5586011c8d9003cb3c082129b6259e081144db4ab3882411b2096785042136d2acf008246c895678042136424ace07128b8000237db5cb1c4959c0e251700036b963c8943183aa36005cb1e45c98c2151b0058f22f0460ca8d80791786302546c493c29830a36916784052364002e58f2c24e610a8d802c796182307546c03cb0c39812a36258a14c1c51b4a8bc20311b2002c796712308546c03cb38c1812a36259c94c2051b4ab0c20391b200796781302546c4b3c11828a3695671408236412cf0a60428da559e10048d912acf080426c84959c0e25170000dae58f2250c68ea0d80172c791726348506c0163c8bc11a3283601e45e18d0941b124f0a68c20da459e0d14819000b963cb0939a4283600b1e58608d1d41b00f2c30e684a0d896285347106d2a2f068c40c800b1e59c48d2141b00f2ce30684a0d896725348106d2ac3068e40c801e59e04d0941b12cf0468a20da559c4d2081904c3b2a1908369567834120644c3b2a19083298765432105c000268f04b20c180,0x1f6d72c71e30001df6d72c65e14d1881b00046fb6b97194b3c1a288320001e38e38c49e14c1a51b00038e62ceb20509180731657902848c18ba9483424689156047238400e62aed205091831275906848d12e2c08a47080c495e41a12344ba882311c2225d581048e10cbc29a31036000237db5cb8ca59e0d144190000f1c71c624f0a08d26d8001c731675092848c0398b2b84942460c5d4825a123448ab20391c200731576092848c1893a84b4246897164052384130eca864211a25d450188e1130eca864210865e14d1881b000471c71c6028f04b26c18008e38e24558d1c81f011c712e2c68a40f82389751346207c4c3b2a19083e9876543210740009a3c12c830650783124962414bc1ab2008a00,0x46fb6b963acbc31a108360002c77db5d42448d19e290000618658e028f04b26c18007db5c71975640823840cbab20141c259786342106c00058e38f122ec084a7180789716045238c44b3882129c65091234678a4002658f1224e08ca73802c789172046539c03c493b020a9ca2249d81144e5448bb02129c6002c789721046539c03c4b13820a9ca22589c1144e544b8b02291c600789672041539444b3902289ca89671042538c024eac81126f865d590208e1032eac805070965e18d0841b00000618658e028f04b26c18007db5c71975604823840cbab02141c259786342106c00058e38e270a408cf3180713582047698c0992c0233cc69876543210a4001e58f30ace862413802c798576431209c03cc2bb218904a2615d90c842509c290233cc6002c798765432109c03cc32ba18904a26195d0c842509ac1023b4c60079867543120944c3b2a19084a13258046798c024eac09126f865d581208e1032eac085070965e18d0841b00001861860b30824e6c480030c3057941283624006182bc48921b1208e301478259360c000624f00ac87248127035648924acf12248606804820d591e492b41c892381a15a25048dc0d44bab1a0903e008d41e0c4925890a0f064328c4941cd04a618d014c23ab1808e00,0xedae59718003c636b971bef2846ad080003c636b971bef2648ad08003efbefbe65308ace0228007df7df39287564011400fbef26c84b083ef26a84d08f2648ad08000e38e3c600dae58c4b39a2903e008df7df79423568400b05276831948c02938c1b4a4606572831949c00a42f06d29181949e0c652700ca4306f29386259cd1481f0011befbef2648ad080160a4ec703291805271386948c0cae4703293801485ce1a523032939c0ca4e019484e1e5270c4b39a2903e007c9260d59c045052f06ac80228a24d195c04b00c49a32b811a00,0xe59659659c4a3ab0811a0001c71c71ce251d58048d000daebaeb12ce68240f801b5cd5a2449d00d0001861963a14bc2b1808e00030cb1d249e1580c470036ba6eca42701293872165098349cb12ce68240f800071d34cd1e2441948d00165966cb0e432815802cb3568721940ac099c3b2ca108560e1d5a50842b3b2909c04a4e00071c73658721490ac00e39ab4390a485604ce1d9650482b070ead2824159c8594260d27000a3c4983291a6743809521440291c30ba4a23568912740340001861963a14bc2b1808e00030cb1d249e1580c470036b9eeca43061293872165908349cb12ce68240f800071cf3cd1e2405948d00165966cb0e252815802cb3568712940ac079c3b2a4908560e1d5924842b3b290c184a4e00071c73658712490ac00e39ab43892485603ce1d9524482b130eca8642159c8596420d27000a3c481b291a6743890251440291c0b23ca2356891274034000618618093c2b1a482000c30e0480d59d24f00187006428ecb278238d0a5e158c0470001861c1081ab3a49e0030e0c0851d964f03efa493c2b0188e000341278569048f05206ac23847895032611cacf1224680f80071893465702340c4a3ab0191a82103657494c11b1c3a29048a218e1d14a405141081b2ba4a601f03852746194401c293a0b4a282103657494c0712ac8e2406800]
def c9_1 : Holds (lvl 8 9 5 GE L10 L9_1 B9_1 = true) := ⟨by decide +kernel⟩
theorem g9_1 : AllGood 8 70781333153792 15 9 L9_1 :=
  lvl_sound (by norm_num) geq g10 L9_1 B9_1 c9_1.out
noncomputable def B9_2 : List Nat := [0x236d71c71d6259d0048e10000e38e38e6a10824f2c48001db5cd1624499c0d309a90243cc60000c30c71cc161c5a50890005b6b9abc4882311a63152097848c001638e38cc3b21a904a002cb1d40a44dda12d00ea04326ed0968357891046234c62a412f0918001c71d9c8e005525100e0a870d2e42889648710352ac6af12208c4680071648790352ac32a1c04b90a25209134867b400e470c2a928a61d950c842d068b1224ce06984d48121e630000f9e79639a842093cb1200030c70cc161c5a50890036b8e432ec090a728291760358494b12ce802470800233cb1e08c1145e5950058f04680a2f2ca82302348157961c6a10824f2c48001c7123405879654091822c3cb2a5638710492ac0129bc0824b0e2507319486441281a0cbc32256021349789c003e186181b42094baaa0030c0d9204a5d550060648e2b30c387cc161c5a508900058620a864d0f2a8105372684954a6d0e2528158023547169801c40ae62d09288205341687944a0c4270f29380237d80d1c562495011ca3ab4008e4135207869440526f0c208a390c54825a1d10912cae02467800,0x6d72c71c360315482799400099e38e1a1289b403caa00172c742978563011c03a29c3883492a6092748153940005861861a1289b403caa000b1c348531627095403a4ab9b0c010e690214375894001e1861a4290b49839e006c70d1608d9c424f0062048b0c6f3786d0944da01e5500058e1cc3b2a19085e00356823741093c2e90a62c4e12a802d61885e4c10f229c3883492a0483705192654d30ea864212800030c30c342103568791c00061861a091bac8430e001c3209741638544148398aa43226340875912b4001f19f1a14bc2b1808e005e342865371903c01a811c0b23c9e10414e5ca1913818aa4134d60205381647944c6522ea10968000df0df49573618021c00586802a52c70e88250341987644c4720e830b6807d60dc085258f08042a712ce79cc049255a2b00367ab43a11c809e00d619e48500cf0906a2e0c52a80347382015693c2381948c2b227835140629ac0a4d08326e07920d45c18a5502039c4b128a26521973804b439c2b2489056000,0x99e7c6017191beec7284b0801e58f1811beec52a870811beec52a69083edb414a9a3a0db394a9a423b14a9a4200165871811beec728a50811beec7284b083edb41ca12ba0db39ca12c23b1ca12c200ba68cea251207080f4675182903841b3a8c49023e02d19d64a040e108ceb30420708d9d4624811f01b3ac894203e00,0x46fb6ea1268d080fb6bb4049a2ba036bb3849a2c20bbb049a2c23a849a34200fb6bb4049a2ba036bb3849a2c20bbb049a2c23a849a3420012b3c49a0ae0,0x11bedb2849a43a006186ca12690e80186af26090c806ad26090e8cb26090e803edaed01268ae80daeae12690c82eac12690e8ca12690e8004acf12682b8c59e0941259072cf04a802c80,0x38c6d754930786407db5d6024d1d901b5d5c24d21905dd48e51a11d88e5161000c36d75803497640174d1a4c1e1504d164c1e191524c1e190033597826401641cb3c12a00b238975624017406250cea092d80,0x718ba6872c0f0a811beed2648b083edb449922ba0db3c9922c23b49922c2011bedaeea6492d0802679acb03c22079a4b03c2a21cb03c2a03edb449922ba0db3c9922c23b49922c206cea523081480]
def c9_2 : Holds (lvl 8 9 5 GE L10 L9_2 B9_2 = true) := ⟨by decide +kernel⟩
theorem g9_2 : AllGood 8 70781333153792 15 9 L9_2 :=
  lvl_sound (by norm_num) geq g10 L9_2 B9_2 c9_2.out
theorem g9 : AllGood 8 70781333153792 15 9 L9 := (allGood_append (allGood_append g9_0 g9_1) g9_2)
noncomputable def B8_0 : List Nat := [0x133c37df08567321428007cb2c3085237614280071c30861732542806db058462731281b058726431280584127362a00491d58c60007cb2c3082573614280071c30816372542805d70578624312817057826431280578124362a01851d48c600071c30812736542802cb057461832280b057416832280574218362a01891c54c6001c70574623812807057326481280673124852a01891d44c600051c960d82006d72c70147258360800f2c70184567322802c701785643228070174658322802735648128051c960d8200030c30187624352800c301786243528030174528362801736248528051c960d82004d30456832172813045287613280461832572a140c59d086013042583617280416872532a15c058d08600412836572a11881c54c6211881d44c60147258360800030c30184267352800c301782643528030174258362801742638528051c960d82003cf045678213280f045238617280461782532a141184dc8600f042578613280416382572a14c1851c8600412786532a1095c058c621095c184c601472583608000c30456732182803045237618280461732582a0c551c9806003042573618280416372582a0d851c940608765432102a0d951c480621d950c840601472583608021d950c840200,0x1f6d72c712560378438007db5cb1c49580de10e0007db5cb1c49580de10e00132c78126047535802c78172046535807817604253588275046135a059c1148d2002c78612047535807861704253588625047135a145c1188d2007867104253588672045135a158411c8d208675042135a159c1048d22159c1084d2125603784380007db5cb1c49580de10e000f2c78126307545802c78172306545807817630254588275306145a059d0148d2002c78612307545807861730254588625307145a145d0188d2007867130254588672305145a158501c8d208675302145a159d0048d22159d0084d21256037843800030c38126347505800c38172346505803817634250588275346105a059cd14812000c38612347505803861734250588625347105a145cd18812003867134250588672345105a1584d1c81208765432105a159cd0481221d950c84128765432103800134725806080,0x1b5cb1c77c001db5cb18753462058007db5cb7ca19cd1441200077df7c49d4c1a116001c0959cc612200985cd61227816045238800859cd6122785104623887856041238861d4d188160007db5cb7ca19cd1441200077df7c49d411a0d6001c0958dc612200984dd61227816405238800858dd6122785140623888765432108861d4d18816001f7df7c051c960d82007df563721840781f567312840788765432107a1d950c841a001347258060941cc49218a0e1891d440600,0x1b5cb1c350123476858006d72c758763421058000c30c30147258360800b1c320814365788201843657894048d1da1600030c33256107847801c37315042689803035174268986c82050d95e2001c37351042689803031574268985c80610d95e2004958c1e11e185640723881856402738961d8d084160000c30c30147258360800b1c320813465788201834657894048d1da1600030c33256017847801c38012435679803302148567986c8204d195e2001c38021435679803876543210985c8060d195e20049580de11e185604723881856042738961d8d0841600030df7c051c960d82007d41cc49218a141cc86118a7012345687800c49c1590e0a0480d591e0a567812340780c049d1960a00,0x133c37c00df1f6db6e1d950c842a0001c71df01f6d34d59c4e08116001f6cf3d59c60c8116006cd6091d84060e1891d440627846530168000c30df01f6d75d59cc861016001f6cb2d59e084d016006c8e151d84060a0d91d4406278543610680174d19449e00e203d1945ca00e20d949e0411e02d19609c40e211961c840e2365278104780d95c86101e00,0x133c30c360341578298007db7db58024316798003cb1c36410352879800f0cd405d09a0a0c5d412188a5023167488800b7cb3501742682803cd41049e18a0c5c161098a5021376848854687210388004d75d3254730861980035c33175048622803cd05409a1ca0c1492185ca52031847688578461032880076c73052486172804c731705842628031230574869810523768498105326748995e11840ca2151a1c840e2000cb150234867980d041949e0a564780321880c15c5a108a520134867885786401238800,0x1f6d74cf0c0d159c4a2e0006d74cf0e0159cc493200174cf0e1019cc4972004cf0e1141cc49b200f0e11580c49f200e1159c048f221159cc4832034567128b80006d74cf0c2159cc493200174cf0c1219cc4972004cf0c1161cc49b200f0c115a0c49f200c1159e048f221d950c8432876543210b80000959e0d04e0,0x1f6d74cf0cc159d04a320000c30c30c4959e00d0e00030c3234786015a800c3238476015a803238746015a8248673015a9c158d04a360006d74cf0c4159e0d08e00174cf342678015a804cf348276015a80f348627015a8348672015aa1d950c84360000959e0d04e31672504848386725401480]
def c8_0 : Holds (lvl 8 8 4 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 8 70781333153792 15 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
noncomputable def B8_1 : List Nat := [0x37c5d33cf3cde191484360006d74cf3c8e1d59005200174cf3ca11d58c052004cf256378104680f256748103682567831046a1d950c843a0000c35d33c4959e00d0e00133cd589e0411a03cd59ca0411a0d59e08411a234786015a80033587264014838672540148de0995005a0312675048580,0x1f6d76418235740134567802b8]
def c8_1 : Holds (lvl 8 8 4 GE L9 L8_1 B8_1 = true) := ⟨by decide +kernel⟩
theorem g8_1 : AllGood 8 70781333153792 15 8 L8_1 :=
  lvl_sound (by norm_num) geq g9 L8_1 B8_1 c8_1.out
theorem g8 : AllGood 8 70781333153792 15 8 L8 := (allGood_append g8_0 g8_1)
noncomputable def B7_0 : List Nat := [0x1b5cb1c4940d9d06006d72c71250367418006d72c7125036741800b1c195cc850e01c149cd850e0185cc950e716045232801c095cd850e0059cc950e75104623280085cd950e756041232875604213284940d9d060006d72c7125036741800b1c194dc490e01c184dd490e0148dc590e716405232801c058dd490e0094dc590e75140623280084dd590e756401232875640213284940d9d0600030c194d049ce00c184d149ce0148d059ce716345202800c058d149ce0094d059ce75134620281d950c840e75634120287654321029d950c84060076543210080,0x175d34c09944d1d6005cf3c09854d1d60030d58c85d00e06d40c851d8e09d158c04a006d33db27456301280032cb120653473802c4c90195d61d950c841650321476380071db025346170801d584dc810e04940d9d0e765432104801053462709404d099ce09d8d1440a00,0x1b5d33c30345612768005d33c370563124780133c3740631257803c3745031267803745601237874563120780d15849da0005d33c307563124780133c3047631257803c304573126780304567123787654321079d950c841a0000959cd0460,0x1b5d33c33056412778000c30c312567034180030c8d1d8055200c8dd1805520919cc05526053412788005d33c310567342180133cd09d8055203cd189c05520d19c805527654321088000959cd046316250472837625401280,0x36c4cf3cf3674521088005d33cf23756401280133cf274563012803c958dc410a0959d040ca3456701288000c32cb125670341800b356271042835672104288d1d8055200335726401283762540128dd9490052036521740380,0x1b5d33cb1dd950c84260001345670268]
def c7_0 : Holds (lvl 8 7 4 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 8 70781333153792 15 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 8 70781333153792 15 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d360154323002e79ec0a268460030d84d0940c020ac68420133c31056342100596ca08246602d890054cc329a090184158d0840038eca08426601d890144cc32a1908184158d084032a1908080,0x174cf0c0d1449940099e1b0298923803c364031257006c8a0246e1914c481c068a24ca00133c3065312470078608c624ae00c115848dc32a190839950c84140004ac68220,0x174cf0cc150499c001861892b01a0800c90d8054c11b200a9940d049a40038e1882b1a10801cd098054c1a3280919950c84240012b1a08880d0558c131a288180,0x5d33cb1d950c842c0009a2b0128]
def c6_0 : Holds (lvl 8 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 8 70781333153792 15 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 8 70781333153792 15 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x133cb1d50c8438004d14098]
def c5_0 : Holds (lvl 8 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 8 70781333153792 15 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 8 70781333153792 15 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 8 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 8 70781333153792 15 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 8 70781333153792 15 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 8 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 8 70781333153792 15 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 8 70781333153792 15 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 8 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 8 70781333153792 15 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 8 70781333153792 15 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 8 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 8 70781333153792 15 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 8 70781333153792 15 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 8 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 8 70781333153792 15 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 8 70781333153792 15 0 L0 := g0_0
end Case8_1

end SparsePeel

open SparsePeel

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H3 := by
  exact SparseBounds.value8 (found_of Case8_0.g0) (found_of Case8_1.g0)
