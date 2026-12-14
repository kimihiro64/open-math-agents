import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2
import Mathlib.Data.Fin.VecNotation

/-!
# Sparse triangle goodness through order six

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

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem upper3 : Erdos1182.F 3 ≤ 2 := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun i j => i≠j ∧ (38 : ℕ).testBit ((min i j).val*3+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (532626 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 5 → Fin 5 := ![0, 1, 2, 3, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem upper4 : Erdos1182.F 4 ≤ 5 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j => i≠j ∧ (2254 : ℕ).testBit ((min i j).val*4+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (532626 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 7 → Fin 5 := ![0, 1, 2, 3, 3, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem upper5 : Erdos1182.F 5 ≤ 7 := by
  let G : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (533150 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (532626 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 9 → Fin 5 := ![0, 1, 1, 2, 2, 3, 3, 4, 4]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem upper6 : Erdos1182.F 6 ≤ 8 := by
  let G : SimpleGraph (Fin 6) :=
    { Adj := fun i j => i≠j ∧ (545360154 : ℕ).testBit ((min i j).val*6+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let R : SimpleGraph (Fin 11) :=
    { Adj := fun i j => i≠j ∧ (649195563651347488628968623064480 : ℕ).testBit ((min i j).val*11+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let group : Fin 11 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  apply blocks_upper (by decide) G (radius G 0 (by decide)) (by rw [edgeNumber]; decide) (R.comap group)
    (triangle_free_comap R group (by decide))
  apply excludes G R group
  decide +kernel

theorem cover {n q : ℕ} [NeZero n] (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (place : ℕ → Fin n → Fin n)
    (rows : List (ℕ × List (Sym2 (Fin n)))) (maps : rows.all (fun r => decide (Function.Injective (place r.1) ∧ ∀ i j : Fin n, i≠j → ¬ T.Adj (place r.1 i) (place r.1 j) → s(i,j) ∈ r.2))=true)
    (sets : (((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard q).filter
      (fun S => !(rows.any (fun r => r.2.all (fun e => decide (e ∉ S)))))) = ∅)
    (hq : q≤n.choose 2) (G : SimpleGraph (Fin n)) (small : G.edgeSet.ncard≤q) : G ⊑ T := by
  classical
  have ecount : G.edgeSet.ncard=G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  obtain ⟨W,hGW,hWT,hw⟩ := Finset.exists_subsuperset_card_eq (edgeFinset_mono (show G ≤ ⊤ from le_top))
    (ecount ▸ small) (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]; exact hq)
  have yes : rows.any (fun r => r.2.all (fun e => decide (e ∉ W))) = true := by
    by_contra! no
    have mem : W ∈ (((⊤ : SimpleGraph (Fin n)).edgeFinset.powersetCard q).filter
        (fun S => !(rows.any (fun r => r.2.all (fun e => decide (e ∉ S)))))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hWT,hw⟩,by simpa using no⟩
    rw [sets] at mem
    simp at mem
  obtain ⟨r,hr,hdis⟩ := List.any_eq_true.mp yes
  have ok := of_decide_eq_true (List.all_eq_true.mp maps r hr)
  refine ⟨⟨⟨place r.1,?_⟩,ok.1⟩⟩
  intro i j h
  by_contra hh
  exact (of_decide_eq_true (List.all_eq_true.mp hdis _ (ok.2 i j h.ne hh))) (hGW (SimpleGraph.mem_edgeFinset.mpr h))


set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem placed4 (G : SimpleGraph (Fin 4)) (h : G.edgeSet.ncard ≤ 5) :
    ∃ e : Fin 4 ↪ Fin 4, ∀ i j, G.Adj i j → (2048 : ℕ).testBit ((min (e i) (e j)).val*4+(max (e i) (e j)).val)=false := by
  let R : SimpleGraph (Fin 4) :=
    { Adj := fun i j => i≠j ∧ (2048 : ℕ).testBit ((min i j).val*4+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 4) := Fin.ofNat 4 ((code >>> (4*i.val))%16)
  let rows : List (ℕ × List (Sym2 (Fin 4))) := [(12816,[s(2,3)]),
  (12576,[s(1,3)]),
  (4896,[s(1,2)]),
  (12546,[s(0,3)]),
  (4866,[s(0,2)]),
  (4146,[s(0,1)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding,fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne,he⟩)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem placed5 (G : SimpleGraph (Fin 5)) (h : G.edgeSet.ncard ≤ 7) :
    ∃ e : Fin 5 ↪ Fin 5, ∀ i j, G.Adj i j → (540672 : ℕ).testBit ((min (e i) (e j)).val*5+(max (e i) (e j)).val)=false := by
  let R : SimpleGraph (Fin 5) :=
    { Adj := fun i j => i≠j ∧ (540672 : ℕ).testBit ((min i j).val*5+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 5) := Fin.ofNat 5 ((code >>> (4*i.val))%16)
  let rows : List (ℕ × List (Sym2 (Fin 5))) := [(274960,[s(2,4),s(3,4)]),
  (82720,[s(1,3),s(2,3)]),
  (201280,[s(1,2),s(1,4)]),
  (205060,[s(0,3),s(0,4)]),
  (66340,[s(0,1),s(0,2)]),
  (213520,[s(2,3),s(3,4)]),
  (205840,[s(2,3),s(2,4)]),
  (213280,[s(1,3),s(3,4)]),
  (266290,[s(0,4),s(1,4)]),
  (66610,[s(0,2),s(1,2)]),
  (66370,[s(0,1),s(1,2)]),
  (81970,[s(0,3),s(1,3)]),
  (200770,[s(0,1),s(1,4)]),
  (213250,[s(0,3),s(3,4)]),
  (267010,[s(0,4),s(2,4)]),
  (82690,[s(0,3),s(2,3)]),
  (267040,[s(1,4),s(2,4)]),
  (274690,[s(0,4),s(3,4)]),
  (201760,[s(1,2),s(2,4)]),
  (201730,[s(0,2),s(2,4)]),
  (78850,[s(0,2),s(2,3)]),
  (77890,[s(0,1),s(1,3)]),
  (274720,[s(1,4),s(3,4)]),
  (78880,[s(1,2),s(2,3)]),
  (205120,[s(1,3),s(1,4)]),
  (78400,[s(1,2),s(1,3)]),
  (201220,[s(0,2),s(0,4)]),
  (78340,[s(0,2),s(0,3)]),
  (200740,[s(0,1),s(0,4)]),
  (77860,[s(0,1),s(0,3)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding,fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne,he⟩)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem placed6 (G : SimpleGraph (Fin 6)) (h : G.edgeSet.ncard ≤ 8) :
    ∃ e : Fin 6 ↪ Fin 6, ∀ i j, G.Adj i j → (541065248 : ℕ).testBit ((min (e i) (e j)).val*6+(max (e i) (e j)).val)=false := by
  let R : SimpleGraph (Fin 6) :=
    { Adj := fun i j => i≠j ∧ (541065248 : ℕ).testBit ((min i j).val*6+(max i j).val)=true
      symm := ⟨fun i j h => ⟨h.1.symm,by simpa [min_comm j i,max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let _ : DecidableRel R.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
  let place (code : ℕ) (i : Fin 6) := Fin.ofNat 6 ((code >>> (4*i.val))%16)
  let rows : List (ℕ × List (Sym2 (Fin 6))) := [(5517840,[s(0,5),s(3,4),s(4,5)]),
  (4346640,[s(0,3),s(2,5),s(3,5)]),
  (2438160,[s(0,4),s(2,3),s(2,4)]),
  (3282240,[s(0,2),s(1,2),s(1,5)]),
  (2437440,[s(0,4),s(1,3),s(1,4)]),
  (2364240,[s(0,1),s(1,4),s(2,4)]),
  (2179920,[s(0,1),s(1,3),s(2,3)]),
  (4400400,[s(0,2),s(2,5),s(4,5)]),
  (5456385,[s(1,5),s(3,4),s(3,5)]),
  (5379120,[s(0,5),s(1,2),s(2,5)]),
  (5386500,[s(0,3),s(0,5),s(1,5)]),
  (2118420,[s(0,2),s(0,3),s(3,4)]),
  (2295105,[s(1,2),s(1,4),s(2,3)]),
  (336180,[s(0,1),s(0,4),s(4,5)]),
  (5374740,[s(0,2),s(0,5),s(3,5)]),
  (2110785,[s(1,2),s(1,3),s(2,4)]),
  (5448705,[s(1,5),s(2,4),s(2,5)]),
  (4534785,[s(1,4),s(3,5),s(4,5)]),
  (3167265,[s(2,3),s(2,5),s(3,4)]),
  (2175060,[s(0,1),s(0,3),s(1,2)]),
  (5255745,[s(1,3),s(1,5),s(4,5)]),
  (2425140,[s(0,1),s(0,4),s(3,4)]),
  (340500,[s(0,3),s(0,4),s(4,5)]),
  (341025,[s(2,3),s(2,4),s(4,5)]),
  (206100,[s(0,2),s(0,4),s(2,5)]),
  (3297540,[s(0,3),s(0,5),s(1,3)]),
  (4338000,[s(0,1),s(1,5),s(3,5)]),
  (2425665,[s(1,2),s(1,4),s(3,4)]),
  (2180400,[s(0,2),s(1,3),s(2,3)]),
  (3489825,[s(2,4),s(3,4),s(3,5)]),
  (5448000,[s(0,5),s(1,4),s(1,5)]),
  (2109780,[s(0,1),s(0,3),s(1,4)]),
  (3294465,[s(1,2),s(2,3),s(3,5)]),
  (2163540,[s(0,1),s(0,2),s(1,3)]),
  (2364720,[s(0,2),s(1,4),s(2,4)]),
  (4346625,[s(1,3),s(2,5),s(3,5)]),
  (3297600,[s(0,3),s(1,3),s(1,5)]),
  (2437380,[s(0,3),s(0,4),s(1,4)]),
  (2311440,[s(0,2),s(2,3),s(3,4)]),
  (5447940,[s(0,4),s(0,5),s(1,5)]),
  (3428865,[s(1,3),s(3,4),s(4,5)]),
  (5387280,[s(0,5),s(2,3),s(2,5)]),
  (5378880,[s(0,5),s(1,2),s(1,5)])]
  obtain ⟨f⟩ := cover Rᶜ place rows (by decide +kernel) (by decide +kernel) (by decide) G h
  refine ⟨f.toEmbedding,fun i j hij => ?_⟩
  have hno := (f.toHom.map_rel' hij).2
  exact Bool.eq_false_iff.mpr (fun he => hno ⟨f.injective.ne hij.ne,he⟩)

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


namespace SparsePeel

namespace Case4_0
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(4,8),(4,12)]
theorem geq : GE = gEdges 4 2048 := by decide +kernel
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
noncomputable def L5_0 : List Nat := [0x60006001900190006,0x30006000900180014]
noncomputable def L5 : List Nat := L5_0
noncomputable def L6_0 : List Nat := [0x1900260026001900190026]
noncomputable def L6 : List Nat := L6_0
noncomputable def L7 : List Nat := []
theorem g7 : AllGood 4 2048 7 7 L7 := allGood_nil _ _ _ _
noncomputable def B6_0 : List Nat := [0x175d180d05cd811018d104cf0634409855058950]
def c6_0 : Holds (lvl 4 6 0 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 4 2048 7 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 4 2048 7 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c14d102c34503403350440534401c345034033504405344150c8420,0xb1c30215400c3012345804c81161305401c3134025800c50961425400d049604354234540]
def c5_0 : Holds (lvl 4 5 0 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 4 2048 7 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 4 2048 7 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x3864602980332014c00a19200c0c8530864218050c902190820,0x1e58a11a0268048]
def c4_0 : Holds (lvl 4 4 1 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 4 2048 7 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 4 2048 7 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 4 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 4 2048 7 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 4 2048 7 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 4 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 4 2048 7 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 4 2048 7 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 4 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 4 2048 7 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 4 2048 7 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 4 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 4 2048 7 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 4 2048 7 0 L0 := g0_0
end Case4_0

namespace Case5_0
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(4,8),(4,12),(4,16),(8,12)]
theorem geq : GE = gEdges 5 540672 := by decide +kernel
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
noncomputable def L6_0 : List Nat := [0x1900260026001900190026,0x600060006003900390006,0x300060006001900380024]
noncomputable def L6 : List Nat := L6_0
noncomputable def L7_0 : List Nat := [0x19001900660066001900190066,0x3001900260026001900580064]
noncomputable def L7 : List Nat := L7_0
noncomputable def L8_0 : List Nat := [0x660099009900660066009900990066,0x4c00830019002600a2009100580064]
noncomputable def L8 : List Nat := L8_0
noncomputable def L9 : List Nat := []
theorem g9 : AllGood 5 540672 9 9 L9 := allGood_nil _ _ _ _
noncomputable def B8_0 : List Nat := [0x1c49597152660589507162560549920495906d781256420d01d2010dd200d1d0,0x133c360834407db61825403cb4283640f24836400945d35826404d750817410541d1480740c5499504174350478442568453468400581740]
def c8_0 : Holds (lvl 5 8 0 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 5 540672 9 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
theorem g8 : AllGood 5 540672 9 8 L8 := g8_0
noncomputable def B7_0 : List Nat := [0x36bb892b20daee24ac80daee24ac82092b282a4cb8b12a082c4ab8a9323892b200daee24ac81892b262a4cb8b12a062c4ab8a9323892b200092b202a4cb8b12a002c4ab8a9323892b20eca8642080,0x175d34c09944d1f002e79e04c2a68f800c19cd1181cd101b4cf53467400cb2d4d19d00b13240657c3b2a1908613407401c58951672546172540]
def c7_0 : Holds (lvl 5 7 1 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 5 540672 9 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 5 540672 9 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d36015432c00b9e7b0289a160030d84d09430082b1a120133c3105634240165b282091e02d890054f0ca6824184158d09000e3b282109e01d890144f0ca8642184158d0900ca8642080,0x2e9b01a2a099ec0a6881ec086a8c068a8099ec0a6881ec086a8c068a8012b1a0a0,0xba6782b1a20061860ac68801921b00ae08d9005709a0320038e1a831a200e684c02b83465012c468ac8004ac682880d055b04c68a2180]
def c6_0 : Holds (lvl 5 6 1 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 5 540672 9 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 5 540672 9 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x4cf51234404d14098]
def c5_0 : Holds (lvl 5 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 5 540672 9 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 5 540672 9 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 5 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 5 540672 9 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 5 540672 9 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 5 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 5 540672 9 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 5 540672 9 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 5 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 5 540672 9 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 5 540672 9 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 5 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 5 540672 9 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 5 540672 9 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 5 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 5 540672 9 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 5 540672 9 0 L0 := g0_0
end Case5_0

namespace Case6_0
noncomputable def GE : List (Nat × Nat) := [(0,4),(0,8),(0,12),(0,16),(4,8),(4,12),(4,16),(4,20),(8,12),(8,16),(8,20),(12,20)]
theorem geq : GE = gEdges 6 541065248 := by decide +kernel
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
noncomputable def L7_0 : List Nat := [0x19001900660066001900190066,0x3001900260026001900580064,0x6000600060006007900790006,0x3000600060006003900780044,0x3000300060006001900780064]
noncomputable def L7 : List Nat := L7_0
noncomputable def L8_0 : List Nat := [0x660099009900660066009900990066,0x190019001900e600e60019001900e6,0x300190019006600660019009800e4,0x700190019006600660098009800e0,0x30003001900260026001900d800e4,0x4c00830019002600a2009100580064]
noncomputable def L8 : List Nat := L8_0
noncomputable def L9_0 : List Nat := [0x6600660199019900660066019901990066,0x300660099009900660066009901980164,0x700660099009900660066019801980160,0x7000700190019006600660198019801e0,0x2a000700190111006601440098019000e0]
noncomputable def L9 : List Nat := L9_0
noncomputable def L10_0 : List Nat := [0x199026602660199019902660266019901990266,0x1e00207020702190219006600660198019801e0,0x34002a000700190301024201440288019000e0]
noncomputable def L10 : List Nat := L10_0
noncomputable def L11 : List Nat := []
theorem g11 : AllGood 6 541065248 11 11 L11 := allGood_nil _ _ _ _
noncomputable def B10_0 : List Nat := [0x172c7a61259402c7a51269407a215694a12569409e7a40378427a304784a03478409e7a40387427a304874a03487427a307844a0378440a3784408df4c28de110237d30a378440237d30a378440a512964237d30a378440a215964a125964237d30a378440a216954a1269541a269540,0x1c20d2580734954184a56051294b2756a845368a745468a740013029448c06516c1a44a90d51e196012a94025c0d219803474d51e1953678a40a23094508c269025c0d21980347514de1954678a402a30944c9026908a03494224d2905c95a12309a447034a948034a9400,0x35c5cb1c74125a64005d33cb2345a740170648974d915e9004cb0c35024a8400b38579646149a90133857964e151e9038579665619e9003c70c35013a940074957864a545a900f4957865254de9049578661659e90032946874a5022904927865ca5a2904a67895925e290b2768a943679a844678a945867a9400]
def c10_0 : Holds (lvl 6 10 0 GE L11 L10_0 B10_0 = true) := ⟨by decide +kernel⟩
theorem g10_0 : AllGood 6 541065248 11 10 L10_0 :=
  lvl_sound (by norm_num) geq g11 L10_0 B10_0 c10_0.out
theorem g10 : AllGood 6 541065248 11 10 L10 := g10_0
noncomputable def B9_0 : List Nat := [0x8df4c24de110237d309378440237d3093784407d33e40d1e10133e40d21d03e40de11024de1100237d3093784407d33e40d1e10133e40d21d03e40de11024de11007d33e40d1e10133e40d21d03e40de11024de1101b6db970348406db94037841b9304784903478406db94038741b930487490348741b93078449037844093784400237d3093784407d33e40d1e10133e40d21d03e40de11024de11007d33e40d1e10133e40d21d03e40de11024de110175d7970348405d79403784179304784903478405d79403874179304874903487417930784490378440937844007d33e40d1e10133e40d21d03e40de11024de1100b2cb970348402cb94037840b9304784903478402cb94038740b930487490348740b9307844903784409378440071c7970348401c79403784079304784903478401c7940387407930487490348740793078449037844093784409876543210200,0x5c95a1175268478c98125640176258478c9812654078c98156248c6095a520495a5006d72c7812569400600d1d067348415cd219815624023094378498037442309347849804734903478420d1e5200d1e500,0x4cf7c25cd2101f2cb2c25cd21001c71c25cd2102414499605129401f2cb2c25cd21001c71c25cd2100254499506129401c71c25cd21026055892815694224558918256940127856349205129641826954006d72c70c144a5900019cd210573484a00d1d18256940030c30c049e158d24802600dd10250de100c30c3012785634920098047340934784903478600d1e5020d1e500,0x1cb2cb2dc615a500071c71dca15a5006d75c609a5501b50612940030c32e09d5a5000c32dca15a501b536789401c74d4d9e25005c95a11825674d51e195367894009c55a12815674d51e195367894035478654184a500030c32e09d5a5000c32dca15a501b546789401c73d519e25005c95a1182567514de195467894009c55a1281567514de195467894045378654184a5000c30c30127856349200907348409734840d049e15a48d5225d0d9225d005c95a1271568661d950c8418201cd251c20d2500,0x1b5cb1c73215964004cf1c727159340172c5c95a5071365974002c30c3850291400b1d6049a506149a500e151d96c1c92190c4091618de68271593400b1c39876543210a001c4d1517269840b38579645276984000c30c350612940030c3236159401c5c95a1450391400f8cf1725694017256854184a1145397446379540037c3185269402c9c558d4608924061499d3240984027156361409853074984018c49524689743647984546798400]
def c9_0 : Holds (lvl 6 9 2 GE L10 L9_0 B9_0 = true) := ⟨by decide +kernel⟩
theorem g9_0 : AllGood 6 541065248 11 9 L9_0 :=
  lvl_sound (by norm_num) geq g10 L9_0 B9_0 c9_0.out
theorem g9 : AllGood 6 541065248 11 9 L9 := g9_0
noncomputable def B8_0 : List Nat := [0x99e1bef842b3990a28007cb2c30852376145000e38610c2e64a8a01b6c161189cc540d82c393218a80584127365400923ab198001f2cb0c2095cd85140038e1840b1b92a2805d7057862431502e0af04c862a015e0490d9500c28ea46600071c30812736545005960ae8c3064a02c15d05a0c9402ba10c1b2a01891c54cc0038e0ae8c4702a01c15cc992054033989242aa01891d44cc000a392c1b0801b5cb1c051c960d8400796380c22b3992802c7017856432500e02e8cb064a009cd592054028e4b06c200030c301876243550018602f0c486aa00c05d14a0d9400b9b1242a8051c960d84009a608ad0642ea04c114a1d84d40230c192baa140c59d08c026084b06c2ea0105a1c94d50ae02c6846004128365754231038a998846207513300a392c1b0800030c301842673550018602f04c86aa00c05d0960d9400ba131c2a8051c960d840079e08acf0426a03c1148e185d40230bc129aa141184dc8c01e084af0c26a01058e095d50a60c28e46004127865354212b80b198842570613300a392c1b08000c3045673218500608a46ec30a01185cc9615062a8e4c0600304257361850082c6e4b0a8361472503043b2a19082a0d951c480c43b2a190818051c960d84010eca86420200,0xfb6b8c133aa03edae304cea803edae304cea809963c3092ba0163c28933a03c10ab3a4092b3a0163c2893b203c10abb24092bb203c10b3aa40933aa0c133aa003edae304cea807963c3092ba0163c28933a03c10ab3a4092b3a0163c2893b203c10abb24092bb203c10b3aa40933aa0c133aa001861c3092ba0061c28933a01c10ab3a4092b3a0061c2893b201c10abb24092bb201c10b3aa40933aa0c133aa009a392c03080,0x36b963b892b42003b6bc38ab1200fb6b8c12b3a00efbe304ace80284ace8a2933b0e24ac80a312bb0e24ca90e2ac4800fb6b8c12b3a00efbe304ace80264ace89a933b0e24ac809b12bb0e24ca90e2ac4803efbefb892b4200fbe30c4ae83e30a4ce8304ace80268e4b00c25073124865070c48ea20600,0x6d72c70c144a19001b5cb17256840030c30c051c960d840058e1b0289422830942001861992b083c23801c3731504268900606a2e84d121b60512840070dcd44109a2401818aba134485d4184a1004958c1e11c4e2ad082e4ad0800186186028e4b06c2002c70d8144a114184a1000c30cc95805e11c00e1c00921ab3c80330214856790db02894200387004286acf200e1d950c84242ea0c2508024ac06f08e271568417256840030df7c051c960d8400fa8398924328507321846538091a2b43800c49c1590e140901ab23c2a1d950c841c06024e8cb0a00,0x26786f801be3edb648af0c80038e3be03eda646acf0803ed9e48acf080db831a423039a42001861be03edae648cf0803ed9648acf080db8b12c230b92c2019233aa846cea9b293c0823814c99d15426734d949e0411c06cae43080e00,0x133c30c36034157829000fb6fb6b004862cf2000f2c70d9040d4a1e4007866a02e84d0a0c5d412189404870c8016f966a02e84d0a00f3504127865062e0b084ca13528645426834004d75d325473086190006b8662ea090c4a00f3415026875060a490c2ea314087476048340076c730524861750098e62e0b084ca00c48c15d21a408291bb424810532674893b0241a2a1341a001962a04690cf2034106527852283c0a060ae2d084a2051874761582400]
def c8_0 : Holds (lvl 6 8 3 GE L9 L8_0 B8_0 = true) := ⟨by decide +kernel⟩
theorem g8_0 : AllGood 6 541065248 11 8 L8_0 :=
  lvl_sound (by norm_num) geq g9 L8_0 B8_0 c8_0.out
theorem g8 : AllGood 6 541065248 11 8 L8 := g8_0
noncomputable def B7_0 : List Nat := [0x6d72c71250367430036b96389281b3a18006d72c712503674300163832b990a380705273614700c2e64a8e716045235003812b9b0a380167325473a882311a80085cd951ceac08246a1d581084d424a06ce860006d72c7125036743001638329b892380706137524700a46e2c8e71640523500380b1ba92380253716473a8a0311a80084dd591ceac80246a1d590084d424a06ce8600030c194d049dc018309a293b805234167738b1a2902800c058d149dc0129a0b3b9d44d188140eca86420e7563412050eca86420a765432103003b2a1908080,0xbae9a604ca268f6005cf3c09854d1ec0061ab190ba0381b50321476704e8ac602a006d33db2745630150006596240ca68ee00b13240657b0eca864216503214767000e3b604a68c2e2007561372047024a06ce8e7654321090020a68c4e250134267704ec68a20a00,0xdae9839ab2202e99ee068ac8099ee068ca81ee06ac880e6ac8802e99ee068ac8099ee068ca81ee06ac880e6ac88004ace68260,0x36ba60e68ac801861839a2b20061bb01a2a01bb01aa23b0229a00ba6786c068ae8026783a9a320783a1ab2039a2b20012b39a098c589411d41bb12a00a80,0x36c4cf3d418d1d005d33cf60534740133cf506347403d08d59d0c9159d000c32cb12567034300166ac4e208a0d59c84114468ec02b200335726401506ec4a802a37652401901b290ba0380]
def c7_0 : Holds (lvl 6 7 3 GE L8 L7_0 B7_0 = true) := ⟨by decide +kernel⟩
theorem g7_0 : AllGood 6 541065248 11 7 L7_0 :=
  lvl_sound (by norm_num) geq g8 L7_0 B7_0 c7_0.out
theorem g7 : AllGood 6 541065248 11 7 L7 := g7_0
noncomputable def B6_0 : List Nat := [0x5d74d360154323002e79ec0a268460030d84d0940c020ac68420133c31056342100596ca08246602d890054cc329a090184158d0840038eca08426601d890144cc32a1908184158d084032a1908080,0x174cf0c0d1449940099e1b0298923803c364031257006c8a0246e1914c481c068a24ca00133c3065312470078608c624ae00c115848dc32a190839950c84140004ac68220,0x174cf0cc150499c001861892b01a0800c90d8054c11b200a9940d049a40038e1882b1a10801cd098054c1a3280919950c84240012b1a08880d0558c131a288180,0xba678b1229a009a2b0128]
def c6_0 : Holds (lvl 6 6 3 GE L7 L6_0 B6_0 = true) := ⟨by decide +kernel⟩
theorem g6_0 : AllGood 6 541065248 11 6 L6_0 :=
  lvl_sound (by norm_num) geq g7 L6_0 B6_0 c6_0.out
theorem g6 : AllGood 6 541065248 11 6 L6 := g6_0
noncomputable def B5_0 : List Nat := [0x133c3034125600b0d40c492803540123a150c48280d049580070c14c492803045123a150c842950c8418054321020,0xb1c3312045a0030c048d14804c81148c40952801c3134025200314252301452a00341252304125a0d1404a80,0x133cb1d50c8438004d14098]
def c5_0 : Holds (lvl 6 5 2 GE L6 L5_0 B5_0 = true) := ⟨by decide +kernel⟩
theorem g5_0 : AllGood 6 541065248 11 5 L5_0 :=
  lvl_sound (by norm_num) geq g6 L5_0 B5_0 c5_0.out
theorem g5 : AllGood 6 541065248 11 5 L5 := g5_0
noncomputable def B4_0 : List Nat := [0x1c323014600cc8051801432200c0c851843210601432204321020,0xf2c743210a004d0088]
def c4_0 : Holds (lvl 6 4 2 GE L5 L4_0 B4_0 = true) := ⟨by decide +kernel⟩
theorem g4_0 : AllGood 6 541065248 11 4 L4_0 :=
  lvl_sound (by norm_num) geq g5 L4_0 B4_0 c4_0.out
theorem g4 : AllGood 6 541065248 11 4 L4 := g4_0
noncomputable def B3_0 : List Nat := [0x2c73210c064208]
def c3_0 : Holds (lvl 6 3 1 GE L4 L3_0 B3_0 = true) := ⟨by decide +kernel⟩
theorem g3_0 : AllGood 6 541065248 11 3 L3_0 :=
  lvl_sound (by norm_num) geq g4 L3_0 B3_0 c3_0.out
theorem g3 : AllGood 6 541065248 11 3 L3 := g3_0
noncomputable def B2_0 : List Nat := [0x310282108]
def c2_0 : Holds (lvl 6 2 0 GE L3 L2_0 B2_0 = true) := ⟨by decide +kernel⟩
theorem g2_0 : AllGood 6 541065248 11 2 L2_0 :=
  lvl_sound (by norm_num) geq g3 L2_0 B2_0 c2_0.out
theorem g2 : AllGood 6 541065248 11 2 L2 := g2_0
noncomputable def B1_0 : List Nat := [0x42]
def c1_0 : Holds (lvl 6 1 0 GE L2 L1_0 B1_0 = true) := ⟨by decide +kernel⟩
theorem g1_0 : AllGood 6 541065248 11 1 L1_0 :=
  lvl_sound (by norm_num) geq g2 L1_0 B1_0 c1_0.out
theorem g1 : AllGood 6 541065248 11 1 L1 := g1_0
noncomputable def B0_0 : List Nat := [0x2]
def c0_0 : Holds (lvl 6 0 0 GE L1 L0_0 B0_0 = true) := ⟨by decide +kernel⟩
theorem g0_0 : AllGood 6 541065248 11 0 L0_0 :=
  lvl_sound (by norm_num) geq g1 L0_0 B0_0 c0_0.out
theorem g0 : AllGood 6 541065248 11 0 L0 := g0_0
end Case6_0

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

theorem value4 : Erdos1182.F 4 = 5 := by
  refine le_antisymm upper4 (Erdos1182.le_F (by decide) ?_)
  intro G gc ge
  obtain ⟨e,he⟩ := placed4 G ge
  apply sufficient (by decide) G gc
  intro C ht
  exact use_pattern G C e he (found_of Case4_0.g0 C ht)

theorem value5 : Erdos1182.F 5 = 7 := by
  refine le_antisymm upper5 (Erdos1182.le_F (by decide) ?_)
  intro G gc ge
  obtain ⟨e,he⟩ := placed5 G ge
  apply sufficient (by decide) G gc
  intro C ht
  exact use_pattern G C e he (found_of Case5_0.g0 C ht)

theorem value6 : Erdos1182.F 6 = 8 := by
  refine le_antisymm upper6 (Erdos1182.le_F (by decide) ?_)
  intro G gc ge
  obtain ⟨e,he⟩ := placed6 G ge
  apply sufficient (by decide) G gc
  intro C ht
  exact use_pattern G C e he (found_of Case6_0.g0 C ht)

end SparseBounds

open SparseBounds

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R2.H1 := by
  exact ⟨upper3,value4,value5,value6⟩
