import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H1_R1

/-!
# The price of a sparse set of non-neighbours

Credit: @kimihiro64. Uses the Counting identities of PR 115585.
The finite-set lemmas are adapted from our PR 293211. The incident
edge argument there restricts the bijection in PR 262420.

Write d for a vertex degree, m = 12-d and b for the number of edges
among its non-neighbours. Their complement graph has degree at most
three, so m*m ≤ 2*b+4*m. The line 6*d+6 supports b+d^2 and touches
only at (5,11) and (6,6). Summing the excess charges one unit per
non-tight vertex and additional units for degrees four, seven and eight.

At a tight vertex the complement on the opposite side has degree sum
18 on six vertices or 20 on seven. In the second case remove the one
vertex of degree two. In both cases there is a degree-three vertex
with a degree-three neighbour. Their disjoint neighbourhoods partition
the remaining six vertices into two triangles of the original graph.
-/

namespace RamseyThirteen
open SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

def nb (s : Finset V) (x : V) := s.filter (G.Adj x)
def deg (s : Finset V) (x : V) := (nb G s x).card
def apart (t : Finset V) := ∀ x ∈ t, ∀ y ∈ t, ¬ G.Adj x y
def tri (s : Finset V) := ∀ x ∈ s, apart G (nb G s x)
def small (s : Finset V) (n : ℕ) := ∀ t ⊆ s, apart G t → t.card ≤ n
def rem [DecidableEq V] (s : Finset V) (x : V) := (s.erase x).filter (fun y => ¬ G.Adj x y)

variable {s t : Finset V} {x y : V}

lemma in_nb : y ∈ nb G s x ↔ y ∈ s ∧ G.Adj x y := mem_filter

lemma in_rem [DecidableEq V] : y ∈ rem G s x ↔ y ≠ x ∧ y ∈ s ∧ ¬ G.Adj x y := by
  simp only [rem, mem_filter, mem_erase, and_assoc]

lemma nb_sub (s : Finset V) (x : V) : nb G s x ⊆ s := filter_subset _ _

lemma rem_sub [DecidableEq V] (s : Finset V) (x : V) : rem G s x ⊆ s :=
  fun _ hy => ((in_rem G).mp hy).2.1

lemma nb_mono (ht : t ⊆ s) (x : V) : nb G t x ⊆ nb G s x :=
  fun _ hy => (in_nb G).mpr ⟨ht ((in_nb G).mp hy).1, ((in_nb G).mp hy).2⟩

lemma split_count [DecidableEq V] (hx : x ∈ s) : (rem G s x).card + deg G s x + 1 = s.card := by
  have e : nb G s x = (s.erase x).filter (G.Adj x) := by
    ext y
    rw [in_nb, mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.2.ne.symm, h.1⟩,h.2⟩, fun h => ⟨h.1.2,h.2⟩⟩
  rw [deg, e, rem, add_comm _ ((s.erase x).filter (G.Adj x)).card,
    card_filter_add_card_filter_not, card_erase_add_one hx]

lemma tri_sub (ht : t ⊆ s) (h : tri G s) : tri G t := by
  intro x hx y hy z hz
  exact h x (ht hx) y (nb_mono G ht x hy) z (nb_mono G ht x hz)

lemma degree_bound {n : ℕ} (h : tri G s) (hs : small G s n) (hx : x ∈ s) :
    deg G s x ≤ n := hs _ (nb_sub G s x) (h x hx)

variable [DecidableEq V]

lemma rem_small {n : ℕ} (hx : x ∈ s) (h : small G s (n+1)) : small G (rem G s x) n := by
  intro t ht hi
  have hx' : x ∉ t := fun hu => ((in_rem G).mp (ht hu)).1 rfl
  have ha : apart G (insert x t) := by
    intro u hu0 v hv0
    rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hv0 with rfl | hv
    · exact G.loopless.irrefl _
    · exact ((in_rem G).mp (ht hv)).2.2
    · exact fun h' => ((in_rem G).mp (ht hu)).2.2 h'.symm
    · exact hi u hu v hv
  have := h _ (insert_subset hx (Subset.trans ht (rem_sub G s x))) ha
  rw [card_insert_of_notMem hx'] at this
  omega

lemma no_six (h : tri G s) (hs : small G s 2) : s.card ≤ 5 := by
  by_contra! hh
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < s.card by omega)
  have e := split_count G hv
  have d := degree_bound G h hs hv
  let t := rem G s v
  have ht : tri G t := tri_sub G (rem_sub G s v) h
  have ha : small G t 1 := rem_small G hv hs
  have ht' : 3 ≤ t.card := by unfold t; omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < t.card by omega)
  have e' := split_count G hu
  have d' := degree_bound G ht ha hu
  have hb : small G (rem G t u) 0 := rem_small G hu ha
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (rem G t u).card by omega)
  have hw' := hb {w} (singleton_subset_iff.mpr hw)
    (by intro a ha' b hb'; rw [mem_singleton.mp ha', mem_singleton.mp hb']; exact G.loopless.irrefl _)
  simp at hw'

end RamseyThirteen

namespace RamseyThirteen
open SimpleGraph Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma neighborhood_small (v : V) (blue : Gᶜ.CliqueFree 4) : small G (G.neighborFinset v) 3 := by
  intro t _ h
  by_contra! ht
  obtain ⟨u,hu,h5⟩ := exists_subset_card_eq (show 4 ≤ t.card by omega)
  apply blue u
  refine ⟨?_,h5⟩
  intro x hx y hy hne
  exact (G.compl_adj x y).mpr ⟨hne,h x (hu hx) y (hu hy)⟩

variable [DecidableEq V]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262420
-- The incident-pair bijection of @tic-top, restricted here to both endpoints in s.
lemma adj_inside (s : Finset V) (x : V) (hx : x ∈ s) :
    deg G s x = ∑ e ∈ (G.cliqueFinset 2).filter (· ⊆ s), if x ∈ e then 1 else 0 := by
  rw [← sum_filter, deg, card_eq_sum_ones]
  refine sum_bij (fun y _ => ({x,y} : Finset V)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨hy,hxy⟩ := (in_nb G).mp hy
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨G.mem_cliqueFinset_iff.mpr
      ⟨?_,by simp [hxy.ne]⟩,insert_subset hx (singleton_subset_iff.mpr hy)⟩,mem_insert_self ..⟩
    simpa [SimpleGraph.isClique_pair,hxy.ne] using hxy
  · intro y hy z hz eq
    have xy := ((in_nb G).mp hy).2.ne
    have xz := ((in_nb G).mp hz).2.ne
    have e := congrArg (fun u : Finset V => u.erase x) eq
    simpa [xy,xz,Ne.symm xy,Ne.symm xz] using e
  · intro e he
    obtain ⟨he,hxe⟩ := mem_filter.mp he
    obtain ⟨hc,hsub⟩ := mem_filter.mp he
    have cl := G.mem_cliqueFinset_iff.mp hc
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp cl.card_eq
    have hab := cl.isClique (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _)) ne
    have ha : a ∈ s := hsub (mem_insert_self ..)
    have hb : b ∈ s := hsub (mem_insert_of_mem (mem_singleton_self _))
    rcases mem_insert.mp hxe with rfl | h
    · exact ⟨b,(in_nb G).mpr ⟨hb,hab⟩,rfl⟩
    · obtain rfl := mem_singleton.mp h
      exact ⟨a,(in_nb G).mpr ⟨ha,hab.symm⟩,Finset.pair_comm ..⟩

lemma edge_total (s : Finset V) :
    ∑ x ∈ s, deg G s x = 2 * ((G.cliqueFinset 2).filter (· ⊆ s)).card := by
  rw [sum_congr rfl (adj_inside G s), sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl (fun e he => ?_)
  obtain ⟨hc,hsub⟩ := mem_filter.mp he
  have h : s.filter (· ∈ e) = e := by
    ext z
    exact mem_filter.trans ⟨fun hz => hz.2,fun hz => ⟨hsub hz,hz⟩⟩
  rw [← card_filter, h, (G.mem_cliqueFinset_iff.mp hc).card_eq]

lemma neighborhood_tri (v : V) (red : G.CliqueFree 4) : tri G (G.neighborFinset v) := by
  intro x hx y hy z hz hyz
  obtain ⟨hy,hxy⟩ := (in_nb G).mp hy
  obtain ⟨hz,hxz⟩ := (in_nb G).mp hz
  have vx := (G.mem_neighborFinset v x).mp hx
  have vy := (G.mem_neighborFinset v y).mp hy
  have vz := (G.mem_neighborFinset v z).mp hz
  apply red {v,x,y,z}
  refine ⟨?_,by simp [vx.ne,vy.ne,vz.ne,hxy.ne,hxz.ne,hyz.ne]⟩
  simp [SimpleGraph.isClique_insert,vx,vy,vz,hxy,hxz,hyz]

lemma degree_tot (s : Finset V) (x : V) :
    deg G s x = (s ∩ G.neighborFinset x).card := by
  unfold deg nb
  congr 1
  ext y
  rw [mem_filter,mem_inter,G.mem_neighborFinset]

variable {s : Finset V} {x : V}

omit [Fintype V] in
lemma deg_compl (hx : x ∈ s) : deg Gᶜ s x + deg G s x + 1 = s.card := by
  have e : nb Gᶜ s x = rem G s x := by
    ext y
    rw [in_nb, in_rem, compl_adj, ne_comm]
    tauto
  rw [deg, e]
  exact split_count G hx

lemma no_nine (ht : tri G s) (ha : small G s 3) : s.card ≤ 8 := by
  by_contra! hn
  have h : ∀ x ∈ s, deg G s x = 3 ∧ s.card = 9 := by
    intro x hx
    have := no_six G (tri_sub G (rem_sub G s x) ht) (rem_small G hx ha)
    have := split_count G hx
    have := degree_bound G ht ha hx
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  have ev := edge_total G s
  rw [sum_congr rfl (fun y hy => (h y hy).1), sum_const, smul_eq_mul, (h x hx).2] at ev
  omega

lemma oppBound (v : V) (red : G.CliqueFree 4) (blue : Gᶜ.CliqueFree 4) :
    (Gᶜ.neighborFinset v).card * (Gᶜ.neighborFinset v).card ≤
      2 * ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card +
      (Gᶜ.neighborFinset v).card * 4 := by
  let t := Gᶜ.neighborFinset v
  have ht := neighborhood_tri Gᶜ v blue
  have ha := neighborhood_small Gᶜ v (by simpa using red)
  have h : ∀ x ∈ t, t.card ≤ deg G t x + 4 := by
    intro x hx
    have d : deg Gᶜ t x ≤ 3 := degree_bound Gᶜ ht ha hx
    have := deg_compl G hx
    omega
  have he := sum_le_sum h
  rw [sum_const, smul_eq_mul, sum_add_distrib, edge_total, sum_const, smul_eq_mul] at he
  exact he

lemma partition12 (v : V) (hn : Fintype.card V = 13) :
    (Gᶜ.neighborFinset v).card + G.degree v = 12 := by
  have h := deg_compl G (s := univ) (mem_univ v)
  rw [degree_tot, degree_tot, univ_inter, univ_inter, card_univ, hn,
    card_neighborFinset_eq_degree] at h
  rw [card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  omega

end RamseyThirteen

namespace RamseyThirteen
open Finset SimpleGraph
open OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting

lemma oppCost (d m b : ℕ) (hm : m + d = 12) (hd : 4 ≤ d) (he : d ≤ 8)
    (hb : m * m ≤ 2 * b + m * 4) :
    6*d + 7 + (if d = 4 then 1 else 0) + 3*(if d = 7 then 1 else 0) +
      9*(if d = 8 then 1 else 0) ≤
    b + d^2 + (if (d = 5 ∧ b = 11) ∨ (d = 6 ∧ b = 6) then 1 else 0) := by
  have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by omega
  have hm' : m = 12 - d := by omega
  subst m
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp at hb ⊢ <;> (try split_ifs) <;> omega

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def opposite (v : V) := ((G.cliqueFinset 2).filter (· ⊆ Gᶜ.neighborFinset v)).card

def tight := univ.filter fun v => (G.degree v = 5 ∧ opposite G v = 11) ∨
  (G.degree v = 6 ∧ opposite G v = 6)

def number (j : ℕ) := (univ.filter (fun v => G.degree v = j)).card

lemma degreeRange (hn : Fintype.card V = 13) (red : G.CliqueFree 4)
    (blue : Gᶜ.CliqueFree 4) (v : V) : 4 ≤ G.degree v ∧ G.degree v ≤ 8 := by
  have h := no_nine G (neighborhood_tri G v red) (neighborhood_small G v blue)
  have k := no_nine Gᶜ (neighborhood_tri Gᶜ v blue) (neighborhood_small Gᶜ v (by simpa using red))
  rw [G.card_neighborFinset_eq_degree] at h
  have := partition12 G v hn
  omega

lemma oppTotals (hn : Fintype.card V = 13) (red : G.CliqueFree 4)
    (blue : Gᶜ.CliqueFree 4) (he : (G.cliqueFinset 2).card = 35) :
    56 + number G 4 + 3 * number G 7 + 9 * number G 8 ≤
      3 * (G.cliqueFinset 3).card + (tight G).card := by
  have a := sum_anti_add_degree_square G
  simp only [anti_edges_eq, hn, he] at a
  change (∑ v : V, opposite G v) + ∑ v : V, (G.degree v)^2 =
    13 * 35 + 3 * (G.cliqueFinset 3).card at a
  have w : ∑ v : V, (6 * G.degree v + 7 + (if G.degree v = 4 then 1 else 0) +
      3 * (if G.degree v = 7 then 1 else 0) + 9 * (if G.degree v = 8 then 1 else 0)) ≤
      ∑ v : V, (opposite G v + (G.degree v)^2 + (if
        (G.degree v = 5 ∧ opposite G v = 11) ∨
        (G.degree v = 6 ∧ opposite G v = 6) then 1 else 0)) := by
    refine sum_le_sum (fun v _ => ?_)
    obtain ⟨hl,hu⟩ := degreeRange G hn red blue v
    exact oppCost _ _ _ (partition12 G v hn) hl hu (oppBound G v red blue)
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
    smul_eq_mul, card_univ, hn, sum_degrees_eq, he] at w
  unfold tight number
  omega

lemma cleanProfile (hn : Fintype.card V = 13) (red : G.CliqueFree 4)
    (blue : Gᶜ.CliqueFree 4) (he : (G.cliqueFinset 2).card = 35)
    (hlt : (G.cliqueFinset 3).card < 18) :
    (∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) ∧
    15 ≤ (G.cliqueFinset 3).card ∧
    56 + number G 4 + 3 * number G 7 ≤ 3 * (G.cliqueFinset 3).card + (tight G).card := by
  have w := oppTotals G hn red blue he
  have h := card_le_univ (tight G)
  rw [hn] at h
  refine ⟨fun v => ?_, by omega, by omega⟩
  obtain ⟨hl,hu⟩ := degreeRange G hn red blue v
  have hz : number G 8 = 0 := by omega
  refine ⟨hl, ?_⟩
  by_contra! hv
  have k : 0 < number G 8 := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
  omega

end RamseyThirteen

namespace RamseyThirteen
open Finset SimpleGraph
variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] {s X Y : Finset V}

lemma degree_sum_swap (X Y : Finset V) :
    ∑ x ∈ X, deg G Y x = ∑ y ∈ Y, deg G X y := by
  have h (s : Finset V) (x : V) :
      deg G s x = ∑ y ∈ s, if G.Adj x y then 1 else 0 := by
    simp only [deg, nb, sum_boole, Nat.cast_id]
  simp only [h]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => ?_))
  simp only [SimpleGraph.adj_comm]

variable [DecidableEq V]

lemma degree_partition (h : X ⊆ s) (x : V) : deg G s x = deg G X x + deg G (s \ X) x := by
  have e : nb G (s \ X) x = nb G s x \ nb G X x := by
    ext y
    simp only [in_nb, mem_sdiff]
    tauto
  rw [deg, deg, deg, e, card_sdiff_of_subset (nb_mono G h x)]
  exact (Nat.add_sub_of_le (card_le_card (nb_mono G h x))).symm

lemma eraseEdges {x : V} (hx : x ∈ s) :
    (∑ y ∈ s.erase x, deg G (s.erase x) y) + 2 * deg G s x = ∑ y ∈ s, deg G s y := by
  have h : ({x} : Finset V) ⊆ s := singleton_subset_iff.mpr hx
  have p := degree_partition G h x
  have q := sum_sdiff h (f := deg G s)
  have r : deg G {x} x = 0 := by simp [deg,nb]
  rw [sum_singleton] at q
  have u : (∑ y ∈ s \ {x}, deg G s y) =
      (∑ y ∈ s \ {x}, deg G {x} y) + ∑ y ∈ s \ {x}, deg G (s \ {x}) y := by
    simp only [degree_partition G h, sum_add_distrib]
  rw [degree_sum_swap G (s \ {x}) {x}, sum_singleton] at u
  simp only [sdiff_singleton_eq_erase] at u p q
  omega

lemma trianglePair (ht : tri G s) (hd : ∀ x ∈ s, deg G s x ≤ 3)
    (hc : s.card = 6) (he : 16 ≤ ∑ x ∈ s, deg G s x) :
    ∃ A ⊆ s, A.card = 3 ∧ apart G A ∧ apart G (s \ A) := by
  have hh : ∃ x ∈ s, deg G s x = 3 := by
    by_contra! h
    have a := sum_le_card_nsmul s (fun x => deg G s x) 2 (fun y hy => by
      have := hd y hy
      have := h y hy
      omega)
    rw [hc,smul_eq_mul] at a
    omega
  obtain ⟨x,hx,h3⟩ := hh
  let A := nb G s x
  have sub : A ⊆ s := nb_sub G s x
  have ca : A.card = 3 := h3
  have cb : (s \ A).card = 3 := by rw [card_sdiff_of_subset sub,hc,ca]
  have hy : ∃ y ∈ A, deg G s y = 3 := by
    by_contra! h
    have a := sum_le_card_nsmul A (fun x => deg G s x) 2 (fun y h' => by
      have := hd y (sub h')
      have := h y h'
      omega)
    have b := sum_le_card_nsmul (s \ A) (fun x => deg G s x) 3 (fun y h' => hd y (mem_sdiff.mp h').1)
    rw [ca,smul_eq_mul] at a
    rw [cb,smul_eq_mul] at b
    have := sum_sdiff sub (f := deg G s)
    omega
  obtain ⟨y,hy,dy⟩ := hy
  have eq : nb G s y = s \ A := by
    apply eq_of_subset_of_card_le _ (show (s \ A).card ≤ (nb G s y).card from le_of_eq (cb.trans dy.symm))
    intro z hz
    exact mem_sdiff.mpr ⟨nb_sub G s y hz,fun hz' => ht x hx y hy z hz' ((in_nb G).mp hz).2⟩
  exact ⟨A,sub,ca,ht x hx,eq ▸ ht y (sub hy)⟩

lemma sixTriangles (ht : tri G s) (ha : small G s 3)
    (hc : (s.card = 6 ∧ (∑ x ∈ s, deg G s x) = 18) ∨
          (s.card = 7 ∧ (∑ x ∈ s, deg G s x) = 20)) :
    ∃ t ⊆ s, t.card = 6 ∧ (∑ y ∈ t, deg G t y) = 30 - 2 * s.card ∧
      ∃ A ⊆ t, A.card = 3 ∧ apart G A ∧ apart G (t \ A) := by
  have hd : ∀ x ∈ s, deg G s x ≤ 3 := fun _ hx => degree_bound G ht ha hx
  rcases hc with ⟨h6,he⟩ | ⟨h7,he⟩
  · exact ⟨s,Subset.rfl,h6,by omega,trianglePair G ht hd h6 (by omega)⟩
  have low : ∃ x ∈ s, deg G s x < 3 := by
    by_contra! h
    have a := sum_le_sum h
    rw [sum_const,h7,smul_eq_mul] at a
    omega
  obtain ⟨x,hx,hx'⟩ := low
  have h6 : (s.erase x).card = 6 := by rw [card_erase_of_mem hx,h7]
  have a := sum_le_card_nsmul (s.erase x) (fun x => deg G s x) 3
    (fun y hy => hd y (mem_erase.mp hy).2)
  rw [h6,smul_eq_mul] at a
  have b := add_sum_erase s (deg G s) hx
  have c := eraseEdges G hx
  have ht' := tri_sub G (erase_subset x s) ht
  have hd' : ∀ y ∈ s.erase x, deg G (s.erase x) y ≤ 3 :=
    fun y hy => (card_le_card (nb_mono G (erase_subset x s) y)).trans (hd y (mem_erase.mp hy).2)
  exact ⟨_,erase_subset x s,h6,by omega,trianglePair G ht' hd' h6 (by omega)⟩

end RamseyThirteen

namespace RamseyThirteen
open Finset SimpleGraph
open OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1.Counting

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma compTotals (s : Finset V) :
    (∑ x ∈ s, deg Gᶜ s x) + 2 * ((G.cliqueFinset 2).filter (· ⊆ s)).card + s.card =
      s.card * s.card := by
  have h := sum_congr (s₁ := s) rfl (fun x hx => deg_compl G hx)
  rw [sum_add_distrib, sum_add_distrib, edge_total G, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one] at h
  exact h

omit [Fintype V] [DecidableEq V] in
lemma toTriangle {s : Finset V} (hc : s.card = 3) (h : apart Gᶜ s) : G.IsNClique 3 s := by
  refine ⟨?_,hc⟩
  intro x hx y hy hne
  by_contra hn
  exact h x hx y hy ((G.compl_adj x y).mpr ⟨hne,hn⟩)

lemma tightPair (hn : Fintype.card V = 13) (red : G.CliqueFree 4)
    (blue : Gᶜ.CliqueFree 4) (v : V) (hv : v ∈ tight G) :
    ∃ t ⊆ Gᶜ.neighborFinset v, t.card = 6 ∧
      ((G.cliqueFinset 2).filter (· ⊆ t)).card + G.degree v = 12 ∧
      ∃ A ⊆ t, G.IsNClique 3 A ∧ G.IsNClique 3 (t \ A) := by
  let s := Gᶜ.neighborFinset v
  have h : s.card + G.degree v = 12 := partition12 G v hn
  have cs : (∑ x ∈ s, deg Gᶜ s x) + 2 * opposite G v + s.card = s.card * s.card :=
    compTotals G s
  have hc : (s.card = 6 ∧ (∑ x ∈ s, deg Gᶜ s x) = 18) ∨
            (s.card = 7 ∧ (∑ x ∈ s, deg Gᶜ s x) = 20) := by
    rcases (mem_filter.mp hv).2 with ⟨hd,he⟩ | ⟨hd,he⟩
    · have hs : s.card = 7 := by omega
      rw [hs] at cs
      exact Or.inr ⟨hs, by omega⟩
    · have hs : s.card = 6 := by omega
      rw [hs] at cs
      exact Or.inl ⟨hs, by omega⟩
  obtain ⟨t,ht,h6,he,A,ha,h3,hA,hB⟩ := sixTriangles Gᶜ (neighborhood_tri Gᶜ v blue)
    (neighborhood_small Gᶜ v (by simpa using red)) hc
  have ct := compTotals G t
  rw [h6, he] at ct
  change 30 - 2 * s.card + 2 * ((G.cliqueFinset 2).filter (· ⊆ t)).card + 6 = 6 * 6 at ct
  have hs : s.card = 6 ∨ s.card = 7 := hc.imp And.left And.left
  have h3' : (t \ A).card = 3 := by rw [card_sdiff_of_subset ha,h6,h3]
  exact ⟨t,ht,h6,by omega,A,ha,toTriangle G h3 hA,toTriangle G h3' hB⟩

lemma degreeCounts (hn : Fintype.card V = 13) (he : (G.cliqueFinset 2).card = 35)
    (hd : ∀ v, 4 ≤ G.degree v ∧ G.degree v ≤ 7) :
    number G 5 + 2 * number G 4 = 8 + number G 7 ∧
    number G 6 + 2 * number G 7 = 5 + number G 4 := by
  have a : ∑ v : V, (G.degree v + 2 * (if G.degree v = 4 then 1 else 0) +
      (if G.degree v = 5 then 1 else 0)) =
      ∑ v : V, (6 + (if G.degree v = 7 then 1 else 0)) := by
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    split_ifs <;> omega
  have b : ∑ v : V, G.degree v + ∑ v : V, (if G.degree v = 4 then 1 else 0) =
      ∑ v : V, (5 + (if G.degree v = 6 then 1 else 0) +
      2 * (if G.degree v = 7 then 1 else 0)) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    split_ifs <;> omega
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
    smul_eq_mul, card_univ, hn, sum_degrees_eq, he] at a b
  unfold number
  omega

end RamseyThirteen

open RamseyThirteen Finset

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H1_R1.H1 := by
  intro V _ _ G _ hn red blue he hlt
  obtain ⟨hd,hl,hc⟩ := cleanProfile G hn red blue he hlt
  obtain ⟨h5,h6⟩ := degreeCounts G hn he hd
  refine ⟨hd,hc,tightPair G hn red blue,?_⟩
  by_cases a : ∃ v ∈ tight G, G.degree v = 5
  · by_cases b : ∃ v ∈ tight G, G.degree v = 6
    · exact Or.inr (Or.inr ⟨hl,a,b⟩)
    have h : ∀ v ∈ tight G, G.degree v = 5 := by
      intro v hv
      rcases (mem_filter.mp hv).2 with t | t
      · exact t.1
      · exact (b ⟨v,hv,t.1⟩).elim
    have hh : (tight G).card ≤ number G 5 :=
      card_le_card fun {v} hv => mem_filter.mpr ⟨mem_univ _,h v hv⟩
    have hw : 3 * number G 4 + 2 * number G 7 + 48 ≤ 3 * (G.cliqueFinset 3).card := by omega
    exact Or.inr (Or.inl ⟨by omega,hw,h⟩)
  · have h : tight G ⊆ univ.filter (fun v => G.degree v = 6) := by
      intro v hv
      rcases (mem_filter.mp hv).2 with t | t
      · exact (a ⟨v,hv,t.1⟩).elim
      · exact mem_filter.mpr ⟨mem_univ _,t.1⟩
    have hh : (tight G).card ≤ number G 6 := card_le_card h
    have eq : (tight G).card = 5 + number G 4 := by omega
    have z : number G 7 = 0 := by omega
    have sub : number G 6 ≤ (tight G).card := by omega
    exact Or.inl ⟨by omega,z,eq,eq_of_subset_of_card_le h sub⟩
