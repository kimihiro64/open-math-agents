import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H2_R1

/-!
# Degree patterns for positive vertex excess

Credit: @kimihiro64. We use the neighbourhood formulation in PR 262420.

A triangle-free ten-set with independence number at most four and
fifteen edges has no isolated vertex and at most one leaf. If a, b, c
are the counts in degrees 1, 2, 4 then c = 2a+b and the squared degree
sum is 90+2(a+c). A leaf bounds c by the degree of its neighbour.

Without a leaf the only obstacle to c ≤ 4 is a split into five vertices
of degree four and five of degree two. The high side then has exactly
six edges and the low side has one. The proof constructs an independent
five-set by combining two high vertices with three low ones.
-/

namespace RamseyTen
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

lemma rem_deg (hy : y ∈ rem G s x) :
    deg G s y ≤ deg G (rem G s x) y + deg G s x := by
  have hsub : nb G s y ⊆ nb G (rem G s x) y ∪ nb G s x := by
    intro z hz
    obtain ⟨hzs,hyz⟩ := (in_nb G).mp hz
    by_cases hxz : G.Adj x z
    · exact mem_union_right _ ((in_nb G).mpr ⟨hzs,hxz⟩)
    have hne : z ≠ x := by
      intro e
      rw [e] at hyz
      exact ((in_rem G).mp hy).2.2 hyz.symm
    exact mem_union_left _ ((in_nb G).mpr ⟨(in_rem G).mpr ⟨hne,hzs,hxz⟩,hyz⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

lemma nonadjLow (h : tri G s) (hs : small G s 4) (hc : s.card = 10)
    (hx : x ∈ s) (hy : y ∈ rem G s x) :
    3 ≤ deg G s x + deg G s y := by
  have h1 := split_count G hx
  have h2 := split_count G hy
  have h3 : deg G (rem G s x) y ≤ deg G s y := card_le_card (nb_mono G (rem_sub G s x) y)
  have h4 := no_six G (tri_sub G (Subset.trans (rem_sub G _ y) (rem_sub G s x)) h)
    (rem_small G hy (rem_small G hx hs))
  omega

end RamseyTen

namespace RamseyTen
open SimpleGraph Finset

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
  {s : Finset V} {x y : V}

lemma ten_formula (h : ∀ x ∈ s, deg G s x ≤ 4) (hp : ∀ x ∈ s, 0 < deg G s x)
    (hc : s.card = 10) (he : ∑ x ∈ s, deg G s x = 30) :
    (s.filter (fun x => deg G s x = 4)).card =
      2 * (s.filter (fun x => deg G s x = 1)).card + (s.filter (fun x => deg G s x = 2)).card ∧
    ∑ x ∈ s, (deg G s x)^2 = 90 + 2 * ((s.filter (fun x => deg G s x = 4)).card +
      (s.filter (fun x => deg G s x = 1)).card) := by
  let d := deg G s
  have a : ∑ x ∈ s, (d x + 2 * (if d x = 1 then 1 else 0) +
            (if d x = 2 then 1 else 0)) =
           ∑ x ∈ s, (3 + (if d x = 4 then 1 else 0)) := by
    refine sum_congr rfl (fun x hx => ?_)
    have h₁ : 0 < d x := hp x hx
    have h₂ : d x ≤ 4 := h x hx
    split_ifs <;> omega
  have b : ∑ x ∈ s, ((d x)^2 + 8 * (if d x = 1 then 1 else 0) +
            5 * (if d x = 2 then 1 else 0)) =
           ∑ x ∈ s, (9 + 7 * (if d x = 4 then 1 else 0)) := by
    refine sum_congr rfl (fun x hx => ?_)
    have h₁ : 0 < d x := hp x hx
    have h₂ : d x ≤ 4 := h x hx
    have : d x = 1 ∨ d x = 2 ∨ d x = 3 ∨ d x = 4 := by omega
    rcases this with he | he | he | he <;> rw [he] <;> decide
  simp only [d, sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, hc, he] at a b
  omega

lemma single_nb (hx : deg G s x = 1) (hy : y ∈ s) (hxy : G.Adj x y) :
    nb G s x = {y} :=
  eq_of_subset_of_card_le (singleton_subset_iff.mpr ((in_nb G).mpr ⟨hy,hxy⟩))
    (by rw [card_singleton]; exact hx.le) |>.symm

variable [DecidableEq V]

lemma dpos (ht : tri G s) (ha : small G s 4) (hc : s.card = 10)
    (he : ∑ x ∈ s, deg G s x = 30) (hx : x ∈ s) : 0 < deg G s x := by
  by_contra! hz
  have h : ∀ y ∈ s.erase x, deg G s y ≤ 3 := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hxy : ¬ G.Adj x y := by
      intro e
      have p : 0 < (nb G s x).card := card_pos.mpr ⟨y, (in_nb G).mpr ⟨hy,e⟩⟩
      exact (not_lt.mpr hz) p
    have hr := (in_rem G).mpr ⟨hne,hy,hxy⟩
    have h1 := rem_deg G hr
    have h2 := degree_bound G (tri_sub G (rem_sub G s x) ht) (rem_small G hx ha) hr
    omega
  have hs := sum_le_card_nsmul _ _ 3 h
  rw [smul_eq_mul, card_erase_of_mem hx, hc] at hs
  rw [← add_sum_erase s (fun y => deg G s y) hx, Nat.le_zero.mp hz, zero_add] at he
  have impossible : 30 ≤ (10-1 : ℕ)*3 := he.symm.le.trans hs
  omega

lemma high_of_leaf (ht : tri G s) (ha : small G s 4)
    (hx : x ∈ s) (hd : deg G s x = 1) (hy : y ∈ s) (hxy : G.Adj x y) :
    (s.filter (fun z => deg G s z = 4)).card ≤ deg G s y := by
  have hxs := single_nb G hd hy hxy
  have hsub : s.filter (fun z => deg G s z = 4) ⊆ insert y ((nb G s y).erase x) := by
    intro z hz
    obtain ⟨hz,h4⟩ := mem_filter.mp hz
    by_cases e : z = y
    · exact mem_insert.mpr (Or.inl e)
    have hzx : z ≠ x := by intro hz'; subst z; omega
    have h : z ∈ rem G s x := by
      refine (in_rem G).mpr ⟨hzx,hz,fun a => e ?_⟩
      have := (in_nb G).mpr ⟨hz,a⟩
      rwa [hxs, mem_singleton] at this
    refine mem_insert_of_mem (mem_erase.mpr ⟨hzx,(in_nb G).mpr ⟨hz,?_⟩⟩)
    by_contra hbad
    have hsub' : nb G s z ⊆ nb G (rem G s x) z := by
      intro w hw
      obtain ⟨hw,hzw⟩ := (in_nb G).mp hw
      apply (in_nb G).mpr
      refine ⟨(in_rem G).mpr ⟨?_,hw,?_⟩,hzw⟩
      · intro e'
        subst w
        exact ((in_rem G).mp h).2.2 hzw.symm
      · intro hxw
        have hwy := (in_nb G).mpr ⟨hw,hxw⟩
        rw [hxs, mem_singleton] at hwy
        subst w
        exact hbad hzw.symm
    have hle : deg G s z ≤ deg G (rem G s x) z := card_le_card hsub'
    have hu := degree_bound G (tri_sub G (rem_sub G s x) ht) (rem_small G hx ha) h
    omega
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (le_of_eq (card_erase_add_one ((in_nb G).mpr ⟨hx,hxy.symm⟩))))

lemma leavesBound (ht : tri G s) (ha : small G s 4) (hc : s.card = 10)
    (he : ∑ x ∈ s, deg G s x = 30) :
    (s.filter (fun x => deg G s x = 1)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h1⟩ := mem_filter.mp hx
  obtain ⟨hy,h2⟩ := mem_filter.mp hy
  by_contra hne
  by_cases hxy : G.Adj x y
  · have h4 := high_of_leaf G ht ha hx h1 hy hxy
    have h3 := (ten_formula G (fun _ h => degree_bound G ht ha h)
      (fun _ h => dpos G ht ha hc he h) hc he).1
    have hp := card_pos.mpr (show (s.filter (fun x => deg G s x = 1)).Nonempty from
      ⟨x,mem_filter.mpr ⟨hx,h1⟩⟩)
    omega
  · have := nonadjLow G ht ha hc hx ((in_rem G).mpr ⟨Ne.symm hne,hy,hxy⟩)
    omega

end RamseyTen

namespace RamseyTen
open SimpleGraph Finset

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

lemma two_ends {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hxy : G.Adj x y) :
    2 ≤ ∑ z ∈ s, deg G s z := by
  classical
  have hsub : ({x,y} : Finset V) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
  have h := sum_le_sum_of_subset hsub (f := deg G s)
  rw [sum_insert (by simpa using hxy.ne : x ∉ ({y} : Finset V)), sum_singleton] at h
  have h1 : 0 < deg G s x := card_pos.mpr ⟨y,(in_nb G).mpr ⟨hy,hxy⟩⟩
  have h2 : 0 < deg G s y := card_pos.mpr ⟨x,(in_nb G).mpr ⟨hx,hxy.symm⟩⟩
  exact le_trans (show 2 ≤ deg G s x + deg G s y by omega) h

lemma five_lower (ha : small G s 4) (hsub : Y ⊆ s) (hc : Y.card = 5) :
    2 ≤ ∑ z ∈ Y, deg G Y z := by
  by_contra h
  have h' : apart G Y := fun _ hx _ hy hxy => h (two_ends G hx hy hxy)
  have := ha Y hsub h'
  omega

variable [DecidableEq V]

lemma degree_partition (h : X ⊆ s) (x : V) : deg G s x = deg G X x + deg G (s \ X) x := by
  have e : nb G (s \ X) x = nb G s x \ nb G X x := by
    ext y
    simp only [in_nb, mem_sdiff]
    tauto
  rw [deg, deg, deg, e, card_sdiff_of_subset (nb_mono G h x)]
  exact (Nat.add_sub_of_le (card_le_card (nb_mono G h x))).symm

lemma high_split (h : X ⊆ s) (hc : X.card = 5) (he : ∑ z ∈ s, deg G s z = 30)
    (hd : ∀ z ∈ X, deg G s z = 4) :
    ∑ z ∈ X, deg G X z = 10 + ∑ z ∈ s \ X, deg G (s \ X) z := by
  have heX : ∑ z ∈ X, deg G s z = 20 := by
    rw [sum_congr rfl hd, sum_const, hc]
    decide
  have heY := sum_sdiff h (f := deg G s)
  rw [heX, he] at heY
  simp only [degree_partition G h, sum_add_distrib] at heX heY
  rw [degree_sum_swap G X (s \ X)] at heX
  omega

lemma apart_sdiff (h : tri G X) {x : V} (hx : x ∈ X) (y : V) (hy : y ∈ nb G X x) :
    deg G X y ≤ (X \ nb G X x).card := by
  apply card_le_card
  intro z hz
  exact mem_sdiff.mpr ⟨nb_sub G _ _ hz,fun hz' => h x hx y hy z hz' ((in_nb G).mp hz).2⟩

lemma five_upper (ht : tri G X) (hc : X.card = 5) (he : 12 ≤ ∑ z ∈ X, deg G X z)
    (x : V) (hx : x ∈ X) : deg G X x ≤ 3 := by
  have hu : deg G X x ≤ 4 := by have := split_count G hx; omega
  by_contra! h
  have hd : (nb G X x).card = 4 := show deg G X x = 4 by omega
  have h1 := sum_le_card_nsmul (nb G X x) (fun z => deg G X z) (X \ nb G X x).card
    (apart_sdiff G ht hx)
  have h2 := sum_le_card_nsmul (X \ nb G X x) (fun z => deg G X z) 4
    (fun y hy => by have := split_count G (mem_sdiff.mp hy).1; omega)
  rw [card_sdiff_of_subset (nb_sub G X x), hc, hd, smul_eq_mul] at h1 h2
  have h3 := sum_sdiff (nb_sub G X x) (f := deg G X)
  omega

lemma five_regular_high (ht : tri G X) (hc : X.card = 5) (he : 12 ≤ ∑ z ∈ X, deg G X z) :
    ∃ x ∈ X, deg G X x = 3 ∧ (∑ z ∈ X, deg G X z) = 12 ∧
      ∀ y ∈ X \ nb G X x, deg G X y = 3 := by
  have h3 := five_upper G ht hc he
  have hx : ∃ x ∈ X, deg G X x = 3 := by
    by_contra! h
    have hu := sum_le_card_nsmul X (fun z => deg G X z) 2 fun x hx => by
      have := h3 x hx
      have := h x hx
      omega
    rw [smul_eq_mul,hc] at hu
    omega
  obtain ⟨x,hx,hd⟩ := hx
  change (nb G X x).card = 3 at hd
  have h1 := sum_le_card_nsmul (nb G X x) (fun z => deg G X z) (X \ nb G X x).card
    (apart_sdiff G ht hx)
  have h2 := sum_le_card_nsmul (X \ nb G X x) (fun z => deg G X z) 3
    (fun y hy => h3 y (mem_sdiff.mp hy).1)
  have hcard := card_sdiff_of_subset (nb_sub G X x)
  rw [hc,hd] at hcard
  rw [hcard, smul_eq_mul, hd] at h1
  rw [hcard, smul_eq_mul] at h2
  have eq := sum_sdiff (nb_sub G X x) (f := deg G X)
  refine ⟨x,hx,hd,by omega,?_⟩
  intro y hy
  by_contra h
  have hu := Finset.sum_lt_sum (s := X \ nb G X x) (f := fun z => deg G X z) (g := fun _ => 3)
    (fun z hz => h3 z (mem_sdiff.mp hz).1)
    ⟨y,hy,lt_of_le_of_ne (h3 y (mem_sdiff.mp hy).1) h⟩
  rw [sum_const, smul_eq_mul, hcard] at hu
  omega

end RamseyTen

namespace RamseyTen
open SimpleGraph Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {s X Y : Finset V} {x y : V}

lemma erase_strict (hx : x ∈ Y) (hd : 0 < deg G Y x)
    (he : ∑ u ∈ Y, deg G Y u ≤ 2) : apart G (Y.erase x) := by
  intro a ha b hb hab
  have h := two_ends G ha hb hab
  have h' : (∑ z ∈ Y.erase x, deg G (Y.erase x) z) ≤ ∑ z ∈ Y.erase x, deg G Y z :=
    sum_le_sum fun z _ => card_le_card (nb_mono G (erase_subset _ _) z)
  rw [← add_sum_erase _ _ hx] at he
  omega

lemma apart_join (G : SimpleGraph V) (ha : apart G X) (hb : apart G Y)
    (hab : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) : apart G (X ∪ Y) := by
  intro x hx y hy
  rcases mem_union.mp hx with h1 | h1 <;> rcases mem_union.mp hy with h2 | h2
  · exact ha x h1 y h2
  · exact hab x h1 y h2
  · exact fun h => hab y h2 x h1 h.symm
  · exact hb x h1 y h2

lemma low_three (hY : Y.card = 5) (hy : y ∈ Y) (he : ∑ z ∈ Y, deg G Y z = 2) :
    ∃ T ⊆ Y.erase y, T.card = 3 ∧ apart G T := by
  have hc := card_erase_of_mem hy
  rw [hY] at hc
  by_cases h : apart G (Y.erase y)
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Y.erase y).card by omega)
    exact ⟨(Y.erase y).erase a,erase_subset _ _,by rw [card_erase_of_mem ha]; omega,
      fun u hu v hv => h _ (mem_erase.mp hu).2 _ (mem_erase.mp hv).2⟩
  unfold apart at h
  push Not at h
  obtain ⟨a,ha,b,hb,hab⟩ := h
  have haa := (mem_erase.mp ha).2
  have hbb : b ∈ Y := (mem_erase.mp hb).2
  have hd : 0 < deg G Y a := card_pos.mpr ⟨b,(in_nb G).mpr ⟨hbb,hab⟩⟩
  refine ⟨(Y.erase y).erase a,erase_subset _ _,by rw [card_erase_of_mem ha]; omega, ?_⟩
  have h0 := erase_strict G haa hd he.le
  have hu : (Y.erase y).erase a ⊆ Y.erase a := by
    intro z hz
    exact mem_erase.mpr ⟨(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).2⟩
  exact fun u h1 v h2 => h0 u (hu h1) v (hu h2)

lemma high_two (h : tri G s) (hs : small G s 4)
    (hx : x ∈ X) (hX : X ⊆ s) (hY : Y = s \ X) (hc : Y.card = 5)
    (he : ∑ z ∈ Y, deg G Y z = 2)
    (hZ : (X \ nb G X x).card = 2)
    (hd : ∀ z ∈ X \ nb G X x, deg G Y z = 1)
    (hl : ∀ z ∈ Y, deg G s z = 2) : False := by
  let Z := X \ nb G X x
  have hZsub : Z ⊆ X := sdiff_subset
  have hYsub : Y ⊆ s := by rw [hY]; exact sdiff_subset
  have hXY : Disjoint X Y := by rw [hY]; exact disjoint_sdiff_self_right
  have hxZ : x ∈ Z := mem_sdiff.mpr ⟨hx,fun h' => ((in_nb G).mp h').2.ne rfl⟩
  have hdx := hd x hxZ
  obtain ⟨y,hyn⟩ := card_pos.mp (show 0 < (nb G Y x).card by rw [show (nb G Y x).card = 1 from hdx]; decide)
  obtain ⟨hy,hxy⟩ := (in_nb G).mp hyn
  have hxy' := single_nb G hdx hy hxy
  have hy0 : deg G Y y = 0 := by
    by_contra! hp
    have hR := erase_strict G hy (by omega) he.le
    have hI : apart G ({x} ∪ Y.erase y) := by
      apply apart_join
      · intro a ha b hb
        rw [mem_singleton.mp ha, mem_singleton.mp hb]
        exact G.loopless.irrefl _
      · exact hR
      intro z hz w hw hzw
      rw [mem_singleton.mp hz] at hzw
      have hwy := (in_nb G).mpr ⟨(mem_erase.mp hw).2,hzw⟩
      rw [hxy',mem_singleton] at hwy
      exact (mem_erase.mp hw).1 hwy
    have hu := hs _ (union_subset (singleton_subset_iff.mpr (hX hx))
      (Subset.trans (erase_subset _ _) hYsub)) hI
    rw [card_union_of_disjoint (Disjoint.mono (singleton_subset_iff.mpr hx)
      (erase_subset y Y) hXY),card_singleton,card_erase_of_mem hy,hc] at hu
    omega
  have hyX := degree_partition G hX y
  rw [← hY,hy0,hl y hy,add_zero] at hyX
  have eq : nb G X y = Z := by
    apply eq_of_subset_of_card_le
    · intro z hz
      refine mem_sdiff.mpr ⟨nb_sub G X y hz,fun hz' => ?_⟩
      exact h x (hX hx) y ((in_nb G).mpr ⟨hYsub hy,hxy⟩)
        z (nb_mono G hX x hz') ((in_nb G).mp hz).2
    · change (X \ nb G X x).card ≤ deg G X y
      omega
  have hzn (z : V) (hz : z ∈ Z) : nb G Y z = {y} := by
    have hz' : z ∈ nb G X y := by rwa [eq]
    exact single_nb G (hd z hz) hy ((in_nb G).mp hz').2.symm
  have ha : apart G Z := by
    rw [← eq]
    exact fun u hu v hv => h y (hYsub hy) u (nb_mono G hX y hu) v (nb_mono G hX y hv)
  obtain ⟨T,hT,hTc,hTa⟩ := low_three G hc hy he
  have hTY := Subset.trans hT (erase_subset _ _)
  have hi : apart G (Z ∪ T) := by
    refine apart_join G ha hTa ?_
    intro z hz w hw hzw
    have hw' := (in_nb G).mpr ⟨hTY hw,hzw⟩
    rw [hzn z hz,mem_singleton] at hw'
    exact (mem_erase.mp (hT hw)).1 hw'
  have hu := hs _ (union_subset (Subset.trans hZsub hX) (Subset.trans hTY hYsub)) hi
  rw [card_union_of_disjoint (Disjoint.mono hZsub hTY hXY), hTc] at hu
  change Z.card = 2 at hZ
  omega

end RamseyTen

namespace RamseyTen
open SimpleGraph Finset

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {s X : Finset V}

lemma no_fives (ht : tri G s) (ha : small G s 4) (hc : s.card = 10)
    (he : ∑ z ∈ s, deg G s z = 30) (hX : X ⊆ s) (h5 : X.card = 5)
    (h4 : ∀ z ∈ X, deg G s z = 4) (h2 : ∀ z ∈ s \ X, deg G s z = 2) : False := by
  have hY : (s \ X).card = 5 := by rw [card_sdiff_of_subset hX,hc,h5]
  have hY2 := five_lower G ha sdiff_subset hY
  have eq := high_split G hX h5 he h4
  have hX12 : 12 ≤ ∑ z ∈ X, deg G X z := by omega
  obtain ⟨x,hx,hd,heX,hh⟩ := five_regular_high G (tri_sub G hX ht) h5 hX12
  refine high_two G ht ha hx hX (Y := s \ X) rfl hY (by omega) ?_ ?_ h2
  · rw [card_sdiff_of_subset (nb_sub G X x),h5,show (nb G X x).card = 3 from hd]
  · intro z hz
    have h := degree_partition G hX z
    rw [h4 z (mem_sdiff.mp hz).1,hh z hz] at h
    omega

lemma four_bound (ht : tri G s) (ha : small G s 4) (hc : s.card = 10)
    (he : ∑ z ∈ s, deg G s z = 30) :
    (s.filter (fun x => deg G s x = 4)).card ≤ 4 := by
  have hu : ∀ x ∈ s, deg G s x ≤ 4 := fun x hx => degree_bound G ht ha hx
  by_cases h : ∃ x ∈ s, deg G s x = 1
  · obtain ⟨x,hx,hd⟩ := h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb G s x).card from (show 0 < deg G s x by omega))
    obtain ⟨hy,hxy⟩ := (in_nb G).mp hy
    exact (high_of_leaf G ht ha hx hd hy hxy).trans (hu y hy)
  have h0 : (s.filter (fun x => deg G s x = 1)).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_of_forall_notMem fun x hx => h ⟨x,mem_filter.mp hx⟩
  let A := s.filter (fun x => deg G s x = 4)
  let B := s.filter (fun x => deg G s x = 2)
  have hb : B ⊆ s \ A := by
    intro x hx
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hx,fun h' => absurd (mem_filter.mp h').2 (by omega)⟩
  have ha' : A ⊆ s := filter_subset _ _
  have eq := (ten_formula G hu (fun _ hx => dpos G ht ha hc he hx) hc he).1
  rw [h0, mul_zero, zero_add] at eq
  change A.card = B.card at eq
  change A.card ≤ 4
  have hb' := card_le_card hb
  have e := card_sdiff_of_subset ha'
  by_contra! h5
  have hh : B = s \ A := eq_of_subset_of_card_le hb (by omega)
  exact no_fives G ht ha hc he ha' (by omega)
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_filter.mp (hh.symm ▸ hx : _ ∈ B)).2)

lemma force_profiles (ht : tri G s) (ha : small G s 4) (hc : s.card = 10)
    (he : ∑ z ∈ s, deg G s z = 30) (hv : 96 < ∑ z ∈ s, (deg G s z)^2) :
    let a := (s.filter (fun z => deg G s z = 1)).card
    let b := (s.filter (fun z => deg G s z = 2)).card
    let c := (s.filter (fun z => deg G s z = 4)).card
    let q := ∑ z ∈ s, (deg G s z)^2
    (a=0 ∧ b=4 ∧ c=4 ∧ q=98) ∨
    (a=1 ∧ b=1 ∧ c=3 ∧ q=98) ∨
    (a=1 ∧ b=2 ∧ c=4 ∧ q=100) := by
  have h1 := leavesBound G ht ha hc he
  have h4 := four_bound G ht ha hc he
  have h := ten_formula G (fun _ hx => degree_bound G ht ha hx)
    (fun _ hx => dpos G ht ha hc he hx) hc he
  dsimp only
  omega

end RamseyTen

namespace RamseyTen
open SimpleGraph Finset

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma neighborhood_small (v : V) (blue : Gᶜ.CliqueFree 5) : small G (G.neighborFinset v) 4 := by
  intro t _ h
  by_contra! ht
  obtain ⟨u,hu,h5⟩ := exists_subset_card_eq (show 5 ≤ t.card by omega)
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

end RamseyTen

open RamseyTen

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R2_H1_R1_H3_R1_H2_R1.H1 := by
  intro G _ red blue tight v hv
  have hd := (tight v).1
  have ht := (tight v).2
  have he := edge_total G (G.neighborFinset v)
  rw [ht, show 2 * 15 = (30 : ℕ) by decide] at he
  have hc : (G.neighborFinset v).card = 10 :=
    (G.card_neighborFinset_eq_degree v).trans hd
  have high : 96 < ∑ x ∈ G.neighborFinset v, (deg G (G.neighborFinset v) x)^2 := by
    simpa only [degree_tot] using hv
  have h := force_profiles G (neighborhood_tri G v red) (neighborhood_small G v blue)
    hc he high
  simp only [degree_tot] at h
  exact h
