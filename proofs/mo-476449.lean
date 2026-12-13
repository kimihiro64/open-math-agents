import OMAStatements.S_mo_476449

/-!
# A threshold construction for the word-profile complex

At any positive level up to one, thresholding a mixture in a
min/max closed family yields a member. Rebuild the mixture by
removing levels in increasing order. The same argument applied to
two chains puts an intersection point in the hull of their common
vertices. Conversely, the midpoint of any two profiles recovers
both their minimum and maximum at two different levels.

For the vehicle example, reflect one coordinate. The opposite pair
of corners becomes incomparable, changing which diagonal is a face
while preserving the polytope and the vertex set.
-/

open Set
noncomputable section
namespace OMA.S_mo_476449

variable {A : Type}

section
variable {V : Set (A → ℝ)} {x : A → ℝ}

lemma binaryFinite [Fintype A] (hb : ∀ v ∈ V, Bits v) : V.Finite := by
  classical
  apply (Set.finite_range (fun b : A → Bool => fun i => if b i then (1 : ℝ) else 0)).subset
  intro v hv
  refine ⟨fun i => decide (v i = 1), ?_⟩
  funext i
  rcases hb v hv i with h | h <;> simp [h]

lemma hullBox (hb : ∀ v ∈ V, Bits v) (hx : x ∈ convexHull ℝ V) (i : A) :
    0 ≤ x i ∧ x i ≤ 1 := by
  have h : Convex ℝ {v : A → ℝ | 0 ≤ v i ∧ v i ≤ 1} := by
    intro u hu v hv a b ha hB hab
    change 0 ≤ u i ∧ u i ≤ 1 at hu
    change 0 ≤ v i ∧ v i ≤ 1 at hv
    change 0 ≤ a * u i + b * v i ∧ a * u i + b * v i ≤ 1
    exact ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hB hv.1),
      by nlinarith [mul_le_mul_of_nonneg_left hu.2 ha, mul_le_mul_of_nonneg_left hv.2 hB]⟩
  apply convexHull_min _ h hx
  intro v hv
  change 0 ≤ v i ∧ v i ≤ 1
  rcases hb _ hv i with h' | h' <;> simp [h']

lemma hullOrder (hx : x ∈ convexHull ℝ V) {i j : A}
    (h : ∀ v ∈ V, v i ≤ v j) : x i ≤ x j := by
  have hc : Convex ℝ {v : A → ℝ | v i ≤ v j} := by
    intro u hu v hv a b ha hB _
    exact add_le_add (mul_le_mul_of_nonneg_left (show u i ≤ u j from hu) ha)
      (mul_le_mul_of_nonneg_left (show v i ≤ v j from hv) hB)
  exact convexHull_min (fun v hv => h v hv) hc hx

lemma hullFixed (hx : x ∈ convexHull ℝ V) {i : A} {r : ℝ}
    (h : ∀ v ∈ V, v i = r) : x i = r := by
  have hc : Convex ℝ {v : A → ℝ | v i = r} := by
    intro u hu v hv a b _ _ hab
    change a * u i + b * v i = r
    rw [show u i = r from hu, show v i = r from hv, ← add_mul, hab, one_mul]
  exact convexHull_min (fun v hv => h v hv) hc hx

lemma closedMin (hf : V.Finite) (hn : V.Nonempty)
    (hm : ∀ u ∈ V, ∀ v ∈ V, u ⊓ v ∈ V) : ∃ z ∈ V, ∀ v ∈ V, z ≤ v := by
  obtain ⟨z, hz, h⟩ := hf.exists_minimal hn
  exact ⟨z, hz, fun v hv => (h (hm z hz v hv) inf_le_left).trans inf_le_right⟩

end

/-- Every threshold of a convex mixture is available if the vocabulary
is closed under conjunction and disjunction of profiles. -/
lemma cutMem [Fintype A] {V : Set (A → ℝ)} {x : A → ℝ}
    (hb : ∀ v ∈ V, Bits v) (hc : ClosedProfiles V)
    (hx : x ∈ convexHull ℝ V) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    cut x t ∈ V := by
  have hf := binaryFinite hb
  have hn : V.Nonempty := convexHull_nonempty_iff.mp ⟨x, hx⟩
  let Z := {z ∈ V | ∀ j, x j < t → z j = 0}
  obtain ⟨lo, hlo, hlow⟩ := closedMin hf hn (fun u hu v hv => (hc u hu v hv).1)
  have hZ : Z.Nonempty := by
    refine ⟨lo, hlo, ?_⟩
    intro j hj
    rcases hb _ hlo j with h | h
    · exact h
    have e : x j = 1 := hullFixed hx fun v hv => by
      have hvj := hlow v hv j
      rcases hb _ hv j with r | r <;> linarith
    linarith
  have fZ : Z.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨z, hz, hmax⟩ := fZ.exists_maximal hZ
  suffices cut x t = z by rw [this]; exact hz.1
  funext i
  by_cases hi : t ≤ x i
  · rw [cut, if_pos hi]
    let U := {v ∈ V | v i = 1}
    have hU : U.Nonempty := by
      by_contra he
      have ex : x i = 0 := hullFixed hx fun v hv => by
        rcases hb _ hv i with h | h
        · exact h
        exact (he ⟨v, hv, h⟩).elim
      linarith
    have fU : U.Finite := hf.subset (fun _ h => h.1)
    obtain ⟨u, hu, hu'⟩ := closedMin fU hU (by
      intro a ha b hB
      exact ⟨(hc a ha.1 b hB.1).1, by rw [Pi.inf_apply, ha.2, hB.2, inf_idem]⟩)
    have uz : u ∈ Z := by
      refine ⟨hu.1, ?_⟩
      intro j hj
      rcases hb _ hu.1 j with r | r
      · exact r
      have hij : x i ≤ x j := hullOrder hx fun v hv => by
        rcases hb _ hv i with q | q
        · rcases hb _ hv j with p | p <;> linarith
        have hw := hu' v ⟨hv, q⟩ j
        linarith
      linarith
    have hzu : z ⊔ u ∈ Z := by
      refine ⟨(hc z hz.1 u hu.1).2, ?_⟩
      intro j hj
      rw [Pi.sup_apply, hz.2 j hj, uz.2 j hj, sup_idem]
    have hle : u ≤ z := le_sup_right.trans (hmax hzu le_sup_left)
    have he := hle i
    rw [hu.2] at he
    rcases hb _ hz.1 i with h | h <;> linarith
  · rw [cut, if_neg hi, hz.2 i (lt_of_not_ge hi)]

lemma chainClosed {V : Set (A → ℝ)} (h : IsChain (· ≤ ·) V) : ClosedProfiles V := by
  intro u hu v hv
  rcases h.total hu hv with e | e
  · rw [inf_of_le_left e, sup_of_le_right e]
    exact ⟨hu, hv⟩
  · rw [inf_of_le_right e, sup_of_le_left e]
    exact ⟨hv, hu⟩

/-- Remove the smallest positive level and rescale the remaining levels.
This is a finite layer decomposition, including the case of tied values. -/
lemma mixCuts [Fintype A] {V : Set (A → ℝ)} {x : A → ℝ}
    (h : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hc : ∀ t : ℝ, 0 < t → t ≤ 1 → cut x t ∈ V) : x ∈ convexHull ℝ V := by
  classical
  let supp (y : A → ℝ) := Finset.univ.filter fun i => 0 < y i
  have mem (y : A → ℝ) (i : A) : i ∈ supp y ↔ 0 < y i := by simp [supp]
  suffices ∀ n : ℕ, ∀ z : A → ℝ, (supp z).card ≤ n →
      (∀ i, 0 ≤ z i ∧ z i ≤ 1) → (∀ t : ℝ, 0 < t → t ≤ 1 → cut z t ∈ V) →
      z ∈ convexHull ℝ V from this _ x le_rfl h hc
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hn hz hc'
    by_cases hnz : (supp z).Nonempty
    · obtain ⟨k, hk, hmin⟩ := (supp z).exists_min_image z hnz
      have hp := (mem z k).mp hk
      have hlow (i : A) (hi : 0 < z i) := hmin i ((mem z i).mpr hi)
      have hm := hc' (z k) hp (hz k).2
      rcases (hz k).2.eq_or_lt with he | hl
      · have e : z = cut z (z k) := by
          funext i
          by_cases hi : 0 < z i
          · rw [cut, if_pos (hlow i hi)]
            linarith [(hz i).2, hlow i hi]
          · rw [cut, if_neg (show ¬z k ≤ z i by linarith)]
            linarith [(hz i).1]
        rw [← e] at hm
        exact subset_convexHull ℝ V hm
      have hd : 0 < 1 - z k := sub_pos.mpr hl
      let y (i : A) := max (z i - z k) 0 / (1 - z k)
      have hy (i : A) : 0 ≤ y i ∧ y i ≤ 1 := by
        refine ⟨div_nonneg (le_max_right _ _) hd.le, (div_le_one hd).mpr ?_⟩
        exact max_le (sub_le_sub_right (hz i).2 _) hd.le
      have hlt (i : A) : 0 < y i ↔ z k < z i := by
        change 0 < max (z i - z k) 0 / (1 - z k) ↔ _
        rw [lt_div_iff₀ hd, zero_mul, lt_max_iff, sub_pos]
        simp
      have ss : supp y ⊂ supp z := by
        refine Finset.ssubset_def.mpr ⟨fun i hi => (mem _ _).mpr
          (hp.trans ((hlt i).mp ((mem _ _).mp hi))), ?_⟩
        intro hsub
        exact (lt_irrefl _ ((hlt k).mp ((mem _ _).mp (hsub hk))))
      have hcuts (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) : cut y t ∈ V := by
        have ha : 0 < t * (1 - z k) := mul_pos ht hd
        have e : cut y t = cut z (z k + t * (1 - z k)) := by
          funext i
          have iff' : t ≤ y i ↔ z k + t * (1 - z k) ≤ z i := by
            dsimp only [y]
            rw [le_div_iff₀ hd, le_max_iff]
            constructor
            · rintro (h1 | h1) <;> linarith
            · intro h1
              left
              linarith
          simp only [cut, iff']
        rw [e]
        exact hc' _ (by linarith) (by nlinarith)
      have my := ih _ (lt_of_lt_of_le (Finset.card_lt_card ss) hn) y le_rfl hy hcuts
      have e : z k • cut z (z k) + (1 - z k) • y = z := by
        funext i
        change z k * cut z (z k) i + (1 - z k) * y i = z i
        dsimp only [y]
        rw [mul_div_cancel₀ _ hd.ne']
        by_cases hi : 0 < z i
        · rw [cut, if_pos (hlow i hi), max_eq_left (sub_nonneg.mpr (hlow i hi))]
          ring
        · rw [cut, if_neg (show ¬ z k ≤ z i by linarith), max_eq_right (by linarith)]
          linarith [(hz i).1]
      rw [← e]
      exact convex_convexHull ℝ V (subset_convexHull ℝ V hm) my hp.le hd.le (by ring)
    · have e : cut z 1 = z := by
        funext i
        have hi : ¬0 < z i := fun p => hnz ⟨i, (mem _ _).mpr p⟩
        rw [cut, if_neg (show ¬1 ≤ z i by linarith)]
        linarith [(hz i).1]
      have hh := hc' 1 one_pos le_rfl
      rw [e] at hh
      exact subset_convexHull ℝ V hh

/-- Separate the last nonzero coefficient from all earlier ones using
a feature present at the top and absent in its predecessor. -/
lemma chainIndependent {s : Finset (A → ℝ)}
    (hb : ∀ v ∈ s, Bits v) (hc : IsChain (· ≤ ·) (↑s : Set (A → ℝ))) :
    AffineIndependent ℝ (fun v : ↥s => v.val) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hwv i
  by_contra hi
  let T := {u : ↥s | w u ≠ 0}
  have hf : T.Finite := Set.toFinite _
  obtain ⟨a, ha, hmax⟩ := hf.exists_maximal ⟨i, hi⟩
  have total (u v : ↥s) : u ≤ v ∨ v ≤ u := hc.total u.property v.property
  let R := {v ∈ T | v ≠ a}
  by_cases hr : R.Nonempty
  · obtain ⟨b, hb', hm⟩ := (hf.subset (show R ⊆ T from fun _ h => h.1)).exists_maximal hr
    have hba : ¬a ≤ b := fun e => hb'.2 (le_antisymm (hmax hb'.1 e) e)
    have he : ∃ j, ¬a.val j ≤ b.val j := by
      by_contra! hn
      exact hba hn
    obtain ⟨j, hj⟩ := he
    have ha1 : a.val j = 1 ∧ b.val j = 0 := by
      rcases hb a.val a.property j with h | h <;>
        rcases hb b.val b.property j with g | g <;> constructor <;> linarith
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (0 : A → ℝ),
      Finset.weightedVSubOfPoint_apply] at hwv
    have hj' := congrFun hwv j
    simp only [vsub_eq_sub, sub_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at hj'
    have hu : ∀ v ∈ (Finset.univ : Finset ↥s), v ≠ a → w v * v.val j = 0 := by
      intro v _ hva
      by_cases e : w v = 0
      · rw [e, zero_mul]
      have hv : v ≤ b := (total v b).elim id (hm (show v ∈ R from ⟨e, hva⟩))
      have hvj : v.val j ≤ b.val j := hv j
      have h0 : v.val j = 0 := by
        rcases hb v.val v.property j with h | h <;> linarith [ha1.2]
      rw [h0, mul_zero]
    rw [Finset.sum_eq_single a hu (by simp), ha1.1, mul_one] at hj'
    exact ha hj'
  · have hu : ∀ v ∈ (Finset.univ : Finset ↥s), v ≠ a → w v = 0 := by
      intro v _ hv
      by_contra h
      exact hr ⟨v, h, hv⟩
    rw [Finset.sum_eq_single a hu (by simp)] at hw
    exact ha hw

/-- Thresholds of the same point belong to both faces. Reconstruct
inside their common vertex set to prove the geometric gluing condition. -/
def complexOf [Fintype A] (V : Set (A → ℝ)) (hb : ∀ v ∈ V, Bits v) :
    Geometry.SimplicialComplex ℝ (A → ℝ) where
  faces := {s | Face V s}
  isRelLowerSet_faces := by
    intro s hs
    change Face V s at hs
    refine ⟨hs.1, ?_⟩
    intro t ht hn
    have sub : (↑t : Set (A → ℝ)) ⊆ ↑s := Finset.coe_subset.mpr ht
    exact ⟨hn, sub.trans hs.2.1, hs.2.2.mono sub⟩
  indep := by
    intro s hs
    change Face V s at hs
    exact chainIndependent (fun v hv => hb v (hs.2.1 hv)) hs.2.2
  inter_subset_convexHull := by
    intro s t hs ht x hx
    change Face V s at hs
    change Face V t at ht
    have bs : ∀ v ∈ (↑s : Set (A → ℝ)), Bits v := fun v hv => hb v (hs.2.1 hv)
    have bt : ∀ v ∈ (↑t : Set (A → ℝ)), Bits v := fun v hv => hb v (ht.2.1 hv)
    refine mixCuts (hullBox bs hx.1) ?_
    intro r h0 h1
    exact ⟨cutMem bs (chainClosed hs.2.2) hx.1 h0 h1,
      cutMem bt (chainClosed ht.2.2) hx.2 h0 h1⟩

lemma cutAnti (x : A → ℝ) {t r : ℝ} (h : t ≤ r) : cut x r ≤ cut x t := by
  intro i
  by_cases hr : r ≤ x i
  · simp [cut, hr, h.trans hr]
  · rw [cut, if_neg hr, cut]
    split <;> norm_num

lemma spaceTest [Fintype A] {V : Set (A → ℝ)} (hb : ∀ v ∈ V, Bits v) (x : A → ℝ) :
    x ∈ (complexOf V hb).space ↔
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → cut x t ∈ V := by
  classical
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    change Face V s at hs
    have bs : ∀ v ∈ (↑s : Set (A → ℝ)), Bits v := fun v hv => hb v (hs.2.1 hv)
    exact ⟨hullBox bs hx, fun _ h0 h1 =>
      hs.2.1 (cutMem bs (chainClosed hs.2.2) hx h0 h1)⟩
  · rintro ⟨h, hc⟩
    let T := cut x '' Set.Ioc 0 1
    have sub : T ⊆ V := by
      rintro _ ⟨r, hr, rfl⟩
      exact hc _ hr.1 hr.2
    have hf := (binaryFinite hb).subset sub
    have ch : IsChain (· ≤ ·) T := by
      rintro _ ⟨r, _, rfl⟩ _ ⟨t, _, rfl⟩ _
      rcases le_total t r with p | p
      · exact Or.inl (cutAnti x p)
      · exact Or.inr (cutAnti x p)
    have mem (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : cut x r ∈ hf.toFinset :=
      hf.mem_toFinset.mpr ⟨r, ⟨h0, h1⟩, rfl⟩
    refine ⟨hf.toFinset, ?_, mixCuts h mem⟩
    change Face V hf.toFinset
    exact ⟨⟨_, mem 1 one_pos le_rfl⟩, by simpa only [hf.coe_toFinset] using sub,
      by simpa only [hf.coe_toFinset] using ch⟩

lemma fills [Fintype A] {V : Set (A → ℝ)} (hb : ∀ v ∈ V, Bits v) :
    (complexOf V hb).space = convexHull ℝ V ↔ ClosedProfiles V := by
  constructor
  · intro he u hu v hv
    let m := (1/2 : ℝ) • u + (1/2 : ℝ) • v
    have hm : m ∈ (complexOf V hb).space := by
      rw [he]
      exact convex_convexHull ℝ V (subset_convexHull ℝ V hu)
        (subset_convexHull ℝ V hv) (by norm_num) (by norm_num) (by norm_num)
    have h := ((spaceTest hb m).mp hm).2
    have mi : cut m 1 = u ⊓ v := by
      funext j
      rcases hb u hu j with p | p <;> rcases hb v hv j with q | q <;>
        norm_num [cut, m, p, q]
    have ma : cut m (1/2) = u ⊔ v := by
      funext j
      rcases hb u hu j with p | p <;> rcases hb v hv j with q | q <;>
        norm_num [cut, m, p, q]
    rw [← mi, ← ma]
    exact ⟨h 1 one_pos le_rfl, h (1/2) (by norm_num) (by norm_num)⟩
  · intro hc
    ext x
    rw [spaceTest hb]
    exact ⟨fun hx => mixCuts hx.1 hx.2, fun hx =>
      ⟨hullBox hb hx, fun _ h0 h1 => cutMem hb hc hx h0 h1⟩⟩

lemma wordBits {W : Type} (Y : A → Set W) :
    ∀ v ∈ Set.range (profile Y), Bits v := by
  classical
  rintro _ ⟨w, rfl⟩ i
  by_cases h : w ∈ Y i <;> simp [profile, h]

/-- An attribute inclusion gives a coordinate inequality throughout
the polytope. The converse already follows from the word vertices. -/
lemma hierarchy {W : Type} (Y : A → Set W) (i j : A) :
    Y i ⊆ Y j ↔ ∀ x ∈ convexHull ℝ (Set.range (profile Y)), x i ≤ x j := by
  classical
  constructor
  · intro h _ hx
    apply hullOrder hx
    rintro _ ⟨w, rfl⟩
    by_cases hi : w ∈ Y i
    · simp [profile, hi, h hi]
    · by_cases hj : w ∈ Y j <;> simp [profile, hi, hj]
  · intro h w hw
    have h' := h (profile Y w) (subset_convexHull ℝ _ ⟨w, rfl⟩)
    by_contra hn
    norm_num [profile, hw, hn] at h'

/-- Reflect one of two independent binary factors, fixing the other. -/
def flipBit : (Bool → ℝ) →ᵃ[ℝ] (Bool → ℝ) where
  toFun v i := if i then v i else 1 - v i
  linear :=
    { toFun := fun v i => if i then v i else -v i
      map_add' := by
        intro x y
        funext i
        cases i <;> simp
        ring
      map_smul' := by
        intro r x
        funext i
        cases i <;> simp }
  map_vadd' := by
    intro x y
    funext i
    cases i <;> simp
    ring

lemma flipInv : Function.Involutive flipBit := by
  intro x
  funext i
  cases i <;> simp [flipBit]

lemma flipConvex (V : Set (Bool → ℝ)) (x : Bool → ℝ) :
    flipBit x ∈ convexHull ℝ (flipBit '' V) ↔ x ∈ convexHull ℝ V := by
  rw [← flipBit.image_convexHull]
  exact flipInv.injective.mem_set_image

def reflEmb : (Bool → ℝ) ↪ (Bool → ℝ) := ⟨flipBit, flipInv.injective⟩

/-- The new complex uses the reflected vertex sets as its faces. -/
def reflectK (K : Geometry.SimplicialComplex ℝ (Bool → ℝ)) :
    Geometry.SimplicialComplex ℝ (Bool → ℝ) where
  faces := {s | s.map reflEmb ∈ K.faces}
  isRelLowerSet_faces := by
    intro s hs
    change s.map reflEmb ∈ K.faces at hs
    obtain ⟨hn, hl⟩ := K.isRelLowerSet_faces hs
    refine ⟨Finset.map_nonempty.mp hn, ?_⟩
    intro t ht hne
    exact hl (Finset.map_subset_map.mpr ht) (Finset.map_nonempty.mpr hne)
  indep := by
    intro s hs
    change s.map reflEmb ∈ K.faces at hs
    let e : ↥s ↪ ↥(s.map reflEmb) :=
      ⟨fun v => ⟨reflEmb v.val, Finset.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩,
        fun _ _ h => Subtype.ext (reflEmb.injective (congrArg Subtype.val h))⟩
    have ha := ((K.indep hs).comp_embedding e).map' flipBit flipInv.injective
    have he : flipBit ∘ (Subtype.val ∘ e) = (fun v : ↥s => v.val) :=
      funext fun v => flipInv v.val
    rw [he] at ha
    exact ha
  inter_subset_convexHull := by
    intro s t hs ht x hx
    change s.map reflEmb ∈ K.faces at hs
    change t.map reflEmb ∈ K.faces at ht
    have H := K.inter_subset_convexHull hs ht
    rw [Finset.coe_map, Finset.coe_map] at H
    apply (flipConvex _ _).mp
    rw [Set.image_inter flipInv.injective]
    exact H ⟨(flipConvex _ _).mpr hx.1, (flipConvex _ _).mpr hx.2⟩

lemma reflTwice (s : Finset (Bool → ℝ)) : (s.map reflEmb).map reflEmb = s := by
  ext v
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact (show reflEmb (reflEmb u) = u from flipInv u).symm ▸ hu
  · intro h
    exact ⟨_, ⟨v, h, rfl⟩, flipInv v⟩

lemma reflectSpace (K : Geometry.SimplicialComplex ℝ (Bool → ℝ)) (x : Bool → ℝ) :
    x ∈ (reflectK K).space ↔ flipBit x ∈ K.space := by
  simp only [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    refine ⟨s.map reflEmb, hs, ?_⟩
    rw [Finset.coe_map]
    exact (flipConvex _ _).mpr hx
  · rintro ⟨s, hs, hx⟩
    refine ⟨s.map reflEmb, ?_, ?_⟩
    · change (s.map reflEmb).map reflEmb ∈ K.faces
      rwa [reflTwice]
    · rw [Finset.coe_map, ← flipInv x]
      exact (flipConvex _ _).mpr hx

lemma toyRange : Set.range (profile toy) = {v | Bits v} := by
  classical
  ext v
  refine ⟨wordBits toy v, ?_⟩
  intro hv
  change Bits v at hv
  refine ⟨fun i => decide (v i = 1), ?_⟩
  funext i
  rcases hv i with h | h <;> simp [profile, toy, h]

lemma toyBox (x : Bool → ℝ) :
    x ∈ (complexOf _ (wordBits toy)).space ↔ x ∈ Square := by
  rw [spaceTest]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro t _ _
  rw [toyRange]
  change Bits (cut x t)
  intro i
  simp only [cut]
  split <;> simp

lemma singletonFace (v : Bool → ℝ) :
    ({v} : Finset (Bool → ℝ)) ∈ (complexOf _ (wordBits toy)).faces ↔ Bits v := by
  change Face (Set.range (profile toy)) {v} ↔ _
  rw [toyRange]
  constructor
  · intro h
    exact h.2.1 (Finset.mem_singleton_self v)
  · intro h
    refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩
    · intro u hu
      have he : u = v := Finset.mem_singleton.mp hu
      exact he.symm ▸ h
    · intro u hu w hw _
      have e : u = w := (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm
      exact Or.inl e.le

lemma squareExample :
    convexHull ℝ (Set.range (profile toy)) = Square ∧
    ∃ K L : Geometry.SimplicialComplex ℝ (Bool → ℝ),
      K ≠ L ∧ K.space = Square ∧ L.space = Square ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ K.faces ↔ Bits v) ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ L.faces ↔ Bits v) ∧
      (∀ s, s ∈ K.faces ↔ Face (Set.range (profile toy)) s) := by
  classical
  let K := complexOf _ (wordBits toy)
  have sk : K.space = Square := Set.ext toyBox
  have hb (v : Bool → ℝ) (h : Bits v) : Bits (flipBit v) := by
    intro i
    rcases h i with e | e <;> cases i <;> norm_num [flipBit, e]
  have hcls : ClosedProfiles (Set.range (profile toy)) := by
    rw [toyRange]
    intro u hu v hv
    change Bits u at hu
    change Bits v at hv
    change Bits (u ⊓ v) ∧ Bits (u ⊔ v)
    constructor <;> intro i <;> rcases hu i with p | p <;>
      rcases hv i with q | q <;> norm_num [p, q]
  refine ⟨((fills (wordBits toy)).mpr hcls).symm.trans sk, K, reflectK K, ?_, sk,
    ?_, singletonFace, ?_, fun _ => Iff.rfl⟩
  · let s : Finset (Bool → ℝ) := {0, 1}
    have hs : s ∈ K.faces := by
      change Face (Set.range (profile toy)) s
      rw [toyRange]
      refine ⟨⟨0, by simp [s]⟩, ?_, ?_⟩
      · intro v hv
        simp [s] at hv
        rcases hv with rfl | rfl <;> intro i <;> simp
      · intro v hv w hw _
        simp [s] at hv hw
        have hz : (0 : Bool → ℝ) ≤ 1 := fun _ => zero_le_one
        rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> simp [hz]
    intro he
    have hs' : s ∈ (reflectK K).faces := he ▸ hs
    change Face (Set.range (profile toy)) (s.map reflEmb) at hs'
    have hz : flipBit 0 ∈ s.map reflEmb := Finset.mem_map.mpr ⟨0, by simp [s], rfl⟩
    have ho : flipBit 1 ∈ s.map reflEmb := Finset.mem_map.mpr ⟨1, by simp [s], rfl⟩
    rcases hs'.2.2.total hz ho with e | e
    · have h := e false
      norm_num [flipBit] at h
    · have h := e true
      norm_num [flipBit] at h
  · ext x
    rw [reflectSpace, sk]
    have hf (u : Bool → ℝ) (h : u ∈ Square) : flipBit u ∈ Square := by
      intro i
      have e := h i
      cases i <;> simp [flipBit] <;> constructor <;> linarith
    exact ⟨fun h => flipInv x ▸ hf _ h, hf _⟩
  · intro v
    change (Finset.map reflEmb {v}) ∈ K.faces ↔ _
    rw [Finset.map_singleton]
    change ({flipBit v} : Finset (Bool → ℝ)) ∈ (complexOf _ (wordBits toy)).faces ↔ _
    rw [singletonFace]
    exact ⟨fun h => flipInv v ▸ hb _ h, hb _⟩

/-- A nonempty family covering its hull has a least profile.
Every chain extends by this vertex, a cone contraction witness. -/
lemma coneApex [Fintype A] {V : Set (A → ℝ)} (hb : ∀ v ∈ V, Bits v)
    (hne : V.Nonempty) (hc : ClosedProfiles V) :
    ∃ z ∈ V, ∀ s ∈ (complexOf V hb).faces, ∃ t ∈ (complexOf V hb).faces,
      ∀ v, v ∈ t ↔ v = z ∨ v ∈ s := by
  classical
  obtain ⟨z, hz, hl⟩ := closedMin (binaryFinite hb) hne (fun u hu v hv => (hc u hu v hv).1)
  refine ⟨z, hz, ?_⟩
  intro s hs
  change Face V s at hs
  refine ⟨insert z s, ?_, fun _ => Finset.mem_insert⟩
  change Face V (insert z s)
  refine ⟨⟨z, Finset.mem_insert_self _ _⟩, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | h
    · exact hz
    · exact hs.2.1 h
  · intro v hv w hw _
    rcases Finset.mem_insert.mp hv with rfl | h <;> rcases Finset.mem_insert.mp hw with rfl | g
    · exact Or.inl le_rfl
    · exact Or.inl (hl w (hs.2.1 g))
    · exact Or.inr (hl v (hs.2.1 h))
    · exact hs.2.2.total h g

end OMA.S_mo_476449
end

open OMA.S_mo_476449 in
theorem OMA.solution : type_of% @OMA.S_mo_476449.main := by
  refine ⟨?_, squareExample⟩
  intro A W _ Y
  exact ⟨hierarchy Y, complexOf _ (wordBits Y), fun _ => Iff.rfl,
    spaceTest (wordBits Y), fills (wordBits Y), coneApex (wordBits Y)⟩
