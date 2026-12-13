import OMAStatements.S_mo_137335

/-!
# Proof of the rotation-system evaluator

The label of a dart changes by merging two old labels. Equal labels
give equality under every map identifying the requested neighbors.
Applying that fact to the quotient map proves completeness of the
component counter. Materializing each round gives the same partition.

Primal and complementary dual boundary walks agree point by point.
An include/exclude recursion then produces the signed list. Its
universal weight identity handles coefficient extraction as well as
evaluation in any commutative ring.
-/

open Finset
noncomputable section
namespace OMA.S_mo_137335

variable {D E : Type}

section
variable [DecidableEq D]

lemma tie (l : List (D × D)) (x y : D) (h : (x,y) ∈ l) :
    paint l x = paint l y := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    rcases List.mem_cons.mp h with he | hr
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [paint, mergeAt, if_true]
      split <;> rfl
    · simp only [paint, mergeAt, ih hr]

/-- A map constant across the listed pairs is constant on each color. -/
lemma universal {X : Type} (l : List (D × D)) (c : D → X)
    (hc : ∀ x y, (x,y) ∈ l → c x = c y) (x y : D)
    (e : paint l x = paint l y) : c x = c y := by
  induction l generalizing x y with
  | nil =>
    change x = y at e
    exact congrArg c e
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    have h := ih (fun u v h => hc u v (List.mem_cons_of_mem _ h))
    have hab := hc a b (List.mem_cons_self ..)
    simp only [paint, mergeAt] at e
    split at e <;> split at e
    · next hx hy => exact (h _ _ hx).trans (h _ _ hy).symm
    · next hx _ => exact ((h _ _ hx).trans hab).trans (h _ _ e)
    · next _ hy => exact ((h _ _ e).trans hab.symm).trans (h _ _ hy).symm
    · exact h _ _ e

end

lemma regionCorrect [DecidableEq D] (ds : List D) (hds : ∀ x, x ∈ ds) (f g : D → D) :
    countRegions ds f g = regions f g := by
  let R := fun x y => f x = y ∨ g x = y
  let S := Relation.EqvGen.setoid R
  let c := paint (pairs ds f g)
  have links (x y : D) : (x,y) ∈ pairs ds f g ↔ R x y := by
    simp [pairs, R, hds, eq_comm, exists_or]
  have connected (x y : D) (h : Relation.EqvGen R x y) : c x = c y := by
    induction h with
    | rel a b hab => exact tie _ a b ((links a b).mpr hab)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik
  have converse (x y : D) (h : c x = c y) :
      Quotient.mk S x = Quotient.mk S y := by
    apply universal (pairs ds f g) (Quotient.mk S) _ x y h
    intro a b hab
    exact Quotient.sound (Relation.EqvGen.rel a b ((links a b).mp hab))
  let C := (ds.map c).toFinset
  let tag (x : D) : ↥C := ⟨c x, List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨x, hds x, rfl⟩)⟩
  let enc : Quotient S → ↥C := Quotient.lift tag
    (fun x y h => Subtype.ext (connected x y h))
  have hi : Function.Injective enc := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y e
    exact converse x y (congrArg Subtype.val e)
  have hs : Function.Surjective enc := by
    intro a
    obtain ⟨x, _, hx⟩ := List.mem_map.mp (List.mem_toFinset.mp a.property)
    exact ⟨Quotient.mk S x, Subtype.ext hx⟩
  change C.card = Nat.card (Quotient S)
  rw [Nat.card_congr (Equiv.ofBijective enc ⟨hi, hs⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]

section
variable [Fintype E] [DecidableEq E]

lemma shared (rot : Dart E → Dart E) (S : Finset E) :
    dual rot ∘ cross Sᶜ = rot ∘ cross S := by
  funext d
  obtain ⟨e, b⟩ := d
  by_cases h : e ∈ S <;> simp [dual, cross, h]

lemma degreeCorrect (ds : List (Dart E)) (hd : ∀ d, d ∈ ds)
    (rot : Dart E → Dart E) (S : Finset E) :
    measureState ds rot S = degree rot S := by
  simp only [measureState, regionCorrect ds hd, degree, components, genus, boundaries, shared]

end

section
variable {R : Type} [CommRing R]

lemma readAppend (w : Degree → R) (l k : List Term) :
    readTerms w (l ++ k) = readTerms w l + readTerms w k := by
  simp [readTerms]

lemma readNeg (w : Degree → R) (l : List Term) :
    readTerms w (l.map reverseSign) = -readTerms w l := by
  induction l with
  | nil => simp [readTerms]
  | cons p l ih =>
    obtain ⟨b,d⟩ := p
    unfold readTerms at ih ⊢
    cases b <;> simp only [List.map_cons, List.sum_cons, ih, reverseSign] <;>
      simp <;> ring

variable [DecidableEq E]

lemma partitionSum (T : Finset E) (a : E) (ha : a ∉ T) (f : Finset E → R) :
    ∑ S ∈ (insert a T).powerset, f S =
      (∑ S ∈ T.powerset, f S) + ∑ S ∈ T.powerset, f (insert a S) := by
  have no (S : Finset E) (hs : S ∈ T.powerset) : a ∉ S :=
    fun h => ha (mem_powerset.mp hs h)
  have hd : Disjoint T.powerset (T.powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro S hs he
    obtain ⟨U, _, rfl⟩ := mem_image.mp he
    exact no _ hs (mem_insert_self ..)
  have inj : Set.InjOn (insert a) (↑T.powerset : Set (Finset E)) := by
    intro S hs U hu he
    have h := congrArg (fun W : Finset E => W.erase a) he
    simpa [no S hs, no U hu] using h
  rw [powerset_insert, Finset.sum_union hd, Finset.sum_image inj]

def alternating (T S : Finset E) (f : Finset E → R) : R :=
  ∑ U ∈ T.powerset, (-1 : R) ^ U.card * f (S ∪ U)

lemma splitSum (T S : Finset E) (a : E) (ha : a ∉ T) (f : Finset E → R) :
    alternating (insert a T) S f = alternating T S f - alternating T (insert a S) f := by
  unfold alternating
  rw [partitionSum T a ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro U hu
  have h : a ∉ U := fun h' => ha (mem_powerset.mp hu h')
  have he : S ∪ insert a U = insert a S ∪ U := by
    ext x
    simp only [mem_union, mem_insert]
    rw [or_left_comm, or_assoc]
  rw [card_insert_of_notMem h, pow_succ, he]
  ring

end

section
variable [DecidableEq E]

lemma termCount (m : Finset E → Degree) (es : List E) (S : Finset E) :
    (enumerateStates m es S).length = 2 ^ es.length := by
  induction es generalizing S with
  | nil => simp [enumerateStates]
  | cons a l ih =>
    simp only [enumerateStates, List.length_append, List.length_map, ih, List.length_cons]
    rw [pow_succ, mul_two]

variable {R : Type} [CommRing R]

lemma signed (m : Finset E → Degree) (w : Degree → R)
    (es : List E) (hn : es.Nodup) (S : Finset E) :
    readTerms w (enumerateStates m es S) =
      (-1 : R) ^ es.length * alternating es.toFinset S (fun U => w (m U)) := by
  induction es generalizing S with
  | nil => simp [enumerateStates, readTerms, alternating]
  | cons a l ih =>
    obtain ⟨h, hl⟩ := List.nodup_cons.mp hn
    have ha : a ∉ l.toFinset := by simpa using h
    rw [enumerateStates, readAppend, readNeg, ih hl, ih hl, List.toFinset_cons,
      List.length_cons, splitSum _ _ _ ha, pow_succ]
    ring

variable [Fintype E]

lemma correct (ds : List (Dart E)) (hd : ∀ d, d ∈ ds)
    (rot : Dart E → Dart E) (es : List E) (hn : es.Nodup) (w : Degree → R) :
    readTerms w (calculate ds rot es) =
    (-1 : R) ^ es.toFinset.card *
      ∑ S ∈ es.toFinset.powerset, (-1 : R) ^ S.card * w (degree rot S) := by
  rw [calculate, signed _ _ es hn, List.toFinset_card_of_nodup hn]
  simp only [alternating, empty_union, degreeCorrect ds hd]

end

section
variable [DecidableEq D]

lemma readBack (ds : List D) (c : D → D) (x : D) (h : x ∈ ds) :
    lookupColor (table ds c) x = c x := by
  induction ds with
  | nil => simp at h
  | cons a l ih =>
    change lookupColor ((a, c a) :: table l c) x = c x
    rw [lookupColor]
    split
    next he => rw [he]
    next he => exact ih ((List.mem_cons.mp h).resolve_left he)

lemma tablesCorrect (ds : List D) (hd : ∀ x, x ∈ ds) (ps : List (D × D)) :
    lookupColor (tables ds ps) = paint ps := by
  induction ps with
  | nil =>
    funext x
    exact readBack ds id x (hd x)
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    rw [tables, ih, paint]
    exact funext fun x => readBack ds _ x (hd x)

lemma tabulated (ds : List D) (hd : ∀ x, x ∈ ds) (f g : D → D) :
    tabCount ds f g = countRegions ds f g := by
  simp only [tabCount, countRegions, tablesCorrect ds hd]

end

lemma sameOutput [Fintype E] [DecidableEq E] (ds : List (Dart E)) (hd : ∀ d, d ∈ ds)
    (rot : Dart E → Dart E) (es : List E) : evaluate ds rot es = calculate ds rot es := by
  have h : tabState ds rot = measureState ds rot := by
    funext S
    simp only [tabState, measureState, tabulated ds hd]
  rw [evaluate, h, calculate]

end OMA.S_mo_137335
end

open OMA.S_mo_137335 in
theorem OMA.solution : type_of% @OMA.S_mo_137335.main := by
  constructor
  · intro D _ ds hd f g
    exact (tabulated ds hd f g).trans (regionCorrect ds hd f g)
  · intro E _ _ rot ds hd
    constructor
    · intro S
      constructor
      · rw [boundaries, shared, boundaries]
      · simp only [tabState, tabulated ds hd, regionCorrect ds hd,
          degree, components, genus, boundaries, shared]
    · intro es hn
      rw [sameOutput ds hd]
      exact ⟨termCount _ _ _, fun _ _ w => correct ds hd rot es hn w,
        fun _ _ Y A B => correct ds hd rot es hn (monomial Y A B)⟩
