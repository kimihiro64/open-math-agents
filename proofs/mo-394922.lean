import OMAStatements.S_mo_394922

/-!
# Congruence by reflections and a two-distance network realization

Successive Lorentz reflections align finite configurations with equal
Gram matrices. Each reflection fixes the points matched so far. This
also proves that equality of one-edge marginals suffices for congruence.

For an arbitrary graph, encode every ordered node pair in two channels.
The signals share a channel precisely on edges. This keeps all squared
spatial norms equal to 2n. Distinct nodes have Lorentz product 2n-1 or
2n+1 according to adjacency. A cutoff strictly between their squares
separates the two levels.
-/

open Finset
noncomputable section
namespace OMA.S_mo_394922

variable {D I : Type} [Fintype D]

lemma symmetric (x y : Space D) : form x y = form y x := by
  simp only [form, mul_comm]

lemma leftAdd (x y z : Space D) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

lemma leftSub (x y z : Space D) : form (x - y) z = form x z - form y z := by
  simp only [form, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

lemma rightSub (x y z : Space D) : form x (y - z) = form x y - form x z := by
  rw [symmetric, leftSub, symmetric y, symmetric z]

lemma leftScale (a : ℝ) (x y : Space D) : form (a • x) y = a * form x y := by
  change a * x.1 * y.1 - ∑ i, a * x.2 i * y.2 i = a * (x.1 * y.1 - ∑ i, x.2 i * y.2 i)
  rw [mul_sub, Finset.mul_sum]
  simp only [mul_assoc]

lemma rightScale (a : ℝ) (x y : Space D) : form x (a • y) = a * form x y := by
  rw [symmetric, leftScale, symmetric y]

lemma projective (x y : Space D) (hx : 0 < form x x) (hy : 0 < form y y)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    invariant (a • x) (b • y) = invariant x y := by
  simp only [invariant, leftScale, rightScale]
  field_simp

lemma basicIdentity (x y : Space D) (hx : form x x = 1) (hy : form y y = 1) :
    2 * x.1 * y.1 * form x y =
      x.1 ^ 2 + y.1 ^ 2 + ∑ i, (x.1 * y.2 i - y.1 * x.2 i) ^ 2 := by
  have e (i : D) : (x.1 * y.2 i - y.1 * x.2 i) ^ 2 =
      x.1 ^ 2 * (y.2 i * y.2 i) + y.1 ^ 2 * (x.2 i * x.2 i) -
      (2 * x.1 * y.1) * (x.2 i * y.2 i) := by ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold form at hx hy ⊢
  linear_combination y.1 ^ 2 * hx + x.1 ^ 2 * hy

section
variable {x y : Space D}

lemma energy (x y : Space D) :
    0 ≤ ∑ i, (x.1 * y.2 i - y.1 * x.2 i) ^ 2 :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma formGe (hx : Upper x) (hy : Upper y) : 1 ≤ form x y := by
  have h := basicIdentity x y hx.1 hy.1
  have p : 0 < 2 * x.1 * y.1 := mul_pos (mul_pos (by norm_num) hx.2) hy.2
  apply le_of_mul_le_mul_left _ p
  rw [h, mul_one]
  nlinarith [energy x y, sq_nonneg (x.1 - y.1)]

lemma sheet (hx : Upper x) (hy : form y y = 1) (hp : 0 < form x y) : Upper y := by
  refine ⟨hy, ?_⟩
  by_contra! h
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.2.le) h) hp.le
  rw [basicIdentity _ _ hx.1 hy] at hn
  linarith [sq_pos_of_pos hx.2, sq_nonneg y.1, energy x y]

lemma same (hx : Upper x) (hy : Upper y) (h : form x y = 1) : x = y := by
  have e := basicIdentity x y hx.1 hy.1
  rw [h, mul_one] at e
  have z : x.1 = y.1 := by nlinarith [energy x y, sq_nonneg (x.1 - y.1)]
  have hz : ∑ i, (x.1 * y.2 i - y.1 * x.2 i) ^ 2 = 0 := by
    rw [← z] at e ⊢
    nlinarith
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg (x.1 * y.2 i - y.1 * x.2 i))).mp hz
  refine Prod.ext z (funext fun i => ?_)
  have hi := sq_eq_zero_iff.mp (hc i (mem_univ _))
  rw [← z] at hi
  exact mul_left_cancel₀ hx.2.ne' (sub_eq_zero.mp hi).symm

lemma normalized (x : Space D) (hx : 0 < form x x) :
    ∃! y : Space D, Upper y ∧ ∃ a : ℝ, a ≠ 0 ∧ y = a • x := by
  have h0 : 0 < x.1 ^ 2 := by
    have nn : 0 ≤ ∑ i, x.2 i * x.2 i := sum_nonneg fun _ _ => mul_self_nonneg _
    unfold form at hx
    nlinarith
  have hn : x.1 ≠ 0 := fun h => by rw [h] at h0; norm_num at h0
  let r := Real.sqrt (form x x)
  have hr : 0 < r := Real.sqrt_pos_of_pos hx
  have hr2 : r ^ 2 = form x x := Real.sq_sqrt hx.le
  let a := if 0 < x.1 then r⁻¹ else -r⁻¹
  have ha : a ≠ 0 := by unfold a; split <;> simp [hr.ne']
  have hu : Upper (a • x) := by
    constructor
    · rw [leftScale, rightScale, ← hr2]
      unfold a
      split <;> field_simp
    · change 0 < a * x.1
      unfold a
      split
      next h => exact mul_pos (inv_pos.mpr hr) h
      next h =>
        exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.mpr hr))
          (lt_of_le_of_ne (not_lt.mp h) hn)
  refine ⟨a • x, ⟨hu, a, ha, rfl⟩, ?_⟩
  rintro _ ⟨hv, b, _, rfl⟩
  apply same hv hu
  have eqn : form (b • x) (a • x) ^ 2 =
      form (b • x) (b • x) * form (a • x) (a • x) := by
    simp only [leftScale, rightScale]
    ring
  rw [hu.1, hv.1] at eqn
  nlinarith [formGe hv hu]

end

def motions (D : Type) [Fintype D] : Subgroup (Space D ≃ₗ[ℝ] Space D) where
  carrier := {T | Motion T}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' := by
    intro T U hT hU
    change Motion T at hT
    change Motion U at hU
    exact ⟨fun x y => (hT.1 (U x) (U y)).trans (hU.1 x y),
      fun x => (hT.2 (U x)).trans (hU.2 x)⟩
  inv_mem' := by
    intro T hT
    change Motion T at hT
    change Motion T.symm
    constructor
    · intro x y
      simpa using (hT.1 (T.symm x) (T.symm y)).symm
    · intro x
      simpa using (hT.2 (T.symm x)).symm

/-- Reflection in the Lorentz-orthogonal complement of v. -/
def bounce (v : Space D) : Space D →ₗ[ℝ] Space D where
  toFun x := x - (2 * form x v / form v v) • v
  map_add' := by
    intro x y
    rw [leftAdd, mul_add, add_div, add_smul, add_sub_add_comm]
  map_smul' := by
    intro a x
    simp only [leftScale, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

lemma bounceVal (v x : Space D) :
    bounce v x = x - (2 * form x v / form v v) • v := rfl

lemma twice {v : Space D} (hv : form v v ≠ 0) : Function.Involutive (bounce v) := by
  intro x
  have h : form (bounce v x) v = -form x v := by
    rw [bounceVal, leftSub, leftScale]
    field_simp
    ring
  rw [bounceVal, h, bounceVal, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

lemma keepsForm {v : Space D} (hv : form v v ≠ 0) (x y : Space D) :
    form (bounce v x) (bounce v y) = form x y := by
  rw [bounceVal, bounceVal, leftSub, leftScale, rightSub, rightSub, rightScale,
    rightScale, symmetric v y]
  field_simp
  ring

lemma align {x y : Space D} (hx : Upper x) (hy : Upper y) :
    ∃ T ∈ motions D, T x = y ∧ ∀ z, form z x = form z y → T z = z := by
  by_cases h : x = y
  · exact ⟨1, (motions D).one_mem, h, fun _ _ => rfl⟩
  have hv : form (x - y) (x - y) ≠ 0 := by
    rw [leftSub, rightSub, rightSub, hx.1, hy.1, symmetric y x]
    exact fun e => h (same hx hy (by linarith))
  let T := LinearEquiv.ofInvolutive (bounce (x - y)) (twice hv)
  have hp (u w : Space D) : form (T u) (T w) = form u w := keepsForm hv u w
  have tx : T x = y := by
    have e : 2 * form x (x - y) / form (x - y) (x - y) = 1 := by
      rw [div_eq_iff hv, leftSub, rightSub, rightSub, hx.1, hy.1, symmetric y x]
      ring
    change bounce (x - y) x = y
    rw [bounceVal, e, one_smul, sub_sub_cancel]
  have hu (w : Space D) (hw : Upper w) : Upper (T w) := by
    apply sheet hy ((hp w w).trans hw.1)
    rw [← tx, hp]
    exact lt_of_lt_of_le zero_lt_one (formGe hx hw)
  refine ⟨T, ⟨hp, fun w => ⟨?_, hu w⟩⟩, tx, ?_⟩
  · intro hw
    have htw : T (T w) = w := twice hv w
    exact htw ▸ hu _ hw
  · intro z hz
    change bounce (x - y) z = z
    simp [bounceVal, rightSub, hz]

/-- Finite congruence by successive reflections. At each step the
previously matched nodes lie in the fixed hyperplane. -/
lemma congruence (p q : I → Space D) (hp : ∀ i, Upper (p i))
    (hq : ∀ i, Upper (q i)) (he : ∀ i j, form (p i) (p j) = form (q i) (q j))
    (s : Finset I) : ∃ T ∈ motions D, ∀ i ∈ s, T (p i) = q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (motions D).one_mem, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T, hT, ht⟩ := ih
    have h : Motion T := hT
    obtain ⟨U, hU, hu, hf⟩ := align ((h.2 (p i)).mpr (hp i)) (hq i)
    refine ⟨U * T, (motions D).mul_mem hU hT, ?_⟩
    intro j hj
    rw [LinearEquiv.mul_apply]
    rcases mem_insert.mp hj with rfl | hj
    · exact hu
    · refine (hf _ ?_).trans (ht j hj)
      rw [h.1, he, ht j hj]

lemma level {x y : Space D} (hx : Upper x) (hy : Upper y) :
    invariant x y = form x y ^ 2 := by simp [invariant, hx.1, hy.1]

lemma validChance {x y : Space D} (hx : Upper x) (hy : Upper y)
    {b : ℝ} (hb : 0 < b) : 0 < chance b x y ∧ chance b x y < 1 := by
  rw [chance, level hx hy]
  have he : 0 < form x y ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one (formGe hx hy))
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ he)⟩

lemma chanceInj {x y u v : Space D} (hx : Upper x) (hy : Upper y)
    (hu : Upper u) (hv : Upper v) {b : ℝ} (hb : 0 < b) :
    chance b x y = chance b u v ↔ form x y = form u v := by
  have e := formGe hx hy
  have f := formGe hu hv
  rw [chance, chance, level hx hy, level hu hv, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h' := mul_left_cancel₀ hb.ne' h
    exact (sq_eq_sq₀ (by linarith : 0 ≤ form x y) (by linarith : 0 ≤ form u v)).mp
      (add_left_cancel h').symm
  · intro h
    rw [h]

lemma lawOrbit [Fintype I] (p q : I → Space D) (hp : ∀ i, Upper (p i))
    (hq : ∀ i, Upper (q i)) {b : ℝ} (hb : 0 < b) :
    (∀ l, likelihood b p l = likelihood b q l) ↔
      ∃ T ∈ motions D, ∀ i, T (p i) = q i := by
  constructor
  · intro h
    have he (i j : I) : form (p i) (p j) = form (q i) (q j) := by
      by_cases e : i = j
      · rw [e, (hp _).1, (hq _).1]
      · apply (chanceInj (hp i) (hp j) (hq i) (hq j) hb).mp
        simpa [likelihood] using h [(⟨(i, j), e⟩, true)]
    obtain ⟨T, hT, ht⟩ := congruence p q hp hq he univ
    exact ⟨T, hT, fun i => ht i (mem_univ _)⟩
  · rintro ⟨T, hT, ht⟩ l
    have h : Motion T := hT
    have he (i j : I) : chance b (p i) (p j) = chance b (q i) (q j) := by
      apply (chanceInj (hp i) (hp j) (hq i) (hq j) hb).mpr
      rw [← ht, ← ht, h.1]
    induction l with
    | nil => rfl
    | cons t l ih => simp only [likelihood, he, ih]

section
variable (G : SimpleGraph I)

/-- Standard basis entries, without imposing an enumeration on nodes. -/
def delta (i a : I) : ℝ := by
  classical
  exact if i = a then 1 else 0

def edge (i j : I) : ℝ := by
  classical
  exact if G.Adj i j then 1 else 0

lemma edgeSymm (i j : I) : edge G i j = edge G j i := by
  classical
  have e : G.Adj i j ↔ G.Adj j i := ⟨fun h => h.symm, fun h => h.symm⟩
  simp only [edge, e]

/-- For every ordered pair (a,b), one channel carries a. The signal
for b shares that channel exactly on edges. Otherwise it occupies
a separate channel. This gives each node the same squared norm. -/
def signal (i : I) (t : I × I × Bool) : ℝ := by
  classical
  exact if t.2.2 then
    delta i t.1 + (if G.Adj t.1 t.2.1 then delta i t.2.1 else 0)
  else if G.Adj t.1 t.2.1 then 0 else delta i t.2.1

lemma signalPair (i j a b : I) :
    (∑ t : Bool, signal G i (a,b,t) * signal G j (a,b,t)) =
      delta i a * delta j a + delta i b * delta j b +
      delta i a * delta j b * edge G a b + delta j a * delta i b * edge G a b := by
  classical
  rw [Fintype.sum_bool]
  by_cases e : G.Adj a b <;> simp [signal, edge, e]
  ring

variable [Fintype I]

lemma deltaSq (i j : I) : (∑ a : I, delta i a * delta j a) = delta i j := by
  classical
  simp [delta]

lemma readEdge (i j : I) :
    (∑ a : I, ∑ b : I, delta i a * delta j b * edge G a b) = edge G i j := by
  classical
  simp only [mul_assoc]
  simp_rw [← Finset.mul_sum]
  simp [delta, ite_mul]

lemma overlap (i j : I) :
    (∑ t, signal G i t * signal G j t) =
    2 * (Fintype.card I : ℝ) * delta i j + 2 * edge G i j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, signalPair, Finset.sum_add_distrib]
  rw [readEdge, readEdge, edgeSymm G j i]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, deltaSq]
  ring

def embedNode (i : I) : Space (I × I × Bool) :=
  (Real.sqrt (2 * (Fintype.card I : ℝ) + 1), signal G i)

lemma gramEntry (i j : I) :
    form (embedNode G i) (embedNode G j) =
    2 * (Fintype.card I : ℝ) + 1 - (2 * (Fintype.card I : ℝ) * delta i j + 2 * edge G i j) := by
  unfold form embedNode
  simp only [overlap, ← sq, Real.sq_sqrt (show 0 ≤ 2 * (Fintype.card I : ℝ) + 1 by positivity)]

lemma unitNode (i : I) : Upper (embedNode G i) := by
  classical
  constructor
  · rw [gramEntry]
    simp [delta, edge]
  · exact Real.sqrt_pos_of_pos (by positivity)

end

section
variable [Fintype I] (G : SimpleGraph I)

lemma separate : Function.Injective (embedNode G) := by
  classical
  intro i j h
  by_contra hn
  have e : signal G i (i,i,true) = signal G j (i,i,true) :=
    congrArg (fun x : Space (I × I × Bool) => x.2 (i,i,true)) h
  simp [signal, delta, Ne.symm hn] at e

lemma cutoffPos (I : Type) [Fintype I] : 0 < cutoff I := by
  unfold cutoff
  positivity

lemma recover (i j : I) (hij : i ≠ j) :
    G.Adj i j ↔ 1/2 < chance (cutoff I) (embedNode G i) (embedNode G j) := by
  classical
  have ht := cutoffPos I
  rw [chance, level (unitNode G i) (unitNode G j),
    lt_div_iff₀ (by positivity), gramEntry]
  have hc := formGe (unitNode G i) (unitNode G j)
  rw [gramEntry] at hc
  by_cases e : G.Adj i j
  · refine ⟨fun _ => ?_, fun _ => e⟩
    simp only [delta, edge, if_neg hij, if_pos e, cutoff] at hc ⊢
    nlinarith
  · refine ⟨fun h => (e h).elim, ?_⟩
    intro h
    simp only [delta, edge, if_neg hij, if_neg e, cutoff] at hc h
    nlinarith

lemma permutes (σ : Equiv.Perm I) :
    (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ↔
    ∃ T ∈ motions (I × I × Bool), ∀ i, T (embedNode G i) = embedNode G (σ i) := by
  classical
  constructor
  · intro h
    have e (i j : I) : form (embedNode G i) (embedNode G j) =
        form (embedNode G (σ i)) (embedNode G (σ j)) := by
      simp only [gramEntry, delta, edge, h, σ.injective.eq_iff]
    obtain ⟨T, hT, ht⟩ :=
      congruence (embedNode G) (fun i => embedNode G (σ i)) (unitNode G)
        (fun i => unitNode G _) e univ
    exact ⟨T, hT, fun i => ht i (mem_univ _)⟩
  · rintro ⟨T, hT, ht⟩ i j
    have hm : Motion T := hT
    by_cases he : i = j
    · subst j
      simp
    rw [recover G _ _ (σ.injective.ne he), recover G i j he, ← ht, ← ht]
    have eqn := hm.1
    simp only [chance, invariant, eqn]

lemma symmetries (σ : Equiv.Perm I) :
    (∀ i j, G.Adj (σ i) (σ j) ↔ G.Adj i j) ↔
    (∀ l, likelihood (cutoff I) (embedNode G) l =
      likelihood (cutoff I) (fun i => embedNode G (σ i)) l) := by
  rw [permutes, lawOrbit _ _ (unitNode G) (fun i => unitNode G (σ i)) (cutoffPos I)]

end

end OMA.S_mo_394922
end

open OMA.S_mo_394922 in
theorem OMA.solution : type_of% @OMA.S_mo_394922.main := by
  constructor
  · intro D _
    refine ⟨normalized, projective, ?_, motions D, fun _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro x y hx hy
      refine ⟨fun _ hb => validChance hx hy hb, ?_⟩
      intro b
      rw [chance, chance, level hx hy, level hy hx, symmetric x y]
    · intro x y hx hy
      obtain ⟨T, hT, he, _⟩ := align hx hy
      exact ⟨T, hT, he⟩
    · intro T hT x y
      have hm : Motion T := hT
      simp only [invariant, hm.1]
    · intro I _ p q hp hq b hb
      exact lawOrbit p q hp hq hb
  · intro I _ G
    exact ⟨embedNode G, separate G, unitNode G, cutoffPos I, recover G,
      fun σ => ⟨permutes G σ, symmetries G σ⟩⟩
