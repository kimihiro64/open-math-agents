import OMAStatements.S_mo_395376

/-!
# A finite extension test for colliding numerical stencils

Subtract the sample at node zero. For each coordinate integrate one
partial derivative along each segment from that node. The new weights
are the old weights times the coordinate differences. The base term
then vanishes in the reduced sums, and each reduced moment uses one
additional degree. Carry the segment parameter through the induction
before integrating. This way no estimate divides by a separation.
-/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_395376

section
variable {I J : Type} [TopologicalSpace J] {k d : ℕ} {e : I → J}

lemma extTotal {p : J → Fin (k+1) → Point d} {w : I → Fin (k+1) → ℝ}
    (hm : Moments e p w) : Extends e (fun i => ∑ j, w i j) := by
  obtain ⟨g,hg,eg⟩ := hm 0 (Nat.zero_le _) Fin.elim0
  exact ⟨g,hg,fun i => by simpa [stencil, mono] using eg i⟩

lemma extAdd {a b : I → ℝ} (ha : Extends e a) (hb : Extends e b) :
    Extends e (fun i => a i + b i) := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  exact ⟨fun x => f x + g x, hf.add hg, fun i => by simp only [ef, eg]⟩

lemma extSum {a : Fin d → I → ℝ} (ha : ∀ j, Extends e (a j)) :
    Extends e (fun i => ∑ j, a j i) := by
  unfold Extends at ha
  choose f h using ha
  exact ⟨fun x => ∑ j, f j x, continuous_finsetSum _ (fun j _ => (h j).1),
    fun i => Finset.sum_congr rfl (fun j _ => (h j).2 i)⟩

lemma extIntegral {a : I × ℝ → ℝ}
    (ha : Extends (fun z : I × ℝ => (e z.1, z.2)) a) :
    Extends e (fun i => ∫ t : ℝ in (0 : ℝ)..1, a (i,t)) := by
  obtain ⟨f,hf,ef⟩ := ha
  refine ⟨fun y => ∫ t : ℝ in (0 : ℝ)..1, f (y,t), ?_, ?_⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun y t => f (y,t)) hf 0 1
  · intro i
    have he (t : ℝ) : f (e i,t) = a (i,t) := ef (i,t)
    simp only [he]

def lowerW (p : J → Fin (k+2) → Point d) (w : I → Fin (k+2) → ℝ) (r : Fin d)
    (e : I → J) (z : I × ℝ) (j : Fin (k+1)) : ℝ :=
  w z.1 j.succ * (p (e z.1) j.succ r - p (e z.1) 0 r)

lemma lowerMoments {p : J → Fin (k+2) → Point d} {w : I → Fin (k+2) → ℝ}
    (hp : Continuous p) (hm : Moments e p w) (r : Fin d) :
    Moments (fun z : I × ℝ => (e z.1,z.2))
      (fun z : J × ℝ => fun j : Fin (k+1) => p z.1 j.succ) (lowerW p w r e) := by
  intro m h a
  let b : Fin (m+1) → Fin d := Fin.cons r a
  obtain ⟨f,hf,ef⟩ := hm (m+1) (Nat.succ_le_succ h) b
  obtain ⟨g,hg,eg⟩ := hm m (Nat.le_succ_of_le h) a
  refine ⟨fun z => f z.1 - p z.1 0 r * g z.1, by fun_prop, ?_⟩
  rintro ⟨i,t⟩
  change f (e i) - p (e i) 0 r * g (e i) = _
  rw [ef, eg]
  simp only [stencil, Function.comp_apply, lowerW]
  have hb (x : Point d) : mono b x = x r * mono a x := by
    unfold mono
    rw [Fin.prod_univ_succ]
    simp [b]
  simp only [hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ]
  have hz (x y z : ℝ) : x * (y * z) - y * (x * z) = 0 := by ring
  rw [hz, zero_add]
  exact Finset.sum_congr rfl (fun j _ => by ring)

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {d k : ℕ}
  {f : F × Point d → ℝ}

/-- Transport the base point and the segment parameter as extra arguments. -/
def portion (f : F × Point d → ℝ) (r : Fin d)
    (z : (F × Point d × ℝ) × Point d) : ℝ :=
  fderiv ℝ f (z.1.1, z.1.2.1 + z.1.2.2 • (z.2 - z.1.2.1)) (0, Pi.single r 1)

lemma portionSmooth (hf : ContDiff ℝ (k+1 : ℕ) f) (r : Fin d) :
    ContDiff ℝ k (portion f r) := by
  have hd : ContDiff ℝ k (fderiv ℝ f) := hf.fderiv_right (by simp)
  unfold portion
  exact (hd.comp (f := fun z : (F × Point d × ℝ) × Point d =>
    (z.1.1, z.1.2.1 + z.1.2.2 • (z.2 - z.1.2.1))) (by fun_prop)).clm_apply contDiff_const

lemma partialSum (L : F × Point d →L[ℝ] ℝ) (x : Point d) :
    (∑ r, x r * L (0, Pi.single r 1)) = L (0, x) := by
  have e : (∑ i, x i • ((0, Pi.single i (1 : ℝ)) : F × Point d)) = (0,x) := by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · ext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [← e]
  simp only [map_sum, map_smul, smul_eq_mul]

lemma portionCont (hf : ContDiff ℝ (k+1 : ℕ) f) (r : Fin d) (y : F)
    (a x : Point d) : Continuous (fun t : ℝ => portion f r ((y,a,t),x)) :=
  (portionSmooth hf r).continuous.comp (f := fun t : ℝ => ((y,a,t),x)) (by fun_prop)

lemma segment (hf : ContDiff ℝ (k+1 : ℕ) f) (y : F) (a x : Point d) :
    f (y,x) - f (y,a) = ∑ r, (x r - a r) *
      ∫ t : ℝ in (0 : ℝ)..1, portion f r ((y,a,t),x) := by
  let c : ℝ → F × Point d := fun t => (y, a + t • (x-a))
  let g : Fin d → ℝ → ℝ := fun r t => (x r - a r) * portion f r ((y,a,t),x)
  have cg (r : Fin d) : Continuous (g r) :=
    continuous_const.mul (portionCont hf r y a x)
  have hder (t : ℝ) : HasDerivAt (fun s => f (c s)) (∑ r, g r t) t := by
    have hc : HasDerivAt c (0,x-a) t := by
      simpa [c] using (hasDerivAt_const t y).prodMk
        (((hasDerivAt_id' t).smul_const (x-a)).const_add a)
    have hdf := (hf.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t hc
    rw [← partialSum] at hdf
    exact hdf
  have ci : Continuous (fun t => ∑ r, g r t) := continuous_finsetSum _ (fun r _ => cg r)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) (ci.intervalIntegrable 0 1 (μ := MeasureTheory.volume))
  rw [intervalIntegral.integral_finsetSum (f := g)
    (fun r _ => (cg r).intervalIntegrable 0 1)] at h
  simpa [c, g, intervalIntegral.integral_const_mul] using h.symm

end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {d k : ℕ}

lemma splitRule {f : F × Point d → ℝ} (hf : ContDiff ℝ (k+1 : ℕ) f)
    (y : F) (p : Fin (k+2) → Point d) (w : Fin (k+2) → ℝ) :
    (∑ j, w j * f (y,p j)) = (∑ j, w j) * f (y,p 0) +
      ∑ r, ∫ t : ℝ in (0 : ℝ)..1, ∑ j : Fin (k+1),
        w j.succ * (p j.succ r - p 0 r) * portion f r ((y,p 0,t),p j.succ) := by
  rw [← sub_eq_iff_eq_add', Finset.sum_mul, ← Finset.sum_sub_distrib,
    Fin.sum_univ_succ, sub_self, zero_add]
  simp only [← mul_sub, segment hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, mul_assoc]
  · intro j _
    exact (continuous_const.mul (portionCont hf r y (p 0) (p j.succ))).intervalIntegrable 0 1

lemma extendWith {I J : Type} [TopologicalSpace J] {e : I → J}
    {p : J → Fin (k+1) → Point d} {w : I → Fin (k+1) → ℝ}
    (hp : Continuous p) (hm : Moments e p w) {y : J → F} (hy : Continuous y)
    {f : F × Point d → ℝ} (hf : ContDiff ℝ k f) :
    Extends e (fun i => ∑ j, w i j * f (y (e i),p (e i) j)) := by
  induction k generalizing I J F with
  | zero =>
    obtain ⟨g,hg,eg⟩ := extTotal hm
    have hc := hf.continuous
    refine ⟨fun x => g x * f (y x, p x 0), by fun_prop, ?_⟩
    intro i
    simp only [eg, Finset.sum_mul]
    have he (j : Fin (0+1)) : j = 0 := by
      apply Fin.ext
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)
    exact Finset.sum_congr rfl (fun j _ => by rw [he j])
  | succ k ih =>
    obtain ⟨g,hg,eg⟩ := extTotal hm
    have hc := hf.continuous
    have h0 : Extends e (fun i => (∑ j, w i j) * f (y (e i),p (e i) 0)) :=
      ⟨fun x => g x * f (y x, p x 0), by fun_prop, fun i => by simp only [eg]⟩
    let a (r : Fin d) (z : I × ℝ) : ℝ :=
      ∑ j : Fin (k+1), lowerW p w r e z j *
        portion f r ((y (e z.1),p (e z.1) 0,z.2),p (e z.1) j.succ)
    have ha (r : Fin d) :
        Extends (fun z : I × ℝ => (e z.1,z.2)) (a r) := by
      have hpc : Continuous (fun z : J × ℝ => fun j : Fin (k+1) => p z.1 j.succ) := by
        fun_prop
      have hyc : Continuous (fun z : J × ℝ => (y z.1,p z.1 0,z.2)) := by fun_prop
      exact ih hpc (lowerMoments hp hm r) hyc (portionSmooth hf r)
    have h1 := extSum (a := fun r i => ∫ t : ℝ in (0 : ℝ)..1, a r (i,t))
      (fun r => extIntegral (ha r))
    obtain ⟨u,hu,eu⟩ := extAdd h0 h1
    refine ⟨u,hu,?_⟩
    intro i
    exact (eu i).trans (splitRule hf (y (e i)) (p (e i)) (w i)).symm

lemma momentCriterion {I J : Type} [TopologicalSpace J] (e : I → J)
    (p : J → Fin (k+1) → Point d) (hp : Continuous p) (w : I → Fin (k+1) → ℝ) :
    (∀ f : Point d → ℝ, ContDiff ℝ k f → Extends e (stencil (p ∘ e) w f)) ↔
      Moments e p w := by
  constructor
  · intro h m _ a
    apply h
    unfold mono
    apply contDiff_prod
    intro i _
    fun_prop
  · intro hm f hf
    have h : ContDiff ℝ k (fun z : ℝ × Point d => f z.2) := by fun_prop
    exact extendWith hp hm (y := fun _ => (0 : ℝ)) continuous_const h

end

section
variable {n d : ℕ} {ι : Type}

lemma completion {A : Config n d → ι → ℝ} (hA : Continuous A) :
    IsEmbedding (graphMap A) ∧ IsComplete (closure (range (graphMap A))) := by
  have hc : Continuous (graphMap A) := continuous_subtype_val.prodMk hA
  exact ⟨IsEmbedding.of_comp hc continuous_fst IsEmbedding.subtypeVal, isClosed_closure.isComplete⟩

lemma universal (A : Config n d → ι → ℝ)
    {J : Type} [TopologicalSpace J] (e : Config n d → J) (he : DenseRange e)
    (p : J → Fin n → Point d) (hp : Continuous p) (pe : ∀ i, p (e i) = i.val) :
    (∀ r : ι, Extends e (fun i => A i r)) ↔
      ∃! G : J → (Fin n → Point d) × (ι → ℝ), Continuous G ∧
        (∀ i, G (e i) = graphMap A i) ∧ (∀ j, (G j).1 = p j) ∧
        ∀ j, G j ∈ closure (range (graphMap A)) := by
  constructor
  · intro h
    unfold Extends at h
    choose b hb using h
    let G : J → (Fin n → Point d) × (ι → ℝ) := fun j => (p j, fun r => b r j)
    have hc : Continuous G := hp.prodMk (continuous_pi (fun r => (hb r).1))
    have hg (i) : G (e i) = graphMap A i :=
      Prod.ext (pe i) (funext (fun r => (hb r).2 i))
    refine ⟨G, ⟨hc,hg,fun _ => rfl,?_⟩, ?_⟩
    · intro j
      refine he.induction_on (p := fun y => G y ∈ closure (range (graphMap A)))
        j (isClosed_closure.preimage hc) ?_
      intro i
      rw [hg]
      exact subset_closure (mem_range_self _)
    · intro W hW
      exact he.equalizer hW.1 hc (funext (fun i => (hW.2.1 i).trans (hg i).symm))
  · rintro ⟨G,⟨hc,hg,_⟩,_⟩ r
    exact ⟨fun j => (G j).2 r, (continuous_apply r).comp hc.snd,
      fun i => by simp only [hg, graphMap]⟩

lemma momentSpace {k : ℕ} (w : Config (k+1) d → Fin (k+1) → ℝ) (hw : Continuous w) :
    Continuous (dataMap w) ∧ ∀ f : Point d → ℝ, ContDiff ℝ k f →
      Extends (graphMap (dataMap w)) (stencil Subtype.val w f) := by
  constructor
  · apply continuous_pi
    intro r
    simp only [dataMap, stencil, mono]
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul
    · fun_prop
    · apply continuous_finsetProd
      intro i _
      exact (continuous_apply (r.2 i)).comp ((continuous_apply j).comp continuous_subtype_val)
  · intro f hf
    let e := graphMap (dataMap w)
    have hm : Moments e Prod.fst w := by
      intro m ht a
      let r : Keys k d := ⟨⟨m, Nat.lt_succ_of_le ht⟩, a⟩
      exact ⟨fun z => z.2 r, (continuous_apply r).comp continuous_snd, fun _ => rfl⟩
    exact (momentCriterion e Prod.fst continuous_fst w).mpr hm f hf

end

lemma joint {d : ℕ} {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (quotientAt f) := by
  let g : (Point d × Point d × ℝ) → ℝ → ℝ :=
    fun z t => fderiv ℝ f (z.1 + t • (z.2.2 • z.2.1)) z.2.1
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have cg : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    fun_prop
  have h : quotientAt f = fun z => ∫ t : ℝ in (0 : ℝ)..1, g z t := by
    funext z
    rcases z with ⟨p,v,h⟩
    by_cases hz : h = 0
    · simp [quotientAt, g, hz]
    let c : ℝ → Point d := fun t => p + t • (h • v)
    have hh (t : ℝ) : HasDerivAt (fun s => f (c s)) (h * g (p,v,h) t) t := by
      have hc : HasDerivAt c (h • v) t := by
        simpa [c] using ((hasDerivAt_id' t).smul_const (h • v)).const_add p
      have hdf := (hf.differentiable one_ne_zero (c t)).hasFDerivAt.comp_hasDerivAt t hc
      rw [map_smul, smul_eq_mul] at hdf
      exact hdf
    have hi : Continuous (fun t : ℝ => h * g (p,v,h) t) :=
      continuous_const.mul (cg.comp (f := fun t : ℝ => ((p,v,h), t)) (by fun_prop))
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
      (hi.intervalIntegrable 0 1 (μ := MeasureTheory.volume))
    rw [intervalIntegral.integral_const_mul] at he
    simp only [quotientAt, if_neg hz, div_eq_iff hz]
    simpa [c, mul_comm] using he.symm
  rw [h]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cg 0 1

lemma oriented : ¬ ∃ g : ℝ → ℝ → ℝ, ∀ x y : ℝ, x ≠ y →
    g x y = g y x ∧ g x y = (y - x) / |y - x| := by
  rintro ⟨g,hg⟩
  obtain ⟨e,a⟩ := hg 0 1 zero_ne_one
  have b := (hg 1 0 one_ne_zero).2
  norm_num at a b
  linarith

lemma distinctTriangle (u h : ℝ) (hh : 0 < h) :
    Function.Injective (h • triangle u) := by
  intro i j he
  have e := congrFun he (0 : Fin 2)
  simp only [Pi.smul_apply, smul_eq_mul, triangle, if_true] at e
  have ev := mul_left_cancel₀ hh.ne' e
  exact Fin.ext (Nat.cast_injective (R := ℝ) ev)

lemma twoScales :
    ¬ ∃ G : (ℝ × (Fin 3 → Point 2)) → ℝ,
      ContinuousAt G (0, triangle 0) ∧ ∀ h : ℝ, 0 < h → ∀ u : ℝ,
        G (h, triangle u) = secondY h (h • triangle u) := by
  rintro ⟨G,hG,e⟩
  have hc : Continuous triangle := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hj : j = 0
    · simp [triangle, hj, continuous_const]
    by_cases hi : i = 1
    · simp [triangle, hj, hi, continuous_id']
    simp [triangle, hj, hi, continuous_const]
  have pin (c : ℝ) : G (0, triangle 0) = -2 * c := by
    let q : ℝ → ℝ × (Fin 3 → Point 2) := fun h => (h, triangle (c*h))
    have hq : Continuous q := by unfold q; fun_prop
    have hl : Tendsto q (𝓝[>] 0) (𝓝 (0, triangle 0)) := by
      have hd := hq.continuousAt (x := 0) |>.continuousWithinAt (s := Ioi 0)
      simpa [ContinuousWithinAt, q] using hd
    have ha : Tendsto (G ∘ q) (𝓝[>] 0) (𝓝 (-2 * c)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      change -2 * c = G (h, triangle (c*h))
      rw [e h hh]
      simp [secondY, triangle, show (2 : Fin 3) ≠ 1 by decide]
      field_simp
    exact tendsto_nhds_unique (hG.tendsto.comp hl) ha
  linarith [pin 0, pin 1]

end OMA.S_mo_395376
end

open OMA.S_mo_395376 in
theorem OMA.solution : type_of% @OMA.S_mo_395376.main := by
  refine ⟨?_, ?_, ?_, fun _ _ hf => joint hf, oriented, distinctTriangle, twoScales⟩
  · intro n d ι A hA
    exact ⟨(completion hA).1, (completion hA).2, fun J _ e he p hp pe => universal A e he p hp pe⟩
  · intro k d I J inst e p hp w
    exact momentCriterion e p hp w
  · intro k d w hw
    exact momentSpace w hw
