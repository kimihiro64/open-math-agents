import OMAStatements.S_mo_442545

/-!
# A split step in extended KS coordinates

Each shear subtracts the differential of a scalar function. Symmetry
of the Hessian cancels its two contributions to the alternating form.
Quarter turns on one canonical block convert that rule into the drift
and clock substeps. The first variations add at step zero. The vertical
momentum remains unchanged because the potential and the radius have
zero derivative in the fibre direction.
-/

noncomputable section
namespace OMA.S_mo_442545

lemma projectL {c : ℝ → Phase} {v : Phase} (h : HasDerivAt c v 0) :
    HasDerivAt (fun s => (c s).1) v.1 0 :=
  (ContinuousLinearMap.fst ℝ X X).hasFDerivAt.comp_hasDerivAt 0 h

lemma projectR {c : ℝ → Phase} {v : Phase} (h : HasDerivAt c v 0) :
    HasDerivAt (fun s => (c s).2) v.2 0 :=
  (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.comp_hasDerivAt 0 h

lemma coords_pair (L : X →L[ℝ] ℝ) (x : X) : pairX (coords L) x = L x := by
  have e : (∑ i, x.1 i • ((Pi.single i (1 : ℝ), 0) : X)) +
      (∑ i, x.2 i • ((0, Pi.single i (1 : ℝ)) : X)) = x := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  calc
    _ = L ((∑ i, x.1 i • ((Pi.single i (1 : ℝ), 0) : X)) +
        (∑ i, x.2 i • ((0, Pi.single i (1 : ℝ)) : X))) := by
      simp only [pairX, coords, dot, map_add, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg L e

lemma pair_sub (x y w : X) (a : ℝ) :
    pairX (x - a • y) w = pairX x w - a * pairX y w := by
  simp only [pairX, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma symmGrad {F : X → ℝ} (hf : ContDiff ℝ 2 F) (x v w : X) :
    fderiv ℝ (fderiv ℝ F) x v w = fderiv ℝ (fderiv ℝ F) x w v :=
  (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) v w

lemma dcoords {f : ℝ → X →L[ℝ] ℝ} {L : X →L[ℝ] ℝ}
    (h : HasDerivAt f L 0) :
    HasDerivAt (fun s => coords (f s)) (coords L) 0 := by
  have aux (x : X) : HasDerivAt (fun s => f s x) (L x) 0 := by
    simpa using h.clm_apply (hasDerivAt_const (0 : ℝ) x)
  exact (hasDerivAt_pi.mpr (fun i => aux (Pi.single i 1, 0))).prodMk
    (hasDerivAt_pi.mpr (fun i => aux (0, Pi.single i 1)))

lemma gradPath {F : X → ℝ} (hf : ContDiff ℝ 2 F) {c : ℝ → Phase}
    {v : Phase} (h : HasDerivAt c v 0) :
    HasDerivAt (fun s => coords (fderiv ℝ F (c s).1))
      (coords (fderiv ℝ (fderiv ℝ F) (c 0).1 v.1)) 0 := by
  have hh : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by norm_num)
  exact dcoords (((hh.differentiable one_ne_zero) (c 0).1).hasFDerivAt.comp_hasDerivAt 0
    (projectL h))

lemma shearPath {F : X → ℝ} (hf : ContDiff ℝ 2 F) (h : ℝ)
    {c : ℝ → Phase} {v : Phase} (hv : HasDerivAt c v 0) :
    HasDerivAt (fun s => kick F h (c s))
      (v.1, v.2 - h • coords (fderiv ℝ (fderiv ℝ F) (c 0).1 v.1)) 0 :=
  (projectL hv).prodMk ((projectR hv).sub ((gradPath hf hv).const_smul h))

lemma shear {F : X → ℝ} (hf : ContDiff ℝ 2 F) (h : ℝ) : Symp (kick F h) := by
  intro c d v w e hv hw
  refine ⟨_, _, shearPath hf h hv, shearPath hf h hw, ?_⟩
  simp only [form, pair_sub, coords_pair, e]
  rw [symmGrad hf (d 0).1 v.1 w.1]
  ring

lemma shearCons {F : X → ℝ} (hf : ContDiff ℝ 2 F) :
    Consistent (fun z => F z.1) (kick F) := by
  refine ⟨by intro z; simp [kick], ?_⟩
  intro z
  refine ⟨(0, -coords (fderiv ℝ F z.1)), ?_, ?_⟩
  · intro c v e hv
    have h := (hasDerivAt_id' (0 : ℝ)).smul (gradPath hf hv)
    have h' : HasDerivAt (fun s => s • coords (fderiv ℝ F (c s).1))
        (coords (fderiv ℝ F z.1)) 0 := by simp only [zero_smul, zero_add, one_smul, e] at h; exact h
    change HasDerivAt _ (v.1 + 0, v.2 + -coords (fderiv ℝ F z.1)) 0
    rw [add_zero, ← sub_eq_add_neg]
    exact (projectL hv).prodMk ((projectR hv).sub h')
  · intro c v e hv
    have eq : form (0, -coords (fderiv ℝ F z.1)) v = fderiv ℝ F z.1 v.1 := by
      rw [← coords_pair]
      simp [form, pairX, dot, neg_mul, Finset.sum_neg_distrib, add_comm]
    rw [eq, ← e]
    exact ((hf.differentiable (by norm_num)) (c 0).1).hasFDerivAt.comp_hasDerivAt 0
      (projectL hv)

lemma shearRev (F : X → ℝ) (h : ℝ) (z : Phase) : kick F (-h) (kick F h z) = z := by
  simp [kick]

lemma sumForm (u v w : Phase) : form (u + v) w = form u w + form v w := by
  simp only [form, pairX, dot, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    add_mul, mul_add, Finset.sum_add_distrib]
  ring

lemma sympChain {S T : Phase → Phase} (hs : Symp S) (ht : Symp T) :
    Symp (fun z => T (S z)) := by
  intro c d v w e hv hw
  obtain ⟨a,b,ha,hb,hab⟩ := hs c d v w e hv hw
  obtain ⟨l,r,hl,hr,hlr⟩ := ht _ _ a b (congrArg S e) ha hb
  exact ⟨l,r,hl,hr,hlr.trans hab⟩

lemma consChain {H G : Phase → ℝ} {S T : ℝ → Phase → Phase}
    (hs : Consistent H S) (ht : Consistent G T) :
    Consistent (fun z => H z + G z) (fun h z => T h (S h z)) := by
  refine ⟨fun z => by simp only [hs.1, ht.1], ?_⟩
  intro z
  obtain ⟨a,ha,da⟩ := hs.2 z
  obtain ⟨b,hb,db⟩ := ht.2 z
  refine ⟨a + b, ?_, ?_⟩
  · intro c v e hv
    rw [← add_assoc]
    exact hb _ _ ((hs.1 (c 0)).trans e) (ha c v e hv)
  · intro c v e hv
    rw [sumForm]
    exact (da c v e hv).add (db c v e hv)

def TurnData (R T : Phase → Phase) : Prop :=
  (∀ z, T (R z) = z) ∧ (∀ z, R (T z) = z) ∧
  (∀ v w, T (v + w) = T v + T w) ∧
  (∀ v w, form (R v) (R w) = form v w) ∧
  ∀ (c : ℝ → Phase) v, HasDerivAt c v 0 →
    HasDerivAt (fun s => R (c s)) (R v) 0 ∧
    HasDerivAt (fun s => T (c s)) (T v) 0

lemma blocks {c : ℝ → Phase} {v : Phase} (hv : HasDerivAt c v 0) :
    HasDerivAt (fun s => (c s).1.1) v.1.1 0 ∧
    HasDerivAt (fun s => (c s).1.2) v.1.2 0 ∧
    HasDerivAt (fun s => (c s).2.1) v.2.1 0 ∧
    HasDerivAt (fun s => (c s).2.2) v.2.2 0 :=
  ⟨(ContinuousLinearMap.fst ℝ V4 V4).hasFDerivAt.comp_hasDerivAt 0 (projectL hv),
   (ContinuousLinearMap.snd ℝ V4 V4).hasFDerivAt.comp_hasDerivAt 0 (projectL hv),
   (ContinuousLinearMap.fst ℝ V4 V4).hasFDerivAt.comp_hasDerivAt 0 (projectR hv),
   (ContinuousLinearMap.snd ℝ V4 V4).hasFDerivAt.comp_hasDerivAt 0 (projectR hv)⟩

lemma turnU_good : TurnData turnU backU := by
  refine ⟨by intro z; simp [turnU, backU], by intro z; simp [turnU, backU], ?_, ?_, ?_⟩
  · intro v w
    simp [backU, add_comm]
  · intro v w
    simp [form, pairX, turnU, dot, neg_mul, mul_comm, Finset.sum_neg_distrib]
    ring
  · intro c v hv
    obtain ⟨a,b,d,e⟩ := blocks hv
    exact ⟨(d.prodMk b).prodMk (a.neg.prodMk e), (d.neg.prodMk b).prodMk (a.prodMk e)⟩

lemma turnY_good : TurnData turnY backY := by
  refine ⟨by intro z; simp [turnY, backY], by intro z; simp [turnY, backY], ?_, ?_, ?_⟩
  · intro v w
    simp [backY, add_comm]
  · intro v w
    simp [form, pairX, turnY, dot, neg_mul, mul_comm, Finset.sum_neg_distrib]
    ring
  · intro c v hv
    obtain ⟨a,b,d,e⟩ := blocks hv
    exact ⟨(a.prodMk e).prodMk (d.prodMk b.neg), (a.prodMk e.neg).prodMk (d.prodMk b)⟩

lemma layerFacts {R T : Phase → Phase} (ok : TurnData R T)
    {F : X → ℝ} (hf : ContDiff ℝ 2 F) :
    (∀ h, Symp (layer R T F h)) ∧
    (∀ h z, layer R T F (-h) (layer R T F h z) = z) ∧
    Consistent (fun z => F (R z).1) (layer R T F) := by
  obtain ⟨tr,rt,add,iso,path⟩ := ok
  have iso' (v w : Phase) : form (T v) (T w) = form v w := by
    rw [← iso (T v) (T w), rt, rt]
  have rs : Symp R := by
    intro c d v w _ hv hw
    exact ⟨_,_,(path c v hv).1,(path d w hw).1,iso v w⟩
  have ts : Symp T := by
    intro c d v w _ hv hw
    exact ⟨_,_,(path c v hv).2,(path d w hw).2,iso' v w⟩
  refine ⟨fun h => sympChain (S := fun z => kick F h (R z)) (T := T) (sympChain rs (shear hf h)) ts, ?_, ?_⟩
  · intro h z
    simp only [layer, rt, shearRev, tr]
  · have sc := shearCons hf
    refine ⟨fun z => by simp only [layer, sc.1, tr], ?_⟩
    intro z
    obtain ⟨b,hb,db⟩ := sc.2 (R z)
    refine ⟨T b, ?_, ?_⟩
    · intro c v e hv
      have h := (path _ _ (hb (fun s => R (c s)) (R v) (congrArg R e) (path c v hv).1)).2
      rw [add, tr] at h
      exact h
    · intro c v e hv
      rw [← iso (T b) v, rt]
      exact db (fun s => R (c s)) (R v) (congrArg R e) (path c v hv).1

lemma radEq (u : V4) : Real.sqrt (square (hopf u)) = square u := by
  have eq : square (hopf u) = (square u) ^ 2 := by
    simp [square, dot, Fin.sum_univ_three, Fin.sum_univ_four, hopf]
    ring
  rw [eq, Real.sqrt_sq]
  simp only [square, dot, Fin.sum_univ_four, ← pow_two]
  positivity

lemma kinetic (u : V4) (p : V3) : square (pull u p) = 4 * square u * square p := by
  simp [square, dot, Fin.sum_univ_three, Fin.sum_univ_four, pull]
  ring

lemma gaugeInit (u : V4) (p : V3) : dot (pull u p) (vertical u) = 0 := by
  simp [dot, Fin.sum_univ_four, pull, vertical]
  ring

lemma lift (x : V3) : ∃ u, hopf u = x := by
  let r := Real.sqrt (square x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have h : r ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    unfold r square dot
    simp only [Fin.sum_univ_three, ← pow_two]
    exact Real.sq_sqrt (by positivity)
  by_cases ha : 0 < r + x 0
  · let s := Real.sqrt ((r + x 0) / 2)
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have he : s ^ 2 = (r + x 0) / 2 := Real.sq_sqrt (by positivity)
    have hh : x 1 ^ 2 + x 2 ^ 2 = 4 * s ^ 2 * (s ^ 2 - x 0) := by
      rw [he]
      linarith
    refine ⟨![s, 0, x 1 / (2 * s), -(x 2 / (2 * s))], ?_⟩
    funext i
    fin_cases i
    · change s ^ 2 + (0 : ℝ) ^ 2 - (x 1 / (2*s)) ^ 2 - (-(x 2 / (2*s))) ^ 2 = x 0
      field_simp
      linarith only [hh]
    · change 2 * (s * (x 1 / (2*s)) + 0 * (-(x 2 / (2*s)))) = x 1
      field_simp
      ring
    · change 2 * (0 * (x 1 / (2*s)) - s * (-(x 2 / (2*s)))) = x 2
      field_simp
      ring
  · have hrx : r = -x 0 := by
      by_contra hn
      have lt : r < -x 0 := lt_of_le_of_ne (by linarith) hn
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have hy : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
    have hz : x 2 = 0 := by nlinarith [sq_nonneg (x 1)]
    refine ⟨![0, 0, Real.sqrt r, 0], ?_⟩
    funext i
    fin_cases i
    · change (0 : ℝ)^2 + 0^2 - Real.sqrt r ^ 2 - 0^2 = x 0
      rw [Real.sq_sqrt hr]
      linarith
    · exact (show (2 : ℝ) * (0 * Real.sqrt r + 0 * 0) = x 1 by simp [hy])
    · exact (show (2 : ℝ) * (0 * Real.sqrt r - 0 * 0) = x 2 by simp [hz])

lemma oneForm (p : V3) (c : ℝ → V4) (v : V4) (hc : HasDerivAt c v 0) :
    HasDerivAt (fun s => dot p (hopf (c s))) (dot (pull (c 0) p) v) 0 := by
  have a := hasDerivAt_pi.mp hc 0
  have b := hasDerivAt_pi.mp hc 1
  have d := hasDerivAt_pi.mp hc 2
  have e := hasDerivAt_pi.mp hc 3
  have h0 := ((((a.mul a).add (b.mul b)).sub (d.mul d)).sub (e.mul e)).const_mul (p 0)
  have h1 := (((a.mul d).add (b.mul e)).const_mul 2).const_mul (p 1)
  have h2 := (((b.mul d).sub (a.mul e)).const_mul 2).const_mul (p 2)
  have hh := (h0.add h1).add h2
  simp only [dot, Fin.sum_univ_three, Fin.sum_univ_four]
  unfold hopf pull
  simp only [pow_two]
  convert hh using 1 <;> first | rfl | (simp; ring)

lemma smoothHopf : ContDiff ℝ 2 hopf := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ 2 (fun u : V4 => u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2)
    fun_prop
  · change ContDiff ℝ 2 (fun u : V4 => 2 * (u 0 * u 2 + u 1 * u 3))
    fun_prop
  · change ContDiff ℝ 2 (fun u : V4 => 2 * (u 1 * u 2 - u 0 * u 3))
    fun_prop

lemma energyEq {μ : ℝ} (hm : 0 < μ) (M k : ℝ) (V : V3 × V4 → ℝ)
    (u : V4) (p : V3) (y P : V4) (hr : 0 < square u) :
    regular μ M k V ((u,y),(pull u p,P)) = square u * physical μ M k V (hopf u) p y P := by
  simp only [regular, physical, kinetic, radEq]
  field_simp
  ring

lemma smoothFree (μ : ℝ) : ContDiff ℝ 2 (free μ) := by
  unfold free square dot
  simp only [Fin.sum_univ_four]
  fun_prop

lemma smoothClock (M : ℝ) : ContDiff ℝ 2 (clockPart M) := by
  unfold clockPart square dot bulk
  simp only [Fin.sum_univ_four]
  fun_prop

lemma smoothTrap (k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (trapPart k V) := by
  have hh := smoothHopf
  unfold trapPart square dot
  simp only [Fin.sum_univ_four]
  fun_prop

lemma dynamics (μ M k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V) :
    ContDiff ℝ 2 (regular μ M k V) ∧
    (∀ h, Symp (step μ M k V h)) ∧
    (∀ h z, step μ M k V (-h) (step μ M k V h z) = z) ∧
    Consistent (regular μ M k V) (step μ M k V) := by
  obtain ⟨sa,ra,ca⟩ := layerFacts turnU_good (smoothFree μ)
  obtain ⟨sb,rb,cb⟩ := layerFacts turnY_good (smoothClock M)
  have ht := smoothTrap k hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := smoothHopf
    unfold regular square dot bulk
    simp only [Fin.sum_univ_four]
    fun_prop
  · intro h
    have hs := sympChain (sympChain (sympChain (sympChain (sa h) (sb h))
      (shear ht h)) (sb h)) (sa h)
    exact hs
  · intro h z
    simp only [step, ra, rb, shearRev]
  · have hc := consChain (consChain (consChain (consChain ca cb) (shearCons ht)) cb) ca
    have eq : regular μ M k V = fun z : Phase =>
        free μ (turnU z).1 + clockPart M (turnY z).1 + trapPart k V z.1 +
          clockPart M (turnY z).1 + free μ (turnU z).1 := by
      funext z
      simp only [regular, free, clockPart, trapPart, turnU, turnY]
      ring
    rw [eq]
    exact hc

def spin (u : V4) (s : ℝ) : V4 := u + s • vertical u

lemma spinR (u : V4) : HasDerivAt (fun s => square (spin u s)) 0 0 := by
  have eq : (fun s => square (spin u s)) = fun s => (1 + s * s) * square u := by
    funext s
    simp [square, dot, Fin.sum_univ_four, spin, vertical]
    ring
  rw [eq]
  have i := hasDerivAt_id' (0 : ℝ)
  simpa using ((i.mul i).const_add 1).mul_const (square u)

lemma spinX (u : V4) : HasDerivAt (fun s => hopf (spin u s)) 0 0 := by
  have eq : (fun s => hopf (spin u s)) = fun s => (1 + s * s) • hopf u := by
    funext s i
    fin_cases i <;> simp [hopf, spin, vertical] <;> ring
  rw [eq]
  have i := hasDerivAt_id' (0 : ℝ)
  simpa using ((i.mul i).const_add 1).smul_const (hopf u)

lemma keepKick {F : X → ℝ} (hf : ContDiff ℝ 2 F)
    (d : ∀ u y, HasDerivAt (fun s => F (spin u s, y)) 0 0)
    (h : ℝ) (z : Phase) : gauge (kick F h z) = gauge z := by
  let x := z.1
  let w : X := (vertical x.1, 0)
  have a : HasDerivAt (fun s => (spin x.1 s, x.2)) w 0 := by
    have ht := (hasDerivAt_id' (0 : ℝ)).smul_const (vertical x.1)
    simpa [spin, w] using (ht.const_add x.1).prodMk (hasDerivAt_const (0 : ℝ) x.2)
  have h0 : fderiv ℝ F x w = 0 := by
    have hd := ((hf.differentiable (by norm_num)) (spin x.1 0, x.2)).hasFDerivAt.comp_hasDerivAt 0 a
    have e := hd.unique (d x.1 x.2)
    simpa [spin] using e
  have he := pair_sub z.2 (coords (fderiv ℝ F x)) w h
  rw [coords_pair, h0, mul_zero, sub_zero] at he
  simpa [pairX, dot, w, x, gauge, kick] using he

lemma keepSpinU (z : Phase) : gauge (turnU z) = gauge z ∧ gauge (backU z) = gauge z := by
  constructor <;> simp [gauge, turnU, backU, vertical, dot, Fin.sum_univ_four] <;> ring

lemma keepGauge (μ M k : ℝ) {V : V3 × V4 → ℝ} (hV : ContDiff ℝ 2 V)
    (h : ℝ) (z : Phase) : gauge (step μ M k V h z) = gauge z := by
  have a (u y : V4) : HasDerivAt (fun s => free μ (spin u s, y)) 0 0 := by
    simpa [free] using (spinR u).div_const (16 * μ)
  have b (u y : V4) : HasDerivAt (fun s => clockPart M (spin u s, y)) 0 0 := by
    simpa [clockPart] using ((spinR u).mul_const (bulk M y)).div_const 2
  have t (u y : V4) : HasDerivAt (fun s => trapPart k V (spin u s, y)) 0 0 := by
    have dv := ((hV.differentiable (by norm_num)) (hopf (spin u 0),y)).hasFDerivAt.comp_hasDerivAt 0
      ((spinX u).prodMk (hasDerivAt_const (0 : ℝ) y))
    have dz : HasDerivAt (fun s => V (hopf (spin u s), y)) 0 0 := by
      rw [show ((0 : V3), (0 : V4)) = (0 : V3 × V4) from rfl, map_zero] at dv
      exact dv
    simpa [trapPart] using ((spinR u).mul dz).sub_const k
  have au (w : Phase) : gauge (layer turnU backU (free μ) h w) = gauge w := by
    unfold layer
    rw [(keepSpinU _).2, keepKick (smoothFree μ) a, (keepSpinU _).1]
  have by' (w : Phase) : gauge (layer turnY backY (clockPart M) h w) = gauge w :=
    keepKick (smoothClock M) b h (turnY w)
  simp only [step, au, by', keepKick (smoothTrap k hV) t]

lemma decode (u : V4) (p : V3) (hr : 0 < square u) : readP u (pull u p) = p := by
  funext i
  fin_cases i <;> simp [readP, pull] <;> field_simp <;>
    simp only [square, dot, Fin.sum_univ_four] <;> ring

lemma encode (u q : V4) (hr : 0 < square u) (hz : dot q (vertical u) = 0) :
    pull u (readP u q) = q := by
  have eq : pull u (readP u q) = q - (dot q (vertical u) / square u) • vertical u := by
    funext i
    fin_cases i <;> simp [readP, pull, vertical] <;> field_simp <;>
      simp [square, dot, Fin.sum_univ_four] <;> ring
  simpa [hz] using eq

lemma timeGrad (M : ℝ) (x : X) :
    (coords (fderiv ℝ (clockPart M) x)).2 3 = square x.1 / 2 := by
  let e : V4 := Pi.single 3 1
  let c : ℝ → X := fun t => (x.1, x.2 + t • e)
  have hc : HasDerivAt c (0,e) 0 := by
    have d := (hasDerivAt_id' (0 : ℝ)).smul_const e
    simpa [c] using (hasDerivAt_const (0 : ℝ) x.1).prodMk (d.const_add x.2)
  have he : (fun t => clockPart M (c t)) =
      fun t => clockPart M x + t * (square x.1 / 2) := by
    funext t
    simp [clockPart, c, bulk, e, Pi.single_apply, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
    ring
  have dh := (((smoothClock M).differentiable (by norm_num)) (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hx : HasDerivAt (fun t => clockPart M (c t)) (square x.1 / 2) 0 := by
    rw [he]
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (square x.1 / 2)).const_add (clockPart M x))
  have h := dh.unique hx
  rw [show c 0 = x by simp [c]] at h
  exact h

lemma stepTime (μ M k : ℝ) (V : V3 × V4 → ℝ) (h : ℝ) (z : Phase) :
    (step μ M k V h z).1.2 3 =
      z.1.2 3 + h * square (layer turnU backU (free μ) h z).1.1 := by
  have a (w : Phase) : (layer turnU backU (free μ) h w).1.2 = w.1.2 := rfl
  have b (w : Phase) : (layer turnY backY (clockPart M) h w).1.2 3 =
      w.1.2 3 + h * (square w.1.1 / 2) := by
    change -(-w.1.2 3 - h * (coords (fderiv ℝ (clockPart M) (turnY w).1)).2 3) = _
    rw [timeGrad]
    simp only [turnY]
    ring
  have f (w : Phase) : (layer turnY backY (clockPart M) h w).1.1 = w.1.1 := rfl
  have g (w : Phase) : (kick (trapPart k V) h w).1 = w.1 := rfl
  simp only [step, a, b, f, g]
  ring

end OMA.S_mo_442545
end

open OMA.S_mo_442545 in
theorem OMA.solution : type_of% @OMA.S_mo_442545.main := by
  refine ⟨lift, radEq, oneForm, gaugeInit, decode, encode, ?_⟩
  intro μ M k hm _ _ V hV
  obtain ⟨sm,sy,rev,c⟩ := dynamics μ M k hV
  exact ⟨energyEq hm M k V, sm, sy, rev, c, keepGauge μ M k hV, stepTime μ M k V⟩
