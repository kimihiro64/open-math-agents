import OMAStatements.S_mo_346557

/-!
# Exact errors on a common sampling grid

The two initial value variables have a polynomial invariant for the
discrete march. The terminal residual has slope one in the initial
velocity. For each tridiagonal solve, verify the proposed correction
by substitution and show any two discrete solutions differ by an
affine sequence vanishing at both endpoints.
-/

open Set
noncomputable section
namespace OMA.S_mo_346557

def velocity (c : Coeff) (x : ℝ) : ℝ :=
  6*c 0*x^5 + 5*c 1*x^4 + 4*c 2*x^3 + 3*c 3*x^2 + 2*c 4*x

lemma polyDeriv (c : Coeff) (x : ℝ) : HasDerivAt (poly c) (velocity c x) x := by
  have h := (((((hasDerivAt_pow 6 x).const_mul (c 0)).add
    ((hasDerivAt_pow 5 x).const_mul (c 1))).add ((hasDerivAt_pow 4 x).const_mul (c 2))).add
    ((hasDerivAt_pow 3 x).const_mul (c 3))).add ((hasDerivAt_pow 2 x).const_mul (c 4))
  unfold poly velocity
  convert h using 1 <;> first | rfl | (norm_num; ring)

lemma speedDeriv (c : Coeff) (x : ℝ) : HasDerivAt (velocity c) (force c x) x := by
  have h := (((((hasDerivAt_pow 5 x).const_mul (6*c 0)).add
    ((hasDerivAt_pow 4 x).const_mul (5*c 1))).add ((hasDerivAt_pow 3 x).const_mul (4*c 2))).add
    ((hasDerivAt_pow 2 x).const_mul (3*c 3))).add ((hasDerivAt_id' x).const_mul (2*c 4))
  unfold velocity force
  convert h using 1 <;> first | rfl | (norm_num; ring)

lemma exactSolution (c : Coeff) (a b : ℝ) : Boundary (force c) a b (exactY c a b) := by
  refine ⟨by simp [exactY,poly], by unfold exactY; ring,
    fun x => (b-a-poly c 1) + velocity c x, ?_⟩
  intro x _
  have h := (((hasDerivAt_id' x).const_mul (b-a-poly c 1)).const_add a).add (polyDeriv c x)
  rw [mul_one] at h
  exact ⟨h.hasDerivWithinAt, ((speedDeriv c x).const_add _).hasDerivWithinAt⟩

lemma zeroOnUnit {u : ℝ → ℝ}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u 0 (Icc 0 1) x) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 := by
  intro x hx
  refine (convex_Icc (𝕜 := ℝ) 0 1).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := u) (fun t ht => (h t ht).differentiableWithinAt) ?_ hx
    (left_mem_Icc.mpr zero_le_one)
  intro t ht
  rw [(h t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  ext
  simp

lemma uniqueSolution {f y z : ℝ → ℝ} {a b : ℝ} (hy : Boundary f a b y)
    (hz : Boundary f a b z) : EqOn y z (Icc 0 1) := by
  obtain ⟨y0,y1,u,hu⟩ := hy
  obtain ⟨z0,z1,v,hv⟩ := hz
  let s := u 0 - v 0
  have hs (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : u x - v x = s := by
    apply zeroOnUnit (u := u-v) _ x hx
    intro t ht
    simpa only [sub_self] using (hu t ht).2.sub (hv t ht).2
  have hl := zeroOnUnit (u := fun x => y x - z x - s*x) (by
    intro t ht
    have i := ((hasDerivAt_id' t).const_mul s).hasDerivWithinAt (s := Icc 0 1)
    have h := ((hu t ht).1.sub (hv t ht).1).sub i
    rw [hs t ht, mul_one, sub_self] at h
    exact h)
  have h1 := hl 1 (right_mem_Icc.mpr zero_le_one)
  intro x hx
  have h := hl x hx
  simp only [y0,z0,y1,z1,sub_self,mul_one,mul_zero,zero_sub,neg_eq_zero] at h1 h
  rw [h1, zero_mul] at h
  linarith

def march (c : Coeff) (h a s x : ℝ) : ℝ × ℝ :=
  (a + s*x + poly c x - 6*c 0*h^4*x^2 - 8/3*c 1*h^4*x,
   s + velocity c x + 4*c 0*h^4*x)

lemma advance (c : Coeff) (h a s x : ℝ) :
    rkStep (force c) h x (march c h a s x) = march c h a s (x+2*h) := by
  apply Prod.ext
  · simp only [rkStep, march, force, poly, velocity]
    ring
  · simp only [rkStep, march, force, velocity]
    ring

lemma rkIter (c : Coeff) (h a s : ℝ) (i : ℕ) :
    rkPath (force c) h a s i = march c h a s (2*i*h) := by
  induction i with
  | zero => simp [rkPath, march, velocity, poly]
  | succ i ih =>
    rw [rkPath, ih, advance]
    congr 1
    push_cast
    ring

lemma shootRoot (c : Coeff) (h a b : ℝ) (n : ℕ) (hh : 2*(n : ℝ)*h = 1) (s : ℝ) :
    (rkPath (force c) h a s n).1 = b ↔ s = startSlope (force c) h a b n := by
  simp only [startSlope, rkIter, hh, march]
  constructor <;> intro hs <;> linarith

lemma shootError (c : Coeff) (h a b : ℝ) (n : ℕ) (hh : 2*(n : ℝ)*h = 1) (i : ℕ) :
    shoot (force c) h a b n i - exactY c a b (2*i*h) =
      6*c 0*h^4*(2*i*h)*(1-2*i*h) := by
  simp only [shoot, startSlope, rkIter, march, hh, exactY]
  ring

def discreteY (c : Coeff) (r h a b x : ℝ) : ℝ :=
  exactY c a b x + correction c r h x

lemma localResidual (c : Coeff) (r h a b x : ℝ) :
    discreteY c r h a b (x+h) - 2*discreteY c r h a b x + discreteY c r h a b (x-h) =
      loadAt (force c) r h x := by
  unfold discreteY exactY poly correction loadAt force
  ring

lemma discreteExists (c : Coeff) (r h a b : ℝ) (n : ℕ) (hh : 2*(n : ℝ)*h = 1) :
    Solves (force c) r h a b n (fun i => discreteY c r h a b (i*h)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [discreteY, exactY, poly, correction]
  · push_cast
    rw [hh]
    unfold discreteY exactY correction
    ring
  · intro i _
    have eq := localResidual c r h a b ((i+1 : ℕ)*h)
    rw [show ((i+1 : ℕ) : ℝ)*h + h = ((i+2 : ℕ) : ℝ)*h by push_cast; ring,
        show ((i+1 : ℕ) : ℝ)*h - h = i*h by push_cast; ring] at eq
    exact eq

lemma discreteUnique {f : ℝ → ℝ} {r h a b : ℝ} {n : ℕ} (hn : 0 < n)
    {y z : ℕ → ℝ} (hy : Solves f r h a b n y) (hz : Solves f r h a b n z) :
    ∀ i ≤ 2*n, y i = z i := by
  let s := y 1 - z 1
  have diff (i : ℕ) (hi : i ≤ 2*n) : y i - z i = i*s := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => simp [hy.1,hz.1]
      | 1 => simp [s]
      | j+2 =>
        have e := (hy.2.2 j hi).trans (hz.2.2 j hi).symm
        have a0 := ih j (by omega) (by omega)
        have a1 := ih (j+1) (by omega) (by omega)
        push_cast at a1 ⊢
        linarith
  have endEq := diff (2*n) le_rfl
  rw [hy.2.1, hz.2.1, sub_self] at endEq
  have hs : s = 0 := (mul_eq_zero.mp endEq.symm).resolve_left (by positivity)
  intro i hi
  exact sub_eq_zero.mp (by simpa [hs] using diff i hi)

lemma discreteError (c : Coeff) (r h a b : ℝ) (n : ℕ)
    (hn : 0 < n) (hh : 2*(n : ℝ)*h = 1) {y : ℕ → ℝ}
    (hy : Solves (force c) r h a b n y) (i : ℕ) (hi : i ≤ 2*n) :
    y i - exactY c a b (i*h) = correction c r h (i*h) := by
  rw [discreteUnique hn hy (discreteExists c r h a b n hh) i hi]
  exact add_sub_cancel_left _ _

lemma boundFD {c : Coeff} (ha : 0 < c 0) (hb : 0 ≤ c 1) (hc : 0 ≤ c 2)
    {h x : ℝ} (hh : 0 < h) (hl : h ≤ 1/2) (hx : 0 < x) (hu : x < 1) :
    x*(1-x)*(2*c 0*h^2) ≤ correction c 0 h x := by
  unfold correction
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hx.le (sub_nonneg.mpr hu.le))
  have e : 2*c 0 + 3/2*c 0*h^2 ≤
      5/2*c 0*(1+x+x^2) + 5/3*c 1*(1+x) + c 2 := by
    have e1 : h^2 ≤ 1/4 := by nlinarith
    have e2 : 0 ≤ c 1*(1+x) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e1 ha.le, mul_pos ha hx, mul_nonneg ha.le (sq_nonneg x)]
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg h)]

lemma compareNodes {c : Coeff} (ha : 0 < c 0) (hb : 0 ≤ c 1) (hc : 0 ≤ c 2)
    (a b : ℝ) {n : ℕ} (hn : 0 < n) {h : ℝ} (hpos : 0 < h) (hh : 2*(n : ℝ)*h = 1)
    {v w : ℕ → ℝ} (hv : Solves (force c) 0 h a b n v) (hw : Solves (force c) 1 h a b n w)
    (i : ℕ) (hi : 0 < i) (hle : i < n) :
    let x := 2*(i : ℝ)*h
    let e := |shoot (force c) h a b n i - exactY c a b x|
    0 < e ∧ 4*(n : ℝ)^2*e ≤ 3*|v (2*i) - exactY c a b x| ∧
      4*|w (2*i) - exactY c a b x| = e := by
  let x := 2*(i : ℝ)*h
  have hx : 0 < x := by unfold x; positivity
  have hu : x < 1 := by
    calc
      x < 2*(n : ℝ)*h := mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hle) (by norm_num)) hpos
      _ = 1 := hh
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : h ≤ 1/2 := by nlinarith
  have hv' := discreteError c 0 h a b n hn hh hv (2*i) (by omega)
  have hw' := discreteError c 1 h a b n hn hh hw (2*i) (by omega)
  push_cast at hv' hw'
  have hr := shootError c h a b n hh i
  have he : 0 < 6*c 0*h^4*x*(1-x) :=
    mul_pos (by positivity) (sub_pos.mpr hu)
  have hn' : 0 < x*(1-x) := mul_pos hx (sub_pos.mpr hu)
  dsimp only
  rw [hr,hv',hw',abs_of_pos he]
  refine ⟨he, ?_, ?_⟩
  · calc
      _ = 3*(x*(1-x)*(2*c 0*h^2)) * (2*(n : ℝ)*h)^2 := by unfold x; ring
      _ = 3*(x*(1-x)*(2*c 0*h^2)) := by rw [hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((boundFD ha hb hc hpos hl hx hu).trans (le_abs_self _)) (by norm_num)
  · have es : correction c 1 h x = -(x*(1-x)*(3/2*c 0*h^4)) := by unfold correction; ring
    rw [es,abs_neg,abs_of_pos (mul_pos hn' (by positivity))]
    unfold x
    ring

lemma sameGrid (n : ℕ) (hn : 0 < n) (h x : ℝ) :
    (∃ i : ℕ, i < n ∧
      (x = 2*i*h ∨ x = 2*i*h + h ∨ x = 2*i*h + 2*h)) ↔
      ∃ j : ℕ, j ≤ 2*n ∧ x = j*h := by
  constructor
  · rintro ⟨i,hi,e|e|e⟩
    · exact ⟨2*i,by omega,by rw [e]; push_cast; ring⟩
    · exact ⟨2*i+1,by omega,by rw [e]; push_cast; ring⟩
    · exact ⟨2*i+2,by omega,by rw [e]; push_cast; ring⟩
  · rintro ⟨j,hj,rfl⟩
    by_cases last : j = 2*n
    · refine ⟨n-1,by omega,Or.inr (Or.inr ?_)⟩
      rw [show j = 2*(n-1)+2 by omega]
      push_cast
      ring
    · let i := j / 2
      refine ⟨i, by unfold i; omega, ?_⟩
      have e : j = 2*i ∨ j = 2*i+1 := by unfold i; omega
      rcases e with e|e
      · left
        rw [e]
        push_cast
        ring
      · right; left
        rw [e]
        push_cast
        ring

end OMA.S_mo_346557
end

open OMA.S_mo_346557 in
theorem OMA.solution : type_of% @OMA.S_mo_346557.main := by
  intro c a b ha hb hc
  have he := exactSolution c a b
  refine ⟨he, fun _ hy => uniqueSolution hy he, ?_⟩
  intro n hn h
  have hn0 : 0 < n := by omega
  have hp : 0 < h := by unfold h; positivity
  have hh : 2*(n : ℝ)*h = 1 := by unfold h; field_simp
  refine ⟨sameGrid n hn0 h, shootRoot c h a b n hh,
    fun i _ => shootError c h a b n hh i, ?_, ?_⟩
  · intro r
    exact ⟨⟨_,discreteExists c r h a b n hh⟩,
      fun _ hv => discreteError c r h a b n hn0 hh hv⟩
  · intro v w hv hw
    exact compareNodes ha hb hc a b hn0 hp hh hv hw
