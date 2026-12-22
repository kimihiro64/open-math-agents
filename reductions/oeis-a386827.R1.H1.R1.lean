import OMAReductions.R_oeis_a386827_R1

/-!
# Kernel-checked harmonic polynomial prime certificates

Credit: @kimihiro64. Parent criterion is @OriRune's reduction PR #166869.
Witness primes are from Zhi-Wei Sun's A386827 list (OEIS A386827).
Resultants are certified by Euclidean remainders and leading-coefficient
identities; bounded Frobenius tests use checked polynomial multiplication
and Bezout replay. The unbounded tail is split by discriminant square class.
-/

namespace OMA.R_oeis_a386827_R1_H1_R1

open Polynomial

namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Replay one explicit polynomial multiplication with its remainder. -/
theorem replayMul {f a b q r : R[X]} (h : a * b = f * q + r) :
    AdjoinRoot.mk f a * AdjoinRoot.mk f b = AdjoinRoot.mk f r := by
  rw [← map_mul, h, map_add, map_mul,
    (AdjoinRoot.mk_eq_zero).2 (dvd_refl f), zero_mul, zero_add]

/-- A remainder inverse in the quotient certifies polynomial coprimality. -/
theorem coprimeOfInverse {f a b : R[X]}
    (h : AdjoinRoot.mk f a * AdjoinRoot.mk f b = 1) : IsCoprime f a := by
  have hd : f ∣ a * b - 1 := by
    apply AdjoinRoot.mk_eq_mk.mp
    simpa only [map_mul, map_one] using h
  obtain ⟨q, hq⟩ := hd
  refine ⟨-q, b, ?_⟩
  linear_combination hq

/-- Convert a verified root congruence to the exact Rabin divisibility premise. -/
theorem dvdOfFrobenius {f : R[X]} {e : ℕ}
    (h : AdjoinRoot.mk f X ^ e = AdjoinRoot.mk f X) : f ∣ X ^ e - X := by
  exact AdjoinRoot.mk_eq_mk.mp (by simpa only [map_pow] using h)

end SchroderCert

open Polynomial

namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Constant-first coefficients, interpreted by Horner evaluation. -/
private noncomputable def coeffRow : List R → R[X]
  | [] => 0
  | a :: as => C a + X * coeffRow as

/-- A replay step adds the exposed exponents without constructing a giant monomial. -/
theorem replayExponent {f a b q r : R[X]} {i j : ℕ}
    (ha : AdjoinRoot.mk f a = AdjoinRoot.mk f X ^ i)
    (hb : AdjoinRoot.mk f b = AdjoinRoot.mk f X ^ j)
    (hm : a * b = f * q + r) :
    AdjoinRoot.mk f r = AdjoinRoot.mk f X ^ (i + j) := by
  rw [← replayMul hm, ha, hb, ← pow_add]

/-- The trace stores only an exponent label and the current bounded residue. -/
private abbrev Entry (R : Type*) := ℕ × List R

/-- Row semantics in the quotient; the exponents need not be small. -/
private def Valid (f : R[X]) (entry : Entry R) : Prop :=
  AdjoinRoot.mk f (coeffRow entry.2) = AdjoinRoot.mk f X ^ entry.1

/-- Adjoin a checked multiplication to the list of earlier exponent labels. -/
theorem appendEntry {f : R[X]} {entries : List (Entry R)}
    (he : ∀ e ∈ entries, Valid f e)
    (a b : Entry R) (ha : a ∈ entries) (hb : b ∈ entries)
    (q r : List R) (hr : coeffRow a.2 * coeffRow b.2 = f * coeffRow q + coeffRow r) :
    ∀ e ∈ (a.1 + b.1, r) :: entries, Valid f e := by
  intro e hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact replayExponent (he a ha) (he b hb) hr
  · exact he e hm

end SchroderCert

open Polynomial
namespace SchroderCert

variable {R : Type*} [CommRing R]

/-- Add finite coefficient rows, padding the shorter row with zeros. -/
private def addRows : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a + b) :: addRows as bs

theorem coeffRow_addRows (a b : List R) : coeffRow (addRows a b) = coeffRow a + coeffRow b := by
  induction a generalizing b with
  | nil => simp [addRows, coeffRow]
  | cons a as ih =>
      cases b with
      | nil => simp [addRows, coeffRow]
      | cons b bs => simp only [addRows, coeffRow, ih, map_add]; ring

theorem coeffRow_scale (c : R) (a : List R) : coeffRow (a.map (c * ·)) = C c * coeffRow a := by
  induction a with
  | nil => simp [coeffRow]
  | cons a as ih => simp only [List.map_cons, coeffRow, ih, map_mul]; ring

/-- Multiply coefficient rows by the same recurrence as Horner evaluation. -/
private def mulRows : List R → List R → List R
  | [], _ => []
  | a :: as, bs => addRows (bs.map (a * ·)) (0 :: mulRows as bs)

theorem coeffRow_mulRows (a b : List R) : coeffRow (mulRows a b) = coeffRow a * coeffRow b := by
  induction a with
  | nil => simp [mulRows, coeffRow]
  | cons a as ih =>
      simp only [mulRows, coeffRow_addRows, coeffRow_scale, coeffRow, ih, map_zero, zero_add]
      ring

/-- Pad coefficient rows to the same length without changing the polynomial. -/
theorem coeffRow_pad (a : List R) (k : ℕ) :
    coeffRow (a ++ List.replicate k 0) = coeffRow a := by
  have hz : coeffRow (List.replicate k (0 : R)) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, coeffRow, ih]
  induction a with
  | nil => simpa [coeffRow] using hz
  | cons a as ih => simp [coeffRow, ih]

/-- Kernel-friendly row equality supplies the exact polynomial multiplication certificate. -/
theorem verifyMul (a b f q r : List R) (u v : ℕ)
    (h : mulRows a b ++ List.replicate u 0 =
      addRows (mulRows f q) r ++ List.replicate v 0) :
    coeffRow a * coeffRow b = coeffRow f * coeffRow q + coeffRow r := by
  simpa only [coeffRow_pad, coeffRow_mulRows, coeffRow_addRows] using congrArg coeffRow h

end SchroderCert

namespace SchroderCert

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Indices refer to earlier entries, most recent first. -/
private structure Operation (R : Type*) where
  left : ℕ
  right : ℕ
  quotient : List R
  remainder : List R
  padLeft : ℕ
  padRight : ℕ

private def runStep (f : List R) (rows : List (Entry R)) (op : Operation R) : Option (List (Entry R)) := do
  let a ← rows[op.left]?
  let b ← rows[op.right]?
  if mulRows a.2 b.2 ++ List.replicate op.padLeft 0 =
      addRows (mulRows f op.quotient) op.remainder ++ List.replicate op.padRight 0 then
    some ((a.1 + b.1, op.remainder) :: rows)
  else none

theorem runStep_sound (f : List R) (rows out : List (Entry R)) (op : Operation R)
    (hrows : ∀ e ∈ rows, Valid (coeffRow f) e) (h : runStep f rows op = some out) :
    ∀ e ∈ out, Valid (coeffRow f) e := by
  cases ha : rows[op.left]? with
  | none => simp [runStep, ha] at h
  | some a =>
    cases hb : rows[op.right]? with
    | none => simp [runStep, ha, hb] at h
    | some b =>
      by_cases hc : mulRows a.2 b.2 ++ List.replicate op.padLeft 0 =
          addRows (mulRows f op.quotient) op.remainder ++ List.replicate op.padRight 0
      · have ho : (a.1 + b.1, op.remainder) :: rows = out := by
          simpa [runStep, ha, hb, hc] using h
        rw [← ho]
        exact appendEntry hrows a b (List.mem_of_getElem? ha) (List.mem_of_getElem? hb)
          op.quotient op.remainder (verifyMul _ _ _ _ _ _ _ hc)
      · simp [runStep, ha, hb, hc] at h

private def runTrace (f : List R) (rows : List (Entry R)) : List (Operation R) → Option (List (Entry R))
  | [] => some rows
  | op :: ops => (runStep f rows op).bind fun ys => runTrace f ys ops

theorem runTrace_sound (f : List R) (steps : List (Operation R)) (rows out : List (Entry R))
    (hrows : ∀ e ∈ rows, Valid (coeffRow f) e) (h : runTrace f rows steps = some out) :
    ∀ e ∈ out, Valid (coeffRow f) e := by
  induction steps generalizing rows with
  | nil =>
      have he : rows = out := by simpa [runTrace] using h
      simpa [he] using hrows
  | cons op ops ih =>
      cases hs : runStep f rows op with
      | none => simp [runTrace, hs] at h
      | some ys => exact ih ys (runStep_sound f rows ys op hrows hs) (by simpa [runTrace, hs] using h)

omit [DecidableEq R] in
theorem baseRows_valid (f : List R) :
    ∀ e ∈ ([(1, [0, 1]), (0, [1])] : List (Entry R)), Valid (coeffRow f) e := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> simp [Valid, coeffRow]

theorem selectTrace_sound (f : List R) (steps : List (Operation R)) (i : ℕ) (e : Entry R)
    (h : ((runTrace f [(1, [0, 1]), (0, [1])] steps).bind fun rows => rows[i]?) = some e) :
    Valid (coeffRow f) e := by
  cases ht : runTrace f [(1, [0, 1]), (0, [1])] steps with
  | none => simp [ht] at h
  | some rows =>
      have he : rows[i]? = some e := by simpa [ht] using h
      exact runTrace_sound f steps _ rows (baseRows_valid f) ht e (List.mem_of_getElem? he)

end SchroderCert

open Polynomial
namespace SchroderCert

variable {R : Type*} [CommRing R]

theorem coeffRow_add_eq (a b c : List R) (u v : ℕ)
    (h : addRows a b ++ List.replicate u 0 = c ++ List.replicate v 0) :
    coeffRow a + coeffRow b = coeffRow c := by
  simpa only [coeffRow_pad, coeffRow_addRows] using congrArg coeffRow h

theorem coprimeFromRows (f result diff q inverse : List R) (e : ℕ)
    (hresult : Valid (coeffRow f) (e, result))
    (hdiff : coeffRow diff + X = coeffRow result)
    (hinverse : coeffRow diff * coeffRow inverse = coeffRow f * coeffRow q + 1) :
    IsCoprime (coeffRow f) (X ^ e - X) := by
  have hp : coeffRow diff = coeffRow result - X := eq_sub_of_add_eq hdiff
  apply coprimeOfInverse (b := coeffRow inverse)
  have hmk : AdjoinRoot.mk (coeffRow f) (X ^ e - X) = AdjoinRoot.mk (coeffRow f) (coeffRow diff) := by
    rw [hp, map_sub, map_sub, map_pow]
    exact congrArg (fun x => x - AdjoinRoot.mk (coeffRow f) X) hresult.symm
  rw [hmk, replayMul hinverse, map_one]

end SchroderCert

open Polynomial
namespace SchroderCert

variable {F : Type*} [Field F]

/-- One Euclidean division step; degree padding records the leading coefficient cost. -/
theorem resultantStep {f g q r : F[X]}
    (h : f = r + g * q) (hq : q.natDegree + g.natDegree ≤ f.natDegree)
    (hr : r.natDegree ≤ f.natDegree) :
    f.resultant g = (-1) ^ (g.natDegree * (f.natDegree - r.natDegree)) *
      g.leadingCoeff ^ (f.natDegree - r.natDegree) * r.resultant g := by
  calc
    f.resultant g = (r + g * q).resultant g f.natDegree g.natDegree := by rw [← h]
    _ = r.resultant g f.natDegree g.natDegree :=
      Polynomial.resultant_add_mul_left r g q f.natDegree g.natDegree hq le_rfl
    _ = _ := by
      have hdeg : r.natDegree + (f.natDegree - r.natDegree) = f.natDegree := by omega
      simpa only [hdeg, coeff_natDegree] using
        Polynomial.resultant_add_left_deg r g r.natDegree g.natDegree
          (f.natDegree - r.natDegree) le_rfl

/-- A nonzero final coefficient identifies both degree and leading coefficient. -/
theorem rowInfo (xs : List F) (c : F) (h : xs.getLast? = some c) (hc : c ≠ 0) :
    (coeffRow xs).natDegree = xs.length - 1 ∧ (coeffRow xs).leadingCoeff = c := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    cases as with
    | nil =>
      simp at h
      subst c
      simp [coeffRow]
    | cons b bs =>
      obtain ⟨hd, hl⟩ := ih (by simpa using h)
      have hz : coeffRow (b :: bs) ≠ 0 := by
        intro he
        rw [he, leadingCoeff_zero] at hl
        exact hc hl.symm
      have hdeg : (X * coeffRow (b :: bs)).natDegree =
          1 + (coeffRow (b :: bs)).natDegree := by
        rw [natDegree_mul X_ne_zero hz, natDegree_X]
      have hlt : (C a).natDegree < (X * coeffRow (b :: bs)).natDegree := by
        simp [hdeg]
      constructor
      · rw [coeffRow, natDegree_add_eq_right_of_natDegree_lt hlt, hdeg, hd]
        simp; omega
      · rw [coeffRow, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
          leadingCoeff_mul, leadingCoeff_X, hl, one_mul]

end SchroderCert

open Polynomial Finset OMA.S_oeis_a386827
namespace SchroderCert

private def harmonicRow (p : ℕ) : ℕ → List (ZMod p)
  | 0 => []
  | n+1 => ((n+1 : ℕ) : ZMod p)⁻¹ :: harmonicRow p n

theorem coeffRow_harmonic (p n : ℕ) : coeffRow (harmonicRow p n) = P n p := by
  induction n with
  | zero => simp [harmonicRow, coeffRow, P]
  | succ n ih =>
    rw [harmonicRow, coeffRow, ih]
    unfold P
    have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [he, sum_insert (by simp)]
    simp only [Nat.sub_self, pow_zero, mul_one, mul_sum]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_Icc.mp hk).2
    rw [show n+1-k = (n-k)+1 by omega, pow_succ]
    ring

variable {R : Type*} [CommRing R]

private def derivativeRow : List R → List R
  | [] => []
  | _ :: as => addRows as (0 :: derivativeRow as)

theorem coeffRow_derivative (as : List R) :
    coeffRow (derivativeRow as) = (coeffRow as).derivative := by
  induction as with
  | nil => simp [derivativeRow, coeffRow]
  | cons a as ih =>
    simp [derivativeRow, coeffRow, coeffRow_addRows, ih, derivative_mul, add_comm]

end SchroderCert

open Polynomial
namespace SchroderCert

variable {F : Type*} [Field F] [DecidableEq F]

private def lcRow (a : List F) : F := a.getLast?.getD 0

private def dRow (a : List F) : ℕ := a.length - 1

private def goodRow (a : List F) : Prop := a.getLast? = some (lcRow a) ∧ lcRow a ≠ 0

private instance (a : List F) : Decidable (goodRow a) := by unfold goodRow; infer_instance

private structure ResDivision (F : Type*) where
  q : List F
  r : List F
  padA : ℕ
  padQR : ℕ

private def validDivision (a b : List F) (s : ResDivision F) : Prop :=
  goodRow a ∧ goodRow b ∧ goodRow s.q ∧ goodRow s.r ∧
  dRow s.q + dRow b ≤ dRow a ∧ dRow s.r ≤ dRow a ∧
  a ++ List.replicate s.padA 0 = addRows (mulRows b s.q) s.r ++ List.replicate s.padQR 0

private instance (a b : List F) (s : ResDivision F) : Decidable (validDivision a b s) := by
  unfold validDivision; infer_instance

private def resFactor (a b r : List F) : F :=
  (-1) ^ (dRow b * (dRow a - dRow r)) * lcRow b ^ (dRow a - dRow r) *
    (-1) ^ (dRow r * dRow b)

private def resTrace (a b : List F) : List (ResDivision F) → Option F
  | [] => match b with
    | [c] => if goodRow a then some (c ^ dRow a) else none
    | _ => none
  | s :: ss => if validDivision a b s then
      (resTrace b s.r ss).map (fun v => resFactor a b s.r * v)
    else none

omit [DecidableEq F] in
private theorem rowInfo_good {a : List F} (ha : goodRow a) :
    (coeffRow a).natDegree = dRow a ∧ (coeffRow a).leadingCoeff = lcRow a :=
  rowInfo a _ ha.1 ha.2

theorem resDivision_sound {a b : List F} {s : ResDivision F}
    (hs : validDivision a b s) :
    (coeffRow a).resultant (coeffRow b) =
      resFactor a b s.r * (coeffRow b).resultant (coeffRow s.r) := by
  obtain ⟨ha,hb,hq,hr,hle,hle',he⟩ := hs
  have hf : coeffRow a = coeffRow s.r + coeffRow b * coeffRow s.q := by
    have hh := congrArg coeffRow he
    simpa only [coeffRow_pad, coeffRow_addRows, coeffRow_mulRows, add_comm] using hh
  have A := rowInfo_good ha
  have B := rowInfo_good hb
  have Q := rowInfo_good hq
  have R := rowInfo_good hr
  rw [resultantStep hf (by simpa only [Q.1,B.1,A.1] using hle) (by simpa only [R.1,A.1] using hle'),
    Polynomial.resultant_comm (coeffRow s.r) (coeffRow b)]
  simp only [A.1,B.1,B.2,R.1,resFactor,mul_assoc]

theorem resTrace_sound (a b : List F) (ss : List (ResDivision F)) (v : F)
    (h : resTrace a b ss = some v) : (coeffRow a).resultant (coeffRow b) = v := by
  induction ss generalizing a b v with
  | nil =>
    cases b with
    | nil => simp [resTrace] at h
    | cons c cs =>
      cases cs with
      | cons x xs => simp [resTrace] at h
      | nil =>
        by_cases ha : goodRow a
        · have hv : c ^ dRow a = v := by simpa [resTrace,ha] using h
          rw [← hv, coeffRow, coeffRow, mul_zero, add_zero]
          have d := (rowInfo_good ha).1
          rw [Polynomial.natDegree_C, Polynomial.resultant_C_zero_right, d]
        · simp [resTrace, ha] at h
  | cons s ss ih =>
    by_cases hs : validDivision a b s
    · cases ht : resTrace b s.r ss with
      | none => simp [resTrace, hs, ht] at h
      | some w =>
        have hv : resFactor a b s.r * w = v := by simpa [resTrace, hs, ht] using h
        rw [resDivision_sound hs, ih b s.r w ht, hv]
    · simp [resTrace, hs] at h

end SchroderCert

open Polynomial OMA.S_oeis_a386827
namespace SchroderCert

private structure GCDWitness (p : ℕ) where
  index : ℕ
  result : List (ZMod p)
  difference : List (ZMod p)
  quotient : List (ZMod p)
  inverse : List (ZMod p)
  mulPadLeft : ℕ
  mulPadRight : ℕ
  addPadLeft : ℕ
  addPadRight : ℕ

private def select {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p))) (i : ℕ) :
    Option (Entry (ZMod p)) :=
  (runTrace f [(1, [0, 1]), (0, [1])] trace).bind fun rows => rows[i]?

private def checkGCD {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p)))
    (e : ℕ) (g : GCDWitness p) : Bool :=
  decide (select f trace g.index = some (e, g.result) ∧
    addRows g.difference [0, 1] ++ List.replicate g.addPadLeft 0 =
      g.result ++ List.replicate g.addPadRight 0 ∧
    mulRows g.difference g.inverse ++ List.replicate g.mulPadLeft 0 =
      addRows (mulRows f g.quotient) [1] ++ List.replicate g.mulPadRight 0)

theorem checkGCD_sound {p : ℕ} (f : List (ZMod p)) (trace : List (Operation (ZMod p)))
    (e : ℕ) (g : GCDWitness p) (h : checkGCD f trace e g = true) :
    IsCoprime (coeffRow f) (X ^ e - X) := by
  unfold checkGCD at h
  have hh := of_decide_eq_true h
  obtain ⟨hselect, hadd, hmul⟩ := hh
  apply coprimeFromRows f g.result g.difference g.quotient g.inverse e
  · exact selectTrace_sound f trace g.index (e, g.result) hselect
  · simpa [coeffRow] using coeffRow_add_eq _ _ _ _ _ hadd
  · simpa [coeffRow] using verifyMul _ _ _ _ _ _ _ hmul

private def criterion (n p : ℕ) : Prop :=
  let f := P n p
  let m := n-1
  let D := (-1 : ZMod p)^(m*(m-1)/2) * f.resultant f.derivative
  D ≠ 0 ∧ (IsSquare D ↔ Odd m) ∧
    ∀ d : ℕ, 0 < d → 3*d ≤ m → IsCoprime f (X^(p^d)-X)

theorem criterionFromTrace {p n : ℕ} [Fact p.Prime]
    (f df : List (ZMod p)) (pad : ℕ) (rs : List (ResDivision (ZMod p)))
    (v : ZMod p) (trace : List (Operation (ZMod p)))
    (hf : f = harmonicRow p n) (hd : derivativeRow f = df ++ List.replicate pad 0)
    (hres : resTrace f df rs = some v)
    (hnz : (-1 : ZMod p)^((n-1)*(n-1-1)/2)*v ≠ 0)
    (hpar : IsSquare ((-1 : ZMod p)^((n-1)*(n-1-1)/2)*v) ↔ Odd (n-1))
    (hsmall : ∀ d : ℕ, 0 < d → 3*d ≤ n-1 →
      ∃ g : GCDWitness p, checkGCD f trace (p^d) g = true) : criterion n p := by
  have he : coeffRow f = P n p := hf ▸ coeffRow_harmonic p n
  have hder : coeffRow df = (P n p).derivative := by
    have hh := congrArg coeffRow hd
    rw [coeffRow_derivative, he, coeffRow_pad] at hh
    exact hh.symm
  have hresult := resTrace_sound f df rs v hres
  rw [he,hder] at hresult
  unfold criterion
  dsimp only
  rw [hresult]
  refine ⟨hnz,hpar,?_⟩
  intro d hpos hle
  obtain ⟨g,hg⟩ := hsmall d hpos hle
  rw [← he]
  exact checkGCD_sound f trace _ g hg

end SchroderCert

open SchroderCert Polynomial

private def f2 : List (ZMod 3) := [2, 1]
private def df2 : List (ZMod 3) := [1]
private def t2 : List (Operation (ZMod 3)) := [
]
private def rs2 : List (ResDivision (ZMod 3)) := [
]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good2 : criterion 2 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply criterionFromTrace f2 df2 1 rs2 (1 : ZMod 3) t2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 3)^((2-1)*(2-1-1)/2)*(1 : ZMod 3) = (1 : ZMod 3) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(1 : ZMod 3), by decide +kernel⟩
  · intro d hpos hle
    omega

private def f3 : List (ZMod 7) := [5, 4, 1]
private def df3 : List (ZMod 7) := [4, 2]
private def t3 : List (Operation (ZMod 7)) := [
]
private def rs3 : List (ResDivision (ZMod 7)) := [
  ⟨[1, 4], [1], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good3 : criterion 3 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply criterionFromTrace f3 df3 1 rs3 (4 : ZMod 7) t3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 7)^((3-1)*(3-1-1)/2)*(4 : ZMod 7) = (3 : ZMod 7) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (3 : ZMod 7) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    omega

private def f4 : List (ZMod 13) := [10, 9, 7, 1]
private def df4 : List (ZMod 13) := [9, 1, 3]
private def t4 : List (Operation (ZMod 13)) := [
  ⟨1, 0, [], [0, 1], 2, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 1, 0⟩,
  ⟨0, 0, [6, 1], [5, 1, 1], 0, 0⟩,
  ⟨2, 0, [1], [3, 9, 7], 0, 0⟩,
  ⟨1, 1, [8, 1], [10, 6, 11], 0, 0⟩,
  ⟨1, 0, [5, 12], [6, 8, 1], 0, 0⟩]
private def rs4 : List (ResDivision (ZMod 13)) := [
  ⟨[8, 9], [3, 11], 0, 0⟩,
  ⟨[7, 5], [1], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good4 : criterion 4 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply criterionFromTrace f4 df4 1 rs4 (10 : ZMod 13) t4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 13)^((4-1)*(4-1-1)/2)*(10 : ZMod 13) = (3 : ZMod 13) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(4 : ZMod 13), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 1 := by omega
    interval_cases d
    · exact ⟨⟨0, [6, 8, 1], [6, 7, 1], [7, 9], [1, 7, 9], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f5 : List (ZMod 7) := [3, 2, 5, 4, 1]
private def df5 : List (ZMod 7) := [2, 3, 5, 4]
private def t5 : List (Operation (ZMod 7)) := [
  ⟨1, 0, [], [0, 1], 3, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 2, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 1, 0⟩,
  ⟨1, 1, [1], [4, 5, 2, 3], 0, 0⟩,
  ⟨1, 0, [2, 4, 3], [1, 5, 1, 5], 0, 0⟩]
private def rs5 : List (ResDivision (ZMod 7)) := [
  ⟨[2, 2], [6, 6, 3], 0, 0⟩,
  ⟨[6, 6], [1, 1], 0, 0⟩,
  ⟨[3, 3], [3], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good5 : criterion 5 7 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply criterionFromTrace f5 df5 1 rs5 (5 : ZMod 7) t5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 7)^((5-1)*(5-1-1)/2)*(5 : ZMod 7) = (5 : ZMod 7) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (5 : ZMod 7) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 1 := by omega
    interval_cases d
    · exact ⟨⟨0, [1, 5, 1, 5], [1, 4, 1, 5], [5, 6, 3], [2, 6, 6, 2], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f6 : List (ZMod 11) := [2, 9, 3, 4, 6, 1]
private def df6 : List (ZMod 11) := [9, 6, 1, 2, 5]
private def t6 : List (Operation (ZMod 11)) := [
  ⟨1, 0, [], [0, 1], 4, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 3, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 2, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 1, 0⟩,
  ⟨0, 0, [5, 10, 5, 1], [1, 1, 6, 2, 5], 0, 0⟩,
  ⟨2, 0, [0, 5, 5], [0, 1, 0, 7, 10], 0, 0⟩]
private def rs6 : List (ResDivision (ZMod 11)) := [
  ⟨[2, 9], [6, 4, 2, 2], 0, 0⟩,
  ⟨[4, 8], [7, 8, 5], 0, 0⟩,
  ⟨[9, 7], [9, 4], 0, 0⟩,
  ⟨[4, 4], [4], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good6 : criterion 6 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply criterionFromTrace f6 df6 1 rs6 (5 : ZMod 11) t6
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 11)^((6-1)*(6-1-1)/2)*(5 : ZMod 11) = (5 : ZMod 11) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(4 : ZMod 11), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 1 := by omega
    interval_cases d
    · exact ⟨⟨0, [0, 1, 0, 7, 10], [0, 0, 0, 7, 10], [5, 5, 3, 10], [7, 5, 7, 10, 1], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f7 : List (ZMod 83) := [12, 14, 50, 21, 28, 42, 1]
private def df7 : List (ZMod 83) := [14, 17, 63, 29, 44, 6]
private def t7 : List (Operation (ZMod 83)) := [
  ⟨1, 0, [], [0, 1], 5, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 4, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 3, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 2, 0⟩,
  ⟨0, 0, [76, 41, 1], [1, 21, 13, 75, 32, 38], 0, 0⟩,
  ⟨0, 0, [57, 19, 48, 50, 33], [64, 12, 12, 16, 50, 43], 0, 0⟩,
  ⟨3, 0, [22, 70, 43], [68, 14, 60, 65, 9, 43], 0, 0⟩,
  ⟨1, 1, [42, 20, 71, 14, 23], [23, 44, 25, 39, 65, 10], 0, 0⟩,
  ⟨0, 0, [22, 50, 3, 5, 17], [16, 37, 5, 17, 60, 26], 0, 0⟩,
  ⟨2, 0, [33, 34, 36, 14, 39], [28, 44, 7, 10, 77, 53], 0, 0⟩,
  ⟨11, 0, [], [28, 44, 7, 10, 77, 53], 1, 0⟩,
  ⟨1, 1, [82, 48, 11, 76, 70], [49, 76, 80, 55, 64, 2], 0, 0⟩,
  ⟨1, 0, [22, 49, 36, 7, 23], [29, 68, 57, 9, 8, 67], 0, 0⟩,
  ⟨1, 1, [81, 76, 10, 5, 4], [18, 7, 82, 63, 33, 62], 0, 0⟩,
  ⟨0, 0, [1, 23, 33, 12, 26], [63, 45, 75, 62, 11, 59], 0, 0⟩,
  ⟨0, 0, [75, 0, 17, 14, 78], [81, 55, 51, 48, 43, 58], 0, 0⟩,
  ⟨3, 0, [21, 60, 66, 74, 68], [22, 30, 16, 68, 67, 5], 0, 0⟩,
  ⟨1, 1, [82, 25, 50, 69, 44], [16, 75, 12, 5, 64, 51], 0, 0⟩,
  ⟨0, 0, [33, 81, 67, 40, 28], [26, 53, 14, 32, 55, 81], 0, 0⟩,
  ⟨2, 0, [8, 3, 15, 63, 73], [61, 55, 32, 49, 48, 18], 0, 0⟩]
private def rs7 : List (ResDivision (ZMod 83)) := [
  ⟨[15, 14], [51, 61, 29, 32, 41], 0, 0⟩,
  ⟨[57, 71], [12, 57, 55, 47], 0, 0⟩,
  ⟨[52, 15], [8, 71, 49], 0, 0⟩,
  ⟨[24, 45], [69, 68], 0, 0⟩,
  ⟨[40, 41], [70], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good7 : criterion 7 83 := by
  let : Fact (Nat.Prime 83) := ⟨by decide⟩
  apply criterionFromTrace f7 df7 1 rs7 (51 : ZMod 83) t7
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 83)^((7-1)*(7-1-1)/2)*(51 : ZMod 83) = (32 : ZMod 83) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (32 : ZMod 83) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 2 := by omega
    interval_cases d
    · exact ⟨⟨10, [28, 44, 7, 10, 77, 53], [28, 43, 7, 10, 77, 53], [79, 63, 80, 66, 11], [25, 37, 43, 58, 45, 19], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [61, 55, 32, 49, 48, 18], [61, 54, 32, 49, 48, 18], [19, 57, 1, 58, 31], [16, 64, 40, 13, 31, 34], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f8 : List (ZMod 11) := [7, 8, 2, 9, 3, 4, 6, 1]
private def df8 : List (ZMod 11) := [8, 4, 5, 1, 9, 3, 7]
private def t8 : List (Operation (ZMod 11)) := [
  ⟨1, 0, [], [0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 5, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 4, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 3, 0⟩,
  ⟨0, 0, [5, 1], [9, 8, 4, 8, 9, 10, 10], 0, 0⟩,
  ⟨2, 0, [5, 5, 10], [9, 2, 1, 6, 5, 0, 5], 0, 0⟩,
  ⟨7, 0, [], [9, 2, 1, 6, 5, 0, 5], 1, 0⟩,
  ⟨1, 1, [9, 3, 6, 3, 4, 3], [7, 9, 4, 0, 8, 6, 4], 0, 0⟩,
  ⟨1, 0, [3, 10, 6, 3, 9, 9], [9, 1, 10, 9, 0, 1, 6], 0, 0⟩,
  ⟨1, 1, [4, 4, 1, 5, 7, 5], [10, 0, 2, 7, 0, 2, 9], 0, 0⟩,
  ⟨0, 0, [4, 10, 9, 4, 1, 4], [6, 8, 10, 6, 10, 7, 2], 0, 0⟩,
  ⟨2, 0, [9, 0, 8, 0, 5, 1], [2, 6, 7, 9, 3, 8, 6], 0, 0⟩]
private def rs8 : List (ResDivision (ZMod 11)) := [
  ⟨[10, 8], [4, 3, 8, 3, 4, 1], 0, 0⟩,
  ⟨[8, 7], [9, 7, 8, 9], 0, 0⟩,
  ⟨[0, 7, 5], [4, 6, 2], 0, 0⟩,
  ⟨[7, 10], [3, 2], 0, 0⟩,
  ⟨[7, 1], [5], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good8 : criterion 8 11 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply criterionFromTrace f8 df8 1 rs8 (10 : ZMod 11) t8
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 11)^((8-1)*(8-1-1)/2)*(10 : ZMod 11) = (1 : ZMod 11) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(1 : ZMod 11), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 2 := by omega
    interval_cases d
    · exact ⟨⟨6, [9, 2, 1, 6, 5, 0, 5], [9, 1, 1, 6, 5, 0, 5], [6, 2, 5, 4, 5, 4], [6, 5, 7, 5, 7, 8, 3], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [2, 6, 7, 9, 3, 8, 6], [2, 5, 7, 9, 3, 8, 6], [8, 7, 8, 10, 4, 9], [1, 10, 8, 1, 1, 4, 7], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f9 : List (ZMod 43) := [24, 27, 37, 36, 26, 11, 29, 22, 1]
private def df9 : List (ZMod 43) := [27, 31, 22, 18, 12, 2, 25, 8]
private def t9 : List (Operation (ZMod 43)) := [
  ⟨1, 0, [], [0, 1], 7, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 6, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 5, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 4, 0⟩,
  ⟨0, 0, [1], [19, 16, 6, 7, 17, 32, 14, 21], 0, 0⟩,
  ⟨2, 0, [34, 25, 21], [1, 30, 14, 12, 35, 32, 6, 33], 0, 0⟩,
  ⟨1, 1, [26, 28, 31, 4, 16, 2, 11], [38, 8, 0, 4, 34, 32, 5, 38], 0, 0⟩,
  ⟨0, 0, [21, 12, 7, 7, 11, 2, 25], [37, 11, 42, 37, 12, 29, 5, 37], 0, 0⟩,
  ⟨2, 0, [1, 27, 11, 34, 16, 13, 17], [13, 16, 32, 5, 0, 41, 0, 4], 0, 0⟩,
  ⟨10, 0, [], [13, 16, 32, 5, 0, 41, 0, 4], 1, 0⟩,
  ⟨1, 1, [26, 38, 0, 36, 40, 35, 16], [18, 6, 3, 12, 3, 42, 16, 4], 0, 0⟩,
  ⟨1, 0, [26, 11, 33, 23, 12, 13, 16], [40, 2, 36, 22, 36, 32, 36, 41], 0, 0⟩,
  ⟨1, 1, [2, 16, 11, 0, 25, 34, 16], [18, 36, 19, 23, 2, 26, 0, 21], 0, 0⟩,
  ⟨0, 0, [7, 42, 23, 41, 34, 16, 11], [27, 13, 35, 32, 29, 19, 20, 42], 0, 0⟩,
  ⟨2, 0, [40, 31, 9, 19, 7, 9, 2], [34, 40, 37, 29, 13, 18, 29, 8], 0, 0⟩,
  ⟨1, 1, [22, 11, 14, 28, 20, 24, 1], [29, 16, 10, 2, 41, 19, 10, 31], 0, 0⟩,
  ⟨0, 0, [10, 39, 6, 18, 10, 32, 15], [42, 23, 0, 17, 16, 12, 13, 32], 0, 0⟩,
  ⟨2, 0, [4, 40, 32, 39, 10, 1, 41], [42, 18, 5, 40, 7, 6, 25, 9], 0, 0⟩]
private def rs9 : List (ResDivision (ZMod 43)) := [
  ⟨[42, 27], [8, 17, 39, 19, 25, 33], 0, 0⟩,
  ⟨[21, 17, 25], [31, 11, 4, 36, 38], 0, 0⟩,
  ⟨[18, 2], [9, 15, 31, 8], 0, 0⟩,
  ⟨[17, 37], [7, 25, 40], 0, 0⟩,
  ⟨[20, 26], [41, 21], 0, 0⟩,
  ⟨[12, 6], [31], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good9 : criterion 9 43 := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  apply criterionFromTrace f9 df9 1 rs9 (28 : ZMod 43) t9
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 43)^((9-1)*(9-1-1)/2)*(28 : ZMod 43) = (28 : ZMod 43) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (28 : ZMod 43) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 2 := by omega
    interval_cases d
    · exact ⟨⟨9, [13, 16, 32, 5, 0, 41, 0, 4], [13, 15, 32, 5, 0, 41, 0, 4], [32, 28, 9, 12, 10, 28, 22], [36, 27, 13, 8, 20, 7, 42, 27], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [42, 18, 5, 40, 7, 6, 25, 9], [42, 17, 5, 40, 7, 6, 25, 9], [26, 22, 6, 4, 7, 31, 33], [20, 13, 40, 10, 10, 5, 15, 18], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f10 : List (ZMod 103) := [31, 23, 13, 59, 86, 62, 26, 69, 52, 1]
private def df10 : List (ZMod 103) := [23, 26, 74, 35, 1, 53, 71, 4, 9]
private def t10 : List (Operation (ZMod 103)) := [
  ⟨1, 0, [], [0, 1], 8, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 7, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 5, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 0, 0, 0, 0, 1], 2, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 0⟩,
  ⟨0, 0, [37, 63, 65, 19, 30, 60, 51, 1], [89, 80, 72, 64, 56, 76, 5, 90, 20], 0, 0⟩,
  ⟨0, 0, [39, 79, 33, 99, 57, 12, 1, 91], [17, 79, 7, 100, 29, 65, 95, 80, 83], 0, 0⟩,
  ⟨3, 0, [19, 0, 43, 46, 91, 90, 83], [29, 78, 68, 69, 5, 74, 40, 13, 64], 0, 0⟩,
  ⟨1, 1, [56, 66, 18, 49, 14, 81, 102, 91], [98, 73, 70, 59, 47, 74, 60, 98, 62], 0, 0⟩,
  ⟨1, 0, [39, 97, 102, 40, 13, 85, 47, 54], [88, 89, 42, 7, 97, 82, 32, 94, 81], 0, 0⟩,
  ⟨12, 0, [], [88, 89, 42, 7, 97, 82, 32, 94, 81], 1, 0⟩,
  ⟨1, 1, [94, 91, 64, 10, 100, 14, 51, 72], [92, 72, 23, 94, 98, 44, 21, 6, 85], 0, 0⟩,
  ⟨1, 0, [37, 22, 85, 61, 43, 96, 38, 87], [48, 13, 22, 50, 8, 71, 8, 19, 101], 0, 0⟩,
  ⟨1, 1, [91, 85, 43, 6, 11, 82, 34, 15], [81, 74, 1, 84, 90, 33, 18, 55, 2], 0, 0⟩,
  ⟨1, 0, [13, 61, 85, 2, 77, 100, 33, 99], [86, 46, 27, 69, 85, 78, 86, 73, 88], 0, 0⟩,
  ⟨1, 1, [88, 5, 42, 54, 30, 34, 12, 4], [22, 24, 90, 91, 55, 93, 79, 89, 18], 0, 0⟩,
  ⟨0, 0, [84, 11, 44, 89, 5, 72, 55, 15], [43, 19, 76, 72, 18, 43, 82, 98, 78], 0, 0⟩,
  ⟨0, 0, [26, 29, 13, 11, 12, 31, 92, 7], [13, 34, 30, 40, 66, 9, 95, 53, 15], 0, 0⟩,
  ⟨3, 0, [78, 19, 70, 83, 75, 75, 52, 84], [39, 6, 50, 75, 40, 79, 84, 80, 51], 0, 0⟩,
  ⟨1, 1, [1, 33, 48, 3, 17, 30, 87, 19], [35, 44, 88, 56, 23, 30, 99, 55, 27], 0, 0⟩,
  ⟨1, 0, [88, 99, 18, 52, 24, 30, 2, 38], [79, 26, 25, 62, 3, 0, 71, 62, 96], 0, 0⟩,
  ⟨23, 0, [], [79, 26, 25, 62, 3, 0, 71, 62, 96], 1, 0⟩,
  ⟨1, 1, [73, 3, 89, 22, 29, 44, 86, 49], [64, 70, 25, 4, 44, 71, 18, 87, 34], 0, 0⟩,
  ⟨1, 0, [63, 75, 22, 83, 59, 17, 73, 71], [13, 21, 6, 46, 20, 73, 50, 61, 84], 0, 0⟩,
  ⟨1, 1, [61, 79, 51, 101, 1, 5, 85, 23], [42, 61, 98, 26, 73, 63, 18, 54, 62], 0, 0⟩,
  ⟨1, 0, [75, 68, 89, 67, 15, 17, 49, 58], [75, 5, 84, 102, 35, 93, 66, 71, 99], 0, 0⟩,
  ⟨1, 1, [78, 62, 88, 97, 95, 72, 36, 33], [67, 69, 90, 96, 59, 7, 85, 78, 34], 0, 0⟩,
  ⟨0, 0, [22, 0, 98, 19, 18, 86, 91, 23], [99, 88, 4, 28, 64, 25, 43, 59, 96], 0, 0⟩,
  ⟨0, 0, [81, 15, 91, 52, 51, 52, 25, 49], [80, 58, 94, 41, 37, 60, 15, 29, 39], 0, 0⟩,
  ⟨3, 0, [67, 23, 13, 92, 11, 15, 53, 50], [9, 24, 0, 7, 62, 40, 19, 13, 65], 0, 0⟩,
  ⟨1, 1, [99, 0, 74, 94, 31, 58, 8, 79], [35, 102, 94, 3, 12, 50, 86, 95, 70], 0, 0⟩,
  ⟨1, 0, [6, 63, 12, 12, 47, 79, 72, 18], [26, 79, 56, 89, 32, 69, 46, 15, 26], 0, 0⟩]
private def rs10 : List (ResDivision (ZMod 103)) := [
  ⟨[7, 23], [76, 33, 30, 69, 98, 80, 61, 56], 0, 0⟩,
  ⟨[31, 2], [36, 87, 5, 102, 18, 55, 80], 0, 0⟩,
  ⟨[55, 11], [53, 2, 34, 69, 46, 50], 0, 0⟩,
  ⟨[33, 84], [38, 101, 54, 16, 17], 0, 0⟩,
  ⟨[73, 9], [60, 12, 24, 63], 0, 0⟩,
  ⟨[39, 100], [67, 19, 81], 0, 0⟩,
  ⟨[49, 58], [73, 36], 0, 0⟩,
  ⟨[21, 28], [79], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good10 : criterion 10 103 := by
  let : Fact (Nat.Prime 103) := ⟨by decide⟩
  apply criterionFromTrace f10 df10 1 rs10 (7 : ZMod 103) t10
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 103)^((10-1)*(10-1-1)/2)*(7 : ZMod 103) = (7 : ZMod 103) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(25 : ZMod 103), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 3 := by omega
    interval_cases d
    · exact ⟨⟨22, [88, 89, 42, 7, 97, 82, 32, 94, 81], [88, 88, 42, 7, 97, 82, 32, 94, 81], [20, 68, 20, 73, 45, 1, 53, 21], [41, 35, 13, 94, 4, 92, 42, 29, 88], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨11, [79, 26, 25, 62, 3, 0, 71, 62, 96], [79, 25, 25, 62, 3, 0, 71, 62, 96], [77, 70, 21, 47, 30, 85, 18, 62], [55, 39, 65, 84, 63, 94, 14, 68, 50], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [26, 79, 56, 89, 32, 69, 46, 15, 26], [26, 78, 56, 89, 32, 69, 46, 15, 26], [4, 53, 41, 98, 85, 55, 0, 2], [88, 84, 92, 1, 58, 16, 50, 39, 8], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f11 : List (ZMod 41) := [15, 37, 32, 36, 6, 7, 33, 31, 14, 21, 1]
private def df11 : List (ZMod 41) := [37, 23, 26, 24, 35, 34, 12, 30, 25, 10]
private def t11 : List (Operation (ZMod 41)) := [
  ⟨1, 0, [], [0, 1], 9, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 8, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 6, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 2, 0⟩,
  ⟨3, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 0⟩,
  ⟨1, 1, [16, 11, 17, 29, 17, 20, 1], [6, 22, 15, 17, 14, 18, 25, 19, 31, 6], 0, 0⟩,
  ⟨0, 0, [9, 21, 1, 32, 37, 31, 16, 26, 36], [24, 26, 35, 7, 36, 22, 6, 40, 20, 40], 0, 0⟩,
  ⟨2, 0, [27, 26, 27, 17, 32, 10, 13, 0, 40], [5, 5, 24, 17, 4, 3, 8, 38, 10, 14], 0, 0⟩,
  ⟨9, 0, [], [5, 5, 24, 17, 4, 3, 8, 38, 10, 14], 1, 0⟩,
  ⟨1, 1, [3, 22, 13, 18, 5, 22, 10, 18, 32], [21, 19, 21, 36, 8, 35, 5, 2, 39, 17], 0, 0⟩,
  ⟨0, 0, [15, 34, 0, 34, 10, 12, 17, 13, 2], [11, 20, 38, 8, 38, 27, 32, 27, 24, 2], 0, 0⟩,
  ⟨0, 0, [10, 29, 6, 6, 28, 1, 7, 12, 4], [12, 4, 40, 14, 6, 35, 2, 29, 15, 26], 0, 0⟩,
  ⟨3, 0, [28, 29, 5, 30, 14, 10, 35, 1, 36], [9, 3, 22, 8, 1, 38, 2, 6, 10, 21], 0, 0⟩,
  ⟨1, 1, [3, 23, 21, 32, 2, 28, 2, 32, 20], [17, 9, 1, 31, 26, 26, 17, 24, 29, 4], 0, 0⟩,
  ⟨0, 0, [27, 32, 38, 36, 24, 28, 0, 19, 16], [7, 16, 39, 0, 9, 34, 35, 6, 40, 40], 0, 0⟩,
  ⟨2, 0, [9, 34, 33, 3, 30, 6, 35, 0, 20], [10, 19, 29, 20, 24, 21, 40, 40, 27, 31], 0, 0⟩,
  ⟨17, 0, [], [10, 19, 29, 20, 24, 21, 40, 40, 27, 31], 1, 0⟩,
  ⟨1, 1, [15, 11, 16, 36, 39, 15, 13, 25, 18], [39, 29, 19, 11, 27, 32, 2, 28, 30, 33], 0, 0⟩,
  ⟨0, 0, [18, 20, 13, 17, 37, 38, 17, 21, 23], [21, 25, 33, 18, 21, 12, 38, 27, 18, 36], 0, 0⟩,
  ⟨0, 0, [10, 30, 27, 24, 18, 34, 36, 33, 25], [4, 25, 12, 14, 37, 27, 7, 1, 16, 36], 0, 0⟩,
  ⟨3, 0, [38, 11, 8, 22, 34, 1, 10, 8, 9], [3, 26, 34, 16, 32, 34, 37, 21, 16, 35], 0, 0⟩,
  ⟨1, 1, [23, 33, 3, 2, 23, 17, 13, 12, 25], [40, 2, 31, 40, 37, 27, 14, 19, 12, 39], 0, 0⟩,
  ⟨0, 0, [32, 33, 0, 25, 16, 35, 37, 32, 4], [13, 39, 34, 3, 19, 30, 40, 24, 3, 14], 0, 0⟩,
  ⟨2, 0, [1, 32, 16, 25, 19, 11, 20, 2, 39], [24, 20, 20, 31, 25, 26, 35, 35, 23, 9], 0, 0⟩]
private def rs11 : List (ResDivision (ZMod 41)) := [
  ⟨[8, 37], [6, 1, 39, 30, 27, 39, 32, 3, 16], 0, 0⟩,
  ⟨[37, 16], [20, 13, 2, 12, 32, 4, 8, 22], 0, 0⟩,
  ⟨[18, 38], [15, 32, 1, 25, 20, 22, 23], 0, 0⟩,
  ⟨[34, 17], [2, 23, 39, 6, 34, 23], 0, 0⟩,
  ⟨[28, 1], [0, 1, 34, 23, 5], 0, 0⟩,
  ⟨[25, 21], [2, 39, 29, 29], 0, 0⟩,
  ⟨[19, 3], [3, 33, 22], 0, 0⟩,
  ⟨[4, 33], [31, 13], 0, 0⟩,
  ⟨[15, 8], [30], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good11 : criterion 11 41 := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  apply criterionFromTrace f11 df11 1 rs11 (12 : ZMod 41) t11
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 41)^((11-1)*(11-1-1)/2)*(12 : ZMod 41) = (29 : ZMod 41) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (29 : ZMod 41) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 3 := by omega
    interval_cases d
    · exact ⟨⟨16, [5, 5, 24, 17, 4, 3, 8, 38, 10, 14], [5, 4, 24, 17, 4, 3, 8, 38, 10, 14], [3, 29, 21, 14, 9, 31, 24, 35, 29], [1, 10, 38, 3, 20, 17, 35, 18, 19, 5], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨8, [10, 19, 29, 20, 24, 21, 40, 40, 27, 31], [10, 18, 29, 20, 24, 21, 40, 40, 27, 31], [8, 6, 17, 30, 19, 21, 24, 10, 3], [8, 16, 9, 24, 26, 13, 36, 32, 21, 12], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [24, 20, 20, 31, 25, 26, 35, 35, 23, 9], [24, 19, 20, 31, 25, 26, 35, 35, 23, 9], [21, 29, 9, 36, 25, 37, 7, 22, 29], [20, 21, 16, 1, 10, 26, 40, 8, 31, 26], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f12 : List (ZMod 29) := [17, 8, 3, 13, 11, 25, 5, 6, 22, 10, 15, 1]
private def df12 : List (ZMod 29) := [8, 6, 10, 15, 9, 1, 13, 2, 3, 5, 11]
private def t12 : List (Operation (ZMod 29)) := [
  ⟨1, 0, [], [0, 1], 10, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 9, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 7, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 3, 0⟩,
  ⟨1, 0, [12, 14, 1], [28, 14, 9, 26, 2, 26, 14, 7, 24, 1, 6], 0, 0⟩,
  ⟨1, 1, [23, 27, 6, 12, 14, 1], [15, 24, 19, 6, 1, 16, 11, 14, 24, 24, 14], 0, 0⟩,
  ⟨1, 0, [7, 15, 24, 5, 6, 4, 1, 12, 0, 26], [11, 20, 19, 18, 16, 27, 9, 9, 5, 17, 10], 0, 0⟩,
  ⟨9, 0, [], [11, 20, 19, 18, 16, 27, 9, 9, 5, 17, 10], 1, 0⟩,
  ⟨1, 1, [26, 2, 13, 12, 4, 0, 7, 27, 0, 13], [27, 24, 10, 11, 19, 23, 5, 13, 27, 9, 9], 0, 0⟩,
  ⟨0, 0, [17, 23, 13, 17, 7, 13, 10, 8, 20, 23], [5, 15, 22, 14, 4, 10, 5, 20, 4, 4, 18], 0, 0⟩,
  ⟨2, 0, [3, 11, 24, 15, 19, 9, 15, 10, 24, 6], [4, 25, 16, 15, 24, 21, 20, 4, 4, 23, 17], 0, 0⟩,
  ⟨1, 1, [12, 1, 16, 21, 14, 28, 23, 3, 11, 5], [24, 8, 13, 11, 26, 14, 24, 12, 5, 10, 11], 0, 0⟩,
  ⟨1, 0, [27, 27, 6, 19, 0, 28, 27, 28, 25, 13], [14, 15, 5, 25, 1, 16, 7, 14, 5, 6, 26], 0, 0⟩,
  ⟨1, 1, [1, 2, 1, 24, 0, 4, 0, 15, 0, 5], [8, 23, 14, 11, 27, 14, 23, 19, 11, 5, 18], 0, 0⟩,
  ⟨1, 0, [22, 20, 10, 3, 1, 7, 5, 16, 4, 4], [28, 13, 11, 28, 14, 5, 13, 17, 3, 12, 28], 0, 0⟩,
  ⟨17, 0, [], [28, 13, 11, 28, 14, 5, 13, 17, 3, 12, 28], 1, 0⟩,
  ⟨1, 1, [13, 14, 12, 13, 12, 26, 6, 17, 19, 1], [12, 9, 24, 21, 7, 19, 18, 7, 18, 11, 11], 0, 0⟩,
  ⟨0, 0, [1, 14, 27, 15, 15, 9, 21, 21, 22, 5], [11, 28, 25, 4, 9, 17, 27, 6, 12, 1, 20], 0, 0⟩,
  ⟨2, 0, [8, 22, 26, 17, 2, 6, 9, 5, 17, 9], [27, 25, 21, 9, 25, 23, 24, 1, 7, 2, 25], 0, 0⟩,
  ⟨1, 1, [28, 28, 26, 22, 6, 23, 18, 12, 14, 23], [22, 3, 4, 23, 19, 10, 5, 1, 8, 19, 26], 0, 0⟩,
  ⟨1, 0, [20, 3, 21, 28, 12, 1, 6, 25, 28, 12], [22, 14, 1, 11, 13, 1, 18, 13, 26, 25, 25], 0, 0⟩,
  ⟨1, 1, [16, 19, 22, 7, 25, 19, 2, 14, 12, 9], [9, 0, 17, 12, 20, 24, 15, 9, 1, 12, 22], 0, 0⟩,
  ⟨1, 0, [26, 20, 2, 24, 3, 3, 23, 25, 24, 28], [17, 13, 24, 11, 5, 2, 16, 5, 0, 15, 6], 0, 0⟩]
private def rs12 : List (ResDivision (ZMod 29)) := [
  ⟨[3, 8], [22, 13, 12, 4, 9, 8, 16, 12, 26], 0, 0⟩,
  ⟨[14, 3, 6], [19, 19, 19, 19, 2, 12, 1, 28], 0, 0⟩,
  ⟨[20, 3], [19, 11, 10, 2, 28, 23, 18], 0, 0⟩,
  ⟨[14, 8], [14, 3, 23, 27, 0, 17], 0, 0⟩,
  ⟨[15, 13], [12, 16, 3, 23, 25], 0, 0⟩,
  ⟨[10, 3], [10, 10, 3, 20], 0, 0⟩,
  ⟨[18, 23], [6, 12, 9], 0, 0⟩,
  ⟨[21, 28], [0, 25], 0, 0⟩,
  ⟨[26, 5], [6], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good12 : criterion 12 29 := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  apply criterionFromTrace f12 df12 1 rs12 (22 : ZMod 29) t12
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 29)^((12-1)*(12-1-1)/2)*(22 : ZMod 29) = (7 : ZMod 29) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(6 : ZMod 29), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 3 := by omega
    interval_cases d
    · exact ⟨⟨16, [11, 20, 19, 18, 16, 27, 9, 9, 5, 17, 10], [11, 19, 19, 18, 16, 27, 9, 9, 5, 17, 10], [21, 27, 21, 11, 20, 17, 3, 26, 13, 26], [22, 19, 16, 26, 12, 20, 26, 4, 1, 15, 20], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨8, [28, 13, 11, 28, 14, 5, 13, 17, 3, 12, 28], [28, 12, 11, 28, 14, 5, 13, 17, 3, 12, 28], [6, 18, 20, 28, 9, 5, 22, 22, 8, 13], [13, 5, 20, 7, 5, 12, 2, 5, 21, 18, 16], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [17, 13, 24, 11, 5, 2, 16, 5, 0, 15, 6], [17, 12, 24, 11, 5, 2, 16, 5, 0, 15, 6], [0, 18, 16, 22, 0, 2, 14, 0, 21, 28], [12, 1, 0, 15, 19, 2, 9, 6, 5, 28, 24], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f13 : List (ZMod 89) := [48, 52, 81, 9, 10, 78, 51, 15, 18, 67, 30, 45, 1]
private def df13 : List (ZMod 89) := [52, 73, 27, 40, 34, 39, 16, 55, 69, 33, 50, 12]
private def t13 : List (Operation (ZMod 89)) := [
  ⟨1, 0, [], [0, 1], 11, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 10, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 8, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 4, 0⟩,
  ⟨3, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 3, 0⟩,
  ⟨1, 1, [31, 63, 37, 44, 1], [25, 81, 2, 16, 20, 34, 45, 18, 21, 53, 58, 15], 0, 0⟩,
  ⟨1, 0, [26, 20, 20, 34, 80, 15, 45, 6, 15], [87, 2, 77, 13, 75, 15, 4, 48, 5, 21, 1, 44], 0, 0⟩,
  ⟨1, 1, [34, 51, 31, 87, 51, 19, 45, 86, 38, 70, 47], [61, 12, 34, 66, 78, 30, 62, 64, 42, 60, 39, 44], 0, 0⟩,
  ⟨0, 0, [7, 8, 84, 12, 86, 72, 53, 55, 88, 61, 67], [3, 4, 78, 9, 24, 5, 2, 42, 77, 80, 25, 9], 0, 0⟩,
  ⟨2, 0, [33, 26, 83, 69, 76, 48, 33, 67, 76, 21, 40], [12, 60, 84, 66, 7, 14, 60, 64, 53, 49, 52, 30], 0, 0⟩,
  ⟨11, 0, [], [12, 60, 84, 66, 7, 14, 60, 64, 53, 49, 52, 30], 1, 0⟩,
  ⟨1, 1, [87, 84, 27, 83, 50, 24, 86, 39, 4, 0, 10], [62, 4, 25, 24, 76, 61, 36, 0, 83, 3, 32, 58], 0, 0⟩,
  ⟨0, 0, [11, 25, 31, 85, 15, 62, 29, 7, 7, 72, 71], [23, 59, 60, 77, 30, 14, 0, 83, 67, 56, 2, 88], 0, 0⟩,
  ⟨0, 0, [57, 11, 8, 22, 15, 53, 44, 59, 20, 40, 1], [18, 23, 45, 3, 27, 41, 76, 1, 37, 47, 49, 38], 0, 0⟩,
  ⟨3, 0, [36, 52, 37, 56, 17, 36, 0, 37, 86, 28, 72], [1, 14, 41, 1, 66, 11, 32, 74, 10, 12, 2, 27], 0, 0⟩,
  ⟨1, 1, [45, 27, 15, 88, 35, 74, 85, 56, 45, 65, 20], [33, 40, 29, 11, 44, 12, 33, 11, 14, 85, 35, 82], 0, 0⟩,
  ⟨1, 0, [15, 7, 73, 18, 75, 50, 58, 3, 29, 2, 78], [25, 9, 63, 21, 63, 63, 41, 68, 11, 58, 25, 54], 0, 0⟩,
  ⟨1, 1, [18, 14, 8, 64, 17, 84, 80, 83, 46, 64, 49], [47, 53, 54, 42, 61, 87, 57, 52, 27, 4, 1, 13], 0, 0⟩,
  ⟨0, 0, [51, 87, 21, 9, 48, 26, 81, 29, 26, 75, 80], [28, 23, 2, 19, 38, 58, 32, 54, 83, 57, 39, 33], 0, 0⟩,
  ⟨2, 0, [36, 2, 45, 67, 65, 16, 39, 68, 81, 82, 2], [40, 16, 45, 48, 76, 22, 7, 45, 41, 78, 69, 57], 0, 0⟩,
  ⟨21, 0, [], [40, 16, 45, 48, 76, 22, 7, 45, 41, 78, 69, 57], 1, 0⟩,
  ⟨1, 1, [8, 41, 10, 21, 2, 69, 49, 22, 82, 56, 45], [59, 53, 62, 3, 74, 46, 55, 65, 18, 76, 33, 87], 0, 0⟩,
  ⟨0, 0, [42, 54, 16, 72, 29, 49, 76, 53, 20, 44, 4], [41, 54, 32, 22, 38, 81, 38, 10, 48, 19, 23, 64], 0, 0⟩,
  ⟨0, 0, [42, 16, 72, 53, 67, 49, 40, 4, 50, 6, 2], [21, 52, 75, 57, 22, 77, 31, 14, 77, 16, 76, 77], 0, 0⟩,
  ⟨3, 0, [37, 13, 41, 65, 32, 46, 85, 1, 54, 19, 28], [43, 46, 26, 12, 1, 65, 51, 32, 55, 56, 73, 77], 0, 0⟩,
  ⟨1, 1, [52, 50, 58, 45, 41, 42, 85, 81, 62, 62, 55], [81, 17, 85, 55, 9, 44, 72, 68, 37, 40, 33, 88], 0, 0⟩,
  ⟨1, 0, [70, 59, 54, 71, 29, 37, 67, 41, 15, 59, 12], [34, 32, 19, 69, 63, 74, 13, 82, 75, 87, 82, 54], 0, 0⟩,
  ⟨1, 1, [41, 18, 62, 3, 44, 27, 51, 83, 11, 67, 1], [54, 25, 62, 19, 21, 32, 16, 86, 13, 17, 24, 18], 0, 0⟩,
  ⟨0, 0, [7, 37, 53, 3, 21, 8, 15, 26, 17, 79, 57], [88, 26, 61, 82, 45, 12, 12, 48, 15, 23, 35, 2], 0, 0⟩,
  ⟨2, 0, [54, 49, 19, 11, 41, 29, 50, 42, 46, 42, 19], [44, 53, 37, 84, 26, 69, 33, 24, 72, 61, 30, 66], 0, 0⟩,
  ⟨31, 0, [], [44, 53, 37, 84, 26, 69, 33, 24, 72, 61, 30, 66], 1, 0⟩,
  ⟨1, 1, [78, 87, 45, 45, 24, 28, 1, 33, 23, 2, 84], [61, 81, 5, 44, 34, 24, 37, 62, 24, 10, 57, 15], 0, 0⟩,
  ⟨0, 0, [77, 38, 39, 53, 61, 81, 50, 56, 72, 40, 47], [25, 49, 23, 60, 11, 42, 0, 41, 67, 41, 20, 64], 0, 0⟩,
  ⟨0, 0, [35, 28, 55, 18, 64, 73, 40, 66, 81, 67, 2], [13, 87, 2, 15, 30, 17, 28, 47, 41, 82, 28, 3], 0, 0⟩,
  ⟨3, 0, [3, 70, 53, 36, 1, 52, 48, 76, 65, 59, 20], [72, 22, 88, 58, 25, 57, 54, 37, 19, 2, 9, 38], 0, 0⟩,
  ⟨1, 1, [70, 58, 17, 4, 80, 29, 77, 36, 12, 30, 9], [13, 21, 77, 30, 40, 61, 67, 7, 25, 38, 7, 49], 0, 0⟩,
  ⟨1, 0, [76, 52, 25, 47, 34, 18, 39, 52, 58, 43, 82], [47, 67, 27, 51, 80, 87, 15, 4, 16, 18, 37, 27], 0, 0⟩,
  ⟨1, 1, [13, 32, 75, 50, 12, 34, 50, 52, 63, 64, 87], [79, 25, 42, 78, 73, 16, 85, 79, 15, 37, 64, 72], 0, 0⟩,
  ⟨0, 0, [39, 35, 86, 16, 82, 27, 20, 43, 23, 38, 22], [8, 64, 23, 35, 42, 17, 58, 46, 35, 73, 46, 21], 0, 0⟩,
  ⟨2, 0, [73, 18, 10, 21, 80, 73, 23, 45, 35, 0, 33], [76, 41, 36, 77, 74, 45, 8, 26, 18, 11, 63, 53], 0, 0⟩]
private def rs13 : List (ResDivision (ZMod 89)) := [
  ⟨[17, 52], [54, 23, 9, 61, 22, 50, 65, 28, 79, 12, 45], 0, 0⟩,
  ⟨[58, 24], [35, 24, 21, 24, 53, 82, 30, 75, 66, 22], 0, 0⟩,
  ⟨[47, 87], [11, 33, 49, 43, 71, 40, 65, 34, 64], 0, 0⟩,
  ⟨[47, 81], [52, 74, 29, 86, 86, 16, 54, 65], 0, 0⟩,
  ⟨[0, 27], [11, 53, 9, 61, 63, 32, 78], 0, 0⟩,
  ⟨[11, 75], [20, 1, 49, 75, 69, 12], 0, 0⟩,
  ⟨[58, 51], [8, 43, 53, 65, 68], 0, 0⟩,
  ⟨[1, 63], [12, 77, 46, 53], 0, 0⟩,
  ⟨[1, 8], [85, 48, 14], 0, 0⟩,
  ⟨[23, 61], [15, 18], 0, 0⟩,
  ⟨[63, 70], [30], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good13 : criterion 13 89 := by
  let : Fact (Nat.Prime 89) := ⟨by decide⟩
  apply criterionFromTrace f13 df13 1 rs13 (58 : ZMod 89) t13
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 89)^((13-1)*(13-1-1)/2)*(58 : ZMod 89) = (58 : ZMod 89) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (58 : ZMod 89) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 4 := by omega
    interval_cases d
    · exact ⟨⟨30, [12, 60, 84, 66, 7, 14, 60, 64, 53, 49, 52, 30], [12, 59, 84, 66, 7, 14, 60, 64, 53, 49, 52, 30], [40, 62, 48, 73, 71, 27, 43, 80, 15, 51, 49], [34, 2, 23, 4, 51, 9, 26, 54, 36, 2, 34, 58], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨20, [40, 16, 45, 48, 76, 22, 7, 45, 41, 78, 69, 57], [40, 15, 45, 48, 76, 22, 7, 45, 41, 78, 69, 57], [2, 70, 77, 35, 82, 46, 25, 18, 10, 20, 58], [18, 22, 21, 81, 88, 37, 50, 88, 45, 40, 74, 26], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨10, [44, 53, 37, 84, 26, 69, 33, 24, 72, 61, 30, 66], [44, 52, 37, 84, 26, 69, 33, 24, 72, 61, 30, 66], [78, 84, 10, 62, 36, 41, 71, 40, 88, 88, 63], [75, 79, 67, 28, 33, 0, 10, 19, 51, 79, 11, 5], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [76, 41, 36, 77, 74, 45, 8, 26, 18, 11, 63, 53], [76, 40, 36, 77, 74, 45, 8, 26, 18, 11, 63, 53], [5, 68, 6, 79, 16, 56, 73, 69, 45, 20, 87], [2, 50, 60, 85, 87, 13, 1, 32, 83, 21, 28, 5], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f14 : List (ZMod 67) := [24, 31, 28, 61, 47, 15, 42, 48, 56, 27, 17, 45, 34, 1]
private def df14 : List (ZMod 67) := [31, 56, 49, 54, 8, 51, 1, 46, 42, 36, 26, 6, 13]
private def t14 : List (Operation (ZMod 67)) := [
  ⟨1, 0, [], [0, 1], 12, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 11, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 10, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 9, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 5, 0⟩,
  ⟨0, 0, [53, 39, 33, 1], [1, 34, 66, 55, 4, 21, 66, 33, 57, 52, 36, 25, 9], 0, 0⟩,
  ⟨0, 0, [19, 18, 40, 25, 51, 41, 59, 60, 57, 53, 41, 14], [14, 52, 42, 23, 46, 1, 9, 11, 37, 62, 12, 48, 15], 0, 0⟩,
  ⟨0, 0, [63, 11, 15, 5, 40, 7, 50, 6, 18, 66, 21, 24], [24, 43, 8, 8, 9, 5, 66, 59, 32, 24, 18, 9, 55], 0, 0⟩,
  ⟨5, 0, [48, 15, 55], [54, 28, 20, 63, 22, 52, 6, 2, 49, 47, 46, 18, 65], 0, 0⟩,
  ⟨10, 0, [], [54, 28, 20, 63, 22, 52, 6, 2, 49, 47, 46, 18, 65], 1, 0⟩,
  ⟨1, 1, [31, 4, 63, 47, 19, 33, 40, 2, 8, 64, 60, 4], [28, 24, 38, 26, 55, 31, 44, 37, 39, 42, 21, 61, 20], 0, 0⟩,
  ⟨1, 0, [40, 2, 20, 41, 30, 34, 10, 61, 30, 29, 57, 27], [16, 55, 14, 9, 23, 21, 11, 3, 19, 56, 39, 35, 38], 0, 0⟩,
  ⟨1, 1, [64, 52, 40, 34, 39, 51, 6, 32, 33, 47, 29, 65], [52, 55, 15, 18, 33, 4, 43, 66, 58, 26, 4, 40, 37], 0, 0⟩,
  ⟨0, 0, [64, 9, 51, 30, 61, 9, 40, 42, 18, 6, 31, 29], [29, 36, 17, 13, 0, 26, 48, 51, 56, 7, 66, 22, 37], 0, 0⟩,
  ⟨0, 0, [47, 28, 33, 44, 46, 61, 31, 20, 40, 57, 39, 29], [48, 26, 43, 0, 13, 25, 35, 38, 34, 39, 9, 62, 24], 0, 0⟩,
  ⟨0, 0, [22, 55, 54, 53, 49, 14, 3, 66, 42, 60, 8, 40], [34, 25, 48, 26, 5, 27, 65, 47, 13, 65, 43, 51, 10], 0, 0⟩,
  ⟨0, 0, [65, 55, 42, 56, 4, 53, 48, 61, 25, 17, 32, 33], [65, 40, 26, 37, 20, 52, 32, 13, 56, 14, 40, 1, 19], 0, 0⟩,
  ⟨5, 0, [37, 38, 65, 21, 53, 18, 52, 0, 34, 53, 7, 52], [18, 12, 20, 7, 57, 20, 6, 54, 40, 27, 21, 54, 56], 0, 0⟩,
  ⟨19, 0, [], [18, 12, 20, 7, 57, 20, 6, 54, 40, 27, 21, 54, 56], 1, 0⟩,
  ⟨1, 1, [59, 60, 22, 35, 53, 15, 18, 28, 58, 62, 58, 54], [47, 44, 40, 28, 48, 33, 60, 52, 5, 14, 19, 38, 38], 0, 0⟩,
  ⟨1, 0, [48, 28, 27, 52, 24, 64, 47, 1, 34, 61, 34, 51], [29, 0, 65, 14, 22, 49, 36, 0, 12, 4, 33, 63, 24], 0, 0⟩,
  ⟨1, 1, [37, 30, 63, 12, 39, 1, 54, 54, 15, 6, 22, 37], [48, 58, 7, 10, 59, 45, 27, 13, 9, 56, 22, 51, 29], 0, 0⟩,
  ⟨0, 0, [54, 41, 20, 16, 31, 5, 32, 62, 42, 22, 25, 37], [3, 29, 36, 11, 34, 56, 4, 65, 27, 44, 32, 24, 27], 0, 0⟩,
  ⟨0, 0, [36, 4, 16, 5, 9, 40, 55, 42, 17, 4, 27, 59], [16, 34, 10, 34, 53, 17, 65, 56, 19, 58, 29, 51, 6], 0, 0⟩,
  ⟨0, 0, [17, 49, 43, 3, 23, 64, 34, 35, 50, 27, 58, 36], [49, 55, 57, 31, 12, 61, 30, 0, 56, 43, 40, 66, 17], 0, 0⟩,
  ⟨0, 0, [28, 30, 29, 36, 58, 64, 39, 57, 53, 53, 56, 21], [54, 50, 37, 39, 29, 10, 39, 35, 54, 2, 52, 27, 17], 0, 0⟩,
  ⟨5, 0, [48, 27, 31, 64, 14, 45, 60, 52, 6, 37, 41, 6], [12, 51, 50, 28, 53, 37, 39, 37, 40, 18, 47, 42, 31], 0, 0⟩,
  ⟨28, 0, [], [12, 51, 50, 28, 53, 37, 39, 37, 40, 18, 47, 42, 31], 1, 0⟩,
  ⟨1, 1, [39, 32, 63, 35, 0, 13, 27, 50, 42, 52, 13, 23], [12, 51, 4, 39, 61, 61, 50, 44, 38, 34, 56, 4, 27], 0, 0⟩,
  ⟨1, 0, [30, 12, 4, 30, 65, 19, 12, 31, 6, 12, 2, 33], [27, 6, 65, 12, 40, 61, 44, 40, 17, 43, 50, 57, 15], 0, 0⟩,
  ⟨1, 1, [53, 53, 20, 46, 44, 40, 62, 53, 54, 7, 19, 59], [11, 51, 28, 62, 42, 14, 44, 53, 64, 50, 53, 62, 60], 0, 0⟩,
  ⟨0, 0, [22, 16, 23, 63, 31, 15, 12, 58, 0, 20, 12, 49], [62, 56, 12, 4, 1, 15, 12, 58, 6, 9, 16, 61, 1], 0, 0⟩,
  ⟨0, 0, [7, 63, 40, 24, 30, 41, 31, 61, 47, 46, 21, 1], [58, 56, 41, 44, 57, 6, 58, 64, 23, 50, 63, 54, 41], 0, 0⟩,
  ⟨0, 0, [26, 30, 31, 31, 29, 66, 61, 41, 45, 5, 3, 6], [60, 12, 63, 4, 6, 28, 41, 64, 37, 31, 1, 57, 3], 0, 0⟩,
  ⟨0, 0, [20, 4, 42, 47, 47, 8, 50, 19, 59, 18, 36, 9], [38, 54, 49, 39, 41, 3, 3, 27, 45, 50, 13, 61, 37], 0, 0⟩,
  ⟨5, 0, [50, 43, 32, 15, 26, 9, 45, 4, 39, 61, 33, 19], [27, 42, 13, 42, 4, 21, 26, 20, 65, 60, 1, 29, 28], 0, 0⟩]
private def rs14 : List (ResDivision (ZMod 67)) := [
  ⟨[45, 31], [36, 34, 40, 65, 23, 18, 24, 24, 23, 53, 9, 41], 0, 0⟩,
  ⟨[55, 33], [61, 13, 10, 50, 15, 44, 30, 11, 62, 47, 60], 0, 0⟩,
  ⟨[51, 42], [7, 25, 56, 43, 39, 25, 63, 12, 17, 10], 0, 0⟩,
  ⟨[28, 6], [66, 8, 34, 51, 5, 48, 59, 34, 50], 0, 0⟩,
  ⟨[53, 27], [60, 30, 48, 40, 5, 26, 62, 34], 0, 0⟩,
  ⟨[63, 33], [38, 24, 40, 34, 45, 54, 52], 0, 0⟩,
  ⟨[2, 29], [51, 19, 9, 18, 1, 20], 0, 0⟩,
  ⟨[22, 16], [55, 63, 7, 30, 3], 0, 0⟩,
  ⟨[23, 29], [59, 57, 31, 63], 0, 0⟩,
  ⟨[16, 16], [49, 16, 6], 0, 0⟩,
  ⟨[33, 44], [50, 53], 0, 0⟩,
  ⟨[11, 57], [35], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good14 : criterion 14 67 := by
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  apply criterionFromTrace f14 df14 1 rs14 (9 : ZMod 67) t14
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 67)^((14-1)*(14-1-1)/2)*(9 : ZMod 67) = (9 : ZMod 67) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(3 : ZMod 67), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 4 := by omega
    interval_cases d
    · exact ⟨⟨27, [54, 28, 20, 63, 22, 52, 6, 2, 49, 47, 46, 18, 65], [54, 27, 20, 63, 22, 52, 6, 2, 49, 47, 46, 18, 65], [33, 17, 45, 47, 32, 59, 50, 33, 50, 46, 11, 63], [6, 57, 36, 7, 18, 50, 22, 42, 28, 66, 14, 47, 2], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨18, [18, 12, 20, 7, 57, 20, 6, 54, 40, 27, 21, 54, 56], [18, 11, 20, 7, 57, 20, 6, 54, 40, 27, 21, 54, 56], [31, 1, 16, 59, 7, 30, 62, 30, 47, 24, 29, 20], [60, 59, 43, 53, 35, 10, 9, 65, 13, 39, 34, 13, 53], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨9, [12, 51, 50, 28, 53, 37, 39, 37, 40, 18, 47, 42, 31], [12, 50, 50, 28, 53, 37, 39, 37, 40, 18, 47, 42, 31], [59, 2, 55, 51, 57, 2, 50, 10, 38, 57, 1, 14], [12, 45, 60, 5, 19, 44, 43, 63, 2, 49, 19, 26, 48], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [27, 42, 13, 42, 4, 21, 26, 20, 65, 60, 1, 29, 28], [27, 41, 13, 42, 4, 21, 26, 20, 65, 60, 1, 29, 28], [54, 41, 17, 8, 9, 34, 5, 40, 5, 5, 50, 38], [53, 13, 63, 44, 59, 31, 40, 45, 7, 25, 35, 59, 54], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f15 : List (ZMod 43) := [23, 40, 10, 18, 4, 13, 24, 27, 37, 36, 26, 11, 29, 22, 1]
private def df15 : List (ZMod 43) := [40, 20, 11, 16, 22, 15, 17, 38, 23, 2, 35, 4, 28, 14]
private def t15 : List (Operation (ZMod 43)) := [
  ⟨1, 0, [], [0, 1], 13, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 12, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 11, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 10, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 6, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 3, 0⟩,
  ⟨1, 1, [25, 21, 1], [27, 22, 5, 31, 28, 3, 26, 12, 32, 16, 19, 3, 7, 34], 0, 0⟩,
  ⟨0, 0, [38, 11, 30, 10, 22, 18, 28, 33, 35, 16, 19, 27, 38], [27, 17, 18, 14, 12, 6, 10, 28, 8, 21, 19, 15, 35, 27], 0, 0⟩,
  ⟨2, 0, [23, 30, 25, 14, 21, 5, 38, 20, 6, 0, 27], [30, 24, 16, 28, 10, 14, 2, 41, 21, 20, 30, 29, 3, 23], 0, 0⟩,
  ⟨10, 0, [], [30, 24, 16, 28, 10, 14, 2, 41, 21, 20, 30, 29, 3, 23], 1, 0⟩,
  ⟨1, 1, [42, 37, 2, 11, 27, 31, 10, 12, 42, 23, 8, 24, 13], [20, 27, 20, 0, 27, 13, 9, 0, 37, 8, 37, 30, 30, 7], 0, 0⟩,
  ⟨1, 0, [16, 35, 16, 34, 33, 9, 24, 24, 23, 32, 30, 7, 32], [17, 17, 27, 14, 16, 32, 36, 27, 15, 42, 10, 30, 4, 8], 0, 0⟩,
  ⟨1, 1, [23, 40, 7, 20, 7, 5, 32, 22, 15, 21, 13, 30, 6], [0, 14, 11, 42, 24, 24, 20, 1, 9, 31, 24, 39, 27, 37], 0, 0⟩,
  ⟨0, 0, [37, 13, 27, 19, 9, 17, 3, 40, 39, 36, 33, 2, 36], [9, 27, 18, 16, 22, 23, 16, 37, 27, 5, 28, 0, 22, 27], 0, 0⟩,
  ⟨2, 0, [38, 0, 31, 28, 20, 20, 12, 26, 1, 13, 7, 4, 1], [10, 38, 1, 26, 42, 7, 12, 10, 38, 7, 35, 36, 40, 36], 0, 0⟩,
  ⟨1, 1, [40, 4, 1, 30, 8, 38, 10, 23, 24, 28, 12, 28, 41], [21, 41, 40, 28, 1, 1, 9, 42, 33, 14, 1, 1, 35, 30], 0, 0⟩,
  ⟨0, 0, [33, 34, 15, 27, 16, 40, 34, 12, 40, 6, 31, 16, 40], [26, 7, 36, 22, 5, 0, 12, 24, 18, 6, 11, 8, 31, 25], 0, 0⟩,
  ⟨2, 0, [37, 24, 34, 28, 32, 41, 41, 29, 31, 25, 5, 32, 40], [11, 15, 2, 6, 22, 39, 20, 20, 9, 28, 21, 33, 28, 12], 0, 0⟩,
  ⟨19, 0, [], [11, 15, 2, 6, 22, 39, 20, 20, 9, 28, 21, 33, 28, 12], 1, 0⟩,
  ⟨1, 1, [4, 24, 32, 3, 36, 38, 36, 9, 4, 40, 24, 41, 15], [29, 5, 38, 36, 27, 22, 27, 38, 6, 21, 40, 31, 30, 1], 0, 0⟩,
  ⟨1, 0, [23, 27, 21, 5, 16, 14, 40, 30, 39, 41, 18, 38, 12], [5, 24, 5, 27, 10, 4, 6, 4, 11, 24, 25, 27, 42, 27], 0, 0⟩,
  ⟨1, 1, [14, 29, 23, 37, 17, 39, 40, 2, 4, 26, 11, 38, 1], [3, 9, 13, 26, 3, 32, 24, 34, 41, 15, 27, 18, 18, 14], 0, 0⟩,
  ⟨0, 0, [40, 7, 16, 13, 24, 28, 38, 35, 39, 1, 15, 19, 24], [35, 13, 14, 37, 40, 29, 41, 3, 21, 33, 3, 33, 36, 20], 0, 0⟩,
  ⟨2, 0, [5, 0, 9, 16, 3, 42, 11, 41, 0, 4, 14, 37, 24], [17, 17, 42, 25, 8, 35, 9, 7, 10, 25, 41, 36, 32, 25], 0, 0⟩,
  ⟨1, 1, [23, 31, 16, 40, 17, 29, 2, 19, 23, 5, 28, 36, 13], [8, 8, 42, 25, 39, 14, 31, 9, 16, 18, 17, 12, 1, 35], 0, 0⟩,
  ⟨0, 0, [11, 12, 17, 30, 23, 14, 14, 23, 32, 11, 41, 38, 21], [26, 14, 13, 29, 27, 6, 30, 36, 8, 26, 33, 39, 12, 12], 0, 0⟩,
  ⟨2, 0, [40, 38, 19, 6, 26, 10, 29, 20, 32, 11, 5, 18, 42], [38, 12, 11, 40, 12, 8, 33, 12, 4, 0, 34, 28, 5, 14], 0, 0⟩,
  ⟨28, 0, [], [38, 12, 11, 40, 12, 8, 33, 12, 4, 0, 34, 28, 5, 14], 1, 0⟩,
  ⟨1, 1, [25, 32, 1, 36, 4, 42, 6, 15, 12, 5, 6, 42, 24], [9, 36, 29, 32, 33, 34, 6, 34, 5, 4, 25, 40, 38, 13], 0, 0⟩,
  ⟨1, 0, [14, 38, 31, 27, 31, 35, 3, 20, 34, 37, 12, 33, 10], [20, 42, 34, 42, 17, 24, 36, 4, 42, 40, 0, 2, 34, 42], 0, 0⟩,
  ⟨1, 1, [22, 21, 8, 38, 29, 28, 25, 26, 0, 42, 23, 22, 40], [5, 16, 15, 4, 17, 39, 14, 41, 24, 41, 32, 28, 36, 38], 0, 0⟩,
  ⟨0, 0, [38, 14, 18, 4, 28, 6, 27, 5, 34, 4, 15, 36, 25], [11, 38, 41, 2, 38, 0, 8, 40, 37, 34, 16, 25, 0, 41], 0, 0⟩,
  ⟨2, 0, [24, 35, 8, 0, 27, 15, 28, 22, 16, 12, 12, 17, 2], [12, 16, 20, 6, 14, 39, 18, 18, 40, 22, 5, 5, 12, 32], 0, 0⟩,
  ⟨1, 1, [24, 29, 6, 26, 39, 35, 25, 31, 2, 36, 0, 41, 4], [42, 26, 34, 9, 11, 20, 2, 15, 17, 28, 35, 16, 15, 2], 0, 0⟩,
  ⟨0, 0, [40, 36, 42, 7, 2, 36, 10, 31, 13, 26, 15, 15, 4], [27, 14, 38, 33, 5, 36, 1, 13, 32, 41, 31, 26, 3, 32], 0, 0⟩,
  ⟨2, 0, [16, 40, 0, 37, 25, 29, 14, 12, 12, 8, 29, 11, 35], [42, 29, 19, 36, 3, 29, 8, 15, 14, 23, 41, 19, 6, 20], 0, 0⟩]
private def rs15 : List (ResDivision (ZMod 43)) := [
  ⟨[26, 40], [15, 27, 42, 22, 39, 33, 14, 36, 26, 10, 25, 12, 1], 0, 0⟩,
  ⟨[32, 14], [33, 21, 9, 14, 14, 4, 10, 23, 20, 6, 41, 1], 0, 0⟩,
  ⟨[14, 1], [26, 1, 24, 32, 1, 6, 42, 5, 24, 35, 4], 0, 0⟩,
  ⟨[0, 11], [33, 36, 41, 8, 6, 36, 30, 34, 8], 0, 0⟩,
  ⟨[5, 13, 22], [33, 37, 1, 0, 40, 2, 23, 29], 0, 0⟩,
  ⟨[37, 24], [16, 25, 19, 27, 31, 34, 34], 0, 0⟩,
  ⟨[15, 35], [8, 5, 2, 5, 6, 41], 0, 0⟩,
  ⟨[18, 26], [1, 28, 25, 14, 8], 0, 0⟩,
  ⟨[20, 32], [31, 15, 25], 0, 0⟩,
  ⟨[16, 10, 33], [21, 37], 0, 0⟩,
  ⟨[8, 3], [35], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good15 : criterion 15 43 := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  apply criterionFromTrace f15 df15 1 rs15 (9 : ZMod 43) t15
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 43)^((15-1)*(15-1-1)/2)*(9 : ZMod 43) = (34 : ZMod 43) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (34 : ZMod 43) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 4 := by omega
    interval_cases d
    · exact ⟨⟨27, [30, 24, 16, 28, 10, 14, 2, 41, 21, 20, 30, 29, 3, 23], [30, 23, 16, 28, 10, 14, 2, 41, 21, 20, 30, 29, 3, 23], [29, 3, 6, 31, 17, 33, 27, 13, 6, 12, 25, 35, 6], [28, 41, 2, 25, 20, 9, 13, 23, 7, 10, 4, 18, 3, 4], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨18, [11, 15, 2, 6, 22, 39, 20, 20, 9, 28, 21, 33, 28, 12], [11, 14, 2, 6, 22, 39, 20, 20, 9, 28, 21, 33, 28, 12], [42, 13, 31, 16, 35, 7, 37, 1, 4, 33, 6, 39, 20], [41, 30, 3, 27, 12, 7, 39, 37, 27, 38, 31, 7, 42, 16], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨9, [38, 12, 11, 40, 12, 8, 33, 12, 4, 0, 34, 28, 5, 14], [38, 11, 11, 40, 12, 8, 33, 12, 4, 0, 34, 28, 5, 14], [16, 25, 30, 31, 26, 34, 17, 16, 40, 4, 42, 27, 24], [38, 4, 32, 22, 4, 37, 41, 20, 17, 31, 0, 37, 7, 14], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [42, 29, 19, 36, 3, 29, 8, 15, 14, 23, 41, 19, 6, 20], [42, 28, 19, 36, 3, 29, 8, 15, 14, 23, 41, 19, 6, 20], [2, 22, 33, 34, 22, 32, 23, 9, 19, 37, 31, 34, 10], [39, 33, 6, 13, 0, 18, 12, 40, 41, 29, 6, 29, 19, 22], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f16 : List (ZMod 23) := [13, 20, 5, 16, 2, 21, 7, 18, 3, 10, 4, 14, 6, 8, 12, 1]
private def df16 : List (ZMod 23) := [20, 10, 2, 8, 13, 19, 11, 1, 21, 17, 16, 3, 12, 7, 15]
private def t16 : List (Operation (ZMod 23)) := [
  ⟨1, 0, [], [0, 1], 14, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 13, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 12, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 11, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 0, 0, 0, 0, 1], 8, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 7, 0⟩,
  ⟨0, 0, [11, 1], [18, 20, 17, 3, 8, 20, 17, 2, 18, 2, 15, 3, 12, 21, 21], 0, 0⟩,
  ⟨2, 0, [14, 17, 15, 3, 17, 22, 21], [2, 5, 16, 19, 11, 10, 3, 19, 2, 17, 21, 18, 3, 2, 20], 0, 0⟩,
  ⟨9, 0, [], [2, 5, 16, 19, 11, 10, 3, 19, 2, 17, 21, 18, 3, 2, 20], 1, 0⟩,
  ⟨1, 1, [20, 5, 15, 2, 22, 6, 20, 2, 15, 12, 18, 20, 18, 9], [20, 15, 16, 2, 15, 20, 5, 12, 0, 7, 2, 16, 3, 15, 16], 0, 0⟩,
  ⟨1, 0, [22, 17, 0, 4, 5, 14, 18, 14, 14, 3, 20, 22, 11, 21], [7, 21, 0, 8, 18, 18, 5, 0, 20, 12, 3, 1, 8, 8, 8], 0, 0⟩,
  ⟨1, 1, [0, 21, 9, 14, 16, 0, 21, 2, 20, 9, 19, 6, 7, 3], [9, 5, 6, 1, 1, 2, 18, 11, 21, 15, 8, 11, 0, 5, 20], 0, 0⟩,
  ⟨1, 0, [4, 6, 15, 10, 8, 7, 0, 18, 19, 9, 17, 10, 5, 22], [11, 20, 19, 3, 0, 20, 10, 21, 22, 20, 19, 6, 0, 18, 12], 0, 0⟩,
  ⟨1, 1, [8, 3, 4, 18, 18, 21, 0, 10, 20, 21, 7, 22, 0, 9], [0, 6, 4, 12, 7, 17, 7, 10, 14, 4, 22, 0, 17, 22, 21], 0, 0⟩,
  ⟨0, 0, [10, 12, 10, 10, 11, 3, 6, 15, 20, 2, 22, 15, 2, 4], [8, 12, 7, 4, 15, 6, 8, 9, 22, 9, 13, 19, 20, 4, 13], 0, 0⟩,
  ⟨2, 0, [14, 22, 8, 7, 12, 19, 11, 20, 18, 20, 20, 20, 20, 18], [21, 2, 16, 12, 20, 3, 14, 20, 18, 14, 12, 14, 11, 3, 1], 0, 0⟩,
  ⟨17, 0, [], [21, 2, 16, 12, 20, 3, 14, 20, 18, 14, 12, 14, 11, 3, 1], 1, 0⟩,
  ⟨1, 1, [6, 4, 21, 21, 4, 8, 13, 16, 7, 16, 8, 3, 17, 1], [18, 4, 17, 12, 8, 15, 2, 5, 6, 9, 7, 7, 1, 1, 19], 0, 0⟩,
  ⟨1, 0, [21, 5, 8, 15, 10, 16, 11, 8, 20, 11, 11, 8, 14, 19], [13, 3, 22, 11, 4, 6, 19, 0, 3, 9, 4, 22, 3, 7, 3], 0, 0⟩,
  ⟨1, 1, [2, 16, 15, 7, 18, 21, 0, 12, 15, 4, 7, 11, 7, 16], [22, 11, 11, 19, 10, 7, 20, 10, 16, 2, 21, 11, 19, 15, 6], 0, 0⟩,
  ⟨1, 0, [2, 7, 0, 20, 9, 17, 12, 14, 17, 20, 15, 20, 9, 18], [7, 9, 4, 0, 5, 3, 9, 6, 11, 20, 16, 1, 15, 6, 16], 0, 0⟩,
  ⟨1, 1, [22, 2, 5, 5, 5, 18, 6, 20, 14, 3, 22, 15, 1, 13], [14, 18, 22, 22, 0, 18, 15, 17, 3, 1, 16, 4, 3, 17, 7], 0, 0⟩,
  ⟨0, 0, [4, 15, 7, 16, 19, 12, 6, 5, 22, 16, 8, 22, 18, 3], [6, 22, 0, 1, 12, 9, 20, 6, 7, 6, 18, 6, 3, 22, 15], 0, 0⟩,
  ⟨2, 0, [9, 15, 4, 14, 5, 9, 18, 9, 12, 21, 18, 3, 0, 10], [17, 17, 9, 5, 6, 9, 7, 22, 4, 20, 15, 17, 12, 8, 13], 0, 0⟩,
  ⟨25, 0, [], [17, 17, 9, 5, 6, 9, 7, 22, 4, 20, 15, 17, 12, 8, 13], 1, 0⟩,
  ⟨1, 1, [5, 8, 7, 22, 11, 13, 11, 20, 13, 10, 22, 3, 20, 8], [17, 6, 20, 22, 21, 6, 18, 12, 3, 21, 2, 21, 18, 15, 3], 0, 0⟩,
  ⟨1, 0, [10, 10, 12, 17, 19, 15, 19, 14, 10, 4, 22, 7, 4, 16], [21, 15, 5, 21, 9, 2, 12, 12, 22, 16, 3, 11, 6, 12, 18], 0, 0⟩,
  ⟨1, 1, [18, 11, 14, 0, 21, 21, 22, 18, 6, 7, 0, 17, 5, 9], [9, 0, 17, 20, 18, 19, 7, 1, 4, 6, 9, 21, 21, 4, 17], 0, 0⟩,
  ⟨1, 0, [12, 6, 5, 22, 13, 20, 2, 8, 18, 2, 18, 8, 8, 7], [10, 1, 19, 3, 21, 9, 2, 16, 22, 3, 5, 6, 9, 11, 1], 0, 0⟩,
  ⟨1, 1, [11, 9, 9, 6, 14, 15, 21, 7, 17, 19, 2, 15, 3, 13], [7, 8, 0, 19, 8, 9, 0, 20, 0, 12, 15, 22, 11, 8, 5], 0, 0⟩,
  ⟨0, 0, [9, 7, 11, 4, 18, 0, 13, 8, 1, 8, 9, 15, 10, 2], [1, 2, 12, 22, 9, 1, 19, 11, 0, 7, 10, 8, 7, 21, 21], 0, 0⟩,
  ⟨2, 0, [5, 0, 21, 12, 19, 20, 7, 5, 11, 18, 18, 6, 0, 21], [14, 13, 4, 8, 18, 4, 6, 15, 20, 7, 12, 16, 14, 10, 2], 0, 0⟩,
  ⟨33, 0, [], [14, 13, 4, 8, 18, 4, 6, 15, 20, 7, 12, 16, 14, 10, 2], 1, 0⟩,
  ⟨1, 1, [2, 14, 14, 1, 14, 13, 10, 20, 6, 16, 21, 13, 15, 4], [9, 4, 16, 2, 21, 11, 13, 16, 15, 8, 22, 1, 1, 7, 21], 0, 0⟩,
  ⟨1, 0, [3, 18, 10, 14, 16, 6, 19, 15, 13, 13, 3, 9, 19, 19], [18, 17, 14, 11, 22, 13, 15, 22, 6, 2, 21, 6, 3, 21, 21], 0, 0⟩,
  ⟨1, 1, [7, 4, 3, 10, 18, 22, 7, 7, 4, 20, 5, 5, 16, 4], [13, 18, 12, 3, 8, 14, 9, 8, 15, 14, 8, 4, 5, 14], 0, 0⟩,
  ⟨1, 0, [12, 3, 19, 5, 3, 8, 8, 16, 10, 6, 7, 22, 18], [9, 13, 15, 1, 12, 8, 4, 4, 5, 19, 13, 21, 6, 5, 14], 0, 0⟩,
  ⟨1, 1, [12, 20, 16, 7, 3, 18, 15, 8, 7, 20, 19, 12], [13, 14, 14, 14, 18, 8, 20, 13, 20, 9, 6, 16, 1, 1, 16], 0, 0⟩,
  ⟨0, 0, [1, 9, 6, 0, 9, 16, 11, 15, 22, 13, 5, 11, 19, 3], [18, 20, 21, 0, 4, 6, 15, 21, 19, 21, 11, 5, 17, 21, 11], 0, 0⟩,
  ⟨2, 0, [13, 14, 15, 17, 4, 19, 12, 5, 9, 13, 19, 7, 19, 16], [16, 18, 18, 22, 8, 18, 20, 21, 3, 9, 15, 17, 19, 6, 5], 0, 0⟩]
private def rs16 : List (ResDivision (ZMod 23)) := [
  ⟨[16, 20], [15, 12, 3, 9, 2, 9, 3, 12, 15, 8, 6, 14, 7, 1], 0, 0⟩,
  ⟨[17, 15], [18, 18, 1, 17, 5, 20, 9, 5, 0, 1, 1, 20, 5], 0, 0⟩,
  ⟨[19, 14], [18, 16, 8, 17, 14, 19, 12, 21, 14, 12, 19, 11], 0, 0⟩,
  ⟨[17, 13], [11, 18, 2, 15, 6, 21, 18, 21, 18, 6, 5], 0, 0⟩,
  ⟨[3, 16], [8, 16, 13, 9, 9, 21, 13, 15, 15, 5], 0, 0⟩,
  ⟨[12, 1], [7, 2, 14, 9, 4, 13, 2, 12, 7], 0, 0⟩,
  ⟨[15, 4], [18, 4, 2, 2, 5, 17, 0, 11], 0, 0⟩,
  ⟨[22, 9], [2, 5, 3, 16, 14, 8, 10], 0, 0⟩,
  ⟨[12, 8], [17, 20, 18, 16, 8, 16], 0, 0⟩,
  ⟨[16, 15], [6, 5, 13, 19, 14], 0, 0⟩,
  ⟨[7, 11], [21, 11, 10, 16], 0, 0⟩,
  ⟨[1, 21], [8, 13, 2], 0, 0⟩,
  ⟨[22, 8], [6, 6], 0, 0⟩,
  ⟨[21, 8], [20], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good16 : criterion 16 23 := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  apply criterionFromTrace f16 df16 1 rs16 (7 : ZMod 23) t16
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 23)^((16-1)*(16-1-1)/2)*(7 : ZMod 23) = (16 : ZMod 23) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(4 : ZMod 23), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 5 := by omega
    interval_cases d
    · exact ⟨⟨32, [2, 5, 16, 19, 11, 10, 3, 19, 2, 17, 21, 18, 3, 2, 20], [2, 4, 16, 19, 11, 10, 3, 19, 2, 17, 21, 18, 3, 2, 20], [1, 3, 12, 3, 3, 21, 1, 19, 21, 6, 0, 1, 11, 1], [7, 4, 12, 21, 5, 15, 21, 16, 18, 12, 9, 12, 13, 10, 15], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨24, [21, 2, 16, 12, 20, 3, 14, 20, 18, 14, 12, 14, 11, 3, 1], [21, 1, 16, 12, 20, 3, 14, 20, 18, 14, 12, 14, 11, 3, 1], [19, 22, 13, 11, 13, 0, 1, 17, 11, 22, 9, 18, 6, 21], [14, 19, 11, 17, 9, 15, 15, 21, 4, 14, 5, 2, 17, 11, 21], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨16, [17, 17, 9, 5, 6, 9, 7, 22, 4, 20, 15, 17, 12, 8, 13], [17, 16, 9, 5, 6, 9, 7, 22, 4, 20, 15, 17, 12, 8, 13], [15, 18, 20, 17, 20, 13, 16, 21, 3, 9, 20, 10, 7, 21], [21, 13, 4, 8, 16, 12, 10, 9, 2, 3, 1, 8, 0, 6, 14], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨8, [14, 13, 4, 8, 18, 4, 6, 15, 20, 7, 12, 16, 14, 10, 2], [14, 12, 4, 8, 18, 4, 6, 15, 20, 7, 12, 16, 14, 10, 2], [7, 0, 7, 10, 18, 5, 3, 5, 2, 4, 10, 6, 19, 21], [0, 10, 7, 2, 7, 6, 22, 4, 20, 15, 10, 21, 0, 14, 22], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [16, 18, 18, 22, 8, 18, 20, 21, 3, 9, 15, 17, 19, 6, 5], [16, 17, 18, 22, 8, 18, 20, 21, 3, 9, 15, 17, 19, 6, 5], [8, 12, 14, 5, 13, 6, 6, 0, 2, 14, 3, 6], [8, 17, 9, 8, 4, 7, 6, 13, 10, 12, 3, 20, 15], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f17 : List (ZMod 41) := [29, 18, 11, 3, 19, 24, 15, 37, 32, 36, 6, 7, 33, 31, 14, 21, 1]
private def df17 : List (ZMod 41) := [18, 22, 9, 35, 38, 8, 13, 10, 37, 19, 36, 27, 34, 32, 28, 16]
private def t17 : List (Operation (ZMod 41)) := [
  ⟨1, 0, [], [0, 1], 15, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 14, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 12, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 8, 0⟩,
  ⟨3, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 7, 0⟩,
  ⟨1, 1, [1], [12, 23, 30, 38, 22, 17, 26, 4, 9, 5, 35, 34, 8, 10, 27, 20], 0, 0⟩,
  ⟨0, 0, [23, 18, 24, 14, 40, 38, 14, 40, 19, 1, 22, 18, 9, 19, 31], [10, 26, 17, 39, 25, 20, 12, 30, 36, 19, 29, 28, 12, 36, 5, 30], 0, 0⟩,
  ⟨2, 0, [32, 39, 28, 38, 18, 6, 31, 31, 30], [15, 15, 20, 1, 16, 33, 13, 16, 17, 19, 32, 35, 9, 13, 0, 16], 0, 0⟩,
  ⟨9, 0, [], [15, 15, 20, 1, 16, 33, 13, 16, 17, 19, 32, 35, 9, 13, 0, 16], 1, 0⟩,
  ⟨1, 1, [26, 6, 33, 28, 5, 15, 29, 31, 9, 33, 23, 1, 12, 36, 10], [4, 13, 7, 23, 1, 4, 20, 8, 14, 8, 33, 0, 10, 3, 36, 15], 0, 0⟩,
  ⟨0, 0, [4, 25, 33, 18, 32, 4, 11, 8, 38, 28, 15, 26, 38, 4, 20], [23, 4, 4, 29, 37, 9, 35, 17, 16, 16, 11, 22, 33, 24, 24, 30], 0, 0⟩,
  ⟨0, 0, [12, 21, 16, 0, 32, 5, 19, 23, 3, 7, 12, 19, 32, 6, 39], [17, 15, 5, 32, 22, 19, 18, 34, 22, 37, 25, 7, 30, 25, 39, 17], 0, 0⟩,
  ⟨3, 0, [26, 38, 15, 9, 10, 23, 15, 23, 3, 24, 19, 35, 13, 37, 26], [34, 17, 14, 9, 13, 11, 29, 27, 27, 22, 32, 26, 11, 31, 26, 28], 0, 0⟩,
  ⟨1, 1, [2, 16, 18, 16, 39, 17, 28, 27, 35, 38, 30, 10, 20, 13, 2], [26, 10, 14, 22, 30, 13, 34, 38, 24, 40, 3, 14, 18, 39, 20, 38], 0, 0⟩,
  ⟨0, 0, [4, 21, 37, 25, 35, 35, 29, 14, 17, 32, 24, 0, 10, 19, 9], [27, 3, 30, 36, 21, 22, 31, 30, 5, 32, 23, 20, 18, 8, 25, 18], 0, 0⟩,
  ⟨2, 0, [39, 23, 13, 9, 14, 16, 22, 16, 16, 40, 3, 17, 27, 14, 12], [33, 12, 24, 6, 29, 29, 23, 22, 7, 37, 15, 6, 10, 30, 18, 34], 0, 0⟩,
  ⟨17, 0, [], [33, 12, 24, 6, 29, 29, 23, 22, 7, 37, 15, 6, 10, 30, 18, 34], 1, 0⟩,
  ⟨1, 1, [19, 35, 35, 22, 31, 9, 37, 0, 23, 39, 20, 11, 2, 31, 8], [5, 9, 38, 0, 37, 37, 5, 31, 31, 34, 25, 23, 10, 15, 37, 12], 0, 0⟩,
  ⟨0, 0, [16, 7, 20, 20, 25, 11, 8, 0, 32, 0, 10, 16, 2, 37, 21], [12, 9, 30, 29, 20, 3, 7, 3, 34, 37, 33, 14, 21, 38, 27, 26], 0, 0⟩,
  ⟨0, 0, [23, 27, 34, 7, 18, 10, 5, 25, 6, 13, 10, 20, 6, 0, 20], [10, 3, 19, 14, 34, 27, 39, 35, 40, 9, 29, 33, 27, 10, 4, 8], 0, 0⟩,
  ⟨3, 0, [22, 39, 38, 17, 31, 27, 33, 24, 11, 14, 1, 8, 11, 21, 26], [20, 4, 5, 11, 19, 35, 7, 22, 17, 15, 38, 39, 6, 12, 26, 24], 0, 0⟩,
  ⟨1, 1, [9, 35, 39, 19, 6, 18, 37, 22, 33, 5, 5, 6, 2, 32, 23], [3, 31, 5, 0, 27, 13, 14, 16, 16, 10, 8, 26, 23, 5, 29, 30], 0, 0⟩,
  ⟨0, 0, [26, 4, 30, 23, 8, 13, 27, 8, 34, 17, 34, 15, 32, 19, 39], [34, 12, 9, 6, 17, 24, 37, 39, 38, 19, 0, 37, 23, 20, 35, 28], 0, 0⟩,
  ⟨2, 0, [1, 11, 27, 4, 20, 31, 18, 25, 24, 0, 40, 37, 25, 2, 16], [36, 39, 21, 28, 22, 27, 40, 38, 5, 26, 20, 3, 11, 1, 25, 34], 0, 0⟩,
  ⟨25, 0, [], [36, 39, 21, 28, 22, 27, 40, 38, 5, 26, 20, 3, 11, 1, 25, 34], 1, 0⟩,
  ⟨1, 1, [22, 38, 19, 23, 33, 18, 35, 17, 40, 30, 32, 2, 20, 15, 8], [2, 39, 39, 29, 6, 28, 40, 15, 4, 25, 22, 5, 8, 19, 13, 31], 0, 0⟩,
  ⟨0, 0, [11, 15, 9, 6, 24, 34, 15, 23, 21, 37, 18, 6, 20, 18, 18], [13, 15, 0, 0, 26, 3, 29, 5, 0, 9, 9, 32, 32, 21, 11, 35], 0, 0⟩,
  ⟨0, 0, [19, 17, 12, 31, 0, 33, 31, 26, 13, 6, 35, 30, 14, 14, 36], [28, 6, 18, 35, 25, 16, 18, 32, 4, 37, 32, 24, 21, 12, 29, 3], 0, 0⟩,
  ⟨3, 0, [23, 33, 19, 10, 34, 18, 6, 11, 27, 18, 27, 19, 23, 26, 20], [13, 19, 31, 4, 40, 9, 5, 25, 39, 15, 36, 18, 29, 34, 1, 15], 0, 0⟩,
  ⟨1, 1, [21, 26, 14, 30, 33, 7, 31, 40, 26, 30, 3, 38, 36, 26, 9], [11, 24, 21, 8, 16, 2, 27, 39, 24, 21, 10, 11, 40, 9, 31, 5], 0, 0⟩,
  ⟨0, 0, [6, 21, 16, 9, 20, 20, 37, 11, 24, 17, 36, 11, 9, 31, 25], [29, 16, 7, 17, 0, 10, 37, 14, 0, 34, 27, 15, 24, 19, 18, 28], 0, 0⟩,
  ⟨2, 0, [14, 36, 25, 32, 31, 19, 20, 15, 16, 27, 27, 33, 5, 6, 10], [12, 37, 13, 11, 9, 14, 40, 36, 2, 28, 8, 29, 25, 8, 5, 35], 0, 0⟩,
  ⟨33, 0, [], [12, 37, 13, 11, 9, 14, 40, 36, 2, 28, 8, 29, 25, 8, 5, 35], 1, 0⟩,
  ⟨1, 1, [30, 27, 21, 4, 37, 19, 12, 37, 36, 10, 37, 24, 38, 4, 36], [12, 16, 10, 17, 33, 2, 32, 26, 30, 19, 37, 28, 16, 31, 20, 23], 0, 0⟩,
  ⟨0, 0, [8, 3, 23, 2, 30, 11, 16, 21, 17, 23, 23, 23, 27, 20, 37], [35, 30, 15, 35, 34, 40, 31, 33, 37, 38, 18, 35, 14, 36, 4, 4], 0, 0⟩,
  ⟨0, 0, [23, 39, 37, 4, 20, 2, 30, 21, 17, 32, 25, 26, 27, 24, 16], [25, 22, 4, 20, 17, 6, 3, 19, 37, 16, 36, 32, 6, 18, 26, 9], 0, 0⟩,
  ⟨3, 0, [28, 2, 5, 20, 2, 24, 11, 16, 12, 18, 17, 21, 31, 39, 28], [21, 12, 1, 9, 1, 40, 32, 40, 8, 34, 31, 40, 35, 19, 20, 40], 0, 0⟩,
  ⟨1, 1, [14, 32, 32, 17, 20, 34, 2, 33, 25, 35, 3, 25, 11, 38, 40], [14, 2, 10, 0, 23, 29, 22, 16, 3, 11, 40, 37, 15, 36, 26, 33], 0, 0⟩,
  ⟨0, 0, [40, 9, 14, 24, 38, 9, 39, 22, 23, 27, 2, 15, 2, 3, 23], [20, 18, 14, 21, 32, 39, 8, 26, 3, 9, 17, 17, 9, 28, 22, 16], 0, 0⟩,
  ⟨2, 0, [1, 8, 37, 10, 15, 33, 0, 30, 40, 1, 9, 33, 8, 19, 25], [22, 40, 40, 6, 14, 11, 40, 3, 14, 26, 0, 35, 0, 19, 35, 25], 0, 0⟩]
private def rs17 : List (ResDivision (ZMod 41)) := [
  ⟨[39, 18], [24, 25, 2, 34, 39, 12, 20, 28, 8, 23, 23, 28, 25, 16, 27], 0, 0⟩,
  ⟨[31, 34], [12, 30, 40, 20, 10, 32, 10, 20, 26, 18, 17, 17, 29, 39], 0, 0⟩,
  ⟨[32, 7], [9, 6, 29, 16, 30, 25, 9, 15, 20, 3, 9, 21, 3], 0, 0⟩,
  ⟨[28, 13], [6, 32, 11, 15, 28, 8, 7, 16, 9, 2, 13, 9], 0, 0⟩,
  ⟨[14, 14], [7, 7, 1, 21, 2, 13, 4, 21, 39, 13, 4], 0, 0⟩,
  ⟨[19, 33], [37, 37, 7, 34, 35, 23, 35, 18, 10, 26], 0, 0⟩,
  ⟨[19, 38], [1, 30, 20, 11, 13, 9, 23, 30, 26], 0, 0⟩,
  ⟨[15, 1], [22, 37, 5, 13, 34, 39, 9, 37], 0, 0⟩,
  ⟨[24, 14], [6, 23, 38, 39, 40, 32, 40], 0, 0⟩,
  ⟨[37, 4], [5, 23, 24, 17, 38, 7], 0, 0⟩,
  ⟨[2, 35], [37, 7, 5, 26, 25], 0, 0⟩,
  ⟨[3, 38], [17, 31, 30, 36], 0, 0⟩,
  ⟨[14, 36], [4, 27, 27], 0, 0⟩,
  ⟨[18, 15], [27, 18], 0, 0⟩,
  ⟨[30, 22], [14], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good17 : criterion 17 41 := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  apply criterionFromTrace f17 df17 1 rs17 (17 : ZMod 41) t17
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 41)^((17-1)*(17-1-1)/2)*(17 : ZMod 41) = (17 : ZMod 41) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (17 : ZMod 41) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 5 := by omega
    interval_cases d
    · exact ⟨⟨32, [15, 15, 20, 1, 16, 33, 13, 16, 17, 19, 32, 35, 9, 13, 0, 16], [15, 14, 20, 1, 16, 33, 13, 16, 17, 19, 32, 35, 9, 13, 0, 16], [14, 30, 5, 30, 38, 16, 35, 4, 34, 11, 18, 13, 8, 38, 32], [8, 40, 38, 35, 15, 31, 16, 32, 27, 18, 18, 35, 5, 5, 29, 2], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨24, [33, 12, 24, 6, 29, 29, 23, 22, 7, 37, 15, 6, 10, 30, 18, 34], [33, 11, 24, 6, 29, 29, 23, 22, 7, 37, 15, 6, 10, 30, 18, 34], [6, 22, 5, 11, 15, 14, 35, 17, 32, 24, 34, 25, 19, 36, 21], [14, 8, 13, 20, 25, 7, 36, 36, 22, 24, 5, 7, 9, 0, 12, 38], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨16, [36, 39, 21, 28, 22, 27, 40, 38, 5, 26, 20, 3, 11, 1, 25, 34], [36, 38, 21, 28, 22, 27, 40, 38, 5, 26, 20, 3, 11, 1, 25, 34], [6, 18, 28, 28, 15, 28, 11, 22, 40, 32, 37, 31, 33, 30, 4], [6, 18, 20, 4, 16, 11, 14, 5, 0, 37, 10, 40, 21, 4, 21, 17], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨8, [12, 37, 13, 11, 9, 14, 40, 36, 2, 28, 8, 29, 25, 8, 5, 35], [12, 36, 13, 11, 9, 14, 40, 36, 2, 28, 8, 29, 25, 8, 5, 35], [36, 22, 21, 20, 5, 30, 33, 40, 26, 34, 37, 24, 31, 19, 38], [29, 27, 18, 6, 33, 7, 39, 40, 25, 13, 35, 4, 25, 33, 18, 21], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [22, 40, 40, 6, 14, 11, 40, 3, 14, 26, 0, 35, 0, 19, 35, 25], [22, 39, 40, 6, 14, 11, 40, 3, 14, 26, 0, 35, 0, 19, 35, 25], [1, 31, 28, 40, 22, 19, 35, 11, 18, 19, 33, 1, 36, 14, 24], [20, 23, 8, 0, 10, 39, 4, 18, 27, 29, 29, 1, 28, 6, 22, 19], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f18 : List (ZMod 67) := [41, 4, 21, 9, 24, 31, 28, 61, 47, 15, 42, 48, 56, 27, 17, 45, 34, 1]
private def df18 : List (ZMod 67) := [4, 42, 27, 29, 21, 34, 25, 41, 1, 18, 59, 2, 16, 37, 5, 8, 17]
private def t18 : List (Operation (ZMod 67)) := [
  ⟨1, 0, [], [0, 1], 16, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 15, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 14, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 13, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 9, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 1, 0⟩,
  ⟨0, 0, [52, 33, 7, 55, 65, 23, 62, 27, 12, 6, 54, 9, 53, 39, 33, 1], [12, 47, 30, 40, 46, 66, 28, 51, 23, 24, 15, 36, 17, 50, 54, 36, 37], 0, 0⟩,
  ⟨0, 0, [50, 10, 1, 24, 44, 55, 50, 11, 21, 56, 63, 4, 26, 66, 3, 29], [37, 49, 56, 55, 7, 23, 62, 64, 15, 47, 11, 16, 42, 37, 12, 6, 21], 0, 0⟩,
  ⟨5, 0, [24, 29, 21], [21, 55, 60, 66, 44, 35, 57, 28, 22, 6, 46, 10, 47, 14, 61, 46, 38], 0, 0⟩,
  ⟨10, 0, [], [21, 55, 60, 66, 44, 35, 57, 28, 22, 6, 46, 10, 47, 14, 61, 46, 38], 1, 0⟩,
  ⟨1, 1, [30, 6, 30, 50, 24, 2, 26, 21, 34, 42, 29, 66, 34, 15, 27, 37], [15, 1, 43, 39, 3, 0, 46, 43, 30, 36, 46, 5, 31, 17, 12, 54, 50], 0, 0⟩,
  ⟨1, 0, [61, 65, 59, 5, 41, 45, 12, 5, 61, 20, 46, 24, 2, 60, 52, 24], [25, 14, 42, 3, 56, 17, 53, 14, 7, 61, 43, 46, 8, 66, 9, 28, 63], 0, 0⟩,
  ⟨1, 1, [13, 9, 54, 24, 4, 56, 49, 46, 59, 25, 53, 54, 60, 24, 63, 21], [27, 11, 41, 18, 29, 42, 27, 52, 50, 41, 49, 37, 8, 47, 40, 38, 19], 0, 0⟩,
  ⟨0, 0, [50, 55, 6, 29, 59, 56, 6, 27, 32, 40, 4, 53, 1, 40, 24, 26], [19, 15, 15, 61, 24, 59, 66, 49, 49, 40, 21, 51, 18, 37, 3, 10, 9], 0, 0⟩,
  ⟨0, 0, [7, 33, 66, 25, 36, 6, 39, 29, 47, 41, 51, 34, 36, 7, 39, 14], [7, 60, 21, 53, 9, 63, 29, 1, 53, 49, 21, 4, 28, 66, 15, 36, 42], 0, 0⟩,
  ⟨0, 0, [9, 40, 56, 16, 11, 59, 27, 1, 43, 29, 5, 57, 29, 26, 65, 22], [15, 35, 43, 54, 37, 48, 33, 9, 46, 25, 38, 65, 21, 57, 2, 33, 26], 0, 0⟩,
  ⟨0, 0, [46, 58, 27, 42, 14, 53, 50, 64, 21, 47, 33, 5, 28, 33, 38, 6], [14, 29, 9, 29, 52, 23, 28, 31, 60, 43, 4, 61, 55, 57, 53, 20, 57], 0, 0⟩,
  ⟨5, 0, [26, 43, 27, 6, 34, 24, 8, 33, 1, 61, 55, 10, 50, 55, 22, 40], [21, 59, 64, 17, 26, 11, 59, 34, 65, 5, 46, 51, 51, 66, 35, 51, 37], 0, 0⟩,
  ⟨19, 0, [], [21, 59, 64, 17, 26, 11, 59, 34, 65, 5, 46, 51, 51, 66, 35, 51, 37], 1, 0⟩,
  ⟨1, 1, [57, 41, 22, 41, 10, 28, 38, 15, 23, 60, 34, 62, 46, 13, 41, 29], [47, 33, 20, 31, 66, 38, 7, 65, 21, 54, 43, 29, 44, 53, 54, 5, 15], 0, 0⟩,
  ⟨1, 0, [49, 13, 2, 42, 9, 9, 50, 43, 60, 58, 10, 27, 3, 29, 36, 19], [50, 57, 58, 20, 51, 29, 22, 31, 63, 48, 17, 12, 17, 28, 47, 44, 38], 0, 0⟩,
  ⟨1, 1, [40, 9, 59, 61, 66, 64, 65, 63, 30, 8, 2, 44, 21, 27, 4, 24], [33, 27, 9, 10, 3, 64, 34, 11, 66, 33, 33, 24, 30, 46, 36, 60, 4], 0, 0⟩,
  ⟨0, 0, [53, 11, 56, 24, 7, 51, 47, 21, 42, 63, 11, 23, 1, 51, 3, 16], [55, 47, 14, 34, 33, 1, 57, 26, 34, 32, 43, 29, 33, 28, 57, 37, 47], 0, 0⟩,
  ⟨0, 0, [13, 2, 46, 38, 37, 18, 7, 14, 31, 2, 45, 20, 31, 19, 62, 65], [13, 11, 41, 6, 37, 7, 9, 27, 65, 60, 16, 29, 3, 9, 14, 16, 5], 0, 0⟩,
  ⟨0, 0, [54, 14, 37, 4, 29, 43, 20, 7, 59, 7, 50, 6, 66, 18, 47, 25], [32, 32, 21, 33, 41, 63, 59, 14, 60, 16, 51, 55, 55, 21, 22, 34, 24], 0, 0⟩,
  ⟨0, 0, [9, 66, 21, 33, 34, 43, 15, 45, 46, 4, 57, 13, 32, 8, 4, 40], [52, 43, 49, 16, 55, 48, 56, 55, 59, 62, 40, 2, 56, 25, 9, 9, 48], 0, 0⟩,
  ⟨5, 0, [32, 2, 63, 45, 46, 16, 21, 63, 39, 36, 36, 48, 29, 7, 1, 15], [15, 13, 31, 10, 12, 47, 58, 66, 3, 5, 23, 50, 16, 65, 11, 22, 45], 0, 0⟩,
  ⟨28, 0, [], [15, 13, 31, 10, 12, 47, 58, 66, 3, 5, 23, 50, 16, 65, 11, 22, 45], 1, 0⟩,
  ⟨1, 1, [25, 37, 13, 54, 27, 13, 47, 10, 26, 40, 36, 0, 63, 64, 63, 15], [4, 46, 27, 49, 57, 60, 22, 62, 34, 3, 12, 29, 1, 20, 16, 47, 18], 0, 0⟩,
  ⟨1, 0, [2, 5, 45, 32, 40, 46, 3, 32, 5, 13, 27, 46, 45, 26, 29, 6], [45, 60, 24, 66, 31, 61, 9, 10, 16, 25, 40, 54, 29, 11, 21, 26, 11], 0, 0⟩,
  ⟨1, 1, [45, 40, 26, 48, 35, 19, 2, 35, 9, 48, 25, 61, 7, 36, 56, 56], [47, 22, 27, 28, 3, 35, 26, 16, 54, 18, 59, 56, 33, 15, 16, 29, 43], 0, 0⟩,
  ⟨0, 0, [10, 43, 0, 58, 2, 29, 44, 17, 26, 63, 7, 23, 29, 51, 62, 40], [57, 64, 27, 47, 29, 38, 29, 0, 19, 12, 61, 42, 1, 43, 22, 17, 53], 0, 0⟩,
  ⟨0, 0, [64, 55, 3, 7, 33, 40, 43, 33, 49, 13, 54, 32, 7, 51, 29, 62], [22, 28, 60, 17, 10, 39, 2, 56, 32, 9, 31, 25, 25, 35, 19, 25, 7], 0, 0⟩,
  ⟨0, 0, [34, 5, 49, 2, 17, 52, 59, 15, 65, 35, 27, 5, 56, 14, 24, 49], [28, 20, 11, 2, 52, 57, 17, 44, 43, 42, 66, 41, 11, 30, 33, 54, 62], 0, 0⟩,
  ⟨0, 0, [8, 59, 54, 62, 2, 42, 33, 33, 49, 8, 25, 6, 58, 12, 17, 25], [54, 9, 6, 34, 55, 0, 49, 1, 21, 60, 44, 16, 5, 21, 49, 21, 32], 0, 0⟩,
  ⟨5, 0, [32, 3, 37, 63, 49, 17, 29, 9, 42, 47, 51, 25, 60, 46, 16, 17], [46, 44, 39, 42, 12, 50, 49, 65, 3, 36, 53, 34, 61, 17, 30, 51, 24], 0, 0⟩,
  ⟨37, 0, [], [46, 44, 39, 42, 12, 50, 49, 65, 3, 36, 53, 34, 61, 17, 30, 51, 24], 1, 0⟩,
  ⟨1, 1, [2, 48, 25, 32, 53, 36, 16, 48, 18, 36, 54, 11, 53, 22, 16, 40], [24, 62, 44, 34, 0, 41, 27, 15, 20, 28, 28, 18, 9, 50, 49, 35, 35], 0, 0⟩,
  ⟨1, 0, [9, 53, 29, 29, 17, 66, 12, 2, 64, 0, 64, 12, 53, 49, 61, 36], [65, 24, 11, 5, 36, 0, 20, 26, 45, 20, 44, 13, 19, 7, 43, 22, 7], 0, 0⟩,
  ⟨1, 1, [19, 54, 29, 50, 5, 30, 8, 13, 13, 4, 48, 0, 23, 17, 62, 19], [65, 16, 65, 66, 42, 45, 13, 58, 24, 21, 22, 33, 51, 43, 60, 44, 9], 0, 0⟩,
  ⟨0, 0, [6, 60, 14, 51, 61, 35, 10, 42, 66, 65, 23, 47, 63, 17, 48, 14], [26, 65, 61, 30, 7, 16, 51, 4, 41, 20, 5, 48, 60, 0, 42, 50, 42], 0, 0⟩,
  ⟨0, 0, [28, 36, 38, 4, 49, 31, 50, 58, 38, 65, 4, 26, 59, 29, 35, 22], [64, 50, 15, 59, 12, 35, 33, 9, 17, 58, 49, 16, 35, 50, 53, 19, 44], 0, 0⟩,
  ⟨0, 0, [15, 2, 10, 50, 63, 11, 64, 43, 54, 50, 55, 5, 30, 30, 34, 60], [64, 27, 2, 18, 2, 2, 37, 12, 7, 8, 45, 51, 23, 23, 65, 44, 66], 0, 0⟩,
  ⟨0, 0, [54, 50, 24, 26, 22, 64, 25, 28, 11, 24, 61, 1, 52, 13, 12, 1], [6, 51, 7, 49, 53, 51, 30, 55, 14, 12, 18, 40, 34, 18, 50, 51, 4], 0, 0⟩,
  ⟨5, 0, [45, 0, 52, 16, 62, 6, 54, 59, 23, 37, 9, 35, 24, 1, 29, 28], [19, 63, 8, 62, 56, 16, 58, 1, 11, 1, 57, 30, 29, 21, 29, 45, 34], 0, 0⟩]
private def rs18 : List (ResDivision (ZMod 67)) := [
  ⟨[8, 4], [9, 54, 39, 4, 8, 10, 27, 35, 9, 1, 34, 64, 54, 2, 30, 28], 0, 0⟩,
  ⟨[21, 3], [16, 20, 51, 29, 42, 1, 31, 29, 42, 37, 12, 30, 30, 34, 39], 0, 0⟩,
  ⟨[36, 66], [36, 20, 32, 16, 66, 16, 51, 27, 0, 51, 41, 1, 9, 14], 0, 0⟩,
  ⟨[42, 65], [45, 56, 20, 24, 49, 64, 65, 2, 29, 39, 0, 3, 56], 0, 0⟩,
  ⟨[16, 17], [53, 34, 33, 29, 13, 35, 0, 29, 38, 6, 48, 20], 0, 0⟩,
  ⟨[41, 43], [16, 1, 19, 29, 11, 13, 34, 19, 38, 35, 52], 0, 0⟩,
  ⟨[19, 21], [17, 14, 53, 17, 66, 26, 19, 26, 56, 17], 0, 0⟩,
  ⟨[46, 7], [38, 42, 29, 15, 5, 30, 50, 30, 27], 0, 0⟩,
  ⟨[59, 18], [53, 1, 65, 17, 37, 42, 13, 36], 0, 0⟩,
  ⟨[55, 51], [4, 31, 21, 53, 51, 54, 7], 0, 0⟩,
  ⟨[62, 53], [6, 11, 1, 40, 29, 21], 0, 0⟩,
  ⟨[17, 45], [36, 43, 45, 65, 36], 0, 0⟩,
  ⟨[21, 62], [54, 25, 8, 39], 0, 0⟩,
  ⟨[25, 37], [26, 33, 59], 0, 0⟩,
  ⟨[26, 37], [48, 14], 0, 0⟩,
  ⟨[5, 9], [54], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good18 : criterion 18 67 := by
  let : Fact (Nat.Prime 67) := ⟨by decide⟩
  apply criterionFromTrace f18 df18 1 rs18 (56 : ZMod 67) t18
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 67)^((18-1)*(18-1-1)/2)*(56 : ZMod 67) = (56 : ZMod 67) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(18 : ZMod 67), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 5 := by omega
    interval_cases d
    · exact ⟨⟨36, [21, 55, 60, 66, 44, 35, 57, 28, 22, 6, 46, 10, 47, 14, 61, 46, 38], [21, 54, 60, 66, 44, 35, 57, 28, 22, 6, 46, 10, 47, 14, 61, 46, 38], [28, 57, 28, 18, 26, 11, 65, 48, 35, 6, 2, 62, 11, 23, 52, 64], [26, 37, 23, 32, 40, 2, 37, 24, 16, 46, 13, 13, 8, 11, 65, 23, 44], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨27, [21, 59, 64, 17, 26, 11, 59, 34, 65, 5, 46, 51, 51, 66, 35, 51, 37], [21, 58, 64, 17, 26, 11, 59, 34, 65, 5, 46, 51, 51, 66, 35, 51, 37], [57, 40, 53, 40, 56, 8, 50, 8, 25, 19, 10, 9, 58, 57, 37, 56], [22, 25, 32, 50, 17, 66, 49, 12, 66, 1, 52, 53, 1, 1, 56, 63, 16], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨18, [15, 13, 31, 10, 12, 47, 58, 66, 3, 5, 23, 50, 16, 65, 11, 22, 45], [15, 12, 31, 10, 12, 47, 58, 66, 3, 5, 23, 50, 16, 65, 11, 22, 45], [38, 65, 34, 4, 64, 56, 21, 3, 46, 4, 32, 24, 36, 31, 7, 8], [28, 18, 51, 55, 19, 2, 7, 15, 13, 34, 26, 32, 8, 18, 13, 57, 24], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨9, [46, 44, 39, 42, 12, 50, 49, 65, 3, 36, 53, 34, 61, 17, 30, 51, 24], [46, 43, 39, 42, 12, 50, 49, 65, 3, 36, 53, 34, 61, 17, 30, 51, 24], [29, 30, 15, 3, 28, 55, 33, 52, 24, 57, 32, 19, 18, 4, 51, 48], [55, 23, 31, 47, 48, 1, 19, 41, 4, 39, 56, 44, 17, 33, 14, 24, 2], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [19, 63, 8, 62, 56, 16, 58, 1, 11, 1, 57, 30, 29, 21, 29, 45, 34], [19, 62, 8, 62, 56, 16, 58, 1, 11, 1, 57, 30, 29, 21, 29, 45, 34], [26, 0, 38, 26, 44, 66, 16, 1, 26, 29, 31, 34, 16, 31, 66, 30], [35, 57, 44, 45, 24, 0, 61, 25, 3, 48, 32, 63, 13, 45, 26, 55, 60], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f19 : List (ZMod 131) := [69, 51, 54, 41, 35, 103, 121, 11, 12, 118, 102, 82, 75, 22, 105, 33, 44, 66, 1]
private def df19 : List (ZMod 131) := [51, 108, 123, 9, 122, 71, 77, 96, 14, 103, 116, 114, 24, 29, 102, 49, 74, 18]
private def t19 : List (Operation (ZMod 131)) := [
  ⟨1, 0, [], [0, 1], 17, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 16, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 1], 15, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 1], 14, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 10, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 2, 0⟩,
  ⟨0, 0, [16, 101, 82, 126, 40, 9, 5, 46, 111, 27, 38, 60, 120, 65, 1], [75, 75, 117, 9, 25, 68, 110, 108, 40, 33, 57, 102, 96, 29, 110, 57, 119, 59], 0, 0⟩,
  ⟨0, 0, [32, 69, 3, 55, 91, 40, 60, 110, 123, 41, 127, 29, 103, 88, 72, 53, 75], [11, 10, 36, 89, 92, 113, 76, 102, 20, 70, 19, 21, 32, 129, 51, 111, 63, 41], 0, 0⟩,
  ⟨0, 0, [108, 94, 115, 118, 60, 92, 92, 26, 87, 25, 83, 35, 88, 57, 119, 68, 109], [5, 16, 16, 127, 93, 60, 94, 104, 49, 1, 91, 90, 116, 37, 120, 52, 84, 44], 0, 0⟩,
  ⟨6, 0, [50, 62, 44], [87, 115, 10, 92, 29, 62, 37, 85, 4, 40, 129, 22, 41, 34, 1, 27, 79, 107], 0, 0⟩,
  ⟨11, 0, [], [87, 115, 10, 92, 29, 62, 37, 85, 4, 40, 129, 22, 41, 34, 1, 27, 79, 107], 1, 0⟩,
  ⟨1, 1, [7, 108, 119, 67, 71, 73, 29, 110, 16, 108, 80, 25, 36, 7, 112, 112, 52], [12, 18, 82, 56, 79, 0, 122, 93, 49, 80, 14, 114, 48, 50, 49, 59, 114, 96], 0, 0⟩,
  ⟨1, 0, [53, 50, 45, 96, 50, 2, 37, 115, 70, 12, 109, 20, 74, 81, 90, 105, 54], [7, 68, 21, 91, 15, 88, 30, 40, 94, 49, 130, 62, 120, 121, 30, 25, 57, 89], 0, 0⟩,
  ⟨1, 1, [67, 117, 125, 92, 37, 104, 21, 11, 18, 86, 2, 44, 104, 106, 36, 119, 46], [106, 77, 64, 62, 110, 85, 42, 17, 39, 3, 113, 30, 45, 84, 126, 51, 32, 9], 0, 0⟩,
  ⟨0, 0, [99, 62, 107, 23, 19, 114, 58, 117, 36, 74, 126, 10, 11, 72, 108, 77, 81], [82, 54, 69, 34, 32, 83, 128, 8, 78, 126, 40, 93, 74, 42, 24, 22, 6, 21], 0, 0⟩,
  ⟨0, 0, [99, 4, 11, 54, 86, 40, 124, 84, 74, 107, 2, 109, 31, 114, 44, 97, 48], [24, 125, 63, 12, 115, 124, 58, 76, 88, 28, 85, 30, 15, 122, 4, 122, 84, 80], 0, 0⟩,
  ⟨0, 0, [109, 130, 3, 52, 26, 78, 80, 44, 22, 112, 61, 65, 95, 86, 22, 22, 112], [129, 117, 31, 48, 46, 56, 54, 102, 17, 32, 59, 86, 118, 52, 30, 121, 115, 34], 0, 0⟩,
  ⟨0, 0, [126, 16, 113, 35, 8, 108, 84, 71, 59, 33, 33, 6, 4, 60, 111, 37, 108], [87, 124, 113, 59, 76, 5, 6, 115, 48, 96, 90, 43, 102, 3, 1, 20, 52, 2], 0, 0⟩,
  ⟨0, 0, [111, 90, 128, 126, 19, 93, 8, 111, 26, 60, 42, 15, 84, 85, 16, 75, 4], [41, 11, 33, 33, 61, 79, 124, 75, 0, 112, 37, 37, 130, 55, 93, 31, 53, 37], 0, 0⟩,
  ⟨6, 0, [108, 105, 130, 89, 32, 80, 46, 98, 28, 51, 94, 108, 72, 31, 81, 5, 18], [40, 68, 23, 74, 27, 126, 56, 109, 126, 120, 82, 36, 15, 44, 111, 95, 13, 33], 0, 0⟩,
  ⟨21, 0, [], [40, 68, 23, 74, 27, 126, 56, 109, 126, 120, 82, 36, 15, 44, 111, 95, 13, 33], 1, 0⟩,
  ⟨1, 1, [27, 73, 69, 84, 105, 7, 73, 63, 22, 38, 57, 22, 117, 57, 57, 117, 41], [130, 74, 59, 55, 110, 58, 101, 93, 112, 47, 75, 109, 38, 48, 90, 31, 109, 79], 0, 0⟩,
  ⟨1, 0, [16, 65, 118, 83, 32, 66, 38, 109, 59, 99, 75, 113, 6, 6, 47, 111, 118], [35, 80, 26, 51, 87, 101, 124, 35, 107, 107, 121, 26, 82, 118, 2, 103, 13, 91], 0, 0⟩,
  ⟨1, 1, [80, 31, 61, 128, 84, 3, 49, 33, 26, 62, 37, 110, 41, 124, 39, 19, 84], [114, 52, 95, 109, 96, 80, 122, 105, 48, 129, 127, 128, 95, 13, 49, 84, 73, 110], 0, 0⟩,
  ⟨0, 0, [40, 37, 86, 48, 69, 86, 80, 101, 41, 64, 95, 17, 101, 127, 55, 54, 48], [18, 58, 104, 78, 100, 45, 89, 3, 18, 84, 117, 66, 128, 114, 21, 33, 84, 21], 0, 0⟩,
  ⟨0, 0, [68, 100, 4, 43, 43, 63, 14, 84, 7, 65, 42, 89, 26, 75, 124, 98, 48], [86, 104, 25, 107, 80, 89, 123, 44, 45, 52, 56, 110, 128, 30, 61, 129, 72, 68], 0, 0⟩,
  ⟨0, 0, [8, 52, 66, 71, 70, 118, 4, 49, 81, 25, 99, 91, 53, 2, 111, 13, 39], [32, 6, 11, 20, 75, 27, 93, 32, 30, 45, 86, 116, 84, 86, 61, 48, 71, 112], 0, 0⟩,
  ⟨0, 0, [52, 59, 16, 53, 79, 71, 45, 9, 32, 89, 104, 91, 60, 59, 71, 69, 99], [56, 80, 107, 5, 26, 100, 48, 96, 129, 87, 26, 48, 48, 104, 62, 50, 117, 106], 0, 0⟩,
  ⟨0, 0, [43, 107, 72, 99, 80, 58, 11, 120, 81, 116, 92, 23, 90, 121, 34, 60, 101], [38, 39, 4, 29, 52, 129, 55, 14, 5, 21, 22, 118, 48, 36, 128, 103, 6, 96], 0, 0⟩,
  ⟨6, 0, [128, 38, 48, 122, 20, 45, 82, 96, 44, 14, 59, 62, 0, 77, 29, 46, 90], [96, 102, 77, 7, 119, 18, 93, 14, 27, 6, 41, 84, 90, 108, 84, 60, 3, 64], 0, 0⟩,
  ⟨31, 0, [], [96, 102, 77, 7, 119, 18, 93, 14, 27, 6, 41, 84, 90, 108, 84, 60, 3, 64], 1, 0⟩,
  ⟨1, 1, [119, 83, 24, 124, 27, 74, 53, 17, 99, 33, 44, 81, 109, 100, 38, 39, 35], [88, 59, 35, 7, 54, 9, 46, 3, 27, 10, 84, 77, 19, 68, 4, 59, 80, 17], 0, 0⟩,
  ⟨1, 0, [74, 37, 3, 65, 73, 103, 12, 87, 29, 10, 52, 103, 112, 97, 111, 42, 40], [67, 60, 108, 124, 45, 110, 14, 96, 46, 84, 23, 114, 52, 92, 78, 84, 114, 101], 0, 0⟩,
  ⟨1, 1, [7, 88, 129, 4, 66, 75, 57, 10, 4, 39, 55, 12, 45, 129, 68, 21, 27], [56, 25, 66, 18, 39, 31, 44, 85, 111, 106, 25, 40, 46, 92, 67, 91, 115, 16], 0, 0⟩,
  ⟨0, 0, [68, 20, 5, 40, 118, 75, 12, 103, 13, 90, 100, 54, 130, 38, 84, 15, 125], [16, 48, 98, 5, 33, 29, 88, 111, 123, 32, 42, 66, 14, 31, 72, 129, 110, 89], 0, 0⟩,
  ⟨0, 0, [25, 130, 51, 67, 60, 4, 104, 24, 33, 84, 122, 45, 43, 61, 104, 96, 61], [103, 68, 98, 63, 126, 41, 45, 102, 93, 129, 89, 5, 29, 62, 78, 10, 12, 58], 0, 0⟩,
  ⟨0, 0, [16, 88, 67, 88, 19, 83, 0, 45, 69, 95, 39, 58, 50, 105, 22, 103, 89], [73, 46, 34, 12, 20, 12, 77, 127, 32, 29, 54, 50, 40, 105, 4, 111, 128, 55], 0, 0⟩,
  ⟨0, 0, [42, 115, 53, 5, 34, 109, 6, 99, 82, 100, 13, 33, 28, 45, 69, 57, 12], [73, 45, 6, 57, 82, 79, 23, 92, 37, 120, 26, 51, 95, 130, 16, 2, 66, 11], 0, 0⟩,
  ⟨0, 0, [62, 22, 35, 102, 93, 40, 119, 1, 102, 127, 122, 15, 40, 53, 116, 16, 121], [3, 56, 77, 108, 33, 92, 104, 24, 5, 55, 31, 97, 114, 123, 109, 25, 22, 5], 0, 0⟩,
  ⟨6, 0, [92, 21, 3, 18, 70, 20, 77, 56, 123, 114, 4, 47, 101, 55, 74, 116, 112], [10, 18, 108, 54, 78, 99, 57, 2, 41, 46, 0, 35, 97, 72, 31, 118, 6, 114], 0, 0⟩,
  ⟨41, 0, [], [10, 18, 108, 54, 78, 99, 57, 2, 41, 46, 0, 35, 97, 72, 31, 118, 6, 114], 1, 0⟩,
  ⟨1, 1, [38, 116, 93, 128, 117, 115, 59, 95, 19, 116, 83, 127, 42, 57, 21, 110, 27], [98, 112, 20, 77, 70, 95, 64, 108, 69, 97, 72, 18, 26, 120, 122, 55, 26, 74], 0, 0⟩,
  ⟨1, 0, [89, 93, 66, 13, 99, 59, 62, 10, 44, 98, 113, 2, 100, 54, 44, 107, 52], [79, 50, 7, 82, 83, 116, 15, 125, 39, 122, 106, 112, 47, 76, 61, 126, 44, 104], 0, 0⟩,
  ⟨1, 1, [92, 107, 96, 87, 61, 36, 34, 63, 130, 68, 70, 107, 116, 130, 104, 62, 105], [112, 52, 70, 40, 106, 105, 102, 90, 61, 19, 54, 54, 53, 71, 68, 59, 40, 62], 0, 0⟩,
  ⟨0, 0, [62, 120, 27, 120, 117, 32, 3, 73, 64, 28, 71, 128, 32, 64, 46, 25, 45], [13, 75, 110, 50, 107, 41, 80, 7, 127, 17, 43, 64, 14, 59, 90, 21, 110, 13], 0, 0⟩,
  ⟨0, 0, [71, 119, 27, 34, 117, 98, 106, 6, 73, 71, 121, 25, 95, 15, 56, 90, 38], [117, 74, 125, 24, 85, 49, 51, 117, 90, 56, 73, 96, 29, 26, 5, 40, 95, 22], 0, 0⟩,
  ⟨0, 0, [47, 76, 5, 16, 55, 24, 74, 68, 9, 23, 95, 96, 84, 94, 96, 8, 91], [97, 112, 64, 89, 81, 116, 74, 24, 75, 40, 68, 31, 30, 100, 22, 23, 83, 130], 0, 0⟩,
  ⟨0, 0, [70, 113, 30, 101, 85, 77, 127, 80, 72, 72, 33, 84, 84, 77, 103, 30, 1], [125, 12, 116, 114, 115, 46, 67, 96, 113, 83, 77, 5, 47, 49, 81, 100, 114, 6], 0, 0⟩,
  ⟨0, 0, [55, 26, 90, 7, 88, 49, 84, 103, 69, 95, 4, 60, 6, 118, 16, 40, 36], [40, 104, 36, 20, 8, 57, 11, 18, 18, 80, 6, 53, 38, 41, 58, 124, 16, 119], 0, 0⟩,
  ⟨6, 0, [8, 58, 36, 84, 96, 45, 120, 54, 106, 115, 94, 116, 40, 48, 96, 57, 62], [119, 42, 92, 95, 56, 77, 81, 129, 11, 95, 124, 126, 26, 92, 115, 15, 31, 69], 0, 0⟩,
  ⟨51, 0, [], [119, 42, 92, 95, 56, 77, 81, 129, 11, 95, 124, 126, 26, 92, 115, 15, 31, 69], 1, 0⟩,
  ⟨1, 1, [10, 54, 99, 115, 2, 117, 2, 115, 59, 13, 64, 2, 114, 74, 4, 129, 45], [109, 127, 42, 11, 8, 20, 68, 25, 125, 129, 85, 129, 80, 30, 83, 14, 12, 130], 0, 0⟩,
  ⟨1, 0, [22, 126, 21, 47, 97, 88, 128, 94, 22, 111, 107, 59, 6, 59, 46, 111, 62], [56, 50, 31, 123, 82, 33, 53, 44, 71, 13, 46, 47, 120, 61, 56, 14, 69, 99], 0, 0⟩,
  ⟨1, 1, [119, 10, 51, 9, 67, 29, 73, 87, 36, 109, 53, 130, 20, 43, 117, 41, 1], [2, 98, 27, 102, 48, 76, 54, 94, 15, 87, 76, 80, 37, 96, 128, 7, 73, 57], 0, 0⟩,
  ⟨0, 0, [119, 89, 49, 44, 23, 17, 82, 66, 15, 124, 51, 118, 73, 79, 25, 82, 105], [46, 103, 82, 43, 72, 60, 68, 48, 27, 116, 28, 53, 122, 95, 93, 124, 70, 63], 0, 0⟩,
  ⟨0, 0, [17, 6, 106, 42, 33, 128, 130, 95, 19, 54, 112, 2, 101, 116, 96, 89, 39], [26, 73, 52, 126, 87, 61, 74, 98, 11, 29, 40, 20, 86, 33, 63, 87, 111, 53], 0, 0⟩,
  ⟨0, 0, [68, 124, 59, 85, 108, 127, 77, 117, 103, 15, 107, 72, 120, 35, 88, 78, 58], [45, 25, 123, 109, 43, 22, 56, 8, 45, 91, 66, 74, 48, 126, 31, 74, 29, 76], 0, 0⟩,
  ⟨0, 0, [27, 78, 52, 35, 39, 2, 0, 29, 17, 129, 126, 86, 87, 59, 59, 79, 12], [31, 76, 51, 72, 53, 27, 45, 116, 130, 62, 13, 61, 100, 81, 116, 96, 125, 36], 0, 0⟩,
  ⟨0, 0, [68, 75, 0, 87, 99, 111, 65, 120, 74, 107, 78, 124, 55, 40, 113, 99, 117], [68, 130, 0, 30, 108, 126, 26, 120, 88, 113, 14, 86, 22, 11, 47, 30, 31, 53], 0, 0⟩,
  ⟨6, 0, [82, 53, 4, 26, 2, 82, 76, 74, 63, 7, 24, 105, 52, 116, 53, 107, 7], [115, 90, 22, 88, 121, 15, 104, 96, 123, 9, 120, 56, 124, 81, 0, 104, 67, 47], 0, 0⟩]
private def rs19 : List (ResDivision (ZMod 131)) := [
  ⟨[56, 51], [95, 48, 103, 76, 80, 123, 48, 9, 96, 55, 12, 96, 122, 56, 119, 78, 82], 0, 0⟩,
  ⟨[78, 13], [108, 107, 111, 78, 99, 48, 105, 80, 7, 67, 37, 68, 2, 101, 48, 16], 0, 0⟩,
  ⟨[55, 87], [50, 94, 16, 15, 32, 5, 53, 98, 87, 84, 8, 80, 122, 91, 89], 0, 0⟩,
  ⟨[102, 62], [117, 126, 118, 45, 97, 43, 22, 29, 122, 122, 39, 58, 21, 23], 0, 0⟩,
  ⟨[71, 95], [127, 76, 104, 20, 5, 51, 39, 10, 67, 6, 59, 117, 64], 0, 0⟩,
  ⟨[100, 72], [124, 19, 97, 120, 122, 85, 48, 20, 38, 69, 126, 92], 0, 0⟩,
  ⟨[1, 126], [3, 22, 102, 123, 90, 52, 23, 99, 129, 127, 16], 0, 0⟩,
  ⟨[83, 104], [6, 108, 85, 1, 34, 33, 67, 22, 126, 85], 0, 0⟩,
  ⟨[118, 68], [81, 101, 20, 120, 71, 3, 91, 21, 9], 0, 0⟩,
  ⟨[89, 24], [2, 48, 73, 107, 5, 27, 18, 30], 0, 0⟩,
  ⟨[11, 92], [59, 44, 41, 87, 128, 32, 29], 0, 0⟩,
  ⟨[23, 123], [86, 32, 6, 6, 115, 53], 0, 0⟩,
  ⟨[105, 92], [68, 38, 4, 84, 77], 0, 0⟩,
  ⟨[64, 16], [57, 49, 59, 68], 0, 0⟩,
  ⟨[77, 57], [2, 90, 4], 0, 0⟩,
  ⟨[58, 17], [72, 35], 0, 0⟩,
  ⟨[85, 60], [39], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good19 : criterion 19 131 := by
  let : Fact (Nat.Prime 131) := ⟨by decide⟩
  apply criterionFromTrace f19 df19 1 rs19 (38 : ZMod 131) t19
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 131)^((19-1)*(19-1-1)/2)*(38 : ZMod 131) = (93 : ZMod 131) := by decide +kernel
    rw [hD]
    rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide)
      (by decide +kernel : (93 : ZMod 131) ≠ 0), ZMod.card]
    decide +kernel
  · intro d hpos hle
    have hbound : d ≤ 6 := by omega
    interval_cases d
    · exact ⟨⟨50, [87, 115, 10, 92, 29, 62, 37, 85, 4, 40, 129, 22, 41, 34, 1, 27, 79, 107], [87, 114, 10, 92, 29, 62, 37, 85, 4, 40, 129, 22, 41, 34, 1, 27, 79, 107], [120, 126, 71, 67, 24, 23, 76, 36, 96, 67, 20, 58, 12, 77, 88, 78, 23], [47, 59, 6, 120, 93, 117, 128, 55, 96, 14, 19, 17, 65, 39, 110, 0, 22, 70], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨40, [40, 68, 23, 74, 27, 126, 56, 109, 126, 120, 82, 36, 15, 44, 111, 95, 13, 33], [40, 67, 23, 74, 27, 126, 56, 109, 126, 120, 82, 36, 15, 44, 111, 95, 13, 33], [16, 39, 26, 57, 55, 22, 61, 60, 4, 110, 86, 128, 126, 9, 59, 49, 32], [44, 50, 89, 33, 64, 76, 38, 47, 4, 22, 113, 75, 37, 116, 98, 15, 23, 128], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨30, [96, 102, 77, 7, 119, 18, 93, 14, 27, 6, 41, 84, 90, 108, 84, 60, 3, 64], [96, 101, 77, 7, 119, 18, 93, 14, 27, 6, 41, 84, 90, 108, 84, 60, 3, 64], [113, 0, 39, 26, 55, 58, 96, 66, 65, 7, 108, 105, 117, 91, 91, 63, 54], [13, 60, 89, 5, 48, 117, 117, 11, 67, 27, 120, 106, 43, 29, 86, 80, 130, 95], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨20, [10, 18, 108, 54, 78, 99, 57, 2, 41, 46, 0, 35, 97, 72, 31, 118, 6, 114], [10, 17, 108, 54, 78, 99, 57, 2, 41, 46, 0, 35, 97, 72, 31, 118, 6, 114], [14, 76, 18, 53, 44, 117, 42, 20, 67, 121, 114, 21, 125, 98, 44, 23, 76], [5, 24, 21, 27, 14, 36, 62, 8, 130, 75, 46, 5, 40, 6, 89, 45, 66, 88], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨10, [119, 42, 92, 95, 56, 77, 81, 129, 11, 95, 124, 126, 26, 92, 115, 15, 31, 69], [119, 41, 92, 95, 56, 77, 81, 129, 11, 95, 124, 126, 26, 92, 115, 15, 31, 69], [88, 105, 41, 53, 62, 125, 23, 114, 130, 74, 126, 29, 129, 123, 18, 60, 38], [7, 116, 27, 25, 91, 81, 128, 70, 35, 106, 47, 101, 119, 23, 117, 106, 28, 67], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [115, 90, 22, 88, 121, 15, 104, 96, 123, 9, 120, 56, 124, 81, 0, 104, 67, 47], [115, 89, 22, 88, 121, 15, 104, 96, 123, 9, 120, 56, 124, 81, 0, 104, 67, 47], [129, 41, 97, 115, 1, 48, 16, 99, 95, 23, 25, 55, 66, 102, 15, 14, 60], [115, 109, 83, 101, 28, 80, 37, 64, 89, 62, 76, 23, 97, 76, 91, 31, 123, 18], 0, 0, 0, 0⟩, by decide +kernel⟩

private def f20 : List (ZMod 269) := [148, 85, 15, 95, 185, 18, 173, 207, 157, 49, 27, 30, 101, 77, 45, 54, 202, 90, 135, 1]
private def df20 : List (ZMod 269) := [85, 30, 16, 202, 90, 231, 104, 180, 172, 1, 61, 136, 194, 92, 3, 4, 185, 9, 19]
private def t20 : List (Operation (ZMod 269)) := [
  ⟨1, 0, [], [0, 1], 18, 0⟩,
  ⟨1, 1, [], [0, 0, 1], 17, 0⟩,
  ⟨0, 0, [], [0, 0, 0, 0, 1], 15, 0⟩,
  ⟨2, 0, [], [0, 0, 0, 0, 0, 1], 14, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 1], 11, 0⟩,
  ⟨1, 0, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 6, 0⟩,
  ⟨1, 1, [], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], 3, 0⟩,
  ⟨0, 0, [220, 191, 201, 254, 53, 248, 90, 67, 79, 161, 56, 112, 134, 1], [258, 107, 213, 106, 166, 156, 258, 239, 180, 69, 8, 232, 24, 197, 192, 52, 83, 254, 73], 0, 0⟩,
  ⟨0, 0, [174, 19, 69, 44, 121, 255, 73, 249, 214, 155, 81, 157, 45, 52, 23, 194, 122, 218], [193, 219, 127, 70, 191, 28, 1, 153, 32, 188, 266, 200, 219, 198, 128, 151, 12, 86, 186], 0, 0⟩,
  ⟨0, 0, [16, 175, 262, 125, 213, 200, 174, 25, 153, 141, 224, 3, 223, 12, 182, 244, 168, 164], [180, 246, 52, 71, 244, 2, 122, 148, 110, 1, 56, 8, 182, 178, 25, 11, 236, 168, 108], 0, 0⟩,
  ⟨0, 0, [130, 121, 74, 156, 167, 154, 253, 158, 100, 138, 189, 126, 211, 257, 95, 97, 59, 97], [248, 153, 97, 69, 4, 42, 39, 67, 39, 117, 208, 140, 29, 227, 141, 247, 251, 45, 117], 0, 0⟩,
  ⟨5, 0, [68, 215, 189, 184, 57, 197, 241, 126, 125, 12, 17, 121, 117], [158, 60, 77, 11, 71, 49, 241, 167, 55, 221, 246, 248, 258, 0, 216, 110, 148, 211, 204], 0, 0⟩,
  ⟨13, 0, [], [158, 60, 77, 11, 71, 49, 241, 167, 55, 221, 246, 248, 258, 0, 216, 110, 148, 211, 204], 1, 0⟩,
  ⟨1, 1, [174, 223, 253, 60, 116, 55, 252, 252, 190, 9, 247, 166, 194, 107, 111, 20, 182, 190], [19, 218, 127, 116, 12, 246, 150, 197, 142, 157, 5, 98, 31, 154, 14, 169, 34, 90, 252], 0, 0⟩,
  ⟨0, 0, [239, 91, 51, 165, 121, 199, 48, 260, 141, 227, 255, 130, 148, 12, 160, 223, 158, 20], [228, 56, 126, 230, 164, 60, 23, 57, 117, 217, 95, 145, 7, 239, 86, 222, 254, 84, 258], 0, 0⟩,
  ⟨2, 0, [123, 199, 102, 40, 57, 146, 81, 208, 265, 105, 89, 206, 48, 186, 68, 32, 66, 177], [66, 106, 243, 209, 163, 119, 106, 160, 248, 234, 160, 72, 91, 27, 77, 123, 45, 9, 198], 0, 0⟩,
  ⟨1, 1, [202, 242, 51, 223, 90, 116, 217, 249, 146, 177, 42, 180, 17, 35, 137, 73, 109, 121], [30, 257, 123, 191, 155, 216, 71, 49, 105, 247, 47, 230, 79, 246, 121, 211, 238, 142, 81], 0, 0⟩,
  ⟨1, 0, [198, 146, 138, 177, 256, 100, 143, 205, 20, 260, 39, 94, 77, 136, 108, 242, 113, 167], [114, 265, 121, 200, 15, 1, 248, 170, 215, 217, 223, 108, 187, 9, 16, 220, 99, 75, 265], 0, 0⟩,
  ⟨1, 1, [187, 112, 57, 183, 21, 167, 227, 176, 226, 217, 7, 109, 197, 79, 250, 67, 221, 105], [124, 165, 213, 174, 15, 169, 137, 94, 205, 69, 22, 111, 189, 254, 220, 103, 133, 23, 239], 0, 0⟩,
  ⟨0, 0, [198, 35, 221, 95, 157, 18, 219, 164, 131, 172, 30, 10, 156, 139, 244, 158, 53, 93], [60, 80, 239, 199, 186, 157, 210, 240, 86, 267, 116, 123, 198, 60, 157, 144, 229, 118, 38], 0, 0⟩,
  ⟨0, 0, [163, 219, 87, 31, 62, 27, 244, 112, 113, 40, 109, 95, 27, 180, 231, 3, 176, 99], [189, 186, 68, 163, 130, 232, 79, 164, 40, 83, 181, 55, 134, 27, 236, 44, 8, 151, 125], 0, 0⟩,
  ⟨0, 0, [165, 250, 247, 27, 142, 247, 169, 69, 259, 267, 239, 217, 182, 161, 144, 163, 213, 23], [3, 184, 19, 261, 22, 193, 38, 110, 263, 214, 203, 111, 258, 162, 102, 263, 227, 252, 25], 0, 0⟩,
  ⟨0, 0, [109, 132, 229, 169, 106, 92, 239, 152, 138, 5, 130, 265, 110, 74, 72, 19, 48, 87], [17, 10, 135, 166, 220, 212, 172, 97, 158, 2, 194, 103, 175, 235, 107, 38, 243, 236, 155], 0, 0⟩,
  ⟨5, 0, [11, 124, 148, 88, 112, 263, 214, 189, 165, 43, 156, 140, 92, 14, 196, 198, 231, 187], [41, 77, 131, 134, 225, 257, 9, 199, 136, 155, 159, 203, 138, 47, 90, 63, 118, 81, 28], 0, 0⟩,
  ⟨25, 0, [], [41, 77, 131, 134, 225, 257, 9, 199, 136, 155, 159, 203, 138, 47, 90, 63, 118, 81, 28], 1, 0⟩,
  ⟨1, 1, [28, 10, 177, 19, 204, 203, 172, 194, 259, 100, 127, 125, 168, 238, 2, 255, 109, 246], [227, 33, 234, 4, 53, 53, 135, 256, 234, 210, 124, 160, 120, 215, 215, 161, 180, 267, 87], 0, 0⟩,
  ⟨0, 0, [51, 1, 43, 201, 144, 11, 66, 142, 241, 19, 151, 120, 104, 14, 14, 134, 37, 37], [134, 8, 43, 248, 113, 98, 235, 139, 249, 230, 185, 13, 253, 211, 57, 259, 111, 218, 84], 0, 0⟩,
  ⟨2, 0, [147, 208, 255, 16, 205, 247, 26, 22, 265, 167, 215, 109, 111, 80, 170, 87, 165, 200], [147, 185, 237, 232, 162, 184, 72, 252, 59, 20, 238, 83, 18, 132, 170, 88, 238, 171, 31], 0, 0⟩,
  ⟨1, 1, [159, 217, 27, 126, 63, 219, 195, 216, 166, 191, 124, 98, 20, 259, 62, 197, 9, 62], [73, 91, 212, 142, 64, 217, 236, 231, 251, 90, 117, 94, 167, 164, 120, 184, 35, 59, 194], 0, 0⟩,
  ⟨1, 0, [52, 185, 42, 112, 86, 254, 238, 78, 40, 232, 83, 21, 147, 90, 68, 159, 254, 96], [76, 193, 77, 258, 192, 154, 69, 191, 214, 108, 111, 214, 18, 38, 254, 9, 84, 165, 2], 0, 0⟩,
  ⟨1, 1, [52, 122, 3, 210, 72, 154, 154, 96, 102, 30, 132, 42, 92, 188, 211, 237, 39, 245], [54, 225, 201, 229, 243, 72, 136, 16, 182, 254, 66, 72, 48, 142, 47, 188, 153, 205, 18], 0, 0⟩,
  ⟨0, 0, [156, 241, 231, 193, 130, 90, 9, 87, 168, 15, 93, 104, 152, 173, 180, 238, 224, 55], [3, 120, 256, 128, 13, 139, 6, 107, 158, 18, 242, 13, 244, 3, 10, 254, 214, 115, 109], 0, 0⟩,
  ⟨0, 0, [161, 263, 113, 117, 242, 5, 6, 136, 174, 51, 182, 252, 266, 76, 123, 196, 165, 45], [122, 28, 266, 176, 26, 8, 67, 41, 62, 207, 78, 87, 129, 118, 65, 200, 73, 44, 28], 0, 0⟩,
  ⟨0, 0, [261, 114, 53, 13, 158, 111, 201, 90, 236, 168, 52, 191, 112, 89, 117, 64, 189, 246], [197, 55, 123, 158, 136, 118, 4, 85, 241, 224, 131, 64, 144, 159, 202, 264, 0, 20, 17], 0, 0⟩,
  ⟨0, 0, [21, 223, 217, 18, 254, 65, 123, 245, 23, 217, 116, 225, 25, 48, 245, 148, 132, 20], [193, 62, 101, 106, 85, 136, 239, 92, 159, 105, 216, 83, 267, 237, 100, 189, 201, 195, 56], 0, 0⟩,
  ⟨5, 0, [130, 70, 41, 244, 162, 237, 200, 45, 121, 3, 231, 44, 205, 162, 134, 87, 159, 112], [1, 107, 91, 68, 149, 230, 153, 95, 30, 238, 200, 213, 14, 55, 178, 252, 2, 127, 39], 0, 0⟩,
  ⟨37, 0, [], [1, 107, 91, 68, 149, 230, 153, 95, 30, 238, 200, 213, 14, 55, 178, 252, 2, 127, 39], 1, 0⟩,
  ⟨1, 1, [50, 93, 197, 239, 247, 102, 54, 220, 52, 196, 155, 240, 39, 6, 70, 109, 134, 176], [133, 223, 182, 84, 96, 237, 35, 137, 179, 24, 223, 155, 117, 6, 48, 62, 84, 39, 42], 0, 0⟩,
  ⟨0, 0, [94, 153, 138, 0, 211, 189, 137, 82, 23, 115, 261, 117, 161, 54, 131, 67, 242, 150], [11, 170, 87, 130, 235, 76, 61, 196, 100, 190, 75, 240, 60, 152, 249, 63, 103, 96, 71], 0, 0⟩,
  ⟨2, 0, [258, 50, 39, 213, 183, 29, 265, 131, 139, 146, 10, 57, 90, 196, 181, 123, 213, 79], [25, 262, 6, 259, 222, 58, 36, 63, 31, 23, 177, 144, 262, 242, 4, 114, 121, 52, 62], 0, 0⟩,
  ⟨1, 1, [0, 118, 18, 36, 70, 189, 71, 121, 233, 162, 96, 132, 40, 63, 178, 40, 217, 199], [121, 264, 97, 140, 28, 191, 55, 83, 16, 93, 143, 28, 165, 97, 236, 127, 20, 33, 99], 0, 0⟩,
  ⟨1, 0, [154, 93, 255, 26, 43, 238, 149, 10, 108, 169, 15, 117, 219, 142, 201, 201, 90, 220], [139, 150, 154, 114, 86, 54, 89, 87, 217, 215, 33, 252, 57, 47, 23, 19, 67, 240, 128], 0, 0⟩,
  ⟨1, 1, [249, 124, 191, 19, 62, 208, 58, 55, 34, 209, 32, 207, 120, 165, 90, 91, 154, 117], [116, 161, 55, 184, 43, 73, 226, 62, 115, 144, 233, 10, 50, 243, 70, 223, 103, 94, 128], 0, 0⟩,
  ⟨0, 0, [107, 191, 183, 233, 230, 214, 0, 261, 70, 21, 16, 163, 216, 235, 210, 197, 1, 244], [41, 258, 213, 19, 46, 32, 150, 69, 28, 78, 226, 14, 53, 188, 144, 24, 70, 59, 68], 0, 0⟩,
  ⟨0, 0, [225, 129, 268, 63, 262, 252, 41, 102, 124, 141, 110, 191, 1, 35, 172, 175, 63, 51], [123, 155, 167, 100, 223, 192, 163, 248, 200, 28, 44, 229, 51, 5, 91, 75, 140, 115, 97], 0, 0⟩,
  ⟨0, 0, [33, 264, 30, 203, 190, 55, 216, 143, 240, 33, 175, 233, 55, 44, 242, 44, 255, 263], [23, 19, 72, 97, 153, 203, 97, 253, 12, 5, 100, 233, 137, 148, 1, 69, 136, 80, 93], 0, 0⟩,
  ⟨0, 0, [178, 80, 63, 182, 209, 119, 125, 232, 48, 207, 166, 120, 65, 73, 165, 65, 199, 41], [9, 266, 212, 106, 123, 111, 184, 157, 147, 69, 74, 181, 56, 263, 231, 159, 35, 122, 185], 0, 0⟩,
  ⟨5, 0, [228, 246, 161, 77, 51, 98, 224, 11, 59, 191, 35, 254, 182, 10, 212, 96, 25, 8], [56, 21, 0, 164, 159, 187, 108, 19, 199, 78, 29, 198, 63, 118, 54, 62, 51, 257, 153], 0, 0⟩,
  ⟨49, 0, [], [56, 21, 0, 164, 159, 187, 108, 19, 199, 78, 29, 198, 63, 118, 54, 62, 51, 257, 153], 1, 0⟩,
  ⟨1, 1, [197, 136, 143, 103, 92, 34, 91, 157, 224, 183, 132, 43, 262, 96, 24, 235, 91, 6], [73, 180, 1, 73, 42, 255, 186, 178, 33, 231, 110, 11, 98, 179, 97, 49, 79, 101, 226], 0, 0⟩,
  ⟨0, 0, [131, 180, 168, 100, 73, 59, 209, 41, 136, 188, 151, 196, 186, 26, 73, 176, 208, 235], [198, 72, 101, 149, 189, 43, 131, 261, 77, 260, 106, 7, 101, 116, 131, 116, 134, 28, 91], 0, 0⟩,
  ⟨2, 0, [100, 44, 205, 33, 155, 76, 64, 200, 237, 181, 36, 17, 164, 131, 41, 60, 131, 204], [54, 172, 102, 246, 123, 135, 255, 17, 42, 189, 116, 261, 240, 259, 197, 224, 40, 51, 224], 0, 0⟩,
  ⟨1, 1, [138, 131, 168, 87, 250, 248, 157, 82, 218, 90, 60, 13, 76, 11, 73, 257, 14, 211], [219, 84, 117, 113, 91, 111, 231, 176, 143, 263, 138, 113, 48, 65, 143, 42, 265, 149, 67], 0, 0⟩,
  ⟨1, 0, [200, 98, 236, 143, 205, 172, 12, 88, 11, 105, 257, 181, 212, 47, 157, 182, 237, 213], [249, 209, 74, 74, 148, 32, 20, 251, 89, 145, 249, 146, 55, 173, 173, 164, 261, 63, 195], 0, 0⟩,
  ⟨1, 1, [145, 148, 17, 97, 133, 60, 198, 71, 18, 24, 192, 115, 6, 44, 58, 122, 102, 185], [139, 142, 143, 232, 234, 250, 178, 80, 206, 166, 56, 117, 186, 73, 2, 260, 74, 162, 174], 0, 0⟩,
  ⟨0, 0, [259, 4, 16, 65, 87, 22, 66, 26, 194, 25, 227, 161, 18, 27, 50, 34, 81, 148], [88, 191, 63, 61, 256, 33, 232, 72, 72, 183, 128, 40, 211, 100, 174, 192, 107, 46, 202], 0, 0⟩,
  ⟨0, 0, [243, 249, 61, 84, 75, 88, 4, 85, 12, 237, 87, 16, 132, 235, 204, 13, 65, 185], [25, 50, 12, 49, 164, 230, 175, 194, 266, 81, 86, 71, 252, 150, 109, 55, 261, 32, 23], 0, 0⟩,
  ⟨0, 0, [264, 60, 37, 204, 51, 248, 136, 265, 263, 205, 119, 2, 127, 106, 77, 257, 266, 260], [20, 232, 131, 16, 242, 42, 71, 69, 155, 1, 30, 198, 121, 79, 225, 92, 170, 50, 6], 0, 0⟩,
  ⟨0, 0, [179, 223, 187, 257, 98, 207, 191, 183, 12, 126, 160, 145, 40, 198, 46, 202, 44, 36], [1, 66, 64, 55, 260, 185, 78, 219, 218, 26, 214, 200, 82, 249, 256, 185, 187, 146, 17], 0, 0⟩,
  ⟨5, 0, [204, 204, 208, 83, 96, 114, 67, 0, 112, 24, 113, 94, 211, 181, 138, 16, 42, 87], [185, 46, 140, 69, 196, 89, 76, 226, 148, 80, 109, 116, 238, 7, 216, 103, 174, 241, 181], 0, 0⟩,
  ⟨61, 0, [], [185, 46, 140, 69, 196, 89, 76, 226, 148, 80, 109, 116, 238, 7, 216, 103, 174, 241, 181], 1, 0⟩,
  ⟨1, 1, [139, 127, 29, 92, 207, 53, 126, 51, 100, 34, 126, 210, 215, 78, 213, 48, 249, 212], [203, 128, 160, 225, 8, 185, 201, 68, 145, 190, 185, 265, 189, 116, 219, 55, 85, 189, 109], 0, 0⟩,
  ⟨0, 0, [40, 70, 105, 123, 234, 163, 205, 118, 4, 103, 135, 188, 241, 187, 210, 223, 157, 45], [50, 10, 74, 263, 181, 30, 199, 143, 1, 50, 180, 190, 148, 146, 7, 49, 88, 96, 242], 0, 0⟩,
  ⟨2, 0, [4, 47, 45, 51, 167, 165, 160, 172, 242, 18, 156, 65, 259, 28, 190, 85, 266, 224], [50, 82, 213, 66, 29, 106, 228, 162, 195, 245, 216, 95, 178, 44, 144, 128, 37, 1, 223], 0, 0⟩,
  ⟨1, 1, [60, 94, 45, 86, 195, 129, 86, 113, 121, 21, 70, 145, 98, 163, 12, 203, 235, 191], [76, 11, 20, 82, 206, 99, 209, 54, 41, 236, 100, 135, 267, 26, 133, 238, 71, 265, 36], 0, 0⟩,
  ⟨1, 0, [72, 178, 171, 148, 37, 240, 244, 142, 233, 211, 136, 177, 82, 125, 162, 242, 241, 227], [138, 142, 244, 237, 263, 149, 252, 191, 82, 237, 180, 93, 130, 91, 261, 137, 7, 97, 159], 0, 0⟩,
  ⟨1, 1, [236, 12, 6, 21, 32, 85, 109, 155, 5, 217, 200, 212, 131, 70, 255, 53, 140, 220], [169, 11, 134, 136, 128, 207, 23, 266, 189, 259, 262, 90, 98, 93, 198, 179, 20, 204, 222], 0, 0⟩,
  ⟨0, 0, [194, 211, 194, 211, 209, 145, 34, 110, 255, 8, 227, 230, 59, 92, 197, 25, 29, 57], [118, 116, 160, 47, 78, 234, 30, 143, 266, 231, 92, 32, 153, 84, 164, 227, 111, 56, 90], 0, 0⟩,
  ⟨0, 0, [28, 104, 60, 210, 126, 160, 150, 143, 151, 242, 244, 223, 233, 242, 72, 185, 112, 30], [96, 189, 258, 11, 33, 90, 169, 158, 262, 19, 104, 102, 195, 9, 104, 43, 230, 123, 72], 0, 0⟩,
  ⟨0, 0, [46, 205, 228, 18, 76, 112, 223, 68, 220, 23, 174, 201, 239, 195, 237, 225, 56, 73], [256, 155, 42, 207, 57, 131, 17, 203, 106, 222, 27, 48, 216, 50, 268, 219, 134, 144, 206], 0, 0⟩,
  ⟨0, 0, [221, 156, 22, 203, 175, 154, 209, 136, 189, 214, 131, 236, 12, 97, 163, 152, 181, 203], [10, 96, 143, 2, 232, 128, 165, 235, 156, 136, 67, 159, 133, 133, 57, 25, 181, 5, 223], 0, 0⟩,
  ⟨5, 0, [213, 27, 180, 174, 5, 229, 5, 225, 181, 95, 25, 42, 185, 200, 149, 181, 259, 218], [253, 99, 179, 17, 94, 180, 93, 127, 231, 57, 268, 160, 124, 127, 107, 248, 172, 60, 154], 0, 0⟩]
private def rs20 : List (ResDivision (ZMod 269)) := [
  ⟨[250, 85], [149, 155, 190, 152, 58, 254, 268, 167, 230, 243, 25, 119, 28, 130, 83, 144, 149, 138], 0, 0⟩,
  ⟨[24, 236], [6, 151, 33, 134, 217, 84, 171, 174, 163, 145, 217, 257, 221, 48, 149, 94, 16], 0, 0⟩,
  ⟨[173, 244], [187, 6, 139, 122, 30, 24, 223, 164, 53, 215, 3, 88, 231, 41, 254, 250], 0, 0⟩,
  ⟨[106, 254], [90, 168, 184, 47, 212, 142, 27, 123, 233, 208, 165, 120, 189, 243, 202], 0, 0⟩,
  ⟨[106, 193], [62, 67, 128, 247, 229, 8, 83, 207, 36, 179, 204, 177, 77, 214], 0, 0⟩,
  ⟨[55, 11], [177, 105, 208, 118, 233, 142, 216, 199, 11, 189, 157, 246, 194], 0, 0⟩,
  ⟨[114, 198], [59, 126, 11, 218, 68, 94, 67, 120, 268, 127, 29, 227], 0, 0⟩,
  ⟨[220, 21], [109, 198, 253, 78, 63, 92, 180, 99, 132, 246, 256], 0, 0⟩,
  ⟨[156, 86], [2, 214, 5, 186, 210, 230, 121, 131, 214, 164], 0, 0⟩,
  ⟨[113, 264], [152, 236, 220, 67, 128, 169, 31, 158, 8], 0, 0⟩,
  ⟨[59, 155], [180, 121, 210, 62, 27, 9, 73, 261], 0, 0⟩,
  ⟨[72, 268], [104, 43, 16, 117, 129, 86, 164], 0, 0⟩,
  ⟨[63, 59], [84, 153, 162, 86, 61, 161], 0, 0⟩,
  ⟨[206, 128], [16, 6, 53, 132, 227], 0, 0⟩,
  ⟨[121, 41], [31, 116, 228, 233], 0, 0⟩,
  ⟨[198, 46], [65, 91, 145], 0, 0⟩,
  ⟨[13, 35], [262, 155], 0, 0⟩,
  ⟨[180, 53], [249], 0, 0⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem good20 : criterion 20 269 := by
  let : Fact (Nat.Prime 269) := ⟨by decide⟩
  apply criterionFromTrace f20 df20 1 rs20 (205 : ZMod 269) t20
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · have hD : (-1 : ZMod 269)^((20-1)*(20-1-1)/2)*(205 : ZMod 269) = (64 : ZMod 269) := by decide +kernel
    rw [hD]
    constructor
    · intro _; decide
    · intro _; exact ⟨(8 : ZMod 269), by decide +kernel⟩
  · intro d hpos hle
    have hbound : d ≤ 6 := by omega
    interval_cases d
    · exact ⟨⟨60, [158, 60, 77, 11, 71, 49, 241, 167, 55, 221, 246, 248, 258, 0, 216, 110, 148, 211, 204], [158, 59, 77, 11, 71, 49, 241, 167, 55, 221, 246, 248, 258, 0, 216, 110, 148, 211, 204], [194, 130, 145, 0, 141, 142, 8, 57, 11, 201, 170, 107, 213, 97, 89, 137, 162, 178], [163, 184, 122, 183, 96, 64, 224, 43, 28, 100, 97, 252, 145, 72, 16, 20, 192, 52, 109], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨48, [41, 77, 131, 134, 225, 257, 9, 199, 136, 155, 159, 203, 138, 47, 90, 63, 118, 81, 28], [41, 76, 131, 134, 225, 257, 9, 199, 136, 155, 159, 203, 138, 47, 90, 63, 118, 81, 28], [76, 142, 223, 121, 63, 65, 40, 120, 210, 16, 220, 57, 9, 238, 186, 35, 266, 195], [235, 123, 168, 173, 113, 188, 48, 229, 47, 167, 98, 68, 100, 91, 210, 223, 126, 22, 55], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨36, [1, 107, 91, 68, 149, 230, 153, 95, 30, 238, 200, 213, 14, 55, 178, 252, 2, 127, 39], [1, 106, 91, 68, 149, 230, 153, 95, 30, 238, 200, 213, 14, 55, 178, 252, 2, 127, 39], [64, 42, 168, 124, 31, 24, 244, 116, 195, 210, 117, 44, 51, 103, 60, 72, 12, 105], [58, 128, 57, 223, 219, 209, 11, 13, 165, 216, 110, 36, 31, 160, 245, 44, 184, 112, 251], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨24, [56, 21, 0, 164, 159, 187, 108, 19, 199, 78, 29, 198, 63, 118, 54, 62, 51, 257, 153], [56, 20, 0, 164, 159, 187, 108, 19, 199, 78, 29, 198, 63, 118, 54, 62, 51, 257, 153], [6, 67, 71, 7, 59, 116, 160, 215, 13, 2, 212, 262, 59, 65, 91, 130, 43, 213], [184, 34, 5, 219, 104, 27, 248, 197, 146, 253, 26, 11, 67, 158, 179, 241, 220, 136, 186], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨12, [185, 46, 140, 69, 196, 89, 76, 226, 148, 80, 109, 116, 238, 7, 216, 103, 174, 241, 181], [185, 45, 140, 69, 196, 89, 76, 226, 148, 80, 109, 116, 238, 7, 216, 103, 174, 241, 181], [93, 70, 25, 177, 18, 62, 128, 134, 145, 149, 163, 71, 101, 239, 126, 20, 229, 2], [198, 116, 187, 107, 158, 257, 157, 133, 125, 73, 167, 145, 242, 177, 37, 70, 264, 255, 55], 0, 0, 0, 0⟩, by decide +kernel⟩
    · exact ⟨⟨0, [253, 99, 179, 17, 94, 180, 93, 127, 231, 57, 268, 160, 124, 127, 107, 248, 172, 60, 154], [253, 98, 179, 17, 94, 180, 93, 127, 231, 57, 268, 160, 124, 127, 107, 248, 172, 60, 154], [228, 30, 12, 54, 28, 226, 184, 262, 159, 97, 203, 164, 210, 201, 235, 93, 22, 73], [127, 197, 109, 19, 63, 235, 225, 143, 186, 118, 151, 127, 28, 215, 258, 117, 137, 148, 121], 0, 0, 0, 0⟩, by decide +kernel⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem boundedHarmonic (n : ℕ) (hl : 1 < n) (hu : n ≤ 20) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n*(n-1) ∧ criterion n p := by
  interval_cases n
  · exact ⟨3, by decide, by decide, by decide, good2⟩
  · exact ⟨7, by decide, by decide, by decide, good3⟩
  · exact ⟨13, by decide, by decide, by decide, good4⟩
  · exact ⟨7, by decide, by decide, by decide, good5⟩
  · exact ⟨11, by decide, by decide, by decide, good6⟩
  · exact ⟨83, by decide, by decide, by decide, good7⟩
  · exact ⟨11, by decide, by decide, by decide, good8⟩
  · exact ⟨43, by decide, by decide, by decide, good9⟩
  · exact ⟨103, by decide, by decide, by decide, good10⟩
  · exact ⟨41, by decide, by decide, by decide, good11⟩
  · exact ⟨29, by decide, by decide, by decide, good12⟩
  · exact ⟨89, by decide, by decide, by decide, good13⟩
  · exact ⟨67, by decide, by decide, by decide, good14⟩
  · exact ⟨43, by decide, by decide, by decide, good15⟩
  · exact ⟨23, by decide, by decide, by decide, good16⟩
  · exact ⟨41, by decide, by decide, by decide, good17⟩
  · exact ⟨67, by decide, by decide, by decide, good18⟩
  · exact ⟨131, by decide, by decide, by decide, good19⟩
  · exact ⟨269, by decide, by decide, by decide, good20⟩

open OMA.S_oeis_a386827 Polynomial

/-- For even n, the odd-degree discriminant is a nonzero square. -/
def H1 : Prop := ∀ n : ℕ, 20 < n → Even n → ∃ p : ℕ,
  p.Prime ∧ n < p ∧ p < 2*n*(n-1) ∧
    let f := P n p
    let m := n-1
    let D := (-1 : ZMod p)^(m*(m-1)/2) * f.resultant f.derivative
    D ≠ 0 ∧ (IsSquare D ↔ Odd m) ∧
    ∀ d : ℕ, 0 < d → 3*d ≤ m → IsCoprime f (X^(p^d)-X)

/-- For odd n, the even-degree discriminant is a nonsquare. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → Odd n → ∃ p : ℕ,
  p.Prime ∧ n < p ∧ p < 2*n*(n-1) ∧
    let f := P n p
    let m := n-1
    let D := (-1 : ZMod p)^(m*(m-1)/2) * f.resultant f.derivative
    D ≠ 0 ∧ (IsSquare D ↔ Odd m) ∧
    ∀ d : ℕ, 0 < d → 3*d ≤ m → IsCoprime f (X^(p^d)-X)

theorem main : H1 → H2 → OMA.R_oeis_a386827_R1.H1 := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 20
  · exact boundedHarmonic n hn hsmall
  · by_cases hEven : Even n
    · exact h1 n (by omega) hEven
    · exact h2 n (by omega) (Nat.not_even_iff_odd.mp hEven)

end OMA.R_oeis_a386827_R1_H1_R1
