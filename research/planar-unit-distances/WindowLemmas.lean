import Allocation
import UnitTransfer
import Mathlib.Tactic.FieldSimp

/-! Interpolate absolute log costs and then round the block counts.
One common allocation serves all three inequalities. The geometric input
uses only feasible integer allocations, and only above the period cutoff. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 2100000

variable {I : Type} [Fintype I]

structure phase_metric (I : Type) where
  base : Real
  first : I -> Real
  second : I -> Real
  last : I -> Real

namespace phase_metric

noncomputable def low (q : phase_metric I) (m : I -> Nat) (r : I -> Real) :=
  q.base + low_cost m r q.first q.second

noncomputable def high (q : phase_metric I) (m : I -> Nat) :=
  q.base + high_cost m q.last

noncomputable def actual (q : phase_metric I) (a b c : I -> Nat) :=
  q.base + allocated_cost a b c q.first q.second q.last

noncomputable def loss (q : phase_metric I) :=
  allocation_error q.first q.second q.last

end phase_metric

structure phase_interval (I : Type) [Fintype I] (D L U : Real) where
  m : I -> Nat
  r : I -> Real
  hr : forall i, And (0 <= r i) (r i <= 1)
  X : phase_metric I
  Z : phase_metric I
  H : phase_metric I
  xlo : X.low m r <= L*D-D/20000
  xhi : X.high m <= U*D-D/20000
  zlo : 651/625*(L*D)+D/20000 <= Z.low m r
  zhi : 651/625*(U*D)+D/20000 <= Z.high m
  hlo : 9*D <= H.low m r
  hhi : 9*D <= H.high m
  dx : X.loss <= D/40000
  dz : Z.loss <= D/40000
  dh : H.loss <= D/40000

def phase_graph {D L U : Real} (q : phase_interval I D L U) : Prop :=
  forall a b c : I -> Nat, (forall i, a i+b i+c i = q.m i) ->
    8*D < q.H.actual a b c ->
    exists P Q : Finset Complex,
      And ((P.card : Real) + Q.card <= 4 * exp (q.X.actual a b c + D/160000))
          (exp (q.Z.actual a b c - 2*D/160000)/4 <= (ordered_unit_pairs P Q : Real))

theorem realized_window {D L U : Real} (q : phase_interval I D L U)
    (hgeom : phase_graph q) (hd : 0 < D) (hlu : L < U)
    (x : Real) (hl : L*D <= x) (hu : x <= U*D) : finite_window_bound D x := by
  let t := (x-L*D)/(U*D-L*D)
  have hp : 0 < U*D-L*D := sub_pos.mpr (mul_lt_mul_of_pos_right hlu hd)
  have ht : 0 <= t := div_nonneg (sub_nonneg.mpr hl) hp.le
  have ht' : t <= 1 := (div_le_one hp).mpr (by linarith)
  have he : (1-t)*(L*D)+t*(U*D) = x := by
    have hw : t * (U*D-L*D) = x-L*D := (eq_div_iff hp.ne').mp rfl
    linarith only [hw]
  refine Exists.elim (simultaneous_allocation q.m q.r q.hr t ht ht') ?_
  intro a ha
  refine Exists.elim ha ?_
  intro b hb
  refine Exists.elim hb ?_
  intro c hc
  have approx (w : phase_metric I) (hw : w.loss <= D/40000) :
      abs (w.actual a b c - ((1-t)*w.low q.m q.r + t*w.high q.m)) <= D/40000 := by
    have e := (hc.2 w.first w.second w.last).trans hw
    unfold phase_metric.actual phase_metric.low phase_metric.high
    convert e using 2
    ring
  have ht0 := sub_nonneg.mpr ht'
  have hx : q.X.actual a b c <= x-D/40000 := by
    linarith only [(abs_le.mp (approx q.X q.dx)).2, he,
      mul_le_mul_of_nonneg_left q.xlo ht0, mul_le_mul_of_nonneg_left q.xhi ht]
  have hz : 651/625*x+D/40000 <= q.Z.actual a b c := by
    linarith only [(abs_le.mp (approx q.Z q.dz)).1, he,
      mul_le_mul_of_nonneg_left q.zlo ht0, mul_le_mul_of_nonneg_left q.zhi ht]
  have hh : 8*D < q.H.actual a b c := by
    linarith only [(abs_le.mp (approx q.H q.dh)).1, hd,
      mul_le_mul_of_nonneg_left q.hlo ht0, mul_le_mul_of_nonneg_left q.hhi ht]
  refine Exists.elim (hgeom a b c hc.1 hh) ?_
  intro P hP
  refine Exists.elim hP ?_
  intro Q hQ
  refine Exists.intro P (Exists.intro Q (And.intro (hQ.1.trans ?_) (le_trans ?_ hQ.2)))
  . exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hx])) (by norm_num)
  . exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith only [hz])) (by norm_num)

#print axioms realized_window

end OddLayers
