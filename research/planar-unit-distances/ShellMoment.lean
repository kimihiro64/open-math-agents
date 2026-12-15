import LogCertificate

/-! Integer matrix evaluator for the finite places. The grid is
half-open in both coordinates. Each entry contains the weight,
a lower logarithm certificate for the endpoint density and an
upper logarithm certificate for the weight. -/

namespace OddLayers
namespace Shell
open Real BinaryLog
set_option autoImplicit false
set_option maxHeartbeats 1300000

structure Entry where
  w : Nat
  low : Nat
  high : Nat

structure Grid where
  q : Nat
  k : Nat
  n : Nat
  rows : List (List Entry)

def Grid.read (g : Grid) (i j : Nat) : Entry :=
  (((g.rows[i]?).getD [])[j]?).getD (Entry.mk 0 0 0)

def shell_size (q i : Nat) : Nat :=
  if i = 0 then 1 else q^i - q^(i-1)

def shell_factor (q i r : Nat) : Nat :=
  if i = r then
    if i = 0 then 0 else i * shell_size q i - q^(i-1)
  else shell_size q (min i r)

def Grid.overlap (g : Grid) (i j : Nat) : Nat :=
  let a := shell_size g.q i
  let b := shell_size g.q j
  (g.k+1)*a*b*(g.read i j).w +
    ((List.range g.n).map fun r =>
      b*shell_factor g.q i r*(g.read r j).w +
      a*shell_factor g.q j r*(g.read i r).w).sum

structure Mark where
  entry : Entry
  mass : Nat
  volume : Nat

def Grid.atIndex (g : Grid) (i j : Nat) : Mark :=
  let e := g.read i j
  Mark.mk e (e.w*g.overlap i j) (shell_size g.q i * shell_size g.q j)

def Grid.marks (g : Grid) : List Mark :=
  (List.range g.n).flatMap fun i =>
    (List.range g.n).map fun j => g.atIndex i j

def Mark.accept (m : Mark) : Bool :=
  decide (And (lower_test m.mass m.volume m.entry.low)
    (upper_test m.entry.w 1 m.entry.high))

def total (ms : List Mark) := (ms.map Mark.mass).sum
def debitX (ms : List Mark) := (ms.map fun m => m.mass * m.entry.low).sum
def debitZ (ms : List Mark) := (ms.map fun m => m.mass * m.entry.high).sum

noncomputable def momentX (ms : List Mark) : Real :=
  (ms.map fun m => m.mass * log ((m.mass:Real)/m.volume)).sum

noncomputable def momentZ (ms : List Mark) : Real :=
  (ms.map fun m => m.mass * log m.entry.w).sum

theorem checked_moments (ms : List Mark) (h : ms.all Mark.accept = true) :
    And ((debitX ms:Real) <= ticks * momentX ms)
        ((ticks:Real) * momentZ ms <= debitZ ms) := by
  induction ms with
  | nil => simp [debitX, debitZ, momentX, momentZ]
  | cons m ms ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have htest := of_decide_eq_true (show decide (And
      (lower_test m.mass m.volume m.entry.low)
      (upper_test m.entry.w 1 m.entry.high)) = true from h.1)
    have hx := lower_correct htest.1
    have hz := upper_correct htest.2
    rw [Nat.cast_one, div_one] at hz
    have ht : 0 < (ticks:Real) := by norm_num [ticks]
    have h1 : (m.entry.low:Real) <= ticks * log ((m.mass:Real)/m.volume) := by
      field_simp at hx
      linarith only [hx]
    have h2 : (ticks:Real) * log m.entry.w <= m.entry.high := by
      field_simp at hz
      linarith only [hz]
    have hm : 0 <= (m.mass:Real) := by positivity
    have hprev := ih h.2
    simp only [debitX, debitZ, momentX, momentZ, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_mul] at hprev
    simp only [debitX, debitZ, momentX, momentZ, List.map_cons, List.sum_cons,
      Nat.cast_add, Nat.cast_mul]
    constructor
    . linarith only [hprev.1, mul_le_mul_of_nonneg_left h1 hm]
    . linarith only [hprev.2, mul_le_mul_of_nonneg_left h2 hm]

#print axioms checked_moments

end Shell
end OddLayers
