import ShellMoment

/-! Rigorous upper point cost and lower edge and period costs from
the exact integer shell sums. The real quantities are left unrounded. -/

namespace OddLayers
namespace Shell
open Real BinaryLog
set_option autoImplicit false
set_option maxHeartbeats 2300000

structure Bounds where
  ql : Nat
  qu : Nat
  jl : Nat
  ju : Nat
  x : Nat
  z : Nat
  h : Nat

noncomputable def Grid.X (g : Grid) : Real :=
  g.k * log g.q + log (total g.marks) - momentX g.marks / total g.marks

noncomputable def Grid.Z (g : Grid) : Real :=
  g.k * log g.q + log (total g.marks) - 2 * momentZ g.marks / total g.marks

noncomputable def Grid.H (g : Grid) : Real := g.k * log g.q

abbrev accepted (g : Grid) (b : Bounds) : Prop :=
  And (g.marks.all Mark.accept = true)
  (And (lower_test g.q 1 b.ql)
  (And (upper_test g.q 1 b.qu)
  (And (lower_test (total g.marks) 1 b.jl)
  (And (upper_test (total g.marks) 1 b.ju)
  (And ((g.k*b.qu+b.ju)*total g.marks <= b.x*total g.marks + debitX g.marks)
  (And (b.z*total g.marks + 2*debitZ g.marks <= (g.k*b.ql+b.jl)*total g.marks)
    (b.h <= g.k*b.ql)))))))

structure bounded (g : Grid) (b : Bounds) : Prop where
  positive : 0 < total g.marks
  cells : forall m, Membership.mem g.marks m -> And (0 < m.mass) (0 < m.entry.w)
  point : g.X <= (b.x:Real)/ticks
  edge : (b.z:Real)/ticks <= g.Z
  period : (b.h:Real)/ticks <= g.H

theorem verify_grid {g : Grid} {b : Bounds} (ok : accepted g b) : bounded g b := by
  have ht : 0 < (ticks:Real) := by norm_num [ticks]
  have ql := lower_correct ok.2.1
  have qu := upper_correct ok.2.2.1
  have jl := lower_correct ok.2.2.2.1
  have ju := upper_correct ok.2.2.2.2.1
  have hJ : 0 < total g.marks := ok.2.2.2.1.1
  have hj : 0 < (total g.marks:Real) := by exact_mod_cast hJ
  simp only [Nat.cast_one,div_one] at ql qu jl ju
  field_simp at ql qu jl ju
  have hm := checked_moments g.marks ok.1
  have hv := ok.2.2.2.2.2
  have hk : 0 <= (g.k:Real) := by positivity
  have hkj := mul_nonneg hk hj.le
  refine bounded.mk hJ ?_ ?_ ?_ ?_
  . intro m h
    have hh := List.all_eq_true.mp ok.1 m h
    have hm' := of_decide_eq_true (show decide (And
      (lower_test m.mass m.volume m.entry.low)
      (upper_test m.entry.w 1 m.entry.high)) = true from hh)
    exact And.intro hm'.1.1 hm'.2.1
  . have a : ((g.k:Real)*b.qu+b.ju)*total g.marks <=
        (b.x:Real)*total g.marks + debitX g.marks := by exact_mod_cast hv.1
    unfold Grid.X
    field_simp
    linarith only [a,hm.1,mul_le_mul_of_nonneg_right qu hkj,
      mul_le_mul_of_nonneg_right ju hj.le]
  . have a : (b.z:Real)*total g.marks + 2*debitZ g.marks <=
        ((g.k:Real)*b.ql+b.jl)*total g.marks := by exact_mod_cast hv.2.1
    unfold Grid.Z
    field_simp
    linarith only [a,hm.2,mul_le_mul_of_nonneg_right ql hkj,
      mul_le_mul_of_nonneg_right jl hj.le]
  . have a : (b.h:Real) <= (g.k:Real)*b.ql := by exact_mod_cast hv.2.2
    unfold Grid.H
    field_simp
    linarith only [a,mul_le_mul_of_nonneg_left ql hk]

#print axioms verify_grid

end Shell
end OddLayers
