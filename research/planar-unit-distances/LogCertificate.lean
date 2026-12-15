import ExpCertificate

/-! One-sided certificates for logarithms of positive rational numbers.
A successful test at precision ticks implies the indicated real
inequality. Neither an accuracy assumption nor an approximation oracle
is required. -/

namespace OddLayers
namespace BinaryLog
open Real
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

abbrev lower_test (a b u : Nat) : Prop :=
  And (0 < a) (And (0 < b)
    (And (u < 2^70) (b * exp_integer true 70 u <= a*unitScale)))

abbrev upper_test (a b u : Nat) : Prop :=
  And (0 < a) (And (0 < b)
    (And (u < 2^70) (a * unitScale <= b * exp_integer false 70 u)))

theorem lower_correct {a b u : Nat} (h : lower_test a b u) :
    (u:Real)/ticks <= log ((a:Real)/b) := by
  have ha : (0:Real) < a := by exact_mod_cast h.1
  have hb : (0:Real) < b := by exact_mod_cast h.2.1
  have he := (exp_integer_bounds 70 u h.2.2.1).2
  have hz : (b:Real) * exp_integer true 70 u <= (a:Real)*unitScale := by
    exact_mod_cast h.2.2.2
  apply (Real.le_log_iff_exp_le (div_pos ha hb)).mpr
  apply le_of_mul_le_mul_right _ hb
  rw [show (a:Real)/b*b = a by field_simp]
  apply le_of_mul_le_mul_right _ unitScale_positive
  linarith only [hz, mul_le_mul_of_nonneg_left he hb.le]

theorem upper_correct {a b u : Nat} (h : upper_test a b u) :
    log ((a:Real)/b) <= (u:Real)/ticks := by
  have ha : (0:Real) < a := by exact_mod_cast h.1
  have hb : (0:Real) < b := by exact_mod_cast h.2.1
  have he := (exp_integer_bounds 70 u h.2.2.1).1
  have hz : (a:Real)*unitScale <= (b:Real) * exp_integer false 70 u := by
    exact_mod_cast h.2.2.2
  apply (Real.log_le_iff_le_exp (div_pos ha hb)).mpr
  apply le_of_mul_le_mul_right _ hb
  rw [show (a:Real)/b*b = a by field_simp]
  apply le_of_mul_le_mul_right _ unitScale_positive
  linarith only [hz, mul_le_mul_of_nonneg_left he hb.le]

#print axioms lower_correct
#print axioms upper_correct

end BinaryLog
end OddLayers
