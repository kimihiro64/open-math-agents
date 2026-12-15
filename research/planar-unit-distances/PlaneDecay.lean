import PlaneCount

/-! Reserve one eighth of the exponential weight for the displacement
and a second eighth for either squared energy. The remaining exponent
on one of the spatial factors is 3/2, strictly above one. -/
namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem planeEnergy_domination {x y u C b : Real} (hb : 0 <= b) (he : b <= x+y)
    (hu : 2*abs u <= C+x+y) :
    b^2 * exp (-(x+y)) <= (256 * exp (C/8)) *
      (exp (-(1/4)*abs u) * (exp (-(3/2)*x) + exp (-(3/2)*y))) := by
  have h : b <= 16*exp ((x+y)/16) := by
    linarith only [he,Real.add_one_le_exp ((x+y)/16)]
  have hh : b^2 <= 256 * exp ((x+y)/8) := by
    rw [show (x+y)/8 = (x+y)/16 + (x+y)/16 by ring,Real.exp_add]
    nlinarith only [mul_self_le_mul_self hb h]
  have h1 : exp (-(3/4)*(x+y)) <= exp (-(3/2)*x) + exp (-(3/2)*y) := by
    rcases le_total x y with hx | hx
    . exact le_trans (Real.exp_le_exp.mpr (by linarith only [hx]))
        (le_add_of_nonneg_right (exp_pos _).le)
    . exact le_trans (Real.exp_le_exp.mpr (by linarith only [hx]))
        (le_add_of_nonneg_left (exp_pos _).le)
  calc
    _ <= (256 * exp ((x+y)/8)) * exp (-(x+y)) :=
      mul_le_mul_of_nonneg_right hh (exp_pos _).le
    _ <= (256 * exp (C/8)) * (exp (-(1/4)*abs u) * exp (-(3/4)*(x+y))) := by
      simp only [mul_assoc, <- Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      linarith only [hu]
    _ <= _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)
      (by positivity)

#print axioms planeEnergy_domination
end OddLayers
