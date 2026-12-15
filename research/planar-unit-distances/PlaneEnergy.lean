import PlaneCount

/-! One of the two complex displacements has modulus exp |u|.
Its two endpoint energies force exponential decay in |u|. -/

namespace OddLayers
open Real MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1900000

noncomputable def planeEnergy_cost (a : Real) (w : Prod Complex Complex) :=
  -log (powerOnePlane a w)

theorem planeEnergy_nonneg {a : Real} (ha : 0 < a) (w : Prod Complex Complex) :
    0 <= planeEnergy_cost a w :=
  neg_nonneg.mpr (Real.log_nonpos (powerOnePlane_pos ha w).le (powerOnePlane_le ha w))

theorem planeEnergy_coordinate {a : Real} (ha : 0 < a) (u : Real) (z : Complex) :
    2*u <= log (4/a) + log (planeBase a z) + log (planeBase a (z+exp u)) := by
  have ht : exp u <= Norm.norm (z+exp u) + Norm.norm z := by
    simpa only [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos u)]
      using norm_sub_le (z+(exp u : Complex)) z
  have hh : (exp u)^2 <= 2*((Norm.norm (z+exp u))^2+(Norm.norm z)^2) := by
    nlinarith only [sq_nonneg (Norm.norm (z+exp u)-Norm.norm z),
      mul_self_le_mul_self (exp_pos u).le ht]
  have h1 := planeBase_lower ha z
  have h2 := planeBase_lower ha (z+exp u)
  have hj : (exp u)^2*a <= 4*(planeBase a z * planeBase a (z+exp u)) := by
    have hq : a*((Norm.norm (z+exp u))^2+(Norm.norm z)^2) =
        planeBase a z + planeBase a (z+exp u) - 2 := by unfold planeBase; ring
    nlinarith only [mul_le_mul_of_nonneg_right hh ha.le,hq,
      mul_le_mul_of_nonneg_left h1 (zero_le_one.trans h2),
      mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
  apply Real.exp_le_exp.mp
  rw [two_mul, Real.exp_add, <- sq, Real.exp_add, Real.exp_add,
    Real.exp_log (by positivity : 0 < 4/a), Real.exp_log (lt_of_lt_of_le zero_lt_one h1),
    Real.exp_log (lt_of_lt_of_le zero_lt_one h2)]
  field_simp
  linarith only [hj]

theorem planeEnergy_step {a : Real} (ha : 0 < a) (u : Real) (w : Prod Complex Complex) :
    2*abs u <= log (4/a) + planeEnergy_cost a w + planeEnergy_cost a (w+powerOneStep u) := by
  unfold planeEnergy_cost
  rw [powerOnePlane_log ha,powerOnePlane_log ha]
  simp only [Prod.fst_add,Prod.snd_add,powerOneStep]
  rcases le_total 0 u with hu | hu
  . rw [abs_of_nonneg hu]
    linarith only [planeEnergy_coordinate ha u w.1,Real.log_nonneg (planeBase_lower ha w.2),
      Real.log_nonneg (planeBase_lower ha (w.2+exp (-u)))]
  . rw [abs_of_nonpos hu]
    linarith only [planeEnergy_coordinate ha (-u) w.2,Real.log_nonneg (planeBase_lower ha w.1),
      Real.log_nonneg (planeBase_lower ha (w.1+exp u))]

#print axioms planeEnergy_step
end OddLayers
