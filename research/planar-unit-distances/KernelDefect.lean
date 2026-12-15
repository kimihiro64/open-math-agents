import ScaledProfiles
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The two defects in the power-one overlap. The logarithmic
loss is dominated by the very same rational kernel as the mass. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def chordD (z t : Real) : Real := 1-t+z*t
noncomputable def hyperMass (r : Real) : Real := r/(1-exp (-(2*r)))

theorem neglog_chord {t : Real} (ht : 0 < t) : t*(-log t) <= 1-t := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  calc
    _ <= t*(Inv.inv t-1) := by simpa using mul_le_mul_of_nonneg_left h ht.le
    _ = _ := by field_simp

theorem hyperMass_remainder {r : Real} (hr : 8 <= r) :
    And (r <= hyperMass r) (hyperMass r <= r+1/1000000) := by
  have rp : 0 < r := by linarith
  have h16 : (8500000 : Real) <= exp 16 := by
    calc
      _ <= (2.718281828 : Real) ^ (16 : Nat) := by norm_num
      _ <= exp 1 ^ (16 : Nat) := by
        have h := Real.exp_one_gt_d9.le
        gcongr
        linarith
      _ = exp 16 := by rw [<- Real.exp_nat_mul]; norm_num
  have he : 1000000*r+1 <= exp (2*r) := by
    have h := Real.add_one_le_exp (2*r-16)
    have h' : 0 <= 2*r-16+1 := by linarith
    have h'' := mul_le_mul h16 h h' (exp_pos _).le
    rw [show exp 16 * exp (2*r-16) = exp (2*r) from
      (Real.exp_add _ _).symm.trans (by ring_nf)] at h''
    linarith
  have hp : 0 < exp (2*r)-1 := by linarith
  have hx : hyperMass r = r + r/(exp (2*r)-1) := by
    unfold hyperMass
    rw [Real.exp_neg]
    have hx : 0 < exp (2*r) := exp_pos _
    generalize exp (2*r) = d at hp hx
    rw [show 1-Inv.inv d = (d-1)/d by field_simp]
    field_simp [hp.ne']
    <;> ring
  rw [hx]
  constructor
  . exact le_add_of_nonneg_right (div_nonneg rp.le hp.le)
  . have hq : r/(exp (2*r)-1) <= 1/1000000 := by
      apply le_of_mul_le_mul_right _ hp
      have h1 : r/(exp (2*r)-1)*(exp (2*r)-1) = r := by
        generalize exp (2*r)-1 = d at hp
        field_simp
      rw [h1]
      linarith
    linarith

theorem chord_loss {z t : Real} (hz : 0 <= z) (ht : 0 < t) (ht' : t < 1) :
    And (0 <= (-log t)/(1-t) - (-log t)/chordD z t)
        ((-log t)/(1-t) - (-log t)/chordD z t <= z/chordD z t) := by
  have hu : 0 < 1-t := by linarith
  have hl : 0 <= -log t := neg_nonneg.mpr (log_nonpos ht.le ht'.le)
  have hd : 0 < chordD z t := add_pos_of_pos_of_nonneg hu (mul_nonneg hz ht.le)
  constructor
  . exact sub_nonneg.mpr (div_le_div_of_nonneg_left hl hu
      (le_add_of_nonneg_right (mul_nonneg hz ht.le)))
  . have h := mul_le_mul_of_nonneg_left (neglog_chord ht) hz
    field_simp
    unfold chordD
    linarith

theorem shift_radius_min {L t v : Real} (hL : 15/2 <= L) (ht : 0 < t)
    (ht' : t < 1) (hv : 0 < v) (hv' : v < 1) :
    8 <= L + (-log t + -log (1-t) + -log v + -log (1-v))/2 := by
  have f : forall x : Real, 0 < x -> x < 1 -> 1 <= -log x + -log (1-x) := by
    intro x hx hx'
    linarith [Real.log_le_sub_one_of_pos hx,Real.log_le_sub_one_of_pos (sub_pos.mpr hx')]
  linarith [f t ht ht',f v hv hv']

theorem endpoint_profile_values {B R N : Real} (hB : 19/2 <= B)
    (hl : B <= R) (hu : R <= B+1/1000000)
    (hn : abs (N-(2*B+2)) <= 4/1000000) :
    And (abs (N/R-(2+2/B)) <= 3/1000000) (abs (log R-log B) <= 1/1000000) := by
  have bp : 0 < B := by linarith
  have rp : 0 < R := by linarith
  constructor
  . have hq : 2/B <= 1 := by field_simp; linarith
    have hp : 0 <= 2/B := by positivity
    have hm := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hl) (by linarith : 0 <= 2+2/B)
    have hn' := mul_le_mul (by linarith : 2+2/B <= 3)
      (by linarith : R-B <= 1/1000000) (by linarith) (by norm_num)
    have hid : (2+2/B)*B = 2*B+2 := by field_simp
    have he : abs (N-(2+2/B)*R) <= 3/1000000*R := by
      rw [abs_le] at hn
      rw [abs_le]
      constructor <;> linarith
    rw [show N/R-(2+2/B) = (N-(2+2/B)*R)/R from by field_simp,
      abs_div, abs_of_pos rp]
    apply le_of_mul_le_mul_right _ rp
    rw [show abs (N-(2+2/B)*R)/R*R = abs (N-(2+2/B)*R) by field_simp]
    exact he
  . rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log bp hl)), <- Real.log_div rp.ne' bp.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos rp bp))
    field_simp
    linarith

#print axioms neglog_chord
#print axioms hyperMass_remainder
#print axioms chord_loss
#print axioms shift_radius_min
#print axioms endpoint_profile_values
end OddLayers
