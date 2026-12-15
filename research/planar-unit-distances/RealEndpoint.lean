import EulerBlocks
import Mathlib.Analysis.Real.Pi.Bounds

/-! Signature error of the fixed Gaussian and the two-coordinate
Student profile. The calculation allows the weaker signature supplied
by the 65536-element conjugacy-class bound. -/

namespace OddLayers
open Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem real_block_log_bounds :
    And (1 <= log Real.pi) (And (log Real.pi <= 2)
      (And (8 <= log (1000*Real.pi)+1)
        (log (1000*Real.pi)+1+1/4000 <= 10))) := by
  have hp : 3 <= Real.pi := by linarith [Real.pi_gt_d2]
  have hq : Real.pi <= 4 := by linarith [Real.pi_lt_d2]
  have ha := Real.log_le_log (by norm_num : (0:Real)<2^11)
    (show (2:Real)^11 <= 1000*Real.pi by linarith)
  have hb := Real.log_le_log (by positivity : 0<1000*Real.pi)
    (show 1000*Real.pi <= 2^12 by linarith)
  have hc := Real.log_le_log Real.pi_pos (show Real.pi <= 2^2 by linarith)
  rw [log_pow] at ha hb hc
  norm_num at ha hb hc
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [Real.le_log_iff_exp_le Real.pi_pos]
    linarith [Real.exp_one_lt_d9]
  . linarith [Real.log_two_lt_d9]
  . linarith [Real.log_two_gt_d9]
  . linarith [Real.log_two_lt_d9]

theorem milder_signature_cost (theta L v p E I : Real)
    (ht : 65535/131072 <= theta) (hu : theta <= 1/2)
    (hl : 15/2 <= L) (hh : L <= 13)
    (hv : v = 2 + 2/(L+2)) (hp : p = 1 + 2/v)
    (he : abs (E-v) <= 3/1000000)
    (hi : abs (I-(2*(log Real.pi+L)+log (L+2))) <= 1/1000000) :
    And ((1-2*theta)*(log (1000*Real.pi)+1+1/4000) +
          theta*(2*(log Real.pi+L-log (p-1))+p*E)
        <= log Real.pi+L-log (p-1)+p*v/2+2/100000)
      (3/2*log Real.pi+L+log (L+2)/2+v-19/100000 <=
        (1-theta)*log Real.pi+(1-2*theta)*(log (1000*Real.pi)+1)+theta*(I+2*E)) := by
  have hL : 0 < L+2 := by linarith
  have hv2 : 2 <= v := by rw [hv]; exact le_add_of_nonneg_right (by positivity)
  have hv3 : v <= 3 := by
    rw [hv]
    have : 2/(L+2) <= 1 := (div_le_one hL).mpr (by linarith)
    linarith
  have hv0 : 0 < v := by linarith
  have hp1 : 1 < p := by rw [hp]; exact lt_add_of_pos_right _ (by positivity)
  have hp2 : p <= 2 := by
    have : 2/v <= 1 := (div_le_one hv0).mpr hv2
    linarith
  have hpv : p*v = v+2 := by rw [hp]; field_simp
  have hlog := Real.log_nonpos (show 0 <= p-1 by linarith) (show p-1 <= 1 by linarith)
  have hm : log (L+2) <= 4 := by
    have h := Real.log_le_log hL (show L+2 <= 2^4 by linarith)
    rw [log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have ha := real_block_log_bounds
  have he' := abs_le.mp he
  have hi' := abs_le.mp hi
  let X := 2*(log Real.pi+L-log (p-1))+p*v
  let Z := 2*(log Real.pi+L)+log (L+2)+2*v
  have hX : 20 <= X := by unfold X; linarith only [ha.1, hl, hpv, hv2, hlog]
  have hZ : Z <= 40 := by unfold Z; linarith only [ha.2.1, hh, hv3, hm]
  have ht0 : 0 <= theta := by linarith
  have hpE : p*E <= p*v+6/1000000 := by
    linarith only [mul_le_mul_of_nonneg_left he'.2 (by linarith : 0 <= p), hp2]
  have h0 : 0 <= 1-2*theta := by linarith
  constructor
  . have a := mul_le_mul_of_nonneg_left ha.2.2.2 h0
    have b := mul_le_mul_of_nonneg_left hpE ht0
    have c := mul_le_mul_of_nonneg_left hX h0
    unfold X at c
    linarith only [a,b,c,hu]
  . have a := mul_le_mul_of_nonneg_left ha.2.2.1 h0
    have b := mul_le_mul_of_nonneg_left he'.1 ht0
    have c := mul_le_mul_of_nonneg_left hi'.1 ht0
    have d := mul_le_mul_of_nonneg_left hZ h0
    have e := mul_nonneg h0 (le_trans zero_le_one ha.1)
    unfold Z at d
    linarith only [a,b,c,d,e,hu,ht]

#print axioms milder_signature_cost

end OddLayers
