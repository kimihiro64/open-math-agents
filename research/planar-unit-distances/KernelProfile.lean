import KernelDistribution

/-! Profiles computed from the exact reduced integral. The identification
of this integral with the overlap on the two planes is a separate step. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1500000
attribute [local instance] powerOne_prob

theorem powerOneEnergy_gap {L : Real} (hL : 15/2 <= L) {x : Prod Real Real}
    (h : And (Membership.mem (Ioo (0 : Real) 1) x.1) (Membership.mem (Ioo (0 : Real) 1) x.2)) :
    abs (powerOneEnergy L x - powerOneSurrogate L x) <=
      2/1000000 + (1/1000000)*powerOneTarget x := by
  have hr := powerOneRadius_ge hL h
  have hp : 0 <= powerOneTarget x := add_nonneg (powerOneLog_pos h.1) (powerOneLog_pos h.2)
  have hx : powerOneSurrogate L x =
      chordPotential 0 + powerOneTarget x*powerOneRadius L x := by
    unfold powerOneSurrogate powerOneTarget powerOneMixed powerOneRadius
    ring
  have a := chordPotential_bounds hr
  have b := hyperMass_remainder hr
  have c := mul_le_mul_of_nonneg_left b.1 hp
  have d := mul_le_mul_of_nonneg_left b.2 hp
  rw [hx,abs_le]
  unfold powerOneEnergy powerOneOverlap
  constructor <;> linarith [a.1,a.2]

theorem powerOneEnergy_bounds {L : Real} (hL : 15/2 <= L) :
    And (Integrable (powerOneEnergy L) powerOnePairs)
      (abs (integral powerOnePairs (powerOneEnergy L) - (2*(L+2)+2)) <= 4/1000000) := by
  have g := powerOneSurrogate_mean L
  have c : Integrable (fun _ => (2/1000000 : Real)) powerOnePairs := integrable_const _
  have a := powerOneTarget_mean.1.const_mul (1/1000000 : Real)
  have h := kernel_sandwich (powerOneEnergy_measurable L) g.1 (c.fun_add a)
    (powerOne_pair_domain.mono (fun _ hx => powerOneEnergy_gap hL hx))
  refine And.intro h.1 ?_
  have ht := h.2
  rw [g.2,integral_add c a,integral_const,integral_const_mul,powerOneTarget_mean.2] at ht
  norm_num at ht
  norm_num
  exact ht

noncomputable def profile_mass (L : Real) : Real :=
  (Real.pi / exp (-L))^2 * integral powerOnePairs (powerOneOverlap L)

noncomputable def profile_energy (L : Real) : Real :=
  integral powerOnePairs (powerOneEnergy L) / integral powerOnePairs (powerOneOverlap L)

theorem unitProfile_bounds {B : Real} (hb : 19/2 <= B) :
    And (abs (profile_energy (B-2) - (2+2/B)) <= 3/1000000)
      (abs (log (profile_mass (B-2)) - (2*(log Real.pi+(B-2))+log B)) <= 1/1000000) := by
  let L := B-2
  have hL : 15/2 <= L := by unfold L; linarith
  have h := (powerOneOverlap_bounds hL).2
  have g := (powerOneEnergy_bounds hL).2
  have hid : L+2 = B := by unfold L; ring
  rw [hid] at h g
  have u := endpoint_profile_values hb h.1 h.2 g
  refine And.intro u.1 ?_
  have hr : 0 < integral powerOnePairs (powerOneOverlap (B-2)) :=
    lt_of_lt_of_le (by linarith : 0 < B) h.1
  have hp := div_pos Real.pi_pos (exp_pos (-(B-2)))
  unfold profile_mass
  rw [Real.log_mul (pow_pos hp 2).ne' hr.ne',Real.log_pow,
    Real.log_div Real.pi_pos.ne' (exp_pos _).ne',Real.log_exp]
  rw [Nat.cast_ofNat, sub_neg_eq_add, add_sub_add_left_eq_sub]
  exact u.2

noncomputable def powerOneProfile (B : Real) (hb : 19/2 <= B) (hu : B <= 15) :
    complex_profile B where
  energy := profile_energy (B-2)
  logI := log (profile_mass (B-2))
  lower := hb
  upper := hu
  he := (unitProfile_bounds hb).1
  hi := (unitProfile_bounds hb).2

#print axioms powerOneEnergy_bounds
#print axioms unitProfile_bounds
#print axioms powerOneProfile
end OddLayers
