import ShiftedGoal
import Cubic41
import UnitDistance.Sqrt241.DyadicLink.Concrete

/-! The fixed allowance g is valid for both actual towers. Only the
proved upper bound on the base root discriminant is used. -/

namespace OddLayers
open Real Filter NumberField UnitDistance.NumberFieldAnalysis
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

noncomputable def disc_slack :=
  Witness.logRD - Real.log (rootDiscriminant towerDataV2.M)

theorem tower_disc_nonneg (F : Type) [Field F] [NumberField F] :
    0 <= Real.log (rootDiscriminant F) := by
  have h : 1 <= absoluteDiscriminant F := by
    unfold absoluteDiscriminant
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero F)))
  exact Real.log_nonneg (Real.one_le_rpow h (by positivity))

theorem disc_slack_bounds : And (0 <= disc_slack) (disc_slack <= 7) := by
  have h : Real.log (rootDiscriminant towerDataV2.M) <= Witness.logRD :=
    DyadicLink.log_rootDiscriminant_input_M
  unfold disc_slack
  refine And.intro (sub_nonneg.mpr h) ?_
  have a := shifted_discriminant_bounds.2
  unfold shifted_discriminant at a
  have b := Real.log_le_sub_one_of_pos Real.pi_pos
  have c := Real.pi_lt_d20
  have d := tower_disc_nonneg towerDataV2.M
  unfold Witness.logRD
  linarith only [a,b,c,d]

theorem tower_small_disc_log (j : Nat) :
    Real.log (rootDiscriminant (towerSmall towerDataV2 j)) = Witness.logRD-disc_slack := by
  rw [towerSmall_discriminant]
  unfold disc_slack
  ring

theorem tower41_all_sizes
    (hdy : Filter.Eventually (fun j : Nat =>
       family_discriminant_graphs kernel_dyadic disc_slack (2^(j+1))) atTop)
    (hcu : Filter.Eventually (fun j : Nat =>
       family_discriminant_graphs kernel_cubic disc_slack (3*2^j)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop :=
  all_sizes_of_tower_graphs disc_slack disc_slack_bounds.1 disc_slack_bounds.2 hdy hcu T

#print axioms tower_disc_nonneg
#print axioms disc_slack_bounds
#print axioms tower_small_disc_log
#print axioms tower41_all_sizes
end OddLayers
