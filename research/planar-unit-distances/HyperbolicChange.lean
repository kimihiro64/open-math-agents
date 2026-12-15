import KernelProducts
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Pull back the open unit interval by u -> 1/(1+x exp(2u)).
Use the absolute Jacobian because this map reverses orientation. -/

namespace OddLayers
open Real MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1300000

noncomputable def reciprocalGap (x u : Real) := 1+x*exp (2*u)
noncomputable def logisticSlice (x u : Real) := 1 / reciprocalGap x u

theorem reciprocalGap_positive {x : Real} (hx : 0 < x) (u : Real) :
    0 < reciprocalGap x u := by unfold reciprocalGap; positivity

theorem logisticSlice_mem {x : Real} (hx : 0 < x) (u : Real) :
    Membership.mem (Ioo (0 : Real) 1) (logisticSlice x u) := by
  have h := reciprocalGap_positive hx u
  refine And.intro (div_pos zero_lt_one h) ?_
  unfold logisticSlice
  apply lt_of_mul_lt_mul_right _ h.le
  rw [show 1/reciprocalGap x u * reciprocalGap x u = 1 by field_simp]
  unfold reciprocalGap
  linarith [mul_pos hx (exp_pos (2*u))]

theorem logisticSlice_injective {x : Real} (hx : 0 < x) :
    Function.Injective (logisticSlice x) := by
  intro u v h
  simp only [logisticSlice,one_div,inv_inj,reciprocalGap,add_right_inj] at h
  have he : exp (2*u) = exp (2*v) := by
    have ht := congrArg (fun t => t/x) h
    simpa [hx.ne',mul_comm] using ht
  linarith [Real.exp_injective he]

theorem logisticSlice_range {x : Real} (hx : 0 < x) :
    Set.image (logisticSlice x) Set.univ = Ioo (0 : Real) 1 := by
  apply Set.Subset.antisymm
  . rintro _ hh
    refine Exists.elim hh ?_
    intro t ht
    rw [<- ht.2]
    exact logisticSlice_mem hx t
  . intro s hs
    have hp := hs.1
    have hq := sub_pos.mpr hs.2
    have hi : 0 < (1-s)/(s*x) := by positivity
    refine Exists.intro (log ((1-s)/(s*x))/2) (And.intro (Set.mem_univ _) ?_)
    unfold logisticSlice reciprocalGap
    rw [show 2*(log ((1-s)/(s*x))/2) = log ((1-s)/(s*x)) by ring,Real.exp_log hi]
    rw [show 1+x*((1-s)/(s*x)) = 1/s by field_simp <;> ring,one_div_one_div]

theorem logisticSlice_derivative {x : Real} (hx : 0 < x) (u : Real) :
    HasDerivAt (logisticSlice x) (-(2*x*exp (2*u))/(reciprocalGap x u)^2) u := by
  have h := ((((hasDerivAt_id' u).const_mul 2).exp).const_mul x).const_add 1
  have hi := (hasDerivAt_const u (1 : Real)).div h (reciprocalGap_positive hx u).ne'
  refine HasDerivAt.congr_deriv hi ?_
  unfold reciprocalGap
  ring

theorem logisticSlice_transfer {x : Real} (hx : 0 < x) {g : Real -> Real}
    (hg : Integrable g powerOneMeasure) :
    And (Integrable (fun u => (2*x*exp (2*u))/(reciprocalGap x u)^2*g (logisticSlice x u)))
      (integral volume (fun u => (2*x*exp (2*u))/(reciprocalGap x u)^2*g (logisticSlice x u))
        = integral powerOneMeasure g) := by
  have h := fun u (_ : Membership.mem (Set.univ : Set Real) u) =>
    (logisticSlice_derivative hx u).hasDerivWithinAt (s := Set.univ)
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ h
    (logisticSlice_injective hx).injOn g
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ h
    (logisticSlice_injective hx).injOn g
  have hab : forall u, abs (-(2*x*exp (2*u))/(reciprocalGap x u)^2) =
      (2*x*exp (2*u))/(reciprocalGap x u)^2 := by
    intro u
    rw [abs_div,abs_neg,abs_of_pos (by positivity),abs_of_nonneg (sq_nonneg _)]
  simp only [logisticSlice_range hx,hab,smul_eq_mul,integrableOn_univ,Measure.restrict_univ] at hi he
  exact And.intro (hi.mp hg) he.symm

#print axioms logisticSlice_range
#print axioms logisticSlice_transfer
end OddLayers
