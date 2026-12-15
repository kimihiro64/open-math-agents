import DensityCopies
import AllSizeReduction

/-! Reduce the graph stage to a uniform density estimate, allowing the
geometric model to produce a smaller set at the same density. -/

namespace OddLayers
open Real Filter UnitDistance.RelativeUnits
set_option autoImplicit false
set_option maxHeartbeats 2100000

def geometric_density_bound (x z : Real) : Prop :=
  exists U : Finset Complex, And (0 < U.card)
    (And ((U.card : Real) <= 2 * exp x) (exp (z-x)/8 <= UnitDistance.unitPairs U/U.card))

theorem density_achieves_window {x z : Real} (h : geometric_density_bound x z) :
    exists P Q : Finset Complex, And ((P.card : Real) + Q.card <= 4 * exp x)
      (exp z / 4 <= (ordered_unit_pairs P Q : Real)) := by
  refine Exists.elim h ?_
  intro U hu
  have hz : exp z / 4 <= UnitDistance.unitPairs U / U.card * (2*exp x) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hu.2.2 (by positivity))
    rw [Real.exp_sub]
    field_simp
    <;> linarith
  refine Exists.elim (replicated_density_cap U hu.1 hu.2.1 hz) ?_
  intro V hv
  exact Exists.intro V (Exists.intro V (And.intro (by linarith [hv.1]) hv.2))

def arithmetic_level_density {r u L U : Real} {D : Nat} (w : cost_band u L U)
    (A : arithmetic_level D r) : Prop :=
  let t := signatureRatio A.F
  forall a b c : Fin 6 -> Nat, (forall i, a i+b i+c i = level_multiplicities A i) ->
    8*(D : Real) < (w.H.abs_metric D 0).actual a b c ->
    geometric_density_bound
      ((w.X.abs_metric D (real_point_base t)).actual a b c + disc_slack*D + (D : Real)/160000)
      ((w.Z.abs_metric D (real_edge_base t)).actual a b c +
        3/2*disc_slack*D - 2*(D : Real)/160000)

theorem density_to_level {r u L U : Real} {D : Nat} (w : cost_band u L U)
    (A : arithmetic_level D r) (h : arithmetic_level_density w A) :
    arithmetic_level_emission w A :=
  fun a b c hm hh => density_achieves_window (h a b c hm hh)

theorem uniform_density_reduction
    (har : Filter.Eventually (fun k : Nat => And
      (Nonempty (arithmetic_level (2^k) 1))
      (Nonempty (arithmetic_level (3*2^k) 0))) atTop)
    (geom : Filter.Eventually (fun D : Nat => And
      (forall A : arithmetic_level D 1, arithmetic_level_density kernel_dyadic A)
      (forall A : arithmetic_level D 0, arithmetic_level_density kernel_cubic A)) atTop)
    (T : Real) :
    Filter.Eventually (fun n : Nat => exists S : Finset Complex, And (S.card = n)
      (T <= ((ordered_unit_pairs S S : Real) / 2) / ((n : Real) ^ (651 / 625 : Real)))) atTop := by
  refine unit_graph_reduction har (geom.mono ?_) T
  intro D h
  exact And.intro (fun A => density_to_level _ A (h.1 A)) (fun A => density_to_level _ A (h.2 A))

#print axioms density_achieves_window
#print axioms uniform_density_reduction
end OddLayers
