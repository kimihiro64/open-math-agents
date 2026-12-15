import WindowMass
import UnitDistance.GeometryEnergy

/-! One support with two energies. A single additive upper bound on
the edge energy relative to the counting energy ensures finiteness. -/
namespace OddLayers
open MeasureTheory UnitDistance Real
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {D X : Type*} [MeasurableSpace D]
  [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem mixed_overlap_integrable (sigma : Measure D) (mu : Measure X) [SFinite mu]
    (step : D -> X) (hs : Measurable step) (S : Set X) (hS : MeasurableSet S)
    (E P : X -> Real) (he : Measurable E) (hp : Measurable P) (T B : Real)
    (hb : forall x, E x <= P x + B)
    (hi : Integrable (fun z : Prod D X => exp (-(firstEnergy E z + secondEnergy E step z)))
      (supportedOverlapMeasure sigma mu step S)) :
    Not (supportedWindowOverlap sigma mu step S P T = Top.top) := by
  have hf := supported_energy_overlap_finite sigma mu step hs S hS E he (T+B) hi
  rw [supportedWindowOverlap_eq_pair_measure sigma mu step hs S hS E he] at hf
  rw [supportedWindowOverlap_eq_pair_measure sigma mu step hs S hS P hp]
  refine measure_ne_top_of_subset ?_ hf
  intro z hz
  have hf1 : P z.2 <= T := hz.1
  have hf2 : P (z.2 + step z.1) <= T := hz.2
  exact And.intro ((hb z.2).trans (by linarith only [hf1]))
    ((hb (z.2+step z.1)).trans (by linarith only [hf2]))

theorem overlap_density_cost (sigma : Measure D) (mu : Measure X) [SFinite mu]
    (step : D -> X) (hs : Measurable step) (S : Set X) (hS : MeasurableSet S)
    (E P : X -> Real) (hp : Measurable P)
    {Z m n V t d : Real} (hZ : 0 < Z)
    (hi : Integrable (fun z : Prod D X => exp (-(firstEnergy E z + secondEnergy E step z)))
      (supportedOverlapMeasure sigma mu step S))
    (hz : integral (supportedOverlapMeasure sigma mu step S)
      (fun z => exp (-(firstEnergy E z + secondEnergy E step z))) = Z)
    (ht : 0 < t) (hd : 0 < d) (hlarge : 8*V <= t^2*d)
    (h : sufficient_window_data (overlapLaw (supportedOverlapMeasure sigma mu step S)
      (firstEnergy E) (secondEnergy E step) Z) (firstEnergy E) (secondEnergy E step) m V d)
    (k : sufficient_window_data (overlapLaw (supportedOverlapMeasure sigma mu step S)
      (firstEnergy E) (secondEnergy E step) Z) (firstEnergy P) (secondEnergy P step) n V d)
    (hfin : Not (supportedWindowOverlap sigma mu step S P (n+t*d) = Top.top)) :
    1/2 * Z * exp (2*(m-t*d)) <= (supportedWindowOverlap sigma mu step S P (n+t*d)).toReal := by
  rw [supportedWindowOverlap_eq_pair_measure sigma mu step hs S hS P hp] at hfin
  rw [supportedWindowOverlap_eq_pair_measure sigma mu step hs S hS P hp]
  exact window_overlap_bound _ _ _ _ _ hZ hi hz ht hd hlarge h k hfin

#print axioms mixed_overlap_integrable
#print axioms overlap_density_cost
end OddLayers
