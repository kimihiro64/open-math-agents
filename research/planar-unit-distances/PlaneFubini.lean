import KernelMean

/-! Positive Fubini transfer with an explicit integral in one direction.
This version also proves integrability of both the joint density and
the marginal in the other direction. -/

namespace OddLayers
open MeasureTheory Filter Function
set_option autoImplicit false

theorem positive_product_switch {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} [SFinite m] [SFinite n]
    {F : X -> Y -> Real} {G : X -> Real} {H : Y -> Real}
    (hf : Measurable (uncurry F))
    (ha : Filter.Eventually (fun x => And (Integrable (F x) n)
      (And (forall y, 0 <= F x y) (integral n (F x) = G x))) (ae m))
    (hb : Filter.Eventually (fun y => (integral m (fun x => F x y)) = H y) (ae n))
    (hg : Integrable G m) :
    And (Integrable (uncurry F) (m.prod n))
      (And (Integrable H n) (integral n H = integral m G)) := by
  have hu : Integrable (uncurry F) (m.prod n) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine And.intro (ha.mono fun _ h => h.1) (hg.congr ?_)
    apply ha.mono
    intro x hx
    rw [<- hx.2.2]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    exact (Real.norm_of_nonneg (hx.2.1 y)).symm
  refine And.intro hu (And.intro (hu.integral_prod_right.congr hb) ?_)
  rw [<- integral_congr_ae hb,<- integral_integral_swap hu]
  exact integral_congr_ae (ha.mono fun _ hx => hx.2.2)

#print axioms positive_product_switch
end OddLayers
