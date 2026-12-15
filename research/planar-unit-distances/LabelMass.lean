import MixedIntegral
import UnitDistance.TensorMixedLabels

/-! Use the complete countable family of valuation labels, and
only then choose a finite subset carrying the required edge mass. -/
namespace OddLayers
open MeasureTheory UnitDistance UnitDistance.Witness Real Filter
set_option autoImplicit false
set_option maxHeartbeats 1900000

theorem finite_partial_mass {I : Type*} (f : I -> ENNReal)
    (hf : Not (tsum f = Top.top)) (z : Real) (hz : z < (tsum f).toReal) :
    exists s : Finset I, z < s.sum (fun i => (f i).toReal) := by
  have h := ENNReal.hasSum_toReal hf
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf)] at hz
  have ht : Tendsto (fun s : Finset I => s.sum (fun i => (f i).toReal)) atTop
      (nhds (tsum (fun i => (f i).toReal))) := h
  exact (ht.eventually (lt_mem_nhds hz)).exists

theorem allocated_label_integral {I H : Type*} [Fintype I] [MeasurableSpace H]
    {U : I -> Type*} [forall i, MeasurableSpace (U i)]
    (nu : Measure H) [SFinite nu] (a : forall i, U i)
    (f : Prod H (forall i, Prod Int (U i)) -> ENNReal) (hf : Measurable f) :
    lintegral (nu.prod (Measure.pi (fun i =>
      (Measure.count : Measure Int).prod (Measure.dirac (a i))))) f =
    tsum (fun n : I -> Int => lintegral nu (fun h => f (h,fun i => (n i,a i)))) := by
  have hi (i : I) : MeasurePreserving (fun n : Int => (n,a i))
      Measure.count ((Measure.count : Measure Int).prod (Measure.dirac (a i))) :=
    MeasurePreserving.mk (measurable_id.prodMk measurable_const) (Measure.prod_dirac _).symm
  have hpi := measurePreserving_pi (fun _ : I => (Measure.count : Measure Int))
    (fun i => (Measure.count : Measure Int).prod (Measure.dirac (a i))) hi
  rw [pi_int_count] at hpi
  have he := (MeasurePreserving.id nu).prod hpi
  let G := fun z : Prod H (I -> Int) => f (z.1,fun i => (z.2 i,a i))
  have hm : Measurable G := hf.comp he.measurable
  refine Eq.trans (he.lintegral_comp hf).symm ?_
  change lintegral (nu.prod Measure.count) G = _
  rw [lintegral_prod _ hm.aemeasurable]
  simp_rw [lintegral_count]
  exact lintegral_tsum (fun n => (hm.comp (measurable_id.prodMk
    (measurable_const (a := n)))).aemeasurable)

#print axioms finite_partial_mass
#print axioms allocated_label_integral
end OddLayers
