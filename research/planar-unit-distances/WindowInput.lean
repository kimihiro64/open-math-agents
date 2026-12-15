import WindowOverlap
import WindowModel

/-! Density form of the two-weight transfer for a labeled family of
displacements. No common power relation is imposed on the weights. -/
namespace OddLayers
open MeasureTheory UnitDistance Real
set_option autoImplicit false
set_option maxHeartbeats 3400000

theorem profile_density_lower
    {G H X Labels Torsion C : Type*}
    [AddGroup G] [Countable G] [Fintype Torsion]
    [Fintype Labels] [Fintype C] [Nonempty C] [DecidableEq C]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [AddAction G H] [MeasurableConstVAdd G H]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Labels] [MeasurableSingletonClass Labels]
    (nu : Measure H) [SFinite nu] [VAddInvariantMeasure G H nu] [nu.IsAddLeftInvariant] [nu.IsNegInvariant]
    (Q : Set H) (hQ : IsAddFundamentalDomain G Q nu)
    (hQfin : nu Q < Top.top) (hQ0 : Not (nu Q = 0))
    (L : AddSubgroup X) [Countable L]
    (mu : Measure X) [SFinite mu] [VAddInvariantMeasure L X mu]
    (P : Set X) (hP : IsAddFundamentalDomain L P mu) (hPfin : mu P < Top.top)
    (S : Set X) (hS : MeasurableSet S) (E P0 : X -> Real)
    (he : Measurable E) (hp : Measurable P0) (B : Real) (hb : forall x, E x <= P0 x + B)
    (step : Prod Labels H -> X) (hs : Measurable step)
    (A D x z : Real) (hA : 0 < A) (hD : 0 < D)
    (ha : Integrable (fun u => exp (-(P0 u))) (mu.restrict S))
    (ham : integral (mu.restrict S) (fun u => exp (-(P0 u))) = A)
    {Z m n V t d : Real} (hZ : 0 < Z)
    (hi : Integrable (fun z : Prod (Prod Labels H) X => exp (-(firstEnergy E z + secondEnergy E step z)))
      (supportedOverlapMeasure (Measure.count.prod nu) mu step S))
    (hz : integral (supportedOverlapMeasure (Measure.count.prod nu) mu step S)
      (fun z => exp (-(firstEnergy E z + secondEnergy E step z))) = Z)
    (ht : 0 < t) (hd : 0 < d) (hlarge : 8*V <= t^2*d)
    (h : sufficient_window_data (overlapLaw (supportedOverlapMeasure (Measure.count.prod nu) mu step S)
      (firstEnergy E) (secondEnergy E step) Z) (firstEnergy E) (secondEnergy E step) m V d)
    (k : sufficient_window_data (overlapLaw (supportedOverlapMeasure (Measure.count.prod nu) mu step S)
      (firstEnergy E) (secondEnergy E step) Z) (firstEnergy P0) (secondEnergy P0 step) n V d)
    (model : WeightedWindowModel (G := G) (Torsion := Torsion) (C := C) Q L mu
      (supportedWindow S P0 (n+t*d))
      (fun i u => mu (overlapSet (supportedWindow S P0 (n+t*d)) (step (i,u)))) (n+t*d))
    (hweighted : forall i h r, (model.vertices i (h,r)).sum
      (fun l : L => exp (-model.energy i h ((l : X) + r))) <= 2*A/D)
    (hX : A * exp (n+t*d) <= exp x * D)
    (hEdge : exp z * D <=
      2 * ((Fintype.card Torsion : Real) / ((Fintype.card C : Real) * (nu Q).toReal)) *
        Z * exp (2*(m-t*d))) :
    geometric_density_bound x z := by
  let W := supportedWindow S P0 (n+t*d)
  let phi : Labels -> H -> ENNReal := fun i u => mu (overlapSet W (step (i,u)))
  have hw : MeasurableSet W := measurableSet_supportedWindow hS hp _
  have hf := mixed_overlap_integrable (Measure.count.prod nu) mu step hs S hS E P0
    he hp (n+t*d) B hb hi
  have hc := overlap_density_cost (Measure.count.prod nu) mu step hs S hS E P0
    hp hZ hi hz ht hd hlarge h k hf
  have hsum := labeled_overlap_toReal nu mu W hw step hs hf
  have hsfin : Not (Finset.univ.sum (fun i : Labels => lintegral nu (phi i)) = Top.top) := by
    unfold phi
    rw [<- labeled_overlap_integral nu mu W hw step hs]
    exact hf
  have hfin : forall i, Not (lintegral nu (phi i) = Top.top) := by
    intro i
    exact ne_top_of_le_ne_top hsfin (Finset.single_le_sum
      (f := fun j : Labels => lintegral nu (phi j)) (fun _ _ => bot_le) (Finset.mem_univ i))
  have hphi : forall i, Measurable (phi i) := fun i =>
    (measurable_overlap_volume mu W hw step hs).comp (measurable_const.prodMk measurable_id)
  have hpos : 0 < (1/2)*Z*exp (2*(m-t*d)) := by positivity
  have hw0 := window_measure_ne_zero_of_overlap_pos (Measure.count.prod nu) mu W step
    (lt_of_lt_of_le hpos hc)
  have ha1 : Integrable (fun u => exp (-1 * P0 u)) (mu.restrict S) := by
    simpa only [neg_one_mul] using ha
  have hwfin := supported_energy_window_finite mu S P0 1 (n+t*d) zero_le_one hp ha1
  have hvol : (mu W).toReal <= A * exp (n+t*d) := by
    have hh := supported_energy_window_volume mu S P0 1 (n+t*d) zero_le_one hp ha1 hwfin
    rw [mul_comm A]
    simpa only [W, measureReal_def, one_mul, neg_one_mul, ham] using hh
  refine window_density_lower nu Q hQ hQfin hQ0 L mu P hP hPfin W phi (n+t*d) model
    hw0 hwfin hphi hfin A D _ x z hA hD hpos ?_ hvol hweighted hX ?_
  . exact hc.trans hsum.le
  . linarith only [hEdge]

#print axioms profile_density_lower
end OddLayers
