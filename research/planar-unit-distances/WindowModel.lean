import DensityTransfer
import UnitDistance.GeometryEnergy

/-! Specialize the geometric transfer to unit-pair density. The
counting energy is unrelated to the edge energy in the overlap bound. -/

namespace OddLayers
open MeasureTheory Real UnitDistance
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem window_density_lower
    {G H X Labels Torsion C : Type*}
    [AddGroup G] [Countable G] [Fintype Torsion]
    [Fintype Labels] [Fintype C] [Nonempty C] [DecidableEq C]
    [AddGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    [AddAction G H] [MeasurableConstVAdd G H]
    [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (nu : Measure H) [VAddInvariantMeasure G H nu] [nu.IsAddLeftInvariant] [nu.IsNegInvariant]
    (Q : Set H) (hQ : IsAddFundamentalDomain G Q nu)
    (hQfin : nu Q < Top.top) (hQ0 : Not (nu Q = 0))
    (L : AddSubgroup X) [Countable L]
    (mu : Measure X) [VAddInvariantMeasure L X mu]
    (P : Set X) (hP : IsAddFundamentalDomain L P mu) (hPfin : mu P < Top.top)
    (W : Set X) (phi : Labels -> H -> ENNReal) (T : Real)
    (model : WeightedWindowModel (G := G) (Torsion := Torsion) (C := C) Q L mu W phi T)
    (hbase0 : Not (mu W = 0)) (hbasefin : Not (mu W = Top.top))
    (hphi : forall i, Measurable (phi i))
    (hfin : forall i, Not (lintegral nu (phi i) = Top.top))
    (A D Z x z : Real) (hA : 0 < A) (hD : 0 < D) (hZ : 0 < Z)
    (hOverlap : Z <= Finset.univ.sum (fun i : Labels => (lintegral nu (phi i)).toReal))
    (hVolume : (mu W).toReal <= A * exp T)
    (hweighted : forall i h r, (model.vertices i (h,r)).sum
      (fun l : L => exp (-model.energy i h ((l : X) + r))) <= 2*A/D)
    (hX : A * exp T <= exp x * D)
    (hEdge : exp z * D <=
      4 * ((Fintype.card Torsion : Real) / ((Fintype.card C : Real) * (nu Q).toReal)) * Z) :
    geometric_density_bound x z := by
  have hw : forall i h r, (model.vertices i (h,r)).sum
      (fun l : L => exp (-1 * model.energy i h ((l : X) + r))) <= 2*A/D := by
    simpa only [neg_one_mul] using hweighted
  have hu := model.energy_transfer nu Q hQ hQfin hQ0 L mu P hP hPfin W phi T
    hbase0 hbasefin hphi hfin A D 1 0 Z hA hD zero_le_one le_rfl hZ hOverlap
    (by simpa only [one_mul] using hVolume) hw
  refine Exists.elim hu ?_
  intro U h
  simp only [one_mul, Real.rpow_zero, mul_one, add_zero, Real.rpow_one] at h
  generalize (Fintype.card Torsion : Real) / ((Fintype.card C : Real) * (nu Q).toReal) = R at hEdge h
  refine Exists.intro U (And.intro h.1 (And.intro ?_ (le_trans ?_ h.2.2)))
  . refine le_trans h.2.1 ?_
    field_simp
    linarith only [hX]
  . rw [Real.exp_sub]
    have hv := mul_le_mul_of_nonneg_left hX (Real.exp_pos z).le
    have he := mul_le_mul_of_nonneg_right hEdge (Real.exp_pos x).le
    field_simp
    linarith only [hv,he]

#print axioms window_density_lower
end OddLayers
