import PlaneLaw

/-! Product formula at a fixed displacement on the hyperbola. The
parameter d counts one shifted log moment in each coordinate. -/

namespace OddLayers
open Real MeasureTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable def pairedPlaneDensity (a b d u : Real) (w : Prod Complex Complex) :=
  planeEdgeDensity a (exp u) b d w.1 * planeEdgeDensity a (exp (-u)) 1 0 w.2 +
  planeEdgeDensity a (exp u) 1 0 w.1 * planeEdgeDensity a (exp (-u)) 0 d w.2

noncomputable def pairedFeynman (a b d : Real) (x : Prod Real Real) (u : Real) :=
  planeSliceIntegral a (exp u) b d x.1 * planeSliceIntegral a (exp (-u)) 1 0 x.2 +
  planeSliceIntegral a (exp u) 1 0 x.1 * planeSliceIntegral a (exp (-u)) 0 d x.2

theorem pairedPlaneDensity_integral {a b d : Real} (ha : 0 < a)
    (hb : 0 <= b) (hd : 0 <= d) (u : Real) :
    And (Integrable (pairedPlaneDensity a b d u) (volume.prod volume))
      (integral (volume.prod volume) (pairedPlaneDensity a b d u) =
        integral powerOnePairs (fun x => pairedFeynman a b d x u)) := by
  have m := feynman_plane_fixed_shift ha (exp u) hb hd
  have n := feynman_plane_fixed_shift ha (exp (-u)) zero_le_one (le_refl 0)
  have p := feynman_plane_fixed_shift ha (exp u) zero_le_one (le_refl 0)
  have q := feynman_plane_fixed_shift ha (exp (-u)) (le_refl 0) hd
  have im := planeSliceIntegral_integrable ha (exp u) hb hd
  have ii := planeSliceIntegral_integrable ha (exp (-u)) zero_le_one (le_refl 0)
  have ip := planeSliceIntegral_integrable ha (exp u) zero_le_one (le_refl 0)
  have iq := planeSliceIntegral_integrable ha (exp (-u)) (le_refl 0) hd
  refine And.intro ((m.1.mul_prod n.1).fun_add (p.1.mul_prod q.1)) ?_
  unfold pairedPlaneDensity pairedFeynman powerOnePairs
  rw [integral_add (m.1.mul_prod n.1) (p.1.mul_prod q.1),
    integral_add (im.mul_prod ii) (ip.mul_prod iq),
    integral_prod_mul,integral_prod_mul,integral_prod_mul,integral_prod_mul,
    m.2,n.2,p.2,q.2]

theorem pairedFeynman_nonneg {a b d : Real} (ha : 0 < a) (hb : 0 <= b)
    (hd : 0 <= d) {x : Prod Real Real}
    (h : And (Membership.mem (Ioo (0 : Real) 1) x.1) (Membership.mem (Ioo (0 : Real) 1) x.2))
    (u : Real) : 0 <= pairedFeynman a b d x u := by
  have hp : forall v B D t, 0 <= B -> 0 <= D -> Membership.mem (Ioo (0 : Real) 1) t ->
      0 <= planeSliceIntegral a v B D t := by
    intro v B D t hB hD ht
    have hC := planeGap_lower ha v ht
    have h1 := Real.log_nonneg hC
    have h2 := powerOneLog_pos ht
    have h3 := lt_of_lt_of_le zero_lt_one hC
    unfold planeSliceIntegral
    positivity
  exact add_nonneg (mul_nonneg (hp _ b d _ hb hd h.1)
    (hp _ 1 0 _ zero_le_one (le_refl 0) h.2)) (mul_nonneg
    (hp _ 1 0 _ zero_le_one (le_refl 0) h.1) (hp _ 0 d _ (le_refl 0) hd h.2))

theorem pairedPlaneDensity_nonneg {a b d : Real} (ha : 0 < a)
    (hb : 0 <= b) (hd : 0 <= d) (u : Real) (w : Prod Complex Complex) :
    0 <= pairedPlaneDensity a b d u w := by
  have hp : forall v B D z, 0 <= B -> 0 <= D -> 0 <= planeEdgeDensity a v B D z := by
    intro v B D z hB hD
    have h1 := Real.log_nonneg (planeBase_lower ha z)
    have h2 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha z)
    have h3 := lt_of_lt_of_le zero_lt_one (planeBase_lower ha (z+(v : Complex)))
    unfold planeEdgeDensity
    positivity
  exact add_nonneg (mul_nonneg (hp _ b d _ hb hd) (hp _ 1 0 _ zero_le_one (le_refl 0)))
    (mul_nonneg (hp _ 1 0 _ zero_le_one (le_refl 0)) (hp _ 0 d _ (le_refl 0) hd))

#print axioms pairedPlaneDensity_integral
#print axioms pairedFeynman_nonneg
#print axioms pairedPlaneDensity_nonneg
end OddLayers
