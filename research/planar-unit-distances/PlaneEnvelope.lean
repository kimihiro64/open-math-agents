import PlaneFourier
import PlaneSmooth

/-! Fourier decay for the actual pair of complex coordinates with the
normalization used for counting lattice points. -/
namespace OddLayers
open Real UnitDistance MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem planeCounting_decay {L p : Real} (hL : 15/2 <= L)
    (hp : 1 < p) (hp2 : p <= 2) (w : Prod Complex Complex) :
    Norm.norm (integral volume (fun z : Prod Complex Complex =>
      (planePhase w.1 z.1 * planePhase w.2 z.2) * (powerOneCounting (exp (-L)) p z : Complex))) <=
      4 * integral volume (powerOneCounting (exp (-L)) p) *
        exp (-30*(Norm.norm w.1 + Norm.norm w.2)) := by
  let a := exp (-L)
  have ha : 0 < a := exp_pos _
  let f := fun u z : Complex => planePhase u z * (studentWeight a p z : Complex)
  have he : (fun z : Prod Complex Complex =>
      (planePhase w.1 z.1 * planePhase w.2 z.2) * (powerOneCounting (exp (-L)) p z : Complex)) =
      fun z => f w.1 z.1 * f w.2 z.2 := by
    funext z
    rw [planeCounting_product (exp_pos _),Complex.ofReal_mul]
    dsimp [f,a]
    ring
  have hf (u : Complex) : Norm.norm (integral volume (f u)) <=
      2*(Real.pi/(a*(p-1))) * exp (-30*Norm.norm u) :=
    planeCounting_fourier ha (planeShift_rate hL) hp hp2 u
  have ht := sub_pos.mpr hp
  rw [he,(powerOneCounting_mass (exp_pos _) hp).2,Measure.volume_eq_prod,
    integral_prod_mul,norm_mul,mul_add,Real.exp_add]
  refine le_trans (mul_le_mul (hf w.1) (hf w.2) (norm_nonneg _) (by positivity)) ?_
  unfold a
  exact le_of_eq (by ring)

#print axioms planeCounting_decay
end OddLayers
