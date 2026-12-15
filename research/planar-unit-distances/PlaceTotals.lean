import PlaceCosts

/-! Compute the complete logarithmic costs for a varying assignment
of complex parameters and the common Gaussian at real places. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness Shell
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem arch_log_costs (J : Type*) [Fintype J] {K : Type*} [Fintype K]
    (a : K -> PlanePick) :
    let L := fun j => (a j).L
    let p := fun j => (a j).pow
    And (0 < allocatedTensorOverlap J L)
      (And (log (allocatedTensorMass J L p) + allocatedTensorCountMean J L p =
        Fintype.card J*(log (1000*Real.pi)+1+1/4000) + Finset.univ.sum (fun j => (a j).X))
      (log (allocatedTensorOverlap J L) + 2*allocatedTensorMean J L =
        Fintype.card J*(log (1000*Real.pi)+1) + Finset.univ.sum (fun j => (a j).Z))) := by
  have hg : 0 < integral volume (complexGaussian (1/1000)) := by
    rw [complexGaussian_integral (by norm_num : (0:Real)<1/1000)]
    positivity
  have hv : 0 < realGaussian_overlap (1/2000) := by
    unfold realGaussian_overlap
    positivity
  have hm (j : K) := profile_mass_pos (a j).lower
  have h1 : 0 < Finset.univ.prod (fun _ : J => integral volume (complexGaussian (1/1000))) :=
    Finset.prod_pos fun _ _ => hg
  have h2 : 0 < Finset.univ.prod (fun j => integral volume (powerOneCounting
      (exp (-(a j).L)) (a j).pow)) := Finset.prod_pos fun j _ => (a j).cost
  have h3 : 0 < Finset.univ.prod (fun _ : J => realGaussian_overlap (1/2000)) :=
    Finset.prod_pos fun _ _ => hv
  have h4 : 0 < Finset.univ.prod (fun j => profile_mass (a j).L) :=
    Finset.prod_pos fun j _ => hm j
  dsimp only
  refine And.intro (mul_pos h3 h4) (And.intro ?_ ?_)
  . unfold allocatedTensorMass allocatedTensorCountMean
    rw [log_mul h1.ne' h2.ne',log_prod (fun _ _ => hg.ne'),
      log_prod (fun j _ => (a j).cost.ne'),add_add_add_comm]
    congr 1
    . rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,
        complexGaussian_integral (by norm_num : (0:Real)<1/1000),
        show Real.pi/(1/1000) = 1000*Real.pi by ring]
      ring
    . rw [<- Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (a j).energy.1
  . unfold allocatedTensorOverlap allocatedTensorMean
    rw [log_mul h3.ne' h4.ne',log_prod (fun _ _ => hv.ne'),
      log_prod (fun j _ => (hm j).ne'),mul_add,add_add_add_comm]
    congr 1
    . rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,
        realGaussian_overlap, show Real.pi/(2*(1/2000)) = 1000*Real.pi by ring,
        log_mul (exp_pos _).ne' (by positivity),log_exp]
      ring
    . rw [Finset.mul_sum,<- Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => (a j).energy.2

#print axioms arch_log_costs
end OddLayers
