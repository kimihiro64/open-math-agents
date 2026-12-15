import CatalogCosts
import PlaceTotals
import MixedVolume

/-! Add the exact archimedean and finite costs. -/
namespace OddLayers
open Real MeasureTheory UnitDistance UnitDistance.Witness Shell
set_option autoImplicit false
set_option maxHeartbeats 1400000

theorem mixed_log_costs {S : Type*} [Fintype S] (d : S -> GridPick)
    (J : Type*) [Fintype J] {K : Type*} [Fintype K] (a : K -> PlanePick) :
    let L := fun j => (a j).L
    let p := fun j => (a j).pow
    let g := fun i => (d i).g
    And (log (allocatedMixedMass g J L p) + allocatedMixedCountMean g J L p =
        Fintype.card J*(log (1000*Real.pi)+1+1/4000) +
          (Finset.univ.sum (fun j => (a j).X) + Finset.univ.sum (fun i => (d i).X)))
      (log (allocatedMixedOverlap g J L) + 2*allocatedMixedMean g J L =
        Fintype.card J*(log (1000*Real.pi)+1) +
          (Finset.univ.sum (fun j => (a j).Z) + Finset.univ.sum (fun i => (d i).Z))) := by
  intro L p g
  have h := arch_log_costs J a
  have f := grid_log_costs d
  have hpos := allocated_tensor_positive_mass L p J (fun j => (a j).more)
  constructor
  . rw [allocatedMixedMass,allocatedMixedCountMean,log_mul hpos.ne' f.1.ne',
      add_add_add_comm,h.2.1,f.2.1,add_assoc]
  . rw [allocatedMixedOverlap,allocatedMixedMean,log_mul h.1.ne' f.1.ne',
      mul_add,add_add_add_comm,h.2.2,f.2.2,add_assoc]

#print axioms mixed_log_costs
end OddLayers
