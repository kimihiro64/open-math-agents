import RetainedDegree
import UnitDistance.Sqrt241.V2.Cut41
import UnitDistance.Upstream.Yamaguchi.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup

/-! Use the existing cut quotient and detector from the 41-cap tower.
The downstream level arguments use only normality and growth, so we
select one subgroup independently for each sufficiently large index. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.Tower
open UnitDistance.Sqrt241.Retained UnitDistance.Sqrt241.Cut
open ProCGroups ProCGroups.ProC Filter
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem cut41_two_quotients (U : OpenNormalSubgroup A41.ActualQuotient) :
    IsPGroup 2 (HasQuotient.Quotient A41.ActualQuotient (U : Subgroup A41.ActualQuotient)) := by
  let f := (ProCGroups.ProC.OpenNormalSubgroup.quotientProj U).comp projB41
  have hs : Function.Surjective f :=
    (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective U).comp projB41_surjective
  have h := HasOpenNormalBasisInClass.quotient_mem
    (FiniteGroupClass.pGroup_formation 2) GB_hasPGroupOpenNormalBasis
    (ProCGroups.ProC.OpenNormalSubgroup.ker f)
  exact h.2.of_equiv (QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hs)

noncomputable def cut41_offset : Nat := (input.detKer.comap GB.subtype).index

theorem cut41_exact_selector (j : Nat) :
    exists U : OpenNormalSubgroup A41.ActualQuotient,
      And (U.toSubgroup.index = 2^(j+cut41_offset))
        ((Min.min ((U.toSubgroup.comap projB41.toMonoidHom).map GB.subtype)
          input.detKer).index = 2^(j+cut41_offset+1)) := by
  letI : TotallyDisconnectedSpace A41.ActualQuotient :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal A41.kernel
      (SourceLifts.kernel_isClosed _)
  letI : Infinite A41.ActualQuotient := infinite41
  have hk : projB41.toMonoidHom.ker <= input.detKer.comap GB.subtype :=
    Subgroup.map_le_iff_le_comap.mp kernelHat41_le_detKer
  apply retained_exact_level GB GB_index input.detKer input.isOpen_detKer
    projB41.toMonoidHom projB41_surjective projB41.continuous hk cut41_two_quotients
  exact (Nat.le_add_left cut41_offset j).trans (Nat.lt_two_pow_self.le)

noncomputable def cut41_layers (j : Nat) : OpenNormalSubgroup A41.ActualQuotient :=
  (cut41_exact_selector j).choose

theorem cut41_index_spec (j : Nat) :
    And ((cut41_layers j).toSubgroup.index = 2^(j+cut41_offset))
      ((Min.min (((cut41_layers j).toSubgroup.comap projB41.toMonoidHom).map GB.subtype)
          input.detKer).index = 2^(j+cut41_offset+1)) :=
  (cut41_exact_selector j).choose_spec

theorem cut41_layer_growth :
    Tendsto (fun j => Nat.card (HasQuotient.Quotient A41.ActualQuotient
      (cut41_layers j).toSubgroup)) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  refine (eventually_ge_atTop n).mono ?_
  intro j hj
  rw [<- Subgroup.index_eq_card,(cut41_index_spec j).1]
  exact (hj.trans (Nat.le_add_right _ _)).trans Nat.lt_two_pow_self.le

#print axioms cut41_two_quotients
#print axioms cut41_exact_selector
#print axioms cut41_layer_growth
end OddLayers
