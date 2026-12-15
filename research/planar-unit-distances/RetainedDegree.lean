import LayerKernel
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! Exact index in the nonsymmetric tower. The level subgroup is the
intersection of the lifted cut subgroup with the kernel of a fixed
finite quotient. The condition on the kernel ensures that intersecting
with this fixed subgroup does not change the index after selection. -/

namespace OddLayers
open Subgroup
set_option autoImplicit false

theorem retained_exact_level {G Q : Type} [Group G] [Group Q]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [CompactSpace Q] [TotallyDisconnectedSpace Q] [Infinite Q]
    (B : Subgroup G) [CompactSpace B] (hb : B.index = 2)
    (D : Subgroup G) [D.Normal] (hd : IsOpen D.carrier)
    (f : MonoidHom B Q) (hs : Function.Surjective f) (hc : Continuous f)
    (ker : f.ker <= D.comap B.subtype)
    (hq : forall U : OpenNormalSubgroup Q, IsPGroup 2
      (HasQuotient.Quotient Q (U : Subgroup Q)))
    (k : Nat) (hk : (D.comap B.subtype).index <= 2^k) :
    exists U : OpenNormalSubgroup Q,
      And ((U : Subgroup Q).index = 2^k)
        ((Min.min (((U : Subgroup Q).comap f).map B.subtype) D).index = 2^(k+1)) := by
  let T := D.comap B.subtype
  let V := T.map f
  have ht : IsOpen T.carrier := hd.preimage continuous_subtype_val
  have hquot : Finite (HasQuotient.Quotient B T) :=
    Subgroup.quotient_finite_of_isOpen T ht
  have hfin : T.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hvindex : V.index = T.index := T.index_map_eq hs ker
  have hvfin : V.FiniteIndex := FiniteIndex.mk (by
    rw [hvindex]
    exact hfin.index_ne_zero)
  have hclosed : IsClosed (V : Set Q) := by
    rw [show V = T.map f from rfl, Subgroup.coe_map]
    exact ((T.isClosed_of_isOpen ht).isCompact.image hc).isClosed
  have hopen := V.isOpen_of_isClosed_of_finiteIndex hclosed
  have hnormal : T.Normal := normal_comap B.subtype
  have hvnormal : V.Normal := hnormal.map f hs
  refine Exists.elim (open_normal_exact_index hq V hopen k (hvindex.le.trans hk)) ?_
  intro W hw
  have hm : W.comap f <= T := by
    have hh : W.comap f <= (T.map f).comap f := comap_mono hw.2.2.1
    rw [comap_map_eq_self ker] at hh
    exact hh
  have hsub : (W.comap f).map B.subtype <= D := map_le_iff_le_comap.mpr hm
  let U := OpenNormalSubgroup.mk (OpenSubgroup.mk W hw.2.1) hw.1
  refine Exists.intro U (And.intro hw.2.2.2 ?_)
  change (Min.min ((W.comap f).map B.subtype) D).index = 2^(k+1)
  rw [inf_eq_left.mpr hsub, index_map_subtype, index_comap_of_surjective _ hs,
    hw.2.2.2, hb, pow_succ]

#print axioms retained_exact_level

end OddLayers
