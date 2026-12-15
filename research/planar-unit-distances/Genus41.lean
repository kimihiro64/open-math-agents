import LocalArithmetic
import UnitDistance.Sqrt241.CanonicalGenus
import UnitDistance.Sqrt241.Genus.Galois
import UnitDistance.Sqrt241.Levels.PrimeFreedom

/-! The genus roots in the 41-cap tower give all radicands needed
for cubic splitting and for excluding small ideal norms. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.CanonicalGenus
open UnitDistance.Sqrt241.Genus UnitDistance.Sqrt241.Retained
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

noncomputable def genus41_source : genus_field_roots Carrier := by
  have hm : (rootD 2)^2 = -1 := by rw [rootD_sq]; norm_num [dInt]
  have h2 : (rootD 1)^2 = -2 := by rw [rootD_sq]; norm_num [dInt]
  have h3 : (rootD 4)^2 = -3 := by rw [rootD_sq]; norm_num [dInt]
  have h5 : (rootD 0)^2 = -15 := by rw [rootD_sq]; norm_num [dInt]
  refine genus_field_roots.mk bE ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . apply Subtype.ext
    change baseRoot^2 = 241
    exact baseRoot_sq
  . exact (isSquare_iff_exists_sq _).mpr (Exists.intro (rootD 2) hm.symm)
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (rootD 1 * rootD 2) ?_
    rw [mul_pow,h2,hm]
    ring
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (rootD 4 * rootD 2) ?_
    rw [mul_pow,h3,hm]
    ring
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (rootD 0 / rootD 4) ?_
    rw [div_pow,h5,h3]
    norm_num
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (2*gE 1) ?_
    apply Subtype.ext
    change 2 * (-142022136 + 9148450*baseRoot) = (2*genusRoot 1)^2
    rw [mul_pow,genusRoot_sq]
    norm_num [radicand,radicandA,radicandB]
    <;> ring
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (2*gE 2) ?_
    apply Subtype.ext
    change 2 * (-6101 - 393*baseRoot) = (2*genusRoot 2)^2
    rw [mul_pow,genusRoot_sq]
    norm_num [radicand,radicandA,radicandB]
    <;> ring
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (2*gE 4) ?_
    apply Subtype.ext
    change 2 * (62 - 4*baseRoot) = (2*genusRoot 4)^2
    rw [mul_pow,genusRoot_sq]
    norm_num [radicand,radicandA,radicandB]
    <;> ring
  . apply (isSquare_iff_exists_sq _).mpr
    refine Exists.intro (2*gE 6) ?_
    apply Subtype.ext
    change 2 * (652 - 42*baseRoot) = (2*genusRoot 6)^2
    rw [mul_pow,genusRoot_sq]
    norm_num [radicand,radicandA,radicandB]
    <;> ring

noncomputable def genus41_transport {K : Type} [Field K] (f : RingHom Carrier K) :
    genus_field_roots K := by
  let g := genus41_source
  have h : forall x, IsSquare x -> IsSquare (f x) := by
    intro x hx
    refine Exists.elim hx ?_
    intro y hy
    exact Exists.intro (f y) (by rw [hy,map_mul])
  refine genus_field_roots.mk (f g.r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . rw [<- map_pow,g.hr,map_ofNat]
  . simpa [map_ofNat] using h _ g.hm
  . simpa [map_ofNat] using h _ g.h2
  . simpa [map_ofNat] using h _ g.h3
  . simpa [map_ofNat] using h _ g.h5
  . simpa [map_ofNat] using h _ g.ha
  . simpa [map_ofNat] using h _ g.hb
  . simpa [map_ofNat] using h _ g.hc
  . simpa [map_ofNat] using h _ g.hd

#print axioms genus41_source
#print axioms genus41_transport
end OddLayers
