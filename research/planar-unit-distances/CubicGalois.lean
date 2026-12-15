import CubicSplitting
import LocalArithmetic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.NumberField.Basic

/-! A Galois cubic extension of any dyadic number field containing
the specified radical. The root generates the extension, with the
automorphism statement recorded for use at prime ideals. -/

namespace OddLayers
open Polynomial NumberField
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem radical_from_genus {K : Type} [Field K] [CharZero K]
    (g : genus_field_roots K) : exists s : K, s^2 = -7230 := by
  have hv := (((g.hm.mul g.h2).mul g.h3).mul g.h5).mul
    ((isSquare_iff_exists_sq (241 : K)).mpr (Exists.intro g.r g.hr.symm))
  norm_num at hv
  exact Exists.imp (fun a h => h.symm) (IsSquare.exists_sq _ hv)

theorem mapped_cubic_aeval (R M : Type) [CommRing R] [CommRing M] [Algebra R M]
    (r : M) :
    aeval r (cubic_polynomial.map (algebraMap Int R)) = r^3 + 27*r + 82 := by
  simp [cubic_polynomial, map_ofNat]

theorem cubic_galois_field (K : Type) [Field K] [NumberField K]
    (n : Nat) (hn : Module.finrank Rat K = 2^n)
    (s : K) (hs : s^2 = -7230) :
    exists (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      And (FiniteDimensional K L)
      (And (IsGalois K L) (And (Module.finrank K L = 3)
        (exists r : L, And (r^3 + 27*r + 82 = 0)
          (forall f : AlgEquiv K L L, f r = r -> f = 1)))) := by
  let p := cubic_polynomial.map (algebraMap Int K)
  have hi : Fact (Irreducible p) := Fact.mk (cubic_irreducible_dyadic K n hn)
  have hp : Not (p = 0) := hi.out.ne_zero
  let L := AdjoinRoot p
  let r := AdjoinRoot.root p
  have hd : Module.finrank K L = 3 := by
    rw [(AdjoinRoot.powerBasis hp).finrank, AdjoinRoot.powerBasis_dim]
    exact (cubic_monic_degree.1.natDegree_map _).trans cubic_monic_degree.2
  have hfin : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  have hnf : NumberField L := NumberField.of_module_finite K L
  have hx : aeval r p = 0 := (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self
  have hr : r^3 + 27*r + 82 = 0 := by
    exact (mapped_cubic_aeval K L r).symm.trans hx
  have hsp : IsSplittingField K L p := by
    constructor
    . unfold p
      rw [Polynomial.map_map, <- IsScalarTower.algebraMap_eq]
      apply cubic_splits_of_radical r (algebraMap K L s) hr
      rw [<- map_pow, hs, map_neg, map_ofNat]
    . apply top_unique
      rw [<- AdjoinRoot.adjoinRoot_eq_top (f := p)]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ((mem_rootSet_of_ne hp).mpr hx))
  have hnormal := Normal.of_isSplittingField (F := K) (E := L) p
  have hgal : IsGalois K L := IsGalois.mk
  refine Exists.intro L (Exists.intro _ (Exists.intro hnf (Exists.intro _
    (And.intro hfin (And.intro hgal (And.intro hd (Exists.intro r (And.intro hr ?_))))))))
  intro f hf
  have heq : f.toAlgHom = (1 : AlgEquiv K L L).toAlgHom := AdjoinRoot.algHom_ext hf
  exact AlgEquiv.ext (fun x => DFunLike.congr_fun heq x)

#print axioms radical_from_genus
#print axioms cubic_galois_field

end OddLayers
