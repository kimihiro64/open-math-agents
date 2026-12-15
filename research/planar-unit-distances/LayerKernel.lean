import LayerRefinement
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! Passage to the infinite Galois extension in the degree-selection step.
The exact indices preserve any specified finite Galois subfield. -/

namespace OddLayers
open Subgroup
set_option autoImplicit false

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]

theorem large_open_quotient (V : Subgroup G) (hv : IsOpen V.carrier) (n : Nat) :
    exists U : OpenNormalSubgroup G, And ((U : Subgroup G) <= V)
      (n <= Nat.card (HasQuotient.Quotient G (U : Subgroup G))) := by
  let x : Fin n -> G := fun i => Infinite.natEmbedding G i.val
  let d : Prod (Fin n) (Fin n) -> G := fun p => Inv.inv (x p.1) * x p.2
  let E := Set.diff (Set.range d) ({1} : Set G)
  have he : IsClosed E := (Set.finite_range d).diff.isClosed
  have hs : IsOpen (Set.inter V.carrier (Set.compl E)) := hv.inter he.isOpen_compl
  have hone : Membership.mem (Set.inter V.carrier (Set.compl E)) (1 : G) := by
    refine And.intro V.one_mem ?_
    intro h
    exact h.2 (Set.mem_singleton_iff.mpr rfl)
  refine Exists.elim (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs hone) ?_
  intro U hu
  let y : Fin n -> HasQuotient.Quotient G (U : Subgroup G) :=
    fun i => QuotientGroup.mk (x i)
  have inj : Function.Injective y := by
    intro i j heq
    have hin := (QuotientGroup.eq (s := (U : Subgroup G)) (a := x i) (b := x j)).mp heq
    have hdiff := (hu hin).2
    apply Fin.val_injective
    apply (Infinite.natEmbedding G).injective
    apply inv_mul_eq_one.mp
    by_contra h
    apply hdiff
    exact And.intro (Exists.intro (Prod.mk i j) rfl)
      (fun he => h (Set.mem_singleton_iff.mp he))
  refine Exists.intro U (And.intro (fun _ h => (hu h).1) ?_)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective y inj

theorem open_normal_exact_index
    (hg : forall U : OpenNormalSubgroup G,
      IsPGroup 2 (HasQuotient.Quotient G (U : Subgroup G)))
    (V : Subgroup G) [hV : V.Normal] (hv : IsOpen V.carrier)
    (k : Nat) (hk : V.index <= 2^k) :
    exists W : Subgroup G, And W.Normal
      (And (IsOpen W.carrier) (And (W <= V) (W.index = 2^k))) := by
  refine Exists.elim (large_open_quotient V hv (2^k)) ?_
  intro U hu
  let N : Subgroup G := U
  let f := QuotientGroup.mk' N
  have hs : Function.Surjective f := QuotientGroup.mk'_surjective N
  have ker : f.ker = N := QuotientGroup.ker_mk' N
  have hker : f.ker <= V := ker.le.trans hu.1
  letI : (V.map f).Normal := hV.map f hs
  have hv' : (V.map f).index <= 2^k := (V.index_map_eq hs hker).le.trans hk
  have h := dyadic_refinement (hg U) Bot.bot (V.map f) k (by simpa using hv')
    (by simpa only [Subgroup.index_bot] using hu.2)
  refine Exists.elim h ?_
  intro L hl
  letI : L.Normal := hl.1
  have hm : L.comap f <= V := by
    have hh := Subgroup.comap_mono (f := f) hl.2.1
    rw [Subgroup.comap_map_eq_self hker] at hh
    exact hh
  have hN : N <= L.comap f := ker.ge.trans (ker_le_comap f L)
  have ho := Subgroup.isOpen_mono hN U.toOpenSubgroup.isOpen
  have hi : L.index = 2^k := by simpa using hl.2.2
  exact Exists.intro (L.comap f) (And.intro (normal_comap f)
    (And.intro ho (And.intro hm ((L.index_comap_of_surjective hs).trans hi))))

end

theorem profinite_exact_degree {F K : Type} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [Infinite (AlgEquiv F K K)]
    (hg : forall U : OpenNormalSubgroup (AlgEquiv F K K),
      IsPGroup 2 (HasQuotient.Quotient (AlgEquiv F K K) (U : Subgroup (AlgEquiv F K K))))
    (E : IntermediateField F K) [FiniteDimensional F E] [IsGalois F E]
    (k : Nat) (hk : Module.finrank F E <= 2^k) :
    exists L : IntermediateField F K, And (E <= L)
      (And (FiniteDimensional F L) (And (IsGalois F L) (Module.finrank F L = 2^k))) := by
  have eh := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mpr
    (And.intro inferInstance inferInstance)
  letI : E.fixingSubgroup.Normal := eh.2
  rw [IntermediateField.finrank_eq_fixingSubgroup_index K E] at hk
  refine Exists.elim (open_normal_exact_index hg E.fixingSubgroup eh.1 k hk) ?_
  intro W hw
  let B := ClosedSubgroup.mk W (Subgroup.isClosed_of_isOpen W hw.2.1)
  let L := IntermediateField.fixedField W
  have eq : L.fixingSubgroup = W := InfiniteGalois.fixingSubgroup_fixedField B
  have facts := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp
    (by rw [eq]; exact And.intro hw.2.1 hw.1)
  refine Exists.intro L (And.intro ((IntermediateField.le_iff_le W E).mpr hw.2.2.1)
    (And.intro facts.1 (And.intro facts.2 ?_)))
  rw [IntermediateField.finrank_eq_fixingSubgroup_index K L, eq]
  exact hw.2.2.2

#print axioms large_open_quotient
#print axioms open_normal_exact_index
#print axioms profinite_exact_degree

end OddLayers
