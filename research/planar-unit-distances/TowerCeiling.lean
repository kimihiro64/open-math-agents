import TowerDebit

/-! One comparison point for each level controls the dyadic and
cubic relative residues simultaneously. No uniform choice of eta
and no choice of a tower of cubic fields is needed. -/

namespace OddLayers
open UnitDistance.Sqrt241 UnitDistance.Sqrt241.V2 UnitDistance.Sqrt241.V2.Exact
open UnitDistance.NumberFieldAnalysis UnitDistance.Octic.Critical
open Real Filter NumberField InfinitePlace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

theorem tower41_cubic_debit (j : Nat)
    (J L : Type) [Field J] [NumberField J] [Field L] [NumberField L]
    [Algebra (towerSmall towerDataV2 j) J] [Algebra (towerDataV2.Ks j) L]
    [Algebra J L] [Algebra.IsQuadraticExtension J L] [IsTotallyComplex L]
    (hreal : 0 < nrRealPlaces J) (hunr : FiniteUnramified J L)
    (hd : rootDiscriminant J = rootDiscriminant towerDataV2.M)
    (eta : Real) (he : 0 < eta) :
    log (relativeResidue L J)/(Module.finrank Rat J : Real) <=
      tower41_zeta j (1+eta) + tower41_correction eta := by
  let T := towerDataV2
  let r := QuadraticRoot.fixedRoot _ (T.c j) (T.hc j) _ (towerLarge_root_three T j)
  have hr : r^2 = ((3 : Nat) : towerSmall T j) :=
    QuadraticRoot.fixedRoot_sq _ (T.c j) (T.hc j) _ (towerLarge_root_three T j)
  let f := algebraMap (towerSmall T j) J
  let g := algebraMap (T.Ks j) L
  have h3 : (f r)^2 = ((3 : Nat) : J) := by rw [<- map_pow,hr,map_natCast]
  have hi : (g (algebraMap T.M (T.Ks j) T.ii))^2 = -1 := by
    rw [<- map_pow,towerLarge_negOne,map_neg,map_one]
  have h := tower41_relative_debit J L _ h3 _ hi hreal hunr eta he
  rw [hd] at h
  have hu := normalized_log_dedekindZeta_le_base (K := L) (F := towerDataV2.Ks j)
    (by linarith : 1 < 1+eta)
  exact h.trans (add_le_add_left hu _)

theorem tower41_fixed_s (hz : forall j, OnLine (towerDataV2.Ks j)) :
    Filter.Eventually (fun j => exists eta : Real, And (0 < eta)
      (tower41_zeta j (1+eta) + tower41_correction eta < 423/10000)) atTop := by
  let A := fun j => Set.range (fun t : Set.Ioi (0 : Real) =>
    tower41_zeta j (1+t.val) + tower41_correction t.val)
  have hbd : forall j, BddBelow (A j) := by
    intro j
    refine Exists.intro (log (relativeResidue (towerDataV2.Ks j) (towerSmall towerDataV2 j)) /
      (Module.finrank Rat (towerSmall towerDataV2 j) : Real)) ?_
    intro x hx
    refine Exists.elim hx ?_
    intro t ht
    rw [<- ht]
    exact tower41_finite_debit j t.val t.property
  have h := residue_ceiling_by_subsequence (fun j => sInf (A j))
    tower41_zeta tower41_correction tower41_eta_limit
    (fun eta he => Filter.Eventually.of_forall (fun j =>
      csInf_le (hbd j) (Exists.intro (Subtype.mk eta he) rfl)))
    (tower41_subsequence_budget hz)
  refine h.mono ?_
  intro j hj
  by_contra hf
  have hn : (A j).Nonempty :=
    Exists.intro (tower41_zeta j (1+1) + tower41_correction 1)
      (Exists.intro (show Set.Ioi (0 : Real) from Subtype.mk (1 : Real) (Set.mem_Ioi.mpr (by norm_num : (0:Real) < 1))) rfl)
  apply (not_lt_of_ge (le_csInf hn ?_)) hj
  intro x hx
  refine Exists.elim hx ?_
  intro t ht
  rw [<- ht]
  exact le_of_not_gt (fun hu => hf (Exists.intro t.val (And.intro t.property hu)))

#print axioms tower41_cubic_debit
#print axioms tower41_fixed_s
end OddLayers
