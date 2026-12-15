import CriticalTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Pass the four low-norm constraints to every convergent subsequence.
A uniform limit of the densities over the whole tower is unnecessary.
The controlling Euler logarithm may come from a smaller field. -/

namespace OddLayers
open Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1900000

structure finite_density_data (a : Nat -> Real) : Prop where
  pos : forall j, 0 <= a j
  nine : a 7 = 1/4
  sixteen : a 14 = 1/32
  twentyfive : a 23 = 1/4
  seven : a 2399 <= 1/4
  gap : forall j : Nat, j+2 < 10000 -> Not (j = 7) -> Not (j = 14) ->
    Not (j = 23) -> Not (j = 2399) -> a j = 0

theorem critical_density_limit (a : Nat -> Nat -> Real) (b : Nat -> Real)
    (ha : forall i, finite_density_data (a i))
    (hc : forall j, Tendsto (fun i => a i j) atTop (nhds (b j)))
    (sm : Summable (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))))
    (cap : tsum (fun j : Nat => b j * (log (j+2) / (sqrt (j+2) - 1))) <=
      ((9 / 4 * log 2 + 1 / 2 * log 3615) - eulerMascheroniConstant -
        log (8 * Real.pi)) / 2) : critical_density_data b := by
  have lim (j : Nat) (c : Real) (he : forall i, a i j = c) : b j = c :=
    tendsto_nhds_unique_of_forall (hc j) tendsto_const_nhds he
  exact critical_density_data.mk
    (fun j => ge_of_tendsto' (hc j) (fun i => (ha i).pos j))
    (lim 7 _ (fun i => (ha i).nine)) (lim 14 _ (fun i => (ha i).sixteen))
    (lim 23 _ (fun i => (ha i).twentyfive))
    (le_of_tendsto' (hc 2399) (fun i => (ha i).seven))
    (fun j h u v w z => lim j 0 (fun i => (ha i).gap j h u v w z)) sm cap

theorem residue_ceiling_by_subsequence (R : Nat -> Real)
    (Z : Nat -> Real -> Real) (E : Real -> Real)
    (he : Tendsto E (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hc : forall eta : Real, 0 < eta ->
      Filter.Eventually (fun i => R i <= Z i (1+eta) + E eta) atTop)
    (hs : forall n : Nat -> Nat, Tendsto n atTop atTop ->
      exists (b : Nat -> Real) (u : Nat -> Nat),
       And (StrictMono u) (And (critical_density_data b)
        (forall s : Real, 1 < s -> Tendsto (fun j => Z (n (u j)) s) atTop
          (nhds (tsum (fun q : Nat => b q * (-log (1 - ((q:Real)+2) ^ (-s))))))))) :
    Filter.Eventually (fun i => R i < 423 / 10000) atTop := by
  by_contra h
  have hbad : Filter.Frequently (fun i => 423 / 10000 <= R i) atTop := by
    simpa only [not_lt] using (Filter.not_eventually.mp h)
  refine Exists.elim (Filter.exists_seq_forall_of_frequently hbad) ?_
  intro n hn
  refine Exists.elim (hs n hn.1) ?_
  intro b hsub
  refine Exists.elim hsub ?_
  intro u hu
  refine Exists.elim (critical_sum_at_one b hu.2.1) ?_
  intro C hC
  have hpos : Filter.Eventually (fun t : Real => 0 < t) (nhdsWithin 0 (Set.Ioi 0)) :=
    self_mem_nhdsWithin
  have hsmall := he.eventually_lt_const (show (0:Real) < 423/10000-C by linarith [hC.1])
  refine Exists.elim (hpos.and hsmall).exists ?_
  intro t ht
  have ht1 : 1 < 1+t := by linarith [ht.1]
  have hlim := hu.2.2 (1+t) ht1
  have hlt := hlim.eventually_lt_const
    ((hC.2 (1+t) ht1.le).trans_lt (show C < 423/10000 - E t by linarith [ht.2]))
  have htop : Tendsto (fun j => n (u j)) atTop atTop := hn.1.comp hu.1.tendsto_atTop
  refine Exists.elim (hlt.and (htop.eventually (hc t ht.1))).exists ?_
  intro j hj
  have hh : R (n (u j)) <= Z (n (u j)) (1+t) + E t := hj.2
  linarith only [hh, hj.1, hn.2 (u j)]

#print axioms critical_density_limit
#print axioms residue_ceiling_by_subsequence

end OddLayers
