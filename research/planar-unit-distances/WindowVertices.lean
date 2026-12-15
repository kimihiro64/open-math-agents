import UnitDistance.EnergyWindow

/-! Obtain the exact finite vertex set from a bound on every finite
subsum. This requires no separate topology on the local product. -/
namespace OddLayers
open Real UnitDistance
set_option autoImplicit false

theorem window_finite_from_weights {X : Type*} (S : Set X) (E : X -> Real) (T B : Real)
    (he : forall x, Membership.mem S x -> E x <= T)
    (hb : forall s : Finset X, (forall x, Membership.mem s x -> Membership.mem S x) ->
      s.sum (fun x => exp (-E x)) <= B) :
    S.Finite := by
  by_contra hi
  have hfit : S.Infinite := hi
  refine Exists.elim (exists_nat_gt (exp T * B)) ?_
  intro n hn
  refine Exists.elim (hfit.exists_subset_card_eq n) ?_
  intro s hs
  have hv : (s.card:Real) <= exp T * s.sum (fun x => exp (-E x)) := by
    simpa only [one_mul,neg_one_mul] using
      energy_window_card s E 1 T zero_le_one (fun x hx => he x (hs.1 hx))
  rw [hs.2] at hv
  exact (not_le_of_gt hn) (hv.trans (mul_le_mul_of_nonneg_left (hb s
    (fun _ hx => hs.1 hx)) (exp_pos _).le))

theorem window_vertex_selection {X : Type*} (S : Set X) (E : X -> Real) (T B : Real)
    (he : forall x, Membership.mem S x -> E x <= T)
    (hb : forall s : Finset X, (forall x, Membership.mem s x -> Membership.mem S x) ->
      s.sum (fun x => exp (-E x)) <= B) :
    exists s : Finset X, And (forall x, Membership.mem s x <-> Membership.mem S x)
      (s.sum (fun x => exp (-E x)) <= B) := by
  have h := window_finite_from_weights S E T B he hb
  exact Exists.intro h.toFinset (And.intro (fun _ => h.mem_toFinset)
    (hb _ (fun _ hx => h.mem_toFinset.mp hx)))

#print axioms window_vertex_selection
end OddLayers
