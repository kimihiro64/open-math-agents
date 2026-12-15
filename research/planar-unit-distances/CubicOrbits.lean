import CubicGalois
import Mathlib.Tactic.LinearCombination

/-! A new integral generator, chosen so its three conjugates cannot
all coincide modulo any prime. The old generator can have triple
reduction at three. The inverse relation recovers it without assuming
the fields are monogenic over the integers. -/

namespace OddLayers
open Polynomial NumberField
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem integral_orbit_generator {K L : Type} [Field K] [Field L]
    [CharZero L] [Algebra K L] (r : L) (hr : r^3 + 27*r + 82 = 0)
    (hfix : forall f : AlgEquiv K L L, f r = r -> f = 1) :
    exists t : L, And (IsIntegral Int t)
      (And (t^3 - t^2 + 40*t - 528 = 0)
        (forall f : AlgEquiv K L L, f t = t -> f = 1)) := by
  let t := (r^2 + 2*r + 19)/3
  have ht : t^3 - t^2 + 40*t - 528 = 0 := by
    unfold t
    linear_combination (r^3 + 6*r^2 + 39*r - 20)/27 * hr
  have hv : (t + 4)*(r - 2) = -48 := by
    unfold t
    linear_combination hr/3
  have hn : Not (t + 4 = 0) := by
    intro h
    rw [h, zero_mul] at hv
    norm_num at hv
  let q : Polynomial Int := -(X^2) + C 40 * X - C 528
  have hq : q.natDegree < 3 := by
    refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by simp) ?_)
    exact lt_of_le_of_lt (natDegree_C_mul_le _ X) (by simp)
  have hm : (X^3 + q).Monic :=
    monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hq))
  have hi : IsIntegral Int t := by
    refine Exists.intro _ (And.intro hm ?_)
    simp [q, map_ofNat]
    linear_combination ht
  refine Exists.intro t (And.intro hi (And.intro ht ?_))
  intro f hf
  have he := congrArg f hv
  rw [map_mul, map_add, hf, map_sub, map_neg, map_ofNat, map_ofNat, map_ofNat] at he
  have hmul : (t+4)*(f r-r) = 0 := by linear_combination he - hv
  exact hfix f (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hn))

theorem orbit_symmetric_form {L : Type} [Field L]
    (x y z : L) (hxy : Not (x = y)) (hxz : Not (x = z)) (hyz : Not (y = z))
    (hx : x^3 - x^2 + 40*x - 528 = 0)
    (hy : y^3 - y^2 + 40*y - 528 = 0)
    (hz : z^3 - z^2 + 40*z - 528 = 0) :
    And (x+y+z = 1) (And (x*y+y*z+z*x = 40) (x*y*z = 528)) := by
  have hab : x^2+x*y+y^2-x-y+40 = 0 := by
    apply (mul_eq_zero.mp (show (x-y)*(x^2+x*y+y^2-x-y+40) = 0 from by
      linear_combination hx - hy)).resolve_left (sub_ne_zero.mpr hxy)
  have hac : x^2+x*z+z^2-x-z+40 = 0 := by
    exact (mul_eq_zero.mp (show (x-z)*(x^2+x*z+z^2-x-z+40) = 0 from by
      linear_combination hx - hz)).resolve_left (sub_ne_zero.mpr hxz)
  have h1 : x+y+z = 1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (y-z)*(x+y+z-1) = 0 from by
      linear_combination hab - hac)).resolve_left (sub_ne_zero.mpr hyz)
  have h2 : x*y+y*z+z*x = 40 := by linear_combination (x+y)*h1 - hab
  refine And.intro h1 (And.intro h2 ?_)
  linear_combination hx - x^2*h1 + x*h2

theorem nontrivial_cubic_orbit {K L : Type} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (hd : Module.finrank K L = 3) (t : L)
    (ht : t^3 - t^2 + 40*t - 528 = 0)
    (hfix : forall f : AlgEquiv K L L, f t = t -> f = 1)
    (f : AlgEquiv K L L) (hf : Not (f = 1)) :
    And (t+f t+f (f t) = 1)
      (And (t*f t+f t*f (f t)+f (f t)*t = 40) (t*f t*f (f t) = 528)) := by
  have hp : f^3 = 1 := by
    have h := pow_card_eq_one' (x := f)
    rwa [IsGalois.card_aut_eq_finrank, hd] at h
  have h3 : f (f (f t)) = t := by
    have h := DFunLike.congr_fun hp t
    rw [pow_succ, pow_two, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h
    exact h
  have hxy : Not (t = f t) := fun h => hf (hfix f h.symm)
  have hxz : Not (t = f (f t)) := fun h =>
    hf (hfix f ((congrArg f h).trans h3))
  have hyz : Not (f t = f (f t)) := fun h => hxy (f.injective h)
  have hm : forall x : L, x^3 - x^2 + 40*x - 528 = 0 ->
      (f x)^3 - (f x)^2 + 40*f x - 528 = 0 := by
    intro x h
    simpa [map_ofNat] using congrArg f h
  exact orbit_symmetric_form _ _ _ hxy hxz hyz ht (hm _ ht) (hm _ (hm _ ht))

#print axioms integral_orbit_generator
#print axioms nontrivial_cubic_orbit

end OddLayers
