import CubicOrbits
import Mathlib.Algebra.CharP.Basic

/-! Integral coefficients for the transformed orbit. No residue
characteristic admits a triple root. At the five selected primes,
a root fixed by the decomposition group suffices, even without
any information about the other two roots. -/

namespace OddLayers
set_option autoImplicit false
set_option maxHeartbeats 1100000

theorem orbit_not_constant {R : Type} [CommRing R] [Nontrivial R]
    (x y z : R) (h1 : x+y+z = 1)
    (h2 : x*y+y*z+z*x = 40) (h3 : x*y*z = 528)
    (hxy : x = y) (hyz : y = z) : False := by
  subst z
  subst y
  have ha : (119 : R) = 0 := by linear_combination (3*x+1)*h1 - 3*h2
  have hb : (14255 : R) = 0 := by
    linear_combination (9*x^2+3*x+1)*h1 - 27*h3
  apply (show Not ((1 : R) = 0) from one_ne_zero)
  linear_combination 19*hb - 2276*ha

theorem selected_reduction_root {R : Type} [CommRing R]
    (p : Nat) [CharP R p]
    (h : Or (p = 2) (Or (p = 3) (Or (p = 5) (Or (p = 41) (p = 241))))) :
    exists a : Nat, (a : R)^3 - a^2 + 40*a - 528 = 0 := by
  have hp := CharP.cast_eq_zero R p
  rcases h with rfl | rfl | rfl | rfl | rfl
  . refine Exists.intro 1 ?_
    push_cast at hp
    push_cast
    linear_combination -244*hp
  . refine Exists.intro 0 ?_
    push_cast at hp
    push_cast
    linear_combination -176*hp
  . refine Exists.intro 3 ?_
    push_cast at hp
    push_cast
    linear_combination -78*hp
  . refine Exists.intro 20 ?_
    push_cast at hp
    push_cast
    linear_combination 192*hp
  . refine Exists.intro 170 ?_
    push_cast at hp
    push_cast
    linear_combination 20292*hp

theorem orbit_not_stable {R : Type} [CommRing R] [IsDomain R]
    (x y z : R) (h1 : x+y+z = 1)
    (h2 : x*y+y*z+z*x = 40) (h3 : x*y*z = 528)
    (a : R) (ha : a^3 - a^2 + 40*a - 528 = 0)
    (hxy : a = x -> a = y) (hyz : a = y -> a = z)
    (hzx : a = z -> a = x) : False := by
  have hprod : (a-x)*(a-y)*(a-z) = 0 := by
    linear_combination ha - a^2*h1 + a*h2 - h3
  have hx : a = x := by
    rcases mul_eq_zero.mp hprod with h | h
    . rcases mul_eq_zero.mp h with h | h
      . exact sub_eq_zero.mp h
      . exact hzx (hyz (sub_eq_zero.mp h))
    . exact hzx (sub_eq_zero.mp h)
  exact orbit_not_constant x y z h1 h2 h3
    (hx.symm.trans (hxy hx)) ((hxy hx).symm.trans (hyz (hxy hx)))

#print axioms orbit_not_constant
#print axioms selected_reduction_root
#print axioms orbit_not_stable

end OddLayers
