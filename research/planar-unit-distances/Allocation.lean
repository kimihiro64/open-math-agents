import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Simultaneously round the point, edge and period allocations.
A low endpoint can itself be a mixture, including the 81/500 choice at
29. The error for a fixed list of local costs is independent of the
degree, the signature and the target logarithm. -/

namespace OddLayers
set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem round_two_shares (m : Nat) (u v : Real)
    (hu : 0 <= u) (hv : 0 <= v) (ht : u+v <= m) :
    exists a b c : Nat, And (a+b+c = m)
      (forall x y z : Real,
        abs ((a*x+b*y+c*z) - (u*x+v*y+(m-u-v)*z)) <= abs (x-z)+abs (y-z)) := by
  let a := Nat.floor u
  let b := Nat.floor v
  have ha : (a:Real) <= u := Nat.floor_le hu
  have hb : (b:Real) <= v := Nat.floor_le hv
  have hs : a+b <= m := by
    exact_mod_cast (show (a:Real)+b <= m by linarith)
  let c := m - (a+b)
  have hsum : a+b+c = m := Nat.add_sub_of_le hs
  have hc : (a:Real)+b+c = m := by exact_mod_cast hsum
  have h1 : abs ((a:Real)-u) <= 1 :=
    abs_le.mpr (And.intro (by linarith only [show u < (a:Real)+1 from Nat.lt_floor_add_one u])
      (by linarith only [ha]))
  have h2 : abs ((b:Real)-v) <= 1 :=
    abs_le.mpr (And.intro (by linarith only [show v < (b:Real)+1 from Nat.lt_floor_add_one v])
      (by linarith only [hb]))
  refine Exists.intro a (Exists.intro b (Exists.intro c (And.intro hsum ?_)))
  intro x y z
  have he : (a*x+b*y+c*z) - (u*x+v*y+(m-u-v)*z) =
      ((a:Real)-u)*(x-z) + ((b:Real)-v)*(y-z) := by
    rw [show (c:Real) = (m:Real)-a-b by linarith]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) h1)
    (mul_le_of_le_one_left (abs_nonneg _) h2)

variable {I : Type} [Fintype I]

noncomputable def allocated_cost (a b c : I -> Nat) (x y z : I -> Real) : Real :=
  Finset.univ.sum (fun i => a i*x i+b i*y i+c i*z i)

noncomputable def low_cost (m : I -> Nat) (r x y : I -> Real) : Real :=
  Finset.univ.sum (fun i => m i*(r i*x i+(1-r i)*y i))

noncomputable def high_cost (m : I -> Nat) (z : I -> Real) : Real :=
  Finset.univ.sum (fun i => m i*z i)

noncomputable def allocation_error (x y z : I -> Real) : Real :=
  Finset.univ.sum (fun i => abs (x i-z i)+abs (y i-z i))

theorem simultaneous_allocation (m : I -> Nat) (r : I -> Real)
    (hr : forall i, And (0 <= r i) (r i <= 1))
    (t : Real) (ht : 0 <= t) (ht' : t <= 1) :
    exists a b c : I -> Nat, And (forall i, a i+b i+c i = m i)
      (forall x y z : I -> Real,
        abs (allocated_cost a b c x y z -
          ((1-t)*low_cost m r x y + t*high_cost m z)) <= allocation_error x y z) := by
  let u := fun i => (1-t)*m i*r i
  let v := fun i => (1-t)*m i*(1-r i)
  have hp : 0 <= 1-t := by linarith
  have hh (i : I) := round_two_shares (m i) (u i) (v i)
    (mul_nonneg (by positivity) (hr i).1)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (hr i).2))
    (by unfold u v; nlinarith only [mul_nonneg ht (Nat.cast_nonneg (m i) : (0:Real) <= m i)])
  choose a b c h using hh
  refine Exists.intro a (Exists.intro b (Exists.intro c (And.intro (fun i => (h i).1) ?_)))
  intro x y z
  unfold allocated_cost low_cost high_cost allocation_error
  rw [Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib, <- Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  have hi := (h i).2 (x i) (y i) (z i)
  unfold u v at hi
  convert hi using 2
  ring

#print axioms round_two_shares
#print axioms simultaneous_allocation

end OddLayers
