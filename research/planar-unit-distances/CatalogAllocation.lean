import ScaledProfiles

/-! Assign three options with prescribed multiplicities to an arbitrary
finite type. A single assignment realizes the costs for every observable. -/
namespace OddLayers
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

structure ThreeMenu (T : Type) where
  x : T
  y : T
  z : T

variable {T I : Type} [Fintype I]

noncomputable def ThreeMenu.eval (u : ThreeMenu T) (a b c : Nat) (w : T -> Real) :=
  a*w u.x + b*w u.y + c*w u.z

noncomputable def ThreeMenu.cap (u : ThreeMenu T) (w : T -> Real) :=
  abs (w u.x) + abs (w u.y) + abs (w u.z)

theorem ThreeMenu.bounded (u : ThreeMenu T) (w : T -> Real) :
    And (0 <= u.cap w) (And (w u.x <= u.cap w)
      (And (w u.y <= u.cap w) (w u.z <= u.cap w))) := by
  unfold ThreeMenu.cap
  refine And.intro (by positivity) (And.intro ?_ (And.intro ?_ ?_))
  all_goals linarith only [abs_nonneg (w u.x),abs_nonneg (w u.y),abs_nonneg (w u.z),
    le_abs_self (w u.x),le_abs_self (w u.y),le_abs_self (w u.z)]

theorem ThreeMenu.selection (u : ThreeMenu T) {a b c : Nat} (h : a+b+c = Fintype.card I)
    (P : T -> Prop) (hx : P u.x) (hy : P u.y) (hz : P u.z) :
    exists f : I -> T, And (forall i, P (f i))
      (forall w : T -> Real, Finset.univ.sum (fun i => w (f i)) = u.eval a b c w) := by
  let e : Equiv I (Sum (Sum (Fin a) (Fin b)) (Fin c)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin,h])
  let g : Sum (Sum (Fin a) (Fin b)) (Fin c) -> T :=
    Sum.elim (Sum.elim (fun _ => u.x) (fun _ => u.y)) (fun _ => u.z)
  refine Exists.intro (fun i => g (e i)) (And.intro ?_ ?_)
  . intro i
    change P (g (e i))
    rcases e i with (s | t)
    . rcases s with (s | s)
      . exact hx
      . exact hy
    . exact hz
  . intro w
    refine (Equiv.sum_comp e (fun i => w (g i))).trans ?_
    simp only [Fintype.sum_sum_type,g,Sum.elim_inl,Sum.elim_inr,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ThreeMenu.eval]

theorem ThreeMenu.fibers (u : Fin 5 -> ThreeMenu T) (label : I -> Fin 5)
    (a b c : Fin 5 -> Nat)
    (h : forall j, a j+b j+c j = Fintype.card {i // label i = j})
    (P : Fin 5 -> T -> Prop)
    (hp : forall j, And (P j (u j).x) (And (P j (u j).y) (P j (u j).z))) :
    exists f : I -> T, And (forall i, P (label i) (f i))
      (forall w : T -> Real, Finset.univ.sum (fun i => w (f i)) =
        Finset.univ.sum (fun j => (u j).eval (a j) (b j) (c j) w)) := by
  choose g hg using fun j => (u j).selection (h j) (P j)
    (hp j).1 (hp j).2.1 (hp j).2.2
  refine Exists.intro (fun i => g (label i) (Subtype.mk i rfl)) (And.intro ?_ ?_)
  . exact fun i => (hg (label i)).1 _
  . intro w
    rw [<- Fintype.sum_fiberwise label]
    apply Finset.sum_congr rfl
    intro j _
    refine Eq.trans ?_ ((hg j).2 w)
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | mk i hi =>
      subst j
      rfl

#print axioms ThreeMenu.selection
#print axioms ThreeMenu.fibers
end OddLayers
