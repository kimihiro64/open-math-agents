import ShellBounds
import UnitDistance.LocalShells

/-! The natural subtractions in the certified grid are exact for
q >= 2. The resulting reals are the Haar shell coefficients. -/

namespace OddLayers
namespace Shell
open Real UnitDistance.Local
set_option autoImplicit false
set_option maxHeartbeats 1600000

def Grid.indexSet (g : Grid) :=
  Finset.product (Finset.range g.n) (Finset.range g.n)

noncomputable def Grid.edgeWeight (g : Grid) (x : Prod Nat Nat) : Real :=
  (g.read x.1 x.2).w

noncomputable def Grid.pointMass (g : Grid) (x : Prod Nat Nat) : Real :=
  (g.atIndex x.1 x.2).mass

noncomputable def Grid.countWeight (g : Grid) (x : Prod Nat Nat) : Real :=
  g.pointMass x / (g.atIndex x.1 x.2).volume

theorem grid_factor_le {q : Nat} (hq : 2 <= q) (i : Nat) :
    q^i <= shell_size q (i+1) := by
  have h := Nat.mul_le_mul_left (q^i) hq
  simp only [shell_size, Nat.succ_ne_zero, if_false,Nat.add_sub_cancel,pow_succ]
  omega

theorem grid_size_pos {q : Nat} (hq : 2 <= q) (i : Nat) :
    0 < shell_size q i := by
  cases i with
  | zero => simp [shell_size]
  | succ i =>
    have hp : 0 < q := by omega
    exact lt_of_lt_of_le (pow_pos hp i) (grid_factor_le hq i)

theorem grid_cast_shell_size {q : Nat} (hq : 2 <= q) (i : Nat) :
    (shell_size q i : Real) = shellMass q i := by
  cases i with
  | zero => simp [shell_size,shellMass]
  | succ i =>
    have h : q^i <= q^(i+1) := by
      rw [pow_succ]
      have ht := Nat.mul_le_mul_left (q^i) hq
      omega
    simp [shell_size,shellMass,Nat.cast_sub h]

theorem grid_cast_shell_factor {q : Nat} (hq : 2 <= q) (i r : Nat) :
    (shell_factor q i r : Real) = shellD q i r := by
  by_cases h : i = r
  . subst r
    cases i with
    | zero => simp [shell_factor,shellD]
    | succ i =>
      have ht : q^i <= (i+1) * shell_size q (i+1) := by
        have hu := grid_factor_le hq i
        rw [Nat.succ_mul]
        omega
      simp [shell_factor,shellD,Nat.cast_sub ht,grid_cast_shell_size hq]
  . simp [shell_factor,shellD,h,grid_cast_shell_size hq]

#print axioms grid_cast_shell_factor
end Shell
end OddLayers
