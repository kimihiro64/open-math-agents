import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Order.Interval.Set.Basic

/-!
# When does shooting offer an advantage for a one-dimensional boundary problem?

Source https://mathoverflow.net/questions/346557 by gTcV.
Formalization and proof by @kimihiro64.

The mathematical request is for a scenario with an advantage, leaving
the curriculum decision to the instructor. We compare absolute solution
error in exact arithmetic for y'' = f(x) on [0,1] at common interior nodes.
Boundary data are arbitrary. The forcing ranges over a quartic family.
Take n RK4 steps of size 2h. Their force evaluations use precisely the
uniform grid of spacing h, with repeated samples reusable. The ordinary
three-point difference equations use just the interior samples. Numerov
uses the full grid. Both banded systems may be solved exactly.

For this family centered differences have at least 4 n^2 / 3 times
the RK4 shooting error. Changing just the right hand side to Numerov's
gives exactly one quarter of that shooting error. This is an example
of an accuracy advantage over the standard centered scheme, without
claiming a runtime advantage or superiority to all banded schemes.
-/

open Set
noncomputable section
namespace OMA.S_mo_346557

abbrev Coeff := Fin 5 → ℝ

def force (c : Coeff) (x : ℝ) : ℝ :=
  30*c 0*x^4 + 20*c 1*x^3 + 12*c 2*x^2 + 6*c 3*x + 2*c 4

def poly (c : Coeff) (x : ℝ) : ℝ :=
  c 0*x^6 + c 1*x^5 + c 2*x^4 + c 3*x^3 + c 4*x^2

def exactY (c : Coeff) (a b x : ℝ) : ℝ :=
  a + (b-a-poly c 1)*x + poly c x

def Boundary (f : ℝ → ℝ) (a b : ℝ) (y : ℝ → ℝ) : Prop :=
  y 0 = a ∧ y 1 = b ∧ ∃ v : ℝ → ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt y (v x) (Icc 0 1) x ∧ HasDerivWithinAt v (f x) (Icc 0 1) x

/-- Classical RK4 with step 2h on (y',v') = (v,f(x)), after combining the
two identical midpoint force samples. -/
def rkStep (f : ℝ → ℝ) (h x : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + 2*h*z.2 + 2*h^2/3 * (f x + 2*f (x+h)),
   z.2 + h/3 * (f x + 4*f (x+h) + f (x+2*h)))

def rkPath (f : ℝ → ℝ) (h a s : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a,s)
  | i+1 => rkStep f h (2*i*h) (rkPath f h a s i)

/-- One trial with zero initial slope supplies the boundary correction. -/
def startSlope (f : ℝ → ℝ) (h a b : ℝ) (n : ℕ) : ℝ :=
  b - (rkPath f h a 0 n).1

def shoot (f : ℝ → ℝ) (h a b : ℝ) (n i : ℕ) : ℝ :=
  (rkPath f h a (startSlope f h a b n) i).1

/-- Both tridiagonal systems have the same left hand side. The switch
r = 0 gives centered differences and r = 1 gives the Numerov right hand side. -/
def loadAt (f : ℝ → ℝ) (r h x : ℝ) : ℝ :=
  h^2 * (f x + r/12 * (f (x-h) - 2*f x + f (x+h)))

def Solves (f : ℝ → ℝ) (r h a b : ℝ) (n : ℕ) (y : ℕ → ℝ) : Prop :=
  y 0 = a ∧ y (2*n) = b ∧ ∀ i : ℕ, i+2 ≤ 2*n →
    y (i+2) - 2*y (i+1) + y i = loadAt f r h ((i+1 : ℕ)*h)

def correction (c : Coeff) (r h x : ℝ) : ℝ :=
  x*(1-x)*((1-r)*h^2*(5/2*c 0*(1+x+x^2) + 5/3*c 1*(1+x) + c 2) -
    3/2*c 0*h^4)

theorem main :
    ∀ (c : Coeff) (a b : ℝ), 0 < c 0 → 0 ≤ c 1 → 0 ≤ c 2 →
    Boundary (force c) a b (exactY c a b) ∧
    (∀ y, Boundary (force c) a b y → EqOn y (exactY c a b) (Icc 0 1)) ∧
    ∀ n : ℕ, 2 ≤ n →
      let h : ℝ := 1 / (2*n)
      (∀ x : ℝ, (∃ i : ℕ, i < n ∧
        (x = 2*i*h ∨ x = 2*i*h + h ∨ x = 2*i*h + 2*h)) ↔
        ∃ j : ℕ, j ≤ 2*n ∧ x = j*h) ∧
      (∀ s : ℝ, (rkPath (force c) h a s n).1 = b ↔ s = startSlope (force c) h a b n) ∧
      (∀ i : ℕ, i ≤ n → shoot (force c) h a b n i - exactY c a b (2*i*h) =
        6*c 0*h^4*(2*i*h)*(1-2*i*h)) ∧
      (∀ r : ℝ, (∃ v, Solves (force c) r h a b n v) ∧
        ∀ v, Solves (force c) r h a b n v → ∀ j ≤ 2*n,
          v j - exactY c a b (j*h) = correction c r h (j*h)) ∧
      ∀ v w, Solves (force c) 0 h a b n v → Solves (force c) 1 h a b n w →
        ∀ i : ℕ, 0 < i → i < n →
          let x := 2*(i : ℝ)*h
          let e := |shoot (force c) h a b n i - exactY c a b x|
          0 < e ∧ 4*(n : ℝ)^2*e ≤ 3*|v (2*i) - exactY c a b x| ∧
            4*|w (2*i) - exactY c a b x| = e := by sorry

end OMA.S_mo_346557
end
