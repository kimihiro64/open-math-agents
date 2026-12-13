import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# A regularized symplectic step for a two-body RF trap

Source https://mathoverflow.net/questions/442545 by michalt.
Formalization and proof by @kimihiro64.

The question asks for an integrator and whether to regularize. Use
Kustaanheimo–Stiefel coordinates for the relative motion only, with a
canonical clock. For background see https://arxiv.org/abs/1308.2314.
Take μ and M to be reduced and total mass, k the strength of the
attraction, x the separation vector and y the centre of mass followed by
time. V is the applied potential expressed in (x,y). This covers arbitrary
smooth periodic quadratic trap fields without assuming a decoupling of
the two particles. No particular field coefficients are supplied.

Initialize the last momentum so the extended physical energy vanishes.
Use hopf u = x and the cotangent lift pull u p. The lifted Hamiltonian
is separation times extended energy off collision. The numerical map
uses five explicit shears in fictitious time. Monitor y 3 for the desired
physical interval (up to ten periods in the question). Only the lifted
map is asserted at collision. Physical momentum recovery requires positive
separation. The question specifies no tolerance or reference step cost,
so the criterion is consistency, symplecticity and reversibility with a
smooth generator, without a uniform performance comparison.
-/

noncomputable section
namespace OMA.S_mo_442545

abbrev V3 := Fin 3 → ℝ
abbrev V4 := Fin 4 → ℝ
abbrev X := V4 × V4
abbrev Phase := X × X

def dot {n : ℕ} (v w : Fin n → ℝ) : ℝ := ∑ i, v i * w i

def pairX (x y : X) : ℝ := dot x.1 y.1 + dot x.2 y.2

def form (v w : Phase) : ℝ := pairX w.2 v.1 - pairX v.2 w.1

def coords (L : X →L[ℝ] ℝ) : X :=
  (fun i => L (Pi.single i 1, 0), fun i => L (0, Pi.single i 1))

def kick (F : X → ℝ) (h : ℝ) (z : Phase) : Phase :=
  (z.1, z.2 - h • coords (fderiv ℝ F z.1))

/-- Preservation on all tangent vectors, represented by curves through z. -/
def Symp (S : Phase → Phase) : Prop :=
  ∀ (c d : ℝ → Phase) (v w : Phase), c 0 = d 0 →
    HasDerivAt c v 0 → HasDerivAt d w 0 →
    ∃ u t, HasDerivAt (fun s => S (c s)) u 0 ∧
      HasDerivAt (fun s => S (d s)) t 0 ∧ form u t = form v w

/-- The derivative with respect to step size at zero is the Hamiltonian field. -/
def Consistent (H : Phase → ℝ) (S : ℝ → Phase → Phase) : Prop :=
  (∀ z, S 0 z = z) ∧ ∀ z, ∃ b : Phase,
    (∀ (c : ℝ → Phase) (v : Phase), c 0 = z → HasDerivAt c v 0 →
      HasDerivAt (fun s => S s (c s)) (v + b) 0) ∧
    ∀ (c : ℝ → Phase) (v : Phase), c 0 = z → HasDerivAt c v 0 →
      HasDerivAt (fun s => H (c s)) (form b v) 0

/-- Quarter turns exchanging a chosen position block with its momentum. -/
def turnU (z : Phase) : Phase := ((z.2.1, z.1.2), (-z.1.1, z.2.2))

def backU (z : Phase) : Phase := ((-z.2.1, z.1.2), (z.1.1, z.2.2))

def turnY (z : Phase) : Phase := ((z.1.1, z.2.2), (z.2.1, -z.1.2))

def backY (z : Phase) : Phase := ((z.1.1, -z.2.2), (z.2.1, z.1.2))

def layer (R T : Phase → Phase) (F : X → ℝ) (h : ℝ) (z : Phase) : Phase :=
  T (kick F h (R z))

def square {n : ℕ} (v : Fin n → ℝ) : ℝ := dot v v

def hopf (u : V4) : V3 :=
  ![u 0 ^ 2 + u 1 ^ 2 - u 2 ^ 2 - u 3 ^ 2,
    2 * (u 0 * u 2 + u 1 * u 3), 2 * (u 1 * u 2 - u 0 * u 3)]

def pull (u : V4) (p : V3) : V4 :=
  ![2 * (u 0 * p 0 + u 2 * p 1 - u 3 * p 2),
    2 * (u 1 * p 0 + u 3 * p 1 + u 2 * p 2),
    2 * (-u 2 * p 0 + u 0 * p 1 + u 1 * p 2),
    2 * (-u 3 * p 0 + u 1 * p 1 - u 0 * p 2)]

def vertical (u : V4) : V4 := ![-u 1, u 0, -u 3, u 2]

def gauge (z : Phase) : ℝ := dot z.2.1 (vertical z.1.1)

/-- Y contains the centre of mass and physical time. Its dual contains
total momentum and the momentum conjugate to time. -/
def bulk (M : ℝ) (P : V4) : ℝ :=
  (P 0 ^ 2 + P 1 ^ 2 + P 2 ^ 2) / (2 * M) + P 3

def physical (μ M k : ℝ) (V : V3 × V4 → ℝ) (x p : V3) (y P : V4) : ℝ :=
  square p / (2 * μ) + bulk M P + V (x, y) - k / Real.sqrt (square x)

def regular (μ M k : ℝ) (V : V3 × V4 → ℝ) (z : Phase) : ℝ :=
  square z.2.1 / (8 * μ) + square z.1.1 *
    (bulk M z.2.2 + V (hopf z.1.1, z.1.2)) - k

def free (μ : ℝ) (x : X) : ℝ := square x.1 / (16 * μ)

def clockPart (M : ℝ) (x : X) : ℝ := square x.1 * bulk M x.2 / 2

def trapPart (k : ℝ) (V : V3 × V4 → ℝ) (x : X) : ℝ :=
  square x.1 * V (hopf x.1, x.2) - k

def step (μ M k : ℝ) (V : V3 × V4 → ℝ) (h : ℝ) (z : Phase) : Phase :=
  let a := layer turnU backU (free μ) h
  let b := layer turnY backY (clockPart M) h
  a (b (kick (trapPart k V) h (b (a z))))

/-- Physical relative momentum for a horizontal lifted state off collision. -/
def readP (u q : V4) : V3 :=
  ![(u 0 * q 0 + u 1 * q 1 - u 2 * q 2 - u 3 * q 3) / (2 * square u),
    (u 2 * q 0 + u 3 * q 1 + u 0 * q 2 + u 1 * q 3) / (2 * square u),
    (-u 3 * q 0 + u 2 * q 1 + u 1 * q 2 - u 0 * q 3) / (2 * square u)]

theorem main :
    (∀ x : V3, ∃ u, hopf u = x) ∧
    (∀ u : V4, Real.sqrt (square (hopf u)) = square u) ∧
    (∀ (p : V3) (c : ℝ → V4) (v : V4), HasDerivAt c v 0 →
      HasDerivAt (fun s => dot p (hopf (c s))) (dot (pull (c 0) p) v) 0) ∧
    (∀ (u : V4) (p : V3), dot (pull u p) (vertical u) = 0) ∧
    (∀ (u : V4) (p : V3), 0 < square u → readP u (pull u p) = p) ∧
    (∀ u q : V4, 0 < square u → dot q (vertical u) = 0 → pull u (readP u q) = q) ∧
    ∀ μ M k : ℝ, 0 < μ → 0 < M → 0 < k → ∀ V : V3 × V4 → ℝ, ContDiff ℝ 2 V →
      (∀ (u : V4) (p : V3) (y P : V4), 0 < square u →
        regular μ M k V ((u,y),(pull u p,P)) =
          square u * physical μ M k V (hopf u) p y P) ∧
      ContDiff ℝ 2 (regular μ M k V) ∧
      (∀ h, Symp (step μ M k V h)) ∧
      (∀ h z, step μ M k V (-h) (step μ M k V h z) = z) ∧
      Consistent (regular μ M k V) (step μ M k V) ∧
      (∀ h z, gauge (step μ M k V h z) = gauge z) ∧
      (∀ h z, (step μ M k V h z).1.2 3 =
        z.1.2 3 + h * square (layer turnU backU (free μ) h z).1.1) := by sorry

end OMA.S_mo_442545
end
