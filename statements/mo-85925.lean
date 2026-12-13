import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Alignment and stationary paths of labelled particles

Source: https://mathoverflow.net/questions/85925 (Samuel Reid)
Credit: @kimihiro64

Question 1 uses the displayed sum of squares, with the same translation,
proper rotation and scale for all points. The sum of individual distances
reported afterwards is a different functional. Translations act after
rotation here, equivalently before it at positive scale. We give existence
without factorization hypotheses and a formula given any real SVD of the
centered cross matrix. Dimension 47 means taking d = Fin 47.

For Question 2 work on [0,1] with the velocity v of the transformed path in
configuration space, not the separate gauge parameters. For regular curves
the unit tangent governs stationarity. We include the first variation, a
global length bound, a stationarity criterion for freely moving particles,
a test for each prescribed smooth infinitesimal motion, and a 3D example.
The request for further directions on curved spaces is discussed in the PR.
-/

open Matrix MeasureTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

noncomputable section
namespace OMA.S_mo_85925

variable {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]

/-- Orthogonal matrices in the spatial coordinates. -/
def Orth (M : Matrix d d ℝ) : Prop := Mᵀ * M = 1 ∧ M * Mᵀ = 1

/-- Only orientation-preserving rotations are admissible. -/
def ProperRotation (M : Matrix d d ℝ) : Prop := Orth M ∧ M.det = 1

/-- Sign correction in a least singular direction. -/
def signs (k : d) (δ : ℝ) (j : d) := if j = k then δ else 1

/-- Rotation from the SVD of source times target transpose, V diag(s) Uᵀ. -/
def fitRotation (U V : Matrix d d ℝ) (k : d) : Matrix d d ℝ :=
  U * diagonal (signs k (U.det * V.det)) * Vᵀ

/-- The columns of a cloud are the labelled particles. -/
def score (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) := (R * (X * Yᵀ)).trace

/-- The minimum singular value may be zero or repeated. -/
def Factors (X Y : Matrix d ι ℝ) (U V : Matrix d d ℝ) (s : d → ℝ) (k : d) : Prop :=
  Orth U ∧ Orth V ∧ 0 ≤ s k ∧ (∀ j, s k ≤ s j) ∧ X * Yᵀ = V * diagonal s * Uᵀ

/-- Centroid, centered cloud and its total squared radius. -/
def avg (X : Matrix d ι ℝ) (j : d) := (∑ i, X j i) / (Fintype.card ι : ℝ)

def centered (X : Matrix d ι ℝ) : Matrix d ι ℝ := Matrix.of fun j i => X j i - avg X j

def spread (X : Matrix d ι ℝ) := ∑ j, ∑ i, (X j i) ^ 2

def shift (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) (a : ℝ) : d → ℝ :=
  fun j => avg Y j - a * (R *ᵥ avg X) j

/-- Sum of squared distances, with translation in the output frame. -/
def residual (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) (a : ℝ) (t : d → ℝ) :=
  ∑ j, ∑ i, (a * (R * X : Matrix d ι ℝ) j i + t j - Y j i) ^ 2

/-- The least-squares scale for nonnegative scales. Choose 1 if every
source point coincides, when scale has no effect after translation. -/
def fitScale (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) : ℝ :=
  if spread (centered X) = 0 then 1 else
    max 0 (score (centered X) (centered Y) R / spread (centered X))

/-- The zero-scale case records exactly what happens if a genuine similarity
is required. Every positive-scale trial can then be strictly improved. -/
def BestFit (X Y : Matrix d ι ℝ) (R : Matrix d d ℝ) : Prop :=
  let b := fitScale X Y R
  ProperRotation R ∧ 0 ≤ b ∧
  (∀ (S : Matrix d d ℝ), ProperRotation S → ∀ a : ℝ, 0 ≤ a → ∀ t : d → ℝ,
    residual X Y R b (shift X Y R b) ≤ residual X Y S a t) ∧
  (b = 0 →
    Tendsto (fun a => residual X Y R a (shift X Y R a)) (𝓝[>] (0 : ℝ))
      (𝓝 (residual X Y R 0 (shift X Y R 0))) ∧
    ∀ (S : Matrix d d ℝ), ProperRotation S → ∀ a : ℝ, 0 < a → ∀ t : d → ℝ,
      residual X Y R (a / 2) (shift X Y R (a / 2)) < residual X Y S a t)

/-- Work with the velocity of the transformed particles on a unit time
interval. For labelled configurations use E = EuclideanSpace ℝ (ι × d). -/
def arc {E : Type} [NormedAddCommGroup E] (v : ℝ → E) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ‖v t‖

def heading {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℝ → E) (t : ℝ) :=
  ‖v t‖⁻¹ • v t

/-- Continuous velocity variations of integral zero are exactly the
derivatives of C¹ position variations vanishing at both endpoints. -/
def Stationary {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : ℝ → E) :=
  ∀ w : ℝ → E, ContinuousOn w (Icc 0 1) → (∫ t in Icc (0 : ℝ) 1, w t) = 0 →
    HasDerivAt (fun a : ℝ => arc (fun t => v t + a • w t)) 0 0

/-- Fixed-endpoint variations along a moving generator g. The derivative
of the position variation b(t) g(t) is the velocity variation. -/
def StationaryAlong {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v g : ℝ → E) : Prop :=
  ∀ b : ℝ → ℝ, ContDiff ℝ 1 b → b 0 = 0 → b 1 = 0 →
    HasDerivAt (fun a : ℝ => arc (fun t => v t + a • deriv (fun r => b r • g r) t)) 0 0

/-- A two-particle velocity in three dimensions, (3,0,0) and (0,4,0). -/
def threeVelocity : EuclideanSpace ℝ (Fin 2 × Fin 3) :=
  WithLp.toLp 2 (fun p => if p = (0, 0) then 3 else if p = (1, 1) then 4 else 0)

theorem main :
    (∀ (d ι : Type) [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]
      (X Y : Matrix d ι ℝ), ∃ R, BestFit X Y R) ∧
    (∀ (d ι : Type) [Fintype d] [DecidableEq d] [Fintype ι] [Nonempty ι]
      (X Y : Matrix d ι ℝ) (U V : Matrix d d ℝ) (s : d → ℝ) (k : d),
      Factors (centered X) (centered Y) U V s k → BestFit X Y (fitRotation U V k)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      (v : ℝ → E), ContinuousOn v (Icc 0 1) → (∀ t ∈ Icc 0 1, v t ≠ 0) →
        (∀ w : ℝ → E, ContinuousOn w (Icc 0 1) →
          HasDerivAt (fun a : ℝ => arc (fun t => v t + a • w t))
            (∫ t in Icc (0 : ℝ) 1, ⟪heading v t, w t⟫) 0) ∧
        (Stationary v ↔ ∃ c : E, ∀ t ∈ Icc (0 : ℝ) 1, heading v t = c) ∧
        (∀ x : ℝ → E, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt x (v t) t) →
          ‖x 1 - x 0‖ ≤ arc v ∧ (Stationary v → arc v = ‖x 1 - x 0‖)) ∧
        (∀ u' g : ℝ → E, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (heading v) (u' t) t) →
          ContDiff ℝ 1 u' → ContDiff ℝ 1 g →
          (StationaryAlong v g ↔ ∀ t ∈ Icc (0 : ℝ) 1, ⟪u' t, g t⟫ = 0))) ∧
    (Stationary (fun _ => threeVelocity) ∧ arc (fun _ => threeVelocity) = 5) := by sorry

end OMA.S_mo_85925
end
