import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Tactic.LinearCombination

/-!
# Onsager-Machlup weights for a single real driver

Source https://mathoverflow.net/questions/224442 by tot.
Formalization and proof by @kimihiro64.

Both questions ask for an analogue of (1) for smooth curves. With one
real driver the real diffusion matrix has rank at most one and cannot
give the inverse metric in that formula. We take ordinary ambient tubes,
Euclidean on complex vectors and Frobenius on complex matrices. Matrices
are indexed by pairs. A fixed interval [0,2] suffices for a counterexample.

There is no general finite action of the stated kind. Even allowing a
common radius-dependent factor, no assignment of real actions works on
all smooth lifts of scalar controls starting at zero. The two curves in
the comparison both lie on the parabola of the diffusion. This does not
address weights in a different intrinsic metric or infinite actions.

The active entry is W + i W^2, with constant drift i and coefficient
1 + 2 i Re(z). The process is a pointwise function of the current
Brownian value. We verify the Itô equation directly by convergence in
mean square of uniform left-point sums for every terminal time.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace OMA.S_mo_224442

/-- Lift a scalar control to a parabola in one complex coordinate. -/
def liftPath (x : ℝ) : ℂ := (x : ℂ) + Complex.I * (x : ℂ) ^ 2

def rise (t : ℝ) : ℝ := 16 * Real.smoothTransition t

/-- Increments on a uniform grid with mesh d. -/
def inc {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (d : ℝ≥0) (i : ℕ) (ω : Ω) :=
  W ((↑i + 1) * d) ω - W (↑i * d) ω

def coeff (z : ℂ) : ℂ := 1 + 2 * Complex.I * (z.re : ℂ)

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def place (j : ι) (z : ℂ) : ι → ℂ := fun i => if i = j then z else 0

def curve (j : ι) (u : ℝ → ℝ) (t : ℝ) : ι → ℂ :=
  place j (liftPath (u t))

def driven {Ω : Type*} (j : ι) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ι → ℂ :=
  place j (liftPath (W t ω))

def drift (j : ι) : ι → ℂ := place j Complex.I

def noise (j : ι) (z : ι → ℂ) : ι → ℂ := place j (coeff (z j))

/-- The squared ambient Euclidean distance, Frobenius for a pair of indices. -/
def distSq (v w : ι → ℂ) : ℝ := ∑ i, ‖v i - w i‖ ^ 2

/-- Componentwise residual of the left-point sums for the Itô equation. -/
def residual {Ω : Type*} (j : ι) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (i : ι) (ω : Ω) : ℂ :=
  driven j W t ω i - driven j W 0 ω i - drift j i * (↑(t : ℝ) : ℂ) -
    ∑ k ∈ Finset.range n, noise j (driven j W (k * (t/n)) ω) i * (inc W (t/n) k ω : ℂ)

def ItoSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (j : ι) : Prop :=
  (∀ᵐ ω ∂P, driven j W 0 ω = 0 ∧ Continuous (fun t => driven j W t ω)) ∧
  ∀ (t : ℝ≥0) (i : ι),
    (∀ n : ℕ, 0 < n → Integrable (fun ω => ‖residual j W t n i ω‖ ^ 2) P) ∧
    Tendsto (fun n => ∫ ω, ‖residual j W t n i ω‖ ^ 2 ∂P) atTop (𝓝 0)

def mass {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (j : ι) (v : ℝ → ι → ℂ) (r : ℝ) : ℝ :=
  P.real {ω | ∀ t : ℝ≥0, t ≤ 2 → distSq (driven j W t ω) (v t) < r ^ 2}

end

open scoped ContDiff in
def Obstruction {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (j : ι) : Prop :=
  ItoSolution P W j ∧ ContDiff ℝ ∞ (noise j) ∧ (∀ z, noise j z ≠ 0) ∧
  (∀ v : ℝ → ι → ℂ, Continuous v → ∀ r : ℝ,
    NullMeasurableSet {w | ∀ t : ℝ≥0, t ≤ 2 → distSq (driven j W t w) (v t) < r ^ 2} P) ∧
  ContDiff ℝ ∞ (curve j rise) ∧ curve j rise 0 = 0 ∧
  Tendsto (mass P W j 0) (𝓝[>] 0) (𝓝 0) ∧
  (∀ r : ℝ, 0 < r → r ≤ 1 → mass P W j (curve j rise) r ≤
    mass P W j 0 r * (gaussianReal 0 1).real (Metric.ball (16 : ℝ) r)) ∧
  ¬ ∃ c : ℝ → ℝ, (∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ c r) ∧
    ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → u 0 = 0 →
      ∃ A : ℝ, Tendsto (fun r => c r * mass P W j (curve j u) r)
        (𝓝[>] 0) (𝓝 (Real.exp (-(1 / 2) * A)))

theorem main :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P → (∀ t, Measurable (W t)) →
    ∀ n : ℕ, 0 < n →
      (∀ j : Fin n × Fin n, Obstruction P W j) ∧ (∀ j : Fin n, Obstruction P W j) := by sorry

end OMA.S_mo_224442
end
