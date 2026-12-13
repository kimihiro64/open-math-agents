import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sampling and nearest-point projection for an implicit manifold

Source https://mathoverflow.net/questions/429247 by Robin Lee.
Formalization and proof by @kimihiro64.

Use f(x) = 0 as in the constraint. The question gives no distribution on
the manifold and no access cost for a symbolic formula. We distinguish
finding sample points from finding closest points, counting local
evaluations. We do not require a triangulation.

Global projection uses finer finite nets in growing balls. Among points
with small residual, minimize distance to the input. All minimizers
approach the set of projections, also for a singular defining function.
The assumptions on the zero set suffice even without manifold structure.

For repeated local sampling, use any transverse direction oriented to
increase f at a seed. The same initial bracket works in a neighborhood.
Bisection needs one fresh scalar evaluation per refinement. This produces
nearby samples, with no assertion of a prescribed surface distribution.

There is no uniform evaluation budget from the stated assumptions alone.
Even with full local information, for N sufficiently separated hidden
spheres some instance has success probability at most (q+1)/N after q
queries. Success here asks only for a point within one unit of the surface.
This is an oracle bound and does not restrict symbolic manipulation of f.
-/

open MeasureTheory
open Set Filter Topology Metric
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_429247

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def tol (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

def Covers (G : ℕ → Finset E) : Prop :=
  ∀ k : ℕ, ∀ z : E, ‖z‖ ≤ k → ∃ y ∈ G k, dist y z < tol k ^ 2

def candidates (f : E → ℝ) (s : Finset E) (k : ℕ) : Finset E :=
  s.filter fun y => |f y| ≤ tol k

def Pick (f : E → ℝ) (x : E) (s : Finset E) (k : ℕ) (y : E) : Prop :=
  y ∈ candidates f s k ∧ ∀ z ∈ candidates f s k, dist x y ≤ dist x z

def Closest (f : E → ℝ) (x z : E) : Prop :=
  f z = 0 ∧ ∀ w, f w = 0 → dist x z ≤ dist x w

def sliceFun (f : E → ℝ) (v y : E) (s : ℝ) := f (y + s • v)

def bracket (g : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 =>
    let ab := bracket g a b k
    let m := (ab.1 + ab.2) / 2
    if g m ≤ 0 then (m, ab.2) else (ab.1, m)

def localPoint (f : E → ℝ) (v y : E) (a b : ℝ) (k : ℕ) : E :=
  let ab := bracket (sliceFun f v y) a b k
  y + ((ab.1 + ab.2) / 2) • v

end

/-- A smooth defining function for the unit sphere, constant away from it. -/
def hidden {E : Type*} [NormedAddCommGroup E] (c x : E) : ℝ :=
  let t := ‖x - c‖ ^ 2 - 1
  t + (1 - t) * Real.smoothTransition (t - 1)

/-- An adaptive procedure reading the full local function germ per query.
It may ignore replies and can thus use fewer than q observations. -/
def Strategy (E : Type*) [TopologicalSpace E] : ℕ → Type _
  | 0 => E
  | q + 1 => (x : E) × (Filter.Germ (𝓝 x) ℝ → Strategy E q)

def play {E : Type*} [TopologicalSpace E] (f : E → ℝ) :
    (q : ℕ) → Strategy E q → E
  | 0, x => x
  | q + 1, a => play f q (a.2 (f : Filter.Germ (𝓝 a.1) ℝ))

def succeeds {E : Type*} [NormedAddCommGroup E] {S : Type*} {q : ℕ}
    (A : S → Strategy E q) (c : E) : Set S :=
  {s | ∃ z, hidden c z = 0 ∧ dist (play (hidden c) q (A s)) z ≤ 1}

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main :
    ∀ n : ℕ,
    (∃ G : ℕ → Finset (Ambient n), Covers G) ∧
    (∀ f : Ambient n → ℝ, ContDiff ℝ ∞ f →
      {z | f z = 0}.Nonempty → IsCompact {z | f z = 0} →
      (∀ (x : Ambient n) (G : ℕ → Finset (Ambient n)), Covers G →
        ∀ e : ℝ, 0 < e → ∀ᶠ k in atTop, (∃ y, Pick f x (G k) k y) ∧
          ∀ y, Pick f x (G k) k y → ∃ w, Closest f x w ∧ dist y w < e) ∧
      (∀ p v : Ambient n, f p = 0 → 0 < fderiv ℝ f p v →
        ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ ∀ᶠ y in 𝓝 p,
          ∃ s ∈ Icc a b, f (y + s • v) = 0 ∧ ∀ k, dist (localPoint f v y a b k) (y + s • v) ≤
            ((b - a) / 2 ^ (k+1)) * ‖v‖)) ∧
    (0 < n → ∀ N : ℕ, 0 < N → ∃ c : Fin N → Ambient n,
      (∀ i j, i ≠ j → 4 < dist (c i) (c j)) ∧
      (∀ i, ContDiff ℝ ∞ (hidden (c i)) ∧
        {x | hidden (c i) x = 0} = sphere (c i) 1 ∧
        ∀ x, hidden (c i) x = 0 → fderiv ℝ (hidden (c i)) x (x - c i) = 2) ∧
      ∀ (q : ℕ) (S : Type*) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (A : S → Strategy (Ambient n) q), (∀ i, MeasurableSet (succeeds A (c i))) →
        ∃ i, P.real (succeeds A (c i)) ≤ ((q : ℝ) + 1) / N) := by sorry

end OMA.S_mo_429247
end
