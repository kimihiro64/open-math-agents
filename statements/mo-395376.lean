import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Which collision data should a numerical scheme retain?

Source https://mathoverflow.net/questions/395376 by Malkoun.
Formalization and proof by @kimihiro64.

We address the Edit identified by the author as the actual question.
Use labelled configurations since a directed difference uses an ordered
pair. For an arbitrary family A of continuous scalar outputs, keep the
positions and take the closure of the graph. This is a completion for
the uniformity induced by those data. Only finite limits are added,
so this construction does not assert compactness. Every dense extension
retaining positions and those outputs factors uniquely through it.

For a weighted n-point rule (n = k+1), which includes the example in
the question, there is a finite test independent of the input function.
Keep the moments through degree k. Their continuous extendibility is
equivalent to that of every rule on C^k inputs. We allow arbitrary
collision patterns and rates and require no bounds on the weights.
The directional formula extends jointly. Forgetting order can lose a
sign, and even a rescaled configuration with three distinct limiting
points can lose data needed for second differences.

Related geometric approaches include Sinha's configuration spaces
https://arxiv.org/abs/math/0306385 and Ancona and Letendre's multijets
https://arxiv.org/abs/2307.10659. The proof below is a direct analytic
construction and does not require an identification with either space.
-/

open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace OMA.S_mo_395376

abbrev Point (d : ℕ) := Fin d → ℝ

abbrev Config (n d : ℕ) := {p : Fin n → Point d // Function.Injective p}

/-- A finite real-valued continuous extension along e. -/
def Extends {I J : Type} [TopologicalSpace J] (e : I → J) (a : I → ℝ) : Prop :=
  ∃ b : J → ℝ, Continuous b ∧ ∀ i, b (e i) = a i

def mono {m d : ℕ} (a : Fin m → Fin d) (x : Point d) : ℝ := ∏ j, x (a j)

def stencil {I : Type} {n d : ℕ} (p : I → Fin n → Point d)
    (w : I → Fin n → ℝ) (f : Point d → ℝ) (i : I) : ℝ :=
  ∑ j, w i j * f (p i j)

def Moments {I J : Type} [TopologicalSpace J] {k d : ℕ} (e : I → J)
    (p : J → Fin (k+1) → Point d) (w : I → Fin (k+1) → ℝ) : Prop :=
  ∀ m : ℕ, m ≤ k → ∀ a : Fin m → Fin d, Extends e (stencil (p ∘ e) w (mono a))

def graphMap {n d : ℕ} {ι : Type} (A : Config n d → ι → ℝ) (p : Config n d) :
    (Fin n → Point d) × (ι → ℝ) := (p.val,A p)

abbrev Keys (k d : ℕ) := Σ m : Fin (k+1), Fin m.val → Fin d

def dataMap {k d : ℕ} (w : Config (k+1) d → Fin (k+1) → ℝ)
    (p : Config (k+1) d) (a : Keys k d) : ℝ :=
  stencil Subtype.val w (mono a.2) p

/-- The two-point formula in the question, with its value at collision. -/
def quotientAt {d : ℕ} (f : Point d → ℝ) (z : Point d × Point d × ℝ) : ℝ :=
  if z.2.2 = 0 then fderiv ℝ f z.1 z.2.1
  else (f (z.1 + z.2.2 • z.2.1) - f z.1) / z.2.2

/-- In a three-point screen, the actual nodes are h times this configuration. -/
def triangle (u : ℝ) (i : Fin 3) (j : Fin 2) : ℝ :=
  if j = 0 then (i.val : ℝ) else if i = 1 then u else 0

def secondY (h : ℝ) (x : Fin 3 → Point 2) : ℝ :=
  (x 2 1 - 2 * x 1 1 + x 0 1) / h ^ 2

theorem main :
    (∀ (n d : ℕ) (ι : Type) (A : Config n d → ι → ℝ), Continuous A →
      IsEmbedding (graphMap A) ∧ IsComplete (closure (range (graphMap A))) ∧
      ∀ (J : Type) [TopologicalSpace J] (e : Config n d → J), DenseRange e →
        ∀ p : J → Fin n → Point d, Continuous p → (∀ i, p (e i) = i.val) →
        ((∀ r : ι, Extends e (fun i => A i r)) ↔
          ∃! G : J → (Fin n → Point d) × (ι → ℝ), Continuous G ∧
            (∀ i, G (e i) = graphMap A i) ∧ (∀ j, (G j).1 = p j) ∧
            ∀ j, G j ∈ closure (range (graphMap A)))) ∧
    (∀ (k d : ℕ) (I J : Type) [TopologicalSpace J] (e : I → J)
      (p : J → Fin (k+1) → Point d), Continuous p → ∀ w : I → Fin (k+1) → ℝ,
      (∀ f : Point d → ℝ, ContDiff ℝ k f → Extends e (stencil (p ∘ e) w f)) ↔
        Moments e p w) ∧
    (∀ (k d : ℕ) (w : Config (k+1) d → Fin (k+1) → ℝ), Continuous w →
      Continuous (dataMap w) ∧ ∀ f : Point d → ℝ, ContDiff ℝ k f →
        Extends (graphMap (dataMap w)) (stencil Subtype.val w f)) ∧
    (∀ (d : ℕ) (f : Point d → ℝ), ContDiff ℝ 1 f → Continuous (quotientAt f)) ∧
    (¬ ∃ g : ℝ → ℝ → ℝ, ∀ x y : ℝ, x ≠ y →
      g x y = g y x ∧ g x y = (y - x) / |y - x|) ∧
    (∀ u h : ℝ, 0 < h → Function.Injective (h • triangle u)) ∧
    (¬ ∃ G : (ℝ × (Fin 3 → Point 2)) → ℝ,
      ContinuousAt G (0, triangle 0) ∧ ∀ h : ℝ, 0 < h → ∀ u : ℝ,
        G (h, triangle u) = secondY h (h • triangle u)) := by sorry

end OMA.S_mo_395376
end
