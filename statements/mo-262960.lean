import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov chain approximation of a fractional diffusion

Source https://mathoverflow.net/questions/262960 by KNN.
Formalization and proof by @kimihiro64.

We interpret approximation on a fixed compact time interval, rescaled
to [0,1], with deterministic initial value. Use the continuous solution
of the equation, for any Hurst parameter in (0,1). The source assumes
existence and specifies neither an integration convention nor a numerical
method. Only the solution's joint laws enter the construction. Thus we
quantify over the continuous process X itself. The convergence here is
almost sure and uniform under a coupling.

For the chosen coefficients and noise law, integrate the indicators
of the quantized path cells to obtain the vector p. Alternatively use
the same cells for a convergent path scheme Y driven by the coefficients.
This uses joint probabilities, not just one-time marginals. It does not
require that X be Markov or that the coefficients determine a unique law.

Use the jump-chain definition of a finite continuous-time Markov chain.
At level n > 0 the first move chooses a word with law p. Each later
move advances its index until absorption. The independent unit exponential
waiting times are divided by n. Injective real labels make the current
word and index recoverable from the value. Level zero stays at x.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval ENNReal
noncomputable section
namespace OMA.S_mo_262960

def clocks : Measure (ℕ → ℝ) := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Measure.infinitePi (fun _ : ℕ => expMeasure 1)

def elapsed (u : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, u i

def phase (u : ℕ → ℝ) (n : ℕ) (t : I) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => elapsed u k ≤ n * (t : ℝ))).sup id

def grid (n k : ℕ) : I :=
  ⟨(min k n : ℕ) / (n : ℝ), by
    constructor
    · positivity
    by_cases hn : n = 0
    · simp [hn]
    · apply (div_le_iff₀ (show (0 : ℝ) < n by positivity)).mpr
      rw [one_mul]
      exact_mod_cast min_le_right k n⟩

abbrev Level (n : ℕ) := ↥(Finset.Icc (-((n : ℤ) ^ 2)) ((n : ℤ) ^ 2))
abbrev Word (n : ℕ) := Fin n → Level n
abbrev State (n : ℕ) := Option (Word n × Fin n)

def clip (n : ℕ) (z : ℤ) : Level n :=
  ⟨max (-((n : ℤ) ^ 2)) (min z ((n : ℤ) ^ 2)), Finset.mem_Icc.mpr
    ⟨le_max_left _ _, max_le (by linarith [sq_nonneg (n : ℤ)]) (min_le_right _ _)⟩⟩

def sample (n : ℕ) (f : C(I, ℝ)) : Word n :=
  fun i => clip n ⌊(n : ℝ) * f (grid n (i.val + 1))⌋

def weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(I, ℝ)) (n : ℕ) (w : Word n) : ℝ :=
  μ.real {ω | sample n (X ω) = w}

def visit {n : ℕ} (w : Word n) : ℕ → State n
  | 0 => none
  | k + 1 => if h : k < n then some (w, ⟨k, h⟩) else none

def target (x : ℝ) (n : ℕ) : State n → ℝ
  | none => x
  | some (w, i) => ((w i).val : ℝ) / n

/-- Only the first move reads the random word. Later moves use the
word already in the state, and the final state is absorbing. -/
def step {n : ℕ} (w : Word n) : State n → State n
  | none => visit w 1
  | some (v, i) =>
      if h : i.val + 1 < n then some (v, ⟨i.val + 1, h⟩) else some (v, i)

def trans (n : ℕ) (p : Word n → ℝ) (s j : State n) : ℝ :=
  ∑ w, if step w s = j then p w else 0

def generator (n : ℕ) (p : Word n → ℝ) (s j : State n) : ℝ :=
  (n : ℝ) * (trans n p s j - if s = j then 1 else 0)

def Valid (n : ℕ) (p : Word n → ℝ) : Prop :=
  (∀ s j, s ≠ j → 0 ≤ generator n p s j) ∧ (∀ s, ∑ j, generator n p s j = 0)

def run (n : ℕ) (label : State n → ℝ) (w : Word n) (u : ℕ → ℝ) (t : I) : ℝ :=
  label (visit w (phase u n t))

def Labelling (x : ℝ) (l : (n : ℕ) → State n → ℝ) : Prop :=
  ∀ n, Function.Injective (l n) ∧ l n none = x ∧
    ∀ i, dist (l n i) (target x n i) < 1 / ((n : ℝ) + 1)

/-- The finite joint law supplies the first branch probabilities. The
joint probabilities below express independence from the exponential
holding times. After the first branch the state contains the full word. -/
def ChainLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → C(I, ℝ)) (n : ℕ) : Prop :=
  let p := weight μ X n
  (∀ w, MeasurableSet {ω | sample n (X ω) = w}) ∧
  (∑ w, p w) = 1 ∧ (∀ w, 0 ≤ p w) ∧ Valid n p ∧
  (∀ (hn : 0 < n) (w : Word n), generator n p none (some (w, ⟨0, hn⟩)) = (n : ℝ) * p w) ∧
  (∀ (w : Word n) (i : Fin n) (j : State n), generator n p (some (w, i)) j =
    (n : ℝ) * ((if step w (some (w, i)) = j then 1 else 0) -
      if some (w, i) = j then 1 else 0)) ∧
  (∀ (w : Word n) (k : ℕ), k < n → visit w (k + 1) = step w (visit w k)) ∧
  (∀ w : Word n, step w (visit w n) = visit w n) ∧
  (∀ (w : Word n) (s : Finset ℕ) (B : ℕ → Set ℝ), (∀ i ∈ s, MeasurableSet (B i)) →
    (μ.prod clocks) ({ω | sample n (X ω) = w} ×ˢ (↑s : Set ℕ).pi B) =
      μ {ω | sample n (X ω) = w} * ∏ i ∈ s, expMeasure 1 (B i))

theorem main :
    IsProbabilityMeasure clocks ∧
    (∀ u : ℕ → ℝ, (∀ i, 0 < u i) → ∀ n k : ℕ, k ≤ n → ∀ t : I,
      k ≤ phase u n t ↔ elapsed u k ≤ n * (t : ℝ)) ∧
    ∀ x : ℝ, ∃ l : (n : ℕ) → State n → ℝ, Labelling x l ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → C(I, ℝ)), (∀ t, Measurable (fun ω => X ω t)) → (∀ᵐ ω ∂μ, X ω 0 = x) →
      (∀ n, ChainLaw μ X n) ∧
      (∀ᵐ z ∂μ.prod clocks, (∀ i, 0 < z.2 i) ∧
        (∀ n, run n (l n) (sample n (X z.1)) z.2 0 = x) ∧
        TendstoUniformly (fun n => run n (l n) (sample n (X z.1)) z.2) (X z.1) atTop) ∧
      ∀ Y : ℕ → Ω → C(I, ℝ), (∀ n t, Measurable (fun ω => Y n ω t)) →
        (∀ᵐ ω ∂μ, (∀ n, Y n ω 0 = x) ∧ Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) →
        (∀ n, ChainLaw μ (Y n) n) ∧
        ∀ᵐ z ∂μ.prod clocks, TendstoUniformly
          (fun n => run n (l n) (sample n (Y n z.1)) z.2) (X z.1) atTop := by sorry

end OMA.S_mo_262960
end
