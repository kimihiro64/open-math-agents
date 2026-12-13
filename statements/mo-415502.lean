import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Which pointwise tails are determined by Fourier data?

Source https://mathoverflow.net/questions/415502 by Victor Ramos.
Formalization and proof by @kimihiro64.

Use the displayed positive angular-frequency convention, real rate and
power, complex nonzero leading coefficient and a power-saving error.
With just existence of a transform there is no criterion for such a
pointwise tail. This already fails within L1, even for a rational
transform with a double pole. Its continuous example has power -1.

When a tail is promised, its parameters are determined in L1. Use the
three limits in order, ignoring null sets in any integrable representative
with the given data. For continuous f and integrable frequency data,
ordinary inversion gives a pointwise criterion and ordinary limits.
-/

open MeasureTheory Set Filter Topology Asymptotics
open scoped FourierTransform
noncomputable section
namespace OMA.S_mo_415502

/-- Positive sign, angular frequency as in the question. -/
def transform (f : ℝ → ℂ) (w : ℝ) : ℂ :=
  ∫ t : ℝ, f t * Complex.exp (↑(w * t) * Complex.I)

def rescale (F : ℝ → ℂ) (u : ℝ) : ℂ := F (-2 * Real.pi * u)

def scaled (f : ℝ → ℂ) (a v t : ℝ) : ℂ :=
  f t * (Real.exp (a * t) : ℂ) * ((t ^ v : ℝ) : ℂ)

/-- An additive error after scaling is equivalent to a relative error
in the original expression, since the leading constant is nonzero. -/
def Tail (f : ℝ → ℂ) (a v : ℝ) (C : ℂ) : Prop :=
  C ≠ 0 ∧ ∃ m : ℝ, 0 < m ∧ (fun t => scaled f a v t - C) =O[atTop] (fun t => t ^ (-m))

def rate (f : ℝ → ℂ) (t : ℝ) : ℝ := -Real.log ‖f t‖ / t

def power (f : ℝ → ℂ) (a t : ℝ) : ℝ :=
  (-Real.log ‖f t‖ - a * t) / Real.log t

def Recovers (f : ℝ → ℂ) (a v : ℝ) (C : ℂ) : Prop :=
  Tendsto (rate f) atTop (𝓝 a) ∧ Tendsto (power f a) atTop (𝓝 v) ∧
    Tendsto (scaled f a v) atTop (𝓝 C)

/-- All three large-time limits with null sets ignored. -/
def Reads (g : ℝ → ℂ) (a v : ℝ) (C : ℂ) : Prop :=
  Tendsto (rate g) (atTop ⊓ ae volume) (𝓝 a) ∧
  Tendsto (power g a) (atTop ⊓ ae volume) (𝓝 v) ∧
  Tendsto (scaled g a v) (atTop ⊓ ae volume) (𝓝 C)

theorem main :
    (∃ f g : ℝ → ℂ, Continuous f ∧ Integrable f ∧ Integrable g ∧
      transform f = transform g ∧
      (∀ u : ℝ, transform f u = 1 / (1 - (u : ℂ) * Complex.I) ^ 2) ∧
      Tail f 1 (-1) 1 ∧ ¬ ∃ b w D, Tail g b w D) ∧
    (∀ (f g : ℝ → ℂ) (a v : ℝ) (C : ℂ), Integrable f → Integrable g →
      transform f = transform g → Tail f a v C →
        Reads g a v C ∧ ∀ b w D, Tail g b w D → a = b ∧ v = w ∧ C = D) ∧
    (∀ (f : ℝ → ℂ) (a v : ℝ) (C : ℂ), Integrable f → Continuous f →
      Integrable (rescale (transform f)) →
      (Tail f a v C ↔ Tail (𝓕⁻ (rescale (transform f))) a v C) ∧
      (Tail f a v C → Recovers (𝓕⁻ (rescale (transform f))) a v C)) := by sorry

end OMA.S_mo_415502
end
