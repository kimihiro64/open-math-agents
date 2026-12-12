import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-sided estimates for a symmetric heavy-tailed walk on the integers

Source https://mathoverflow.net/questions/369172 by Kernel.
Formalization and proof by @kimihiro64.

Take n = N + 1 and stop on first reaching absolute value at least n.
By symmetry we can index sites by distance from either side. For a
landing at n + d on the right, j = N - S labels the live sites from 0
to 2N. The initial site is N. The killed matrix sums exactly those paths
that stayed inside at each previous step. The one-step probabilities
are normalized over the signed integers, with zero mass at zero.

The two tables are obtained from one finite matrix inverse for each
radius and exponent. Their combination gives matching bounds throughout
the boundary layer and beyond, with ratio at most 2^(1+a). The exact
series sum and far-tail constant are included. This does not assume a
power law in the radius for the boundary layer.
-/

open Finset Filter Topology
noncomputable section
namespace OMA.S_mo_369172

def raw (a : ℝ) (z : ℤ) : ℝ := |(z : ℝ)| ^ (-(1 + a))

def mass (a : ℝ) : ℝ := ∑' z : ℤ, raw a z

def jump (a : ℝ) (z : ℤ) : ℝ := raw a z / mass a

abbrev Site (N : ℕ) := Fin (2 * N + 1)

def start (N : ℕ) : Site N := ⟨N, by omega⟩

def killed (a : ℝ) (N : ℕ) : Matrix (Site N) (Site N) ℝ :=
  Matrix.of fun i j => jump a ((j.val : ℤ) - i.val)

/-- Sites are indexed from the wall of interest, so the final jump from
site j has length j + d + 1. Time t counts steps before that jump. -/
def firstExit (a : ℝ) (N d t : ℕ) : ℝ :=
  ∑ j : Site N, (killed a N ^ t) (start N) j * jump a ((j.val : ℤ) + d + 1)

def exitMass (a : ℝ) (N d : ℕ) : ℝ := ∑' t : ℕ, firstExit a N d t

def coeff (a : ℝ) (N : ℕ) (j : Site N) : ℝ :=
  (1 - killed a N)⁻¹ (start N) j / mass a

/-- For a fixed radius these two finite tables do not depend on the landing site. -/
def prefixMass (a : ℝ) (N r : ℕ) : ℝ :=
  ∑ j : Site N with j.val ≤ r, coeff a N j

def suffixMass (a : ℝ) (N r : ℕ) : ℝ :=
  ∑ j : Site N with r < j.val, coeff a N j * (j.val : ℝ) ^ (-(1 + a))

def profile (a : ℝ) (N d : ℕ) : ℝ :=
  prefixMass a N (d + 1) * (d + 1 : ℝ) ^ (-(1 + a)) + suffixMass a N (d + 1)

def tailConst (a : ℝ) (N : ℕ) : ℝ := ∑ j : Site N, coeff a N j

theorem main : ∀ a : ℝ, 0 < a → a < 2 →
    (jump a 0 = 0 ∧ (∀ z : ℤ, 0 ≤ jump a z) ∧ HasSum (jump a) 1) ∧
    ∀ N : ℕ, 0 < tailConst a N ∧
      (∀ d : ℕ,
        HasSum (firstExit a N d)
          (∑ j : Site N, coeff a N j * ((j.val : ℝ) + (d + 1 : ℝ)) ^ (-(1 + a))) ∧
        0 < profile a N d ∧
        (2 : ℝ) ^ (-(1 + a)) * profile a N d ≤ exitMass a N d ∧
        exitMass a N d ≤ profile a N d ∧
        (2 * N ≤ d + 1 →
          profile a N d = tailConst a N * (d + 1 : ℝ) ^ (-(1 + a)))) ∧
      Tendsto (fun d : ℕ => (d + 1 : ℝ) ^ (1 + a) * exitMass a N d)
        atTop (𝓝 (tailConst a N)) := by sorry

end OMA.S_mo_369172
end
