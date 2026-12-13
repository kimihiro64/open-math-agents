import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Independent
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Order.Preorder.Chain
import Mathlib.Analysis.Convex.Hull

/-!
# Simplicial complexes for word meanings

Source https://mathoverflow.net/questions/476449 by Orges Leka.
Formalization and proof by @kimihiro64.

The two primary questions ask how a complex is obtained and for a
mathematically specified toy model. Park, Choe, Jiang and Veitch,
https://arxiv.org/abs/2406.01506, Definition 7, take a convex hull.
Their WordNet experiment uses sets of words from descendant synsets.
For example, a word for a particular animal can occur in both the
mammal and animal sets. The vectors require extra model data. In (5.2)
the direction is a normalized inverse-covariance-weighted mean of
unembeddings (using a pseudoinverse), scaled by projecting the mean
onto that direction. Theorem 8 concerns orthogonality of contrasts.
These operations do not select a triangulation of each word.

Here is one explicit choice. Take W to be the vocabulary relevant
to the concept, A a finite set of binary attributes, and Y each
attribute's word set. Work with indicator vectors instead of learned
representations. Attribute inclusion can be recovered from coordinate
inequalities on the hull. Faces are nonempty chains of distinct
profiles in the product order, as in the staircase triangulation
of the cube (compare Stanley, Two poset polytopes, 1986).
This also defines a complex for incomplete vocabularies.

The theorem gives a membership test, characterizes precisely when the
complex fills the polytope, and exhibits a cone point in that case
for a nonempty vocabulary. The example models vehicles with two
binary choices in independent coordinate lines. Each factor is a
segment, and the hull of their joint assignments is the square.
Two different complexes fill this very same square on exactly its
four vertices. Thus choosing faces really does require an extra rule.
The theorem concerns this construction and ambiguity. It makes no
statistical claim about trained models.
-/

open Set
noncomputable section
namespace OMA.S_mo_476449

variable {A : Type}

/-- Binary features indexed by A. -/
def Bits (v : A → ℝ) : Prop := ∀ i, v i = 0 ∨ v i = 1

/-- An attribute is a subset of the vocabulary, for instance words
occurring in descendant synsets. Each distinct joint profile is a vertex. -/
def profile {W : Type} (Y : A → Set W) (w : W) : A → ℝ := by
  classical
  exact fun i => if w ∈ Y i then 1 else 0

def cut (x : A → ℝ) (t : ℝ) : A → ℝ := fun i => if t ≤ x i then 1 else 0

def ClosedProfiles (V : Set (A → ℝ)) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, u ⊓ v ∈ V ∧ u ⊔ v ∈ V

def Face (V : Set (A → ℝ)) (s : Finset (A → ℝ)) : Prop :=
  s.Nonempty ∧ (↑s : Set (A → ℝ)) ⊆ V ∧ IsChain (· ≤ ·) (↑s : Set (A → ℝ))

/-- Two binary choices, e.g. electric vs combustion and van vs sedan.
The vocabulary consists of all four assignments. -/
def toy (i : Bool) : Set (Bool → Bool) := {w | w i = true}

def Square : Set (Bool → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}

theorem main :
    (∀ (A W : Type) [Fintype A] (Y : A → Set W),
      (∀ i j : A, Y i ⊆ Y j ↔
        ∀ x ∈ convexHull ℝ (Set.range (profile Y)), x i ≤ x j) ∧
      ∃ K : Geometry.SimplicialComplex ℝ (A → ℝ),
        (∀ s, s ∈ K.faces ↔ Face (Set.range (profile Y)) s) ∧
        (∀ x, x ∈ K.space ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          ∀ t : ℝ, 0 < t → t ≤ 1 → cut x t ∈ Set.range (profile Y)) ∧
        (K.space = convexHull ℝ (Set.range (profile Y)) ↔
          ClosedProfiles (Set.range (profile Y))) ∧
        ((Set.range (profile Y)).Nonempty → ClosedProfiles (Set.range (profile Y)) →
          ∃ z ∈ Set.range (profile Y), ∀ s ∈ K.faces, ∃ t ∈ K.faces,
            ∀ v, v ∈ t ↔ v = z ∨ v ∈ s)) ∧
    convexHull ℝ (Set.range (profile toy)) = Square ∧
    ∃ K L : Geometry.SimplicialComplex ℝ (Bool → ℝ),
      K ≠ L ∧ K.space = Square ∧ L.space = Square ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ K.faces ↔ Bits v) ∧
      (∀ v, ({v} : Finset (Bool → ℝ)) ∈ L.faces ↔ Bits v) ∧
      (∀ s, s ∈ K.faces ↔ Face (Set.range (profile toy)) s) := by sorry

end OMA.S_mo_476449
end
