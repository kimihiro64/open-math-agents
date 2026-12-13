import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Minimal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Evolving a finite lattice one bit at a time

Source https://mathoverflow.net/questions/322863 by Joseph Van Name.
Construction and formalization by @kimihiro64.

The question asks for further examples of algebraic structures built
by evolutionary search, explicitly suggesting lattices. We give a
construction in the proposed single-parent, nondecreasing-score model.
The semigroup and Laver table searches in the question serve as
examples. No learning oracle is needed.

A genome encodes a family of subsets of a finite set A. Keep the whole
set and flip a uniformly chosen membership bit at each trial. Choosing
the protected bit is a self-loop. Fitness is one precisely at closure
under binary intersections. A successful family is a lattice with
the inclusion order, intersection as meet, and the least available
superset of the union as join. This class is quite general. Any finite
nonempty lattice embeds as the family of its principal lower sets,
since intersections of such sets correspond to meets.

Let M be the number of subsets of A. A missing intersection r costs
(M+1) raised to its cardinality. Count each missing set only once.
Every incomplete genome has a strict improvement. In fact inserting
any missing intersection improves fitness. Over independent uniform
proposals the probability of remaining unfinished tends to zero, and
the mean number of proposals is at most M times the initial penalty.
This is a termination estimate and may be very large.

On three elements, the final conjunct gives a concrete run with ties,
a rejected deletion and a successful insertion. It produces the diamond
M₃ with three incomparable atoms. It is one possible run. There is no
claim that all runs yield that lattice or that outputs are uniform.
-/

open Finset Filter
noncomputable section
namespace OMA.S_mo_322863

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A family of subsets of the finite ground set. The top set is kept. -/
abbrev Family (A : Type) := Finset (Finset A)

def Meets (F : Family A) : Prop := ∀ u ∈ F, ∀ v ∈ F, u ∩ v ∈ F

/-- Distinct missing meets, counted once each regardless of witnesses. -/
def gaps (F : Family A) : Family A :=
  univ.filter fun r => r ∉ F ∧ ∃ u ∈ F, ∃ v ∈ F, u ∩ v = r

def weight (r : Finset A) : ℕ :=
  (Fintype.card (Finset A) + 1) ^ r.card

def penalty (F : Family A) : ℕ := ∑ r ∈ gaps F, weight r

def fitness (F : Family A) : ℝ := 1 / ((penalty F : ℝ) + 1)

/-- A one-bit proposal, with the bit for the full set protected. -/
def toggle (F : Family A) (r : Finset A) : Family A :=
  if r = univ then F else if r ∈ F then F.erase r else insert r F

/-- Stop at zero penalty. Otherwise accept exactly the nonworsening
mutations. Comparing natural numbers avoids rounding the fitness. -/
def evolve (F : Family A) (r : Finset A) : Family A :=
  if penalty F = 0 then F
  else if penalty (toggle F r) ≤ penalty F then toggle F r else F

/-- Probability of still being unfinished after n independent uniform
proposals. The recursion conditions on the first proposed bit. -/
def miss : ℕ → Family A → ℝ
  | 0, F => if penalty F = 0 then 0 else 1
  | n + 1, F =>
    (∑ r : Finset A, miss n (evolve F r)) / (Fintype.card (Finset A) : ℝ)

/-- Expected number of steps charged through horizon n, by the tail sum. -/
def cost (n : ℕ) (F : Family A) : ℝ := ∑ i ∈ Finset.range n, miss i F

/-- Require a genuine lattice on this carrier and this order.
The supremum must be the least available superset of the union. -/
def Realizes (F : Family A) : Prop :=
  ∃ L : Lattice ↥F, letI : Lattice ↥F := L; ∀ u v : ↥F, (u ≤ v ↔ u.val ⊆ v.val) ∧
      (u ⊓ v).val = u.val ∩ v.val ∧
      (∀ z : ↥F, (u ⊔ v).val ⊆ z.val ↔ u.val ∪ v.val ⊆ z.val)

/-- The four starting sets, two intermediate families, and the
five-element diamond ordered by inclusion. -/
def seed : Family (Fin 3) := {univ, {0}, {1}, {2}}
def first : Family (Fin 3) := insert {0, 1} seed
def second : Family (Fin 3) := insert {0, 2} first
def diamond : Family (Fin 3) := insert ∅ seed

theorem main :
    (∀ (A : Type) [Fintype A] [DecidableEq A] (F : Family A), univ ∈ F →
      (0 < fitness F ∧ fitness F ≤ 1) ∧
      (fitness F = 1 ↔ Meets F) ∧
      (fitness F = 1 → Realizes F ∧ ∀ r, evolve F r = F) ∧
      (∀ r, univ ∈ evolve F r ∧ fitness F ≤ fitness (evolve F r)) ∧
      (¬ Meets F → (gaps F).Nonempty ∧ ∀ r,
        (fitness F ≤ fitness (toggle F r) → evolve F r = toggle F r) ∧
        (fitness (toggle F r) < fitness F → evolve F r = F)) ∧
      (∀ r ∈ gaps F, evolve F r = insert r F ∧ fitness F < fitness (evolve F r)) ∧
      (∀ n : ℕ, 0 ≤ miss n F ∧ miss n F ≤ 1 ∧
        miss n F ≤ ((Fintype.card (Finset A) : ℝ) * penalty F) / (n + 1 : ℝ)) ∧
      Tendsto (fun n => miss n F) atTop (nhds 0) ∧
      (∃ m : ℝ, m ≤ (Fintype.card (Finset A) : ℝ) * penalty F ∧
        Tendsto (fun n => cost n F) atTop (nhds m))) ∧
    penalty seed = 1 ∧ evolve seed {0, 1} = first ∧
    evolve first {0, 2} = second ∧ penalty (toggle second {0}) = 10 ∧
    evolve second {0} = second ∧ evolve second {0, 2} = first ∧
    evolve first {0, 1} = seed ∧ evolve seed ∅ = diamond ∧
    diamond.card = 5 ∧ fitness diamond = 1 ∧ Realizes diamond := by sorry

end OMA.S_mo_322863
end
