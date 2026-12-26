import Mathlib

/-!
Definitions for the source-reviewed CycleBME proof draft.

A `CladeSystem` records the finite leaf-set representation of a full binary
rooted tree. Its fields are the standard Kraft, laminarity, and ancestor-count
properties; they are not an assertion of the new packing bound. The manuscript
states explicitly that translation from an adjacency-list binary tree into this
standard rooted-clade interface is background, not implemented here.
-/

namespace CycleBME

open scoped BigOperators

noncomputable section

/-- Probability of following a prescribed binary path of `d` edges. -/
def dyadic (d : ℕ) : ℝ := (1 / 2 : ℝ) ^ d

/-- All four quadrants of the two oriented splits are nonempty. -/
def Incompatible {α : Type*} [DecidableEq α]
    (X A B : Finset α) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧
    (B \ A).Nonempty ∧ (X \ (A ∪ B)).Nonempty

/-- The standard finite clade interface for one rooted binary component. -/
structure CladeSystem (α : Type*) [DecidableEq α] where
  leaves : Finset α
  nodes : Finset (Finset α)
  depth : α → ℕ
  node_subset : ∀ U ∈ nodes, U ⊆ leaves
  laminar : ∀ U ∈ nodes, ∀ V ∈ nodes,
    Disjoint U V ∨ U ⊆ V ∨ V ⊆ U
  kraft : ∑ x ∈ leaves, dyadic (depth x) = 1
  ancestor_count : ∀ x ∈ leaves,
    (nodes.filter (fun U => x ∈ U)).card = depth x + 1

/-- Clade mass is its actual sum of descendant-leaf probabilities. -/
def CladeSystem.mass {α : Type*} [DecidableEq α]
    (A : CladeSystem α) (U : Finset α) : ℝ :=
  ∑ x ∈ A.leaves, if x ∈ U then dyadic (A.depth x) else 0

/-- Expected depth under fair independent binary branching. -/
def CladeSystem.expectedDepth {α : Type*} [DecidableEq α]
    (A : CladeSystem α) : ℝ :=
  ∑ x ∈ A.leaves, (A.depth x : ℝ) * dyadic (A.depth x)

/-- The exact weight of a finite relation between two clade systems. -/
def pairMass {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop) : ℝ := by
  classical
  exact ∑ U ∈ A.nodes, A.mass U *
    ∑ V ∈ B.nodes, if R U V then B.mass V else 0

/-- Every distinct admitted pair gives an incompatible split. -/
def PairwiseIncompatiblePairs {α : Type*} [DecidableEq α]
    (X : Finset α) (A B : CladeSystem α)
    (R : Finset α → Finset α → Prop) : Prop :=
  ∀ U ∈ A.nodes, ∀ V ∈ B.nodes, R U V →
  ∀ U' ∈ A.nodes, ∀ V' ∈ B.nodes, R U' V' →
  (U ≠ U' ∨ V ≠ V') → Incompatible X (U ∪ V) (U' ∪ V')

/-- The weaker exact hypothesis of the two-component packing lemma. -/
def NoNestedUnions {α : Type*} [DecidableEq α]
    (A B : CladeSystem α) (R : Finset α → Finset α → Prop) : Prop :=
  ∀ U ∈ A.nodes, ∀ V ∈ B.nodes, R U V →
  ∀ U' ∈ A.nodes, ∀ V' ∈ B.nodes, R U' V' →
  (U ≠ U' ∨ V ≠ V') → ¬ (U ∪ V ⊆ U' ∪ V')

/-- Published low-cut formula in the normalization used in this package. -/
def cutDeficit (w : ℝ) : ℝ := max 0 (2 - w)

/-- Explicit bound for one pairwise incompatible family. -/
def familyBound (n h : ℕ) : ℝ :=
  3 * (h : ℝ) + 4 + (n : ℝ) * dyadic h

/-- Uniform finite-size lower certificate; the odd singleton costs at most one. -/
def cycleLower (n h : ℕ) : ℝ :=
  2 * (n : ℝ) - 2 * familyBound n h - 1

end
end CycleBME
