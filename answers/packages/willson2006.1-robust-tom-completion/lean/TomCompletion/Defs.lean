import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Cover
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The common, theorem-free mathematical model and data-only reconstruction rules.

The order is ancestry; arcs are its cover relation. The root is bottom and MRCA
is infimum. No pair-MRCA coverage or reconstruction conclusion is assumed.
-/

noncomputable section
namespace TomCompletion
open scoped BigOperators

variable {V : Type*} [SemilatticeInf V]

def BreadthTwo : Prop :=
  ∀ a b c : V, (a ⊓ b) ⊓ c = a ⊓ b ∨
    (a ⊓ b) ⊓ c = a ⊓ c ∨ (a ⊓ b) ⊓ c = b ⊓ c

/-- Every vertex omitted from the observed base has at least two children. -/
def Base [OrderBot V] (X : Set V) : Prop :=
  (⊥ : V) ∈ X ∧ ∀ v ∉ X, ∃ p q, v ⋖ p ∧ v ⋖ q ∧ p ≠ q

def OneParent (p v : V) : Prop := p ⋖ v ∧ ∀ q, q ⋖ v → q = p

def TwoParents (p q v : V) : Prop :=
  p ≠ q ∧ p ⋖ v ∧ q ⋖ v ∧ ∀ s, s ⋖ v → s = p ∨ s = q

/-- Originating weights and incoming-degree restrictions in Willson's model. -/
def TomOrigins [OrderBot V] (h : V → ℝ) : Prop :=
  h ⊥ = 0 ∧ (∀ v, 0 ≤ h v) ∧ ∀ v, v ≠ ⊥ →
    ((0 < h v ∧ ∃ p, OneParent p v) ∨
      ∃ p q, TwoParents p q v ∧ 0 < h p ∧ 0 < h q)

def PositiveGap (h : V → ℝ) (δ : ℝ) : Prop :=
  ∀ v, 0 < h v → δ ≤ h v

def depth [Fintype V] (h : V → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ u, if u ≤ v then h u else 0

/-- The originating-weight symmetric-difference distance in the source paper. -/
def originDistance [Fintype V] (h : V → ℝ) (v w : V) : ℝ := by
  classical
  exact ∑ u, if (u ≤ v ∧ ¬ u ≤ w) ∨ (u ≤ w ∧ ¬ u ≤ v) then h u else 0

def distance (H : V → ℝ) (v w : V) : ℝ :=
  H v + H w - 2 * H (v ⊓ w)

/-- Every strict ancestral interval increases depth by at least `δ`. -/
def RankGap (H : V → ℝ) (δ : ℝ) : Prop :=
  ∀ v w, v < w → δ ≤ H w - H v

abbrev Candidate (X : Set V) := X × X

def pairVertex {X : Set V} (p : Candidate X) : V := p.1.val ⊓ p.2.val

def minSix (a b c d e f : ℝ) : ℝ :=
  min a (min b (min c (min d (min e f))))

variable {I : Type*}

/-- The rooted overlap kernel computed from observed distances. -/
def overlap (D : I → I → ℝ) (root a b : I) : ℝ :=
  (D root a + D root b - D a b) / 2

def common (G : I → I → ℝ) (p q : I × I) : ℝ :=
  minSix (G p.1 p.2) (G p.1 q.1) (G p.1 q.2)
    (G p.2 q.1) (G p.2 q.2) (G q.1 q.2)

def completedDistance (G : I → I → ℝ) (p q : I × I) : ℝ :=
  G p.1 p.2 + G q.1 q.2 - 2 * common G p q

def ancestralSlack (G : I → I → ℝ) (p q : I × I) : ℝ :=
  2 * (G p.1 p.2 - common G p q)

/-- Candidate identity, using only the observed kernel and its error bound. -/
def sameCandidate (G : I → I → ℝ) (η : ℝ) (p q : I × I) : Prop :=
  |G p.1 p.2 - G q.1 q.2| ≤ 2 * η ∧ completedDistance G p q ≤ 4 * η

def ancestorCandidate (G : I → I → ℝ) (η : ℝ) (p q : I × I) : Prop :=
  ancestralSlack G p q ≤ 4 * η

def arcCandidate (G : I → I → ℝ) (η : ℝ) (p q : I × I) : Prop :=
  ancestorCandidate G η p q ∧ ¬ sameCandidate G η p q ∧
    ∀ s, ancestorCandidate G η p s → ancestorCandidate G η s q →
      sameCandidate G η s p ∨ sameCandidate G η s q

def KernelClose {X : Set V} (G : X → X → ℝ) (H : V → ℝ) (η : ℝ) : Prop :=
  ∀ a b, |G a b - H (a.val ⊓ b.val)| ≤ η

def DataClose {X : Set V} (D : X → X → ℝ) (H : V → ℝ) (ε : ℝ) : Prop :=
  ∀ a b, |D a b - distance H a.val b.val| ≤ ε

def clipped (x : ℝ) : ℝ := max 0 x

end TomCompletion
