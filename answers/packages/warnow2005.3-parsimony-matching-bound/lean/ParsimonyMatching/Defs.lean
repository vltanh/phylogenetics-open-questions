import Mathlib

/-! Finite split systems and score expressions for draft warnow2005.3. -/

open scoped BigOperators

namespace ParsimonyMatching

variable {X : Type} [Fintype X] [DecidableEq X]

def opposite (s : Finset X) : Finset X := Finset.univ \ s

def sameSplit (s t : Finset X) : Prop := s = t ∨ opposite s = t

def nontrivial (s : Finset X) : Prop := 2 ≤ s.card ∧ 2 ≤ (opposite s).card

def compatible (s t : Finset X) : Prop :=
  Disjoint s t ∨ Disjoint (opposite s) t ∨
    Disjoint s (opposite t) ∨ Disjoint (opposite s) (opposite t)

def displays (splits : Finset (Finset X)) (s : Finset X) : Prop :=
  ∃ t ∈ splits, sameSplit s t

def compatibleFamily (splits : Finset (Finset X)) : Prop :=
  ∀ s ∈ splits, ∀ t ∈ splits, compatible s t

def binarySystem (splits : Finset (Finset X)) : Prop :=
  compatibleFamily splits ∧
  (∀ s ∈ splits, nontrivial s) ∧
  (∀ s ∈ splits, ∀ t ∈ splits, sameSplit s t → s = t) ∧
  splits.card = Fintype.card X - 3

def projected (y s : Finset X) : Finset ↥y :=
  Finset.univ.filter (fun x => x.val ∈ s)

def displaysRestriction (y : Finset X) («partial» : Finset (Finset ↥y))
    (full : Finset (Finset X)) : Prop :=
  ∀ t : Finset ↥y, nontrivial t →
    (displays «partial» t ↔ ∃ s ∈ full, sameSplit (projected y s) t)

def projectionValid (y : Finset X) («partial» : Finset (Finset ↥y)) (s : Finset X) : Prop :=
  nontrivial (projected y s) → displays «partial» (projected y s)

def «extends» (required full : Finset (Finset X)) : Prop :=
  ∀ s ∈ required, displays full s

def feasible (required : Finset (Finset X)) (y : Finset X)
    («partial» : Finset (Finset ↥y)) (full : Finset (Finset X)) : Prop :=
  binarySystem full ∧ «extends» required full ∧ displaysRestriction y «partial» full

def weightOf (weight : Finset X → ℚ) (edges : Finset (Finset X)) : ℚ :=
  ∑ p ∈ edges, weight p

def isMatching (edges : Finset (Finset X)) : Prop :=
  (∀ p ∈ edges, p.card = 2) ∧
    (∀ p ∈ edges, ∀ q ∈ edges, p ≠ q → Disjoint p q)

noncomputable def allowed (edges required : Finset (Finset X))
    (y : Finset X) («partial» : Finset (Finset ↥y)) : Finset (Finset X) := by
  classical
  exact edges.filter
    (fun p => (∀ s ∈ required, compatible p s) ∧ projectionValid y «partial» p)

noncomputable def cherryWeight (weight : Finset X → ℚ)
    (edges full : Finset (Finset X)) : ℚ := by
  classical
  exact weightOf weight (edges.filter (displays full))

noncomputable def doubletonCost (weight : Finset X → ℚ)
    (edges full : Finset (Finset X)) : ℚ :=
  2 * weightOf weight edges - cherryWeight weight edges full

def matchingDualCost (y : X → ℚ) (oddSets : Finset (Finset X)) (z : Finset X → ℚ) : ℚ :=
  (∑ x : X, y x) + ∑ b ∈ oddSets, (((b.card : ℚ) - 1) / 2) * z b

end ParsimonyMatching
