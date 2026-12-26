import Mathlib

open scoped BigOperators

/-! Definitions copied verbatim into the independent Challenge.
The model is the ordinary block-gap alignment lattice.  An alignment of prefixes of lengths
`i,j` uses only the first `i,j` symbols of its input functions. -/
noncomputable section

namespace WatermanCandidates

def lengthDifference (i j : ℕ) : ℕ := i - j + (j - i)

structure GapLaw (w : ℕ → ℝ) : Prop where
  zero : w 0 = 0
  monotone : Monotone w
  subadditive : ∀ a b : ℕ, w (a + b) ≤ w a + w b

inductive Alignment {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (w : ℕ → ℝ) : ℕ → ℕ → ℝ → Prop where
  | empty : Alignment a b δ w 0 0 0
  | pair {i j : ℕ} {c : ℝ} : Alignment a b δ w i j c →
      Alignment a b δ w (i + 1) (j + 1) (c + δ (a i) (b j))
  | delete {i j : ℕ} {c : ℝ} (k : ℕ) : 0 < k → Alignment a b δ w i j c →
      Alignment a b δ w (i + k) j (c + w k)
  | insert {i j : ℕ} {c : ℝ} (k : ℕ) : 0 < k → Alignment a b δ w i j c →
      Alignment a b δ w i (j + k) (c + w k)

def IsOptimum {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ) (w : ℕ → ℝ)
    (i j : ℕ) (v : ℝ) : Prop :=
  Alignment a b δ w i j v ∧ ∀ c : ℝ, Alignment a b δ w i j c → v ≤ c

def prefixCost (w : ℕ → ℝ) (i j : ℕ) : ℝ := w (lengthDifference i j)

def horizontalCost (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if j ≤ i + 1 then w (i + 1 - j) + w 1 else w (j - i)

def horizontalChoices (w : ℕ → ℝ) (i j : ℕ) : Set ℝ :=
  {c | ∃ k : ℕ, k < j ∧ c = prefixCost w i k + w (j - k)}

def NewCandidate (w : ℕ → ℝ) (i l : ℕ) : Prop :=
  horizontalCost w i (l + 1) = prefixCost w i l + w 1

def candidateSet (w : ℕ → ℝ) (i m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun l => NewCandidate w i l)

def rawScanCount (w : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (candidateSet w (i + 1) (j + 1)).card

def exampleGap (k : ℕ) : ℝ := (k : ℝ) + (k : ℝ) / ((k : ℝ) + 1)

def adjustedGap (r : ℝ) (k : ℕ) : ℝ := exampleGap k - r * (k : ℝ)

def uniformCost (r : ℝ) (i j : ℕ) : ℝ :=
  2 * r * (min i j : ℕ) + exampleGap (lengthDifference i j)

def uniformHorizontalCost (r : ℝ) (i j : ℕ) : ℝ :=
  r * ((i : ℝ) + (j : ℝ)) + horizontalCost (adjustedGap r) i j

def uniformHorizontalChoices (r : ℝ) (i j : ℕ) : Set ℝ :=
  {c | ∃ k : ℕ, k < j ∧ c = uniformCost r i k + exampleGap (j - k)}

def UniformNewCandidate (r : ℝ) (i l : ℕ) : Prop :=
  uniformHorizontalCost r i (l + 1) = uniformCost r i l + exampleGap 1

def uniformCandidateSet (r : ℝ) (i m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter (fun l => UniformNewCandidate r i l)

end WatermanCandidates

end
