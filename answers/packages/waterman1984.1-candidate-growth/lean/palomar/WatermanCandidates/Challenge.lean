import Mathlib

-- BEGIN SHARED DEFINITIONS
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
-- END SHARED DEFINITIONS

namespace WatermanCandidatesChallenge

open WatermanCandidates

/-- Theorem 1. -/
theorem identical_optimum {α : Type*} (a : ℕ → α) (δ : α → α → ℝ)
    {w : ℕ → ℝ} (hw : GapLaw w) (hnonneg : ∀ x y, 0 ≤ δ x y)
    (hzero : ∀ x, δ x x = 0) (i j : ℕ) :
    IsOptimum a a δ w i j (prefixCost w i j) := by
  sorry

/-- Theorem 2. -/
theorem horizontal_minimum {w : ℕ → ℝ} (hw : GapLaw w) (i j : ℕ) (hj : 0 < j) :
    IsLeast (horizontalChoices w i j) (horizontalCost w i j) := by
  sorry

/-- Theorem 3, characterization. -/
theorem new_candidate_iff (w : ℕ → ℝ) (i l : ℕ) :
    NewCandidate w i l ↔ l ≤ i ∨ w (l + 1 - i) = w (l - i) + w 1 := by
  sorry

/-- Theorem 3, exact set. -/
theorem candidate_set_exact {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    candidateSet w i m = Finset.range (min (i + 1) m) := by
  sorry

/-- Theorem 3, cardinality. -/
theorem candidate_count {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    (candidateSet w i m).card = min (i + 1) m := by
  sorry

/-- Theorem 4, strict admission. -/
theorem strict_newborn {w : ℕ → ℝ} (hmono : StrictMono w) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    prefixCost w i l + w 1 < prefixCost w i k + w (l + 1 - k) := by
  sorry

/-- Theorem 4, permanent domination. -/
theorem newer_dominates {w : ℕ → ℝ} (hmono : StrictMono w) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    prefixCost w i l + w (j - l) < prefixCost w i k + w (j - k) := by
  sorry

/-- Theorem 5, exact enumeration count. -/
theorem raw_scan_formula {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) :
    3 * rawScanCount w n + n = n ^ 3 + 3 * n ^ 2 := by
  sorry

/-- Theorem 5, cubic bounds. -/
theorem raw_scan_cubic_bounds {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) (hn : 1 ≤ n) :
    n ^ 3 ≤ 3 * rawScanCount w n ∧ rawScanCount w n ≤ n ^ 3 := by
  sorry

/-- Theorem 6, gap-law hypotheses. -/
theorem example_gap_law : GapLaw exampleGap := by
  sorry

/-- Theorem 6, strict increase. -/
theorem example_gap_strict_mono : StrictMono exampleGap := by
  sorry

/-- Theorem 6, strict subadditivity. -/
theorem example_gap_strict_subadditive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    exampleGap (a + b) < exampleGap a + exampleGap b := by
  sorry

/-- Theorem 6, strict concavity. -/
theorem example_gap_strict_concavity (k : ℕ) :
    exampleGap (k + 2) - exampleGap (k + 1) < exampleGap (k + 1) - exampleGap k := by
  sorry

/-- Theorem 6, unboundedness witness. -/
theorem example_gap_unbounded_lower (k : ℕ) : (k : ℝ) ≤ exampleGap k := by
  sorry

/-- Theorem 6, maximal candidate count. -/
theorem example_maximal_candidate_count (m : ℕ) :
    (candidateSet exampleGap m m).card = m := by
  sorry

/-- Theorem 6, enumeration identity. -/
theorem example_scan_formula (n : ℕ) :
    3 * rawScanCount exampleGap n + n = n ^ 3 + 3 * n ^ 2 := by
  sorry

/-- Theorem 7, actual optimum. -/
theorem uniform_optimum {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) (i j : ℕ) :
    IsOptimum a b δ exampleGap i j (uniformCost r i j) := by
  sorry

/-- Theorem 7, horizontal minimum. -/
theorem uniform_horizontal_minimum (r : ℝ) (hr : r ≤ 1) (i j : ℕ) (hj : 0 < j) :
    IsLeast (uniformHorizontalChoices r i j) (uniformHorizontalCost r i j) := by
  sorry

/-- Theorem 7, historical set. -/
theorem uniform_candidate_set_exact (r : ℝ) (i m : ℕ) :
    uniformCandidateSet r i m = Finset.range (min (i + 1) m) := by
  sorry

/-- Theorem 7, historical-set size. -/
theorem uniform_candidate_count (r : ℝ) (i m : ℕ) :
    (uniformCandidateSet r i m).card = min (i + 1) m := by
  sorry

/-- Theorem 7, strict admissions. -/
theorem uniform_strict_newborn (r : ℝ) (hr : r ≤ 1) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    uniformCost r i l + exampleGap 1 < uniformCost r i k + exampleGap (l + 1 - k) := by
  sorry

/-- Theorem 7, permanent domination. -/
theorem uniform_newer_dominates (r : ℝ) (hr : r ≤ 1) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    uniformCost r i l + exampleGap (j - l) < uniformCost r i k + exampleGap (j - k) := by
  sorry

end WatermanCandidatesChallenge
