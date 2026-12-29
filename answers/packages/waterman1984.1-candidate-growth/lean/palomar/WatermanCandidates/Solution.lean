import WatermanCandidates.Homopolymers

namespace WatermanCandidatesChallenge

open WatermanCandidates

/-- Theorem 1. -/
theorem identical_optimum {α : Type*} (a : ℕ → α) (δ : α → α → ℝ)
    {w : ℕ → ℝ} (hw : GapLaw w) (hnonneg : ∀ x y, 0 ≤ δ x y)
    (hzero : ∀ x, δ x x = 0) (i j : ℕ) :
    IsOptimum a a δ w i j (prefixCost w i j) := by
  exact WatermanCandidates.identical_optimum a δ hw hnonneg hzero i j

/-- Theorem 2. -/
theorem horizontal_minimum {w : ℕ → ℝ} (hw : GapLaw w) (i j : ℕ) (hj : 0 < j) :
    IsLeast (horizontalChoices w i j) (horizontalCost w i j) := by
  exact WatermanCandidates.horizontal_minimum hw i j hj

/-- Theorem 3, characterization. -/
theorem new_candidate_iff (w : ℕ → ℝ) (i l : ℕ) :
    NewCandidate w i l ↔ l ≤ i ∨ w (l + 1 - i) = w (l - i) + w 1 := by
  exact WatermanCandidates.new_candidate_iff w i l

/-- Theorem 3, exact set. -/
theorem candidate_set_exact {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    candidateSet w i m = Finset.range (min (i + 1) m) := by
  exact WatermanCandidates.candidate_set_exact hstrict i m

/-- Theorem 3, cardinality. -/
theorem candidate_count {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (i m : ℕ) :
    (candidateSet w i m).card = min (i + 1) m := by
  exact WatermanCandidates.candidate_count hstrict i m

/-- Theorem 4, strict admission. -/
theorem strict_newborn {w : ℕ → ℝ} (hmono : StrictMono w) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    prefixCost w i l + w 1 < prefixCost w i k + w (l + 1 - k) := by
  exact WatermanCandidates.strict_newborn hmono i l k hli hkl

/-- Theorem 4, permanent domination. -/
theorem newer_dominates {w : ℕ → ℝ} (hmono : StrictMono w) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    prefixCost w i l + w (j - l) < prefixCost w i k + w (j - k) := by
  exact WatermanCandidates.newer_dominates hmono i l k j hli hkl hlj

/-- Theorem 5, exact enumeration count. -/
theorem raw_scan_formula {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) :
    3 * rawScanCount w n + n = n ^ 3 + 3 * n ^ 2 := by
  exact WatermanCandidates.raw_scan_formula hstrict n

/-- Theorem 5, cubic bounds. -/
theorem raw_scan_cubic_bounds {w : ℕ → ℝ}
    (hstrict : ∀ k : ℕ, 0 < k → w (k + 1) < w k + w 1) (n : ℕ) (hn : 1 ≤ n) :
    n ^ 3 ≤ 3 * rawScanCount w n ∧ rawScanCount w n ≤ n ^ 3 := by
  exact WatermanCandidates.raw_scan_cubic_bounds hstrict n hn

/-- Theorem 6, gap-law hypotheses. -/
theorem example_gap_law : GapLaw exampleGap := by
  exact WatermanCandidates.example_gap_law

/-- Theorem 6, strict increase. -/
theorem example_gap_strict_mono : StrictMono exampleGap := by
  exact WatermanCandidates.example_gap_strict_mono

/-- Theorem 6, strict subadditivity. -/
theorem example_gap_strict_subadditive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    exampleGap (a + b) < exampleGap a + exampleGap b := by
  exact WatermanCandidates.example_gap_strict_subadditive a b ha hb

/-- Theorem 6, strict concavity. -/
theorem example_gap_strict_concavity (k : ℕ) :
    exampleGap (k + 2) - exampleGap (k + 1) < exampleGap (k + 1) - exampleGap k := by
  exact WatermanCandidates.example_gap_strict_concavity k

/-- Theorem 6, unboundedness witness. -/
theorem example_gap_unbounded_lower (k : ℕ) : (k : ℝ) ≤ exampleGap k := by
  exact WatermanCandidates.example_gap_unbounded_lower k

/-- Theorem 6, maximal candidate count. -/
theorem example_maximal_candidate_count (m : ℕ) :
    (candidateSet exampleGap m m).card = m := by
  exact WatermanCandidates.example_maximal_candidate_count m

/-- Theorem 6, enumeration identity. -/
theorem example_scan_formula (n : ℕ) :
    3 * rawScanCount exampleGap n + n = n ^ 3 + 3 * n ^ 2 := by
  exact WatermanCandidates.example_scan_formula n

/-- Theorem 7, actual optimum. -/
theorem uniform_optimum {α : Type*} (a b : ℕ → α) (δ : α → α → ℝ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpair : ∀ i j : ℕ, δ (a i) (b j) = 2 * r) (i j : ℕ) :
    IsOptimum a b δ exampleGap i j (uniformCost r i j) := by
  exact WatermanCandidates.uniform_optimum a b δ r hr0 hr1 hpair i j

/-- Theorem 7, horizontal minimum. -/
theorem uniform_horizontal_minimum (r : ℝ) (hr : r ≤ 1) (i j : ℕ) (hj : 0 < j) :
    IsLeast (uniformHorizontalChoices r i j) (uniformHorizontalCost r i j) := by
  exact WatermanCandidates.uniform_horizontal_minimum r hr i j hj

/-- Theorem 7, historical set. -/
theorem uniform_candidate_set_exact (r : ℝ) (i m : ℕ) :
    uniformCandidateSet r i m = Finset.range (min (i + 1) m) := by
  exact WatermanCandidates.uniform_candidate_set_exact r i m

/-- Theorem 7, historical-set size. -/
theorem uniform_candidate_count (r : ℝ) (i m : ℕ) :
    (uniformCandidateSet r i m).card = min (i + 1) m := by
  exact WatermanCandidates.uniform_candidate_count r i m

/-- Theorem 7, strict admissions. -/
theorem uniform_strict_newborn (r : ℝ) (hr : r ≤ 1) (i l k : ℕ)
    (hli : l ≤ i) (hkl : k < l) :
    uniformCost r i l + exampleGap 1 < uniformCost r i k + exampleGap (l + 1 - k) := by
  exact WatermanCandidates.uniform_strict_newborn r hr i l k hli hkl

/-- Theorem 7, permanent domination. -/
theorem uniform_newer_dominates (r : ℝ) (hr : r ≤ 1) (i l k j : ℕ)
    (hli : l ≤ i) (hkl : k < l) (hlj : l < j) :
    uniformCost r i l + exampleGap (j - l) < uniformCost r i k + exampleGap (j - k) := by
  exact WatermanCandidates.uniform_newer_dominates r hr i l k j hli hkl hlj

end WatermanCandidatesChallenge
