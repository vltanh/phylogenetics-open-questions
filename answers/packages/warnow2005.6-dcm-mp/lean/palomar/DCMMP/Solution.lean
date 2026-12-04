import DCMMP.Defs

open scoped BigOperators Topology
open DCMMP Filter

namespace DCMMPChallenge

/-- Lemma 1, the penultimate threshold has the two clique triangles. -/
theorem penultimate_pair_set (m : Pair → ℝ) (hm : GoodThreshold m) :
    ∀ p : Pair, m p ≤ secondIfAcLargest m ↔ p ≠ .ac := by
  sorry

/-- Lemma 1, the model has a unique largest unsaturated mismatch. -/
theorem long_pair (h s r : ℝ) (hh : 0 < h) (hhs : h < s) (hs : s < 1)
    (hr : 0 < r) (hr1 : r < 1) : GoodThreshold (mismatch h s r) := by
  sorry

/-- Lemma 2, all pairwise differences of informative probabilities. -/
theorem score_differences (h s r : ℝ) :
    splitProb h s r .ac - splitProb h s r .ab =
      3 / 16 * (r * (s - h)^2 - 2 * (1 - r) * h * s * (1 + h*s)) ∧
    splitProb h s r .ab - splitProb h s r .ad =
      3 / 8 * (1 - r) * h * s * (1 + h*s) ∧
    splitProb h s r .ac - splitProb h s r .ad =
      3 / 16 * r * (s - h)^2 := by
  sorry

/-- Theorem 3, the star supplies a globally optimal MP candidate. -/
theorem output_globally_mp (c : (L : ℕ) → Alignment L → Finset Split)
    (out : (L : ℕ) → Alignment L → Split)
    (hc : HasStarRefinement c) (ho : SelectsMP c out)
    {L : ℕ} (x : Alignment L) (hL : 0 < L)
    (hstar : GoodThreshold (empiricalMismatch x)) :
    ∀ q : Split, splitCount x q ≤ splitCount x (out L x) := by
  sorry

/-- Theorem 3, exact limiting probability of recovering the true quartet. -/
theorem consistency_phase (h s r : ℝ)
    (hh : 0 < h) (hhs : h < s) (hs : s < 1) (hr : 0 < r) (hr1 : r < 1)
    (c : (L : ℕ) → Alignment L → Finset Split)
    (out : (L : ℕ) → Alignment L → Split)
    (hc : HasStarRefinement c) (ho : SelectsMP c out) :
    Tendsto (fun L => correctProb h s r out L .ab) atTop
      (𝓝 (if r < critical h s then (1 : ℝ)
          else if r = critical h s then (1 / 2 : ℝ) else 0)) := by
  sorry

/-- Theorem 3, exact probabilities in the rational interior counterexample. -/
theorem witness_probabilities :
    splitProb (1/4) (7/8) (15/16) .ab = 5583/262144 ∧
    splitProb (1/4) (7/8) (15/16) .ac = 21945/262144 ∧
    splitProb (1/4) (7/8) (15/16) .ad = 3945/262144 := by
  sorry

/-- Finite error bound just after Theorem 3. -/
theorem finite_success (h s r η Δ : ℝ) (L : ℕ) (q : Split)
    (hh : 0 < h) (hhs : h < s) (hs : s < 1) (hr : 0 < r) (hr1 : r < 1)
    (hL : 0 < L) (hη : 0 < η) (hΔ : 0 < Δ)
    (hsat : 2 * η ≤ 3 / 4 - mismatch h s r .ac)
    (hgap : ∀ p : Pair, p ≠ .ac → 3 * η ≤ mismatch h s r .ac - mismatch h s r p)
    (hscore : ∀ v : Split, v ≠ q → Δ ≤ splitProb h s r q - splitProb h s r v)
    (c : (l : ℕ) → Alignment l → Finset Split)
    (out : (l : ℕ) → Alignment l → Split)
    (hc : HasStarRefinement c) (ho : SelectsMP c out) :
    1 - 12 * Real.exp (-2 * (L : ℝ) * η^2) -
      2 * Real.exp (-(L : ℝ) * Δ^2 / 2) ≤ correctProb h s r out L q := by
  sorry

/-- The selection rule, local strict quartet regret under a half-edge radius. -/
theorem regret_unique (truth observed : Pair → ℝ) (f : ℝ) (q : Split)
    (hf : 0 < f) (herror : ∀ p, |observed p - truth p| < f / 2)
    (hgap : ∀ v : Split, v ≠ q → withinSum truth q + 2*f ≤ withinSum truth v) :
    quartetRegret observed q = 0 ∧
      ∀ v : Split, v ≠ q → 0 < quartetRegret observed v := by
  sorry

end DCMMPChallenge
