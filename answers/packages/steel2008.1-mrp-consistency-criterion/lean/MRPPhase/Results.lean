module

public import MRPPhase.Model

@[expose] public section

namespace MRPPhase

open Filter
open scoped BigOperators

-- BEGIN CRITERION TARGET
/-- Theorem 1, exact consistency for the independent exponential prefix law. -/
theorem consistency_criterion {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (hs : s.admissible) :
    consistent s truth ↔ ∀ rival : Candidate m, rival ≠ truth →
      Tendsto (fun n => cumMean s truth rival n / (1 + Real.sqrt (cumVar s truth rival n))) atTop atTop := by
-- END CRITERION TARGET
  -- Split into divergent cumulative variance and summable deviations from the true input.
  sorry

-- BEGIN NORMAL TARGET
/-- Theorem 1, pairwise Gaussian approximation with moving mean and vanishing ties. -/
theorem divergent_variance {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (hs : s.admissible) (hv : Tendsto (cumVar s truth rival) atTop atTop) :
    Tendsto (fun n => pairWin s truth rival n -
      gaussianCDF (cumMean s truth rival n / Real.sqrt (cumVar s truth rival n))) atTop (𝓝 0) ∧
    Tendsto (pairTie s truth rival) atTop (𝓝 0) := by
-- END NORMAL TARGET
  -- Establish the bounded triangular-array Lindeberg limit and uniform CDF convergence.
  sorry

-- BEGIN REFINEMENT TARGET
/-- Section 2, RF weights of trees containing prescribed splits. -/
theorem refinement_weight {m : ℕ} (Y : Leaves m) (truth : Tree Y) (S : Splits m) (q : ℝ) :
    splitWeight Y truth S q =
      ∑ U : Tree Y, if S ⊆ U.val then q^(U.val ∩ truth.val).card else 0 := by
-- END REFINEMENT TARGET
  -- Expand the binomial and interchange the two finite sums.
  sorry

-- BEGIN SMALL TARGET
/-- Theorem 2, unconditional positive fixed-parameter regions on the small shapes. -/
theorem small_fixed_parameter {m : ℕ} (truth : Candidate m) (beta : ℝ)
    (hb : 0 < beta) (hm : m = 4 ∨ m = 5) : consistent (rfConsensus m (fun _ => beta)) truth := by
-- END SMALL TARGET
  -- Use the finite coefficient test for all quartet and quintet rivals.
  sorry

-- BEGIN THREE TARGET
/-- Theorem 2, three-cherry fixed-parameter consistency. -/
theorem three_cherry_fixed (truth : Candidate 6) (ht : threeCherry truth) (beta : ℝ)
    (hb : 0 < beta) : consistent (rfConsensus 6 (fun _ => beta)) truth := by
-- END THREE TARGET
  -- Each rival numerator has positive shifted coefficients after the constant term.
  sorry

-- BEGIN PHASE TARGET
/-- Theorem 2, the three sharp regimes for the six-taxon caterpillar. -/
theorem caterpillar_fixed (truth : Candidate 6) (ht : caterpillar truth) (beta : ℝ)
    (hb : 0 ≤ beta) :
    (1 < criticalQ ∧ phasePolynomial criticalQ = 0 ∧
      ∀ q : ℝ, 1 < q → phasePolynomial q = 0 → q = criticalQ) ∧
    (beta < criticalBeta → Tendsto (optProbability (rfConsensus 6 (fun _ => beta)) truth false)
      atTop (𝓝 0)) ∧
    (beta = criticalBeta → ∀ strict : Bool,
      Tendsto (optProbability (rfConsensus 6 (fun _ => beta)) truth strict) atTop (𝓝 (1/2))) ∧
    (criticalBeta < beta → consistent (rfConsensus 6 (fun _ => beta)) truth) := by
-- END PHASE TARGET
  -- Isolate the unique competing cubic and apply the pairwise probability estimates.
  sorry

-- BEGIN SCHEDULE TARGET
/-- Corollary 3, a single explicit criterion for six-taxon caterpillar consensus. -/
theorem caterpillar_schedule (truth : Candidate 6) (ht : caterpillar truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n =>
        (∑ i ∈ Finset.range n,
          phasePolynomial (Real.exp (2*beta i)) / caterpillarNormalizer (Real.exp (2*beta i))) /
        (1 + Real.sqrt (∑ i ∈ Finset.range n, (Real.exp (2*beta i))⁻¹))) atTop atTop := by
-- END SCHEDULE TARGET
  -- Compare all means with the NNI rival and both variance scales with q⁻¹.
  sorry

-- BEGIN DECAY TARGET
/-- Corollary 3, vanishing-signal criterion on the remaining small shapes. -/
theorem small_schedule {m : ℕ} (truth : Candidate m) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) (hm : m = 4 ∨ m = 5) :
    consistent (rfConsensus m beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
-- END DECAY TARGET
  -- Use the uniform mean bounds and the compact-interval variance lower bound.
  sorry

-- BEGIN THREEDECAY TARGET
/-- Corollary 3, the same vanishing-signal criterion on the three-cherry shape. -/
theorem three_cherry_schedule (truth : Candidate 6) (ht : threeCherry truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
-- END THREEDECAY TARGET
  -- The six-leaf three-cherry coefficient audit yields the same bounds.
  sorry

end MRPPhase
