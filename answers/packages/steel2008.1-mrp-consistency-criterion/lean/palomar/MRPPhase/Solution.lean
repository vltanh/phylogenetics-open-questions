module

public import MRPPhase.Results

public section

namespace MRPPhaseChallenge

open MRPPhase Filter
open scoped BigOperators

/-- Theorem 1, exact consistency for the independent exponential prefix law. -/
theorem consistency_criterion {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (hs : s.admissible) :
    consistent s truth ↔ ∀ rival : Candidate m, rival ≠ truth →
      Tendsto (fun n => cumMean s truth rival n / (1 + Real.sqrt (cumVar s truth rival n))) atTop atTop := by
  exact MRPPhase.consistency_criterion s truth hs

/-- Theorem 1, pairwise Gaussian approximation with moving mean and vanishing ties. -/
theorem divergent_variance {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (hs : s.admissible) (hv : Tendsto (cumVar s truth rival) atTop atTop) :
    Tendsto (fun n => pairWin s truth rival n -
      gaussianCDF (cumMean s truth rival n / Real.sqrt (cumVar s truth rival n))) atTop (𝓝 0) ∧
    Tendsto (pairTie s truth rival) atTop (𝓝 0) := by
  exact MRPPhase.divergent_variance s truth rival hs hv

/-- Section 2, RF weights of trees containing prescribed splits. -/
theorem refinement_weight {m : ℕ} (Y : Leaves m) (truth : Tree Y) (S : Splits m) (q : ℝ) :
    splitWeight Y truth S q =
      ∑ U : Tree Y, if S ⊆ U.val then q^(U.val ∩ truth.val).card else 0 := by
  exact MRPPhase.refinement_weight Y truth S q

/-- Theorem 2, unconditional positive fixed-parameter regions on the small shapes. -/
theorem small_fixed_parameter {m : ℕ} (truth : Candidate m) (beta : ℝ)
    (hb : 0 < beta) (hm : m = 4 ∨ m = 5) : consistent (rfConsensus m (fun _ => beta)) truth := by
  exact MRPPhase.small_fixed_parameter truth beta hb hm

/-- Theorem 2, three-cherry fixed-parameter consistency. -/
theorem three_cherry_fixed (truth : Candidate 6) (ht : threeCherry truth) (beta : ℝ)
    (hb : 0 < beta) : consistent (rfConsensus 6 (fun _ => beta)) truth := by
  exact MRPPhase.three_cherry_fixed truth ht beta hb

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
  exact MRPPhase.caterpillar_fixed truth ht beta hb

/-- Corollary 3, a single explicit criterion for six-taxon caterpillar consensus. -/
theorem caterpillar_schedule (truth : Candidate 6) (ht : caterpillar truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n =>
        (∑ i ∈ Finset.range n,
          phasePolynomial (Real.exp (2*beta i)) / caterpillarNormalizer (Real.exp (2*beta i))) /
        (1 + Real.sqrt (∑ i ∈ Finset.range n, (Real.exp (2*beta i))⁻¹))) atTop atTop := by
  exact MRPPhase.caterpillar_schedule truth ht beta hb

/-- Corollary 3, vanishing-signal criterion on the remaining small shapes. -/
theorem small_schedule {m : ℕ} (truth : Candidate m) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) (hm : m = 4 ∨ m = 5) :
    consistent (rfConsensus m beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
  exact MRPPhase.small_schedule truth beta hb hm

/-- Corollary 3, the same vanishing-signal criterion on the three-cherry shape. -/
theorem three_cherry_schedule (truth : Candidate 6) (ht : threeCherry truth) (beta : ℕ → ℝ)
    (hb : ∀ i, 0 ≤ beta i) :
    consistent (rfConsensus 6 beta) truth ↔
      Tendsto (fun n => (∑ i ∈ Finset.range n, min (beta i) 1) / Real.sqrt n) atTop atTop := by
  exact MRPPhase.three_cherry_schedule truth ht beta hb

end MRPPhaseChallenge
