import VoteWeights.Defs

open Filter VoteWeights
open scoped BigOperators Classical

namespace VoteWeightsChallenge

theorem unweighted_two_voters (v : Fin 2 → Vote) (constrained : Bool) :
    majority constrained v ↔ ∃ i, v i = Vote.yes := by
  sorry

theorem posterior_edge_odds {k : ℕ} (π : ℝ) (q r : Fin k → ℝ) (v : Fin k → Vote)
    (p : π ∈ Set.Ioo 0 1) (covers : ∀ i, q i ∈ Set.Ioo 0 1)
    (accuracy : ∀ i, r i ∈ Set.Ioo 0 1) :
    voteOdds π q r v = (π / (1 - π)) * (∏ i : Fin k, accuracyOdds (r i) (v i)) := by
  sorry

theorem agreement_factorization {k : ℕ} (π : ℝ) (q r : Fin k → ℝ)
    (i j : Fin k) (distinct : i ≠ j) :
    pairMoment π q r i j = (q i * (2 * r i - 1)) * (q j * (2 * r j - 1)) := by
  sorry

theorem cross_mask_count {m r : ℕ} (fragment : Fin m → Option (Fin r)) :
    crossPotential fragment = m ^ 2 -
      (Finset.univ.filter fun i => (fragment i).isSome = true).card ^ 2 := by
  sorry

theorem cvc_wcc_phase {r : ℕ} (several : 2 ≤ r)
    (fragment : (m : ℕ) → Fin m → Option (Fin r))
    (a b c ρ critical : ℝ) (share : Fin r → ℝ) (threshold : ℕ → ℝ)
    (a_pos : 0 < a) (b_nonneg : 0 ≤ b) (c_pos : 0 < c) (abstain : ρ ∈ Set.Ioo 0 1)
    (each : ∀ i, 0 < share i) (total : (∑ i, share i) = 1 - ρ)
    (critical_gt : c < critical) (critical_eq : degreeRate c critical = 1)
    (rounding : ∃ C, ∀ᶠ m in atTop, ∀ i : Option (Fin r),
      |(((Finset.univ.filter fun v => fragment m v = i).card : ℕ) : ℝ) -
        (match i with | none => ρ | some j => share j) * (m : ℝ)| ≤ C)
    (log_threshold : ∃ C, ∀ᶠ m in atTop,
      |threshold m - c * Real.log (m : ℝ)| ≤ C) :
    Tendsto (fun m => successProbability (fragment m) a b threshold) atTop
      (nhds (if ∀ i, critical ≤ a * (ρ + share i) then
         if b * (2 * ρ - ρ ^ 2) < c then 1
         else if b * (2 * ρ - ρ ^ 2) = c then 1 / 2 else 0
       else 0)) := by
  sorry

end VoteWeightsChallenge
