import SackinEndpoint.Proofs

open scoped BigOperators
open SackinEndpoint

namespace SackinEndpointChallenge

theorem external_completion_identity (t : OccupiedTree) :
    sackin t = internalLength t + 2 * size t := by
  exact SackinEndpoint.external_completion_identity t

theorem major_path_decomposition (t : OccupiedTree) :
    internalLength t =
      (∑ j ∈ Finset.range (size t), size (majorAt t (j + 1))) +
      ∑ j ∈ Finset.range (size t),
        (size (minorChild (majorAt t j)) + internalLength (minorChild (majorAt t j))) := by
  exact SackinEndpoint.major_path_decomposition t

theorem drift_trajectory_bound (m τ : ℕ) (q C : ℝ)
    (hq : q ∈ Set.Icc 0 1) (hC : 0 ≤ C) (hτ : τ ≤ m)
    (M : ℕ → ℕ) (ξ : ℕ → ℝ) (h0 : M 0 = m)
    (absorb : ∀ j, τ ≤ j → M j = 0)
    (transition : ∀ j, j < τ →
      (M (j + 1) : ℝ) = q * ((M j : ℝ) - 1) + ξ (j + 1))
    (partialBound : ∀ k, k ≤ m → |∑ i ∈ Finset.range k, ξ (i + 1)| ≤ C) :
    ∀ j, j ≤ m → |(M j : ℝ) - max (drift m q j) 0| ≤ 2 * C := by
  exact SackinEndpoint.drift_trajectory_bound m τ q C hq hC hτ M ξ h0 absorb transition partialBound

end SackinEndpointChallenge
