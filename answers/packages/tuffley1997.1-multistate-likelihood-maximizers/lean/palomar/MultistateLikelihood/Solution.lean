module

public import MultistateLikelihood.Main

/-! The standalone Challenge's four statements, with exactly matching signatures. -/

@[expose] public section
noncomputable section
open Finset SimpleGraph

namespace MultistateLikelihoodChallenge
universe u
open MultistateLikelihood
attribute [local instance] Classical.propDecidable
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem likelihood_le_maximum {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q ≤ maximumLikelihood G L χ := by
  exact MultistateLikelihood.likelihood_le_maximum hr G L χ q hq

theorem likelihood_eq_maximum_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    likelihood G L χ q = maximumLikelihood G L χ ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  exact MultistateLikelihood.likelihood_eq_maximum_iff hr G L χ q hq

theorem maximumLikelihood_attained {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) :
    ∃ q : G.edgeSet → ℝ, (∀ e, 0 ≤ q e ∧ q e ≤ 1) ∧
      likelihood G L χ q = maximumLikelihood G L χ := by
  exact MultistateLikelihood.maximumLikelihood_attained hr G L χ

theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph V)
    (L : Finset V) (χ : V → Fin r) (q : G.edgeSet → ℝ)
    (hq : ∀ e, 0 ≤ q e ∧ q e ≤ 1) :
    (∀ q' : G.edgeSet → ℝ, (∀ e, 0 ≤ q' e ∧ q' e ≤ 1) →
      likelihood G L χ q' ≤ likelihood G L χ q) ↔
      Compatible (cutGraph G (forced q)) L χ ∧
      occupiedCount (cutGraph G (forced q)) L = minimumBlocks G L χ ∧
      occupiedCount (cutGraph G (possible q)) L = minimumBlocks G L χ := by
  exact MultistateLikelihood.global_maximizer_iff hr G L χ q hq

end MultistateLikelihoodChallenge
