import MixtureGapMAP.Defs

open scoped BigOperators
open Finset

namespace MixtureGapMAP

theorem head_hazards (b : ℕ → ℝ) (k : ℕ) (positive : 0 < reachableHead b k) :
    reachableHead b k * (b k / reachableHead b k) = b k ∧
    reachableHead b k * (1 - b k / reachableHead b k) = reachableHead b (k+1) := by
  sorry

theorem completed_survival_difference {K : Type*} [Fintype K]
    (a r : K → ℝ) (n : ℕ) :
    completed a r n = tail a r n - tail a r (n+1) := by
  sorry

theorem marginalize_independent_blocks {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    (localWeight : I → K → ℝ) :
    (∑ labels : I → K, ∏ i, localWeight i (labels i)) =
      ∏ i, (∑ k, localWeight i k) := by
  sorry

theorem update_component (c r : ℝ) (b : ℕ → ℝ) (m : ℕ) :
    convolution c r b (m+1) = r * convolution c r b m + c * b (m+1) := by
  sorry

theorem observed_weights_from_moments {K J : Type*} [Fintype K] [Fintype J]
    (a r : K → ℝ) (b v : J → ℝ) (last n : ℕ)
    (h : ∀ i ≤ last, tail a r i = tail b v i)
    (hn : n < last) :
    tail a r n = tail b v n ∧ completed a r n = completed b v n := by
  sorry

theorem tilted_log_convex {K : Type*} [Fintype K]
    (a r : K → ℝ) (h : ℕ) (s : ℝ) (n : ℕ)
    (ha : ∀ k, 0 ≤ a k) (hr : ∀ k, 0 ≤ r k ∧ r k < 1) (hs : 0 ≤ s) :
    (tilted s h a r (n+1))^2 ≤ tilted s h a r n * tilted s h a r (n+2) := by
  sorry

theorem candidate_recrossing (w prefixScore : ℕ → ℝ) (h earlier later current future : ℕ)
    (hw : ∀ k ≥ h, 0 < w k)
    (hc : ∀ k ≥ h, (w (k+1))^2 ≤ w k * w (k+2))
    (hp : 0 ≤ prefixScore earlier ∧ 0 ≤ prefixScore later)
    (hst : earlier < later) (hd : later + h ≤ current) (ht : current ≤ future)
    (hwin : candidate w prefixScore later current ≤ candidate w prefixScore earlier current) :
    candidate w prefixScore later future ≤ candidate w prefixScore earlier future := by
  sorry

theorem component_hankel_det {K : Type*} [Fintype K] [DecidableEq K]
    (a r : K → ℝ) (order : K ≃ Fin (Fintype.card K))
    (ha : ∀ k, 0 < a k) (hr : ∀ k, 0 ≤ r k ∧ r k < 1)
    (distinct : Function.Injective r) :
    (gapScoreHankel a r (fun k => (order k).val)).det ≠ 0 := by
  sorry

end MixtureGapMAP
