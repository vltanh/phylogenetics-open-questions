import DatedProjection.Defs

open scoped BigOperators
noncomputable section

namespace DatedProjection

/-- A cell copies distinct source event coordinates; no coordinate is duplicated. -/
theorem selection_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x y : κ → ℝ) :
    (∑ i, (x (σ i) - y (σ i))^2) ≤ ∑ j, (x j - y j)^2 := by
  classical
  calc
    (∑ i, (x (σ i) - y (σ i))^2) =
        ∑ j ∈ Finset.univ.image σ, (x j-y j)^2 := by
      rw [Finset.sum_image σ.injective.injOn]
    _ ≤ ∑ j, (x j-y j)^2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro j hj hnot
      exact sq_nonneg _

theorem selected_dist_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (σ : ι ↪ κ) (x y : EuclideanSpace ℝ κ) :
    dist (selected σ x) (selected σ y) ≤ dist x y := by
  have hs : (dist (selected σ x) (selected σ y))^2 ≤ (dist x y)^2 := by
    simpa [selected, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
      using selection_sq_le σ (fun i => x i) (fun i => y i)
  nlinarith [show 0 ≤ dist (selected σ x) (selected σ y) from dist_nonneg, show 0 ≤ dist x y from dist_nonneg]

theorem chain_contraction {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → Y) (hf : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (p : ℕ → X) (N : ℕ) : chainCost (f ∘ p) N ≤ chainCost p N := by
  unfold chainCost
  exact Finset.sum_le_sum (fun i hi => hf (p i) (p (i+1)))

theorem endpoint_le_chain {X : Type*} [PseudoMetricSpace X]
    (p : ℕ → X) (N : ℕ) : dist (p 0) (p N) ≤ chainCost p N := by
  induction N with
  | zero => simp [chainCost]
  | succ N ih =>
      calc
        dist (p 0) (p (N+1)) ≤ dist (p 0) (p N) + dist (p N) (p (N+1)) :=
          dist_triangle _ _ _
        _ ≤ chainCost p N + dist (p N) (p (N+1)) := add_le_add_left ih _
        _ = chainCost p (N+1) := by simp [chainCost, Finset.sum_range_succ]

end DatedProjection
