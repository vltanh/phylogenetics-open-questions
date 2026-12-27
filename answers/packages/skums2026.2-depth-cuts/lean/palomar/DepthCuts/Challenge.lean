import DepthCuts.Model

open scoped BigOperators

namespace DepthCuts

theorem binary_child_outer_product (a b c d : ℝ) :
    2 * (a*c+b*d) - (a+b)*(c+d) = (a-b)*(c-d) := by
  sorry

theorem signed_child_outer_products_are_psd {I V : Type*} [Fintype I] [Fintype V]
    (left right : V → I → ℝ) :
    psd (fun i j => ∑ v, (left v i - right v i) * (left v j - right v j)) := by
  sorry

theorem child_cut_row_zero {I : Type*} [Fintype I] [DecidableEq I]
    (coarse fine : Weights I) (zCoarse zFine : I → ℝ) (scale : ℝ)
    (coarseRows : ∀ i, (∑ j, coarse i j) = scale * zCoarse i)
    (fineRows : ∀ i, (∑ j, fine i j) = (scale/2) * zFine i)
    (diagonalDifference : ∀ i, coarse i i - fine i i = scale * (zCoarse i - zFine i))
    (i : I) : (∑ j, childCut coarse fine i j) = 0 := by
  sorry

theorem weighted_child_cuts_telescope {I : Type*} [DecidableEq I]
    (K : ℕ) (Y : ℕ → Weights I) (P : I → ℕ → ℝ)
    (bottomDiagonal : ∀ i j, i ≠ j → Y K i j = 0)
    (diagonalMoments : ∀ k ≤ K, ∀ i,
      Y k i i = ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
        P i d / (4 : ℝ)^d) :
    ∀ i j, (∑ k ∈ Finset.range K, (2 : ℝ)^k * childCut (Y k) (Y (k+1)) i j) =
      (if i = j then ∑ d ∈ Finset.range (K+1), P i d / (2 : ℝ)^d else 0) - Y 0 i j := by
  sorry

theorem deepest_matching_degree {I : Type*} [DecidableEq I] [Fintype I]
    (K : ℕ) (KPositive : 0 < K) (P : I → ℕ → ℝ) (Y : ℕ → Weights I)
    (rowMoment : ∀ k ∈ ({K-1, K} : Finset ℕ), ∀ i,
      (∑ j, Y k i j) = ((2 : ℝ)^k)⁻¹ *
        ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
          P i d / (2 : ℝ)^d)
    (diagonalMoment : ∀ k ∈ ({K-1, K} : Finset ℕ), ∀ i,
      Y k i i = ∑ d ∈ (Finset.range (K+1)).filter (fun d => k ≤ d),
        P i d / (4 : ℝ)^d) :
    ∀ i, (∑ j, matchingLayer K (Y (K-1)) (Y K) i j) = P i K := by
  sorry

theorem augmented_odd_cut_identity {I : Type*} [DecidableEq I] [Fintype I]
    (M : Weights I) (S : Finset I) :
    cross M S + (∑ i ∈ S, (1 - ∑ j, M i j)) =
      (S.card : ℝ) - inside M S := by
  sorry

theorem blossom_violation_iff {I : Type*} [DecidableEq I] [Fintype I]
    (M : Weights I) (S : Finset I) :
    (cross M S + (∑ i ∈ S, (1 - ∑ j, M i j)) < 1) ↔
      ((S.card : ℝ) - 1 < inside M S) := by
  sorry

theorem balanced_occupancy_bound {I : Type*} [Fintype I] (d : ℕ)
    (dPositive : 0 < d) (occupancy : I → ℕ)
    (capacities : ∀ i, occupancy i ≤ d) :
    occupancyCut d (∑ i, occupancy i) ≤
      ∑ i, occupancy i * (d - occupancy i) := by
  sorry

theorem consecutive_occupancy_attains (blocks d m : ℕ)
    (dPositive : 0 < d) (capacity : m ≤ blocks*d) :
    (∑ j ∈ Finset.range blocks, min d (m-j*d) * (d - min d (m-j*d))) =
      occupancyCut d m := by
  sorry

theorem independent_binary_child_witness :
    psd (blockMatrix 4 (2/3) (2/3) (1/4)) ∧
    psd (blockMatrix 4 0 0 (1/4)) ∧
    quadratic (childCut (blockMatrix 4 (2/3) (2/3) (1/4))
      (blockMatrix 4 0 0 (1/4))) (fun i => if (i : ℕ) < 4 then 1 else -1) = -16 := by
  sorry

theorem independent_matching_witness (S : Finset (Fin 8))
    (SExact : ∀ i, i ∈ S ↔ (i : ℕ) < 3) :
    psd (childCut (blockMatrix 3 1 (3/5) (1/5)) (blockMatrix 3 (1/2) (1/4) 0)) ∧
    inside (fun i j => if i = j then 0 else blockMatrix 3 (1/2) (1/4) 0 i j) S = 3 := by
  sorry

theorem eight_taxon_split_objective (levelOne levelTwo : ℝ)
    (levelOneFloor : 3 ≤ levelOne) (oddSet : 1 ≤ levelTwo) :
    (3/2 : ℝ) ≤ (2/64) * (2*15 + 2*levelOne + 12*levelTwo) := by
  sorry

end DepthCuts
