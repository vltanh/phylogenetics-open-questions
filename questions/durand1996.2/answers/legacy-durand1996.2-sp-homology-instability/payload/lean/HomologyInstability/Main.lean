import HomologyInstability.Construction

namespace HomologyInstability

open Finset
open scoped BigOperators

/-- The explicit family has positive optimal cost whenever there are at least
    two distinct rows. -/
theorem optimum_positive {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < optimumCost k q := by
  exact Nat.mul_pos hq (spread_positive hk)

theorem reference_positive {k n q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) :
    0 < referencePairs k n q := by
  have hK : 0 < k - 1 := by omega
  have hL : 0 < q * (k - 1) := Nat.mul_pos hq hK
  have hN : 0 < wordLength k n q := by unfold wordLength; omega
  exact Nat.mul_pos hN (row_pair_card_positive hk)

/-- Every precision parameter is attained with complete reference-homology loss.

The cost identity is the exact cross-multiplied rational statement
`cost(A)/OPT = 1+1/r`; the loss is the whole reference set.
Both denominators are separately proved positive. The optimum is the unique
ungapped homology and all input words are distinct.
-/
theorem arbitrary_precision_obstruction (k r : ℕ) (hk : 2 ≤ k) (hr : 1 ≤ r) :
    ∃ A : Alignment k (k - 1) r,
      r * spCost A = (r + 1) * optimumCost k r ∧
      lostPairs A = referencePairs k (k - 1) r ∧
      0 < optimumCost k r ∧ 0 < referencePairs k (k - 1) r ∧
      (∀ B : Alignment k (k - 1) r, optimumCost k r ≤ spCost B) ∧
      (∀ B : Alignment k (k - 1) r, spCost B = optimumCost k r → Diagonal B) ∧
      (∀ i j : Fin k, i ≠ j → word k (k - 1) r i ≠ word k (k - 1) r j) := by
  have hk₀ : 0 < k := by omega
  have hq : 0 < r := by omega
  refine ⟨shiftedAlignment hk₀ le_rfl, ?_, shifted_lost hk₀ le_rfl,
    optimum_positive hk hq, reference_positive hk hq, sp_lower_bound, ?_, ?_⟩
  · rw [shifted_cost hk₀ le_rfl hq]
    unfold optimumCost
    ring
  · intro B hB
    exact optimum_diagonal hk₀ B hB
  · intro i j hij
    exact distinct_input_rows hq i j hij

end HomologyInstability
