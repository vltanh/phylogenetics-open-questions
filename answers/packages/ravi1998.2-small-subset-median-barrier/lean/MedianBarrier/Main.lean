import MedianBarrier.Ratio
import MedianBarrier.UpperBound

namespace MedianBarrier

/- The displayed original size-three obstruction, at every n≥8. -/
theorem triple_star_obstruction (n : ℕ) (hn : 8 ≤ n) :
    starCost n ([.hub] : List (Letter n 3)) = n ^ 2 ∧
    (∀ w : List (Letter n 3), n ^ 2 ≤ starCost n w ∧
      (starCost n w = n ^ 2 ↔ w = [.hub])) ∧
    (∀ w : List (Letter n 3), IsCandidate n w →
      2 * (n - 1) ^ 2 ≤ starCost n w) ∧
    (∃ w : List (Letter n 3), IsCandidate n w ∧ starCost n w = 2 * (n - 1) ^ 2) := by
  have hp : 2 ≤ (3 : ℕ) := by omega
  have hM : 3 ≤ n := by omega
  have hn' : 2 * 3 + 2 ≤ n := by omega
  have he := exact_pool_optimum n hM hp (by omega : 3 ≤ n)
  rw [triple_pool_value n hn] at he
  refine ⟨?_, ?_, he.1, he.2⟩
  · simp [pow_two]
  · intro w
    simpa [pow_two] using hub_is_unique_global_optimum n hM hp hn' w

end MedianBarrier
