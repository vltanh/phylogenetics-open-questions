module

public import YuleSymmetry.Cost
public import YuleSymmetry.Evaluator
public import YuleSymmetry.Symmetry
import all YuleSymmetry.Defs

public noncomputable section
namespace YuleSymmetry

/-- Each table entry is bounded by the number of shapes times the largest possible summand. -/
theorem entry_bound_by_shape_count (q n k d : ℕ) (hn : 0 < n) (hk : k ≤ d) :
    0 ≤ mass q n k ∧
      mass q n k ≤ ((shapes n).card : ℤ) * ((n-1).factorial : ℤ)^q * (n : ℤ)^d := by
  constructor
  · exact mass_nonnegative q n k
  · unfold mass
    calc
      _ ≤ ∑ _t ∈ shapes n, ((n-1).factorial : ℤ)^q * (n : ℤ)^d := by
        apply Finset.sum_le_sum
        intro t ht
        have hcount : (historyCount n t : ℤ) ≤ ((n-1).factorial : ℕ) := by
          unfold historyCount
          exact_mod_cast (total_histories n hn ▸ List.count_le_length (a := t) (l := histories n))
        have hsym : (t.sym : ℤ) ≤ n := by
          exact_mod_cast (Shape.size_of_mem_shapes n t ht ▸ t.sym_lt_size.le)
        have hn' : 1 ≤ (n : ℤ) := by exact_mod_cast hn
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hcount _)
          ((pow_le_pow_left₀ (by positivity) hsym _).trans (pow_le_pow_right₀ hn' hk))
          (by positivity) (by positivity)
      _ = _ := by simp [mul_assoc]

end YuleSymmetry
