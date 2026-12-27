module
public import ReversalMedian.Budget
public section
namespace ReversalMedian

/-- Proposition 4, sparse encoding. The total distance from some input to all
inputs is at most twice the cost of a feasible median. -/
theorem medoid_budget {k : ℕ} (hk : 0 < k) (cost : Fin k → ℕ)
    (pair : Fin k → Fin k → ℕ) (triangle : ∀ i j, pair i j ≤ cost i + cost j)
    (d : ℕ) (budget : ∑ i, cost i ≤ d) : ∃ i, ∑ j, pair i j ≤ 2*d := by
  classical
  by_contra! hall
  have low : (∑ i : Fin k, 2*d) < ∑ i, ∑ j, pair i j :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hk⟩⟩)
      (fun i _ => hall i)
  have high : (∑ i, ∑ j, pair i j) ≤ ∑ i, ∑ j, (cost i + cost j) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => triangle i j
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at low high
  nlinarith [Nat.mul_le_mul_left k budget]

end ReversalMedian
