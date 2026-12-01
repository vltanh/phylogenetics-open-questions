import DiscreteBootstrap.Defs

open scoped BigOperators
namespace DiscreteBootstrap

/-- All sample sizes through M use at most 2 r M^3 candidate table updates. -/
theorem cubic_transition_bound (r M : ℕ) : transitionBound r M ≤ 2 * r * M ^ 3 := by
  unfold transitionBound
  have hstage : ∀ k ∈ Finset.range M,
      (M - (k + 1) + 1) * ((M - (k + 1)) / (k + 1) + 1) * (k + 2) ≤ 2 * M ^ 2 := by
    intro k hk
    have hkM : k + 1 ≤ M := by have := Finset.mem_range.mp hk; omega
    have hsum : M - (k + 1) + (k + 1) = M := Nat.sub_add_cancel hkM
    have hdiv : ((M - (k + 1)) / (k + 1)) * (k + 1) ≤ M - (k + 1) :=
      Nat.div_mul_le_self _ _
    have hdivle : (M - (k + 1)) / (k + 1) ≤ M - (k + 1) := Nat.div_le_self _ _
    have hfirst : M - (k + 1) + 1 ≤ M := by omega
    have hrest : ((M - (k + 1)) / (k + 1) + 1) * (k + 2) ≤ 2 * M := by
      nlinarith
    have hm := Nat.mul_le_mul hfirst hrest
    nlinarith [hm]
  calc
    r * ∑ k ∈ Finset.range M,
        (M - (k + 1) + 1) * ((M - (k + 1)) / (k + 1) + 1) * (k + 2)
        ≤ r * ∑ _k ∈ Finset.range M, 2 * M ^ 2 := by
          exact Nat.mul_le_mul_left r (Finset.sum_le_sum hstage)
    _ = 2 * r * M ^ 3 := by simp; ring

end DiscreteBootstrap
