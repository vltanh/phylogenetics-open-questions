module

public import HybridConsistency.Channel

@[expose] public section
namespace HybridConsistency

open scoped BigOperators

theorem finite_assignment_optimal {Q : Type*} [Fintype Q]
    (scores : Q → Fin 3 → ℝ) (truth other : Q → Fin 3)
    (hgap : ∀ q i, i ≠ truth q → scores q i < scores q (truth q))
    (hne : other ≠ truth) : totalScore scores other < totalScore scores truth := by
  classical
  have hd : ∃ q, other q ≠ truth q := by
    by_contra h
    apply hne
    funext q
    by_contra hq
    exact h ⟨q, hq⟩
  unfold totalScore
  apply Finset.sum_lt_sum
  · intro q _
    by_cases hq : other q = truth q
    · rw [hq]
    · exact (hgap q (other q) hq).le
  · obtain ⟨q, hq⟩ := hd
    exact ⟨q, Finset.mem_univ q, hgap q (other q) hq⟩

theorem finite_tree_family_optimal {Q T : Type*} [Fintype Q]
    (quartets : T → Q → Fin 3) (hinj : Function.Injective quartets)
    (scores : Q → Fin 3 → ℝ) (truth other : T)
    (hgap : ∀ q i, i ≠ quartets truth q → scores q i < scores q (quartets truth q))
    (hne : other ≠ truth) :
    totalScore scores (quartets other) < totalScore scores (quartets truth) := by
  apply finite_assignment_optimal scores (quartets truth) (quartets other) hgap
  intro h
  exact hne (hinj h)

theorem margin_stability (s0 s1 e0 e1 margin eps : ℝ)
    (hmargin : margin ≤ s0 - s1) (he0 : |e0 - s0| ≤ eps)
    (he1 : |e1 - s1| ≤ eps) (hsmall : 2 * eps < margin) : e1 < e0 := by
  obtain ⟨he0l, he0r⟩ := abs_le.mp he0
  obtain ⟨he1l, he1r⟩ := abs_le.mp he1
  linarith

end HybridConsistency
