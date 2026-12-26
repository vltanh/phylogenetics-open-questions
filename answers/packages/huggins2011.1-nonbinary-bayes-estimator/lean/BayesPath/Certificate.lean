import BayesPath.Facts
import BayesPath.Frontier

namespace BayesPath
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 512

/-- The complete Pareto frontier of the two-class loss problem. -/
theorem frontier_certificate : ∀ T : Tree, Valid T →
    T ∈ classA ∨ T = target ∨ T ∈ classB ∨
      (24 ≤ costA T ∧ 39 ≤ costB T ∧ 83 ≤ costA T + costB T) := by
  intro T hT
  exact frontier_all T hT

/-- Complete finite certificate at the two endpoints of the claimed interval. -/
theorem endpoint_certificate : ∀ T : Tree, Valid T →
    909 ≤ 7 * costA T + 19 * costB T ∧
    102 ≤ costA T + 2 * costB T ∧
    (T = target ∨ 1011 < 8 * costA T + 21 * costB T) := by
  intro T hT
  rcases frontier_certificate T hT with h | h | h | ⟨ha,hb,hs⟩
  · obtain ⟨ha,hb⟩ := support_costs.1 T h
    rw [ha,hb]
    exact ⟨by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
  · subst T
    rw [target_costs.1,target_costs.2]
    exact ⟨by decide +kernel, by decide +kernel, Or.inl rfl⟩
  · obtain ⟨ha,hb⟩ := support_costs.2 T h
    rw [ha,hb]
    exact ⟨by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
  · exact ⟨by omega, by omega, Or.inr (by omega)⟩

/-- At q = 2/7 every competing topology has an integral risk gap of at least 3/21. -/
theorem gap_certificate : ∀ T : Tree, Valid T → T ≠ target →
    246 ≤ 2 * costA T + 5 * costB T := by
  intro T hT hne
  rcases frontier_certificate T hT with h | h | h | ⟨ha,hb,hs⟩
  · obtain ⟨ha,hb⟩ := support_costs.1 T h
    rw [ha,hb]
    decide
  · exact False.elim (hne h)
  · obtain ⟨ha,hb⟩ := support_costs.2 T h
    rw [ha,hb]
    decide
  · omega

end BayesPath
