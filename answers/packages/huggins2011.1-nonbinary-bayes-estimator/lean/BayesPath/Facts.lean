import BayesPath.Core

namespace BayesPath
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Every support tree is binary; the candidate is valid but unresolved. -/
theorem support_binary : (∀ T ∈ classA ++ classB, Binary T) ∧
    Valid target ∧ ¬Binary target := by
  constructor
  · intro T h
    simp only [classA, classB, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel


theorem target_costs : costA target = 24 ∧ costB target = 39 := by decide +kernel


theorem witness_costs :
    costA (1,4,11) = 16 ∧ costB (1,4,11) = 43 ∧
    costA (1,8,11) = 43 ∧ costB (1,8,11) = 32 := by decide +kernel


theorem support_distinct : (classA ++ classB).Nodup := by decide +kernel


theorem support_costs :
    (∀ T ∈ classA, costA T = 16 ∧ costB T = 43) ∧
    (∀ T ∈ classB, costA T = 43 ∧ costB T = 32) := by
  constructor
  · intro T h
    simp only [classA, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel
  · intro T h
    simp only [classB, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> decide +kernel


end BayesPath
