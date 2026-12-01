import RadiusNonuniqueness.Finite.BmeCone

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

/-- Each pendant cut has a constant evaluation, independently of the candidate tree. -/
private theorem pendant_evaluations :
    ∀ (t : TreeId) (s : Fin 32), s.val ∈ trivialSplits →
      (∑ p : Coord, base t p * cut s.val p) = 32 ∧
      (∑ p : Coord, mixture t p * cut s.val p) = 192 := by
  rw [← base_table_correct, ← mixture_table_correct,
    ← fastBaseTable_correct, ← fastMixtureTable_correct]
  intro t
  fin_cases t <;> decide +kernel

theorem trivial_split_gaps_zero :
    ∀ (t u : TreeId) (s : Fin 32), s.val ∈ trivialSplits →
      gap base t u s.val = 0 ∧ gap mixture t u s.val = 0 := by
  intro t u s hs
  have ht := pendant_evaluations t s hs
  have hu := pendant_evaluations u s hs
  constructor
  · simp only [gap, sub_mul, Finset.sum_sub_distrib, hu.1, ht.1, sub_self]
  · simp only [gap, sub_mul, Finset.sum_sub_distrib, hu.2, ht.2, sub_self]

end RadiusNonuniqueness
