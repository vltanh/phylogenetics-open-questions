module

public import UniversalMinimum.Bounds
public import UniversalMinimum.OrderFourteen
public import UniversalMinimum.Restriction

@[expose] public section

namespace UniversalMinimumChallenge

open UniversalMinimum

/-- The embedding predicate expresses a literal restriction up to daughter exchanges. -/
theorem embedding_iff_restriction (S H : Tree) :
    Emb S H ↔ ∃ (use : Leaf H → Bool) (T : Tree), restrict H use = some T ∧ SameShape S T := by
  exact UniversalMinimum.embedding_iff_restriction S H

/-- At every positive order there is an explicit subquadratic universal host. -/
theorem power_bound (n : ℕ) (hn : 0 < n) :
    ∃ H : Tree, Universal n H ∧ (leaves H:ℝ) ≤ (n:ℝ)^(947/500:ℝ) := by
  exact UniversalMinimum.power_bound n hn

/-- The order-fourteen minimum is 34 and 36 leaves suffice at order fifteen. -/
theorem finite_results : minimum 14 = 34 ∧ minimum 15 ≤ 36 := by
  exact UniversalMinimum.finite_results

end UniversalMinimumChallenge
