module

public import ConstrainedCompletion.Results

@[expose] public section

namespace ConstrainedCompletionChallenge

open ConstrainedCompletion

variable {S C : Type} [Fintype S] [DecidableEq S]

/-- Theorem 1. A signed rooted history is equivalent to a normalized laminar completion. -/
theorem laminar_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ ∃ L, NormalizedCompletion I L := by
  exact ConstrainedCompletion.laminar_iff I valid

/-- Theorem 2. Reinsertion preserves empty loss extents and makes the new character irreversible. -/
theorem reinsert_unconflicted (I : Instance S C) (valid : I.Valid) (c : C)
    (isolated : Unconflicted I c) (L : {d : C // d ≠ c} → Finset S)
    (completed : NormalizedCompletion (I.Restrict (fun d => d ≠ c)) L) :
    ∃ L' : C → Finset S, NormalizedCompletion I L' ∧ L' c = ∅ ∧
      ∀ d : {d : C // d ≠ c}, L d = ∅ → L' d.val = ∅ := by
  exact ConstrainedCompletion.reinsert_unconflicted I valid c isolated L completed

/-- Theorem 2. Simultaneous deletion and irreversible reinsertion. -/
theorem delete_unconflicted (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ Feasible (Retained I) := by
  exact ConstrainedCompletion.delete_unconflicted I valid

/-- Theorem 3. One rooted parent map and its Horn clauses are equivalent to a completion. -/
theorem event_forest_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔
      FixedLaminar (Retained I) ∧
        ∃ p : FlexEvent (Retained I) → Option (FlexEvent (Retained I)),
          ParentForest p ∧ ∃ t, HornModel (Retained I) p t := by
  exact ConstrainedCompletion.event_forest_iff I valid

/-- Theorem 3. Number of candidate maps before filtering for rootedness. -/
theorem parent_map_count (k : ℕ) :
    Fintype.card (Fin (2 * k) → Option (Fin (2 * k))) = (2 * k + 1) ^ (2 * k) := by
  exact ConstrainedCompletion.parent_map_count k

/-- Theorem 4. Exactly one Boolean per column when each column has at most one eligible zero. -/
theorem one_zero_iff (I : Instance S C) (valid : I.Valid)
    (sparse : ∀ c, (I.eligible c).card ≤ 1) :
    Feasible I ↔ ∃ z, ChoiceModel I (SparseLoss I) z := by
  exact ConstrainedCompletion.one_zero_iff I valid sparse

/-- Theorem 4. For larger lists, enumerate only the exceptional columns of the retained instance. -/
theorem sparse_exceptions_iff (I : Instance S C) (valid : I.Valid) :
    Feasible I ↔ ∃ (L : {c // ¬ Unconflicted I c} → Finset S),
      (∀ c, Exceptional (Retained I) c → L c ⊆ (Retained I).eligible c) ∧
      (∀ c, ¬ Exceptional (Retained I) c → L c = ∅) ∧
      ∃ z, ChoiceModel (Retained I) (ConditionedLoss (Retained I) L) z := by
  exact ConstrainedCompletion.sparse_exceptions_iff I valid

/-- Theorem 4. Number of choices of membership at the exceptional eligible positions. -/
theorem optional_assignment_count (b : ℕ) :
    Fintype.card (Fin b → Bool) = 2 ^ b := by
  exact ConstrainedCompletion.optional_assignment_count b

end ConstrainedCompletionChallenge
