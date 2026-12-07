module

public import ContactField.Defs

public section

namespace ContactField

noncomputable section

variable {V H : Type} [DecidableEq V] [Fintype H]

private theorem bucket_length_balance (i : V) (factors : List (Factor V H)) :
    (bucket i factors).length + (eliminate i factors).length = factors.length + 1 := by
  induction factors with
  | nil => simp [bucket, eliminate]
  | cons f fs ih =>
    by_cases hi : i ∈ f.scope
    · simp [bucket, eliminate, hi] at ih ⊢
      omega
    · simp [bucket, eliminate, hi] at ih ⊢
      omega

private theorem trace_bucket_bound (order : List V) (factors : List (Factor V H)) :
    ((eliminationTrace order factors).map Prod.fst).sum ≤ factors.length + order.length := by
  induction order generalizing factors with
  | nil => simp [eliminationTrace]
  | cons i rest ih =>
    have hb := bucket_length_balance i factors
    have ht := ih (eliminate i factors)
    simp only [eliminationTrace, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

private theorem trace_cost_bound (k w : ℕ) (trace : List (ℕ × ℕ))
    (width : ∀ step ∈ trace, 0 < step.2 ∧ step.2 ≤ w + 1) :
    replacementCost k trace ≤ ((trace.map Prod.fst).sum + trace.length) * k ^ (w + 1) := by
  induction trace with
  | nil => simp [replacementCost]
  | cons step rest ih =>
    have htail := ih (fun step hs => width step (List.mem_cons_of_mem _ hs))
    have hpow : k ^ step.2 ≤ k ^ (w + 1) := by
      cases k with
      | zero =>
        simp [zero_pow (Nat.ne_of_gt (width step (by simp)).1)]
      | succ k =>
        exact Nat.pow_le_pow_right (Nat.zero_lt_succ k) (width step (by simp)).2
    unfold replacementCost at *
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc
      _ ≤ (step.1 + 1) * k ^ (w + 1) +
          ((rest.map Prod.fst).sum + rest.length) * k ^ (w + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hpow) htail
      _ = _ := by rw [← Nat.add_mul]; congr 1; omega

private theorem scopes_nonempty (order : List V) (factors : List (Factor V H)) :
    ∀ step ∈ eliminationTrace order factors, 0 < step.2 := by
  induction order generalizing factors with
  | nil => simp [eliminationTrace]
  | cons i rest ih =>
    intro step h
    simp only [eliminationTrace, List.mem_cons] at h
    rcases h with rfl | h
    · apply Finset.card_pos.mpr
      refine ⟨i, ?_⟩
      unfold jointScope
      generalize bucket i factors = fs
      have keep (s : Finset V) (hs : i ∈ s) :
          i ∈ List.foldl (fun scope (f : Factor V H) => scope ∪ f.scope) s fs := by
        induction fs generalizing s with
        | nil => exact hs
        | cons f rest ih => exact ih _ (Finset.mem_union_left _ hs)
      exact keep {i} (by simp)
    · exact ih _ step h

private theorem trace_length (order : List V) (factors : List (Factor V H)) :
    (eliminationTrace order factors).length = order.length := by
  induction order generalizing factors with
  | nil => rfl
  | cons i rest ih => simp [eliminationTrace, ih]

theorem elimination_cost {V H : Type} [DecidableEq V] [Fintype H]
    (factors : List (Factor V H)) (order : List V) (w : ℕ)
    (width : ∀ step ∈ eliminationTrace order factors, step.2 ≤ w + 1) :
    ((eliminationTrace order factors).map Prod.fst).sum ≤ factors.length + order.length ∧
    replacementCost (Fintype.card H) (eliminationTrace order factors) ≤
      (factors.length + 2 * order.length) * (Fintype.card H) ^ (w + 1) := by
  have hb := trace_bucket_bound order factors
  have len := trace_length order factors
  have positive := scopes_nonempty order factors
  have bounds (step : ℕ × ℕ) (hs : step ∈ eliminationTrace order factors) :
      0 < step.2 ∧ step.2 ≤ w + 1 := ⟨positive step hs, width step hs⟩
  refine ⟨hb, (trace_cost_bound (Fintype.card H) w _ bounds).trans ?_⟩
  apply Nat.mul_le_mul_right
  omega

end

end ContactField
