import MinimumSpread.Defs

namespace MinimumSpread

variable {α ι : Type*}

theorem starts_add_joins (p : α → Bool) (previous : Bool) (order : List α) :
    starts p previous order + joins p previous order = hits p order := by
  induction order generalizing previous with
  | nil => simp [starts, joins, hits]
  | cons a rest ih =>
      have h := ih (p a)
      cases previous <;> cases hpa : p a <;>
        simp [starts, joins, hits, hpa] at h ⊢ <;> omega

theorem hits_eq_filter_length (p : α → Bool) (order : List α) :
    hits p order = (order.filter p).length := by
  induction order with
  | nil => rfl
  | cons a rest ih =>
      cases h : p a <;> simp [hits, h, ih, Nat.add_comm]

theorem hits_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : hits (member S) order ≤ S.card := by
  rw [hits_eq_filter_length,
    ← List.toFinset_card_of_nodup (hn.filter (member S))]
  apply Finset.card_le_card
  intro a ha
  simpa [member] using (List.mem_filter.mp (List.mem_toFinset.mp ha)).2

theorem hits_eq_card [DecidableEq α] (S : Finset α) (order : List α)
    (hv : ValidOrder order) : hits (member S) order = S.card := by
  rw [hits_eq_filter_length,
    ← List.toFinset_card_of_nodup (hv.1.filter (member S))]
  congr 1
  ext a
  simp [member, hv.2 a]

theorem runs_add_insideEdges [DecidableEq α] (S : Finset α) (order : List α) :
    runs S order + insideEdges S order = hits (member S) order := by
  exact starts_add_joins (member S) false order

theorem runs_le_card [DecidableEq α] (S : Finset α) (order : List α)
    (hn : order.Nodup) : runs S order ≤ S.card := by
  have h := runs_add_insideEdges S order
  have hc := hits_le_card S order hn
  omega

theorem starts_true (previous : Bool) (order : List α) :
    starts (fun _ : α => true) previous order =
      if order = [] then 0 else if previous then 0 else 1 := by
  induction order generalizing previous with
  | nil => simp [starts]
  | cons a rest ih =>
      cases previous <;> simp [starts, ih]

theorem runs_univ_le_one [Fintype α] [DecidableEq α] (order : List α) :
    runs (Finset.univ : Finset α) order ≤ 1 := by
  have heq : member (Finset.univ : Finset α) = fun _ => true := by
    funext a
    simp [member]
  simp only [runs, heq, starts_true]
  split <;> norm_num

theorem runs_univ_eq_one [Fintype α] [DecidableEq α] (order : List α)
    (hne : order ≠ []) : runs (Finset.univ : Finset α) order = 1 := by
  have heq : member (Finset.univ : Finset α) = fun _ => true := by
    funext a
    simp [member]
  simp [runs, heq, starts_true, hne]

theorem normalized_feasible_iff [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    FamilyFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  constructor
  · intro h i
    by_cases hi : 2 ≤ (F i).card
    · exact h (some ⟨i, hi⟩)
    · have hr := runs_le_card (F i) order hn
      omega
  · intro h i
    cases i with
    | none => exact le_trans (runs_univ_le_one order) hk
    | some i => exact h i.val

theorem normalized_rows_large [Fintype α] [DecidableEq α]
    (F : ι → Finset α) (hn : 2 ≤ Fintype.card α) :
    ∀ i, 2 ≤ (normalizedRow F i).card := by
  intro i
  cases i with
  | none => simpa [normalizedRow] using hn
  | some i => exact i.property

theorem normalized_rows_cover [Fintype α] [DecidableEq α]
    (F : ι → Finset α) : ∀ a, ∃ i, a ∈ normalizedRow F i := by
  intro a
  exact ⟨none, Finset.mem_univ a⟩

/- This is the linear run-start constraint used by the position-assignment IP. -/
theorem start_bit_iff (current previous : Bool) (y : ℕ) :
    y = (if current && !previous then 1 else 0) ↔
      y ≤ (if current then 1 else 0) ∧
      y + (if previous then 1 else 0) ≤ 1 ∧
      (if current then 1 else 0) ≤ y + (if previous then 1 else 0) := by
  cases current <;> cases previous <;> simp <;> omega

theorem adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (k : ℕ) :
    runs S order ≤ k ↔ hits (member S) order ≤ k + insideEdges S order := by
  have h := runs_add_insideEdges S order
  omega

theorem full_order_adjacency_identity [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) :
    runs S order + insideEdges S order = S.card := by
  rw [runs_add_insideEdges, hits_eq_card S order hv]

theorem full_order_adjacency_budget_iff [DecidableEq α] (S : Finset α)
    (order : List α) (hv : ValidOrder order) (k : ℕ) :
    runs S order ≤ k ↔ S.card ≤ k + insideEdges S order := by
  rw [adjacency_budget_iff, hits_eq_card S order hv]

end MinimumSpread
