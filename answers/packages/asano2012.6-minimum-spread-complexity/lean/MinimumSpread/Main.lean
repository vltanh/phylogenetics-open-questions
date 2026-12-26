import MinimumSpread.Incidence

namespace MinimumSpread

variable {α ι : Type*} [Fintype α] [DecidableEq α]

theorem network_feasible_iff (F : ι → Finset α)
    (cover : ∀ x, ∃ i, x ∈ F i)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible F order k ↔ FamilyFeasible F order k := by
  constructor
  · intro h i
    simpa [descendants_eq F cover] using h (.row i false)
  · intro h u
    rw [descendants_eq F cover]
    cases u with
    | root => exact le_trans (runs_univ_le_one order) hk
    | row i b => exact h i
    | gate a =>
        have hb := runs_le_card ({a} : Finset α) order hn
        simpa using le_trans hb (by simpa using hk)
    | leaf a =>
        have hb := runs_le_card ({a} : Finset α) order hn
        simpa using le_trans hb (by simpa using hk)

theorem normalized_order_equivalence (F : ι → Finset α)
    (order : List α) (hn : order.Nodup) (k : ℕ) (hk : 1 ≤ k) :
    NetworkFeasible (normalizedRow F) order k ↔ FamilyFeasible F order k := by
  exact (network_feasible_iff (normalizedRow F) (normalized_rows_cover F)
    order hn k hk).trans (normalized_feasible_iff F order hn k hk)

theorem exact_decision_reduction (F : ι → Finset α) (k : ℕ) (hk : 1 ≤ k) :
    NetworkDecision (normalizedRow F) k ↔ MatrixDecision F k := by
  constructor
  · rintro ⟨order, hv, hf⟩
    exact ⟨order, hv, (normalized_order_equivalence F order hv.1 k hk).mp hf⟩
  · rintro ⟨order, hv, hf⟩
    exact ⟨order, hv, (normalized_order_equivalence F order hv.1 k hk).mpr hf⟩

theorem same_feasible_thresholds (F : ι → Finset α) :
    {k : ℕ | 1 ≤ k ∧ NetworkDecision (normalizedRow F) k} =
      {k : ℕ | 1 ≤ k ∧ MatrixDecision F k} := by
  ext k
  constructor
  · rintro ⟨hk, hn⟩
    exact ⟨hk, (exact_decision_reduction F k hk).mp hn⟩
  · rintro ⟨hk, hm⟩
    exact ⟨hk, (exact_decision_reduction F k hk).mpr hm⟩

end MinimumSpread
