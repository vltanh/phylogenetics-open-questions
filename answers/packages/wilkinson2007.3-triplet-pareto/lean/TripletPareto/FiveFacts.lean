module

public import TripletPareto.FiveData
public import TripletPareto.Dominance

set_option autoImplicit false

@[expose] public section

namespace TripletPareto
noncomputable section
open scoped Classical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem five_concrete : ∀ t ∈ fiveExamples, completeTree 31 t := by
  unfold completeTree
  decide +kernel

theorem five_distinct : fiveInputs.Nodup := by decide +kernel

theorem five_conflicts : ∀ t ∈ fiveInputs,
    ¬ Displays t (0,1,2) ∧ (Displays t (0,2,1) ∨ Displays t (1,2,0)) := by
  decide +kernel

theorem five_mask_order : ∀ t ∈ fiveExamples, ∀ M ∈ cladeList t, ∀ N ∈ cladeList t,
    ∀ x, has M x → has N x →
      (∀ y, has M y → has N y) ∨ (∀ y, has N y → has M y) := by
  decide +kernel

theorem five_matches : ∀ t ∈ fiveExamples, ∀ q ∈ withoutFive,
    (Displays t q ↔ ∃ M ∈ cladeList t, Separates M q) := by
  decide +kernel

theorem five_decides : ∀ t ∈ fiveExamples, ∀ x y z : Fin 5,
    x ≠ y → x ≠ z → y ≠ z →
    (∃ M ∈ cladeList t, Separates M (original x,original y,original z)) ∨
    (∃ M ∈ cladeList t, Separates M (original x,original z,original y)) ∨
    (∃ M ∈ cladeList t, Separates M (original y,original z,original x)) := by
  decide +kernel

theorem five_support : ∀ q ∈ withoutFive, Displays fiveV q →
    q = (0,1,2) ∨ ∃ t ∈ fiveInputs, Displays t q := by
  decide +kernel

theorem five_labels : ∀ q ∈ withoutFive,
    q.1 ∈ fiveLeaves ∧ q.2.1 ∈ fiveLeaves ∧ q.2.2 ∈ fiveLeaves ∧
    original (wrap q.1) = q.1 ∧ original (wrap q.2.1) = q.2.1 ∧
    original (wrap q.2.2) = q.2.2 := by
  decide +kernel

theorem only_five : ∀ t ∈ fiveInputs, ∀ q ∈ validTriples, Displays t q → oldOnly q = true := by
  decide +kernel

theorem five_traces : ∀ M, (∀ x, has M x = true ↔ x ∈ fiveLeaves) → M = 31 := by
  decide +kernel

theorem five_value : agreement fiveInputs fiveV = 18 := by decide +kernel

/-- `lem:five-check` The witness has the unique maximizing display pattern on the five-label table. -/
theorem five_checked : ∀ w ∈ patterns 31,
    profilePoints fiveInputs w ≤ 18 ∧
    (profilePoints fiveInputs w = 18 → w = patternOf fiveV) := by
  decide +kernel

end
end TripletPareto
