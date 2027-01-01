module

public import NNISPRGap.Model

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open Finset

private theorem valid_core_representation (T : Core) (h : validCore T) :
    ∃ a b c d : Leaf, a ≠ b ∧ c ≠ d ∧ Disjoint ({a, b} : Cherry) {c, d} ∧
      T = {{a, b}, {c, d}} := by
  obtain ⟨C, D, hCD, hT⟩ := card_eq_two.mp h.1
  subst T
  have hC : C ∈ ({C, D} : Core) := by simp
  have hD : D ∈ ({C, D} : Core) := by simp
  have hd := h.2.2 C hC D hD hCD
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (h.2.1 C hC)
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp (h.2.1 D hD)
  exact ⟨a, b, c, d, hab, hcd, hd, rfl⟩

private def coreAssertions (T : Core) : Prop :=
  (T ≠ mode → coreScore mode < coreScore T) ∧
  (coreNNI trap T → 12 ≤ coreScore T) ∧
  (T ≠ mode → (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
    (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
      coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T))

private instance (T U : Core) : Decidable (coreNNI T U) := by
  unfold coreNNI
  infer_instance

private instance (T U : Core) : Decidable (leafSPR T U) := by
  unfold leafSPR
  infer_instance

private instance (T : Core) : Decidable (validCore T) := by
  unfold validCore
  infer_instance

private instance (T : Core) : Decidable (coreAssertions T) := by
  unfold coreAssertions
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem core_cases :
    ∀ a b c d : Leaf, a ≠ b → c ≠ d → Disjoint ({a, b} : Cherry) {c, d} →
      coreAssertions ({{a, b}, {c, d}} : Core) := by
  decide

/-- **Lemma 1** (`lem:core`). Five-leaf strict NNI trap with a one-leaf move to the minimum. -/
theorem five_leaf_trap :
    validCore trap ∧ validCore mode ∧
    coreScore trap = 11 ∧ coreScore mode = 10 ∧ leafSPR trap mode ∧
    (∀ T, validCore T → T ≠ mode → coreScore mode < coreScore T) ∧
    (∀ U, validCore U → coreNNI trap U → 12 ≤ coreScore U) := by
  have endpoints : validCore trap ∧ validCore mode ∧ coreScore trap = 11 ∧
      coreScore mode = 10 ∧ leafSPR trap mode := by
    decide
  refine ⟨endpoints.1, endpoints.2.1, endpoints.2.2.1, endpoints.2.2.2.1,
    endpoints.2.2.2.2, ?_, ?_⟩
  · intro T hT hne
    obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T hT
    exact (core_cases a b c d hab hcd hd).1 hne
  · intro T hT hmove
    obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T hT
    exact (core_cases a b c d hab hcd hd).2.1 hmove

/-- **Lemma 1** (`lem:core`). Strictly decreasing leaf moves from every nonoptimal core. -/
theorem five_leaf_two_step_descent (T : Core) (h : validCore T) (hT : T ≠ mode) :
    (leafSPR T mode ∧ coreScore mode < coreScore T) ∨
      (validCore bridge ∧ leafSPR T bridge ∧ leafSPR bridge mode ∧
        coreScore mode < coreScore bridge ∧ coreScore bridge < coreScore T) := by
  obtain ⟨a, b, c, d, hab, hcd, hd, rfl⟩ := valid_core_representation T h
  exact (core_cases a b c d hab hcd hd).2.2 hT


end NNISPRGap
