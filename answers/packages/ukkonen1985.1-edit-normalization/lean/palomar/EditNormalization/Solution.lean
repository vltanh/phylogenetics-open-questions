module

public import EditNormalization.BinaryClassification

@[expose] public section

namespace EditNormalizationChallenge

open EditNormalization

theorem script_normalizes {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Script w τ x y c) :
    ∃ d, Basic w x y d ∧ d ≤ c := by
  exact EditNormalization.script_normalizes hw hτ h

theorem normalizes_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (hα : HasThird α) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  exact EditNormalization.normalizes_iff hw hα

theorem distances_eq_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  exact EditNormalization.distances_eq_iff hw ht hα

theorem uniform_distances_eq_iff {α : Type*} [Nontrivial α] {w : Costs}
    (hw : w.Nonnegative) (T : ℝ) (hT : 0 ≤ T) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔ swapThreshold w ≤ T := by
  exact EditNormalization.uniform_distances_eq_iff hw T hT hα

theorem witness_restrictedDistance {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    restrictedDistance w τ [a,b] [b,c,a] = w.insertion + swapThreshold w := by
  exact EditNormalization.witness_restrictedDistance hw a b c hab hca hcb

theorem cheap_swap_obstruction {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ht : τ a b < swapThreshold w) :
    Script w τ [a,b] [b,c,a] (τ a b + w.insertion) ∧
      ¬ ∃ k, Restricted w τ [a,b] [b,c,a] k ∧ k ≤ τ a b + w.insertion := by
  exact EditNormalization.cheap_swap_obstruction hw a b c hab hca hcb ht
theorem binary_normalizes_of_threshold {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (hτ : ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b) :
    Normalizes w τ := by
  exact EditNormalization.binary_normalizes_of_threshold hα hw ht hτ

theorem binary_normalizes_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  exact EditNormalization.binary_normalizes_iff hα hw ht

theorem binary_distances_eq_iff {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ 2 * τ a b := by
  exact EditNormalization.binary_distances_eq_iff hα hw ht

theorem binary_uniform_distances_eq_iff {α : Type*} [Nontrivial α] {w : Costs}
    (hα : BinaryAlphabet α) (hw : w.Nonnegative) (T : ℝ) (hT : 0 ≤ T) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔
        min w.substitution ((w.insertion + w.deletion) / 2) ≤ T := by
  exact EditNormalization.binary_uniform_distances_eq_iff hα hw T hT

theorem binary_witness_restrictedDistance {α : Type*} {w : Costs} {τ : α → α → ℝ}
    (hw : w.Nonnegative) (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    (a b : α) (hab : a ≠ b) :
    restrictedDistance w τ [a,a,b] [b,a,a] = swapThreshold w := by
  exact EditNormalization.binary_witness_restrictedDistance hw ht a b hab

end EditNormalizationChallenge
