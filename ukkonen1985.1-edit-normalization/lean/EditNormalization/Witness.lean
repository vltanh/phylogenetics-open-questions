module

public import EditNormalization.Normalization
public import Mathlib.Tactic.CasesM
public import Mathlib.Tactic.Ring

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

/-- A third letter inserted between a swapped pair defeats a one-pass restricted alignment. -/
theorem separating_script (a b c : α) (hab : a ≠ b) :
    Script w τ [a,b] [b,c,a] (τ a b + w.insertion) := by
  exact Script.cons (Step.swap [] [] a b hab)
    (Script.step (Step.ins [b] [a] c))

/-- The complete list of cost forms for the separating strings. This lemma needs no
sign assumption and is independent of every transposition cost. -/
theorem witness_costs (a b c : α) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {k : ℝ} (h : Restricted w τ [a,b] [b,c,a] k) :
    k = w.insertion + 2 * w.substitution ∨
    k = 2 * w.insertion + w.deletion ∨
    k = 2 * w.insertion + w.deletion + w.substitution ∨
    k = 3 * w.insertion + 2 * w.deletion := by
  casesm* Restricted _ _ _ _ _
  all_goals simp_all only [ne_eq, not_true_eq_false]
  all_goals first
    | exact Or.inl (by ring)
    | exact Or.inr (Or.inl (by ring))
    | exact Or.inr (Or.inr (Or.inl (by ring)))
    | exact Or.inr (Or.inr (Or.inr (by ring)))

/-- All restricted alignments of the separating strings pay the ordinary-edit threshold. -/
theorem witness_lower (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) {k : ℝ}
    (h : Restricted w τ [a,b] [b,c,a] k) :
    w.insertion + swapThreshold w ≤ k := by
  have hS : swapThreshold w ≤ 2 * w.substitution := min_le_left _ _
  have hID : swapThreshold w ≤ w.insertion + w.deletion := min_le_right _ _
  have hI := hw.1
  have hD := hw.2.1
  have hSub := hw.2.2
  rcases witness_costs a b c hab hca hcb h with h | h | h | h <;> linarith

/-- The lower bound is attained by ordinary edits, with no swaps. -/
theorem witness_attains (a b c : α) :
    Basic w [a,b] [b,c,a] (w.insertion + swapThreshold w) := by
  by_cases hs : 2 * w.substitution ≤ w.insertion + w.deletion
  · have h : Basic w [a,b] [b,c,a]
        (w.substitution + (w.substitution + (w.insertion + 0))) :=
        .sub a b (.sub b c (.ins a .nil))
    have hc : w.substitution + (w.substitution + (w.insertion + 0)) =
        w.insertion + 2 * w.substitution := by ring
    simpa only [hc, swapThreshold, min_eq_left hs] using h
  · have h : Basic w [a,b] [b,c,a]
        (w.deletion + (w.insertion + (w.insertion + 0))) :=
        .del a (.keep b (.ins c (.ins a .nil)))
    have hc : w.deletion + (w.insertion + (w.insertion + 0)) =
        w.insertion + (w.insertion + w.deletion) := by ring
    simpa only [hc, swapThreshold, min_eq_right (le_of_not_ge hs)] using h

/-- A cheap swap has a concrete unrestricted script with no equally cheap restricted one. -/
theorem cheap_swap_obstruction (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ht : τ a b < swapThreshold w) :
    Script w τ [a,b] [b,c,a] (τ a b + w.insertion) ∧
      ¬ ∃ k, Restricted w τ [a,b] [b,c,a] k ∧ k ≤ τ a b + w.insertion := by
  refine ⟨separating_script a b c hab, ?_⟩
  rintro ⟨k, hk, hkc⟩
  have hbound := witness_lower hw a b c hab hca hcb hk
  linarith

/-- Exact characterization of script normalization for arbitrary directed swap costs. -/
theorem normalizes_iff (hw : w.Nonnegative) (hα : HasThird α) :
    Normalizes w τ ↔ ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  refine ⟨?_, normalizes_of_threshold hw⟩
  intro h a b hab
  obtain ⟨c, hca, hcb⟩ := hα a b hab
  by_contra ht
  have ho := cheap_swap_obstruction hw a b c hab hca hcb (lt_of_not_ge ht)
  exact ho.2 (h _ _ _ ho.1)

end EditNormalization
