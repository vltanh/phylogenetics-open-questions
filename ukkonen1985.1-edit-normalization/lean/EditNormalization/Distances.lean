module

public import EditNormalization.Witness
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace EditNormalization
variable {α : Type*} {w : Costs} {τ : α → α → ℝ}

theorem swapThreshold_nonnegative (hw : w.Nonnegative) : 0 ≤ swapThreshold w :=
  le_min (by linarith [hw.2.2]) (add_nonneg hw.1 hw.2.1)

theorem script_costs_nonempty (x y : List α) : Set.Nonempty {c | Script w τ x y c} := by
  obtain ⟨c, hc⟩ := Basic.exists_alignment (w := w) x y
  exact ⟨c, hc.restricted.script⟩

theorem restricted_costs_nonempty (x y : List α) : Set.Nonempty {c | Restricted w τ x y c} := by
  obtain ⟨c, hc⟩ := Basic.exists_alignment (w := w) x y
  exact ⟨c, hc.restricted⟩

theorem script_costs_bddBelow (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (x y : List α) :
    BddBelow {c | Script w τ x y c} :=
  ⟨0, fun _ hc => hc.nonnegative hw ht⟩

theorem restricted_costs_bddBelow (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (x y : List α) :
    BddBelow {c | Restricted w τ x y c} :=
  ⟨0, fun _ hc => hc.nonnegative hw ht⟩

theorem unrestrictedDistance_le (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b)
    {x y : List α} {c : ℝ} (h : Script w τ x y c) :
    unrestrictedDistance w τ x y ≤ c :=
  csInf_le (script_costs_bddBelow hw ht x y) h

/-- Explicit normalization proves equality of the actual infimum distances. -/
theorem distances_eq_of_normalizes (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (hn : Normalizes w τ) (x y : List α) :
    restrictedDistance w τ x y = unrestrictedDistance w τ x y := by
  apply le_antisymm
  · apply le_csInf (script_costs_nonempty x y)
    intro c hc
    obtain ⟨d, hd, hdc⟩ := hn x y c hc
    exact (csInf_le (restricted_costs_bddBelow hw ht x y) hd).trans hdc
  · apply le_csInf (restricted_costs_nonempty x y)
    intro c hc
    exact unrestrictedDistance_le hw ht hc.script

theorem witness_restrictedDistance (hw : w.Nonnegative) (a b c : α)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    restrictedDistance w τ [a,b] [b,c,a] = w.insertion + swapThreshold w := by
  apply le_antisymm
  · apply csInf_le ?_ (witness_attains a b c).restricted
    exact ⟨w.insertion + swapThreshold w, fun _ hk => witness_lower hw a b c hab hca hcb hk⟩
  · apply le_csInf (restricted_costs_nonempty _ _)
    intro k hk
    exact witness_lower hw a b c hab hca hcb hk

/-- A uniform sharp classification of the adjacent-transposition operation class.
No restriction is placed on string length or on the number/order of edit operations. -/
theorem distances_eq_iff (hw : w.Nonnegative)
    (ht : ∀ a b : α, a ≠ b → 0 ≤ τ a b) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w τ x y = unrestrictedDistance w τ x y) ↔
      ∀ a b : α, a ≠ b → swapThreshold w ≤ τ a b := by
  refine ⟨?_, ?_⟩
  · intro heq a b hab
    obtain ⟨c, hca, hcb⟩ := hα a b hab
    have hbound := unrestrictedDistance_le hw ht (separating_script a b c hab)
    rw [← heq, witness_restrictedDistance hw a b c hab hca hcb] at hbound
    linarith
  · intro h x y
    exact distances_eq_of_normalizes hw ht (normalizes_of_threshold hw h) x y

/-- The familiar four scalar edit costs are a specialization of the directed theorem. -/
theorem uniform_distances_eq_iff [Nontrivial α] (hw : w.Nonnegative)
    (T : ℝ) (hT : 0 ≤ T) (hα : HasThird α) :
    (∀ x y : List α, restrictedDistance w (fun _ _ => T) x y =
      unrestrictedDistance w (fun _ _ => T) x y) ↔ swapThreshold w ≤ T := by
  rw [distances_eq_iff hw (fun _ _ _ => hT) hα]
  refine ⟨?_, fun h _ _ _ => h⟩
  intro h
  obtain ⟨a,b,hab⟩ := exists_pair_ne α
  exact h a b hab

end EditNormalization
