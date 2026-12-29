module

public import AnchoredCycle.OptDefs

@[expose] public section

namespace AnchoredCycle.Opt

open scoped List Classical
variable {α : Type*}

theorem snoc (s l : List α) (a v : α) :
    s ++ [a] <+ l ++ [v] ↔ s ++ [a] <+ l ∨ (a = v ∧ s <+ l) := by
  rw [← List.reverse_sublist, List.reverse_append, List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,List.sublist_cons_iff]
  rw [← List.reverse_sublist (l₁ := s ++ [a]) (l₂ := l), List.reverse_append]
  simp

theorem past_append {l : List α} {v a b c : α}
    (hv : v ∉ l) (hne : b ≠ c) :
    Past (l ++ [v]) a b c ↔ Past l a b c ∨ (b = v ∧ a ∈ l ∧ c ∉ l) := by
  unfold Past
  rw [show [a,b,c] = [a,b] ++ [c] from rfl, snoc, show [a,b] = [a] ++ [b] from rfl, snoc]
  simp only [List.singleton_sublist,List.mem_append,List.mem_singleton,not_or]
  by_cases h : c = v
  · have hb : b ≠ v := by rwa [← h]
    simp [h,hb,hv]
  · tauto

theorem paid_append [DecidableEq α] {l : List α} {v : α} (hv : v ∉ l)
    (t : Triple α) (ht : t.left ≠ t.middle ∧ t.middle ≠ t.right) :
    paid (l ++ [v]) t ↔ paid l t ∨ earn l.toFinset v t := by
  simp only [paid, earn, List.mem_toFinset, past_append hv ht.2, past_append hv ht.1.symm]
  tauto

theorem paid_before {l : List α} {t : Triple α} (h : paid l t) : t.middle ∈ l := by
  rcases h with h | h
  all_goals
    rcases h with h | ⟨h,_⟩
    all_goals exact h.subset (by simp)

/-- `lem:gain` Each appended taxon earns the weights separated at its middle. -/
theorem credit_append [DecidableEq α] {F : Finset (Triple α)} (hF : Proper F)
    (w : Triple α → ℚ) {l : List α} {v : α} (hv : v ∉ l) :
    credit F w (l ++ [v]) = credit F w l + gain F w l.toFinset v := by
  unfold credit gain
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hp : paid l t
  · have hn : ¬earn l.toFinset v t := fun he => hv (he.1 ▸ paid_before hp)
    simp [paid_append hv t (hF _ ht),hp,hn]
  · simp [paid_append hv t (hF _ ht),hp]

/-- `lem:gain` At a full order accumulated credit equals the score. -/
theorem credit_full {F : Finset (Triple α)} (w : Triple α → ℚ) {l : List α}
    (h : ∀ t ∈ F, t.left ∈ l ∧ t.right ∈ l) :
    credit F w l = orderScore F w l := by
  unfold credit orderScore
  apply Finset.sum_congr rfl
  intro t ht
  have hp : paid l t ↔ Between l t := by
    simp [paid,Past,Between,(h _ ht).1,(h _ ht).2]
  simp [hp]

end AnchoredCycle.Opt
