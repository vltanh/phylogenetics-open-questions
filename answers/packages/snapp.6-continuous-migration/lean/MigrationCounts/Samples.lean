module

public import MigrationCounts.ObservationDefs
public import MigrationCounts.Schedule

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D L : Type*} [DecidableEq D] [DecidableEq L] [Fintype D]

omit [Fintype D] in
theorem profile_compatible (c : L → D) (s t : Finset L) : Compatible c s (profile c s t) := by
  intro d
  simpa [profile, add_comm] using
    card_filter_add_card_filter_not (s := cell c s d) (fun l => l ∈ t)

omit [Fintype D] in
theorem profile_extend (c : L → D) (s t : Finset L) (l : L) (hl : l ∉ s) :
    profile c (insert l s) t = gain (profile c s t) (c l, decide (l ∈ t)) := by
  funext i
  rcases i with ⟨d,b⟩
  have hn : l ∉ (cell c s d).filter (fun k => decide (k ∈ t) = b) :=
    fun h => hl (mem_filter.mp (mem_filter.mp h).1).1
  unfold cell at hn
  by_cases hc : c l = d
  · rw [profile, gain]
    simp only [cell, filter_insert, hc, ↓reduceIte, Prod.mk.injEq, true_and]
    by_cases he : decide (l ∈ t) = b
    · simp only [he, ↓reduceIte, card_insert_of_notMem hn]
      rfl
    · simp only [he, Ne.symm he, ↓reduceIte]
      rfl
  · simp [profile, cell, filter_insert, hc, gain, Ne.symm hc]

omit [Fintype D] in
theorem profile_ignore (c : L → D) (s t : Finset L) (l : L) (hl : l ∉ s) :
    profile c s (insert l t) = profile c s t := by
  funext i
  apply congrArg Finset.card
  apply filter_congr
  intro k hk
  have h : k ≠ l := by
    rintro rfl
    exact hl (mem_filter.mp hk).1
  simp [h]

theorem size_profile (c : L → D) (s t : Finset L) :
    size (profile c s t) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [size, profile, cell]
  | @insert l s hl ih =>
    rw [profile_extend _ _ _ _ hl, size_gain, ih, card_insert_of_notMem hl]

theorem normalized {n : ℕ} (f : Payoff D) (hf : Boundary n f) (hc : Consistent n f)
    (c : L → D) (s : Finset L) (hs : s.card ≤ n) :
    ∑ t ∈ s.powerset, f (profile c s t) = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [powerset_empty, sum_singleton]
    exact hf.2 _ (by rw [size_profile, card_empty])
  | @insert l s hl ih =>
    rw [card_insert_of_notMem hl] at hs
    rw [sum_powerset_insert hl, ← sum_add_distrib, ← ih (by omega)]
    apply sum_congr rfl
    intro t ht
    have h : l ∉ t := fun h => hl (mem_powerset.mp ht h)
    rw [profile_extend _ _ _ _ hl, profile_extend _ _ _ _ hl, profile_ignore _ _ _ _ hl]
    simp only [h, decide_false, mem_insert, true_or, decide_true]
    exact hc _ (by rw [size_profile]; omega) _

end MigrationCounts
