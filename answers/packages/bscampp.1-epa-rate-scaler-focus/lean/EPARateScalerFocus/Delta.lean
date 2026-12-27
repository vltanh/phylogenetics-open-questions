module
public import EPARateScalerFocus.SplitDefs
import Mathlib.Tactic

@[expose] public section
namespace EPARateScalerFocus
open Finset

theorem missing_split_increment {α : Type*} [DecidableEq α]
    (T B : Finset (Finset α)) (s t : Finset α) (hs : s ∈ T) (ht : t ∈ B) :
    (insertion T s \ insertion B t).card =
      (T \ B).card + (if s = t then 0 else 1) + (separating T B s t).card := by
  have extra : (if s = t then 0 else 1 : ℕ) =
      ∑ a ∈ T, if a = s then (if s = t then 0 else 1) else 0 := by
    rw [sum_ite_eq', ite_eq_left hs]
  rw [extra, insertion, insertion, separating, sdiff_eq_filter, filter_filter, card_filter,
    sum_product, sdiff_eq_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : a = s
  · subst a
    by_cases e : s = t
    · subst s
      simp [ht]
    · by_cases b : s ∈ B <;> by_cases q : t ⊆ s <;> simp [e,b,q]
  by_cases k : a = t
  · subst a
    by_cases q : s ⊆ t <;> simp [h,ht,q]
  by_cases b : a ∈ B <;> by_cases q : s ⊆ a <;> by_cases r : t ⊆ a <;>
    simp [h,k,b,q,r]

/-- An edge within a permitted distance of the best edge can add at most
that much missing-split error against any target. -/
theorem placement_loss_bound {α : Type*} [DecidableEq α]
    (target : Finset (Finset α × Bool)) (B : Finset (Finset α)) (best chosen : Finset α) (hb : best ∈ B) (hc : chosen ∈ B) :
    ((insertion B best) \ insertion B chosen).card =
      (if best = chosen then 0 else 1) + (separating B B best chosen).card ∧
    (target \ insertion B chosen).card ≤ (target \ insertion B best).card +
      (if best = chosen then 0 else 1) + (separating B B best chosen).card := by
  have d := missing_split_increment B B best chosen hb hc
  rw [show B \ B = ∅ by simp, card_empty, zero_add] at d
  refine ⟨d, ?_⟩
  rw [add_assoc, ← d]
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
  by_cases h : p ∈ insertion B best
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨h,h2⟩))
  · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨h1,h⟩))

theorem placement_margin {α : Type*} [DecidableEq α]
    (target : Finset (Finset α × Bool)) (B : Finset (Finset α))
    (best chosen : Finset α) (hb : best ∈ B) (hc : chosen ∈ B)
    (f g : Finset α → ℝ) (E : ℝ) (r : ℕ)
    (err : ∀ e ∈ B, |g e - f e| ≤ E)
    (margin : ∀ e ∈ B, r < (insertion B best \ insertion B e).card → 2 * E < f best - f e)
    (winner : ∀ e ∈ B, g e ≤ g chosen) :
    (target \ insertion B chosen).card ≤ (target \ insertion B best).card + r := by
  obtain ⟨d,h⟩ := placement_loss_bound target B best chosen hb hc
  rw [add_assoc, ← d] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  by_contra! bad
  linarith only [margin chosen hc bad, (abs_le.mp (err best hb)).1,
    (abs_le.mp (err chosen hc)).2, winner best hb]

end EPARateScalerFocus
