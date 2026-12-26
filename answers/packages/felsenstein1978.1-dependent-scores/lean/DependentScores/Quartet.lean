module
public import DependentScores.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace DependentScores
open Finset
open scoped Classical

variable {A : Type} [DecidableEq A]

private theorem cherry_eq (a b x : A) (hx : a = x ∨ b = x) :
    change a x + change b x = change a b := by
  rcases hx with rfl | rfl <;> simp [change, eq_comm]

private theorem cherry_bound (a b x : A) :
    change a b + (if a = x ∨ b = x then 0 else 1) ≤ change a x + change b x := by
  by_cases hx : a = x ∨ b = x
  · rw [cherry_eq a b x hx, ite_eq_left hx, add_zero]
  · obtain ⟨ha, hb⟩ := not_or.mp hx
    simp [change, ha, hb]
    split <;> omega

private theorem cherry_formula (a b c d : A) :
    distinctCount a b c d - 1 + extra a b c d =
      change a b + change c d + (if a = c ∨ a = d ∨ b = c ∨ b = d then 0 else 1) := by
  simp only [distinctCount, card_insert_eq_ite, mem_insert, mem_singleton, card_singleton,
    extra, vote, change]
  grind

theorem quartet_min (a b c d : A) :
    IsLeast {k | ∃ x y, cost a b c d x y = k}
      (distinctCount a b c d - 1 + extra a b c d) := by
  rw [cherry_formula]
  constructor
  · have realize (x y : A) (hx : a = x ∨ b = x) (hy : c = y ∨ d = y) :
        cost a b c d x y = change a b + change c d + change x y := by
      unfold cost
      rw [cherry_eq a b x hx, ← cherry_eq c d y hy]
      omega
    by_cases h : a = c ∨ a = d ∨ b = c ∨ b = d
    · rw [ite_eq_left h]
      obtain ⟨x, hx, hy⟩ : ∃ x, (a = x ∨ b = x) ∧ (c = x ∨ d = x) := by
        rcases h with h | h | h | h
        · exact ⟨a, .inl rfl, .inl h.symm⟩
        · exact ⟨a, .inl rfl, .inr h.symm⟩
        · exact ⟨b, .inr rfl, .inl h.symm⟩
        · exact ⟨b, .inr rfl, .inr h.symm⟩
      refine ⟨x, x, ?_⟩
      rw [realize x x hx hy]
      simp [change]
    · refine ⟨a, c, ?_⟩
      have hac : a ≠ c := fun he => h (.inl he)
      rw [ite_eq_right h, realize a c (.inl rfl) (.inl rfl)]
      simp [change, hac]
  · rintro k ⟨x, y, rfl⟩
    have hx := cherry_bound a b x
    have hy := cherry_bound c d y
    have middle : (if a = c ∨ a = d ∨ b = c ∨ b = d then 0 else 1) ≤
        (if a = x ∨ b = x then 0 else 1) + change x y + (if c = y ∨ d = y then 0 else 1) := by
      unfold change
      grind
    unfold cost
    omega

theorem quartet_scores (a b c d : A) (k : ℕ) (opt : IsLeast {n | ∃ x y, cost a b c d x y = n} k) :
    k + vote a b c d = distinctCount a b c d - 1 + informative a b c d ∧
    (if k = distinctCount a b c d - 1 then 0 else 1) + vote a b c d = informative a b c d := by
  have hex : extra a b c d ≤ 1 := by
    unfold extra vote
    grind
  have hsum : informative a b c d = vote a b c d + extra a b c d := by
    unfold informative extra
    omega
  rw [hsum, opt.unique (quartet_min a b c d)]
  split <;> omega

end DependentScores
