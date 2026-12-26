module
public import TreeChoice.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace TreeChoice
open Finset
open scoped Classical

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]

omit [Fintype Y] in
theorem choose_best (w : Y → A → ℝ) : ∃ r, best w r := by
  have attainable (y : Y) : ∃ a, ∀ b, w y b ≤ w y a := by
    obtain ⟨a, _, high⟩ := exists_max_image univ (w y) univ_nonempty
    exact ⟨a, fun b => high b (mem_univ b)⟩
  choose r hr using attainable
  exact ⟨r, hr⟩

omit [Fintype A] [Nonempty A] in
theorem sum_rule (w : X → A → ℝ) (f : X → Y) (r : Y → A) :
    score w (r ∘ f) = score (cell w f) r := by
  unfold score cell
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

omit [Fintype A] [Nonempty A] in
private theorem best_of_score (w : X → A → ℝ) (r s : X → A) (hs : best w s)
    (win : score w s ≤ score w r) : best w r := by
  intro x a
  by_contra! h
  exact win.not_gt (sum_lt_sum (fun z _ => hs z (r z))
    ⟨x, mem_univ x, h.trans_le (hs x a)⟩)

theorem optimal (w : X → A → ℝ) (f : X → Y) (r : Y → A) :
    (∀ s : Y → A, score w (s ∘ f) ≤ score w (r ∘ f)) ↔ best (cell w f) r := by
  simp only [sum_rule]
  constructor
  · intro win
    obtain ⟨s, hs⟩ := choose_best (cell w f)
    exact best_of_score _ _ s hs (win s)
  · exact fun hr s => sum_le_sum fun y _ => hr y (s y)

omit [Fintype Y] [Fintype A] [Nonempty A] in
theorem full (w : X → A → ℝ) (f : X → Y) (r : Y → A) (s : X → A) (hs : best w s) :
    score w (r ∘ f) = score w s ↔ best w (r ∘ f) := by
  constructor
  · exact fun eq => best_of_score w _ s hs eq.ge
  · intro hr
    exact sum_congr rfl fun x _ => le_antisymm (hs x _) (hr x _)

omit [Fintype Y] [Fintype A] [Nonempty A] in
theorem loss (w : X → A → ℝ) (f : X → Y) (r : Y → A) (s : X → A) (hs : best w s)
    (x y : X) (eq : f x = f y) (bad : ∀ a, w x a < w x (s x) ∨ w y a < w y (s y)) :
    score w (r ∘ f) < score w s := by
  apply sum_lt_sum (fun z _ => hs z ((r ∘ f) z))
  rcases bad (r (f x)) with hx | hy
  · exact ⟨x, mem_univ x, hx⟩
  · rw [eq] at hy
    exact ⟨y, mem_univ y, hy⟩

omit [Fintype X] [Fintype Y] [Fintype A] in
theorem emulate (f : X → Y) (g : X → Z) (h : refines f g) (r : Z → A) :
    ∃ s : Y → A, s ∘ f = r ∘ g := by
  have compatible (y : Y) : ∃ a, ∀ x, f x = y → a = r (g x) := by
    by_cases hy : ∃ x, f x = y
    · obtain ⟨z, hz⟩ := hy
      exact ⟨r (g z), fun x hx => congrArg r (h z x (hz.trans hx.symm))⟩
    · exact ⟨Classical.arbitrary A, fun x hx => (hy ⟨x, hx⟩).elim⟩
  choose s hs using compatible
  exact ⟨s, funext fun x => hs (f x) x rfl⟩

end TreeChoice
