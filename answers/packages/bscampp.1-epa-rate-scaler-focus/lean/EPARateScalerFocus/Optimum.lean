module
public import EPARateScalerFocus.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace EPARateScalerFocus
open Finset Filter
open scoped Classical

theorem optimized_bounds {X : Type*} [Nonempty X] (f g : X → ℝ) (l u : ℝ)
    (hf : BddAbove (Set.range f)) (err : ∀ x, l ≤ g x - f x ∧ g x - f x ≤ u) :
    BddAbove (Set.range g) ∧
      l ≤ (⨆ x, g x) - (⨆ x, f x) ∧ (⨆ x, g x) - (⨆ x, f x) ≤ u := by
  have hu (x : X) : g x ≤ (⨆ y, f y) + u := by
    linarith only [(err x).2, le_ciSup hf x]
  have hg : BddAbove (Set.range g) := by
    refine ⟨(⨆ y, f y) + u, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hu x
  have hl (x : X) : f x ≤ (⨆ y, g y) - l := by
    linarith only [(err x).1, le_ciSup hg x]
  exact ⟨hg, by linarith only [ciSup_le hl], by linarith only [ciSup_le hu]⟩

theorem optimized_ranking {Edge X : Type*} [Nonempty X] (f g : Edge → X → ℝ)
    (l u : Edge → ℝ) (best : Edge) (hf : ∀ e, BddAbove (Set.range (f e)))
    (err : ∀ e x, l e ≤ g e x - f e x ∧ g e x - f e x ≤ u e)
    (gap : ∀ e, e ≠ best → u e - l best < (⨆ x, f best x) - (⨆ x, f e x)) :
    ∀ e, e ≠ best → (⨆ x, g e x) < (⨆ x, g best x) := by
  intro e he
  have hbest := (optimized_bounds _ _ _ _ (hf best) (err best)).2.1
  have hother := (optimized_bounds _ _ _ _ (hf e) (err e)).2.2
  linarith only [gap e he, hbest, hother]

theorem unknown_extension {State : Type*} [Fintype State]
    (a b c t : State → State → ℝ) (f g : State → ℝ)
    (trans : ∀ i, ∑ j, t i j = 1) (comp : ∀ i k, ∑ j, a i j * b j k = c i k) :
    (∑ i, ∑ k, f i * (∑ j, a i j * b j k * (∑ h, t j h)) * g k) =
      ∑ i, ∑ k, f i * c i k * g k := by
  simp only [trans, mul_one, comp]

end EPARateScalerFocus
