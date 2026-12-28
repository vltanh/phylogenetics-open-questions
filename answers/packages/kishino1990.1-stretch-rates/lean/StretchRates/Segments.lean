module
public import StretchRates.Invisible
public import StretchRates.Tiles
import Mathlib.Tactic
@[expose] public noncomputable section
namespace StretchRates
open Finset
open scoped Classical

variable {I : Type}

theorem factorization (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (i j : ℕ) (u : I) (l : List ℝ) (left : i = 0 ↔ l = []) :
    tiledScore ρ (l ++ [F i j u]) = tiledScore ρ l * factor ρ F i j u := by
  cases l with
  | nil =>
    have h := left.mpr rfl
    simp [tiledScore,segProb,factor,h]
  | cons x l =>
    have nz : i ≠ 0 := fun eq => by simp at left; contradiction
    simp [tiledScore,segProb,factor,nz,pow_succ]
    ring

theorem segmentation (ρ : ℝ) (F : ℕ → ℕ → I → ℝ)
    (rho : 0 ≤ ρ) (cap : ρ ≤ 1) (pos : ∀ i j u, i < j → 0 ≤ F i j u)
    (T : ℕ → ℝ) (h : best ρ F T) (n : ℕ) :
    IsGreatest {v | Legal ρ F n v} (T n) := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases eq : n = 0
      · rw [eq,h.1]
        exact Legal.empty
      · obtain ⟨i,u,lt,hit⟩ := (h.2 n (Nat.pos_of_ne_zero eq)).1
        rw [hit]
        exact Legal.append u lt (ih i lt)
  · intro v hv
    change Legal ρ F n v at hv
    induction hv with
    | empty => exact h.1.ge
    | @append i j v u lt tail ih =>
      have a : 0 ≤ factor ρ F i j u := by
        apply mul_nonneg _ (pos i j u lt)
        split
        · exact rho
        · exact sub_nonneg.mpr cap
      exact (mul_le_mul_of_nonneg_right ih a).trans
        ((h.2 j (by omega)).2 ⟨i,u,lt,rfl⟩)

end StretchRates
