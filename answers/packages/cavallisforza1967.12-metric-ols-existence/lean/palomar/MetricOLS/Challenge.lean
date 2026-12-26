import Mathlib

open scoped BigOperators
namespace MetricOLS

def cut {α : Type*} (s : α → Bool) (i j : α) : ℝ :=
  if s i = s j then 0 else 1

def fitted {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (p : α → ℝ) (w : E → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else p i + p j + ∑ e, w e * cut (s e) i j

noncomputable def starWeight {α : Type*} [DecidableEq α] (o i : α) : ℝ :=
  if i = o then -1 / 2 else 3 / 2

def badData {α : Type*} [DecidableEq α] (o i j : α) : ℝ :=
  if i = j then 0 else if i = o ∨ j = o then 1 else 3

def rss {α : Type*} [Fintype α] (d x : α → α → ℝ) : ℝ :=
  ∑ z : α × α, (d z.1 z.2 - x z.1 z.2)^2

end MetricOLS

namespace MetricOLS

theorem star_exact {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (o : α) :
    fitted s (starWeight o) (fun _ => 0) = badData o := by
  sorry

theorem nonnegative_fit_triangle {α E : Type*} [DecidableEq α] [Fintype E]
    (s : E → α → Bool) (p : α → ℝ) (w : E → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ e, 0 ≤ w e)
    (i j k : α) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    fitted s p w i k ≤ fitted s p w i j + fitted s p w j k := by
  sorry

theorem no_nonnegative_ols {α E : Type*} [DecidableEq α] [Fintype α] [Fintype E]
    (s : E → α → Bool) (o a b : α)
    (hao : a ≠ o) (hob : o ≠ b) (hab : a ≠ b)
    (p : α → ℝ) (w : E → ℝ)
    (hmin : ∀ p' w', rss (badData o) (fitted s p w) ≤
      rss (badData o) (fitted s p' w')) :
    ¬ ((∀ i, 0 ≤ p i) ∧ (∀ e, 0 ≤ w e)) := by
  sorry

theorem one_sided_stationary (b c : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ t^2*c - 2*t*b) : b ≤ 0 := by
  sorry

theorem zero_blocks {I : Type*} [Fintype I] [DecidableEq I]
    (R : I → I → ℝ) (hdiag : ∀ i, R i i = 0)
    (hrow : ∀ i, ∑ j, R i j = 0)
    (hpair : ∀ i j, i ≠ j →
      (∑ k, R i k) + (∑ k, R j k) - 2*R i j ≤ 0) :
    ∀ i j, R i j = 0 := by
  sorry

theorem pendant_nonnegative (A B L x y z : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hx : x+y=0) (hy : x+z=0) (hz : y+z=0)
    (htriangle : 0 ≤ 2*A*B*L + B*x + A*y - z) : 0 ≤ L := by
  sorry

theorem stationarity_sufficient {P : Type*} [Fintype P] (r v : P → ℝ)
    (h : ∑ i, r i * v i = 0) :
    (∑ i, r i ^ 2) ≤ ∑ i, (r i - v i)^2 := by
  sorry

end MetricOLS
