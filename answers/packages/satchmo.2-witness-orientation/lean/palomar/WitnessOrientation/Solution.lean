import WitnessOrientation.Results

namespace WitnessOrientationChallenge

open WitnessOrientation

/-- Theorem 1: exact endpoints, explicit extremizers and both dominance criteria. -/
theorem loss_difference_bounds
    (m n : ℕ) (W F C₀ C₁ : Finset ColumnPair) (w : ColumnPair → ℝ) (α β : ℝ)
    (hW : Admissible m n W F W) (h₀ : Matching m n C₀) (h₁ : Matching m n C₁)
    (hw : ∀ e, 0 ≤ w e) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let D := fun T => loss w α β C₀ T - loss w α β C₁ T
    let Tlo := W ∪ optional W F (C₀ \ C₁)
    let Thi := W ∪ optional W F (C₁ \ C₀)
    (∀ T, Admissible m n W F T →
      lower w α β C₀ C₁ W F ≤ D T ∧ D T ≤ upper w α β C₀ C₁ W F) ∧
    (Admissible m n W F Tlo ∧ D Tlo = lower w α β C₀ C₁ W F) ∧
    (Admissible m n W F Thi ∧ D Thi = upper w α β C₀ C₁ W F) ∧
    ((∀ T, Admissible m n W F T → loss w α β C₀ T ≤ loss w α β C₁ T) ↔
      upper w α β C₀ C₁ W F ≤ 0) ∧
    ((∀ T, Admissible m n W F T → loss w α β C₁ T ≤ loss w α β C₀ T) ↔
      0 ≤ lower w α β C₀ C₁ W F) := by
  exact WitnessOrientation.loss_difference_bounds m n W F C₀ C₁ w α β hW h₀ h₁ hw hα hβ

/-- The worst regrets are attained and their minimum is optimal among the two choices. -/
theorem minimax_regrets
    (m n : ℕ) (W F C₀ C₁ : Finset ColumnPair) (w : ColumnPair → ℝ) (α β : ℝ)
    (hW : Admissible m n W F W) (h₀ : Matching m n C₀) (h₁ : Matching m n C₁)
    (hw : ∀ e, 0 ≤ w e) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    let R₀ := max 0 (upper w α β C₀ C₁ W F)
    let R₁ := max 0 (-lower w α β C₀ C₁ W F)
    (∀ T, Admissible m n W F T →
      regret w α β C₀ C₁ T ≤ R₀ ∧ regret w α β C₁ C₀ T ≤ R₁) ∧
    (∃ T, Admissible m n W F T ∧ regret w α β C₀ C₁ T = R₀) ∧
    (∃ T, Admissible m n W F T ∧ regret w α β C₁ C₀ T = R₁) := by
  exact WitnessOrientation.minimax_regrets m n W F C₀ C₁ w α β hW h₀ h₁ hw hα hβ

/-- Theorem 2: when both candidates are feasible, their cross-losses decide dominance. -/
theorem uniform_choice_iff_zero_cross_loss
    (m n : ℕ) (W F C₀ C₁ : Finset ColumnPair) (w : ColumnPair → ℝ) (α β : ℝ)
    (h₀ : Admissible m n W F C₀) (h₁ : Admissible m n W F C₁)
    (hw : ∀ e, 0 ≤ w e) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((∀ T, Admissible m n W F T → loss w α β C₀ T ≤ loss w α β C₁ T) ↔
      loss w α β C₀ C₁ = 0) ∧
    ((∀ T, Admissible m n W F T → loss w α β C₁ T ≤ loss w α β C₀ T) ↔
      loss w α β C₁ C₀ = 0) := by
  exact WitnessOrientation.uniform_choice_iff_zero_cross_loss m n W F C₀ C₁ w α β h₀ h₁ hw hα hβ

/-- Theorem 3: the compatibility test reduces to two index ranges and an exact hit. -/
theorem incompatible_range {k : ℕ} (chain : Fin k → ColumnPair)
    (hchain : ∀ i j, i < j → Precedes (chain i) (chain j))
    (a : ColumnPair) (i : Fin k) :
    let x := fun j => (chain j).1
    let y := fun j => (chain j).2
    let l := min (leftCount x a.1) (leftCount y a.2)
    let r := max (rightCount x a.1) (rightCount y a.2)
    Compatible (chain i) a ↔ i.val < l ∨ r ≤ i.val ∨ chain i = a := by
  exact WitnessOrientation.incompatible_range chain hchain a i

/-- Theorem 3: clear the invalidated optional pairs and transfer the exact new witness. -/
theorem optional_anchor_update
    (m n : ℕ) (W F D : Finset ColumnPair) (w : ColumnPair → ℝ) (a : ColumnPair)
    (hfresh : a ∉ W) (hW : Admissible m n (insert a W) F (insert a W)) :
    optional (insert a W) F D =
      keepAfterWitness a (optional W F D) ∧
    mass w (D ∩ insert a W) =
      mass w (D ∩ W) + (if a ∈ D then w a else 0) := by
  exact WitnessOrientation.optional_anchor_update m n W F D w a hfresh hW

end WitnessOrientationChallenge
