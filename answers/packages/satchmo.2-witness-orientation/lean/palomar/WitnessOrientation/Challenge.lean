import Mathlib

open scoped BigOperators

namespace WitnessOrientationChallenge

abbrev ColumnPair := ℕ × ℕ

def Precedes (e a : ColumnPair) : Prop :=
  e.1 < a.1 ∧ e.2 < a.2

def Compatible (e a : ColumnPair) : Prop :=
  e = a ∨ Precedes e a ∨ Precedes a e

def Matching (m n : ℕ) (C : Finset ColumnPair) : Prop :=
  (∀ e ∈ C, e.1 < m ∧ e.2 < n) ∧
  (∀ e ∈ C, ∀ a ∈ C, Compatible e a)

/-- Coordinates are zero based. Witnesses must be present and exclusions absent. -/
def Admissible (m n : ℕ) (W F T : Finset ColumnPair) : Prop :=
  Matching m n T ∧ W ⊆ T ∧ Disjoint T F

noncomputable def mass (w : ColumnPair → ℝ) (D : Finset ColumnPair) : ℝ :=
  ∑ e ∈ D, w e

noncomputable def loss (w : ColumnPair → ℝ) (α β : ℝ) (C T : Finset ColumnPair) : ℝ :=
  α * mass w (C \ T) + β * mass w (T \ C)

noncomputable def optional (W F D : Finset ColumnPair) : Finset ColumnPair := by
  classical
  exact (D \ W).filter (fun e => e ∉ F ∧ ∀ a ∈ W, Compatible e a)

noncomputable def delta (w : ColumnPair → ℝ) (α : ℝ) (P Q : Finset ColumnPair) : ℝ :=
  α * (mass w P - mass w Q)

noncomputable def lower (w : ColumnPair → ℝ) (α β : ℝ)
    (C₀ C₁ W F : Finset ColumnPair) : ℝ :=
  let P := C₀ \ C₁
  let Q := C₁ \ C₀
  delta w α P Q -
    (α + β) * (mass w (P ∩ W) + mass w (optional W F P) - mass w (Q ∩ W))

noncomputable def upper (w : ColumnPair → ℝ) (α β : ℝ)
    (C₀ C₁ W F : Finset ColumnPair) : ℝ :=
  let P := C₀ \ C₁
  let Q := C₁ \ C₀
  delta w α P Q -
    (α + β) * (mass w (P ∩ W) - mass w (Q ∩ W) - mass w (optional W F Q))

noncomputable def regret (w : ColumnPair → ℝ) (α β : ℝ) (C D T : Finset ColumnPair) : ℝ :=
  loss w α β C T - min (loss w α β C T) (loss w α β D T)

def leftCount {k : ℕ} (coordinate : Fin k → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => coordinate i < a)).card

def rightCount {k : ℕ} (coordinate : Fin k → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => coordinate i ≤ a)).card

noncomputable def keepAfterWitness (a : ColumnPair) (D : Finset ColumnPair) :
    Finset ColumnPair := by
  classical
  exact D.filter (fun e => e ≠ a ∧ Compatible e a)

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
  sorry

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
  sorry

/-- Theorem 2: when both candidates are feasible, their cross-losses decide dominance. -/
theorem uniform_choice_iff_zero_cross_loss
    (m n : ℕ) (W F C₀ C₁ : Finset ColumnPair) (w : ColumnPair → ℝ) (α β : ℝ)
    (h₀ : Admissible m n W F C₀) (h₁ : Admissible m n W F C₁)
    (hw : ∀ e, 0 ≤ w e) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ((∀ T, Admissible m n W F T → loss w α β C₀ T ≤ loss w α β C₁ T) ↔
      loss w α β C₀ C₁ = 0) ∧
    ((∀ T, Admissible m n W F T → loss w α β C₁ T ≤ loss w α β C₀ T) ↔
      loss w α β C₁ C₀ = 0) := by
  sorry

/-- Theorem 3: the compatibility test reduces to two index ranges and an exact hit. -/
theorem incompatible_range {k : ℕ} (chain : Fin k → ColumnPair)
    (hchain : ∀ i j, i < j → Precedes (chain i) (chain j))
    (a : ColumnPair) (i : Fin k) :
    let x := fun j => (chain j).1
    let y := fun j => (chain j).2
    let l := min (leftCount x a.1) (leftCount y a.2)
    let r := max (rightCount x a.1) (rightCount y a.2)
    Compatible (chain i) a ↔ i.val < l ∨ r ≤ i.val ∨ chain i = a := by
  sorry

/-- Theorem 3: clear the invalidated optional pairs and transfer the exact new witness. -/
theorem optional_anchor_update
    (m n : ℕ) (W F D : Finset ColumnPair) (w : ColumnPair → ℝ) (a : ColumnPair)
    (hfresh : a ∉ W) (hW : Admissible m n (insert a W) F (insert a W)) :
    optional (insert a W) F D =
      keepAfterWitness a (optional W F D) ∧
    mass w (D ∩ insert a W) =
      mass w (D ∩ W) + (if a ∈ D then w a else 0) := by
  sorry

end WitnessOrientationChallenge
