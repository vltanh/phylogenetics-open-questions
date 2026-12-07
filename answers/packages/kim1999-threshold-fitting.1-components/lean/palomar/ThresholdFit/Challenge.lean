module

public import Mathlib

namespace ThresholdFit

@[expose] public noncomputable section

def entryFits (q r d fitted : ℝ) : Prop :=
  min d fitted < q → |d - fitted| ≤ r

def fits {V : Type*} (q r : ℝ) (d fitted : V → V → ℝ) : Prop :=
  ∀ i j, i ≠ j → entryFits q r (d i j) (fitted i j)

def componentFits {V C : Type*} (q r : ℝ) (block : V → C)
    (d fitted : V → V → ℝ) : Prop :=
  ∀ i j, i ≠ j → block i = block j → entryFits q r (d i j) (fitted i j)

def pathBudget (q d s : ℝ) (length : ℕ) : ℝ :=
  max 0 (min ((q - s) / length) ((d - s) / ((length : ℝ) + 1)))

def capacity (s r : ℝ) (pathLength : ℕ) : ℝ :=
  s + (pathLength : ℝ) * r

def positiveForestDistance (s r η : ℝ) (pathLength : ℕ) : ℝ :=
  s + (pathLength : ℝ) * r - 2 * η * ((pathLength : ℝ) - 1)

end

end ThresholdFit

public section

namespace ThresholdFitChallenge
open ThresholdFit

theorem long_pair_bound (q r d fitted : ℝ) (_hr : 0 ≤ r) (hd : q ≤ d) :
    entryFits q r d fitted ↔ min q (d - r) ≤ fitted := by
  sorry

theorem fixed_cutoff_matches_full_loss {V : Type*} (q r : ℝ)
    (d fitted : V → V → ℝ) (short : ∀ i j, i ≠ j → d i j < q) :
    fits q r d fitted ↔ ∀ i j, i ≠ j → |d i j - fitted i j| ≤ r := by
  sorry

theorem component_budget {V C : Type*} (q r : ℝ) (block : V → C)
    (d fitted : V → V → ℝ)
    (far : ∀ i j, block i ≠ block j → q ≤ d i j ∧ q ≤ fitted i j) :
    fits q r d fitted ↔ componentFits q r block d fitted := by
  sorry

theorem forest_path_budget (q r d s : ℝ) (pathLength : ℕ)
    (hr : 0 ≤ r) (hLength : 0 < pathLength) :
    min q (d - r) ≤ capacity s r pathLength ↔ pathBudget q d s pathLength ≤ r := by
  sorry

theorem strict_forest_path_slack (q r d s : ℝ) (pathLength : ℕ)
    (hLength : 2 ≤ pathLength) :
    min q (d - r) < capacity s r pathLength ↔
      ∃ η > 0, min q (d - r) ≤ positiveForestDistance s r η pathLength := by
  sorry

end ThresholdFitChallenge
