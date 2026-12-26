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
