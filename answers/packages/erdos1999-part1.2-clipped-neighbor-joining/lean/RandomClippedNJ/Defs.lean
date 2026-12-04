import Mathlib

/-! Finite score and radius quantities for random clipped neighbor joining. -/

open scoped BigOperators

namespace RandomClippedNJ

noncomputable section

def clipped (a : ℝ) (L : ℕ) (mismatch : ℝ) : ℝ :=
  -Real.log (max (1 - 2 * mismatch) (Real.rpow (L : ℝ) (-a)))

def averageRow {X : Type} [Fintype X] (d : X → X → ℝ) (i : X) : ℝ :=
  (∑ j, d i j) / (Fintype.card X : ℝ)

def score {X : Type} [Fintype X] (d : X → X → ℝ) (i j : X) : ℝ :=
  d i j - ((∑ k, d i k) + (∑ k, d j k)) / ((Fintype.card X : ℝ) - 2)

def rowTolerance (n K : ℕ) (R : ℝ) : ℝ :=
  R * ((K : ℝ) / n + Real.sqrt (3 * K * Real.log n / n))

def rowFailure (n L r : ℕ) (minLength : ℝ) : ℝ :=
  2 / ((n : ℝ) ^ 4) + (n : ℝ) ^ 2 * L * Real.exp (-minLength * r)

def binaryMGF (t : ℝ) : ℕ → ℝ
  | 0 => Real.exp t
  | j + 1 => Real.exp t * (1 + binaryMGF t j ^ 2) / 2

def isGoodGapOrder (p : Equiv.Perm (Fin 5)) : Prop :=
  (∀ j : Fin 5, 1 ≤ j.val → j.val ≤ 3 →
    (p j).val < (p 0).val ∧ (p j).val < (p 4).val) ∧
      ((p 2).val < (p 1).val ∨ (p 2).val < (p 3).val)

end
end RandomClippedNJ
