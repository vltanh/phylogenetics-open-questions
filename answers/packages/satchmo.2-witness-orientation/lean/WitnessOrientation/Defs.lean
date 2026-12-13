import Mathlib

open scoped BigOperators

namespace WitnessOrientation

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

end WitnessOrientation
