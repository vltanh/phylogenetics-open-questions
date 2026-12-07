module

public import Mathlib

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ExactAMA

abbrev Alignment (R : Type) := List (List R)

def paired {R : Type} (a : Alignment R) (u v : R) : Prop :=
  ∃ column ∈ a, u ∈ column ∧ v ∈ column

def rowOf {R : Type} (row : R → ℕ) (i : ℕ) (a : Alignment R) : List R :=
  a.flatten.filter (fun r => row r == i)

def valid {R : Type} (row : R → ℕ) (input : ℕ → List R) (a : Alignment R) : Prop :=
  (∀ i, rowOf row i a = input i) ∧
  ∀ column ∈ a, column ≠ [] ∧ (column.map row).Nodup

def project {R : Type} (block : R → ℕ) (b : ℕ) (a : Alignment R) : Alignment R :=
  (a.map (fun col => col.filter (fun r => block r == b))).filter
    (fun col => !col.isEmpty)

def splitThenConcatenate {R : Type} (block : R → ℕ) (count : ℕ)
    (a : Alignment R) : Alignment R :=
  (List.range count).flatMap (fun b => project block b a)

def matchScore {R : Type} [Fintype R] (row : R → ℕ) (w : R → R → ℝ)
    (a : Alignment R) : ℝ := by
  classical
  exact ∑ u : R, ∑ v : R, if row u < row v ∧ paired a u v then w u v else 0

def amaIncrement {R : Type} (row : R → ℕ) (p : R → R → ℝ)
    (gap : R → ℕ → ℝ) (factor : ℝ) : R → R → ℝ :=
  fun u v => p u v - factor * (gap u (row v) + gap v (row u))

def gapScore {R : Type} [Fintype R] (row : R → ℕ) (rowCount : ℕ)
    (gap : R → ℕ → ℝ) (factor : ℝ) (a : Alignment R) : ℝ := by
  classical
  exact factor * ∑ u : R, ∑ j ∈ Finset.range rowCount,
    if row u ≠ j ∧ ¬ (∃ v, row v = j ∧ paired a u v) then gap u j else 0

def allGap {R : Type} [Fintype R] (row : R → ℕ) (rowCount : ℕ)
    (gap : R → ℕ → ℝ) (factor : ℝ) : ℝ :=
  factor * ∑ u : R, ∑ j ∈ Finset.range rowCount, if row u ≠ j then gap u j else 0

def oneLetterAMATerm (same : Bool) (p : ℝ) : ℝ :=
  if same then p else (1 - p) / 2 + (1 - p) / 2

def disagreements (same : Bool) (truth : List Bool) : ℕ :=
  (truth.filter (fun b => b != same)).length

end ExactAMA
