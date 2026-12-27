module

public import ExactCycleTest.Defs
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

abbrev Cell := Σ _ : ℕ, ℕ

def grid (n : ℕ) : Finset Cell :=
  (Finset.range (n + 1)).sigma fun m => Finset.range (n - m + 1)

def obs (n : ℕ) (c : Cell) : Counts :=
  row n c.1 c.2

def multiplicity (n : ℕ) (c : Cell) : ℕ :=
  n.choose c.1 * (n - c.1).choose c.2

noncomputable def mass (n : ℕ) (p : CF) (c : Cell) : ℝ :=
  multiplicity n c * likelihood p (obs n c)

noncomputable def pValue (a : ℝ) (n : ℕ) (y : Counts) : ℝ :=
  sSup (bernstein n (tailControls a n (ratio a n y)) '' Set.Icc a 1)

noncomputable def rejectProb (n : ℕ) (p : CF) (u : Counts → ℝ) (α : ℝ) : ℝ :=
  ∑ c ∈ grid n, if u (obs n c) ≤ α then mass n p c else 0

noncomputable def randomized (n : ℕ) (p : CF) (w : Counts → ℝ) : ℝ :=
  ∑ c ∈ grid n, w (obs n c) * mass n p c

def fourImage (p : CF) : Prop :=
  ∃ (e : Equiv.Perm Axis) (g u v : ℝ),
    0 < g ∧ g < 1 ∧ 0 < u ∧ u < 1 ∧ 0 < v ∧ v < 1 ∧ fourCycle g u v = p ∘ e

noncomputable def distance (a : ℝ) (p : CF) : ℝ :=
  min (distanceToBranch a 0 p) (min (distanceToBranch a 1 p) (distanceToBranch a 2 p))

noncomputable def controlsStep (x : ℝ) (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1-x) * b i + x * b (i+1)

end ExactCycleTest
