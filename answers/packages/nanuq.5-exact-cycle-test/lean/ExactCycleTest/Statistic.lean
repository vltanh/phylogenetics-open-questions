module

public import ExactCycleTest.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped BigOperators
namespace ExactCycleTest

noncomputable def branchRatio (a : ℝ) (n : ℕ) (i : Axis) (y : Counts) : ℝ :=
  branchMLE a n y i / likelihood (empirical n y) y

noncomputable def profile (a : ℝ) (n m : ℕ) (i : Axis) (j : ℕ) : ℝ :=
  -Real.log (branchRatio a n i (row n m j))

noncomputable def freq (p : CF) (S : Finset Axis) : ℝ := ∑ i ∈ S, p i

noncomputable def tilt (p : CF) (S : Finset Axis) (t : ℝ) : CF :=
  fun i => p i * Real.exp ((if i ∈ S then t else 0) - (freq p S * t + t^2/8))

noncomputable def falloff (n : ℕ) (d : ℝ) : ℝ := Real.exp (-(n:ℝ) * d^2 / 2)

noncomputable def lossTail (n : ℕ) (p : CF) (d : ℝ) : ℝ :=
  ∑ c ∈ grid n, if d ≤ lossL1 (empirical n (obs n c)) p then mass n p c else 0

end ExactCycleTest
