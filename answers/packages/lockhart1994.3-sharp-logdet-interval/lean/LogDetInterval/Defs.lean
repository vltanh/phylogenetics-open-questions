module

public import Mathlib

@[expose] public section

namespace LogDetInterval

open scoped BigOperators

abbrev State (n : ℕ) := Fin (n + 2)
abbrev Generator (n : ℕ) := Matrix (State n) (State n) ℝ

def PositiveDistribution {n : ℕ} (p : State n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i, p i) = 1

def StationaryGenerator {n : ℕ} (p : State n → ℝ) (q : Generator n) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ q i j) ∧
  (∀ i, (∑ j, q i j) = 0) ∧
  (∀ j, (∑ i, p i * q i j) = 0)

def Reversible {n : ℕ} (p : State n → ℝ) (q : Generator n) : Prop :=
  ∀ i j, p i * q i j = p j * q j i

def PositiveRates {n : ℕ} (q : Generator n) : Prop :=
  ∀ i j, i ≠ j → 0 < q i j

noncomputable def determinantLength {n : ℕ} (q : Generator n) : ℝ :=
  -(∑ i, q i i)

noncomputable def changeCount {n : ℕ} (p : State n → ℝ) (q : Generator n) : ℝ :=
  -(∑ i, p i * q i i)

noncomputable def harmonic {n : ℕ} (p : State n → ℝ) (i j : State n) : ℝ :=
  2 / ((p i)⁻¹ + (p j)⁻¹)

def PairExtrema {n : ℕ} (p : State n → ℝ) (lo hi : ℝ) : Prop :=
  (∀ i j, i < j → lo ≤ harmonic p i j ∧ harmonic p i j ≤ hi) ∧
  (∃ i j, i < j ∧ harmonic p i j = lo) ∧
  (∃ i j, i < j ∧ harmonic p i j = hi)

def Uniform {n : ℕ} (p : State n → ℝ) : Prop :=
  ∀ i j, p i = p j

noncomputable def transitionProduct {n : ℕ} (path : List (Generator n)) : Generator n :=
  (path.map (fun q => NormedSpace.exp q)).prod

noncomputable def jointFromPaths {n : ℕ} (p : State n → ℝ)
    (left right : List (Generator n)) : Generator n :=
  (transitionProduct left).transpose * Matrix.diagonal p * transitionProduct right

noncomputable def pathLength {n : ℕ} (path : List (Generator n)) : ℝ :=
  (path.map determinantLength).sum

noncomputable def unscaledCorrectedLogDet {n : ℕ}
    (p : State n → ℝ) (joint : Generator n) : ℝ :=
  -Real.log joint.det + ∑ i, Real.log (p i)

end LogDetInterval
