import Mathlib

noncomputable section

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace BranchTests

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- A whitened path design after eliminating the positive nuisance columns. -/
def fitCone {m k : ℕ} (V : Fin k → Space m) («omit» : Option (Fin k)) :
    Set (Space m) :=
  {z | ∃ a : Fin k → ℝ, (∀ j, 0 ≤ a j) ∧
    (∀ j, «omit» = some j → a j = 0) ∧ ∑ j, a j • V j = z}

def residualSS {m : ℕ} (C : Set (Space m)) (z : Space m) : ℝ :=
  sInf ((fun y : Space m => ‖z - y‖ ^ 2) '' C)

/-- The squared residual reduction of each collapse uses the same full fit. -/
def collapseStatistic {m k : ℕ} (V : Fin k → Space m) (z : Space m)
    (i : Fin k) : ℝ :=
  residualSS (fitCone V (some i)) z - residualSS (fitCone V none) z

def minimizesResidual {m : ℕ} (C : Set (Space m)) (z y : Space m) : Prop :=
  y ∈ C ∧ ∀ v ∈ C, ‖z - y‖ ^ 2 ≤ ‖z - v‖ ^ 2

def positiveCosSquare (φ : ℝ) : ℝ := (max 0 (Real.cos φ)) ^ 2

def projectionSquare (θ φ : ℝ) : ℝ :=
  if 0 ≤ φ ∧ φ ≤ θ then 1
  else max (positiveCosSquare φ) (positiveCosSquare (φ - θ))

def firstGap (θ φ : ℝ) : ℝ := projectionSquare θ φ - positiveCosSquare (φ - θ)

def secondGap (θ φ : ℝ) : ℝ := projectionSquare θ φ - positiveCosSquare φ

def angularSupport (θ : ℝ) : Set ℝ := Set.Icc (-Real.pi / 2) (θ + Real.pi / 2)

def tailKernel (c g : ℝ) : ℝ :=
  if g ≤ 0 then 0 else Real.exp (-c / (2 * g))

def angularTail (θ c : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ φ in (-Real.pi / 2)..(θ + Real.pi / 2), tailKernel c (g φ)) /
    (2 * Real.pi)

def marginalTail (θ c : ℝ) : ℝ := angularTail θ c (firstGap θ)

def jointExceedance (θ c : ℝ) : ℝ :=
  angularTail θ c (fun φ => min (firstGap θ φ) (secondGap θ φ))

def maximumTail (θ c : ℝ) : ℝ :=
  angularTail θ c (fun φ => max (firstGap θ φ) (secondGap θ φ))

def pairWeight (t : ℝ) (p : Fin 5 × Fin 5) : ℝ :=
  if p.1 = 2 ∨ p.2 = 2 then t else 1

def pendant (i : Fin 5) (p : Fin 5 × Fin 5) : ℝ :=
  if p.1 = i ∨ p.2 = i then 1 else 0

def cherrySide (k : Fin 2) (i : Fin 5) : Bool :=
  if k = 0 then decide (i = 0 ∨ i = 1) else decide (i = 3 ∨ i = 4)

def splitColumn (k : Fin 2) (p : Fin 5 × Fin 5) : ℝ :=
  if cherrySide k p.1 = cherrySide k p.2 then 0 else 1

def weightedInner (t : ℝ) (a b : Fin 5 × Fin 5 → ℝ) : ℝ :=
  ∑ p : Fin 5 × Fin 5, if p.1 < p.2 then pairWeight t p * a p * b p else 0

def adjustedColumn (a : Fin 2 → Fin 5 → ℝ) (k : Fin 2)
    (p : Fin 5 × Fin 5) : ℝ :=
  splitColumn k p - ∑ i, a k i * pendant i p

/-- Chi-square one survival, expressed as the two standard normal tails. -/
def chiSquareOneTail (c : ℝ) : ℝ :=
  2 * (∫ x in Set.Ioi (Real.sqrt c),
    Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi))

def exceeds {k : ℕ} (I : Set (Fin k)) (c : ℝ) : Set (Fin k → ℝ) :=
  {z | ∃ i ∈ I, c < z i}

end BranchTests
