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

namespace LogDetIntervalChallenge

open LogDetInterval

/-- Equation (1). Corrected LogDet is the sum of determinant lengths on both paths. -/
theorem corrected_logdet_path {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (left right : List (Generator n)) :
    unscaledCorrectedLogDet p (jointFromPaths p left right) =
      pathLength left + pathLength right := by
  sorry

/-- Theorem 1. Exact product of closed intervals, with reversible realization. -/
theorem attainable_tree_counts {n : ℕ} {E : Type} [Fintype E]
    (p : State n → ℝ) (hp : PositiveDistribution p) (lo hi : ℝ)
    (extrema : PairExtrema p lo hi) (d c : E → ℝ) (hd : ∀ e, 0 ≤ d e) :
    ((∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
      determinantLength (q e) = d e ∧ changeCount p (q e) = c e) ↔
        ∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) ∧
    ((∀ e, d e * lo ≤ c e ∧ c e ≤ d e * hi) →
      ∃ q : E → Generator n, ∀ e, StationaryGenerator p (q e) ∧
        Reversible p (q e) ∧ determinantLength (q e) = d e ∧
        changeCount p (q e) = c e) := by
  sorry

/-- Theorem 1. Exact local interval with strictly positive off-diagonal rates. -/
theorem attainable_strict_counts {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (lo hi d c : ℝ) (extrema : PairExtrema p lo hi) :
    (∃ q : Generator n, StationaryGenerator p q ∧ PositiveRates q ∧
      determinantLength q = d ∧ changeCount p q = c) ↔
      0 < d ∧ ((lo = hi ∧ c = d * lo) ∨ (d * lo < c ∧ c < d * hi)) := by
  sorry

/-- Theorem 2. A positive length determines the count exactly for two states or uniform frequencies. -/
theorem count_identified_iff {n : ℕ} (p : State n → ℝ)
    (hp : PositiveDistribution p) (d : ℝ) (hd : 0 < d) :
    (∀ q r : Generator n, StationaryGenerator p q → StationaryGenerator p r →
      determinantLength q = d → determinantLength r = d →
      changeCount p q = changeCount p r) ↔ n = 0 ∨ Uniform p := by
  sorry

end LogDetIntervalChallenge
