module

public import Mathlib

/-! Exact moment criteria for four-species binary character data.

The three splits in this file are 12|34, 13|24, and 14|23. The seven
moment coordinates are pairs 12, 13, 14, 23, 24, 34, then all four leaves.
A site law is a probability mass on four signs encoded by Boolean values.
An alignment is a finite function on independently generated sites.
Theorems give the test, an open region with positive detection margin,
and an open region of exact equality with a fixed-topology tree mixture.
-/
@[expose] public section

noncomputable section

namespace CavenderQuartet

open scoped BigOperators

abbrev Pattern := Fin 4 → Bool
abbrev Law := Pattern → ℝ
abbrev Moments := Fin 7 → ℝ
abbrev CycleParameters := Fin 9 → ℝ

inductive Split
  | split12 | split13 | split14
  deriving DecidableEq

def side : Split → Fin 4 → Bool
  | .split12, i => decide (i = 0 ∨ i = 1)
  | .split13, i => decide (i = 0 ∨ i = 2)
  | .split14, i => decide (i = 0 ∨ i = 3)

def sign (b : Bool) : ℝ := if b then 1 else -1

def kernel (f : ℝ) (x y : Bool) : ℝ := (1 + f * sign x * sign y) / 2

def signProducts (x : Pattern) : Moments :=
  ![sign (x 0) * sign (x 1), sign (x 0) * sign (x 2), sign (x 0) * sign (x 3),
    sign (x 1) * sign (x 2), sign (x 1) * sign (x 3), sign (x 2) * sign (x 3),
    ∏ i : Fin 4, sign (x i)]

def moments (L : Law) : Moments := fun i => ∑ x : Pattern, L x * signProducts x i

def isLaw (L : Law) : Prop :=
  (∀ x, 0 ≤ L x) ∧ (∑ x : Pattern, L x) = 1

def isComplementSymmetric (L : Law) : Prop := ∀ x, L (fun i => !(x i)) = L x

def treeLaw (s : Split) (p : Fin 4 → ℝ) (t : ℝ) : Law := fun x =>
  ∑ u : Bool × Bool, (1 / 2 : ℝ) * kernel t u.1 u.2 *
    ∏ i : Fin 4, kernel (p i) (if side s i then u.1 else u.2) (x i)

def pendantIndex (i : Fin 4) : Fin 9 := ⟨i.val, by omega⟩

/-- Coordinate order is four pendants, then a, b, c, d, and g. -/
def cycleLaw (z : CycleParameters) : Law := fun x =>
  ∑ u : Pattern, (1 / 2 : ℝ) * kernel (z 5) (u 1) (u 2) *
    kernel (z 6) (u 2) (u 3) *
    (z 8 * kernel (z 4) (u 1) (u 0) + (1 - z 8) * kernel (z 7) (u 3) (u 0)) *
    ∏ i : Fin 4, kernel (z (pendantIndex i)) (u i) (x i)

def cycleMomentFormula (z : CycleParameters) : Moments :=
  let a := z 4
  let b := z 5
  let c := z 6
  let d := z 7
  let g := z 8
  ![z 0*z 1*(g*a+(1-g)*d*c*b), z 0*z 2*(g*a*b+(1-g)*d*c),
    z 0*z 3*(g*a*b*c+(1-g)*d), z 1*z 2*b, z 1*z 3*b*c, z 2*z 3*c,
    z 0*z 1*z 2*z 3*(g*a*c+(1-g)*b*d)]

def splitIndices : Split → Fin 7 × Fin 7
  | .split12 => (0, 5)
  | .split13 => (1, 4)
  | .split14 => (2, 3)

def respectsSplit (s : Split) (m : Moments) : Prop :=
  m 6 ≤ m (splitIndices s).1 ∧ m 6 ≤ m (splitIndices s).2

def score (m : Moments) : ℝ :=
  m 6 - max (min (m 0) (m 5)) (max (min (m 1) (m 4)) (min (m 2) (m 3)))

def interior (z : CycleParameters) : Prop := ∀ i, z i ∈ Set.Ioo (0 : ℝ) 1

def detectable : CycleParameters :=
  ![99/100, 99/100, 99/100, 99/100, 99/100, 2/5, 7/10, 99/100, 1/6]

def overlap : CycleParameters := ![1/4, 1/4, 1/4, 1/4, 1/2, 1/2, 1/2, 1/2, 1/2]

def highLeaves : Fin 8 → Finset (Fin 4) :=
  ![∅, {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}, Finset.univ]

def regime (j : Fin 8) : Law :=
  treeLaw .split12 (fun i => if i ∈ highLeaves j then 9/10 else 1/10) (19/20)

def overlapWeights : Fin 8 → ℝ :=
  fun j => (![24683491, 204835, 28885, 249885, 657885, 28885, 592435, 13859] j : ℝ) / 26460160

def mixture (w : Fin 8 → ℝ) : Law := fun x => ∑ j : Fin 8, w j * regime j x

def parameterMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => Fin.cases (1 : ℝ) (fun k => moments (regime j) k) i

def averageMoments {n : ℕ} (L : Fin n → Law) : Moments :=
  fun i => (∑ k, moments (L k) i) / n

def empiricalMoments {n : ℕ} (x : Fin n → Pattern) : Moments :=
  fun i => (∑ k, signProducts (x k) i) / n

def sampleRisk {n : ℕ} (L : Fin n → Law)
    (bad : (Fin n → Pattern) → Prop) : ℝ := by
  classical
  exact ∑ x : Fin n → Pattern, if bad x then ∏ k : Fin n, L k (x k) else 0

def radius (n : ℕ) (alpha : ℝ) : ℝ :=
  Real.sqrt (Real.log (14 / alpha) / (2 * n))

end CavenderQuartet

end

namespace CavenderQuartetChallenge

open CavenderQuartet
open scoped BigOperators

/-- Lemma 1. The two cherry moments of the tree bound its fourth moment. -/
theorem tree_cherry_bounds (s : Split) (p : Fin 4 → ℝ) (t : ℝ)
    (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    respectsSplit s (moments (treeLaw s p t)) := by
  sorry

/-- Lemma 1. The displayed-tree mixture yields the seven stated moments. -/
theorem cycle_moments (z : CycleParameters) :
    moments (cycleLaw z) = cycleMomentFormula z := by
  sorry

/-- Theorem 2. A finite mixture of branch regimes on a common topology retains the bounds. -/
theorem mixture_null {m : ℕ} (s : Split) (weights : Fin m → ℝ) (regimes : Fin m → Law)
    (hnonneg : ∀ j, 0 ≤ weights j)
    (hc : ∀ j, respectsSplit s (moments (regimes j))) :
    respectsSplit s (moments (fun x => ∑ j, weights j * regimes j x)) := by
  sorry

/-- Theorem 2. Averaging preserves the null inequalities for a common split. -/
theorem average_null {n : ℕ} (hn : n ≠ 0) (s : Split) (L : Fin n → Law)
    (hc : ∀ k, respectsSplit s (moments (L k))) :
    score (averageMoments L) ≤ 0 := by
  sorry

/-- Theorem 2. A sign-moment error of at most 2η changes the score by at most 4η. -/
theorem score_error (m estimated : Moments) (eta : ℝ)
    (he : ∀ i, |estimated i - m i| ≤ 2 * eta) :
    |score estimated - score m| ≤ 4 * eta := by
  sorry

/-- Theorem 2. Type I and II errors under independent site laws.
The probability of an alignment is the product of its site probabilities.
Hoeffding's inequality for this finite product law is an unfinished proof step. -/
theorem finite_test {n : ℕ} (hn : 0 < n) (L : Fin n → Law) (hL : ∀ k, isLaw (L k))
    (alpha : ℝ) (ha : alpha ∈ Set.Ioo (0 : ℝ) 1) :
    ((∃ s, ∀ k, respectsSplit s (moments (L k))) →
      sampleRisk L (fun x => 4 * radius n alpha < score (empiricalMoments x)) ≤ alpha) ∧
    (0 < score (averageMoments L) →
      (32 * Real.log (14 / alpha) / (score (averageMoments L)) ^ 2 < (n : ℝ)) →
      sampleRisk L (fun x => score (empiricalMoments x) ≤ 4 * radius n alpha) ≤ alpha) := by
  sorry

/-- Theorem 3. An interior cycle has margin above 1/30. -/
theorem detectable_witness :
    interior detectable ∧ score (moments (cycleLaw detectable)) =
      (7181104491 : ℝ) / 200000000000 ∧
      (1 / 30 : ℝ) < score (moments (cycleLaw detectable)) := by
  sorry

/-- Theorem 3. Detectability holds on an open set of interior cycle parameters. -/
theorem detectable_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ detectable ∈ U ∧
      ∀ z ∈ U, interior z ∧ 0 < score (moments (cycleLaw z)) := by
  sorry

/-- Section 3. Seven moments determine a symmetric normalized site law. -/
theorem law_eq_of_moments_eq (L R : Law) (hL : isLaw L) (hR : isLaw R)
    (hLSymm : isComplementSymmetric L) (hRSymm : isComplementSymmetric R)
    (hm : moments L = moments R) : L = R := by
  sorry

/-- Theorem 4. The eight positive tree assignments have an invertible affine moment matrix. -/
theorem matrix_determinant :
    parameterMatrix.det = (18149023744 : ℝ) / 152587890625 := by
  sorry

/-- Theorem 4. The two site laws agree at the specified overlap witness. -/
theorem overlap_witness :
    interior overlap ∧ (∀ j, 0 < overlapWeights j) ∧
      (∑ j, overlapWeights j) = 1 ∧ cycleLaw overlap = mixture overlapWeights := by
  sorry

/-- Theorem 4. The same eight positive tree assignments give overlap on an open set. -/
theorem overlap_neighborhood :
    ∃ U : Set CycleParameters, IsOpen U ∧ overlap ∈ U ∧
      ∀ z ∈ U, interior z ∧ ∃ w : Fin 8 → ℝ,
        (∀ j, 0 < w j) ∧ (∑ j, w j) = 1 ∧ cycleLaw z = mixture w := by
  sorry

/-- Section 3. Identical site laws give identical risk for every fixed alignment test. -/
theorem no_power_on_overlap (n : ℕ) (b : (Fin n → Pattern) → Prop) :
    sampleRisk (fun _ => cycleLaw overlap) b = sampleRisk (fun _ => mixture overlapWeights) b := by
  sorry

end CavenderQuartetChallenge
