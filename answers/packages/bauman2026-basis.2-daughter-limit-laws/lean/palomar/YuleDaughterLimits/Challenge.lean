import Mathlib

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace YuleDaughterLimitsChallenge

inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq

abbrev Toll := ℕ → ℕ → ℝ

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .node left right => left.leaves + right.leaves

noncomputable def Tree.total (g : Toll) : Tree → ℝ
  | .leaf => 0
  | .node left right =>
      g left.leaves right.leaves + left.total g + right.total g

noncomputable def Tree.weight : Tree → ℝ
  | .leaf => 1
  | .node left right =>
      left.weight * right.weight / (↑(left.leaves + right.leaves) - 1)

structure ShapeIndex where
  shapes : ℕ → Finset Tree
  complete : ∀ (n : ℕ) (t : Tree), t ∈ shapes n ↔ t.leaves = n

noncomputable def expectation (trees : ShapeIndex) (n : ℕ) (f : Tree → ℝ) : ℝ :=
  ∑ t ∈ trees.shapes n, t.weight * f t

noncomputable def covariance (trees : ShapeIndex) (n : ℕ) (g k : Toll) : ℝ :=
  expectation trees n (fun t => t.total g * t.total k) -
    expectation trees n (Tree.total g) * expectation trees n (Tree.total k)

noncomputable def daughter (a : ℕ × ℕ) : Toll :=
  fun i j => if min i j = a.1 ∧ max i j = a.2 then 1 else 0

noncomputable def splitAverage (n : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 n, f i) / (↑n - 1)

noncomputable def transfer (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  a n + 2 * n * (∑ m ∈ Finset.Ico 2 n, a m / ((m : ℝ) * (m + 1)))

noncomputable def rootToll (g : Toll) (n : ℕ) : ℝ :=
  splitAverage n (fun i => g i (n - i))

noncomputable def mean (g : Toll) : ℕ → ℝ := transfer (rootToll g)

noncomputable def innovation (g : Toll) (n i : ℕ) : ℝ :=
  g i (n - i) + mean g i + mean g (n - i) - mean g n

noncomputable def rootCovariance (g k : Toll) (n : ℕ) : ℝ :=
  splitAverage n (fun i => innovation g n i * innovation k n i)

def size (a : ℕ × ℕ) : ℕ := a.1 + a.2

def Valid (a : ℕ × ℕ) : Prop := 0 < a.1 ∧ a.1 ≤ a.2

noncomputable def rootProbability (a : ℕ × ℕ) : ℝ :=
  (if a.1 = a.2 then 1 else 2) / (↑(size a) - 1)

noncomputable def defect (a : ℕ × ℕ) (u : ℕ) : ℝ :=
  mean (daughter a) u - 2 * rootProbability a * u / (↑(size a) * (size a + 1))

noncomputable def slope (a b : ℕ × ℕ) : ℝ :=
  let t := size a + size b
  (∑ m ∈ Finset.Icc 2 t,
      2 * rootCovariance (daughter a) (daughter b) m / ((m : ℝ) * (m + 1))) +
    (2 * ∑ u ∈ Finset.Icc 1 (min (size a) (size b)), defect a u * defect b u) /
      ((t : ℝ) * (t + 1))

noncomputable def centeredProfile (α : ℝ) (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  let p := ∫ x in (0 : ℝ)..1, φ x
  if α = 1 then
    φ u + 2 * p * (u * Real.log u + (1 - u) * Real.log (1 - u))
  else
    φ u + (α + 1) * p / (α - 1) * (u ^ α + (1 - u) ^ α - 1)

def Symmetric (g : Toll) : Prop := ∀ i j, g i j = g j i

def HasProfile (g : Toll) (α : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Set.Icc 0 1) ∧
  (∀ u ∈ Set.Icc (0 : ℝ) 1, φ u = φ (1 - u)) ∧
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Ico 1 n,
    |g i (n - i) / (n : ℝ) ^ α - φ (i / (n : ℝ))| < ε

def BoundedGrowth (g : Toll) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n i, i ∈ Finset.Ico 1 n →
    |g i (n - i)| ≤ C * (n : ℝ) ^ α

structure Family (d : ℕ) where
  toll : Fin d → Toll
  exponent : Fin d → ℝ
  profile : Fin d → ℝ → ℝ
  symmetric : ∀ a, Symmetric (toll a)
  nonnegative_exponent : ∀ a, 0 ≤ exponent a
  low : ∀ a, exponent a < 1 / 2 → BoundedGrowth (toll a) (exponent a)
  high : ∀ a, 1 / 2 ≤ exponent a → HasProfile (toll a) (exponent a) (profile a)

noncomputable def Family.h {d : ℕ} (family : Family d) (a : Fin d) (u : ℝ) : ℝ :=
  centeredProfile (family.exponent a) (family.profile a) u

noncomputable def Family.normalization {d : ℕ} (family : Family d) (a : Fin d) (n : ℕ) : ℝ :=
  if family.exponent a < 1 / 2 then Real.sqrt n
  else if family.exponent a = 1 / 2 then Real.sqrt (n * Real.log n)
  else (n : ℝ) ^ family.exponent a

noncomputable def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * x)

noncomputable def characteristic {d : ℕ} (μ : Measure (Fin d → ℝ))
    (t : Fin d → ℝ) : ℂ :=
  ∫ x, phase (∑ a, t a * x a) ∂μ

noncomputable def treeCharacteristic {d : ℕ} (trees : ShapeIndex) (n : ℕ)
    (family : Family d) (t : Fin d → ℝ) : ℂ :=
  ∑ tree ∈ trees.shapes n, (tree.weight : ℂ) *
    phase (∑ a, t a * (tree.total (family.toll a) - mean (family.toll a) n) /
                 family.normalization a n)

noncomputable def Family.gaussianCovariance {d : ℕ} (family : Family d) (a b : Fin d) : ℝ :=
  if family.exponent a < 1 / 2 ∧ family.exponent b < 1 / 2 then
    ∑' m : ℕ, if m < 2 then 0 else
      2 * rootCovariance (family.toll a) (family.toll b) m / ((m : ℝ) * (m + 1))
  else if family.exponent a = 1 / 2 ∧ family.exponent b = 1 / 2 then
    2 * ∫ u in (0 : ℝ)..1, family.h a u * family.h b u
  else 0

noncomputable def Family.cascadeCovariance {d : ℕ} (family : Family d) (a b : Fin d) : ℝ :=
  if 1 / 2 < family.exponent a ∧ 1 / 2 < family.exponent b then
    (∫ u in (0 : ℝ)..1, family.h a u * family.h b u) /
      (1 - 2 / (family.exponent a + family.exponent b + 1))
  else 0

def IsCascade {d : ℕ} (family : Family d) (μ : Measure (Fin d → ℝ)) : Prop :=
  let high (a : Fin d) := 1 / 2 < family.exponent a
  IsProbabilityMeasure μ ∧
  (∀ a, Integrable (fun x => (x a)^2) μ ∧ (∫ x, x a ∂μ) = 0) ∧
  (∀ᵐ x ∂μ, ∀ a, ¬ high a → x a = 0) ∧
  ∀ t, characteristic μ t =
    ∫ u in (0 : ℝ)..1,
       phase (∑ a, if high a then t a * family.h a u else 0) *
         characteristic μ (fun a => t a * u ^ family.exponent a) *
         characteristic μ (fun a => t a * (1 - u) ^ family.exponent a)


/-- The leaf-indexed recurrence used for both mean and covariance. -/
theorem solve_transfer (a x : ℕ → ℝ) (ha : a 1 = 0) (hx : x 1 = 0)
    (recurrence : ∀ n ≥ 2,
      x n = a n + 2 * splitAverage n x) :
    ∀ n ≥ 1, x n = transfer a n := by
  sorry

/-- Ordered Yule mass and the finite mean/covariance formulas, Theorem 1. -/
theorem finite_moments (trees : ShapeIndex) (g k : Toll) (n : ℕ) (hn : 1 ≤ n) :
    expectation trees n (fun _ => 1) = 1 ∧
    expectation trees n (Tree.total g) = mean g n ∧
    covariance trees n g k = transfer (rootCovariance g k) n := by
  sorry

/-- The explicit tail and finite-support covariance, Theorem 1. -/
theorem eventual_covariance (trees : ShapeIndex) (a b : ℕ × ℕ)
    (ha : Valid a) (hb : Valid b) (n : ℕ) (hn : size a + size b < n) :
    covariance trees n (daughter a) (daughter b) = n * slope a b := by
  sorry

/-- Nontrivial finite combinations have strictly positive limiting variance. -/
theorem slopes_positive (d : ℕ) (coordinate : Fin d → ℕ × ℕ)
    (hinj : Function.Injective coordinate) (valid : ∀ a, Valid (coordinate a))
    (c : Fin d → ℝ) (nonzero : ∃ a, c a ≠ 0) :
    0 < ∑ a, ∑ b, c a * c b * slope (coordinate a) (coordinate b) := by
  sorry

/-- Direct check on the two possible unordered shapes on four leaves. -/
theorem four_leaves (trees : ShapeIndex) :
    covariance trees 4 (daughter (1, 2)) (daughter (1, 3)) = 2 / 9 := by
  sorry

/-- Uniform centering of a continuous root profile, including the logarithmic case. -/
theorem center_profile (g : Toll) (α : ℝ) (φ : ℝ → ℝ)
    (hα : 1 / 2 ≤ α) (profile : HasProfile g α φ) :
    (∫ u in (0 : ℝ)..1, centeredProfile α φ u) = 0 ∧
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ Finset.Ico 1 n,
      |innovation g n i / (n : ℝ) ^ α - centeredProfile α φ (i / (n : ℝ))| < ε := by
  sorry

/-- Joint limit in characteristic-function form, plus convergence of second moments.
The zero off-block Gaussian covariances and product with the cascade
characteristic function encode independence of the three blocks. -/
theorem joint_limits (d : ℕ) (trees : ShapeIndex) (family : Family d) :
    ∃! μ : Measure (Fin d → ℝ),
      IsCascade family μ ∧
      (∀ a b, (∫ x, x a * x b ∂μ) = family.cascadeCovariance a b) ∧
      (∀ t, Filter.Tendsto (fun n => treeCharacteristic trees n family t)
        Filter.atTop
        (nhds (((Real.exp (-(∑ a, ∑ b, t a * t b *
                 family.gaussianCovariance a b) / 2) : ℝ) : ℂ) * characteristic μ t))) ∧
      (∀ a b, Filter.Tendsto
        (fun n => covariance trees n (family.toll a) (family.toll b) /
          (family.normalization a n * family.normalization b n))
        Filter.atTop (nhds (family.gaussianCovariance a b + family.cascadeCovariance a b))) := by
  sorry

end YuleDaughterLimitsChallenge
