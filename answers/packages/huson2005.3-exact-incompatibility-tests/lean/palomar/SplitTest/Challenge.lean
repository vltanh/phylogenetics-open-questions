module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace SplitTest

open MeasureTheory

-- Compatibility spelling of the original irreflexivity proposition.
abbrev Irreflexive {α : Sort*} (r : α → α → Prop) : Prop := ∀ a, ¬ r a a

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinates in a compatible support contain no conflicting pair. -/
def Compatible (E : ι → ι → Prop) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ E i j

/-- A maximal compatible support, expressed by its domination property. -/
def MaxCompatible (E : ι → ι → Prop) (S : Finset ι) : Prop :=
  Compatible E S ∧ ∀ j ∉ S, ∃ i ∈ S, E i j

/-- The nonnegative signal belongs to one compatible coordinate face. -/
def NullSignal (E : ι → ι → Prop) (θ : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ ∃ S : Finset ι, Compatible E S ∧ ∀ i ∉ S, θ i = 0

/-- The original incompatible-pair rejection rule at coordinate thresholds `t`. -/
def rejection (E : ι → ι → Prop) (Z : ι → Ω → ℝ) (t θ : ι → ℝ) : Set Ω :=
  {ω | ∃ i j, E i j ∧ t i < θ i + Z i ω ∧ t j < θ j + Z j ω}

/-- At least one zero-signal coordinate outside a proposed compatible support exceeds. -/
def outsideEvent (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι) : Set Ω :=
  {ω | ∃ i ∉ S, t i < Z i ω}

/-- Increasing signal on a compatible support; `m` is a natural-number amplitude. -/
def saturation (S : Finset ι) (m : ℕ) : ι → ℝ :=
  fun i => if i ∈ S then (m : ℝ) else 0

/-- A recursive triangulation of an integer interval. Boundaries are included in the encoding. -/
inductive Triangulation : ℕ → ℕ → Type
  | edge (i : ℕ) : Triangulation i (i + 1)
  | join {i k j : ℕ} (hik : i < k) (hkj : k < j)
      (left : Triangulation i k) (right : Triangulation k j) : Triangulation i j

/-- Product of assigned diagonal factors. Set original polygon boundary factors to one. -/
def Triangulation.product (q : ℕ → ℕ → ℝ) : {i j : ℕ} → Triangulation i j → ℝ
  | _, _, .edge _ => 1
  | i, j, .join _ _ L R => q i j * (L.product q * R.product q)

/-- Every Bellman entry bounds each possible last split. -/
def BellmanUpper (q D : ℕ → ℕ → ℝ) : Prop :=
  (∀ i, D i (i + 1) = 1) ∧
  ∀ i k j, i < k → k < j → q i j * (D i k * D k j) ≤ D i j

/-- Every nontrivial Bellman entry has a maximizing pivot. -/
def BellmanAttains (q D : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, i + 1 < j → ∃ k, i < k ∧ k < j ∧
    D i j = q i j * (D i k * D k j)

end SplitTest
-- END SHARED DEFINITIONS

namespace SplitTestChallenge

open SplitTest MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable (E : ι → ι → Prop)

theorem saturation_probability [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ) {S : Finset ι} (hS : MaxCompatible E S) :
    (⨆ m : ℕ, μ (rejection E Z t (saturation S m))) = μ (outsideEvent Z t S) := by
  sorry

theorem exact_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S}, μ (outsideEvent Z t S.val) := by
  sorry

theorem independent_outside_probability [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    μ (outsideEvent Z t S) =
      1 - ∏ i ∈ (Finset.univ \ S), μ {ω | Z i ω ≤ t i} := by
  sorry

theorem independent_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S},
        (1 - ∏ i ∈ (Finset.univ \ S.val), μ {ω | Z i ω ≤ t i}) := by
  sorry

theorem uniform_null_envelope_max [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) (hqone : q ≤ 1)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card ≤ k)
    (hatt : ∃ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  sorry

theorem uniform_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  sorry

theorem pair_power_lower_bound [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t θ : ι → ℝ)
    (hind : iIndepFun Z μ) (hirr : Irreflexive E) {i j : ι} (hij : E i j) :
    μ {ω | t i - θ i < Z i ω} * μ {ω | t j - θ j < Z j ω} ≤
      μ (rejection E Z t θ) := by
  sorry

theorem bellman_exact (q D : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hD : ∀ i j, 0 ≤ D i j)
    (hupper : BellmanUpper q D) (hattains : BellmanAttains q D)
    {i j : ℕ} (hij : i < j) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (D i j) := by
  sorry

end SplitTestChallenge
