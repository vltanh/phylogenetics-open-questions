module

public import SplitTest.Main
public import SplitTest.Triangulation

@[expose] public section

namespace SplitTestChallenge

open SplitTest MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
variable (E : ι → ι → Prop)

theorem saturation_probability [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ) {S : Finset ι} (hS : MaxCompatible E S) :
    (⨆ m : ℕ, μ (rejection E Z t (saturation S m))) = μ (outsideEvent Z t S) := by
  exact SplitTest.saturation_probability E μ Z t hS

theorem exact_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S}, μ (outsideEvent Z t S.val) := by
  exact SplitTest.exact_null_envelope E μ Z t hsymm hirr

theorem independent_outside_probability [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ) (S : Finset ι)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    μ (outsideEvent Z t S) =
      1 - ∏ i ∈ (Finset.univ \ S), μ {ω | Z i ω ≤ t i} := by
  exact SplitTest.independent_outside_probability μ Z t S hZ hind

theorem independent_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) =
      ⨆ S : {S : Finset ι // MaxCompatible E S},
        (1 - ∏ i ∈ (Finset.univ \ S.val), μ {ω | Z i ω ≤ t i}) := by
  exact SplitTest.independent_null_envelope E μ Z t hsymm hirr hZ hind

theorem uniform_null_envelope_max [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q) (hqone : q ≤ 1)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card ≤ k)
    (hatt : ∃ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  exact SplitTest.uniform_null_envelope_max E μ Z t hsymm hirr hZ hind q k hq hqone hcard hatt

theorem uniform_null_envelope [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t : ι → ℝ)
    (hsymm : Symmetric E) (hirr : Irreflexive E)
    (hZ : ∀ i, Measurable (Z i)) (hind : iIndepFun Z μ)
    (q : ℝ≥0∞) (k : ℕ) (hq : ∀ i, μ {ω | Z i ω ≤ t i} = q)
    (hcard : ∀ S : {S : Finset ι // MaxCompatible E S}, (Finset.univ \ S.val).card = k) :
    (⨆ θ : {θ : ι → ℝ // NullSignal E θ}, μ (rejection E Z t θ.val)) = 1 - q ^ k := by
  exact SplitTest.uniform_null_envelope E μ Z t hsymm hirr hZ hind q k hq hcard

theorem pair_power_lower_bound [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ι → Ω → ℝ) (t θ : ι → ℝ)
    (hind : iIndepFun Z μ) (hirr : Irreflexive E) {i j : ι} (hij : E i j) :
    μ {ω | t i - θ i < Z i ω} * μ {ω | t j - θ j < Z j ω} ≤
      μ (rejection E Z t θ) := by
  exact SplitTest.pair_power_lower_bound E μ Z t θ hind hirr hij

theorem bellman_exact (q D : ℕ → ℕ → ℝ)
    (hq : ∀ i j, 0 ≤ q i j) (hD : ∀ i j, 0 ≤ D i j)
    (hupper : BellmanUpper q D) (hattains : BellmanAttains q D)
    {i j : ℕ} (hij : i < j) :
    IsGreatest {w : ℝ | ∃ T : Triangulation i j, T.product q = w} (D i j) := by
  exact SplitTest.bellman_exact q D hq hD hupper hattains hij

end SplitTestChallenge
