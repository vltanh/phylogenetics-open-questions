module
public import PairedMetricRooting.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

open MeasureTheory ProbabilityTheory

theorem pair_risk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Set Ω) (ha : MeasurableSet A)
    (x y z : Ω → ℝ) (t s slack : ℝ)
    (mass : μ.real A = mscTrue t ^ 2)
    (zero : ∀ ω ∈ A, x ω = y ω)
    (small : μ.real {ω | ω ∈ A ∧ |z ω - y ω| ≤ slack} ≤ μ.real A * s) :
    μ.real {ω | ¬ (ω ∈ A ∧ x ω = y ω ∧ slack < |z ω - y ω| ∧ slack < |z ω - x ω|)} ≤
      1 - mscTrue t ^ 2 * (1-s) := by
  refine (measureReal_mono (μ := μ) (s₂ := Aᶜ ∪ {ω | ω ∈ A ∧ |z ω - y ω| ≤ slack}) ?_).trans ?_
  · intro ω h
    by_cases hω : ω ∈ A
    · refine Or.inr ⟨hω, le_of_not_gt fun bad => ?_⟩
      exact h ⟨hω, zero ω hω, bad, by rwa [zero ω hω]⟩
    · exact Or.inl hω
  · apply (measureReal_union_le _ _).trans
    rw [probReal_compl_eq_one_sub ha, ← mass]
    linarith only [small]

end PairedMetricRooting
