module

public import ConfidenceNetworks.Balance
public import ConfidenceNetworks.Distance
public import ConfidenceNetworks.Groups
public import ConfidenceNetworks.SitePower

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section

namespace ConfidenceNetworks

variable {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}

theorem transformed_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → Readings n p) (θ : Fin p → ℝ) («Σ» : Covariance p) (w : Fin n → ℝ)
    (size : 2 ≤ n) (law : PrecisionGaussian μ W θ «Σ» w) :
    iIndepFun (fun i ω => gaussianRows (W ω) θ w i) μ ∧
    (∀ i d, (μ.map fun ω => gaussianRows (W ω) θ w i) =
      (μ.map fun ω => gaussianRows (W ω) θ w d)) ∧
    ∀ i j, (μ.map fun ω => gaussianRows (W ω) θ w i j / Real.sqrt («Σ» j j)) =
      gaussianReal 0 1 := by
  have h := weighted_gaussian_contrasts μ W θ «Σ» w size law
  exact ⟨rows_independent h, rows_identical h, scalar_normal h⟩

end ConfidenceNetworks
