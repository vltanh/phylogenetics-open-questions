module
public import RelativeBlocks.Data

@[expose] public noncomputable section

open scoped BigOperators Topology
open Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocks

def fairSigns {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  iIndepFun Y μ ∧ ∀ i, AEStronglyMeasurable (Y i) μ ∧ (∀ᵐ w ∂μ, |Y i w| = 1) ∧
    (∫ w, Y i w ∂μ) = 0

def fairAtLength {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (P : ℕ → Ω → ℕ)
    (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ n, μ {w | P 1 w = n} ≠ 0 → fairSigns μ[|{w | P 1 w = n}] Y

end RelativeBlocks
