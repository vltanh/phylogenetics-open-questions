module
public import RelativeBlocks.LimitDefs

@[expose] public noncomputable section

open scoped BigOperators Topology
open RelativeBlocks Finset MeasureTheory ProbabilityTheory Filter

namespace RelativeBlocksProof

lemma eventually_highProb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ × Ω → Prop} :
    (∀ᶠ x in highProb μ, p x) ↔ Tendsto (fun k : ℕ => μ.real {w | ¬ p (k,w)}) atTop (𝓝 0) :=
  Iff.rfl

lemma highProb_fst {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Tendsto Prod.fst (highProb μ) atTop := by
  refine tendsto_atTop.2 fun b => eventually_highProb.mpr ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop b] with k hk
  simp [hk]

lemma inMeasure_highProb {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [PseudoMetricSpace E] {f : ℕ → Ω → E} {a : E} :
    TendstoInMeasure μ f atTop (fun _ => a) ↔
      Tendsto (fun p : ℕ × Ω => f p.1 p.2) (highProb μ) (𝓝 a) := by
  rw [tendstoInMeasure_iff_measureReal_dist, Metric.tendsto_nhds]
  simp only [eventually_highProb,not_lt]

end RelativeBlocksProof
