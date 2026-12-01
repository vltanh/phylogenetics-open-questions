import SBiX.Sequences

namespace SBiXChallenge
open SBiX

theorem strict_metric_without_potential {β : Type*} [Preorder β] :
    ∃ d, StrictMetric d ∧ ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential d 5 F := by
  exact SBiX.strict_metric_without_potential

theorem no_potential_scaled {β : Type*} [Preorder β] (c : ℚ) (hc : 0 < c) :
    StrictMetric (scaled witness c) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (scaled witness c) 5 F := by
  exact SBiX.no_potential_scaled c hc

theorem hamming_counterexample {β : Type*} [Preorder β] :
    (∀ i, (sequences i).length = 26) ∧ StrictMetric sequenceDistance ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential sequenceDistance 5 F := by
  exact SBiX.hamming_counterexample

theorem padded_hamming_counterexample {β : Type*} [Preorder β] (m : ℕ) :
    (∀ i, (padded m i).length = 26 + m) ∧ StrictMetric (paddedDistance m) ∧
      ¬ ∃ F : ETree (Fin 6) → β, DecreasingPotential (paddedDistance m) 5 F := by
  exact SBiX.padded_hamming_counterexample m

end SBiXChallenge
