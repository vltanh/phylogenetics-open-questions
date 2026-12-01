module

public import MetricProjection.GridBridge
public import MetricProjection.Witness
public import MetricProjection.HypermetricWitness

@[expose] public section

namespace MetricProjection

/-- The first exact optimum now quantifies directly over ordinary alignments. -/
theorem column_witness_optimal :
    (∀ A, Aligns witnessSequences A → 18 ≤ spCost unitScore A) ∧
    ∃ A, Aligns witnessSequences A ∧ spCost unitScore A = 18 := by
  have hL : ∀ i, (witnessSequences i).length ≤ 3 := by decide +kernel
  constructor
  · intro A hA
    obtain ⟨ms, hm, hc⟩ := (aligns_iff_grid witnessSequences hL A).mp hA
    have h := witness_lower hm
    rw [pathCost_eq_spCost, hc] at h
    exact h
  · refine ⟨columns witnessSequences (zeroState 5 3) witnessPath, ?_, ?_⟩
    · exact (aligns_iff_grid witnessSequences hL _).mpr
        ⟨witnessPath, witness_attaining.1, rfl⟩
    · simpa only [pathCost_eq_spCost] using witness_attaining.2

/-- The second exact optimum likewise quantifies over ordinary alignments. -/
theorem column_hypermetric_witness_optimal :
    (∀ A, Aligns HyperWitness.witnessSequences A → 14 ≤ spCost unitScore A) ∧
    ∃ A, Aligns HyperWitness.witnessSequences A ∧ spCost unitScore A = 14 := by
  have hL : ∀ i, (HyperWitness.witnessSequences i).length ≤ 2 := by decide +kernel
  constructor
  · intro A hA
    obtain ⟨ms, hm, hc⟩ := (aligns_iff_grid HyperWitness.witnessSequences hL A).mp hA
    have h := HyperWitness.witness_lower hm
    rw [pathCost_eq_spCost, hc] at h
    exact h
  · refine ⟨columns HyperWitness.witnessSequences (zeroState 5 2) HyperWitness.witnessPath,
      ?_, ?_⟩
    · exact (aligns_iff_grid HyperWitness.witnessSequences hL _).mpr
        ⟨HyperWitness.witnessPath, HyperWitness.witness_attaining.1, rfl⟩
    · simpa only [pathCost_eq_spCost] using HyperWitness.witness_attaining.2

end MetricProjection
