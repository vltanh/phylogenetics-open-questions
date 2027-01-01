module

public import NNISPRGap.Normalization
public import NNISPRGap.Incidence

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

/-- **Lemma 12** (`lem:drift`). Normalization and size conditions for the SPR cut probabilities on five leaves. -/
theorem concrete_blocks : blocks 5 cuts5 := by
  refine ⟨cuts_nonneg, ?_, ?_⟩
  · intro x
    refine Eq.trans ?_ (cuts_sum x)
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : x ∈ B <;> simp [h]
  intro B hB
  obtain ⟨hw,hc⟩ := cuts_positive hB
  exact ⟨le_trans (by norm_num) hw, hc.trans (by decide)⟩


end NNISPRGap
