module

public import NNISPRGap.Specification
public import NNISPRGap.Pendant

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem five_sources : ∃ (D : Classes Observed Split) (S U : Component Branch D),
    fiveClasses D ∧ specified S 9 leftLabels leftLengths ∧
    specified U 7 rightLabels rightLengths := by
  sorry


end NNISPRGap
