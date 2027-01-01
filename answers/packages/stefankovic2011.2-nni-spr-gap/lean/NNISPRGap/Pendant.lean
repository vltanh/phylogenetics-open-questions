module

public import NNISPRGap.Pulse
public import NNISPRGap.Distinct
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem pendant_realization (x : Row) : reachable 5 (report5 x) := by
  sorry

theorem regular_five {D : Classes Observed Split} (ho : D.o = 0) (x : Row) :
    regular 5 D (report5 x) := by
  sorry


end NNISPRGap
