module

public import NNISPRGap.Reconstruct
public import NNISPRGap.BasicEstimates

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem edit_five {D : Classes Observed Split} (hD : fiveClasses D)
    {x y : Row} (h : coreScore (shape y) < coreScore (shape x)) (q : Scale 5) :
    edit D q (report5 x) (report5 y) := by
  sorry


end NNISPRGap
