module

public import NNISPRGap.Specification

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem five_weights {D : Classes Observed Split} {S U : Component Branch D}
    (hD : fiveClasses D) (hs : specified S 9 leftLabels leftLengths)
    (hu : specified U 7 rightLabels rightLengths) (i : Split) :
    D.w i = (intensity S i + intensity U i)/2 := by
  sorry


end NNISPRGap
