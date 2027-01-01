module

public import NNISPRGap.Components
public import NNISPRGap.Doses
public import NNISPRGap.CoreChange
public import NNISPRGap.HeatFive

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem five_geometry :
    ∃ G : Construction Row Branch Observed Split 5, explicitFive G := by
  sorry


end NNISPRGap
