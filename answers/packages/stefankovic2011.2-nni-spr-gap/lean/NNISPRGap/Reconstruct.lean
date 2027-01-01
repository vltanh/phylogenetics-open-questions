module

public import NNISPRGap.Census
public import NNISPRGap.Pulse
public import NNISPRGap.Distinct

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem exact_cuts (x y : Row) (i : Split) {u : Observed} (hu : group5 i u) (s : ℝ) :
    cutRealization (report5 x) (report5 y) s (fun _ => s) u (cut5 x i) (cut5 y i) := by
  sorry


end NNISPRGap
