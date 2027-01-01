module

public import NNISPRGap.BlockLaw
public import NNISPRGap.Index

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem cuts_sum (x : Row) :
    (∑ B : Finset Row, if x ∈ B then cuts5 B else 0) = 1 := by
  sorry


end NNISPRGap
