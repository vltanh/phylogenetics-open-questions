module

public import NNISPRGap.BlockLaw
public import NNISPRGap.Sizes
public import NNISPRGap.Index

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

theorem cuts_nonneg (B : Finset Row) : 0 ≤ cuts5 B := by
  sorry

theorem cuts_positive {B : Finset Row} (h : 0 < cuts5 B) :
    1/14 ≤ cuts5 B ∧ B.card ≤ 5 := by
  sorry

theorem cuts_share (T V : Core) (hT : validCore T) (hV : validCore V)
    (h : leafSPR T V) : share cuts5 (indexTree T) (indexTree V) := by
  sorry


end NNISPRGap
