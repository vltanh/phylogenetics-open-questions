module

public import NNISPRGap.Table
public import NNISPRGap.Construction

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def leafTerm (i : Leaf) (B : Finset Row) : ℝ :=
  if ∃ y, B = deleteBlock i y then 1/7 else 0

def cherryTerm (c : Cherry) (B : Finset Row) : ℝ :=
  if B.Nonempty ∧ B = pairBlock c then 1/14 else 0

def alone (B : Finset Row) : ℝ := if B.card = 1 then 1/7 else 0

def cuts5 (B : Finset Row) : ℝ :=
  (∑ i : Leaf, leafTerm i B) + (∑ c : Cherry, cherryTerm c B) + alone B


end NNISPRGap
