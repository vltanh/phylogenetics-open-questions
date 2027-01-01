module

public import NNISPRGap.Columns
public import NNISPRGap.Edits

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

def cut5 (x : Row) (i : Split) : ℕ :=
  if ∃ e, columns x e = signal i then 1 else 2

def cherryTips : Split → Branch × Branch :=
  ![(0,0), (0,0), (0,0), (0,0), (0,0), (1,2), (0,4), (1,4), (0,3)]


def fiveClasses (D : Classes Observed Split) : Prop :=
  D.o = 0 ∧ D.A = group5 ∧ ∀ i, D.w i = (halfUnits i : ℝ)/2


end NNISPRGap
