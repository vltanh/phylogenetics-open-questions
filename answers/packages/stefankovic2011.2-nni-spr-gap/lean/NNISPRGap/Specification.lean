module

public import NNISPRGap.FiveCuts
public import NNISPRGap.BlockLaw

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

open scoped Classical

def leftLabels : Branch → Split := ![0,1,2,3,4,6,5]
def rightLabels : Branch → Split := ![0,1,2,3,4,8,7]

def leftLengths : Branch → ℝ := ![1,1,1,1,1,2,1]
def rightLengths : Branch → ℝ := ![1,1,1,1,1,1,3]

def specified {D : Classes Observed Split} (S : Component Branch D)
    (x : Row) (labels : Branch → Split) (lengths : Branch → ℝ) : Prop :=
  S.f = report5 x ∧ S.label = labels ∧ S.coeff = lengths

def explicitFive (G : Construction Row Branch Observed Split 5) : Prop :=
  fiveClasses G.D ∧ G.F = report5 ∧ G.lift = indexTree ∧
    specified G.S 9 leftLabels leftLengths ∧ specified G.U 7 rightLabels rightLengths ∧
    G.k = cuts5 ∧ G.boundary = boundary5


end NNISPRGap
