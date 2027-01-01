module

public import NNISPRGap.Site

@[expose] public noncomputable section

namespace NNISPRGap

open MeasureTheory

abbrev Row := Fin 15
abbrev Branch := Fin 7
abbrev Split := Fin 9
abbrev Tip := Fin 4
abbrev Column := Tip → Bool
abbrev Observed := Tip → Letter

def leftPair : Row → Leaf × Leaf :=
  ![(0, 1), (0, 1), (0, 1), (0, 2), (0, 2),
    (0, 2), (0, 3), (0, 3), (0, 3), (0, 4),
    (0, 4), (0, 4), (1, 2), (1, 3), (1, 4)]

def rightPair : Row → Leaf × Leaf :=
  ![(2, 3), (2, 4), (3, 4), (1, 3), (1, 4),
    (3, 4), (1, 2), (1, 4), (2, 4), (1, 2),
    (1, 3), (2, 3), (3, 4), (2, 4), (2, 3)]

def shape (x : Row) : Core :=
  {{(leftPair x).1, (leftPair x).2}, {(rightPair x).1, (rightPair x).2}}

def indexTree (T : Core) : Row :=
  if h : ∃ x : Row, shape x = T then h.choose else 0

def boundary5 : Finset Row :=
  Finset.univ.filter fun x => shape x ≠ trap ∧ (trap ∩ shape x).Nonempty

def deleteBlock (i : Leaf) (x : Row) : Finset Row :=
  Finset.univ.filter fun y => quartetSplit (shape y) i = quartetSplit (shape x) i

def pairBlock (c : Cherry) : Finset Row :=
  Finset.univ.filter fun y => c ∈ shape y


end NNISPRGap
