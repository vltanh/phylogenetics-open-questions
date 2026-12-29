module

public import FoldingGap.FigDefs
public import FoldingGap.MultiDefs

@[expose] public section

namespace FoldingGap

variable {I S : Type}

def Feasible (m : Mode) (T : Gene I S) (x : Costs) :=
  ∃ (V : Type) (_ : Fintype V) (N : Graph V S), Admits m T N ∧ costs N = x

def Pareto (m : Mode) (T : Gene I S) (x : Costs) :=
  Feasible m T x ∧ ∀ y, Feasible m T y → y ≤ x → y = x

/-- The exact cost table for the source example, indexed by host requirements. -/
def Figure.row (m : Mode) (x : Costs) :=
  if m.display then
    x = ⟨2,2,4,12,13,2⟩ ∨ x = ⟨3,3,3,12,14,3⟩ ∨
      (m.parallel = true ∧ m.terminal = false ∧ x = ⟨7,7,2,15,21,7⟩)
  else
    x = ⟨1,1,3,10,10,1⟩ ∨
      (m.parallel = true ∧ m.terminal = false ∧ x = ⟨2,2,2,10,11,2⟩)

end FoldingGap
