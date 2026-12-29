module

public import FoldingGap.FigDefs
public import FoldingGap.RegionDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

variable {V S : Type}

def ProperSide (N : Graph V S) (z : V) (F : V → Prop) :=
  Side N z F ∧ ∃ a b c, Three a b c ∧ Locked N a b ∧
    F (N.leaf a) ∧ F (N.leaf b) ∧ ¬ F (N.leaf c)

def anchored (N : Graph V S) : Option S → V
  | none => N.top
  | some a => sire N a

namespace Figure

def trial (a b c : Tax) := input.informative a b c ∧
  (∃ d, requests a b d ∨ requests d a b)

def samples : Fin 12 → Tax × Tax × Tax :=
  ![(0,1,2),(1,2,0),(0,1,3),(1,3,0),(1,2,3),(2,3,1),
    (1,3,4),(3,4,1),(2,3,4),(3,4,2),(0,1,4),(3,4,0)]

end Figure

end FoldingGap
