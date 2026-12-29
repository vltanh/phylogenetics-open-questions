module

public import FoldingGap.OutputDefs

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

/-- Open every terminal socket at its incoming arcs, using child-list order. -/
def reads {V S : Type} (N : Graph V S) : Tree S → V → Prop
  | .leaf a, v => v = socket N a
  | .node l r, v => ∃ x y, N.children v = [x,y] ∧ reads N l x ∧ reads N r y

def disjointCopies {S : Type} : Tree S → Prop
  | .leaf _ => True
  | .node l r => (∀ a, a ∈ leaves l → a ∉ leaves r) ∧ disjointCopies l ∧ disjointCopies r

end FoldingGap
