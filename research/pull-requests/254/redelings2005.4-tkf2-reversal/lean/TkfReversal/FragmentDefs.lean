import TkfReversal.Defs

noncomputable section
open scoped BigOperators Classical

namespace TkfReversal

def consecutiveEdges : State → List State → List (State × State)
  | _, [] => []
  | s, t :: ts => (s, t) :: consecutiveEdges t ts

def finalState : State → List State → State
  | s, [] => s
  | _, t :: ts => finalState t ts

/-- `true` is a fragment boundary. An uncut change of state is impossible. -/
def boundaryWeight (K : Kernel) (r : ℝ) (edge : State × State) (cut : Bool) : ℝ :=
  if cut then (1 - r) * K.step edge.1 edge.2
  else if edge.1 = edge.2 then r else 0

/-- A literal finite sum over all binary boundary masks, including zero-weight invalid masks. -/
def nonemptyFragmentMarginal (K : Kernel) (r : ℝ) (s : State) (w : List State) : ℝ :=
  ∑ cut : Fin (consecutiveEdges s w).length → Bool,
    K.start s *
      (∏ i, boundaryWeight K r ((consecutiveEdges s w).get i) (cut i)) *
        ((1 - r) * K.finish (finalState s w))

def fragmentMarginal (K : Kernel) (r : ℝ) : List State → ℝ
  | [] => K.empty
  | s :: w => nonemptyFragmentMarginal K r s w

end TkfReversal
