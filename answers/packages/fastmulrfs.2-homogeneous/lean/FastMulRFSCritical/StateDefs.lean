module
public import FastMulRFSCritical.Trees

@[expose] public noncomputable section

namespace FastMulRFSCritical

/-- The true side is A and the false side is B. For mixed subtrees the flags
record whether all copies on each side form a clade, in the order A, B. -/
inductive SplitState where
  | empty
  | failure
  | pure (side : Bool)
  | mixed (a b : Bool)
  deriving DecidableEq, Fintype

namespace SplitState

def merge : SplitState → SplitState → SplitState
  | .empty, t => t
  | s, .empty => s
  | .failure, _ | _, .failure => .failure
  | .pure d, .pure e => if d = e then .pure d else .mixed true true
  | .pure d, .mixed a b | .mixed a b, .pure d =>
      if d then .mixed false b else .mixed a false
  | .mixed _ _, .mixed _ _ => .mixed false false

def hasClade : SplitState → Bool → Bool
  | .pure d, e => d == e
  | .mixed a b, d => if d then a else b
  | _, _ => false

def accepts : SplitState → Bool
  | .mixed a b => a || b
  | _ => false

end SplitState

def prunedFork {α : Type*} : Option (GeneTree α) → Option (GeneTree α) → Option (GeneTree α)
  | none, t => t
  | s, none => s
  | some l, some r => some (.fork l r)

def tipState {α : Type*} [DecidableEq α] (A B J : Finset α) (a : α) : SplitState :=
  if a ∈ (A ∪ B) \ J then .pure (decide (a ∈ A)) else .failure

def GeneTree.foldSplit {α : Type*} [DecidableEq α] (A B J : Finset α) :
    GeneTree α → SplitState
  | .leaf a => tipState A B J a
  | .fork l r => (l.foldSplit A B J).merge (r.foldSplit A B J)

def splitState {α : Type*} [DecidableEq α] (A B J : Finset α) :
    Option (GeneTree α) → SplitState
  | none => .empty
  | some t => t.foldSplit A B J

end FastMulRFSCritical
