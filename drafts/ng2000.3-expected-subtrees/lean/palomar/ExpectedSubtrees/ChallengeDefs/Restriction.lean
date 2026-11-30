import ExpectedSubtrees.ChallengeDefs.Trees

set_option autoImplicit false

namespace ExpectedSubtrees.BTree
section
variable {α : Type}
noncomputable section
attribute [local instance] Classical.propDecidable

def pruneJoin : Option (BTree α) → Option (BTree α) → Option (BTree α)
  | none, r => r
  | l, none => l
  | some l, some r => some (.fork l r)

def prune (keep : α → Bool) : BTree α → Option (BTree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .fork l r => pruneJoin (prune keep l) (prune keep r)

def OptionMem (a : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Mem a

def OptionClade (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Clade a b c

def OptionTrip (a b c : α) : Option (BTree α) → Prop
  | none => False
  | some t => t.Trip a b c

inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

def keeps [DecidableEq α] : BTree α → α → Bool
  | .leaf b, a => decide (a = b)
  | .fork l r, a => keeps l a || keeps r a

def Restricts [DecidableEq α] (T S : BTree α) : Prop :=
  ∃ U, prune (keeps S) T = some U ∧ Same U S

end
end
end ExpectedSubtrees.BTree
