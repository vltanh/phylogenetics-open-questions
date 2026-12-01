import Init.Data.List.Pairwise
import Init.Data.List.FinRange

set_option autoImplicit false

namespace ExpectedSubtrees
section
noncomputable section
attribute [local instance] Classical.propDecidable

inductive BTree (α : Type) where
  | leaf (label : α)
  | fork (left right : BTree α)
  deriving Repr, DecidableEq

end
end
end ExpectedSubtrees

namespace ExpectedSubtrees.BTree
section
variable {α : Type}
noncomputable section
attribute [local instance] Classical.propDecidable

def Mem (a : α) : BTree α → Prop
  | .leaf b => a = b
  | .fork l r => l.Mem a ∨ r.Mem a

def Unique : BTree α → Prop
  | .leaf _ => True
  | .fork l r => l.Unique ∧ r.Unique ∧ ∀ a, l.Mem a → ¬ r.Mem a

def leafCount : BTree α → Nat
  | .leaf _ => 1
  | .fork l r => l.leafCount + r.leafCount

def Clade (a b c : α) : BTree α → Prop
  | .leaf v => a = v ∧ b = v ∧ c ≠ v
  | .fork l r =>
      ((l.Mem a ∨ r.Mem a) ∧ (l.Mem b ∨ r.Mem b) ∧
        ¬ (l.Mem c ∨ r.Mem c)) ∨ l.Clade a b c ∨ r.Clade a b c

def Trip (T : BTree α) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.Mem a ∧ T.Mem b ∧ T.Mem c ∧ T.Clade a b c

def Displays (T : BTree α) : BTree α → Prop
  | .leaf a => T.Mem a
  | .fork l r =>
      T.Displays l ∧ T.Displays r ∧
      (∀ a b c, l.Mem a → l.Mem b → r.Mem c → a ≠ b → T.Trip a b c) ∧
      (∀ a b c, r.Mem a → r.Mem b → l.Mem c → a ≠ b → T.Trip a b c)

end
end
end ExpectedSubtrees.BTree

namespace ExpectedSubtrees
section
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Label (n : Nat) := Option (Fin n × Fin 3)

def lab {n : Nat} (i : Fin n) (p : Fin 3) : Label n := some (i,p)

def trueTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.fork (.leaf (lab i 0)) (.leaf (lab i 1))) (.leaf (lab i 2))

def falseTree {n : Nat} (i : Fin n) : BTree (Label n) :=
  .fork (.leaf (lab i 0)) (.fork (.leaf (lab i 1)) (.leaf (lab i 2)))

def block {n : Nat} (bits : Fin n → Bool) (i : Fin n) : BTree (Label n) :=
  if bits i then trueTree i else falseTree i

def pairTree {n : Nat} (i j : Fin n) : BTree (Label n) :=
  .fork (trueTree i) (trueTree j)

def truth {n : Nat} (T : BTree (Label n)) (i : Fin n) : Prop :=
  T.Trip (lab i 0) (lab i 1) (lab i 2)

def Separated {n : Nat} (T : BTree (Label n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ p q r : Fin 3, p ≠ q →
    T.Trip (lab i p) (lab i q) (lab j r)

def assemble {n : Nat} (bits : Fin n → Bool) : List (Fin n) → BTree (Label n)
  | [] => .leaf none
  | i :: is => .fork (block bits i) (assemble bits is)

def canonical {n : Nat} (bits : Fin n → Bool) : BTree (Label n) :=
  assemble bits (List.finRange n)

end
end
end ExpectedSubtrees
