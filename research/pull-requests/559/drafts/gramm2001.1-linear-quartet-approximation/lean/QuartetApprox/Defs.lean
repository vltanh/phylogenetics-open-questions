module
public import Mathlib
@[expose] public section
namespace QuartetApprox

inductive Tree (α : Type*) where
  | tip (x : α)
  | fork (left right : Tree α)
  deriving DecidableEq

/-- Prune a subtree to its colored leaves in a query of arity three. -/
inductive Fragment where
  | empty | one (x : Fin 3) | pair (x y : Fin 3) | resolved (out : Fin 3) | invalid
  deriving DecidableEq

def combine : Fragment → Fragment → Fragment
  | .empty, y => y
  | x, .empty => x
  | .one x, .one y => .pair (min x y) (max x y)
  | .one x, .pair _ _ => .resolved x
  | .pair _ _, .one x => .resolved x
  | _, _ => .invalid

def summarize {α} (f : α → Fragment) : Tree α → Fragment
  | .tip x => f x
  | .fork a b => combine (summarize f a) (summarize f b)

def substitute {α β} (g : α → Tree β) : Tree α → Tree β
  | .tip x => g x
  | .fork a b => .fork (substitute g a) (substitute g b)

def pieces {α} (f : α → Fragment) : Tree α → List Fragment
  | .tip x => if f x = .empty then [] else [f x]
  | .fork a b => pieces f a ++ pieces f b

def reduce (xs : List Fragment) := xs.foldr combine .empty

/-- Explicit rooted restrictions on four named leaves. Each row stores the
outgroup of the three-subset omitting 0,1,2,3 respectively. Rows are grouped
in fives by their induced unrooted split. -/
def outTable : List (List Nat) :=
  [[1,0,0,0],[1,0,1,1],[1,0,3,2],[2,2,3,2],[3,3,3,2],[1,3,1,1],[2,0,0,0],[2,2,0,2],[2,3,0,1],[3,3,3,1],[1,2,1,1],[2,2,1,2],[3,0,0,0],[3,2,1,0],[3,3,3,0]]

def omitted (t : Fin 15) (j : Fin 4) : Nat := (outTable[t.val]!).getD j.val 4

def split (t : Fin 15) : Nat := t.val / 5

end QuartetApprox
