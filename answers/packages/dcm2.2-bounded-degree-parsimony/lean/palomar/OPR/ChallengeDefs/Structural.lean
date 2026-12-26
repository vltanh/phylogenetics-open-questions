import OPR.ChallengeDefs.Defs

namespace OPR

namespace BTree

def bind (t : BTree α) (f : α → BTree β) : BTree β :=
  match t with
  | .leaf a => f a
  | .fork l r => .fork (bind l f) (bind r f)

inductive Same : BTree α → BTree α → Prop where
  | leaf (a : α) : Same (.leaf a) (.leaf a)
  | fork {l r l' r'} : Same l l' → Same r r' → Same (.fork l r) (.fork l' r')
  | swap {l r l' r'} : Same l r' → Same r l' → Same (.fork l r) (.fork l' r')

end BTree

inductive Port where
  | p | q | t
  deriving DecidableEq, Repr

def graft (shape : BTree Port) (p q t : BTree α) : BTree α :=
  shape.bind (fun x => match x with | .p => p | .q => q | .t => t)

def ValidShape (shape : BTree Port) : Prop :=
  shape.leaves.Perm [.p, .q, .t]

inductive Skeleton (α : Type) where
  | leaf : α → Skeleton α
  | fork : Skeleton α → Skeleton α → Skeleton α
  | triple : Skeleton α → Skeleton α → Skeleton α → Skeleton α
  deriving Repr

namespace Skeleton

inductive Refines : Skeleton α → BTree α → Prop where
  | leaf (a) : Refines (.leaf a) (.leaf a)
  | fork {l r l' r'} : Refines l l' → Refines r r' →
      Refines (.fork l r) (.fork l' r')
  | triple {p q t p' q' t'} (shape : BTree Port) :
      ValidShape shape → Refines p p' → Refines q q' → Refines t t' →
      Refines (.triple p q t) (graft shape p' q' t')
  | same {s t u} : Refines s t → BTree.Same t u → Refines s u

end Skeleton

def skeletonCherry (v : α) (side : Bool) : Skeleton (Taxon α) :=
  .fork (.leaf (.cherry v side false)) (.leaf (.cherry v side true))

def skeletonComb : List α → Skeleton (Taxon α)
  | [] => .leaf .right
  | v :: vs => .triple (skeletonCherry v false) (skeletonCherry v true) (skeletonComb vs)

def skeleton (vars : List α) : Skeleton (Taxon α) :=
  .fork (.leaf .left) (skeletonComb vars)

end OPR
