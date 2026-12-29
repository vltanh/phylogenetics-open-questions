module

public import Std

@[expose] public section

namespace RootBlob.Coalescent

/-- A lineage carries its complete binary genealogy on the sampled labels. -/
inductive Tree (α : Type) where
  | leaf (label : α)
  | join (left right : Tree α)
  deriving DecidableEq, Repr

/-- Delete empty children and suppress a unary root after sample restriction. -/
def joinPruned {α : Type} : Option (Tree α) → Option (Tree α) → Option (Tree α)
  | none, right => right
  | left, none => left
  | some left, some right => some (.join left right)

/-- Restrict the complete genealogy to the labels selected by `keep`. -/
def prune {α : Type} (keep : α → Bool) : Tree α → Option (Tree α)
  | .leaf a => if keep a then some (.leaf a) else none
  | .join left right => joinPruned (prune keep left) (prune keep right)

/-- Every choice of one list position, together with the remaining positions.
Identical values retain their multiplicities. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (picks rest).map (fun q => (q.1, a :: q.2))

/-- Every unordered pair of distinct positions, with its remaining forest.
The first component precedes the second in the original list. -/
def pairPicks {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest =>
    (picks rest).map (fun q => (a, q.1, q.2)) ++
    (pairPicks rest).map (fun q => (q.1, q.2.1, a :: q.2.2))

def projectPick {α β : Type} (project : α → Option β) (q : α × List α) :
    Option (β × List β) :=
  (project q.1).map (fun a => (a, q.2.filterMap project))

/-- Retain a pair clock exactly when both ancestral lineages remain nonempty. -/
def projectPair {α β : Type} (project : α → Option β) (q : α × α × List α) :
    Option (β × β × List β) :=
  (project q.1).bind (fun a =>
    (project q.2.1).map (fun b => (a, b, q.2.2.filterMap project)))

def forestPrune {α : Type} (keep : α → Bool) (forest : List (Tree α)) :
    List (Tree α) := forest.filterMap (prune keep)

/-- One actual Kingman pair-coalescence event. -/
def mergePair {α : Type} (q : Tree α × Tree α × List (Tree α)) : List (Tree α) :=
  .join q.1 q.2.1 :: q.2.2

/-- Each unordered active pair has rate one. Integer test functions already
determine the finite transition-rate coefficients; real test functions are also allowed. -/
def generator {α R : Type} [Add R] [Sub R] [Zero R]
    (test : List (Tree α) → R) (forest : List (Tree α)) : R :=
  ((pairPicks forest).map (fun q => test (mergePair q) - test forest)).sum

end RootBlob.Coalescent
