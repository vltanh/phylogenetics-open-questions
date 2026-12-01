module

public import Mathlib.Data.List.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace UnrootedMDC

/-- A literal finite rooted binary tree; no bound on the number of leaves. -/
inductive Tree (α : Type) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
deriving DecidableEq, Repr

namespace Tree

variable {α : Type}

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork a b => a.leaves ++ b.leaves

/-- Does a subtree contain at least one marked leaf? -/
def hits (p : α → Bool) : Tree α → Bool
  | .leaf x => p x
  | .fork a b => hits p a || hits p b

def markedCount (p : α → Bool) : Tree α → Nat
  | .leaf x => if p x then 1 else 0
  | .fork a b => markedCount p a + markedCount p b

/-- Number of maximal all-unmarked rooted clades. This is the lineage count
in the species branch whose taxon set is the unmarked leaf set. -/
def cover (p : α → Bool) : Tree α → Nat
  | .leaf x => if p x then 0 else 1
  | .fork a b => if hits p a || hits p b then cover p a + cover p b else 1

/-- Edges in the union of root-to-marked-leaf paths; the root is retained. -/
def span (p : α → Bool) : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => (if hits p a then span p a + 1 else 0) +
      (if hits p b then span p b + 1 else 0)

/-- Edges in the minimal subtree spanning marked leaves, in the given rooted
tree. Vertices of degree two are retained. -/
def hull (p : α → Bool) : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => if hits p a then
      if hits p b then span p a + span p b + 2 else hull p a
    else hull p b

/-- Number of unmarked pendant components around a nonempty marked hull,
when there is one additional all-unmarked component above the input root. -/
def rim (p : α → Bool) : Tree α → Nat
  | .leaf x => if p x then 1 else 0
  | .fork a b => if hits p a then
      if hits p b then cover p a + cover p b + 1 else rim p a
    else rim p b

/-- The marked leaves have their least common ancestor at this root. -/
def top (p : α → Bool) : Tree α → Bool
  | .leaf x => p x
  | .fork a b => hits p a && hits p b

/-- The marked LCA is the artificial root or one of its two children. -/
def good (p : α → Bool) (a b : Tree α) : Bool :=
  (hits p a && hits p b) || top p a || top p b

/-- Unrooted lineage minimum, initially computed at the edge between a and b. -/
def frontier (p : α → Bool) (a b : Tree α) : Nat :=
  if hits p a then
    if hits p b then cover p a + cover p b else rim p a
  else if hits p b then rim p b else 0

/-- The marked Steiner hull in the unrooted tree obtained by suppressing the
artificial degree-two root between a and b. -/
def edgeHull (p : α → Bool) (a b : Tree α) : Nat :=
  if hits p a then
    if hits p b then span p a + span p b + 1 else hull p a
  else hull p b

/-- All root placements in t, with c the component outside the current edge.
The recursion literally rotates the root across each internal vertex. -/
def rootsFrom : Tree α → Tree α → List (Tree α)
  | .leaf x, c => [.fork (.leaf x) c]
  | .fork a b, c => .fork (.fork a b) c ::
      (rootsFrom a (.fork b c) ++ rootsFrom b (.fork a c))

/-- Every edge-rooting of the same unrooted tree, with harmless duplicate
representations of the initial edge and child order. -/
def rootings (a b : Tree α) : List (Tree α) := rootsFrom a b ++ rootsFrom b a

def rootFrontier (p : α → Bool) : Tree α → Nat
  | .leaf _ => 0
  | .fork a b => frontier p a b

def rootGood (p : α → Bool) : Tree α → Bool
  | .leaf _ => false
  | .fork a b => good p a b

def compl (p : α → Bool) (x : α) : Bool := !(p x)

/-- Pointwise containment of marked leaf sets. -/
def ColorLE (p q : α → Bool) : Prop := ∀ x, p x = true → q x = true

/-- Literal rooted subtrees, including the whole tree. -/
def clades : Tree α → List (Tree α)
  | .leaf x => [.leaf x]
  | .fork a b => .fork a b :: (clades a ++ clades b)

def properClades : Tree α → List (Tree α)
  | .leaf _ => []
  | .fork a b => clades a ++ clades b

def cladeColor [DecidableEq α] (s : Tree α) (x : α) : Bool := decide (x ∉ s.leaves)

def speciesColors [DecidableEq α] (s : Tree α) : List (α → Bool) :=
  s.properClades.map cladeColor

/-- Extra lineages, summed over actual proper species clades. -/
def extraScore [DecidableEq α] (g s : Tree α) : Nat :=
  ((speciesColors s).map (fun q => cover q g - 1)).sum

/-- The candidate all-side score, before choosing a gene root. -/
def edgeScore [DecidableEq α] (a b s : Tree α) : Nat :=
  ((speciesColors s).map (fun q => frontier q a b - 1)).sum

/-- Directly evaluable all-side hull formula; natural subtraction is exact
on represented proper species clades. -/
def hullScore [DecidableEq α] (a b s : Tree α) : Nat :=
  ((speciesColors s).map (fun q => edgeHull q a b + 2 -
    2 * (markedCount q a + markedCount q b))).sum

def chooseMin (f : Tree α → Nat) (fallback : Tree α) : List (Tree α) → Tree α
  | [] => fallback
  | t :: ts => let best := chooseMin f fallback ts
      if f t ≤ f best then t else best

def bestSpeciesRoot [DecidableEq α] (a b s t : Tree α) : Tree α :=
  chooseMin (hullScore a b) (.fork s t) (rootings s t)

def SplitDominated (p : α → Bool) (qs : List (α → Bool)) : Prop :=
  ∀ q ∈ qs, ColorLE p q ∨ ColorLE (compl p) q

def GoodColors (qs : List (α → Bool)) (g : Tree α) : Prop :=
  ∀ q ∈ qs, rootGood q g = true

def SameTaxa (g s : Tree α) : Prop := ∀ x, x ∈ g.leaves ↔ x ∈ s.leaves

def WellFormed (s : Tree α) : Prop := s.leaves.Nodup

end Tree
end UnrootedMDC
