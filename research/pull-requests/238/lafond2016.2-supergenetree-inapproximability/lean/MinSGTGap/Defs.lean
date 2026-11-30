import Mathlib

namespace MinSGTGap

inductive Tree (A : Type*)
  | leaf : A → Tree A
  | fork : Tree A → Tree A → Tree A
  deriving DecidableEq

variable {A V : Type*} [DecidableEq A]

def leaves : Tree A → Finset A
  | .leaf a => {a}
  | .fork l r => leaves l ∪ leaves r

def Valid : Tree A → Prop
  | .leaf _ => True
  | .fork l r => Valid l ∧ Valid r ∧ Disjoint (leaves l) (leaves r)

def Subtree (u : Tree A) : Tree A → Prop
  | .leaf a => u = .leaf a
  | .fork l r => u = .fork l r ∨ Subtree u l ∨ Subtree u r

/-- A rooted triple is displayed exactly when a clade contains its ingroup
and excludes its outgroup. Leaf uniqueness is recorded separately in Valid. -/
def Displays (t : Tree A) (a b c : A) : Prop :=
  ∃ u, Subtree u t ∧ a ∈ leaves u ∧ b ∈ leaves u ∧ c ∉ leaves u

def internalCount : Tree A → ℕ
  | .leaf _ => 0
  | .fork l r => internalCount l + internalCount r + 1

def mapLeaves {B : Type*} (f : A → B) : Tree A → Tree B
  | .leaf a => .leaf (f a)
  | .fork l r => .fork (mapLeaves f l) (mapLeaves f r)

abbrev Path := List Bool

/-- Longest common prefix: species ancestry is prefix inclusion. -/
def lcp : Path → Path → Path
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => if a = b then a :: lcp as bs else []

def lca (address : A → Path) : Tree A → Path
  | .leaf a => address a
  | .fork l r => lcp (lca address l) (lca address r)

/-- Insert K new ancestral species vertices just below the species root.
New dummy leaves are attached on their other child edges. The old branch
continues along false edges; the original root remains the empty address. -/
def stretch (K : ℕ) : Path → Path
  | [] => []
  | b :: p => b :: (List.replicate K false ++ p)

def localCost (p q : Path) : ℤ :=
  (p.length : ℤ) + q.length - 2 * (lcp p q).length +
    if lcp p q = p ∨ lcp p q = q then 1 else -2

/-- The literal unit duplication-plus-loss LCA cost. At a duplication the
edge distances are losses and one duplication is added. At a speciation
one lineage continues in each child species, so two are subtracted. -/
def dlCost (address : A → Path) : Tree A → ℤ
  | .leaf _ => 0
  | .fork l r => dlCost address l + dlCost address r +
      localCost (lca address l) (lca address r)

/-- Maximal clades whose species LCA is strictly below the species root. -/
def frontier (address : A → Path) : Tree A → List (Tree A)
  | .leaf a => [.leaf a]
  | .fork l r => if lca address (.fork l r) = [] then
      frontier address l ++ frontier address r else [.fork l r]

def sideFrontier (address : A → Path) (b : Bool) (t : Tree A) : List (Tree A) :=
  (frontier address t).filter (fun u => (lca address u).head? == some b)

def rootIndicator (p : Path) : ℤ := if p = [] then 0 else 1

def crossingCoefficient (address : A → Path) : Tree A → ℤ
  | .leaf _ => 0
  | .fork l r => crossingCoefficient address l + crossingCoefficient address r +
      rootIndicator (lca address l) + rootIndicator (lca address r) -
      2 * rootIndicator (lca address (.fork l r))

/-- The original four-triplet graph gadget, written over ordered graph edges.
Symmetry of a simple graph supplies both ingroup orientations. -/
def GraphConsistent [DecidableEq V] (H : SimpleGraph V) (t : Tree (V × Bool)) : Prop :=
  ∀ v w, H.Adj v w → ∀ b, Displays t (v,false) (v,true) (w,b)

def ProperColoring (H : SimpleGraph V) {C : Type*} (color : V → C) : Prop :=
  ∀ v w, H.Adj v w → color v ≠ color w

def Colorable (H : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ color : V → Fin k, ProperColoring H color

def Anchors (t : Tree A) (old dummy : Finset A) (a₀ z₀ : A) : Prop :=
  (∀ a ∈ old, a ≠ a₀ → Displays t a₀ a z₀) ∧
  (∀ z ∈ dummy, z ≠ z₀ → Displays t z₀ z a₀)

def RootSplit (t : Tree A) (old dummy : Finset A) : Prop :=
  ∃ l r, t = .fork l r ∧
    ((leaves l = old ∧ leaves r = dummy) ∨ (leaves l = dummy ∧ leaves r = old))

/-- A dummy caterpillar with n+1 leaves, at relative species addresses.
The absent old-species continuation lies below the all-false path. -/
def dummyChain : ℕ → Tree Path
  | 0 => .leaf [true]
  | n+1 => .fork (mapLeaves (fun p => false :: p) (dummyChain n)) (.leaf [true])

def dummyTree (n : ℕ) : Tree Path :=
  .fork (mapLeaves (fun p => false :: p) (dummyChain n))
        (mapLeaves (fun p => true :: p) (dummyChain n))

def fullAddress (K : ℕ) (address : A → Path) : Sum A Path → Path
  | .inl a => stretch K (address a)
  | .inr p => p

def completedTree (n : ℕ) (t : Tree A) : Tree (Sum A Path) :=
  .fork (mapLeaves Sum.inl t) (mapLeaves Sum.inr (dummyTree n))

def bindTrees {C : Type*} (skeleton : Tree C) (pieces : C → Tree A) : Tree A :=
  match skeleton with
  | .leaf c => pieces c
  | .fork l r => .fork (bindTrees l pieces) (bindTrees r pieces)

def colorPiece {C : Type*} (halves : C → Bool → Tree V) (c : C) : Tree (V × Bool) :=
  .fork (mapLeaves (fun v => (v,false)) (halves c false))
        (mapLeaves (fun v => (v,true)) (halves c true))

def colorWitness {C : Type*} (skeleton : Tree C) (halves : C → Bool → Tree V) : Tree (V × Bool) :=
  bindTrees skeleton (colorPiece halves)

inductive SameTree {A : Type*} : Tree A → Tree A → Prop
  | leaf (a : A) : SameTree (.leaf a) (.leaf a)
  | fork {l l' r r' : Tree A} : SameTree l l' → SameTree r r' → SameTree (.fork l r) (.fork l' r')
  | swap {l l' r r' : Tree A} : SameTree l l' → SameTree r r' → SameTree (.fork l r) (.fork r' l')

def prune {B : Type*} (keep : A → Option B) : Tree A → Option (Tree B)
  | .leaf a => (keep a).map Tree.leaf
  | .fork l r => match prune keep l, prune keep r with
      | none,t => t
      | t,none => t
      | some l',some r' => some (.fork l' r')

def rightProjection {B : Type*} : Sum A B → Option B
  | .inl _ => none
  | .inr b => some b

def DisplaysDummy (t : Tree (Sum A Path)) (d : Tree Path) : Prop :=
  ∃ u, prune rightProjection t = some u ∧ SameTree u d

def dummyAnchor : Path := [false,true]

def FullFeasible [DecidableEq V] [Fintype V] (H : SimpleGraph V) (n : ℕ)
    (v₀ : V) (u : Tree (Sum (V × Bool) Path)) : Prop :=
  Valid u ∧
  leaves u = (Finset.univ : Finset (V × Bool)).image Sum.inl ∪
    (leaves (dummyTree n)).image Sum.inr ∧
  Anchors u ((Finset.univ : Finset (V × Bool)).image Sum.inl)
    ((leaves (dummyTree n)).image Sum.inr) (Sum.inl (v₀,false)) (Sum.inr dummyAnchor) ∧
  DisplaysDummy u (dummyTree n) ∧
  (∀ v w, H.Adj v w → ∀ b, Displays u (Sum.inl (v,false)) (Sum.inl (v,true)) (Sum.inl (w,b)))

def baseBound (m h : ℕ) : ℕ := (2*m-1)*(2*h+1)

end MinSGTGap
