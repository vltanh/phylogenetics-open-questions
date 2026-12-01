module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace PLRDiameter

abbrev Path := List Bool

inductive Event where
  | duplication
  | speciation
  deriving DecidableEq

inductive Label where
  | duplication
  | speciation
  | extant
  deriving DecidableEq

/-- A general rooted gene tree. Admissibility excludes unary and empty nodes;
only speciation nodes are required to be binary. -/
inductive GeneTree (G : Type) where
  | leaf (gene : G)
  | node (map : Path) (event : Event) (children : List (GeneTree G))

namespace GeneTree

variable {G : Type}

def leaves : GeneTree G → List G
  | .leaf g => [g]
  | .node _ _ children => children.flatMap leaves

def internals : GeneTree G → List (GeneTree G)
  | .leaf _ => []
  | .node p e children => .node p e children :: children.flatMap internals

def nodes : GeneTree G → List (GeneTree G)
  | .leaf g => [.leaf g]
  | .node p e children => .node p e children :: children.flatMap nodes

def species (σ : G → Path) : GeneTree G → Path
  | .leaf g => σ g
  | .node p _ _ => p

def label : GeneTree G → Label
  | .leaf _ => .extant
  | .node _ .duplication _ => .duplication
  | .node _ .speciation _ => .speciation

def Internal : GeneTree G → Prop
  | .leaf _ => False
  | .node _ _ _ => True

instance (t : GeneTree G) : Decidable t.Internal := by
  cases t <;> unfold Internal <;> infer_instance

def Branching : GeneTree G → Prop
  | .leaf _ => True
  | .node _ _ ts => 2 ≤ ts.length ∧ ∀ t ∈ ts, Branching t

/-- Number of internal vertices all of whose descendant genes satisfy p. -/
def containedCount (p : G → Bool) (t : GeneTree G) : Nat :=
  (t.internals.filter fun u => u.leaves.all p).length

def separates (p a b : Path) : Prop :=
  ((p ++ [false]).IsPrefix a ∧ (p ++ [true]).IsPrefix b) ∨
  ((p ++ [false]).IsPrefix b ∧ (p ++ [true]).IsPrefix a)

/-- All original reconciliation requirements; species nodes are specified by
the prefix closure of the finite species-leaf set S. -/
def Reconciled (S : Finset Path) (σ : G → Path) : GeneTree G → Prop
  | .leaf g => σ g ∈ S
  | .node p e ts =>
      2 ≤ ts.length ∧
      (∀ t ∈ ts, Reconciled S σ t) ∧
      (∃ s ∈ S, p.IsPrefix s) ∧
      (∀ t ∈ ts, p.IsPrefix (t.species σ)) ∧
      (e = .speciation → ∃ l r, ts = [l, r] ∧
        separates p (l.species σ) (r.species σ))

def Admissible (S : Finset Path) (σ : G → Path) (t : GeneTree G) : Prop :=
  t.Reconciled S σ ∧ t.leaves.Nodup

/-- The LCA contains the queried leaves and none of its children contains all
of them. This is the usual local stopping criterion for LCA descent. -/
def IsLCA (q : List G) (target matched : GeneTree G) : Prop :=
  matched ∈ target.nodes ∧ q ⊆ matched.leaves ∧
  match matched with
  | .leaf _ => True
  | .node _ _ ts => ∀ u ∈ ts, ¬q ⊆ u.leaves

def Matching (a b : GeneTree G) (M : GeneTree G → GeneTree G) : Prop :=
  ∀ u ∈ a.nodes, IsLCA u.leaves b (M u)

end GeneTree

/-- A finite nonempty, prefix-free leaf set of a full binary species tree. -/
def Species (S : Finset Path) : Prop :=
  S.Nonempty ∧
  (∀ a ∈ S, ∀ b ∈ S, a.IsPrefix b → a = b) ∧
  ∀ p, (∃ s ∈ S, p.IsPrefix s) → p ∈ S ∨
    ((∃ s ∈ S, (p ++ [false]).IsPrefix s) ∧
     (∃ s ∈ S, (p ++ [true]).IsPrefix s))

def prefixes : Path → List Path
  | [] => [[]]
  | b :: p => [] :: (prefixes p).map (b :: ·)

def speciesNodes (S : Finset Path) : Finset Path :=
  S.biUnion fun s => (prefixes s).toFinset

def speciesEdges (S : Finset Path) : Finset Path :=
  (speciesNodes S).erase []

def internalSpeciesEdges (S : Finset Path) : Finset Path :=
  speciesEdges S \ S

def commonPrefix : Path → Path → Path
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => if a = b then a :: commonPrefix p q else []

def pathDistance (p q : Path) : Nat :=
  p.length + q.length - 2 * (commonPrefix p q).length

variable {G : Type}

def represented (σ : G → Path) (genes : List G) : Finset Path :=
  (genes.map σ).toFinset

/-- Number of descendant genes, counted by their distinct leaf identities. -/
def geneCount (σ : G → Path) (genes : List G) (p : Path) : Nat :=
  (genes.filter fun g => decide (p.IsPrefix (σ g))).length

def capacity (σ : G → Path) (genes : List G) (p : Path) : Nat :=
  geneCount σ genes p - 1

def J (S : Finset Path) (σ : G → Path) (genes : List G) : Nat :=
  ∑ p ∈ speciesEdges S, capacity σ genes p

def K (S : Finset Path) (σ : G → Path) (genes : List G) : Nat :=
  genes.length - 1 + ∑ p ∈ internalSpeciesEdges S, capacity σ genes p

def directedPath (σ : G → Path) (a : GeneTree G)
    (M : GeneTree G → GeneTree G) : Nat :=
  (a.internals.map fun u => pathDistance (u.species σ) ((M u).species σ)).sum

def directedLabel (a : GeneTree G) (M : GeneTree G → GeneTree G) : Nat :=
  (a.internals.map fun u => if u.label = (M u).label then 0 else 1).sum

def totalPath (σ : G → Path) (a b : GeneTree G)
    (M N : GeneTree G → GeneTree G) : Nat :=
  directedPath σ a M + directedPath σ b N

def totalLabel (a b : GeneTree G) (M N : GeneTree G → GeneTree G) : Nat :=
  directedLabel a M + directedLabel b N

end PLRDiameter
