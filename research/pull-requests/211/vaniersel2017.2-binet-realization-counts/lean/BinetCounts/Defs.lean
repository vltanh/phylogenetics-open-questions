module

public import Mathlib

@[expose] public section

namespace BinetCounts

variable {α β : Type}

/-- Standard root-component presentation. The first gall side is nonempty;
for leaf-labelled networks it is chosen to contain the least side taxon.
The canonical orientation and distinct-leaf conditions are in `Valid` below. -/
inductive Net where
  | leaf (label : ℕ)
  | fork (left right : Net)
  | gall (head : Net) (leftTail right : List Net) (bottom : Net)
  deriving DecidableEq, Repr

/-- The two ordered lists of side subtrees of a gall, with a nonempty first side. -/
structure Side where
  head : Net
  leftTail : List Net
  right : List Net
  deriving DecidableEq, Repr

/-- An ordered rooted binary tree; the leaf-label minimum convention removes
local left/right symmetry for phylogenetic-tree assemblies. -/
inductive BTree (α : Type) where
  | leaf (label : α)
  | fork (left right : BTree α)
  deriving DecidableEq, Repr

/-- Binary series bracketing. A terminal left child has a side-forest decoration;
a terminal right child has an ordinary-network decoration. -/
inductive SerialTree (α β : Type) where
  | node (left : α ⊕ SerialTree α β) (right : β ⊕ SerialTree α β)
  deriving DecidableEq, Repr

/-- Syntactic connected-top atom: a single leaf or gall. Its relation
connectivity is established in ParallelBridge. -/
def Net.ConnectedTop : Net → Prop
  | .fork _ _ => False
  | _ => True

/-- Syntactic ordinary series atom: its root is not a gall. The no-cut
property under distinct labels is established in ParallelBridge. -/
def Net.SeriesAtom : Net → Prop
  | .gall _ _ _ _ => False
  | _ => True

/-- A side frame is series-atomic unless it is a single gall subtree. -/
def Side.SeriesAtom (s : Side) : Prop :=
  s.leftTail ≠ [] ∨ s.right ≠ [] ∨ s.head.SeriesAtom

/-- Evaluate a side frame and a bottom child as a gall. -/
def Side.attach (s : Side) (bottom : Net) : Net :=
  .gall s.head s.leftTail s.right bottom

/-- A singleton high subtree forms a triangular gall attachment. -/
def Side.single (n : Net) : Side := ⟨n, [], []⟩

/-- Substitution of actual networks at the leaves of a tree skeleton. -/
def BTree.expand : BTree Net → Net
  | .leaf n => n
  | .fork l r => .fork l.expand r.expand

/-- Full flattening of the initial tree-only portion of a network. -/
def Net.topTree : Net → BTree Net
  | .fork l r => .fork l.topTree r.topTree
  | n => .leaf n

/-- All atoms of a binary-tree skeleton satisfy a predicate. -/
def BTree.All (p : α → Prop) : BTree α → Prop
  | .leaf a => p a
  | .fork l r => l.All p ∧ r.All p

/-- Replace every tree skeleton in a side forest by its actual network. -/
def expandForest (xs : List (BTree Net)) : List Net := xs.map BTree.expand

/-- Flatten the ordinary tree portion of every component of a side forest. -/
def topForest (xs : List Net) : List (BTree Net) := xs.map Net.topTree

/-- Decode a series bracketing back to the standard network root grammar. -/
def SerialTree.decode : SerialTree Side Net → Net
  | .node left right =>
      let high := match left with
        | .inl side => side
        | .inr tree => Side.single tree.decode
      let low := match right with
        | .inl n => n
        | .inr tree => tree.decode
      high.attach low

/-- A series expression is reduced if the terminal pieces cannot be split
further into a nontrivial series composition. -/
def SerialTree.Reduced : SerialTree Side Net → Prop
  | .node left right =>
      (match left with
        | .inl side => side.SeriesAtom
        | .inr tree => tree.Reduced) ∧
      (match right with
        | .inl n => n.SeriesAtom
        | .inr tree => tree.Reduced)

/-- Decode a network which may or may not have a series root. -/
def decodeLow : Net ⊕ SerialTree Side Net → Net
  | .inl n => n
  | .inr tree => tree.decode

/-- Decode a high side frame which may or may not have a series root. -/
def decodeHigh : Side ⊕ SerialTree Side Net → Side
  | .inl s => s
  | .inr tree => Side.single tree.decode

/-- A singleton connected gall is absorbed into the series bracketing. -/
def highFrom (head : Net) (leftTail right : List Net)
    (encodedHead : Net ⊕ SerialTree Side Net) : Side ⊕ SerialTree Side Net :=
  if leftTail = [] ∧ right = [] then
    match encodedHead with
    | .inl _ => .inl ⟨head, leftTail, right⟩
    | .inr tree => .inr tree
  else .inl ⟨head, leftTail, right⟩

/-- Canonical separation of series bracketings from their atomic decorations.
Only a triangular high attachment can carry a nontrivial serial prefix. -/
def Net.encodeSeries : Net → Net ⊕ SerialTree Side Net
  | .leaf a => .inl (.leaf a)
  | .fork l r => .inl (.fork l r)
  | .gall h lt rt b =>
      .inr (.node (highFrom h lt rt h.encodeSeries) b.encodeSeries)

/-- Leaf labels in the structural traversal. This is used only to impose that
labels are distinct and to choose a canonical orientation of unordered forks. -/
mutual
  def Net.labels : Net → List ℕ
    | .leaf a => [a]
    | .fork l r => l.labels ++ r.labels
    | .gall h lt rt b => h.labels ++ labelsList lt ++ labelsList rt ++ b.labels
  termination_by n => sizeOf n

  def labelsList : List Net → List ℕ
    | [] => []
    | n :: ns => n.labels ++ labelsList ns
  termination_by ns => sizeOf ns
end

/-- The actual labelled leaf set. -/
def Net.taxa (n : Net) : Finset ℕ := n.labels.toFinset

def Side.taxa (s : Side) : Finset ℕ :=
  (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).toFinset

/-- One set contains a taxon smaller than every taxon in the other set. -/
def MinBefore (left right : Finset ℕ) : Prop :=
  ∃ a ∈ left, ∀ b ∈ right, a < b

mutual
  /-- Local orientations choose exactly one representative of every tree-child
  swap and every gall-side swap, using the least labelled descendant. -/
  def Net.Canonical : Net → Prop
    | .leaf _ => True
    | .fork l r => l.Canonical ∧ r.Canonical ∧ MinBefore l.taxa r.taxa
    | .gall h lt rt b =>
        h.Canonical ∧ canonicalList lt ∧ canonicalList rt ∧ b.Canonical ∧
        MinBefore (h.labels ++ labelsList lt).toFinset (labelsList rt).toFinset
  termination_by n => sizeOf n

  def canonicalList : List Net → Prop
    | [] => True
    | n :: ns => n.Canonical ∧ canonicalList ns
  termination_by ns => sizeOf ns
end

/-- Canonical, leaf-labelled standard level-1 graph presentations. -/
def Net.Valid (n : Net) : Prop := n.labels.Nodup ∧ n.Canonical

mutual
  /-- `a < b` means the induced binet is R(a;b), not T(a,b).
  This is the local restriction law of the standard root-component grammar. -/
  def Net.rel : Net → ℕ → ℕ → Prop
    | .leaf _, _, _ => False
    | .fork l r, a, b => l.rel a b ∨ r.rel a b
    | .gall h lt rt low, a, b =>
        h.rel a b ∨ relList lt a b ∨ relList rt a b ∨ low.rel a b ∨
          (a ∈ (Side.mk h lt rt).taxa ∧ b ∈ low.taxa)
  termination_by n _ _ => sizeOf n

  def relList : List Net → ℕ → ℕ → Prop
    | [], _, _ => False
    | n :: ns, a, b => n.rel a b ∨ relList ns a b
  termination_by ns _ _ => sizeOf ns
end

/-- The leaf atoms of a binary-tree assembly, in traversal order. -/
def BTree.frontier : BTree α → List α
  | .leaf a => [a]
  | .fork l r => l.frontier ++ r.frontier

end BinetCounts
