module

public import Mathlib

/-! Independent structural checkpoint challenge. The statements concern the
explicit grammar below, not the unproved global prescribed-profile count.
Only theorem placeholders in this challenge use sorry. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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

namespace BinetCounts

variable {α β : Type}

def LowReduced : Net ⊕ SerialTree Side Net → Prop
  | .inl n => n.SeriesAtom
  | .inr tree => tree.Reduced

def HighReduced : Side ⊕ SerialTree Side Net → Prop
  | .inl side => side.SeriesAtom
  | .inr tree => tree.Reduced

structure Signature where
  taxa : Finset ℕ
  rel : ℕ → ℕ → Prop

 def Signature.zero : Signature := ⟨∅, fun _ _ => False⟩

 def Signature.parallel (s t : Signature) : Signature :=
  ⟨s.taxa ∪ t.taxa, fun a b => s.rel a b ∨ t.rel a b⟩

 def Signature.series (s t : Signature) : Signature :=
  ⟨s.taxa ∪ t.taxa,
    fun a b => s.rel a b ∨ t.rel a b ∨ (a ∈ s.taxa ∧ b ∈ t.taxa)⟩

 def seriesSum : List Signature → Signature
  | [] => .zero
  | s :: ss => s.series (seriesSum ss)

 def Net.signature (n : Net) : Signature := ⟨n.taxa, n.rel⟩

 def Side.signature (s : Side) : Signature :=
  ⟨s.taxa, fun a b => s.head.rel a b ∨ relList s.leftTail a b ∨ relList s.right a b⟩

 def SerialTree.signatures : SerialTree Side Net → List Signature
  | .node left right =>
      (match left with
        | .inl s => [s.signature]
        | .inr t => t.signatures) ++
      (match right with
        | .inl n => [n.signature]
        | .inr t => t.signatures)

def BTree.slots : BTree α → List (List Bool)
  | .leaf _ => [[]]
  | .fork l r => [] :: (l.slots.map (false :: ·) ++ r.slots.map (true :: ·))

/-- Graft a new leaf at an actual tree position, placing the old subtree on the left.
An invalid address is ignored; all bridge theorems below require membership in `slots`. -/
def BTree.insertAt (x : α) : BTree α → List Bool → BTree α
  | t, [] => .fork t (.leaf x)
  | .leaf a, _ :: _ => .leaf a
  | .fork l r, false :: p => .fork (l.insertAt x p) r
  | .fork l r, true :: p => .fork l (r.insertAt x p)

/-- Delete every occurrence of a label and suppress unary vertices. Under the
distinct-leaf hypotheses this deletes exactly one leaf and its parent. -/
def BTree.eraseLabel [DecidableEq α] (x : α) : BTree α → Option (BTree α)
  | .leaf a => if a = x then none else some (.leaf a)
  | .fork l r =>
      match l.eraseLabel x, r.eraseLabel x with
      | none, none => none
      | none, some r' => some r'
      | some l', none => some l'
      | some l', some r' => some (.fork l' r')

/-- The actual addresses of occurrences of a leaf label. -/
def BTree.locations [DecidableEq α] (x : α) : BTree α → List (List Bool)
  | .leaf a => if a = x then [[]] else []
  | .fork l r => (l.locations x).map (false :: ·) ++
      (r.locations x).map (true :: ·)

def BTree.Ordered : BTree ℕ → Prop
  | .leaf _ => True
  | .fork l r => l.Ordered ∧ r.Ordered ∧
      MinBefore l.frontier.toFinset r.frontier.toFinset

variable (F H : ℕ → Type)

abbrev TaggedLow := (Σ i, F i) ⊕ SerialTree (Σ i, H i) (Σ i, F i)
abbrev TaggedHigh := (Σ i, H i) ⊕ SerialTree (Σ i, H i) (Σ i, F i)

/-- Actual terminal factor labels in left-to-right series order. -/
def SerialTree.word : SerialTree (Σ i, H i) (Σ i, F i) → List ℕ
  | .node l r =>
      (match l with | .inl x => [x.1] | .inr t => t.word) ++
      (match r with | .inl x => [x.1] | .inr t => t.word)

def lowWord : TaggedLow F H → List ℕ
  | .inl x => [x.1]
  | .inr t => t.word

def highWord : TaggedHigh F H → List ℕ
  | .inl x => [x.1]
  | .inr t => t.word

/-- Fibres of the concrete bracketing grammar, not of a numerical recurrence. -/
abbrev LowFibre (w : List ℕ) := {x : TaggedLow F H // lowWord F H x = w}
abbrev HighFibre (w : List ℕ) := {x : TaggedHigh F H // highWord F H x = w}
abbrev TreeFibre (w : List ℕ) :=
  {x : SerialTree (Σ i, H i) (Σ i, F i) // x.word = w}

abbrev RootChoices (w : List ℕ) :=
  Σ k : Fin (w.length - 1),
    HighFibre F H (w.take (k.1 + 1)) × LowFibre F H (w.drop (k.1 + 1))

end BinetCounts
-- END SHARED DEFINITIONS

namespace BinetCountsChallenge

open BinetCounts

/-- Theorem 2.1: parallel inverse and connected atoms. -/
theorem parallel_forward (n : Net) :
    n.topTree.expand = n ∧ n.topTree.All Net.ConnectedTop := by
  sorry

/-- Theorem 2.1: the reverse parallel identity. -/
theorem parallel_reverse (t : BTree Net) (ht : t.All Net.ConnectedTop) :
    t.expand.topTree = t := by
  sorry

/-- Theorem 2.1: entrywise forest inverses. -/
theorem parallel_forests (xs : List Net) (ys : List (BTree Net))
    (hy : ∀ t ∈ ys, t.All Net.ConnectedTop) :
    expandForest (topForest xs) = xs ∧ topForest (expandForest ys) = ys := by
  sorry

/-- Theorem 2.1: actual relation connected components. -/
theorem parallel_components {n : Net} (hn : n.labels.Nodup)
    {a b : ℕ} (ha : a ∈ n.taxa) :
    Relation.ReflTransGen (fun u v => n.rel u v ∨ n.rel v u) a b ↔
      ∃ x ∈ n.topTree.frontier, a ∈ x.taxa ∧ b ∈ x.taxa := by
  sorry

/-- Theorem 3.1: serial forward identity and reducedness. -/
theorem serial_forward (n : Net) :
    decodeLow n.encodeSeries = n ∧ LowReduced n.encodeSeries := by
  sorry

/-- Theorem 3.1: serial reverse identity and atomic fixed points. -/
theorem serial_reverse (t : SerialTree Side Net) (ht : t.Reduced)
    (n : Net) (hn : n.SeriesAtom) :
    t.decode.encodeSeries = .inr t ∧ n.encodeSeries = .inl n := by
  sorry

/-- Theorem 3.1: the validity pullback, not independent factor validity. -/
theorem serial_valid_equivalence :
    Nonempty ({n : Net // n.Valid} ≃
      {x : {x : Net ⊕ SerialTree Side Net // LowReduced x} //
        (decodeLow x.1).Valid}) := by
  sorry

/-- Theorem 3.2: signature algebra and concrete gall identity. -/
theorem signature_algebra (s t u : Signature) (h : Side) (b : Net) :
    (s.series t).series u = s.series (t.series u) ∧
    s.series .zero = s ∧ Signature.zero.series s = s ∧
    (h.attach b).signature = h.signature.series b.signature ∧
    (Side.single b).signature = b.signature := by
  sorry

/-- Theorem 3.2: the complete pair signature of decoded bracketings. -/
theorem serial_signature (t : SerialTree Side Net) :
    t.decode.signature = seriesSum t.signatures := by
  sorry

/-- Proposition 3.3: ordinary atoms have no complete oriented cut. -/
theorem ordinary_atom_no_cut (n : Net) (hatom : n.SeriesAtom) (hn : n.labels.Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = n.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R, n.rel u v) := by
  sorry

/-- Proposition 3.3: side atoms have no complete oriented cut. -/
theorem side_atom_no_cut (s : Side) (hatom : s.SeriesAtom)
    (hn : (s.head.labels ++ labelsList s.leftTail ++ labelsList s.right).Nodup)
    (L R : Finset ℕ) (hL : L.Nonempty) (hR : R.Nonempty) (hcover : L ∪ R = s.taxa) :
    ¬ (∀ u ∈ L, ∀ v ∈ R,
      s.head.rel u v ∨ relList s.leftTail u v ∨ relList s.right u v) := by
  sorry

/-- Theorem 4.1: actual tree slots are distinct and have the stated size. -/
theorem tree_slots {α : Type} (t : BTree α) :
    t.slots.Nodup ∧ t.slots.length + 1 = 2 * t.frontier.length := by
  sorry

/-- Theorem 4.1: deletion, occurrence recovery and frontier identity. -/
theorem graft_recovery {α : Type} [DecidableEq α] (x : α) (t : BTree α)
    (hx : x ∉ t.frontier) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).eraseLabel x = some t ∧
    (t.insertAt x p).locations x = [p ++ [true]] ∧
    (t.insertAt x p).frontier.toFinset = insert x t.frontier.toFinset := by
  sorry

/-- Theorem 4.1: joint injectivity of tree and position. -/
theorem graft_injective {α : Type} [DecidableEq α] (x : α) (s t : BTree α)
    (hs : x ∉ s.frontier) (ht : x ∉ t.frontier)
    (p q : List Bool) (hp : p ∈ s.slots) (hq : q ∈ t.slots)
    (h : s.insertAt x p = t.insertAt x q) : s = t ∧ p = q := by
  sorry

/-- Theorem 4.1: fresh largest leaf preserves canonical orientation. -/
theorem graft_ordered (x : ℕ) (t : BTree ℕ) (ht : t.Ordered)
    (hmax : ∀ a ∈ t.frontier, a < x) (p : List Bool) (hp : p ∈ t.slots) :
    (t.insertAt x p).Ordered := by
  sorry

/-- Proposition 4.2: the forest-pair slot identity only. -/
theorem forest_slots {α : Type} (xs ys : List (BTree α)) :
    (xs.map (fun t => t.slots.length)).sum +
      (ys.map (fun t => t.slots.length)).sum +
      (xs.length + 1) + (ys.length + 1) =
    2 * ((xs.map (fun t => t.frontier.length)).sum +
      (ys.map (fun t => t.frontier.length)).sum) + 2 := by
  sorry

/-- Theorem 5.1: concrete root-cut bijection. -/
theorem bracketing_root (F H : ℕ → Type) (w : List ℕ) :
    Nonempty (TreeFibre F H w ≃ RootChoices F H w) := by
  sorry

/-- Theorem 5.1: singleton and long-word fibre identifications. -/
theorem bracketing_base (F H : ℕ → Type) (i : ℕ) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nonempty (F i ≃ LowFibre F H [i]) ∧
    Nonempty (H i ≃ HighFibre F H [i]) ∧
    Nonempty (TreeFibre F H w ≃ LowFibre F H w) ∧
    Nonempty (TreeFibre F H w ≃ HighFibre F H w) := by
  sorry

/-- Theorem 5.1: finiteness of the actual word fibres. -/
theorem bracketing_finite (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) :
    Finite (LowFibre F H w) ∧ Finite (HighFibre F H w) := by
  sorry

/-- Theorem 5.1: empty words have no low or high objects. -/
theorem bracketing_empty (F H : ℕ → Type) :
    IsEmpty (LowFibre F H []) ∧ IsEmpty (HighFibre F H []) := by
  sorry

/-- Theorem 5.1: exact root-cut cardinality recurrence. -/
theorem bracketing_cardinality (F H : ℕ → Type)
    [∀ i, Finite (F i)] [∀ i, Finite (H i)] (w : List ℕ) (hw : 2 ≤ w.length) :
    Nat.card (LowFibre F H w) =
      ∑ k : Fin (w.length - 1),
        Nat.card (HighFibre F H (w.take (k.1 + 1))) *
        Nat.card (LowFibre F H (w.drop (k.1 + 1))) := by
  sorry

/-- Theorem 5.1: high versus low and singleton cardinalities. -/
theorem bracketing_cardinality_base (F H : ℕ → Type) (w : List ℕ)
    (hw : 2 ≤ w.length) :
    Nat.card (HighFibre F H w) = Nat.card (LowFibre F H w) ∧
    (∀ i, Nat.card (LowFibre F H [i]) = Nat.card (F i)) ∧
    (∀ i, Nat.card (HighFibre F H [i]) = Nat.card (H i)) := by
  sorry

end BinetCountsChallenge
