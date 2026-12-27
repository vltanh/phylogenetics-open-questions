module

public import BinetCounts.Defs

@[expose] public section

namespace BinetCounts

variable {α : Type}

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
