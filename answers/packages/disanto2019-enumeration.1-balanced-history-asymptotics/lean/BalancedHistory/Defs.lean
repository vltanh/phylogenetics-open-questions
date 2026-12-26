/- Generic tree/history and heap foundations adapted with attribution from
   disanto2015-coalescent.2-extremal-history-growth, PR #319. -/
import Mathlib

/-! Concrete rooted binary trees and matching coalescent histories.
Internal nodes stand for their immediate ancestral species edges. -/

namespace BalancedHistory

inductive Tree where
  | leaf : Tree
  | fork : Tree → Tree → Tree
  deriving DecidableEq, Repr

def nodes : Tree → ℕ
  | .leaf => 0
  | .fork l r => nodes l + nodes r + 1

def leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => leaves l + leaves r

def Node : Tree → Type
  | .leaf => PEmpty
  | .fork l r => Option (Node l ⊕ Node r)

instance nodeFintype : (t : Tree) → Fintype (Node t)
  | .leaf => inferInstanceAs (Fintype PEmpty)
  | .fork l r => by
      letI := nodeFintype l
      letI := nodeFintype r
      exact inferInstanceAs (Fintype (Option (Node l ⊕ Node r)))

/-- `Above t u v` means that u is ancestral to, or equal to, v. -/
def Above : (t : Tree) → Node t → Node t → Prop
  | .leaf, u, _ => PEmpty.elim u
  | .fork _ _, none, _ => True
  | .fork _ _, some _, none => False
  | .fork l _, some (.inl u), some (.inl v) => Above l u v
  | .fork _ r, some (.inr u), some (.inr v) => Above r u v
  | .fork _ _, some (.inl _), some (.inr _) => False
  | .fork _ _, some (.inr _), some (.inl _) => False

/-- The ordinary matching-tree definition: each event maps to an ancestral
species edge and the map respects ancestry. This is a subtype of actual maps,
not a recurrence used as a definition of the desired count. -/
def IsHistory (t : Tree) (f : Node t → Node t) : Prop :=
  (∀ u, Above t (f u) u) ∧
  (∀ u v, Above t u v → Above t (f u) (f v))

def History (t : Tree) := {f : Node t → Node t // IsHistory t f}

noncomputable instance historyFintype (t : Tree) : Fintype (History t) := by
  classical
  unfold History
  infer_instance

noncomputable def historyCount (t : Tree) : ℕ := Fintype.card (History t)

/-- An integer labeling in which every parent has at least its children's
labels. At a fork the root label is j, and both children use 0,...,j. -/
def Heap : Tree → ℕ → Type
  | .leaf, _ => PUnit
  | .fork l r, k => Σ j : Fin k, Heap l (j.val + 1) × Heap r (j.val + 1)

instance heapFintype : (t : Tree) → (k : ℕ) → Fintype (Heap t k)
  | .leaf, _ => inferInstanceAs (Fintype PUnit)
  | .fork l r, k => by
      letI : ∀ j : Fin k, Fintype (Heap l (j.val + 1)) := fun j => heapFintype l _
      letI : ∀ j : Fin k, Fintype (Heap r (j.val + 1)) := fun j => heapFintype r _
      exact inferInstanceAs
        (Fintype (Σ j : Fin k, Heap l (j.val + 1) × Heap r (j.val + 1)))

def heapCount (t : Tree) (k : ℕ) : ℕ := Fintype.card (Heap t k)

def heapLabel : (t : Tree) → {k : ℕ} → Heap t k → Node t → ℕ
  | .leaf, _, _, u => PEmpty.elim u
  | .fork _ _, _, h, none => h.1.val
  | .fork l _, _, h, some (.inl u) => heapLabel l h.2.1 u
  | .fork _ r, _, h, some (.inr u) => heapLabel r h.2.2 u

def hook : Tree → ℕ
  | .leaf => 1
  | .fork l r => (nodes l + nodes r + 1) * hook l * hook r


def perfect : ℕ → Tree
  | 0 => .leaf
  | h + 1 => .fork (perfect h) (perfect h)

def depth : (t : Tree) → Node t → ℕ
  | .leaf, u => PEmpty.elim u
  | .fork _ _, none => 0
  | .fork l _, some (.inl u) => depth l u + 1
  | .fork _ r, some (.inr u) => depth r u + 1

/-- The unique ancestor edge of u at absolute depth d. -/
def atDepth : (t : Tree) → (u : Node t) → (d : ℕ) → d ≤ depth t u → Node t
  | .leaf, u, _, _ => PEmpty.elim u
  | .fork _ _, _, 0, _ => none
  | .fork _ _, none, _ + 1, hd => False.elim (by simpa [depth] using hd)
  | .fork l _, some (.inl u), d + 1, hd =>
      some (.inl (atDepth l u d (by simpa [depth] using hd)))
  | .fork _ r, some (.inr u), d + 1, hd =>
      some (.inr (atDepth r u d (by simpa [depth] using hd)))

/-- One independent bounded heap for every leaf of the cut tree. -/
def ForestHeap (c t K : ℕ) : Type :=
  match c with
  | 0 => Heap (perfect t) K
  | c + 1 => ForestHeap c t K × ForestHeap c t K

instance forestHeapFintype : (c t K : ℕ) → Fintype (ForestHeap c t K)
  | 0, t, K => heapFintype (perfect t) K
  | c + 1, t, K => by
      letI := forestHeapFintype c t K
      exact inferInstanceAs (Fintype (ForestHeap c t K × ForestHeap c t K))

/-- Root edges above the cut have depth zero; bottom core events use the
common ancestral path, with depth q minus their heap label. -/
def patchDepth (q t : ℕ) : (c : ℕ) → ForestHeap c t (q + 1) →
    Node (perfect (t + c)) → ℕ
  | 0, F, u => q - heapLabel (perfect t) F u
  | c + 1, F, none => 0
  | c + 1, F, some (.inl u) => patchDepth q t c F.1 u
  | c + 1, F, some (.inr u) => patchDepth q t c F.2 u

end BalancedHistory
