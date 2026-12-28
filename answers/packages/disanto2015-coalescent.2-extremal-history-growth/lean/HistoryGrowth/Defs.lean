import Mathlib

/-! Concrete rooted binary trees and matching coalescent histories.
Internal nodes stand for their immediate ancestral species edges. -/

namespace HistoryGrowth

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

def Balanced : Tree → Prop
  | .leaf => True
  | .fork l r => Balanced l ∧ Balanced r ∧
      leaves l ≤ leaves r + 1 ∧ leaves r ≤ leaves l + 1

/-- Attach k successively new, distinctly labeled leaves above the core.
The ordering canonically gives distinct leaf labels. -/
def stem (t : Tree) : ℕ → Tree
  | 0 => t
  | k + 1 => .fork (stem t k) .leaf

def coreNode (t : Tree) : (k : ℕ) → Node t → Node (stem t k)
  | 0, u => u
  | k + 1, u => some (.inl (coreNode t k u))

/-- The spine vertex at depth d, including the root of the core at depth k. -/
def spineNode (t : Tree) (root : Node t) : (k : ℕ) → Fin (k + 1) → Node (stem t k)
  | 0, _ => root
  | k + 1, d => Fin.cases none (fun e => some (.inl (spineNode t root k e))) d

/-- Every internal node in a stem tree is either on its k-node spine or in
the embedded core. Spine indices are depths measured from the new root. -/
def splitNode (t : Tree) : (k : ℕ) → Node (stem t k) → Fin k ⊕ Node t
  | 0, u => .inr u
  | k + 1, none => .inl 0
  | k + 1, some (.inl u) =>
      match splitNode t k u with
      | .inl d => .inl d.succ
      | .inr v => .inr v
  | _ + 1, some (.inr u) => PEmpty.elim u

def SplitAbove (t : Tree) {k : ℕ} : (Fin k ⊕ Node t) → (Fin k ⊕ Node t) → Prop
  | .inl i, .inl j => i.val ≤ j.val
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr u, .inr v => Above t u v

end HistoryGrowth
