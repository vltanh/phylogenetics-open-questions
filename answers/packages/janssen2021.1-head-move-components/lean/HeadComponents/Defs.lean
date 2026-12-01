import Mathlib

/-!
The exact two-side representation of a single-reticulation blob.  Lists start at
the reticulation end of a side.  A side reversal is a choice of coordinates, not
a paid head move.  No result is asserted here about extracting these coordinates
from an arbitrary graph; that separate boundary is documented in GraphBridge.md.
-/

namespace HeadComponents

variable {α β : Type*}

inductive Tree (α : Type*) where
  | leaf : α → Tree α
  | fork : Tree α → Tree α → Tree α
  deriving DecidableEq

namespace Tree

def leaves : Tree α → List α
  | .leaf x => [x]
  | .fork a b => leaves a ++ leaves b

def weight : Tree α → ℕ
  | .leaf _ => 0
  | .fork a b => weight a + weight b + 1

def taxa (t : Tree α) : Multiset α := t.leaves

@[simp] theorem taxa_leaf (x : α) : (leaf x).taxa = {x} := rfl

@[simp] theorem taxa_fork (a b : Tree α) : (fork a b).taxa = a.taxa + b.taxa := by
  simp [taxa, leaves]

theorem leaves_ne_nil (t : Tree α) : t.leaves ≠ [] := by
  induction t with
  | leaf x => simp [leaves]
  | fork a b ha hb => simp [leaves, ha]

theorem weight_zero (t : Tree α) : t.weight = 0 ↔ ∃ x, t = leaf x := by
  cases t <;> simp [weight]

end Tree

def forestTaxa (ts : List (Tree α)) : Multiset α := (ts.map Tree.taxa).sum

def forestWeight (ts : List (Tree α)) : ℕ := (ts.map Tree.weight).sum

@[simp] theorem forestTaxa_nil : forestTaxa ([] : List (Tree α)) = 0 := rfl
@[simp] theorem forestTaxa_cons (t : Tree α) (ts : List (Tree α)) :
    forestTaxa (t :: ts) = t.taxa + forestTaxa ts := by simp [forestTaxa]
@[simp] theorem forestTaxa_append (as bs : List (Tree α)) :
    forestTaxa (as ++ bs) = forestTaxa as + forestTaxa bs := by simp [forestTaxa]

@[simp] theorem forestTaxa_leaf_map (xs : List α) :
    forestTaxa (xs.map Tree.leaf) = (xs : Multiset α) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

@[simp] theorem forestWeight_nil : forestWeight ([] : List (Tree α)) = 0 := rfl
@[simp] theorem forestWeight_cons (t : Tree α) (ts : List (Tree α)) :
    forestWeight (t :: ts) = t.weight + forestWeight ts := by simp [forestWeight]
@[simp] theorem forestWeight_append (as bs : List (Tree α)) :
    forestWeight (as ++ bs) = forestWeight as + forestWeight bs := by simp [forestWeight]

structure Core (α : Type*) where
  left : List (Tree α)
  right : List (Tree α)
  focus : Tree α
  deriving DecidableEq

namespace Core

def Valid (c : Core α) : Prop := c.left ≠ [] ∨ c.right ≠ []

def taxa (c : Core α) : Multiset α :=
  forestTaxa c.left + forestTaxa c.right + c.focus.taxa

def forest (c : Core α) : List (Tree α) := c.focus :: (c.left ++ c.right)

def pack (h : Tree α) (ts : List (Tree α)) : Core α := ⟨ts, [], h⟩

def Packed (ts : List (Tree α)) (c : Core α) : Prop :=
  c.right = [] ∧ c.focus :: c.left = ts

@[simp] theorem pack_valid (h : Tree α) (ts : List (Tree α)) :
    (pack h ts).Valid ↔ ts ≠ [] := by simp [pack, Valid]

theorem packed_taxa {ts : List (Tree α)} {c : Core α} (hc : Packed ts c) :
    c.taxa = forestTaxa ts := by
  rcases c with ⟨l, r, h⟩
  rcases hc with ⟨hr, ht⟩
  dsimp at hr ht
  subst r
  subst ts
  simp [taxa, add_comm]

theorem packed_length {ts : List (Tree α)} {c : Core α}
    (hp : Packed ts c) (hc : c.Valid) : 2 ≤ ts.length := by
  rcases c with ⟨l, r, h⟩
  rcases hp with ⟨hr, ht⟩
  dsimp at hr ht
  subst r
  subst ts
  have hl : l ≠ [] := by simpa [Valid] using hc
  cases l <;> simp_all

theorem packed_exists {ts : List (Tree α)} (ht : 2 ≤ ts.length) :
    ∃ c : Core α, Packed ts c ∧ c.Valid := by
  cases ts with
  | nil => simp at ht
  | cons h ts =>
    refine ⟨pack h ts, ⟨rfl, rfl⟩, ?_⟩
    simp only [pack_valid]
    intro he
    simp [he] at ht

end Core

/-- Positive generators; the equivalence closure also permits inverse merges. -/
inductive Local (α : Type*) : Core α → Core α → Prop where
  | splitLeft (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨a :: l, r, b⟩
  | splitRight (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, a :: r, b⟩
  | splitLeftRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨b :: l, r, a⟩
  | splitRightRev (l r : List (Tree α)) (a b : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Local α ⟨l, r, .fork a b⟩ ⟨l, b :: r, a⟩
  | swapLeft (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨a :: l, r, h⟩ ⟨h :: l, r, a⟩
  | swapRight (l r : List (Tree α)) (a h : Tree α) :
      Local α ⟨l, a :: r, h⟩ ⟨l, h :: r, a⟩

/-- Reflection exchanges the names of the two sides and is the same graph. -/
inductive Step (α : Type*) : Core α → Core α → Prop where
  | local {c d} : Local α c d → Step α c d
  | mirror (l r : List (Tree α)) (h : Tree α) (hv : l ≠ [] ∨ r ≠ []) :
      Step α ⟨l, r, h⟩ ⟨r, l, h⟩

/-- Finite undirected reachability, with coordinate reflection permitted. -/
inductive Reach {α : Type*} : Core α → Core α → Prop where
  | refl (c) : Reach c c
  | step {c d} : Step α c d → Reach c d
  | symm {c d} : Reach c d → Reach d c
  | trans {c d e} : Reach c d → Reach d e → Reach c e

end HeadComponents
