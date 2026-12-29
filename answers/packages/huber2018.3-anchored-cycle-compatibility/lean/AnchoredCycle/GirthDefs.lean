module

public import AnchoredCycle.Defs
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace AnchoredCycle.Sparse

abbrev Color := Fin 3

def Clean : List Color → Prop
  | [] => True
  | i :: w => w.head? ≠ some i ∧ Clean w

def Flip (d : ℕ) (i : Color) (w : List Color) :=
  if w.head? = some i then w.tail else if w.length < d then i :: w else w

abbrev Ball (d : ℕ) := {w : List Color // Clean w ∧ w.length ≤ d}

variable {α : Type*}

def walk (s : Color → α → α) (x : α) : List Color → α
  | [] => x
  | i :: w => walk s (s i x) w

def Safe (d : ℕ) (s : Color → α → α) : Prop :=
  (∀ i, Function.Involutive (s i)) ∧
  ∀ x w, w ≠ [] → Clean w → w.length ≤ d → walk s x w ≠ x

def T (s : Color → α → α) (a : α) : Triple α := ⟨s 0 a, s 1 a, s 2 a⟩

variable [DecidableEq α]

def block (s : Color → α → α) (a : α) := Finset.univ.image fun i => s i a

def taxa (s : Color → α → α) (F : Finset α) := F.biUnion (block s)

def privateTaxa (s : Color → α → α) (F : Finset α) :=
  (taxa s F).filter fun x => ∃ a ∈ F, x ∈ block s a ∧ x ∉ taxa s (F.erase a)

def Escape (s : Color → α → α) (F : Finset α) (a : α) : Prop :=
  ∃ i, ∀ j, j ≠ i → s j a ∉ taxa s (F.erase a)

end AnchoredCycle.Sparse
