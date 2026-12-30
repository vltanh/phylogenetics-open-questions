module

public import StrictTransfer.Defs

@[expose] public section

namespace StrictTransfer
open Finset

variable {V : Type*} [PartialOrder V] [DecidableLE V] {k : ℕ} (w : Word V k)

/-- Backwards transfer of the recipient's lineage. -/
def jump (i : Fin k) (x : V) := if x ≤ (w i).1 then (w i).2 else x

def location (v : V) : ℕ → V
  | 0 => v
  | t+1 => if h : t < k then jump w ⟨t,h⟩ (location v t) else location v t

variable {L : Type*} [Fintype L] (leaf : L → V)

def atVertex (gap : V → ℕ) (x : V) : Finset L :=
  univ.filter (fun t => location w (leaf t) (gap x) ≤ x)

def atTransfer (i : Fin k) : Finset L :=
  univ.filter (fun t => location w (leaf t) i.val ≤ (w i).1 ∨
    location w (leaf t) i.val ≤ (w i).2)

variable [Fintype V] [DecidableEq L]

/-- Suppression of unary nodes and pruning of vacant branches are implicit. -/
def family (gap : V → ℕ) : Finset (Finset L) :=
  (univ.image (atVertex w leaf gap) ∪ univ.image (atTransfer w leaf)).erase ∅

def Displays (root : V) (goal : Finset (Finset L)) : Prop :=
  Proper w root ∧ ∃ gap, Calendar w gap ∧ family w leaf gap = goal

variable [DecidableLT V]

def Recognizes (root : V) (goal : Finset (Finset L)) : Prop :=
  Proper w root ∧ Ordered w ∧ family w leaf (firstGap w) = goal

end StrictTransfer
