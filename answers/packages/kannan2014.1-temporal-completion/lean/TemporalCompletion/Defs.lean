import Mathlib

namespace TemporalCompletion

inductive Event where
  | split (i : ℕ)
  | hybrid (i j : ℕ)
  deriving DecidableEq, Repr

def Event.Valid (w : ℕ) : Event → Prop
  | .split i => i < w
  | .hybrid i j => i < w ∧ j < w ∧ i ≠ j

/-- Every event increases the number of live wires by one. -/
def valid : ℕ → List Event → Prop
  | _, [] => True
  | w, e :: es => e.Valid w ∧ valid (w + 1) es

def splits : List Event → ℕ
  | [] => 0
  | .split _ :: es => splits es + 1
  | .hybrid _ _ :: es => splits es

def retics : List Event → ℕ
  | [] => 0
  | .split _ :: es => retics es
  | .hybrid _ _ :: es => retics es + 1

def leaves (xs : List Event) : ℕ := 2 + xs.length

/-- The local move preserves all wire identifiers: at a split i, turn the
new output into the hybrid output and use existing wire j as second parent.
Legality is imposed by Chain on every intermediate schedule. -/
inductive Step : List Event → List Event → Prop where
  | here (i j : ℕ) (es : List Event) :
      Step (.split i :: es) (.hybrid i j :: es)
  | later (e : Event) {xs ys : List Event} (h : Step xs ys) :
      Step (e :: xs) (e :: ys)

/-- A chain of exactly k legal moves. -/
inductive Chain (w : ℕ) : ℕ → List Event → List Event → Prop where
  | zero {xs : List Event} (hv : valid w xs) : Chain w 0 xs xs
  | succ {k : ℕ} {xs ys zs : List Event}
      (hv : valid w xs) (hs : Step xs ys) (ht : Chain w k ys zs) :
      Chain w (k + 1) xs zs

end TemporalCompletion
