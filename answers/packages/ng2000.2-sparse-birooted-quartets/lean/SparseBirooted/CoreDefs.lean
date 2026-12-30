module

public import SparseBirooted.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace SparseBirooted

variable {α : Type}

/-- A well-formed list of observations using every taxon, with a given reference cover. -/
structure Active (L : List α) (Q : List (Quartet α)) (x y : α) : Prop where
  distinct : x ≠ y
  nodup : L.Nodup
  first : x ∈ L
  second : y ∈ L
  valid : ∀ q ∈ Q, q.Valid
  listed : ∀ q ∈ Q, ∀ v, q.Uses v → v ∈ L
  covered : ∀ q ∈ Q, q.Uses x ∨ q.Uses y
  used : ∀ v ∈ L, ∃ q ∈ Q, q.Uses v

variable [DecidableEq α]

def overlap (Q : List (Quartet α)) (x y : α) : Nat :=
  Q.countP (fun q => decide (q.Uses x ∧ q.Uses y))

def excess (L : List α) (Q : List (Quartet α)) (x y : α) : Nat :=
  (L.map (fun v => if v = x ∨ v = y then 0 else occurrences v Q - 1)).sum

def slack (L : List α) (Q : List (Quartet α)) (x y : α) : Nat :=
  6 * max (occurrences x Q) (occurrences y Q) + 2 - L.length

def retain (Q : List (Quartet α)) (x y v : α) : Bool :=
  decide (v = x ∨ v = y ∨ 2 ≤ occurrences v Q)

def keep (Q : List (Quartet α)) (x y : α) (q : Quartet α) : Bool :=
  [q.a, q.b, q.c, q.d].all (retain Q x y)

def coreTaxa (L : List α) (Q : List (Quartet α)) (x y : α) : List α :=
  L.filter (retain Q x y)

def core (Q : List (Quartet α)) (x y : α) : List (Quartet α) :=
  Q.filter (keep Q x y)

/-- Prune the specified taxon and suppress unary vertices. -/
def prune (v : α) : Tree α → Option (Tree α)
  | .leaf w => if w = v then none else some (.leaf w)
  | .fork l r => join (prune v l) (prune v r)

/-- Place a missing label beside its quartet mate. -/
def graft (m v : α) : Tree α → Tree α
  | .leaf w => if w = m then .fork (.leaf w) (.leaf v) else .leaf w
  | .fork l r => .fork (graft m v l) (graft m v r)

end SparseBirooted
