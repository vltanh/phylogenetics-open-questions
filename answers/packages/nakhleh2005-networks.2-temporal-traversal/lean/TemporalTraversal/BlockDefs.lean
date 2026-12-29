module

public import TemporalTraversal.RouteDefs

set_option autoImplicit false

@[expose] public section

namespace TemporalTraversal
open Finset Relation


/-- The decoration distinguishes the binary merge trees on the arms. -/
structure Block (X : Type) where
  pivot : Cluster X
  arms : Family X
  decoration : ℕ

variable {X : Type} [DecidableEq X]

def Block.inputs (d : Block X) := insert d.pivot d.arms

def Block.weight (d : Block X) := d.inputs.card - 2

def Block.lift (d : Block X) (b : Cluster X) :=
  if b ∈ d.arms then b ∪ d.pivot else b

def Block.fire (d : Block X) (A : Family X) := (A.erase d.pivot).image d.lift

def Block.Proper (d : Block X) := d.arms.Nonempty ∧ d.pivot ∉ d.arms

def Rich (allow : Block X → Prop) (limit : ℕ) :=
  ∀ U : Family X, 2 ≤ U.card → U.card - 2 ≤ limit →
    ∃ d, allow d ∧ d.Proper ∧ d.inputs = U

def capacity (limit : ℕ) : ℕ → ℕ
  | 0 => 0
  | w+1 => capacity limit w + min (w-1) limit

/-- A schedule uses the least key among the events that are ready at each step.
The first and last histories collect all active families strictly before the
corresponding state. -/
inductive Schedule (allow : Block X → Prop) (key : Block X → ℕ) :
    Family X → Family X → List (Block X) → Family X → Family X → Prop
  | done (S A) : Schedule allow key S A [] S A
  | cons {d : Block X} {S A T B : Family X} {ds : List (Block X)}
      (ok : allow d) (proper : d.Proper) (ready : d.inputs ⊆ A)
      (least : ∀ j ∈ ds, j.inputs ⊆ A → key d < key j)
      (rest : Schedule allow key (S ∪ A) (d.fire A) ds T B) :
      Schedule allow key S A (d :: ds) T B
end TemporalTraversal
