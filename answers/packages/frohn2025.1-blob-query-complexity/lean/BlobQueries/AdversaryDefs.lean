module

public import BlobQueries.OracleDefs
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

noncomputable section

namespace BlobQueries.Network.Hard

open Finset

variable {n : ℕ}


/-- The columns share a parent and feed hybrids at the labelled positions. -/
inductive Vertex (n : ℕ) where
  | root
  | rail (side : Bool) (index : Fin n)
  | hybrid (index : Fin n)
  | fork (index : Fin n)
  | tip (label : Fin n)
  deriving DecidableEq, Fintype

open Vertex

def group (a b i : Fin n) := if i = b then a else i

def arc (a b : Fin n) : Vertex n → Vertex n → Prop
  | root, rail _ j => j.val = 0
  | rail t i, rail r j => t = r ∧ i.val + 1 = j.val
  | rail _ i, hybrid j => i = j
  | hybrid i, fork j => i = j
  | fork i, tip j => i = group a b j
  | _, _ => False

def number : Vertex n → ℕ
  | root => 0
  | rail _ i => i.val + 1
  | hybrid _ => n + 1
  | fork _ => n + 2
  | tip _ => n + 3

end BlobQueries.Network.Hard
