import Mathlib

/-! Concrete agglomeration orders on the finite internal skeleton.

All definitions below refer to adjacency of a `SimpleGraph`, not to an assumed
counting formula. A rank order is represented by its list from smallest label
to largest label (the final label represents infinity). For a tree, the local
condition that a vertex has at most one later neighbour is equivalent to the
path-decreasing condition in Davidson--Martin del Campo, Definition 3.1.
-/
-- BEGIN SHARED DEFINITIONS
namespace Agglomeration
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Neighbours still present when the surviving vertex set is `s`. -/
def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (v : V) : Finset V :=
  s.filter (G.Adj v)

/-- Removable vertices; the final singleton has degree zero. -/
def leaves (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Finset V :=
  s.filter fun v => (neighbors G s v).card ≤ 1

/-- An actual sequence of legal removals, ending after every vertex is removed. -/
def Prunes (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → List V → Prop
  | s, [] => s = ∅
  | s, v :: l => v ∈ leaves G s ∧ Prunes G (s.erase v) l

/-- A rank listing has at most one later neighbour at every vertex. -/
def LocalOrder (G : SimpleGraph V) : List V → Prop
  | [] => True
  | v :: l =>
      (∀ u ∈ l, ∀ w ∈ l, G.Adj v u → G.Adj v w → u = w) ∧ LocalOrder G l

/-- A finite enumeration of all actual legal removal lists; fuel bounds the length. -/
def enumerate (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → Finset (List V)
  | 0, s => if s = ∅ then {[]} else ∅
  | k + 1, s =>
      if s = ∅ then {[]} else
      (leaves G s).biUnion fun v => (enumerate G k (s.erase v)).image (List.cons v)

/-- Independent dynamic-programming recurrence for the number of orders. -/
def dp (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V → ℕ
  | 0, s => if s = ∅ then 1 else 0
  | k + 1, s => if s = ∅ then 1 else ∑ v ∈ leaves G s, dp G k (s.erase v)

/-- The exact number of orders, computed with enough fuel. -/
def count (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : ℕ :=
  dp G s.card s

/-- Connected, acyclic induced internal skeleton. -/
def TreeOn (G : SimpleGraph V) (s : Finset V) : Prop :=
  (G.induce (s : Set V)).IsTree

/-- For a tree, maximum degree at most two says precisely that it is a path. -/
def PathOn (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Prop :=
  TreeOn G s ∧ ∀ v ∈ s, (neighbors G s v).card ≤ 2

end Agglomeration

namespace Agglomeration
variable {V : Type*}

/-- Rank form of the local condition, independent of the list encoding. -/
def RankLocal (G : SimpleGraph V) (rank : V → ℕ) : Prop :=
  ∀ v a b, G.Adj v a → G.Adj v b → rank v < rank a → rank v < rank b → a = b

/-- The source paper's path-decreasing definition, with the largest rank at `r`. -/
def PathDecreasing (G : SimpleGraph V) (rank : V → ℕ) (r : V) : Prop :=
  ∀ (v : V) (p : G.Walk r v), p.IsPath →
    p.support.IsChain (fun a b => rank b < rank a)

end Agglomeration
-- END SHARED DEFINITIONS
