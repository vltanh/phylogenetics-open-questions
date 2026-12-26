module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators

/-! A rooted blob tree is obtained by choosing one distinguished leaf of an
unrooted cubic cactus and deleting that leaf.  A `fork` is a tree vertex; a
`gall k c` is a cycle of length `k + 3` with its parent port distinguished and
`k + 2` child ports in cyclic order.  The ports of the cycle are all distinct.
Attaching a fresh distinguished leaf to the top port recovers the network.
Leaf labels and permutations of the child ports have no effect on the counts.
-/

namespace LSTExtremum

inductive Cactus where
  | leaf : Cactus
  | fork : Cactus → Cactus → Cactus
  | gall (k : ℕ) (children : Fin (k + 2) → Cactus) : Cactus

open Cactus

def leaves : Cactus → ℕ
  | leaf => 1
  | fork a b => leaves a + leaves b
  | gall _ c => ∑ i, leaves (c i)

def taxa (C : Cactus) : ℕ := leaves C + 1

def trees : Cactus → ℕ
  | leaf => 0
  | fork a b => trees a + trees b + 1
  | gall _ c => ∑ i, trees (c i)

def cycles : Cactus → ℕ
  | leaf => 0
  | fork a b => cycles a + cycles b
  | gall _ c => (∑ i, cycles (c i)) + 1

def triangles : Cactus → ℕ
  | leaf => 0
  | fork a b => triangles a + triangles b
  | gall k c => (∑ i, triangles (c i)) + if k = 0 then 1 else 0

def squares : Cactus → ℕ
  | leaf => 0
  | fork a b => squares a + squares b
  | gall k c => (∑ i, squares (c i)) + if k = 1 then 1 else 0

/-- The sum of `length - 5` over cycles of length at least six. -/
def excess : Cactus → ℕ
  | leaf => 0
  | fork a b => excess a + excess b
  | gall k c => (∑ i, excess (c i)) + (k - 2)

def rootGall : Cactus → ℕ
  | leaf => 0
  | fork _ _ => 0
  | gall _ _ => 1

/-- Edges joining two cycle vertices belonging to different cycles. -/
def links : Cactus → ℕ
  | leaf => 0
  | fork a b => links a + links b
  | gall _ c => ∑ i, (links (c i) + rootGall (c i))

def deficit (C : Cactus) : ℕ :=
  trees C + triangles C + 2 * excess C + 2 * links C

/-- The published LST neighborhood-count formula.  Its equality with the
cardinality of the graph-theoretic neighborhood is Huber--Linz--Moulton--Wu,
Theorem 3; this formalization proves its extremal behavior on blob trees. -/
def lstScore (C : Cactus) : ℤ :=
  2 * (taxa C : ℤ) - 6 + 6 * cycles C - 5 * triangles C -
    2 * squares C - 2 * links C + trees C

/-- For n ≥ 4 this equals max(0, ceil((n - 5) / 7)). -/
def target (n : ℕ) : ℕ := (n + 1) / 7

/-- The residue controlling the obstruction budget; it lies in 0, ..., 6. -/
def residue (n : ℕ) : ℕ := 7 * target n + 5 - n

def maximum (n : ℕ) : ℤ := 4 * (n : ℤ) - 10 - target n

/-- No triangles and no cycles longer than five means every cycle has
length four or five. -/
def ExtremalStructure (C : Cactus) : Prop :=
  triangles C = 0 ∧ excess C = 0 ∧ links C = 0 ∧ trees C = target (taxa C)

end LSTExtremum

namespace LSTExtremumChallenge

open LSTExtremum

/-- Sharp maximum over actual finite blob-tree codes, with all-order attainment. -/
theorem largest_lst_score (n : ℕ) (hn : 4 ≤ n) :
    IsGreatest {s : ℤ | ∃ C : Cactus, taxa C = n ∧ lstScore C = s} (maximum n) := by
  sorry

/-- Complete equality criterion for every code. -/
theorem score_eq_maximum_iff (C : Cactus) :
    lstScore C = maximum (taxa C) ↔ ExtremalStructure C := by
  sorry

/-- Quantitative control of non-extremal local features. -/
theorem near_maximum_obstructions_sharp (C : Cactus) (q : ℕ)
    (h : maximum (taxa C) - q ≤ lstScore C) :
    9 * triangles C + squares C + 13 * excess C + 11 * links C ≤
      7 * q + residue (taxa C) := by
  sorry

/-- Residue classification of the cycle counts of maximizers. -/
theorem extremal_residue (C : Cactus) (h : ExtremalStructure C) :
    squares C + 3 * (2 * trees C + 1 - cycles C) =
      7 * target (taxa C) + 5 - taxa C := by
  sorry

/-- At most three count profiles, indexed by the unused cycle capacity. -/
theorem extremal_cycle_profiles (C : Cactus) (h : ExtremalStructure C) :
    ∃ d : Fin 3,
      2 * trees C + 1 - cycles C = d.val ∧
      squares C + 3 * d.val = residue (taxa C) := by
  sorry

end LSTExtremumChallenge
