import Mathlib

/-! Independent Palomar target declarations. Only these intentional Challenge holes are admitted. -/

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

namespace AgglomerationChallenge
open scoped BigOperators
open Agglomeration
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (rank : V → ℕ)

theorem rank_local_iff_path (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r) :
    RankLocal G rank ↔ PathDecreasing G rank r := by
  sorry

theorem prunes_iff_local (s : Finset V) (l : List V) :
    Prunes G s l ↔ l.Nodup ∧ l.toFinset = s ∧ LocalOrder G l := by
  sorry

theorem prunes_listing {s : Finset V} {l : List V} (h : Prunes G s l) :
    l.Nodup ∧ l.toFinset = s ∧ l.length = s.card := by
  sorry

theorem mem_enumerate_iff (k : ℕ) (s : Finset V) (l : List V) :
    l ∈ enumerate G k s ↔ Prunes G s l ∧ l.length ≤ k := by
  sorry

theorem card_enumerate (k : ℕ) (s : Finset V) :
    (enumerate G k s).card = dp G k s := by
  sorry

theorem count_eq_card (s : Finset V) :
    count G s = (enumerate G s.card s).card := by
  sorry

theorem count_recurrence {s : Finset V} (hs : s.Nonempty) :
    count G s = ∑ v ∈ leaves G s, count G (s.erase v) := by
  sorry

theorem tree_erase {s : Finset V} {v : V} (hT : TreeOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : TreeOn G (s.erase v) := by
  sorry

theorem leaf_excess {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 + ∑ v ∈ s, ((neighbors G s v).card - 2) := by
  sorry

theorem two_leaves_iff_path {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card = 2 ↔ PathOn G s := by
  sorry

theorem path_erase {s : Finset V} {v : V} (hP : PathOn G s)
    (hsize : 2 ≤ s.card) (hv : v ∈ leaves G s) : PathOn G (s.erase v) := by
  sorry

theorem count_lower {s : Finset V} (hT : TreeOn G s) :
    2 ^ (s.card - 1) ≤ count G s := by
  sorry

theorem count_path {s : Finset V} (hP : PathOn G s) :
    count G s = 2 ^ (s.card - 1) := by
  sorry

theorem count_eq_lower_iff_path {s : Finset V} (hT : TreeOn G s) :
    count G s = 2 ^ (s.card - 1) ↔ PathOn G s := by
  sorry

theorem leaf_factor_lower {s : Finset V} (hT : TreeOn G s) (hsize : 2 ≤ s.card) :
    (leaves G s).card * 2 ^ (s.card - 2) ≤ count G s := by
  sorry

theorem phylogenetic_minimum {s : Finset V} {n : ℕ}
    (hT : TreeOn G s) (hn : 3 ≤ n) (hcard : s.card + 2 = n) :
    2 ^ (n - 3) ≤ count G s ∧ (count G s = 2 ^ (n - 3) ↔ PathOn G s) := by
  sorry

variable [Fintype V]

theorem source_order_iff_enumerated (hT : G.IsTree) (hinj : Function.Injective rank)
    (r : V) (hmax : ∀ v ≠ r, rank v < rank r)
    (l : List V) (hsorted : l.Pairwise (fun a b => rank a < rank b))
    (hfull : ∀ v, v ∈ l) :
    l ∈ enumerate G (Fintype.card V) Finset.univ ↔ PathDecreasing G rank r := by
  sorry

end AgglomerationChallenge
