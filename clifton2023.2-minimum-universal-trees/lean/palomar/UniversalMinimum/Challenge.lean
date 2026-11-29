module

public import Mathlib

/-! # Minimum universal rooted binary tree shapes

A tree is rooted, binary and unlabelled. The two arguments of a constructor
are only names for its daughters. The relation `Emb` allows exchanges at
every branching vertex and suppresses paths passing through one daughter.

The compared theorems record the semantics of restrictions, the subquadratic
bound from a threshold construction on rooted spines, the order-fourteen
minimum and an upper bound at order fifteen.
-/

@[expose] public section

namespace UniversalMinimum

inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq, Repr

def leaves : Tree → ℕ
  | .leaf => 1
  | .node a b => leaves a + leaves b

/-- A leaf-induced topological embedding into the host. Passing through a single
host daughter suppresses an edge of the restricted tree. -/
inductive Emb : Tree → Tree → Prop
  | leaf (T : Tree) : Emb .leaf T
  | left {S A B : Tree} : Emb S A → Emb S (.node A B)
  | right {S A B : Tree} : Emb S B → Emb S (.node A B)
  | branch {S T A B : Tree} : Emb S A → Emb T B → Emb (.node S T) (.node A B)
  | flip {S T A B : Tree} : Emb T A → Emb S B → Emb (.node S T) (.node A B)

def Universal (n : ℕ) (H : Tree) : Prop := ∀ S, leaves S = n → Emb S H

/-- The host displays all trees with at most n leaves. -/
def UniversalUpTo (n : ℕ) (H : Tree) : Prop := ∀ S, leaves S ≤ n → Emb S H

/-- The minimum number of leaves among hosts displaying every n-leaf tree. -/
noncomputable def minimum (n : ℕ) : ℕ := sInf {s : ℕ | ∃ H, Universal n H ∧ leaves H = s}

/-- Join a list of successive side trees to a terminal tree along a right-hand path. -/
def graft (ts : List Tree) (tip : Tree) : Tree := ts.foldr .node tip

/-- A leaf is identified by its sequence of daughter choices. -/
def Leaf : Tree → Type
  | .leaf => Unit
  | .node a b => Leaf a ⊕ Leaf b

def restrict (T : Tree) : (Leaf T → Bool) → Option Tree :=
  match T with
  | .leaf => fun use => if use () then some .leaf else none
  | .node a b => fun use =>
    match restrict a (use ∘ Sum.inl), restrict b (use ∘ Sum.inr) with
    | some x, some y => some (.node x y)
    | some x, none => some x
    | none, some y => some y
    | none, none => none

/-- Isomorphism of nonplane rooted shapes on unlabelled leaves. -/
inductive SameShape : Tree → Tree → Prop
  | leaf : SameShape .leaf .leaf
  | node {s t a b : Tree} : SameShape s a → SameShape t b → SameShape (.node s t) (.node a b)
  | flip {s t a b : Tree} : SameShape s b → SameShape t a → SameShape (.node s t) (.node a b)

end UniversalMinimum

namespace UniversalMinimumChallenge

open UniversalMinimum

/-- The embedding predicate expresses a literal restriction up to daughter exchanges. -/
theorem embedding_iff_restriction (S H : Tree) :
    Emb S H ↔ ∃ (use : Leaf H → Bool) (T : Tree), restrict H use = some T ∧ SameShape S T := by
  sorry

/-- At every positive order there is an explicit subquadratic universal host. -/
theorem power_bound (n : ℕ) (hn : 0 < n) :
    ∃ H : Tree, Universal n H ∧ (leaves H:ℝ) ≤ (n:ℝ)^(947/500:ℝ) := by
  sorry

/-- The order-fourteen minimum is 34 and 36 leaves suffice at order fifteen. -/
theorem finite_results : minimum 14 = 34 ∧ minimum 15 ≤ 36 := by
  sorry

end UniversalMinimumChallenge
