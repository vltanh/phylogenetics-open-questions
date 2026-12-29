module

public import Mathlib

/-!
Shared mathematical definitions for the library and the Palomar statement.
The generator copies this block into the standalone Challenge so that Lean
elaborates the same matchers in the same order.
-/

@[expose] public section

namespace UniversalMinimum

/-- Constructors name the two daughters. The embedding relation allows their exchange. -/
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

/-- A dyadic list that has a dominating subsequence for every list of positive
integers of total at most its budget. -/
def slots (n : ℕ) : List ℕ :=
  if _h : n = 0 then [] else slots (n/2) ++ n :: slots (n/2)
termination_by n
decreasing_by omega

theorem slots_zero : slots 0 = [] := by rw [slots]; rfl
theorem slots_pos {n : ℕ} (h : 0 < n) : slots n = slots (n/2) ++ n :: slots (n/2) := by
  rw [slots, dite_eq_right h.ne']

theorem each_slot_le {n x : ℕ} (h : x ∈ slots n) : x ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases z : n = 0
    · subst n; simp [slots_zero] at h
    rw [slots_pos (by omega)] at h
    rcases List.mem_append.mp h with h | h
    · exact (ih (n/2) (by omega) h).trans (by omega)
    rcases List.mem_cons.mp h with rfl | h
    · exact le_rfl
    · exact (ih (n/2) (by omega) h).trans (by omega)

def split (threshold : ℕ → ℕ) (n : ℕ) : ℕ := max 2 (min n (threshold n))

theorem split_bounds (threshold : ℕ → ℕ) {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ split threshold n ∧ split threshold n ≤ n := by
  unfold split
  omega

/-- The host construction allows a different threshold at each order. -/
def host (threshold : ℕ → ℕ) (n : ℕ) : Tree :=
  if hn : 2 ≤ n then
    let r := split threshold n
    let bounds := split_bounds threshold hn
    let sides := (slots (n-r)).attach.map fun (k : {k // k ∈ slots (n-r)}) =>
      have _h : k.val < n := (each_slot_le k.property).trans_lt (by omega)
      host threshold k.val
    graft sides (.node (host threshold (r-1)) (host threshold (n/2)))
  else .leaf
termination_by n
decreasing_by all_goals omega

/-- The root cases written as a decision procedure. The recursion is on the
host; the target may stay unchanged when a host daughter is discarded. -/
def displayHost : Tree → Tree → Bool
  | .leaf, .leaf => true
  | .leaf, .node _ _ => false
  | .node x y, s =>
    match s with
    | .leaf => true
    | .node a b =>
      displayHost x s || displayHost y s ||
        (displayHost x a && displayHost y b) || (displayHost x b && displayHost y a)
termination_by structural h _ => h

def displays (s h : Tree) : Bool := displayHost h s

def finiteTargets : Tree → Finset Tree
  | .leaf => {.leaf}
  | .node a b => insert (.node a b) (finiteTargets a ∪ finiteTargets b)

/-- The oriented enumeration may retain several representations of one shape.
The display relation exchanges daughters, so these repetitions impose no extra demand. -/
def enumerate (n : ℕ) : List Tree :=
  if h : n ≤ 1 then if n = 1 then [.leaf] else [] else
    (List.range (n-1)).attach.flatMap fun k =>
      have ik := List.mem_range.mp k.property
      let a := k.val+1
      let b := n-a
      (enumerate a).flatMap fun x => (enumerate b).map fun y => .node x y
termination_by n
decreasing_by all_goals omega

/-- Close the order-n demands under taking daughters. -/
def patterns (n : ℕ) : Finset Tree := (enumerate n).toFinset.biUnion finiteTargets

def Closed (P : Finset Tree) : Prop :=
  ∀ ⦃a b⦄, Tree.node a b ∈ P → a∈P ∧ b∈P

def profile (P : Finset Tree) (H : Tree) : Finset Tree := P.filter (fun s => displays s H)

/-- Keep a new witness only when no current witness dominates it. When kept,
it replaces all existing witnesses whose profiles it dominates. -/
def insertHost (P : Finset Tree) (H : Tree) (row : List Tree) : List Tree :=
  if row.any (fun x => decide (profile P H ⊆ profile P x)) then row
  else H :: row.filter (fun x => !(decide (profile P x ⊆ profile P H)))

/-- Prune a finite row to witnesses for its inclusion-maximal profiles. -/
def prune (P : Finset Tree) : List Tree → List Tree
  | [] => []
  | h::hs => insertHost P h (prune P hs)

/-- All arrays in the recurrence are smaller than the current host budget.
The last row contains actual hosts, with interchangeable rows pruned. -/
def frontier (P : Finset Tree) (m : ℕ) : List Tree :=
  if h : m ≤ 1 then if m = 1 then [.leaf] else [] else
    prune P ((List.range (m-1)).attach.flatMap fun k =>
      have ik := List.mem_range.mp k.property
      let a := k.val+1
      let b := m-a
      (frontier P a).flatMap fun x => (frontier P b).map fun y => .node x y)
termination_by m
decreasing_by all_goals omega

def complete (n : ℕ) (H : Tree) : Bool := (enumerate n).all (fun t => displays t H)

def succeeds (n budget : ℕ) : Bool := (frontier (patterns n) budget).any (complete n)

/-- The first feasible budget up through the order-specific constructive upper bound. -/
def selectBudget (threshold : ℕ → ℕ) (n : ℕ) : Option ℕ :=
  (List.range (leaves (host threshold n) + 1)).find? (succeeds n)

/-- Select an actual minimum from the profile fronts. -/
def optimalHost (threshold : ℕ → ℕ) (n : ℕ) : Option Tree :=
  (selectBudget threshold n).bind fun m => (frontier (patterns n) m).find? (complete n)

end UniversalMinimum
