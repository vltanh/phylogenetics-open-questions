module

public import Mathlib

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace CherryBoundary

open Finset
open scoped BigOperators

/-- An actual finite rooted binary tree.  Repeated leaf labels are allowed. -/
inductive BTree (α : Type) where
  | leaf : α → BTree α
  | fork : BTree α → BTree α → BTree α
  deriving DecidableEq

namespace BTree

variable {α : Type}

/-- Leaf occurrences, rather than labels, are the points of a tree. -/
def Leaf : BTree α → Type
  | .leaf _ => PUnit
  | .fork l r => Leaf l ⊕ Leaf r

instance leafFintype (t : BTree α) : Fintype t.Leaf := by
  induction t with
  | leaf a => exact inferInstanceAs (Fintype PUnit)
  | fork l r il ir =>
    letI : Fintype l.Leaf := il
    letI : Fintype r.Leaf := ir
    exact inferInstanceAs (Fintype (l.Leaf ⊕ r.Leaf))

noncomputable instance leafDecidableEq (t : BTree α) : DecidableEq t.Leaf :=
  Classical.decEq _

def label : (t : BTree α) → t.Leaf → α
  | .leaf a, _ => a
  | .fork l _, .inl p => label l p
  | .fork _ r, .inr p => label r p

/-- Depth of the lowest common ancestor, with the root at depth zero. -/
def depth : (t : BTree α) → t.Leaf → t.Leaf → ℕ
  | .leaf _, _, _ => 0
  | .fork l _, .inl p, .inl q => depth l p q + 1
  | .fork _ r, .inr p, .inr q => depth r p q + 1
  | .fork _ _, .inl _, .inr _ => 0
  | .fork _ _, .inr _, .inl _ => 0

/-- Existential-copy triplet display: the LCA of x,y is strictly below that of x,z=y,z. -/
def Displays (t : BTree α) (x y z : α) : Prop :=
  ∃ p q r : t.Leaf, t.label p = x ∧ t.label q = y ∧ t.label r = z ∧
    t.depth p r = t.depth q r ∧ t.depth p r < t.depth p q

def mult [DecidableEq α] : BTree α → α → ℕ
  | .leaf a, b => if a = b then 1 else 0
  | .fork l r, b => mult l b + mult r b

def Covers [DecidableEq α] (t : BTree α) : Prop := ∀ a, 0 < t.mult a

def duplications [Fintype α] [DecidableEq α] (t : BTree α) : ℕ :=
  ∑ a, (t.mult a - 1)

/-- A cherry is an internal vertex whose two children are leaves. -/
def cherries : BTree α → ℕ
  | .leaf _ => 0
  | .fork (.leaf _) (.leaf _) => 1
  | .fork l r => cherries l + cherries r

def IsLeaf : BTree α → Prop
  | .leaf _ => True
  | .fork _ _ => False

/-- Attach the list from shallow to deep above the given base tree. -/
def chain : List α → BTree α → BTree α
  | [], t => t
  | a :: s, t => .fork (.leaf a) (chain s t)

end BTree

variable {α : Type}

/-- The ordered pair a,b is a subsequence of the leaf word. -/
def Before : List α → α → α → Prop
  | [], _, _ => False
  | h :: s, a, b => (h = a ∧ b ∈ s) ∨ Before s a b

/-- An outgroup occurrence is earlier than occurrences of both paired labels. -/
def WordTriplet : List α → α → α → α → Prop
  | [], _, _, _ => False
  | h :: s, x, y, z => (h = z ∧ x ∈ s ∧ y ∈ s) ∨ WordTriplet s x y z

/-- Every input triplet has the same anchor `none` in its paired side. -/
def AnchorConsistent (E : α → α → Prop) (t : BTree (Option α)) : Prop :=
  ∀ u v, E u v → t.Displays none (some u) (some v)

/-- A finite acyclic coloring with an explicit descending topological rank in each color. -/
structure OrderedColoring (E : α → α → Prop) where
  Color : Type
  finiteColor : Fintype Color
  nonemptyColor : Nonempty Color
  assign : α → Color
  height : α → ℕ
  decreases : ∀ u v, E u v → assign u = assign v → height v < height u

attribute [instance] OrderedColoring.finiteColor OrderedColoring.nonemptyColor

/-- At most q acyclic color classes. Empty palettes are excluded; this only fixes the empty
digraph convention. Every nonempty digraph has its usual dichromatic number. -/
def Colorable (E : α → α → Prop) (q : ℕ) : Prop :=
  ∃ c : OrderedColoring E, Fintype.card c.Color ≤ q

def TreeBudget [Fintype α] [DecidableEq α] (E : α → α → Prop) (k : ℕ) : Prop :=
  ∃ t : BTree (Option α), t.Covers ∧ AnchorConsistent E t ∧ t.duplications ≤ k

def CherryBudget [Fintype α] [DecidableEq α] (E : α → α → Prop) (k c : ℕ) : Prop :=
  ∃ t : BTree (Option α), t.Covers ∧ AnchorConsistent E t ∧
    t.duplications ≤ k ∧ t.cherries ≤ c

end CherryBoundary
-- END SHARED DEFINITIONS

namespace CherryBoundaryChallenge

open CherryBoundary
open scoped BigOperators

theorem common_anchor_lower {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    Colorable E (t.duplications + 1) := by
  sorry

theorem common_anchor_upper {α : Type} [Fintype α] [DecidableEq α] {E : α → α → Prop} (c : OrderedColoring E) :
    ∃ t : BTree (Option α), t.Covers ∧ AnchorConsistent E t ∧
      (∀ u : α, t.mult (some u) = 1) ∧
      t.duplications = Fintype.card c.Color - 1 ∧ t.cherries ≤ Fintype.card c.Color := by
  sorry

theorem common_anchor_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) (k : ℕ) :
    TreeBudget E k ↔ Colorable E (k + 1) := by
  sorry

theorem anchor_normal_form {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t) :
    ∃ t' : BTree (Option α), t'.Covers ∧ AnchorConsistent E t' ∧
      (∀ u : α, t'.mult (some u) = 1) ∧
      t'.duplications ≤ t.duplications ∧ t'.cherries ≤ t.duplications + 1 := by
  sorry

theorem minimum_values {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    ∃ q : ℕ, 0 < q ∧ IsLeast {r : ℕ | Colorable E r} q ∧
      IsLeast {k : ℕ | TreeBudget E k} (q - 1) := by
  sorry

theorem two_cherry_iff {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (hl : ∀ u, ¬ E u u) :
    CherryBudget E 1 2 ↔ Colorable E 2 := by
  sorry

theorem approximation_palette_bound {α : Type} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) (hl : ∀ u, ¬ E u u)
    (t : BTree (Option α)) (hc : t.Covers) (hd : AnchorConsistent E t)
    (q : ℕ) (rho : ℝ) (hrho : 1 ≤ rho)
    (hcost : (t.duplications : ℝ) ≤ rho * ((q : ℝ) - 1)) :
    ∃ c : OrderedColoring E, (Fintype.card c.Color : ℝ) ≤ rho * (q : ℝ) := by
  sorry

theorem caterpillar_pair_encoding {α : Type} [DecidableEq α] (s : List α) (a x y z : α) (hxy : x ≠ y) :
    (BTree.chain s (.leaf a)).Displays x y z ↔
      Before (s ++ [a]) z x ∧ Before (s ++ [a]) z y := by
  sorry

theorem caterpillar_duplication_encoding {α : Type} [DecidableEq α] [Fintype α] (s : List α) (a : α) :
    (BTree.chain s (.leaf a)).duplications = ∑ b : α, ((s ++ [a]).count b - 1) := by
  sorry

end CherryBoundaryChallenge
