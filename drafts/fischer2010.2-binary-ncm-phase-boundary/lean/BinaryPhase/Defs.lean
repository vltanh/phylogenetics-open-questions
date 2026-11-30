import Mathlib

/-!
Binary no-common-mechanism likelihood on arbitrarily large trees.
Source-reviewed proof draft: no Lean compilation or kernel audit was performed.

A tree is rooted at a distinguished observed leaf. Tree describes the component
on the other side of that leaf's edge. Every constructor owns its incoming edge.
Thus fork gives an unrooted vertex of degree three, rather than a degree-two root.
The Boolean labels are observed states. Repeated states are allowed.
-/
-- BEGIN SHARED DEFINITIONS
namespace BinaryPhase

open scoped BigOperators

inductive Tree where
  | leaf (state : Bool)
  | fork (left right : Tree)
  deriving Repr

inductive Tag where
  | zero | one | tie
  deriving DecidableEq, Repr

def joinTag : Tag → Tag → Tag
  | .zero, .one => .tie
  | .one, .zero => .tie
  | .tie, b => b
  | a, .tie => a
  | a, _ => a

def charge : Tag → Tag → ℕ
  | .zero, .one => 1
  | .one, .zero => 1
  | _, _ => 0

def penalty : Tag → Bool → ℕ
  | .zero, true => 1
  | .one, false => 1
  | _, _ => 0

def summary : Tree → ℕ × Tag
  | .leaf b => (0, if b then .one else .zero)
  | .fork l r =>
      ( (summary l).1 + (summary r).1 + charge (summary l).2 (summary r).2,
        joinTag (summary l).2 (summary r).2 )

/-- Minimum number of changed edges conditional on the observed parent state.
The two branches of min enumerate the two possible states at the current vertex. -/
def parsimony : Tree → Bool → ℕ
  | .leaf b, s => if b = s then 0 else 1
  | .fork l r, s =>
      min (parsimony l false + parsimony r false + if s = false then 0 else 1)
          (parsimony l true + parsimony r true + if s = true then 0 else 1)

abbrev Parameters : Tree → Type
  | .leaf _ => ℝ
  | .fork l r => ℝ × Parameters l × Parameters r

def Admissible (u : ℝ) : (t : Tree) → Parameters t → Prop
  | .leaf _, p => 0 ≤ p ∧ p ≤ u
  | .fork l r, (p, pl, pr) =>
      (0 ≤ p ∧ p ≤ u) ∧ Admissible u l pl ∧ Admissible u r pr

def mix0 (p x y : ℝ) : ℝ := (1-p)*x + p*y
def mix1 (p x y : ℝ) : ℝ := p*x + (1-p)*y

/-- Actual Markov pruning messages conditional on parent state 0 and 1. -/
def message : (t : Tree) → Parameters t → ℝ × ℝ
  | .leaf false, p => (1-p, p)
  | .leaf true, p => (p, 1-p)
  | .fork l r, (p, pl, pr) =>
      (mix0 p ((message l pl).1 * (message r pr).1)
              ((message l pl).2 * (message r pr).2),
       mix1 p ((message l pl).1 * (message r pr).1)
              ((message l pl).2 * (message r pr).2))

def atState (v : ℝ × ℝ) (s : Bool) : ℝ := if s then v.2 else v.1

/-- The distinguished observed root has the uniform binary distribution. -/
noncomputable def probability (t : Tree) (p : Parameters t) (s : Bool) : ℝ :=
  atState (message t p) s / 2

def GoodCap (u : ℝ) : Prop :=
  0 < u ∧ u ≤ 1/2 ∧ 2*(1-u)^2 ≤ 1

def ZeroRegion (u x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧ y ≤ u

def OneRegion (u x y : ℝ) : Prop := ZeroRegion u y x

def TieRegion (u x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x ≤ 1 ∧ y ≤ 1 ∧ x+y ≤ 2*(1-u)

def Region (tag : Tag) (u x y : ℝ) : Prop :=
  match tag with
  | .zero => ZeroRegion u x y
  | .one => OneRegion u x y
  | .tie => TieRegion u x y

noncomputable def jointLikelihood {ι : Type*} [Fintype ι]
    (trees : ι → Tree) (roots : ι → Bool)
    (params : (i : ι) → Parameters (trees i)) : ℝ :=
  ∏ i, probability (trees i) (params i) (roots i)

def totalParsimony {ι : Type*} [Fintype ι]
    (trees : ι → Tree) (roots : ι → Bool) : ℕ :=
  ∑ i, parsimony (trees i) (roots i)

noncomputable def peakFormula {ι : Type*} [Fintype ι]
    (u : ℝ) (trees : ι → Tree) (roots : ι → Bool) : ℝ :=
  (1/2 : ℝ) ^ Fintype.card ι * u ^ totalParsimony trees roots

end BinaryPhase
-- END SHARED DEFINITIONS
