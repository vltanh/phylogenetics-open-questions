module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.AddSub
public import Lean.Elab.Tactic.Omega

/-!
# Marked cores of one-component normal networks

A core is a rooted tree with labelled ordinary leaves, binary branching vertices,
and unary vertices carrying a reticulation endpoint label.  Two unary vertices
with the same label become the two parents of one reticulation with a leaf child.
The normality condition says that these two vertices are incomparable.
-/
@[expose] public section

namespace OneComponentNormal

inductive Core where
  | leaf (label : ℕ)
  | mark (label : ℕ) (child : Core)
  | fork (left right : Core)
  deriving DecidableEq, Repr

namespace Core

def leaves : Core → Multiset ℕ
  | leaf x => {x}
  | mark _ t => leaves t
  | fork t u => leaves t + leaves u

def marks : Core → Multiset ℕ
  | leaf _ => 0
  | mark x t => {x} + marks t
  | fork t u => marks t + marks u

def size : Core → ℕ
  | leaf _ => 1
  | mark _ t => size t + 1
  | fork t u => size t + size u + 1

def minLeaf : Core → ℕ
  | leaf x => x
  | mark _ t => minLeaf t
  | fork t u => min (minLeaf t) (minLeaf u)

/-- Every reticulation label occurs at pairwise incomparable unary vertices. -/
def Normal : Core → Prop
  | leaf _ => True
  | mark x t => x ∉ marks t ∧ Normal t
  | fork t u => Normal t ∧ Normal u

/-- The child containing the least ordinary leaf is put first at each fork. -/
def Canonical : Core → Prop
  | leaf _ => True
  | mark _ t => Canonical t
  | fork t u => minLeaf t < minLeaf u ∧ Canonical t ∧ Canonical u

instance instDecidableNormal : (t : Core) → Decidable t.Normal
  | leaf _ => isTrue trivial
  | mark x t =>
    letI := instDecidableNormal t
    inferInstanceAs (Decidable (x ∉ t.marks ∧ t.Normal))
  | fork t u =>
    letI := instDecidableNormal t
    letI := instDecidableNormal u
    inferInstanceAs (Decidable (t.Normal ∧ u.Normal))

instance instDecidableCanonical : (t : Core) → Decidable t.Canonical
  | leaf _ => isTrue trivial
  | mark _ t => instDecidableCanonical t
  | fork t u =>
    letI := instDecidableCanonical t
    letI := instDecidableCanonical u
    inferInstanceAs (Decidable (t.minLeaf < u.minLeaf ∧ t.Canonical ∧ u.Canonical))

/-- Isomorphism of labelled rooted cores; the children of a fork are unordered. -/
inductive Iso : Core → Core → Prop
  | leaf (x : ℕ) : Iso (leaf x) (leaf x)
  | mark {x : ℕ} {t u : Core} : Iso t u → Iso (mark x t) (mark x u)
  | fork {t₁ t₂ u₁ u₂ : Core} : Iso t₁ u₁ → Iso t₂ u₂ →
      Iso (fork t₁ t₂) (fork u₁ u₂)
  | swap {t₁ t₂ u₁ u₂ : Core} : Iso t₁ u₂ → Iso t₂ u₁ →
      Iso (fork t₁ t₂) (fork u₁ u₂)

/-- A single ordinary label is present once, a pending reticulation label once,
and a completed reticulation label twice.  In the intended profiles the reticulation label sets are disjoint.
Ordinary and reticulation labels are separate sorts. -/
def Matches (U S D : Finset ℕ) (t : Core) : Prop :=
  t.leaves = U.val ∧ t.marks = S.val + D.val + D.val ∧ t.Normal ∧ t.Canonical

instance (U S D : Finset ℕ) (t : Core) : Decidable (Matches U S D t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Exhaustive finite search space, with height at most `fuel`.
This definition is independent of the profile-specific recurrence. -/
def boundedCores (L R : Finset ℕ) : ℕ → Finset Core
  | 0 => ∅
  | n + 1 => L.image leaf ∪
      (R ×ˢ boundedCores L R n).image (fun p => mark p.1 p.2) ∪
      (boundedCores L R n ×ˢ boundedCores L R n).image (fun p => fork p.1 p.2)

/-- Height, used only to bound the independently specified search space. -/
def height : Core → ℕ
  | leaf _ => 1
  | mark _ t => height t + 1
  | fork t u => max (height t) (height u) + 1

/-- Independent specification of the finite set to be counted. -/
def objects (U S D : Finset ℕ) : Finset Core :=
  (boundedCores U (S ∪ D) (2 * U.card + S.card + 2 * D.card)).filter (Matches U S D)

/-- Exact count of canonical marked cores, not defined through a counting recurrence. -/
def count (U S D : Finset ℕ) : ℕ := (objects U S D).card

end Core
end OneComponentNormal
