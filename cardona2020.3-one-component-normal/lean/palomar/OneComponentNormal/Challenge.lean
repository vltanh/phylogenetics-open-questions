module

public import Mathlib.Data.Finset.Powerset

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

namespace OneComponentNormal.Core

open scoped BigOperators

def chain : List ℕ → ℕ → Core
  | [], a => leaf a
  | r :: rs, a => mark r (chain rs a)

inductive Above : Core → ℕ → ℕ → Prop
  | top (r s : ℕ) (t : Core) (hs : s ∈ t.marks) : Above (mark r t) r s
  | downMark (x : ℕ) {r s : ℕ} {t : Core} : Above t r s → Above (mark x t) r s
  | left {r s : ℕ} {t u : Core} : Above t r s → Above (fork t u) r s
  | right {r s : ℕ} {t u : Core} : Above u r s → Above (fork t u) r s

def extremalCount (X : Finset ℕ) : ℕ :=
  ((X.powersetCard 2).biUnion (fun U => objects U ∅ (X \ U))).card

end OneComponentNormal.Core

/-! Statement-only Palomar challenge. Intentional proof placeholders below. -/

namespace OneComponentNormalChallenge

open OneComponentNormal OneComponentNormal.Core

theorem normal_iff_no_comparable_equal_marks (t : Core) :
    t.Normal ↔ ∀ r, ¬ Above t r r := by
  sorry

theorem canonical_iso_iff_eq {t u : Core} (ht : t.Canonical) (hu : u.Canonical) :
    Iso t u ↔ t = u := by
  sorry

theorem unique_canonical_representative {t : Core} (h : t.leaves.Nodup) :
    ∃! u : Core, u.Canonical ∧ Iso t u := by
  sorry

theorem mem_objects_iff (U S D : Finset ℕ) (t : Core) :
    t ∈ objects U S D ↔ Matches U S D t := by
  sorry

theorem exists_chain_of_one_leaf {t : Core} (h : t.leaves.card = 1) :
    ∃ rs a, t = chain rs a := by
  sorry

theorem two_leaves_le_of_reticulation {U D : Finset ℕ} {t : Core}
    (hD : D.Nonempty) (h : Matches U ∅ D t) : 2 ≤ U.card := by
  sorry

theorem matches_two_leaves_unique (a b : ℕ) (hab : a < b) (D : Finset ℕ) (t : Core) :
    Matches {a, b} ∅ D t ↔
      ∃! p : List ℕ × List ℕ, (p.1 : Multiset ℕ) = D.val ∧
        (p.2 : Multiset ℕ) = D.val ∧ t = fork (chain p.1 a) (chain p.2 b) := by
  sorry

theorem count_two_leaves (U D : Finset ℕ) (hU : U.card = 2) :
    count U ∅ D = D.card.factorial ^ 2 := by
  sorry

theorem extremal_count_formula (X : Finset ℕ) :
    extremalCount X = X.card.choose 2 * (X.card - 2).factorial ^ 2 := by
  sorry

end OneComponentNormalChallenge
