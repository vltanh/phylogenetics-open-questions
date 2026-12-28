module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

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

def Profile (U : Finset ℕ) (M : Multiset ℕ) (t : Core) : Prop :=
  t.leaves = U.val ∧ t.marks = M ∧ t.Normal ∧ t.Canonical

instance (U : Finset ℕ) (M : Multiset ℕ) (t : Core) : Decidable (Profile U M t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Independent exhaustive specification, with no recurrence in its definition. -/
def profileObjects (U : Finset ℕ) (M : Multiset ℕ) : Finset Core :=
  (boundedCores U M.toFinset (2 * U.card + M.card)).filter (Profile U M)

def profileCount (U : Finset ℕ) (M : Multiset ℕ) : ℕ := (profileObjects U M).card

/-- A normal root mark must be the sole occurrence of its label. -/
def singleMarks (M : Multiset ℕ) : Finset ℕ := M.toFinset.filter (fun x => M.count x = 1)

/-- Ordered proper leaf splits.  The left side contains the least ordinary label. -/
def leafSplits (U : Finset ℕ) : Finset (Finset ℕ) :=
  U.powerset.filter (fun A => (U \ A).Nonempty ∧ ∃ a ∈ A, ∀ b ∈ U \ A, a < b)

/-- Distinct submultisets: equal occurrences are not spuriously distinguished. -/
def markSplits (M : Multiset ℕ) : Finset (Multiset ℕ) := M.powerset.toFinset

def rootLeaves (U : Finset ℕ) (M : Multiset ℕ) : Finset Core :=
  (U.filter (fun x => U = {x} ∧ M = 0)).image leaf

def rootMarks (U : Finset ℕ) (M : Multiset ℕ) : Finset Core :=
  (singleMarks M).biUnion (fun x => (profileObjects U (M.erase x)).image (mark x))

def rootForks (U : Finset ℕ) (M : Multiset ℕ) : Finset Core :=
  (leafSplits U ×ˢ markSplits M).biUnion (fun p =>
    (profileObjects p.1 p.2 ×ˢ profileObjects (U \ p.1) (M - p.2)).image
      (fun q => fork q.1 q.2))

/-- Arithmetic evaluator of the labelled recurrence.  Fuel only bounds recursion depth. -/
def countDP : ℕ → Finset ℕ → Multiset ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, U, M => (if U.card = 1 ∧ M = 0 then 1 else 0) +
      ∑ x ∈ singleMarks M, countDP n U (M.erase x) +
      ∑ p ∈ leafSplits U ×ˢ markSplits M,
        countDP n p.1 p.2 * countDP n (U \ p.1) (M - p.2)

/-- A total exact-count algorithm for all completed profiles. -/
def exactCount (U D : Finset ℕ) : ℕ := countDP (2 * U.card + 2 * D.card) U (D.val + D.val)

/-- Independent set of all cores on a taxon set with exactly k reticulations. -/
def networkObjects (X : Finset ℕ) (k : ℕ) : Finset Core :=
  (X.powersetCard k).biUnion (fun D => objects (X \ D) ∅ D)

def networkCount (X : Finset ℕ) (k : ℕ) : ℕ := (networkObjects X k).card

/-- All-taxon arithmetic evaluator; no core terms are generated by this algorithm. -/
def networkCountDP (X : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ D ∈ X.powersetCard k, exactCount (X \ D) D

def scalarCount (o s d : ℕ) : ℕ :=
  count (Finset.range o) (Finset.range s)
    ((Finset.range d).map ⟨fun x => s + x, fun _ _ h => Nat.add_left_cancel h⟩)

def scalarStep (F : ℕ → ℕ → ℕ → ℕ) (o s d : ℕ) : ℕ :=
  (if o = 1 ∧ s = 0 ∧ d = 0 then 1 else 0) + s * F o (s - 1) d +
    ∑ a ∈ Finset.Ico 1 o, (o - 1).choose (a - 1) *
      (∑ b ∈ Finset.range (s + 1), s.choose b *
        (∑ l ∈ Finset.range (d + 1), d.choose l *
          (∑ r ∈ Finset.range (d - l + 1), (d - l).choose r *
            (F a (b + (d - l - r)) l * F (o - a) (s - b + (d - l - r)) r))))

def scalarDP : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, o, s, d => scalarStep (scalarDP fuel) o s d

def scalarNetworkCount (n k : ℕ) : ℕ :=
  n.choose k * scalarDP (2 * n) (n - k) 0 k

end OneComponentNormal.Core

/-! Statement-only Palomar challenge. Intentional proof placeholders below. -/

namespace OneComponentNormalChallenge

open OneComponentNormal OneComponentNormal.Core

open scoped BigOperators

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

theorem profileCount_recurrence (U : Finset ℕ) (M : Multiset ℕ) :
    profileCount U M = (if U.card = 1 ∧ M = 0 then 1 else 0) +
      ∑ x ∈ singleMarks M, profileCount U (M.erase x) +
      ∑ p ∈ leafSplits U ×ˢ markSplits M,
        profileCount p.1 p.2 * profileCount (U \ p.1) (M - p.2) := by
  sorry

theorem countDP_eq_profileCount (n : ℕ) (U : Finset ℕ) (M : Multiset ℕ)
    (h : 2 * U.card + M.card ≤ n) : countDP n U M = profileCount U M := by
  sorry

theorem exactCount_eq_count (U D : Finset ℕ) : exactCount U D = count U ∅ D := by
  sorry

theorem networkCountDP_correct (X : Finset ℕ) (k : ℕ) :
    networkCountDP X k = networkCount X k := by
  sorry

theorem count_eq_scalarCount (U S D : Finset ℕ) (hSD : Disjoint S D) :
    count U S D = scalarCount U.card S.card D.card := by
  sorry

theorem networkCount_eq_choose_mul (X : Finset ℕ) (k : ℕ) :
    networkCount X k = X.card.choose k * scalarCount (X.card - k) 0 k := by
  sorry

theorem scalarCount_recurrence (o s d : ℕ) :
    scalarCount o s d = scalarStep scalarCount o s d := by
  sorry

theorem scalarDP_eq_scalarCount (fuel o s d : ℕ)
    (hfuel : 2 * o + s + 2 * d ≤ fuel) :
    scalarDP fuel o s d = scalarCount o s d := by
  sorry

theorem scalarNetworkCount_correct (n k : ℕ) :
    scalarNetworkCount n k = networkCount (Finset.range n) k := by
  sorry

end OneComponentNormalChallenge
