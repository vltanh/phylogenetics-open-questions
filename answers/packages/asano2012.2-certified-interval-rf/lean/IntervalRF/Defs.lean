module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Filter

@[expose] public section

/-!
Exact cluster comparison across two leaf numberings. An interval has inclusive
natural-number endpoints. The leaf numbering is a bijection with `Fin n`; empty
intervals are harmless. Distances retain cluster multiplicities.
-/
namespace IntervalRF

open Finset

abbrev Interval := ℕ × ℕ

/-- A leaf lies in an interval when its numbered position lies between its endpoints. -/
def block {α : Type*} [Fintype α] (position : α → ℕ) (I : Interval) : Finset α :=
  Finset.univ.filter fun x => I.1 ≤ position x ∧ position x ≤ I.2

/-- The cluster encoded by an interval family in one leaf order. -/
def cluster {α : Type*} [Fintype α] [DecidableEq α]
    (position : α → ℕ) (intervals : Finset Interval) : Finset α :=
  intervals.biUnion (block position)

/-- Normalized interval lists give pairwise disjoint leaf sets. -/
def DisjointBlocks {α : Type*} [Fintype α]
    (position : α → ℕ) (intervals : Finset Interval) : Prop :=
  (intervals : Set Interval).PairwiseDisjoint (block position)

/-- An exact orthogonal range count on the point set `(p x, q x)`. -/
def rectangleCount {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℕ) (I J : Interval) : ℕ :=
  ((block p I) ∩ (block q J)).card

/-- Number of leaves shared by two encoded clusters, expressed using range counts. -/
def overlap {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℕ) (A B : Finset Interval) : ℕ :=
  ∑ I ∈ A, ∑ J ∈ B, rectangleCount p q I J

/-- Exact equality certificate; the range counts are not hash values. -/
def EqualityCertificate {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℕ) (A B : Finset Interval) : Prop :=
  overlap p q A B = (cluster p A).card ∧
  overlap p q A B = (cluster q B).card

instance equalityCertificateDecidable {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℕ) (A B : Finset Interval) : Decidable (EqualityCertificate p q A B) :=
  inferInstanceAs (Decidable (overlap p q A B = (cluster p A).card ∧
    overlap p q A B = (cluster q B).card))

/-- Twice the multiset Robinson--Foulds distance. Half-integer distances are retained. -/
def rfTwice {α : Type*} [DecidableEq α] (A B : Multiset α) : ℕ :=
  (A - B).card + (B - A).card

/-- A matching key may encode any efficiently computed fingerprint. -/
def CollisionFreeOn {α β : Type*} (key : α → β) (support : Set α) : Prop :=
  Set.InjOn key support

/-- One representative per key bucket gives a linear number of exact checks. -/
def RepresentativesCertified {α β : Type*} (key : α → β)
    (representative : β → α) (support : Set α) : Prop :=
  ∀ x ∈ support, x = representative (key x)

end IntervalRF
