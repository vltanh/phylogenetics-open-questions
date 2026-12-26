module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

-- BEGIN SHARED DEFINITIONS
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

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A shared random leaf weight gives an order-independent additive fingerprint. -/
def fingerprint (w : α → G) (A : Finset α) : G := ∑ x ∈ A, w x

/-- All seeds on which the two distinct clusters collide. -/
def collisionSeeds (A B : Finset α) : Finset (α → G) :=
  Finset.univ.filter fun w => fingerprint w A = fingerprint w B

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Ordered pairs of different clusters. Using ordered pairs avoids any parity convention. -/
def differentPairs (S : Finset (Finset α)) : Finset (Finset α × Finset α) :=
  (S ×ˢ S).filter fun pair => pair.1 ≠ pair.2

/-- A seed is bad when at least one pair of different input clusters collides. -/
def badSeeds (S : Finset (Finset α)) : Finset (α → G) :=
  (differentPairs S).biUnion fun pair => collisionSeeds pair.1 pair.2

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Prefix sets use a half-open right endpoint. -/
def below (p : α → ℕ) (r : ℕ) : Finset α := Finset.univ.filter fun x => p x < r

def prefixSum (p : α → ℕ) (w : α → G) (r : ℕ) : G := ∑ x ∈ below p r, w x

/-- An interval fingerprint needs two prefix lookups, even across different leaf orders. -/
def intervalFingerprint (p : α → ℕ) (w : α → G) (I : Interval) : G :=
  if I.1 ≤ I.2 then prefixSum p w (I.2 + 1) - prefixSum p w I.1 else 0

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]

/-- An encoded cluster carries the disjointness invariant required by range counting.
The positions need not be common among rows. -/
structure EncodedCluster (α : Type*) [Fintype α] where
  position : α → ℕ
  intervals : Finset Interval
  disjoint : DisjointBlocks position intervals

namespace EncodedCluster

def decode (r : EncodedCluster α) : Finset α := cluster r.position r.intervals

def empty : EncodedCluster α where
  position := fun _ => 0
  intervals := ∅
  disjoint := by simp [DisjointBlocks]

end EncodedCluster

variable [AddCommGroup G] [DecidableEq G]

def rowKey (w : α → G) (r : EncodedCluster α) : G := fingerprint w r.decode

/-- The executable specification chooses the first row in a key bucket.
The fast implementation forms all buckets in one sorting pass. -/
def firstRepresentative (rows : List (EncodedCluster α)) (w : α → G) (key : G) :
    EncodedCluster α :=
  (rows.find? fun r => decide (rowKey w r = key)).getD EncodedCluster.empty

/-- Verify one exact rectangle certificate per row against its bucket representative. -/
def certificateChecker (rows : List (EncodedCluster α)) (w : α → G) : Bool :=
  rows.all fun r =>
    let rep := firstRepresentative rows w (rowKey w r)
    decide (EqualityCertificate r.position rep.position r.intervals rep.intervals)

/-- One randomized trial, with rejection represented by `none`. -/
def certifiedTrial (A B : List (EncodedCluster α)) (w : α → G) : Option ℕ :=
  if certificateChecker (A ++ B) w then
    some (rfTwice ((A : Multiset (EncodedCluster α)).map (rowKey w))
      ((B : Multiset (EncodedCluster α)).map (rowKey w)))
  else none

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [DecidableEq G]

/-- Exact rectangle-query count for the executable checker specification. -/
def trialQueries (rows : List (EncodedCluster α)) (w : α → G) : ℕ :=
  (rows.map fun r => r.intervals.card *
    (firstRepresentative rows w (rowKey w r)).intervals.card).sum

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [DecidableEq G]

/-- Distinct decoded input clusters; the number of occurrences may be larger. -/
def trialSupport (rows : List (EncodedCluster α)) : Finset (Finset α) :=
  (rows.map EncodedCluster.decode).toFinset

end IntervalRF

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [DecidableEq G]

/-- The seeds rejected by the actual executable checker. -/
def rejectedSeeds [Fintype G] (rows : List (EncodedCluster α)) : Finset (α → G) :=
  Finset.univ.filter fun w => certificateChecker rows w = false

end IntervalRF

-- END SHARED DEFINITIONS

namespace IntervalRFChallenge

open IntervalRF Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem overlap_eq_inter_card (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    overlap p q A B = ((cluster p A) ∩ (cluster q B)).card := by
  sorry

theorem equality_certificate_iff (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    EqualityCertificate p q A B ↔ cluster p A = cluster q B := by
  sorry

theorem rectangle_query_count (A B : Finset Interval) :
    (A ×ˢ B).card = A.card * B.card := by
  sorry

theorem prefix_fingerprint_eq (p : α → ℕ) (w : α → G) (A : Finset Interval)
    (hA : DisjointBlocks p A) :
    (∑ I ∈ A, intervalFingerprint p w I) = fingerprint w (cluster p A) := by
  sorry

theorem checker_accepts_iff (rows : List (EncodedCluster α)) (w : α → G) :
    certificateChecker rows w = true ↔
      Set.InjOn (fingerprint w) {C | C ∈ rows.map EncodedCluster.decode} := by
  sorry

theorem certifiedTrial_sound (A B : List (EncodedCluster α)) (w : α → G) (d : ℕ)
    (h : certifiedTrial A B w = some d) :
    d = rfTwice ((A : Multiset (EncodedCluster α)).map EncodedCluster.decode)
      ((B : Multiset (EncodedCluster α)).map EncodedCluster.decode) := by
  sorry

theorem collision_seed_bound (A B : Finset α) (hne : A ≠ B) :
    (collisionSeeds (G := G) A B).card * Fintype.card G ≤ Fintype.card (α → G) := by
  sorry

theorem bad_seed_bound (S : Finset (Finset α)) :
    (badSeeds (G := G) S).card * Fintype.card G ≤
      S.card * S.card * Fintype.card (α → G) := by
  sorry

theorem at_most_half_bad (S : Finset (Finset α))
    (hq : 2 * (S.card * S.card) ≤ Fintype.card G) :
    2 * (badSeeds (G := G) S).card ≤ Fintype.card (α → G) := by
  sorry

omit [Fintype G] in
theorem certified_retry_tail [Fintype G] (rows : List (EncodedCluster α)) (t : ℕ)
    (hq : 2 * ((trialSupport rows).card * (trialSupport rows).card) ≤ Fintype.card G) :
    2 ^ t * (rejectedSeeds (G := G) rows).card ^ t ≤ (Fintype.card (α → G)) ^ t := by
  sorry

theorem trialQueries_bound (rows : List (EncodedCluster α)) (w : α → G) (s : ℕ)
    (hs : ∀ r ∈ rows, r.intervals.card ≤ s) :
    trialQueries rows w ≤ rows.length * (s * s) := by
  sorry

end IntervalRFChallenge
