module

public import IntervalRF.Retry

@[expose] public section

namespace IntervalRFChallenge

open IntervalRF Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem overlap_eq_inter_card (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    overlap p q A B = ((cluster p A) ∩ (cluster q B)).card := by
  exact IntervalRF.overlap_eq_inter_card p q A B hA hB

theorem equality_certificate_iff (p q : α → ℕ) (A B : Finset Interval)
    (hA : DisjointBlocks p A) (hB : DisjointBlocks q B) :
    EqualityCertificate p q A B ↔ cluster p A = cluster q B := by
  exact IntervalRF.equality_certificate_iff p q A B hA hB

theorem rectangle_query_count (A B : Finset Interval) :
    (A ×ˢ B).card = A.card * B.card := by
  exact IntervalRF.rectangle_query_count A B

theorem prefix_fingerprint_eq (p : α → ℕ) (w : α → G) (A : Finset Interval)
    (hA : DisjointBlocks p A) :
    (∑ I ∈ A, intervalFingerprint p w I) = fingerprint w (cluster p A) := by
  exact IntervalRF.prefix_fingerprint_eq p w A hA

theorem checker_accepts_iff (rows : List (EncodedCluster α)) (w : α → G) :
    certificateChecker rows w = true ↔
      Set.InjOn (fingerprint w) {C | C ∈ rows.map EncodedCluster.decode} := by
  exact IntervalRF.checker_accepts_iff rows w

theorem certifiedTrial_sound (A B : List (EncodedCluster α)) (w : α → G) (d : ℕ)
    (h : certifiedTrial A B w = some d) :
    d = rfTwice ((A : Multiset (EncodedCluster α)).map EncodedCluster.decode)
      ((B : Multiset (EncodedCluster α)).map EncodedCluster.decode) := by
  exact IntervalRF.certifiedTrial_sound A B w d h

theorem collision_seed_bound (A B : Finset α) (hne : A ≠ B) :
    (collisionSeeds (G := G) A B).card * Fintype.card G ≤ Fintype.card (α → G) := by
  exact IntervalRF.collision_seed_bound A B hne

theorem bad_seed_bound (S : Finset (Finset α)) :
    (badSeeds (G := G) S).card * Fintype.card G ≤
      S.card * S.card * Fintype.card (α → G) := by
  exact IntervalRF.bad_seed_bound S

theorem at_most_half_bad (S : Finset (Finset α))
    (hq : 2 * (S.card * S.card) ≤ Fintype.card G) :
    2 * (badSeeds (G := G) S).card ≤ Fintype.card (α → G) := by
  exact IntervalRF.at_most_half_bad S hq

omit [Fintype G] in
theorem certified_retry_tail [Fintype G] (rows : List (EncodedCluster α)) (t : ℕ)
    (hq : 2 * ((trialSupport rows).card * (trialSupport rows).card) ≤ Fintype.card G) :
    2 ^ t * (rejectedSeeds (G := G) rows).card ^ t ≤ (Fintype.card (α → G)) ^ t := by
  exact IntervalRF.certified_retry_tail rows t hq

theorem trialQueries_bound (rows : List (EncodedCluster α)) (w : α → G) (s : ℕ)
    (hs : ∀ r ∈ rows, r.intervals.card ≤ s) :
    trialQueries rows w ≤ rows.length * (s * s) := by
  exact IntervalRF.trialQueries_bound rows w s hs

end IntervalRFChallenge
