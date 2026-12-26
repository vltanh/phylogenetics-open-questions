module

public import IntervalRF.Algorithm

@[expose] public section

namespace IntervalRF

open Finset

variable {α G : Type*} [Fintype α] [DecidableEq α]
variable [AddCommGroup G] [DecidableEq G]

/-- Distinct decoded input clusters; the number of occurrences may be larger. -/
def trialSupport (rows : List (EncodedCluster α)) : Finset (Finset α) :=
  (rows.map EncodedCluster.decode).toFinset

theorem checker_eq_true_iff_not_bad [Fintype G]
    (rows : List (EncodedCluster α)) (w : α → G) :
    certificateChecker rows w = true ↔ w ∉ badSeeds (G := G) (trialSupport rows) := by
  rw [checker_accepts_iff, not_mem_badSeeds_iff]
  simp only [Set.InjOn, trialSupport, Finset.mem_coe, List.mem_toFinset,
    Set.mem_ofPred_eq]

/-- The seeds rejected by the actual executable checker. -/
def rejectedSeeds [Fintype G] (rows : List (EncodedCluster α)) : Finset (α → G) :=
  Finset.univ.filter fun w => certificateChecker rows w = false

theorem rejectedSeeds_eq_badSeeds [Fintype G] (rows : List (EncodedCluster α)) :
    rejectedSeeds (G := G) rows = badSeeds (G := G) (trialSupport rows) := by
  ext w
  simp only [rejectedSeeds, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Bool.eq_false_iff]
  simpa only [not_not] using not_congr (checker_eq_true_iff_not_bad rows w)

/-- The retry-tail count applies to rejection by the implemented checker itself. -/
theorem certified_retry_tail [Fintype G] (rows : List (EncodedCluster α)) (t : ℕ)
    (hq : 2 * ((trialSupport rows).card * (trialSupport rows).card) ≤ Fintype.card G) :
    2 ^ t * (rejectedSeeds (G := G) rows).card ^ t ≤ (Fintype.card (α → G)) ^ t := by
  rw [rejectedSeeds_eq_badSeeds]
  exact retry_tail_bound (trialSupport rows) t hq

end IntervalRF
