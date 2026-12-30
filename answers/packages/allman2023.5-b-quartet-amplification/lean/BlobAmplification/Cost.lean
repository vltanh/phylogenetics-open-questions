module

public import BlobAmplification.Sharp

@[expose] public section

namespace BlobAmplification

variable {α : Type*} [DecidableEq α]

/-- `thm:solve` Total seed count bounds scalar scans on a family of processed quartets. -/
theorem sparse_scan_bound (U : Finset α) (T : Table α)
    (seeds processed : Finset (Finset α))
    (hs : seeds ⊆ quartets U) (hp : processed ⊆ closure U T seeds) :
    scanBound seeds processed ≤ 16 * seeds.card * (seeds.card + 3).choose 4 := by
  have hfour : ∀ q ∈ seeds, q.card = 4 := by
    intro q hq
    exact (Finset.mem_powersetCard.mp (hs hq)).2
  have hactive := activeTaxa_card_bound seeds hfour
  have hprocessed : processed.card ≤ (seeds.card + 3).choose 4 :=
    (Finset.card_le_card hp).trans (closure_card_bound U T seeds hs)
  have hmul := Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 hactive) hprocessed
  unfold scanBound
  nlinarith

end BlobAmplification
