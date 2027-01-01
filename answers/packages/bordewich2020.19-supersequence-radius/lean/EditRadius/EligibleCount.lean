module

public import EditRadius.Densities
public import EditRadius.Visibility
public import EditRadius.Sizes

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem segment_mem {W : Word} {r k : ℕ} {s : List Event} {e : Event} (he : e ∈ s)
    (h1 : k ≤ tile W r e + segmentReach r) (h2 : tile W r e ≤ k+segmentReach r) :
    k ∈ bySegment W r s := by
  sorry

theorem eligible_count {I : Type} [Fintype I] [Nonempty I] (W : Word) (r : ℕ)
    (z : I → List Event) (sz : ∀ i, (z i).length ≤ r) :
    (eligibleSegments W r z).card ≤ segmentBound r := by
  sorry

theorem eligible_of_half {I : Type} [Fintype I] [Nonempty I] {W : Word} {r k : ℕ}
    {z : I → List Event} (h : Fintype.card I ≤
      2 * (univ.filter fun i => k ∈ bySegment W r (z i)).card) :
    k ∈ eligibleSegments W r z := by
  sorry

end EditRadius
