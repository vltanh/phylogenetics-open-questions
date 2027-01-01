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
  exact mem_biUnion.mpr ⟨e, List.mem_toFinset.mpr he, near_mem h1 h2⟩

/-- **Lemma 23** (`lem:eligible`). Bound on the number of segments mentioned by at least half the rows. -/
theorem eligible_count {I : Type} [Fintype I] [Nonempty I] (W : Word) (r : ℕ)
    (z : I → List Event) (sz : ∀ i, (z i).length ≤ r) :
    (eligibleSegments W r z).card ≤ segmentBound r := by
  refine heavy_bound univ univ_nonempty (fun i => bySegment W r (z i))
    (r*(2*segmentReach r+1)) ?_ 2 _ (fun _ hk => (mem_filter.mp hk).2)
  intro i _
  unfold bySegment
  exact (card_biUnion_le_card_mul _ _ _ fun e _ => around_count ..).trans
    (Nat.mul_le_mul_right _ ((z i).toFinset_card_le.trans (sz i)))

theorem eligible_of_half {I : Type} [Fintype I] [Nonempty I] {W : Word} {r k : ℕ}
    {z : I → List Event} (h : Fintype.card I ≤
      2 * (univ.filter fun i => k ∈ bySegment W r (z i)).card) :
    k ∈ eligibleSegments W r z := by
  have pos := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le h)
  obtain ⟨i, hi⟩ := card_pos.mp pos
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_filter.mp hi⟩, by simpa using h⟩

end EditRadius
