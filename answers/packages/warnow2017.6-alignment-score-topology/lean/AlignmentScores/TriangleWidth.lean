module
public import AlignmentScores.Defs

@[expose] public noncomputable section
namespace AlignmentScoresProof
open AlignmentScores Finset

variable {n d : ℕ}

lemma paired_row_count (a : Placement n d) (i k : Fin n) :
    (∑ j : Fin d, (univ.filter fun t : Fin d => a.place i j = a.place k t).card) =
    ((univ.image (a.place i)) ∩ (univ.image (a.place k))).card := by
  have hi := (a.ordered i).injective
  have hk := (a.ordered k).injective
  let R := univ.image (a.place i)
  have h : ((univ.filter fun j => a.place k j ∈ R).image (a.place k)) =
      R ∩ univ.image (a.place k) := by
    ext w
    simp only [mem_inter,mem_image,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨hj,j,rfl⟩
    rintro ⟨hw,j,rfl⟩
    exact ⟨j,hw,rfl⟩
  have hf := sum_card_fiberwise_eq_card_filter univ R (a.place k)
  rw [← card_image_of_injective _ hk,h] at hf
  unfold R at hf
  rw [sum_image (hi.injOn)] at hf
  rw [← hf]
  exact sum_congr rfl fun j _ => congrArg card (filter_congr fun _ _ => eq_comm)

lemma paired_row_bounds (a : Placement n d) (i k : Fin n) :
    let m := ∑ j : Fin d, (univ.filter fun t : Fin d => a.place i j = a.place k t).card
    m ≤ d ∧ d ≤ m + (a.width - d) := by
  dsimp only
  rw [paired_row_count]
  let I := univ.image (a.place i)
  let K := univ.image (a.place k)
  have hi : I.card = d := by simp [I,card_image_of_injective _ (a.ordered i).injective]
  have hk : K.card = d := by simp [K,card_image_of_injective _ (a.ordered k).injective]
  have hc := card_union_add_card_inter I K
  have hw : (I ∪ K).card ≤ a.width := by simpa using card_le_univ (I ∪ K)
  change (I ∩ K).card ≤ d ∧ d ≤ (I ∩ K).card + (a.width - d)
  exact ⟨(card_le_card inter_subset_left).trans hi.le,by omega⟩

/-- Candidate pair counts from row overlaps (`thm:triangle`). -/
theorem candidate_bounds {n d : ℕ} (a : Placement n d) :
    candidatePairs a ≤ d * (PairIndex n).card ∧
    d * (PairIndex n).card ≤ candidatePairs a + (a.width-d) * (PairIndex n).card := by
  have hs (k : ℕ) : (∑ _q ∈ PairIndex n, k) = k * (PairIndex n).card := by simp [Nat.mul_comm]
  unfold candidatePairs
  rw [← hs d,← hs (a.width-d)]
  constructor
  · exact sum_le_sum fun q _ => (paired_row_bounds a q.1 q.2).1
  rw [← sum_add_distrib]
  exact sum_le_sum fun q _ => (paired_row_bounds a q.1 q.2).2

end AlignmentScoresProof
