module
public import FastMulRFS.Defs

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
variable {β : Type*} [DecidableEq β]

/-- Restricting splits cannot create more differences than existed before restriction. Formal part of `lem:influence`. -/
theorem image_sdiff_card_le (A B : Finset β) (f : β → β) :
    (A.image f \ B.image f).card ≤ (A \ B).card := by
  apply le_trans (Finset.card_le_card (show A.image f \ B.image f ⊆ (A \ B).image f from ?_))
    (Finset.card_image_le)
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨a,haA,rfl⟩ := Finset.mem_image.mp ha
  apply Finset.mem_image.mpr
  refine ⟨a, Finset.mem_sdiff.mpr ⟨haA,?_⟩,rfl⟩
  intro hab
  exact hb (Finset.mem_image.mpr ⟨a,hab,rfl⟩)

/-- At most one unit of score can be gained per novel restricted split. -/
theorem intersection_gain_le (A B H : Finset β) :
    (A ∩ H).card ≤ (B ∩ H).card + (A \ B).card := by
  apply le_trans (Finset.card_le_card (show A ∩ H ⊆ (B ∩ H) ∪ (A \ B) from ?_))
    (Finset.card_union_le _ _)
  intro x hx
  obtain ⟨ha,hh⟩ := Finset.mem_inter.mp hx
  by_cases hb : x ∈ B
  · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hb,hh⟩)
  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)

/-- Every family, regardless of copy counts or missing taxa, has bounded influence. Formal part of `lem:influence`. -/
theorem score_gain_le (A B : Finset β) (o : Observation β) :
    score B o ≤ score A o + (B \ A).card := by
  exact le_trans (intersection_gain_le (B.image o.project) (A.image o.project) o.splits)
    (Nat.add_le_add_left (image_sdiff_card_le B A o.project) _)

theorem sdiff_card_eq_of_card_eq (A B : Finset β) (h : A.card = B.card) :
    (A \ B).card = (B \ A).card := by
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at hB
  omega

theorem sdiff_pos_of_ne (A B : Finset β) (h : A.card = B.card) (hne : A ≠ B) :
    0 < (A \ B).card := by
  by_contra hn
  have hz : A \ B = ∅ := Finset.card_eq_zero.mp (by omega)
  have hsub : A ⊆ B := by
    intro x hx
    by_contra hnx
    have : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hx,hnx⟩
    simpa [hz] using this
  exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))

theorem compatible_score (A : Finset β) (o : Observation β) (h : Compatible A o) :
    score A o = o.splits.card := by
  unfold score
  rw [Finset.inter_eq_right.mpr h]

theorem compatible_gap_nonneg (A B : Finset β) (o : Observation β)
    (h : Compatible A o) : (0 : ℝ) ≤ score A o - score B o := by
  rw [compatible_score A o h]
  have hs : score B o ≤ o.splits.card := Finset.card_le_card Finset.inter_subset_right
  exact_mod_cast (show 0 ≤ (o.splits.card : ℤ) - score B o by omega)

theorem full_witness_compatible (A : Finset β) (o : Observation β)
    (h : FullWitness A o) : Compatible A o := by
  rcases h with ⟨hc,hs⟩
  change o.project = id at hc
  simp [Compatible,hc,hs]

theorem full_witness_gap (A B : Finset β) (o : Observation β)
    (h : FullWitness A o) :
    (score A o : ℝ) - score B o = (A \ B).card := by
  rcases h with ⟨hc,hs⟩
  have he := Finset.card_sdiff_add_card_inter A B
  simp only [Complete] at hc
  simp only [score,hc,Finset.image_id,hs,Finset.inter_self]
  rw [Finset.inter_comm B A]
  exact_mod_cast (show (A.card : ℤ) - (A ∩ B).card = (A \ B).card by omega)

/-- A complete compatible family exposes precisely the missing true splits it contains. -/
theorem complete_compatible_gap (A B : Finset β) (o : Observation β)
    (hc : Complete o) (hh : Compatible A o) :
    (score A o : ℝ) - score B o = ((A \ B) ∩ o.splits).card := by
  change o.project = id at hc
  have hsub : o.splits ⊆ A := by simpa only [Compatible,hc,Finset.image_id] using hh
  have he := Finset.card_sdiff_add_card_inter o.splits B
  have heq : o.splits \ B = (A \ B) ∩ o.splits := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    constructor
    · rintro ⟨hx,hb⟩; exact ⟨⟨hsub hx,hb⟩,hx⟩
    · rintro ⟨⟨_,hb⟩,hx⟩; exact ⟨hx,hb⟩
  rw [compatible_score A o hh]
  simp only [score,hc,Finset.image_id]
  rw [Finset.inter_comm B o.splits]
  rw [← heq]
  exact_mod_cast (show (o.splits.card : ℤ) - (o.splits ∩ B).card =
    (o.splits \ B).card by omega)

end FastMulRFS
