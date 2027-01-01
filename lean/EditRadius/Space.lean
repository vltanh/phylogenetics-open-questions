module

public import EditRadius.Lists
public import EditRadius.EligibleCount

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem label_bound (W : Word) (r : ℕ) (K : Finset ℕ) :
    (labels W r K).card ≤ K.card * (2*(2*endMargin r+1)+1) := by
  unfold labels
  apply card_biUnion_le_card_mul
  intro k _
  refine (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ?_) 1)
  rw [two_mul (2*endMargin r+1)]
  exact (card_union_le ..).trans (Nat.add_le_add (around_count ..) (around_count ..))

/-- **Lemma 24** (`lem:templates`). Bound on the number of templates built from eligible segments. -/
theorem template_bound (W : Word) (r : ℕ) (K A : Finset ℕ) (hk : K.card ≤ segmentBound r) :
    (listsOf (slotsOf W r K A) r).card ≤ templateBound r A.card := by
  unfold templateBound
  refine (listsOf_size ..).trans (Nat.pow_le_pow_left (Nat.add_le_add_right ?_ 1) r)
  unfold slotsOf
  refine card_image_le.trans ?_
  rw [card_product, card_product, card_range]
  exact Nat.mul_le_mul ((label_bound W r K).trans (Nat.mul_le_mul_right _ hk))
    (Nat.mul_le_mul_left _ (listsOf_size ..))

theorem mobile_label {W : Word} {r : ℕ} {K : Finset ℕ} {k : ℕ} (hk : k ∈ K) :
    (true,k) ∈ labels W r K := by
  exact mem_biUnion.mpr ⟨k, hk, mem_insert_self ..⟩

theorem fixed_label {W : Word} {r : ℕ} {K : Finset ℕ} {k x y : ℕ} (hk : k ∈ K)
    (hy : y = edge W r k ∨ y = edge W r (k+1))
    (lo : x ≤ y+endMargin r) (hi : y ≤ x+endMargin r) :
    (false,x) ∈ labels W r K := by
  refine mem_biUnion.mpr ⟨k, hk, mem_insert_of_mem (mem_image.mpr ⟨x, ?_, rfl⟩)⟩
  rcases hy with rfl | rfl
  · exact mem_union_left _ (near_mem lo hi)
  · exact mem_union_right _ (near_mem lo hi)

end EditRadius
