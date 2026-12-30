module

public import Bicomb.Model

@[expose] public noncomputable section

namespace Bicomb

open scoped Classical BigOperators

private theorem read_arms (left right : List ℕ) :
    ((markedWord left right).takeWhile Option.isSome).filterMap id = left ∧
      ((((markedWord left right).dropWhile Option.isSome).drop 1).filterMap id).reverse =
        right := by
  induction left with
  | nil =>
    simp [markedWord, List.filterMap_map]
  | cons a left ih =>
    simp [markedWord, List.filterMap_map]

theorem tree_markedWord (left right : List ℕ) :
    tree (markedWord left right) = arms left right := by
  unfold tree arms
  rw [(read_arms left right).1, (read_arms left right).2]

theorem proper_clade_iff (left right : List ℕ) (C : Labels) (hc : 2 ≤ C.card)
    (hproper : C ≠ left.toFinset ∪ right.toFinset) :
    C ∈ tree (markedWord left right) ↔
      (∃ k, 2 ≤ k ∧ k ≤ left.length ∧ (left.take k).toFinset = C) ∨
      (∃ k, 2 ≤ k ∧ k ≤ right.length ∧ (right.take k).toFinset = C) := by
  have singleton_ne (i : ℕ) : ({i} : Labels) ≠ C := by
    intro h
    rw [← h, Finset.card_singleton] at hc
    omega
  rw [tree_markedWord]
  simp [arms, fork, comb, hproper, Finset.mem_image, singleton_ne, Finset.mem_Icc,
    and_assoc]

theorem clade_at_ends (left right : List ℕ) (C : Labels) (hc : 2 ≤ C.card)
    (hproper : C ≠ left.toFinset ∪ right.toFinset)
    (hleft : left.Nodup) (hright : right.Nodup) :
    C ∈ tree (markedWord left right) ↔
      (C.card ≤ left.length ∧ (left.take C.card).toFinset = C) ∨
      (C.card ≤ right.length ∧ (right.take C.card).toFinset = C) := by
  have arm (xs : List ℕ) (hx : xs.Nodup) :
      (∃ k, 2 ≤ k ∧ k ≤ xs.length ∧ (xs.take k).toFinset = C) ↔
        C.card ≤ xs.length ∧ (xs.take C.card).toFinset = C := by
    constructor
    · rintro ⟨k, _, hle, heq⟩
      have hk : C.card = k := by
        rw [← heq, List.toFinset_card_of_nodup (hx.sublist (List.take_sublist k xs)),
          List.length_take, min_eq_left hle]
      simpa [hk] using And.intro hle heq
    · exact fun ⟨h, heq⟩ => ⟨C.card, hc, h, heq⟩
  rw [proper_clade_iff left right C hc hproper, arm left hleft, arm right hright]

theorem placement_counts (s c : ℕ) (hc : 0 < c) :
    endPlacements s c ⊆ placements s c ∧
      (endPlacements s c).card = 2 ∧ (placements s c).card = (s+c+1).choose c := by
  have hfinal : (finalPositions s c).card = c := by
    rw [finalPositions, Finset.card_image_of_injective _ (by
      intro a b h
      change s + 1 + a = s + 1 + b at h
      omega), Finset.card_range]
  have hne : Finset.range c ≠ finalPositions s c := by
    intro h
    have hz : 0 ∈ Finset.range c := Finset.mem_range.mpr hc
    rw [h, finalPositions, Finset.mem_image] at hz
    obtain ⟨i, _, hi⟩ := hz
    omega
  refine ⟨?_, by simp [endPlacements, hne], by simp [placements, Finset.card_powersetCard]⟩
  intro xs hx
  rw [placements, Finset.mem_powersetCard]
  rcases Finset.mem_insert.mp hx with h | h
  · subst xs
    exact ⟨Finset.range_mono (by omega), Finset.card_range _⟩
  · rw [Finset.mem_singleton] at h
    subst xs
    refine ⟨?_, hfinal⟩
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_range] at hj ⊢
    omega

/-- Uniform insertion of deletion locations and of the internal group order. -/
theorem deletion_fraction (s c : ℕ) (hc : 0 < c) :
    ((endPlacements s c).card * c.factorial : ℕ) /
      (((placements s c).card * c.factorial : ℕ) : ℝ) =
        2 / ((s+c+1).choose c : ℝ) := by
  obtain ⟨_, hf, ht⟩ := placement_counts s c hc
  rw [hf, ht, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_div_mul_right _ _ (by exact_mod_cast (Nat.factorial_ne_zero c))]

end Bicomb
