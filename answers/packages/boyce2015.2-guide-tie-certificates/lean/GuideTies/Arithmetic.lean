import GuideTies.Defs

namespace GuideTies

open scoped BigOperators

lemma average_symm (d : Matrix) (A B : Block) :
    average d A B = average d B A := by
  have hs : (∑ i ∈ A, ∑ j ∈ B, d.entry i j) =
      ∑ j ∈ B, ∑ i ∈ A, d.entry j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    exact d.symmetric i j
  simp only [average, hs, mul_comm]

/-- The literal original-data mean satisfies the UPGMA weighted update. -/
theorem average_union_left (d : Matrix) (A B C : Block)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B) :
    average d (A ∪ B) C =
      ((A.card : ℚ) * average d A C + (B.card : ℚ) * average d B C) /
        ((A.card : ℚ) + (B.card : ℚ)) := by
  have a : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have c : (0 : ℚ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  have ab : (0 : ℚ) < (A.card : ℚ) + B.card := add_pos a b
  simp only [average, Finset.sum_union hAB,
    Finset.card_union_of_disjoint hAB, Nat.cast_add]
  field_simp [ne_of_gt a, ne_of_gt b, ne_of_gt c, ne_of_gt ab]
  <;> ring

lemma average_union_right (d : Matrix) (A B C : Block)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : Disjoint B C) :
    average d A (B ∪ C) =
      ((B.card : ℚ) * average d A B + (C.card : ℚ) * average d A C) /
        ((B.card : ℚ) + (C.card : ℚ)) := by
  rw [average_symm d A (B ∪ C), average_union_left d B C A hB hC hA hBC,
    average_symm d B A, average_symm d C A]

lemma lower_union_left (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hAB : Disjoint A B)
    (ha : m ≤ average d A C) (hb : m ≤ average d B C) :
    m ≤ average d (A ∪ B) C := by
  have a : (0 : ℚ) < A.card := by exact_mod_cast Finset.card_pos.mpr hA
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  rw [average_union_left d A B C hA hB hC hAB]
  apply (le_div_iff₀ (add_pos a b)).2
  have ha' := mul_le_mul_of_nonneg_left ha (le_of_lt a)
  have hb' := mul_le_mul_of_nonneg_left hb (le_of_lt b)
  nlinarith

lemma strict_union_right (d : Matrix) (A B C : Block) (m : ℚ)
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hBC : Disjoint B C)
    (hb : m < average d A B) (hc : m < average d A C) :
    m < average d A (B ∪ C) := by
  have b : (0 : ℚ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  have c : (0 : ℚ) < C.card := by exact_mod_cast Finset.card_pos.mpr hC
  rw [average_union_right d A B C hA hB hC hBC]
  apply (lt_div_iff₀ (add_pos b c)).2
  have hb' := mul_lt_mul_of_pos_left hb b
  have hc' := mul_lt_mul_of_pos_left hc c
  nlinarith

end GuideTies
