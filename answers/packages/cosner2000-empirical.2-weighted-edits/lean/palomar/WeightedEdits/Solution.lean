import WeightedEdits.Defs

open WeightedEdits

namespace WeightedEditsChallenge

theorem transposition_three_reversals (A B : List ℤ) :
    invert (invert A ++ invert B) = B ++ A := by
  simp [invert, List.map_reverse]

theorem inverted_transposition_two_reversals (A B : List ℤ) :
    invert (A ++ invert B) = B ++ invert A := by
  simp [invert, List.map_reverse]

theorem revrev_two_inverted_transpositions (A B : List ℤ) :
    swapInvertLeft (swapInvertLeft (A,B)) = (invert A, invert B) := by
  rfl

theorem cheap_transposition_mixed_bound (b : ℕ) (t s : ℚ)
    (hb : 0 < b) (ht : 0 < t) (hs : t ≤ s) :
    ((b : ℚ) + 1) * t + s ≤ 5 * (((ceilThird b : ℚ) - 1) * t + s) := by
  have ceil : (b:ℚ) + 2 ≤ 5 * (ceilThird b : ℚ) := by
    exact_mod_cast (show b + 2 ≤ 5 * ceilThird b by unfold ceilThird; omega)
  nlinarith [mul_le_mul_of_nonneg_right ceil ht.le]

theorem empirical_reweighting (nr nt ni : ℕ) :
    independentCost 1 2 2 nr nt ni ≤ independentCost 1 (21/10) (21/10) nr nt ni ∧
    independentCost 1 (21/10) (21/10) nr nt ni ≤ (21/20) * independentCost 1 2 2 nr nt ni := by
  unfold independentCost
  constructor <;> linarith [Nat.cast_nonneg (α := ℚ) nr, Nat.cast_nonneg (α := ℚ) nt,
    Nat.cast_nonneg (α := ℚ) ni]


theorem cheap_transposition_negative_bound (b : ℕ) (t s : ℚ)
    (hb : 2 ≤ b) (ht : 0 < t) (hs : t ≤ s) :
    ((b : ℚ) - 1) * t + 2 * s ≤ 4 * (((ceilThird b : ℚ) - 1) * t + s) := by
  have ceil : (b:ℚ) + 1 ≤ 4 * (ceilThird b : ℚ) := by
    exact_mod_cast (show b + 1 ≤ 4 * ceilThird b by unfold ceilThird; omega)
  nlinarith [mul_le_mul_of_nonneg_right ceil ht.le]

theorem three_block_coverage (a b c : List ℤ) (order : Fin 6) (x y z : Bool) :
    ∃ moves : List Exchange, moves.length ≤ 3 ∧
      moves.foldl exchange (a,b,c) =
        reorder (oriented x a) (oriented y b) (oriented z c) order := by
  have cancel (u : List ℤ) : invert (invert u) = u := by
    simp [invert, List.map_reverse]
  fin_cases order <;> cases x <;> cases y <;> cases z
  · refine ⟨[], by decide, ?_⟩
    simp [reorder, oriented]
  · refine ⟨[.abL, .bcR, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abR, .bcL, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcL, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.a_bcR, .a_bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .abL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .a_bcL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abR, .a_bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcL, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .abL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.ab_cR, .abR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .a_bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.a_bcL, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcL, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .bcL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcR, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.a_bcL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcL, .abR, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.ab_cL, .a_bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcL, .a_bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcR, .a_bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abR, .bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.a_bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abR, .bcL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcL, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcR, .abR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcL, .abR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abR, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.bcR, .abL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.bcL, .abL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abR, .a_bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .abL, .ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .bcL, .abR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .bcL, .abL], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.a_bcR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcR, .abR], by decide, ?_⟩
    simp [exchange, reorder, oriented, cancel]
  · refine ⟨[.abL, .ab_cR], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.ab_cL], by decide, ?_⟩
    simp [exchange, reorder, oriented]
  · refine ⟨[.abL, .bcR, .abL], by decide, ?_⟩
    simp [exchange, reorder, oriented]

end WeightedEditsChallenge
