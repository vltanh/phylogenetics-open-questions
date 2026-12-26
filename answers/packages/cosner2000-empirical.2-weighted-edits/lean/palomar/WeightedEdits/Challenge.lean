import WeightedEdits.Defs

open WeightedEdits

namespace WeightedEditsChallenge

theorem transposition_three_reversals (A B : List ℤ) :
    invert (invert A ++ invert B) = B ++ A := by
  sorry

theorem inverted_transposition_two_reversals (A B : List ℤ) :
    invert (A ++ invert B) = B ++ invert A := by
  sorry

theorem revrev_two_inverted_transpositions (A B : List ℤ) :
    swapInvertLeft (swapInvertLeft (A,B)) = (invert A, invert B) := by
  sorry

theorem cheap_transposition_mixed_bound (b : ℕ) (t s : ℚ)
    (hb : 0 < b) (ht : 0 < t) (hs : t ≤ s) :
    ((b : ℚ) + 1) * t + s ≤ 5 * (((ceilThird b : ℚ) - 1) * t + s) := by
  sorry

theorem empirical_reweighting (nr nt ni : ℕ) :
    independentCost 1 2 2 nr nt ni ≤ independentCost 1 (21/10) (21/10) nr nt ni ∧
    independentCost 1 (21/10) (21/10) nr nt ni ≤ (21/20) * independentCost 1 2 2 nr nt ni := by
  sorry


theorem cheap_transposition_negative_bound (b : ℕ) (t s : ℚ)
    (hb : 2 ≤ b) (ht : 0 < t) (hs : t ≤ s) :
    ((b : ℚ) - 1) * t + 2 * s ≤ 4 * (((ceilThird b : ℚ) - 1) * t + s) := by
  sorry

theorem three_block_coverage (a b c : List ℤ) (order : Fin 6) (x y z : Bool) :
    ∃ moves : List Exchange, moves.length ≤ 3 ∧
      moves.foldl exchange (a,b,c) =
        reorder (oriented x a) (oriented y b) (oriented z c) order := by
  sorry

end WeightedEditsChallenge
