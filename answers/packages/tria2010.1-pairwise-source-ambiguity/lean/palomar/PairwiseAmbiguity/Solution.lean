import PairwiseAmbiguity.Defs

set_option autoImplicit false

namespace PairwiseAmbiguityChallenge

open PairwiseAmbiguity

/-- Equation (1), including the sharp supremum on the open pendant cube. -/
theorem sharp_raw_gap (scale b : ℝ) (hscale : 0 < scale) (hb : 0 < b ∧ b < 1) :
    (∀ a, Positive a b → hammingGap scale a b ≤ scale*b) ∧
    (∀ eps > 0, ∃ a, Positive a b ∧ scale*b-eps < hammingGap scale a b) := by
  sorry

/-- Lemma 1. The positive pair-fidelity image, with its strict inequalities. -/
theorem quartet_pair_image (r : PairVector) :
    Image .ab_cd r ↔ 0 < slack r ∧ r 1*r 4 = r 2*r 3 := by
  sorry

/-- Theorem 1 for the prescribed alternate split. The other split is a relabeling. -/
theorem prescribed_alternative (a : Fin 4 → ℝ) (b w : ℝ)
    (ha : Positive a b) (hw : 0 < w) (hbound : w < slack (fidelity .ab_cd a b)/8) :
    ∃ A B c d, Positive A c ∧ Positive B d ∧
      mix w (fidelity .ab_cd A c) (fidelity .ac_bd B d) = fidelity .ab_cd a b ∧
      fourth a < (1-w)*fourth A + w*fourth B := by
  sorry

/-- A single weight and a neighborhood usable with either alternative. -/
theorem overlapping_alternatives (a : Fin 4 → ℝ) (b : ℝ) (ha : Positive a b) :
    ∃ w eps : ℝ, 0 < w ∧ w < 1 ∧ 0 < eps ∧
      ∀ r, ‖r-fidelity .ab_cd a b‖ < eps →
        (∃ A B, Image .ab_cd A ∧ Image .ac_bd B ∧ mix w A B = r) ∧
        (∃ A C, Image .ab_cd A ∧ Image .ad_bc C ∧ mix w A C = r) := by
  sorry

/-- Grafting preserves pair equality throughout fixed attached subtrees. -/
theorem graft_equality {X : Type} (arm : X → Fin 4) (path : X → ℝ)
    (within : X → X → ℝ) (R U V : Fin 4 → Fin 4 → ℝ) (w : ℝ)
    (h : ∀ i j, i ≠ j → (1-w)*R i j + w*U i j = V i j) :
    ∀ i j, (1-w)*graft arm path within R i j + w*graft arm path within U i j =
      graft arm path within V i j := by
  sorry

/-- The testing consequence of Theorem 2, for arbitrary randomized tests on counts. -/
theorem aggregate_error_bounded_away_from_zero {X Q : Type}
    [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q] (hq : 2 ≤ Fintype.card Q)
    (p q : Site X Q → ℝ) (hp : FullLaw p) (hlaw : FullLaw q)
    (hmean : ∀ i j, means p i j = means q i j) :
    ∃ eta : ℝ, 0 < eta ∧ ∃ N : ℕ, ∀ m ≥ N,
      ∀ test : (X → X → ℕ) → ℝ,
        (∀ z, 0 ≤ test z ∧ test z ≤ 1) → eta ≤ testingError (m := m) p q test := by
  sorry

end PairwiseAmbiguityChallenge
