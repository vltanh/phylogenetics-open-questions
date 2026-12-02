import ExactAMA.Defs

set_option autoImplicit false

noncomputable section

namespace ExactAMAChallenge

open ExactAMA

/-- Equation (1) compares the literal expected score and its all-gap baseline. -/
theorem gap_baseline {R : Type} [Fintype R] (row : R → ℕ) (rowCount : ℕ)
    (input : ℕ → List R) (p : R → R → ℝ) (gap : R → ℕ → ℝ) (factor : ℝ)
    (a : Alignment R) (hrow : ∀ u, row u < rowCount)
    (hlabels : ∀ i, (input i).Nodup) (ha : valid row input a) :
    matchScore row p a + gapScore row rowCount gap factor a =
      allGap row rowCount gap factor + matchScore row (amaIncrement row p gap factor) a := by
  sorry

/-- Projection and ordered concatenation do not change any within-block match. -/
theorem paired_after_concat {R : Type} (block : R → ℕ) (count : ℕ)
    (a : Alignment R) (u v : R) (h : ∀ r, block r < count) :
    paired (splitThenConcatenate block count a) u v ↔
      paired a u v ∧ block u = block v := by
  sorry

/-- Row order is preserved when the block ranks increase weakly along each input. -/
theorem concat_preserves_order {R : Type} (row block : R → ℕ) (count : ℕ)
    (input : ℕ → List R) (a : Alignment R) (h : ∀ r, block r < count)
    (ha : valid row input a) (hr : ∀ i, ((input i).map block).Pairwise (· ≤ ·)) :
    valid row input (splitThenConcatenate block count a) := by
  sorry

/-- Cross-block pairs have nonpositive increment, so removing them cannot hurt. -/
theorem split_score_ge {R : Type} [Fintype R] (row block : R → ℕ)
    (count : ℕ) (w : R → R → ℝ) (a : Alignment R)
    (h : ∀ r, block r < count)
    (hw : ∀ u v, row u < row v → block u ≠ block v → w u v ≤ 0) :
    matchScore row w a ≤ matchScore row w (splitThenConcatenate block count a) := by
  sorry

/-- This proves the forced identifications of the SCC step for any feasible ordering. -/
theorem strongly_connected_same_rank {C : Type} (arc : C → C → Prop)
    (rank : C → ℕ) (x y : C) (h : ∀ u v, arc u v → rank u ≤ rank v)
    (hxy : Relation.ReflTransGen arc x y) (hyx : Relation.ReflTransGen arc y x) :
    rank x = rank y := by
  sorry

/-- Theorem 2 applies this bound with U the sum of independent pairwise chain optima. -/
theorem omission_bound {A : Type} (kept removed : A → ℝ) (upper : ℝ)
    (opt reducedOpt : A)
    (hRemoved : ∀ a, removed a ≤ upper)
    (hScore : ∀ a, kept a + removed a ≤ kept opt + removed opt)
    (hKept : ∀ a, kept a ≤ kept reducedOpt) :
    0 ≤ (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ∧
      (kept opt + removed opt) - (kept reducedOpt + removed reducedOpt) ≤
        upper - removed reducedOpt := by
  sorry

/-- Higher direct false-match loss weakly decreases expected false pairs. -/
theorem false_pairs_monotone {A : Type} (tp fp : A → ℝ) (penalty1 penalty2 : ℝ)
    (a1 a2 : A) (hpenalty : penalty1 < penalty2)
    (h1 : ∀ a, tp a - penalty1 * fp a ≤ tp a1 - penalty1 * fp a1)
    (h2 : ∀ a, tp a - penalty2 * fp a ≤ tp a2 - penalty2 * fp a2) :
    fp a2 ≤ fp a1 := by
  sorry

/-- The contribution of a row pair to the one-residue hardness reduction. -/
theorem one_letter_mirkin (same : Bool) (truth : List Bool) (h : truth ≠ []) :
    oneLetterAMATerm same ((truth.filter id).length / (truth.length : ℝ)) =
      1 - (disagreements same truth : ℝ) / truth.length := by
  sorry

end ExactAMAChallenge
