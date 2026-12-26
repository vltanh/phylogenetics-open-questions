module

public import AffineProfiles.Model

@[expose] public section

namespace AffineProfiles

/-- Theorem 1. Optimize the score without starts to get the stated factor. -/
theorem extension_approx {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Profiles α ι κ) (costs : Costs α) (hP : CorrectWidths P)
    (hnonnegative : Nonnegative costs) («hλ» : 0 < costs.extension)
    (hw : ∀ i j, 0 ≤ P.weight i j) (x : List Move)
    (hx : endAt x = (P.widthA, P.widthB))
    (best : ∀ z, endAt z = (P.widthA, P.widthB) →
      score P {costs with initiation := 0} x ≤ score P {costs with initiation := 0} z)
    (y : List Move) (hy : endAt y = (P.widthA, P.widthB)) :
    costs.extension * score P costs x ≤
      (costs.extension + costs.initiation) * score P costs y := by
  -- Every gap run contains at least one gap column.
  sorry

/-- Theorem 2, completeness. The normal merge of a cut has cost 9M minus cut size. -/
theorem cut_cost {n : ℕ} (edges : Edges n) (h : SimpleWithoutIsolates edges)
    (cut : Fin n → Bool) :
    endAt (cutPath cut) = (2*n, 3*n) ∧
      score (graphProfiles edges) constantCosts (cutPath cut) =
        9 * (edges.card : ℝ) - (cutValue edges cut : ℝ) := by
  -- Project each edge row and compute the four endpoint scores.
  sorry

/-- Theorem 2, recovery. Every merge has a no-more-expensive normal merge. -/
theorem cut_recovery {n : ℕ} (edges : Edges n) (h : SimpleWithoutIsolates edges)
    (steps : List Move) (valid : endAt steps = (2*n, 3*n)) :
    ∃ cut : Fin n → Bool,
      score (graphProfiles edges) constantCosts (cutPath cut) ≤
        score (graphProfiles edges) constantCosts steps := by
  -- Guard rows force matching dummy columns, then coalesce adjacent opposite moves.
  sorry

/-- Theorem 3. At equal locations, equal retained suffixes give equal cost increments. -/
theorem suffix_sufficient {α ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Profiles α ι κ) (hP : CorrectWidths P) (costs : Costs α)
    (W : ℕ) (hW : ∀ i j, P.weight i j ≠ 0 →
      longestGap (P.left i) + longestGap (P.right j) < W)
    (x y : List Move) (move : Move) (same : endAt x = endAt y)
    (hist : suffix W x = suffix W y)
    (bounds : (endAt (x ++ [move])).1 ≤ P.widthA ∧
      (endAt (x ++ [move])).2 ≤ P.widthB) :
    score P costs (x ++ [move]) - score P costs x =
      score P costs (y ++ [move]) - score P costs y := by
  -- No positive-weight row pair hides W consecutive output columns.
  sorry

end AffineProfiles
