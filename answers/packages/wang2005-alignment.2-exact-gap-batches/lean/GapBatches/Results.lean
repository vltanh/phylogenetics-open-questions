import GapBatches.Model

namespace GapBatchesChallenge
open GapBatches

variable {R C X : Type}

theorem relocation_preserves_row_word (d : ℕ) (a b c : List (Option X)) :
    (a ++ gapBlock d ++ b ++ c).filterMap id =
      (a ++ b ++ gapBlock d ++ c).filterMap id := by
  sorry

theorem clean_recipe_stays_valid (a : GapBatches.Matrix R C X) (q : Patch R C X)
    (reads : Set (R × C)) (spec : GapBatches.Matrix R C X → Option (Patch R C X))
    (dependency : ReadsOnly spec reads)
    (clean : ∀ r c, (r,c) ∈ reads → q r c = none) :
    spec (applyPatch a q) = spec a := by
  sorry

variable [Fintype R] [Fintype C] [LinearOrder R]

theorem batch_numerator (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (ps : List (Patch R C X)) (compatible : ps.Pairwise DisjointWrites) :
    gain f a (merged ps) = (ps.map (gain f a)).sum + sumMixed f a ps := by
  sorry

theorem refresh_gain (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (p : Patch R C X) (qs : List (Patch R C X))
    (compatible : qs.Pairwise DisjointWrites)
    (stableWrites : ∀ q ∈ qs, DisjointWrites p q) :
    gain f (applyPatch a (merged qs)) p =
      gain f a p + (qs.map (mixed f a p)).sum := by
  sorry

theorem disjoint_columns_add (f : PairScore R X) (a : GapBatches.Matrix R C X)
    (ps : List (Patch R C X)) (separated : ps.Pairwise DisjointColumns) :
    gain f a (merged ps) = (ps.map (gain f a)).sum := by
  sorry

theorem normalized_improvement (base gainValue oldLength newLength pairWeight : ℚ)
    (oldPositive : 0 < oldLength) (newPositive : 0 < newLength)
    (weightPositive : 0 < pairWeight) :
    base / (pairWeight * oldLength) < (base + gainValue) / (pairWeight * newLength) ↔
      base * (newLength - oldLength) < oldLength * gainValue := by
  sorry

theorem cut_pair_support (edge movedLeft movedRight : Bool) :
    pairMatches (cutLibrary edge) movedLeft movedRight =
      if edge = true ∧ movedLeft ≠ movedRight then 1 else 0 := by
  sorry

theorem cut_batch_score {n : ℕ} (edge : Fin n → Fin n → Bool) (moved : Fin n → Bool) :
    cutNumerator edge moved = cutSize edge moved := by
  sorry

theorem positive_singletons_negative_batch :
    regressionNumerator false false = 2 ∧
    regressionNumerator true false = 3 ∧
    regressionNumerator false true = 3 ∧
    regressionNumerator true true = 0 := by
  sorry

end GapBatchesChallenge
