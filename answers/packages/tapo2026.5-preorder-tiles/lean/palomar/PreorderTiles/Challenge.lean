import PreorderTiles.Defs

open PreorderTiles

namespace PreorderTilesChallenge

theorem horizontal_interval_equivalence {k d : ℕ} (P : Spine k d)
    (j : Fin d) (x : Fin k) :
    NativeHorizontal P j x ↔ ExteriorIntervals P j x := by
  sorry

theorem packet_reordering_preserves {k : ℕ} (initial : Fin k → ℚ)
    (native arranged : List (Fin k × ℚ))
    (unique : (native.map Prod.fst).Nodup) (reordered : native.Perm arranged) :
    applyUpdates initial native = applyUpdates initial arranged := by
  sorry

theorem fragment_count_bound (intervals : List (List ℕ)) (minOccupancy : ℕ)
    (h : ∀ sizes ∈ intervals, ∀ width ∈ InteriorFragments sizes,
      minOccupancy ≤ width) :
    minOccupancy * fragmentCount intervals ≤
      touchedCount intervals + 2 * minOccupancy * intervals.length := by
  sorry

theorem row_or_column_line_lower_bound {r m B : ℕ} (hr : 0 < r) (hB : 0 < B)
    (line : Fin r × Fin r → Fin m) (capacity : ∀ l, lineCells line l ≤ B) :
    (∃ row, (r : ℝ) ≤ (rowIncidence line row : ℝ) * Real.sqrt B) ∨
    (∃ col, (r : ℝ) ≤ (colIncidence line col : ℝ) * Real.sqrt B) := by
  sorry

end PreorderTilesChallenge
