import GroupAffine.Defs

namespace GroupAffineChallenge

theorem projected_cost_ignores_double_gaps {α : Type} (sub : α → α → ℤ) (b a : ℕ)
    (mode : Mode) (cells : List (Option α × Option α)) :
    pairScore sub b a mode cells = pairScore sub b a mode (unsilenced cells) := by
  sorry

theorem exact_history_space {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (x : Coordinate k) (within : ∀ g, x g ≤ lengths profiles g) (history : List (Move k)) :
    (∃ moves, validFrom (lengths profiles) (zeroCoordinate k) moves ∧
      consume (zeroCoordinate k) moves = x ∧ liveHistory profiles x moves = history) ↔
    (∀ batch ∈ history, batch.Nonempty) ∧
      ∀ g, occurrences history g = (liveKeys profiles x g).card := by
  sorry

theorem exact_prefix_suffix_composition {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (headPath tailPath : List (Move k))
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (tailLegal : validFrom (lengths profiles) (consume (zeroCoordinate k) headPath) tailPath) :
    let x := consume (zeroCoordinate k) headPath
    totalTail profiles costs (zeroCoordinate k) [] (headPath ++ tailPath) =
      totalTail profiles costs (zeroCoordinate k) [] headPath +
        totalTail profiles costs x (liveHistory profiles x headPath) tailPath := by
  sorry

theorem profile_projection_preserves_cost {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (headPath tailPath : List (Move k))
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (headEnd : consume (zeroCoordinate k) headPath = x)
    (tailLegal : validFrom (lengths profiles) x tailPath) (g h : Fin k) :
    let history := liveHistory profiles x headPath
    groupedTail profiles costs x history tailPath g h =
      groupedTail profiles costs x (restrictMoves g h history) (restrictMoves g h tailPath) g h := by
  sorry

theorem profile_minima_bound_completion {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history tailPath : List (Move k))
    (lower : Fin k → Fin k → ℤ)
    (minimum : ∀ g h, g < h → IsProfileMinimum profiles costs x history g h (lower g h))
    (tailLegal : validFrom (lengths profiles) x tailPath)
    (complete : consume x tailPath = lengths profiles) :
    overGroups lower ≤ totalTail profiles costs x history tailPath := by
  sorry

theorem profile_bound_dominates_row_bound {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (history : List (Move k))
    (pairValues : Fin r → Fin r → ℤ) (groupValues : Fin k → Fin k → ℤ)
    (within : ∀ g, x g ≤ lengths profiles g)
    (rowMinimum : ∀ i j, profiles.owner i < profiles.owner j →
      IsRowMinimum profiles costs x history i j (pairValues i j))
    (groupMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs x history g h (groupValues g h)) :
    overGroups (sumRowsInPair profiles pairValues) ≤ overGroups groupValues := by
  sorry

theorem conditioned_profile_consistency {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (headPath : List (Move k)) (move : Move k) (x y : Coordinate k)
    (headLegal : validFrom (lengths profiles) (zeroCoordinate k) headPath)
    (headEnd : consume (zeroCoordinate k) headPath = x)
    (edgeLegal : validFrom (lengths profiles) x [move]) (edgeEnd : advance x move = y)
    (current future : Fin k → Fin k → ℤ)
    (currentMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs x (liveHistory profiles x headPath) g h (current g h))
    (futureMinimum : ∀ g h, g < h →
      IsProfileMinimum profiles costs y (liveHistory profiles y (headPath ++ [move])) g h
        (future g h)) :
    overGroups current ≤
      totalTail profiles costs x (liveHistory profiles x headPath) [move] + overGroups future := by
  sorry

theorem difference_at_first_visible_column {α : Type} (sub : α → α → ℤ) (b a : ℕ)
    (s t : Mode) (cells : List (Option α × Option α)) :
    pairScore sub b a s cells - pairScore sub b a t cells =
      (b : ℤ) * (continues t (firstMode cells) - continues s (firstMode cells)) := by
  sorry

theorem coordinate_grid_difference {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (s t tailPath : List (Move k))
    (within : ∀ g, x g ≤ lengths profiles g)
    (tailLegal : validFrom (lengths profiles) x tailPath) (g h : Fin k) :
    profileDifference profiles costs x s t tailPath g h =
      gridDifference profiles costs x s t tailPath g h := by
  sorry

theorem profile_margins_certify_dominance {α : Type} {k r : ℕ} (profiles : Profiles α k r)
    (costs : Affine α r) (x : Coordinate k) (s t tailPath : List (Move k))
    (prefixS prefixT : ℤ) (upper : Fin k → Fin k → ℤ)
    (tailLegal : validFrom (lengths profiles) x tailPath)
    (complete : consume x tailPath = lengths profiles)
    (margin : ∀ g h, g < h → IsProfileMargin profiles costs x s t g h (upper g h))
    (hDominates : prefixS + overGroups upper ≤ prefixT) :
    prefixS + totalTail profiles costs x s tailPath ≤ prefixT + totalTail profiles costs x t tailPath := by
  sorry

theorem two_profile_margin_is_exact {α : Type} {r : ℕ} (profiles : Profiles α 2 r)
    (costs : Affine α r) (x : Coordinate 2) (s t : List (Move 2)) (upper : ℤ)
    (margin : IsProfileMargin profiles costs x s t 0 1 upper) :
    IsGreatest { value | ∃ tailPath,
      validFrom (lengths profiles) x tailPath ∧ consume x tailPath = lengths profiles ∧
      value = totalTail profiles costs x s tailPath - totalTail profiles costs x t tailPath } upper := by
  sorry

end GroupAffineChallenge
