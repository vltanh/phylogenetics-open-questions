import AnchorTiles.Defs

open scoped BigOperators ENNReal NNReal

namespace AnchorTilesChallenge

noncomputable section

theorem pair_replay_append {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (left right : Path 2) (start : Coord 2) (mode : Mode) :
    let positionBefore := pairReplay model i j left start mode
    let suffix := pairReplay model i j right (left.foldl next start) positionBefore.1
    pairReplay model i j (left ++ right) start mode = (suffix.1, positionBefore.2 + suffix.2) := by
  sorry

theorem full_column_resets {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (position : Coord 2) (mode : Mode) :
    (pairStep model i j position (fun _ => true) mode).1 = .neutral := by
  sorry

theorem exact_two_tile_transfer {α : Type*} {size : ℕ} (model : Model α size)
    (cut : Coord size) (fits : ∀ i, cut i ≤ lengths model i) :
    let plan : Plan size := ⟨[cut], []⟩
    prefCost model plan =
      sInf { value | ∃ boundary : Modes size,
        value =
          tileMinimum model (fun _ => 0) cut (startModes size)
            (fun left => ∀ pair ∈ pairs size,
              (tileReplay model (fun _ => 0) (startModes size) left pair.1 pair.2).1 =
                boundary pair.1 pair.2) +
          tileMinimum model cut (lengths model) boundary (fun _ => True) } := by
  sorry

theorem rank_complement {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (q : Coord 2) (fits : q 0 ≤ lengths model i ∧ q 1 ≤ lengths model j) :
    avoidVertex model i j q =
      min
        (sInf { value | ∃ p : Coord 2, rank p = rank q ∧ p ≠ q ∧
          value = pairMinimum model i j (fun path => visits path p) })
        (pairMinimum model i j (fun path => avoidsRankByDiagonal path (rank q))) := by
  sorry

theorem match_complement {α : Type*} {size : ℕ} (model : Model α size) (i j : Fin size)
    (a b : ℕ) (left : 0 < a ∧ a ≤ lengths model i) (right : 0 < b ∧ b ≤ lengths model j) :
    avoidMatch model i j (pairCoord a b) =
      sInf { value | ∃ label : ℕ, label ≠ b ∧
        value = pairMinimum model i j (fun path => matchesLabel path a label) } := by
  sorry

theorem cut_projection_equivalence {size : ℕ} (rows : 2 ≤ size) (bounds : Coord size)
    (q : Coord size) (fits : ∀ i, q i ≤ bounds i) (path : Path size) (feasible : legal bounds path) :
    visits path q ↔ ∀ p ∈ pairs size, visits (project path p.1 p.2) (pairCoord (q p.1) (q p.2)) := by
  sorry

theorem cut_omission_bound {α : Type*} {size : ℕ} (rows : 2 ≤ size)
    (model : Model α size) (q : Coord size) (fits : ∀ i, q i ≤ lengths model i)
    (path : Path size) (feasible : legal (lengths model) path) (missed : ¬ visits path q) :
    pairLower model + cutPenalty model q ≤ wsp model path := by
  sorry

theorem anchor_omission_bound {α : Type*} {size : ℕ} (rows : 2 ≤ size)
    (model : Model α size) (p : Coord size) (fits : ∀ i, 0 < p i ∧ p i ≤ lengths model i)
    (path : Path size) (feasible : legal (lengths model) path) (missed : ¬ alignsColumn path p) :
    pairLower model + anchorPenalty model p ≤ wsp model path := by
  sorry

theorem plan_certificate {α : Type*} {size : ℕ} (rows : 2 ≤ size)
    (model : Model α size) (plan : Plan size) (valid : validPlan model plan)
    (winner : Path size) (feasible : legal (lengths model) winner) (inside : inPlan winner plan)
    (optimalInside : wsp model winner = prefCost model plan) :
    let u := wsp model winner
    let bound := outsideLower model plan
    min u bound ≤ freeCost model ∧ freeCost model ≤ u ∧
      (u ≤ bound → freeCost model = u) ∧
      (u < bound → ∀ path, legal (lengths model) path → wsp model path = freeCost model →
        inPlan path plan) ∧
      u - freeCost model ≤ u - bound := by
  sorry

end

end AnchorTilesChallenge
