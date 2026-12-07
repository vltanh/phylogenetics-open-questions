module

public import SlicedMSA.Defs

public section

namespace SlicedMSAChallenge

open scoped BigOperators

theorem active_box_edge_cap {k : ℕ} (n : Grid k) (cuts : List (Grid k)) (ordered : chain n cuts)
    (box : Grid k × Grid k) (available : box ∈ boxPairs cuts)
    (q : Grid k) (move : Mask k) (here : inBox box q)
    (beforeCut : gridRank q < gridRank box.2) (moves : nonemptyMask move) :
    edgeBox cuts q (advance q move) ↔ ∀ i, advance q move i ≤ box.2 i := by
  sorry

theorem face_no_pruning {k : ℕ} (cuts : List (Grid k)) (q r : Grid k) (i j : Fin k)
    (inside : edgeBox cuts q r) :
    pairFace cuts i j (q i) (q j) ∧ pairFace cuts i j (r i) (r j) := by
  sorry

theorem score_preserves_boundary_mask {α : Type*} {k : ℕ} (m : Model α k) (q : Grid k)
    (incoming : Mask k) (left right : Path k) :
    scoreFrom m q incoming (left ++ right) =
      scoreFrom m q incoming left +
        scoreFrom m (endsAt q left) (left.getLast?.getD incoming) right := by
  sorry

theorem prefix_cost_le {α : Type*} {k : ℕ} (m : Model α k) (path : Path k) (i : ℕ) :
    score m (path.take i) ≤ score m path := by
  sorry

theorem cross_cut_example :
    validPath (lengths cutExample) (firstSide ++ lastSide) ∧
    visitsAll [pairCut] (firstSide ++ lastSide) ∧
    score cutExample (firstSide ++ lastSide) = 7 ∧
    score cutExample firstSide + scoreFrom cutExample pairCut (fun _ => true) lastSide = 12 := by
  sorry

theorem path_cut_equivalence {k : ℕ} (n : Grid k) (cuts : List (Grid k))
    (ordered : chain n cuts) (path : Path k) (complete : validPath n path) :
    visitsAll cuts path ↔ usesBoxEdges cuts path := by
  sorry

theorem nonnegative_incumbent_is_safe {α : Type*} {k : ℕ} (m : Model α k)
    (cuts : List (Grid k)) (ordered : chain (lengths m) cuts) (limit value : ℕ)
    (incumbent : Path k) (feasible : validPath (lengths m) incumbent)
    (cutsMet : visitsAll cuts incumbent) (bounds : score m incumbent ≤ limit) :
    best (score m) (fun path => validPath (lengths m) path ∧ visitsAll cuts path) value ↔
      best (score m) (fun path => validPath (lengths m) path ∧ usesBoxEdges cuts path ∧
        ∀ n, score m (path.take n) ≤ limit) value := by
  sorry

theorem face_row_interval {k : ℕ} (n : Grid k) (cuts : List (Grid k)) (ordered : chain n cuts)
    (boxes : (boxPairs cuts).length > 0) (i j : Fin k) (a : ℕ) (within : a ≤ n i) :
    ∃ lo hi : ℕ, lo ≤ hi ∧ ∀ b, pairFace cuts i j a b ↔ lo ≤ b ∧ b ≤ hi := by
  sorry

end SlicedMSAChallenge
