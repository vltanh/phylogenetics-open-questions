import BlockAStar.Challenge

namespace BlockAStarChallenge

open BlockAStar

variable {k : ℕ} {α : Type} [DecidableEq α]

theorem corridor_iff (m : Model k α) (phase : ℕ) (hphase : phase ≤ m.bands.length)
    (lo hi p : Position k) (hlo : LowerEnds m phase lo) (hhi : UpperStarts m phase hi) :
    InCorridor m phase p ↔ ∀ i, lo i ≤ p i ∧ p i ≤ hi i := by
  sorry

theorem last_residue_mode (cols : List (Column k α)) (i h : Fin k) :
    mode (lastResidue cols i) (lastResidue cols h) = lastPairMode cols i h := by
  sorry

theorem alignment_path_equivalence (m : Model k α) (hm : Valid m)
    (cols : List (Column k α)) :
    (Reads m cols ∧ Witness m cols) ↔
      ∃ t, Terminal m t ∧ Path m Origin t cols := by
  sorry

theorem layer_state_bound (m : Model k α) (hm : Valid m) (phase : ℕ)
    (lo hi : Position k) (hlo : LowerEnds m phase lo) (hhi : UpperStarts m phase hi) :
    let r := layerWidth lo hi
    let vertices := {s : State k | s.phase = phase ∧ InCorridor m s.phase s.pos ∧
      ∃ cols, Path m Origin s cols}
    vertices.Finite ∧ vertices.ncard ≤ 2^r * (r+1)^r := by
  sorry

theorem pair_bound_consistent (m : Model k α) (hm : Valid m) (s t : State k)
    (cols : List (Column k α)) (edge : Step m s t cols) :
    pairBound m s ≤ Score m s cols + pairBound m t := by
  sorry

theorem pair_bound_admissible (m : Model k α) (hm : Valid m) (s t : State k)
    (cols : List (Column k α)) (path : Path m s t cols) (ending : Terminal m t) :
    pairBound m s ≤ Score m s cols := by
  sorry

theorem pair_bound_dominates (m : Model k α) (hm : Valid m) (s : State k)
    (hs : InCorridor m s.phase s.pos) :
    freePairBound m s ≤ pairBound m s := by
  sorry

theorem reduced_edge_nonnegative (m : Model k α) (hm : Valid m) (s t : State k)
    (cols : List (Column k α)) (edge : Step m s t cols) :
    0 ≤ Score m s cols + pairBound m t - pairBound m s := by
  sorry

end BlockAStarChallenge
