import LSTMax.Small

namespace LSTMaxChallenge
open LSTMax

theorem score_le_bound (T : Block) : T.score ≤ bound T.taxa := by
  exact LSTMax.score_le_bound T

theorem score_eq_bound_iff (T : Block) :
    T.score = bound T.taxa ↔ T.isExtremalForm := by
  exact LSTMax.score_eq_bound_iff T

theorem near_maximal_obstructions (T : Block) (g : Nat)
    (h : bound T.taxa - T.score ≤ (g : Int)) :
    3 * T.waste + T.counts.squares + 9 * T.counts.triangles
      + 13 * T.counts.excess + 11 * T.counts.links ≤ 7 * g + 6 := by
  exact LSTMax.near_maximal_obstructions T g h

theorem extremal_residue (T : Block) (h : T.score = bound T.taxa) :
    3 * T.waste + T.counts.squares + (T.taxa + 1) % 7 = 6 := by
  exact LSTMax.extremal_residue T h

theorem maximum_and_characterization (n : Nat) (hn : 4 ≤ n) :
    (∀ T : Block, T.taxa = n → T.score ≤ bound n) ∧
    (witness n).taxa = n ∧ (witness n).score = bound n ∧
    (∀ T : Block, T.taxa = n →
      (T.score = bound n ↔
        T.goodCycles ∧ T.counts.links = 0 ∧ T.counts.ordinary = (n + 1) / 7)) := by
  exact LSTMax.maximum_and_characterization n hn

theorem three_taxa_iff (T : Block) :
    T.taxa = 3 ↔ T = .fork .leaf .leaf ∨ T = .cycle .leaf .leaf .nil := by
  exact LSTMax.three_taxa_iff T

theorem three_taxa_score (T : Block) (h : T.taxa = 3) : T.score = 1 := by
  exact LSTMax.three_taxa_score T h

end LSTMaxChallenge
