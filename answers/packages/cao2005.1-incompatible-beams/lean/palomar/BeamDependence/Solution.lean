import BeamDependence.Results

namespace BeamDependenceChallenge

open BeamDependence

theorem source_pair_optima :
    ∀ (i j : Fin 4) (expected : PairAlignment) (value : ℤ) (word : List Char) (column : ℕ),
      (i, j, expected, value, word, column) ∈ [
        (0, 1, paddedPairColumns "AAKQLWAA" "LWKQCCCC", -14, "KQ".toList, 2),
        (0, 2, paddedPairColumns "AAKQLWAA" "GGGGLWKQ", -14, "LW".toList, 4),
        (2, 3, paddedPairColumns "--------GGGGLWKQ" "CCCCKQLWGGGG----", -4, "GGGG".toList, 8),
        (1, 3, paddedPairColumns "LWKQCCCC--------" "----CCCCKQLWGGGG", -4, "CCCC".toList, 4)] →
        pairScore sourceScoring expected = value ∧
        (∀ A, optimalPair sourceScoring (baseRows i) (baseRows j) A ↔ A = expected) ∧
        (∀ b, maximalRun expected b ↔ b.word = word ∧ b.column = column) := by
  exact @BeamDependence.source_pair_optima

theorem full_beam_compatibility {k : ℕ} (hk : 0 < k) (rows : Rows k) (B : List (Anchor k))
    (hvalid : ∀ i : Fin B.length, validAnchor rows (B.get i))
    (hdisjoint : ∀ i j : Fin B.length, i ≠ j → disjointInRows (B.get i) (B.get j)) :
    (∃ A, validAlignment rows A ∧ ∀ i : Fin B.length, keeps A (B.get i)) ↔
    ∀ i j : Fin B.length, i ≠ j → beforeEachRow (B.get i) (B.get j) ∨
      beforeEachRow (B.get j) (B.get i) := by
  exact @BeamDependence.full_beam_compatibility

theorem strongest_sources (scoring : Scoring) (hs : scoreRange scoring) (n : ℕ) (twoPairs : Bool) :
    (∀ a, strongest (paddedRows n) scoring
      (if twoPairs then firstPairs else firstPairs.take 1) 5 a ↔ a = kqBeam n) ∧
    (∀ a, strongest (paddedRows n) scoring
      (if twoPairs then secondPairs else secondPairs.take 1) 5 a ↔ a = lwBeam n) := by
  exact @BeamDependence.strongest_sources

theorem incompatible_completions (n : ℕ) :
    (∃ A, validAlignment (paddedRows n) A ∧ keeps A (kqBeam n)) ∧
    (∃ B, validAlignment (paddedRows n) B ∧ keeps B (lwBeam n)) ∧
    (∀ A B, validAlignment (paddedRows n) A → validAlignment (paddedRows n) B →
      keeps A (kqBeam n) → keeps B (lwBeam n) → A ≠ B) := by
  exact @BeamDependence.incompatible_completions

end BeamDependenceChallenge
