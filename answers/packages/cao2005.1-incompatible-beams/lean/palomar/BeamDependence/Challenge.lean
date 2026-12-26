module
public import BeamDependence.Defs

public section

namespace BeamDependenceChallenge
open BeamDependence

theorem source_pair_optima (idx : Fin 4) :
    let (i, j, expected, score, word, column) := sourceCases idx
    pairScore sourceScoring expected = score ∧
    (∀ A, optimalPair sourceScoring (baseRows i) (baseRows j) A ↔ A = expected) ∧
    (∀ b, maximalRun expected b ↔ b = ⟨word, column⟩) := by
  sorry

theorem kept_beams_order {k : ℕ} {A : Alignment k} {a b : Anchor k}
    (ha : a.word ≠ []) (hb : b.word ≠ []) (hd : disjointInRows a b)
    (hka : keeps A a) (hkb : keeps A b) :
    beforeEachRow a b ∨ beforeEachRow b a := by
  sorry

theorem strongest_unpadded (second all : Bool) (a : Anchor 4) :
    strongest baseRows sourceScoring
      (if second then (if all then secondPairs else secondPairs.take 1)
       else (if all then firstPairs else firstPairs.take 1)) 5 a ↔
    a = if second then lwBeam 0 else kqBeam 0 := by
  sorry

theorem incompatible_completions (n : ℕ) {A B : Alignment 4}
    (ha : keeps A (kqBeam n)) (hb : keeps B (lwBeam n)) : A ≠ B := by
  sorry

theorem padded_completions (n : ℕ) :
    (∃ A, validAlignment (paddedRows n) A ∧ keeps A (kqBeam n)) ∧
    (∃ B, validAlignment (paddedRows n) B ∧ keeps B (lwBeam n)) := by
  sorry

theorem stage_zero_changes_output (all : Bool) :
    (∃ a A, strongest baseRows sourceScoring (if all then firstPairs else firstPairs.take 1) 5 a ∧
      validAlignment baseRows A ∧ keeps A a) ∧
    (∃ b B, strongest baseRows sourceScoring (if all then secondPairs else secondPairs.take 1) 5 b ∧
      validAlignment baseRows B ∧ keeps B b) ∧
    (∀ a b : Anchor 4, ∀ A B,
      strongest baseRows sourceScoring (if all then firstPairs else firstPairs.take 1) 5 a →
      strongest baseRows sourceScoring (if all then secondPairs else secondPairs.take 1) 5 b →
      keeps A a → keeps B b → A ≠ B) := by
  sorry

end BeamDependenceChallenge
