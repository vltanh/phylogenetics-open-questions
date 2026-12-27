import RefinementTrap.Defs

namespace RefinementTrap
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- 75 literal packed alignments, not an externally supplied finite catalogue. -/
theorem alignment_count : (Finset.univ.filter Packed).card = 75 := by decide

theorem neighborhood_count :
    (Finset.univ.filter (fun b => Packed b ∧ Move start b)).card = 27 := by decide

theorem neighborhood_pattern_count :
    ((Finset.univ.filter (fun b => Packed b ∧ Move start b)).image pattern).card = 13 := by
  decide

/-- Reversing the starting column order preserves the complete reachable pattern set. -/
theorem reversed_neighborhood_patterns :
    ((Finset.univ.filter (fun b => Packed b ∧ Move reversed b)).image pattern) =
      ((Finset.univ.filter (fun b => Packed b ∧ Move start b)).image pattern) := by
  decide

/-- Every one of the twelve inequalities is necessary: its actual alignment is reachable. -/
theorem competitors_reachable : ∀ i : Fin 12,
    Packed (competitor i) ∧ Move start (competitor i) ∧ ¬ InBasin (competitor i) := by
  decide

/-- All split choices and all merged column orders are checked by literal profile equality. -/
theorem classify_successor : ∀ a b : Alignment,
    InBasin a → Packed b → Move a b →
    pattern b = pattern start ∨ ∃ i : Fin 12, pattern b = pattern (competitor i) := by
  decide

theorem classify_all : ∀ a : Alignment,
    pattern a = pattern start ∨ pattern a = pattern target ∨ pattern a = pattern crossed ∨
    ∃ i : Fin 12, pattern a = pattern (competitor i) := by
  decide

theorem basin_pattern : ∀ a : Alignment, Packed a →
    (pattern a = pattern start ↔ InBasin a) := by decide

theorem finite_witnesses :
    Packed start ∧ Packed reversed ∧ Packed target ∧ Packed bridge ∧
    Move start bridge ∧ Move bridge target ∧ ¬ InBasin bridge ∧
    ¬ Move start target ∧ ¬ Move reversed target := by decide

end RefinementTrap
