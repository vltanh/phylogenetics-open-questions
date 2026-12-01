import ConfidenceQDS.Defs

/-! Independent statements; the only intentional placeholders in this package. -/

namespace ConfidenceQDSChallenge

open ConfidenceQDS
variable {n : ℕ}

theorem local_defect_identity (W : Finset (Fin n) → ℝ) (F : Five n) :
    cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F =
      2 * (W {F.a, F.r, F.s, F.t} - W {F.b, F.r, F.s, F.t}) := by
  sorry

theorem uniform_iff_switches (W : Finset (Fin n) → ℝ) :
    UniformOnQuartets W ↔ ∀ F : Five n,
      cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F = 0 := by
  sorry

theorem universal_rigidity (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) : UniformOnQuartets W := by
  sorry

theorem nonuniform_has_caterpillar_witness (W : Finset (Fin n) → ℝ)
    (h : ¬ UniformOnQuartets W) :
    ∃ F : Five n,
      cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  sorry

theorem pendant_corrections_cancel {α : Type*} (d : α → α → ℝ) (h : α → ℝ)
    (a b r s : α) :
    ((d a r + h a + h r) + (d b s + h b + h s) -
      (d a s + h a + h s) - (d b r + h b + h r)) =
      d a r + d b s - d a s - d b r := by
  sorry

theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  sorry

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  sorry

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  sorry

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  sorry

theorem normalized_weights_valid (t : ℝ) (ht : 7 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q / t ∧ exampleWeight t Q / t ≤ 1 := by
  sorry

theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  sorry

theorem normalized_wrong_first_merge (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ k = 5 ∨ k = 13 := by
  sorry

theorem wrong_pairs_are_noncherries (k : Fin 15) (h : k = 5 ∨ k = 13) :
    pairAt k ≠ (0,1) ∧ pairAt k ≠ (4,5) := by
  sorry

end ConfidenceQDSChallenge
