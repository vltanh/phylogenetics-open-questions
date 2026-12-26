import ConfidenceQDS.Main

/-! Exact copies of the Challenge statements, with research-library proofs. -/

namespace ConfidenceQDSChallenge

open ConfidenceQDS
variable {n : ℕ}

theorem local_defect_identity (W : Finset (Fin n) → ℝ) (F : Five n) :
    cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F =
      2 * (W {F.a, F.r, F.s, F.t} - W {F.b, F.r, F.s, F.t}) := by
  exact ConfidenceQDS.local_defect_identity W F

theorem uniform_iff_switches (W : Finset (Fin n) → ℝ) :
    UniformOnQuartets W ↔ ∀ F : Five n,
      cherryDefect W (rankTwo F) F - cherryDefect W (rankOne F) F = 0 := by
  exact ConfidenceQDS.uniform_iff_switches W

theorem universal_rigidity (W : Finset (Fin n) → ℝ)
    (h : UniversalCherryAdditivity W) : UniformOnQuartets W := by
  exact ConfidenceQDS.universal_rigidity W h

theorem nonuniform_has_caterpillar_witness (W : Finset (Fin n) → ℝ)
    (h : ¬ UniformOnQuartets W) :
    ∃ F : Five n,
      cherryDefect W (rankOne F) F ≠ 0 ∨ cherryDefect W (rankTwo F) F ≠ 0 := by
  exact ConfidenceQDS.nonuniform_has_caterpillar_witness W h

theorem pendant_corrections_cancel {α : Type*} (d : α → α → ℝ) (h : α → ℝ)
    (a b r s : α) :
    ((d a r + h a + h r) + (d b s + h b + h s) -
      (d a s + h a + h s) - (d b r + h b + h r)) =
      d a r + d b s - d a s - d b r := by
  exact ConfidenceQDS.pendant_corrections_cancel d h a b r s

theorem nj_table (t : ℝ) (k : Fin 15) : njCriterion t k = criterionTable t k := by
  exact ConfidenceQDS.nj_table t k

theorem nj_minimum_below (t : ℝ) (ht : 0 < t) (h7 : t < 7) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 0 ∨ k = 14 := by
  exact ConfidenceQDS.nj_minimum_below t ht h7 k

theorem nj_minimum_tie (k : Fin 15) :
    IsNJMinimum 7 k ↔ k = 0 ∨ k = 5 ∨ k = 13 ∨ k = 14 := by
  exact ConfidenceQDS.nj_minimum_tie k

theorem nj_minimum_above (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNJMinimum t k ↔ k = 5 ∨ k = 13 := by
  exact ConfidenceQDS.nj_minimum_above t ht k

theorem normalized_weights_valid (t : ℝ) (ht : 7 < t) (Q : Finset (Fin 6)) :
    0 < exampleWeight t Q / t ∧ exampleWeight t Q / t ≤ 1 := by
  exact ConfidenceQDS.normalized_weights_valid t ht Q

theorem normalized_criterion_formula (t : ℝ) (ht : t ≠ 0) (k : Fin 15) :
    normalizedCriterion t k = (njCriterion t k + 48) / t - 48 := by
  exact ConfidenceQDS.normalized_criterion_formula t ht k

theorem normalized_wrong_first_merge (t : ℝ) (ht : 7 < t) (k : Fin 15) :
    IsNormalizedMinimum t k ↔ k = 5 ∨ k = 13 := by
  exact ConfidenceQDS.normalized_wrong_first_merge t ht k

theorem wrong_pairs_are_noncherries (k : Fin 15) (h : k = 5 ∨ k = 13) :
    pairAt k ≠ (0,1) ∧ pairAt k ≠ (4,5) := by
  exact ConfidenceQDS.wrong_pairs_are_noncherries k h

end ConfidenceQDSChallenge
