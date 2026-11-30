import RadiusNonuniqueness.Data

/-!
Finite reflection checks are proof terms, not additional axioms. All statements
are closed, decidable propositions about the actual split-system definitions.
These declarations have NOT been run through Lean in this draft.
-/

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

open scoped BigOperators

namespace RadiusNonuniqueness

def tableCoefficients (rows : TreeId → Fin 36 → ℤ) : Coefficients :=
  fun t p => rows t ⟨6 * p.1.val + p.2.val, by omega⟩

theorem tree_enumeration_complete :
    Finset.univ.image topology = acceptedTrees ∧ Function.Injective topology := by
  decide

theorem tree_count : acceptedTrees.card = 105 := by decide

theorem coefficient_bounds :
    (∀ (t : TreeId) (p : Coord), separationCount (topology t) p ≤ 3) ∧
    (∀ (t : TreeId) (x : Taxon) (p : Coord),
      separationCount (restricted (topology t) x) p ≤ 2) := by
  decide

theorem base_table_correct : tableCoefficients baseTable = base := by
  funext t p
  revert p t
  decide

theorem mixture_table_correct : tableCoefficients mixtureTable = mixture := by
  funext t p
  revert p t
  decide

/-- Exact verification of source equation (3.9), not an assumption that the
restriction mixture belongs to the class under investigation. -/
theorem kleinman_identity :
    ∀ (t : TreeId) (p : Coord),
      (mixture t p : ℚ) / 16 = kleinmanCoefficient (topology t) p := by
  decide

theorem split_consistency : FConsistent := by
  unfold FConsistent
  rw [← mixture_table_correct]
  decide

theorem permutation_invariance : PermutationInvariant := by
  decide

/-- 105 times 104 ordered comparisons; the certificate is scale-free. -/
theorem mixture_certificate : Certified mixture := by
  rw [← mixture_table_correct]
  decide

theorem bme_certificate : Certified base := by
  rw [← base_table_correct]
  decide

theorem trivial_split_gaps_zero :
    ∀ (t u : TreeId) (s : Fin 32), s.val ∈ trivialSplits →
      gap base t u s.val = 0 ∧ gap mixture t u s.val = 0 := by
  rw [← base_table_correct, ← mixture_table_correct]
  decide

theorem witness_is_metric : StrictMetric witnessData := by decide

theorem witness_topologies :
    topology witnessT = {6, 9, 25} ∧
    topology witnessU = {9, 25, 29} ∧ witnessT ≠ witnessU := by
  decide

theorem witness_integer_bounds :
    integerScore base witnessT witnessData = 282 ∧
    (∀ u : TreeId, u ≠ witnessT → 284 ≤ integerScore base u witnessData) ∧
    integerScore mixture witnessU witnessData = 1748 ∧
    (∀ u : TreeId, u ≠ witnessU → 1754 ≤ integerScore mixture u witnessData) := by
  rw [← base_table_correct, ← mixture_table_correct]
  decide

theorem witness_runnerups :
    (∃ u : TreeId, u ≠ witnessT ∧ integerScore base u witnessData = 284) ∧
    (∃ u : TreeId, u ≠ witnessU ∧ integerScore mixture u witnessData = 1754) := by
  rw [← base_table_correct, ← mixture_table_correct]
  decide

theorem witness_triangle_slack :
    (∀ i j k : Taxon, i ≠ j → j ≠ k → i ≠ k →
      1 ≤ witnessData (i, j) + witnessData (j, k) - witnessData (i, k)) ∧
    (∃ i j k : Taxon, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      witnessData (i, j) + witnessData (j, k) - witnessData (i, k) = 1) := by
  decide

theorem boundary_error_certificate :
    ∀ p : Coord, |unitMetric witnessT p - unitMetric witnessU p| ≤ 1 := by
  decide

theorem boundary_error_attained :
    ∃ p : Coord, |unitMetric witnessT p - unitMetric witnessU p| = 1 := by
  decide

theorem boundary_tie_certificate :
    integerScore mixture witnessT boundaryTwice =
      integerScore mixture witnessU boundaryTwice := by
  rw [← mixture_table_correct]
  decide

end RadiusNonuniqueness
