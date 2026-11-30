import CircularRadius.Data

set_option autoImplicit false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open scoped BigOperators

namespace CircularRadius

/-! Ordinary finite reduction, never native_decide. These proof terms have
not been executed; checks/verify.py independently replays their arithmetic. -/

theorem enumeration_complete :
    (Finset.univ.image system = orbit) ∧ Function.Injective system := by
  decide

theorem orbit_card : orbit.card = 30 := by decide

theorem permutation_closed :
    ∀ (π : Equiv.Perm Taxon) (i : SystemId), ∃ j : SystemId,
      system j = relabelSystem π (system i) := by
  decide

theorem system_subset_universe : ∀ i : SystemId, system i ⊆ splitUniverse := by
  decide

theorem system_card : ∀ i : SystemId, (system i).card = 8 := by decide

theorem tour_counts : allTours.card = 12 ∧
    ∀ i : SystemId, (compatibleTours i).card = 2 := by
  decide

theorem closed_circular_systems :
    ∀ (i : SystemId) (s : Fin 16), s.val ≠ 0 →
      (s.val ∈ system i ↔ ∀ c ∈ compatibleTours i, crossings c s.val = 4) := by
  decide

theorem genuinely_cyclic : ∀ i : SystemId, ∃ s t : Fin 16,
    s.val ∈ system i ∧ t.val ∈ system i ∧
    (s.val &&& t.val) ≠ 0 ∧ (s.val &&& t.val) ≠ s.val ∧
    (s.val &&& t.val) ≠ t.val := by
  decide

theorem coefficient_table_correct : tableCoefficients coefficientTable = coefficients := by
  funext i p
  revert p i
  decide

theorem canonical_coefficient_identity : ∀ (i : SystemId) (p : Coord),
    (coefficients i p : ℚ) / 8 = canonicalCoefficient i p := by
  decide

theorem normalized_strict_consistency : NormalizedStrictlyConsistent coefficients := by
  unfold NormalizedStrictlyConsistent
  rw [← coefficient_table_correct]
  decide

theorem relabelling_invariance : RelabellingInvariant coefficients := by
  unfold RelabellingInvariant
  rw [← coefficient_table_correct]
  decide

theorem radius_certificate : Certified coefficients := by
  rw [← coefficient_table_correct]
  decide

theorem pendant_neutrality : ∀ (i j : SystemId) (s : Fin 16),
    s.val ∈ trivialSplits → gap coefficients i j s.val = 0 := by
  rw [← coefficient_table_correct]
  decide

theorem minimum_split_difference :
    (∀ i j : SystemId, i ≠ j → 1 ≤ (system i \ system j).card) ∧
    (system witnessS \ system witnessU).card = 1 ∧ witnessS ≠ witnessU := by
  decide

theorem radius_pair_attained :
    normDifference coefficients witnessS witnessU = 12 ∧
    totalSignal coefficients witnessS witnessU = 4 := by
  rw [← coefficient_table_correct]
  decide

theorem witness_systems :
    nontrivialSystem witnessS = {3, 7, 12} ∧
    nontrivialSystem witnessU = {3, 12, 14} := by decide

theorem weight_minima_attained :
    (∃ s : Fin 16, s.val ∈ system witnessS ∧ weightsS3 s.val = 3) ∧
    (∃ s : Fin 16, s.val ∈ system witnessU ∧ weightsU3 s.val = 3) := by
  decide

theorem boundary_error : ∀ p : Coord, |metricS3 p - metricU3 p| ≤ 2 := by decide
theorem boundary_error_attained : ∃ p : Coord, |metricS3 p - metricU3 p| = 2 := by decide

theorem source_metrics_strict : StrictMetricInt metricS3 ∧ StrictMetricInt metricU3 := by
  decide

theorem midpoint_strict_integer : StrictMetricInt midpoint6 := by decide

theorem midpoint_integer_scores :
    integerScore coefficients witnessS midpoint6 = 444 ∧
    integerScore coefficients witnessU midpoint6 = 444 ∧
    ∀ i : SystemId, 444 ≤ integerScore coefficients i midpoint6 := by
  rw [← coefficient_table_correct]
  decide

end CircularRadius
