module

public import MetricProjection.WitnessData

@[expose] public section

namespace MetricProjection

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

/-- All table entries and Bellman inequalities are checked by Lean's kernel. -/
theorem pair_tables_valid : ∀ p : Fin 10,
    ValidPotential unitScore (witnessSequences ∘ pairPatterns p) (pairPotential p) := by
  decide +kernel

theorem triple_tables_valid : ∀ p : Fin 10,
    ValidPotential unitScore (witnessSequences ∘ triplePatterns p) (triplePotential p) := by
  decide +kernel

theorem pair_initial : ∀ p : Fin 10,
    pairPotential p (zeroState 2 3) = pairValues p := by decide +kernel

theorem triple_initial : ∀ p : Fin 10,
    triplePotential p (zeroState 3 3) = tripleValues p := by decide +kernel

theorem pair_attaining : ∀ p : Fin 10,
    follows (witnessSequences ∘ pairPatterns p) (zeroState 2 3) (pairPaths p) = true ∧
    pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 3)
      (pairPaths p) = pairValues p := by decide +kernel

theorem triple_attaining : ∀ p : Fin 10,
    follows (witnessSequences ∘ triplePatterns p) (zeroState 3 3) (triplePaths p) = true ∧
    pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 3)
      (triplePaths p) = tripleValues p := by decide +kernel

/-- Every reported pair optimum is both a universal lower bound and attained. -/
theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms →
      pairValues p ≤ pathCost unitScore (witnessSequences ∘ pairPatterns p)
        (zeroState 2 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms ∧
      pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 3) ms =
        pairValues p := by
  constructor
  · intro ms h
    have hb := potential_bound (pair_tables_valid p) h
    rw [pair_initial] at hb
    exact hb
  · exact ⟨pairPaths p, (follows_iff _ _ _).mp (pair_attaining p).1,
      (pair_attaining p).2⟩

/-- Every reported triple optimum is both a universal lower bound and attained. -/
theorem triple_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms →
      tripleValues p ≤ pathCost unitScore (witnessSequences ∘ triplePatterns p)
        (zeroState 3 3) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms ∧
      pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 3) ms =
        tripleValues p := by
  constructor
  · intro ms h
    have hb := potential_bound (triple_tables_valid p) h
    rw [triple_initial] at hb
    exact hb
  · exact ⟨triplePaths p, (follows_iff _ _ _).mp (triple_attaining p).1,
      (triple_attaining p).2⟩

theorem pair_projection_lower (p : Fin 10) {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 3) ms) :
    pairValues p ≤ spCost unitScore
      (project (pairPatterns p) (columns witnessSequences (zeroState 5 3) ms)) := by
  have hb := potential_bound (pair_tables_valid p) (project_grid (pairPatterns p) h)
  rw [pathCost_eq_spCost, project_columns] at hb
  have hz : zeroState 5 3 ∘ pairPatterns p = zeroState 2 3 := rfl
  rw [hz, pair_initial] at hb
  exact hb

theorem triple_projection_lower (p : Fin 10) {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 3) ms) :
    tripleValues p ≤ spCost unitScore
      (project (triplePatterns p) (columns witnessSequences (zeroState 5 3) ms)) := by
  have hb := potential_bound (triple_tables_valid p) (project_grid (triplePatterns p) h)
  rw [pathCost_eq_spCost, project_columns] at hb
  have hz : zeroState 5 3 ∘ triplePatterns p = zeroState 3 3 := rfl
  rw [hz, triple_initial] at hb
  exact hb

/-- The metric certificate for the strict five-sequence example. -/
theorem five_metric_certificate (x : Fin 5 → Fin 5 → ℚ)
    (h12 : 2 ≤ x 1 2) (h13 : 2 ≤ x 1 3) (h23 : 2 ≤ x 2 3)
    (h014 : 6 ≤ x 0 1 + x 0 4 + x 1 4)
    (h024 : 6 ≤ x 0 2 + x 0 4 + x 2 4)
    (ht : x 0 4 ≤ x 0 3 + x 3 4) :
    18 ≤ x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 1 2 +
      x 1 3 + x 1 4 + x 2 3 + x 2 4 + x 3 4 := by
  linarith

/-- Every alignment of the five strings has SP cost at least 18. -/
theorem witness_lower {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 3) ms) :
    18 ≤ pathCost unitScore witnessSequences (zeroState 5 3) ms := by
  let A := columns witnessSequences (zeroState 5 3) ms
  have h12 := pair_projection_lower 4 h
  have h13 := pair_projection_lower 5 h
  have h23 := pair_projection_lower 7 h
  have h014 := triple_projection_lower 2 h
  have h024 := triple_projection_lower 4 h
  simp [spCost, Fin.sum_univ_succ, pairCost_project, pairValues, pairPatterns] at h12 h13 h23
  simp [spCost, Fin.sum_univ_succ, pairCost_project, tripleValues, triplePatterns] at h014 h024
  have ht := (pairCost_metric unitScore_metric A).triangle 0 3 4
  have H := five_metric_certificate (pairCost unitScore A) h12 h13 h23 h014 h024 ht
  rw [pathCost_eq_spCost]
  simpa [spCost, Fin.sum_univ_succ, A, add_assoc] using H

def witnessPath : List (Move 5) :=
  [![false, false, false, true, true],
   ![true, true, false, true, true],
   ![true, true, true, true, true],
   ![false, true, false, false, false]]

theorem witness_attaining :
    GridAlignment witnessSequences (zeroState 5 3) witnessPath ∧
    pathCost unitScore witnessSequences (zeroState 5 3) witnessPath = 18 := by
  constructor
  · apply (follows_iff _ _ _).mp
    decide +kernel
  · decide +kernel

/-- The ordinary projection LP has variables for unordered pairs. -/
def pairVector (v : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ p : Fin 10, if (pairPatterns p (canonicalIndex 0) = i ∧ pairPatterns p (canonicalIndex 1) = j) ∨
      (pairPatterns p (canonicalIndex 0) = j ∧ pairPatterns p (canonicalIndex 1) = i) then v p else 0

def ProjectionFeasible (v : Fin 10 → ℚ) : Prop :=
  (∀ p, pairValues p ≤ v p) ∧
  (∀ p, tripleValues p ≤
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 1)) +
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 2)) +
    pairVector v (triplePatterns p (canonicalIndex 1)) (triplePatterns p (canonicalIndex 2)))

def plainVector : Fin 10 → ℚ := ![1, 1, 1, 3, 2, 2, 2, 2, 2, 1]

theorem plain_feasible : ProjectionFeasible plainVector := by
  unfold ProjectionFeasible
  decide +kernel

theorem plain_total : ∑ p, plainVector p = 17 := by decide +kernel

/-- Exact value 17 of the projection-only LP, certified without an LP solver. -/
theorem plain_lower {v : Fin 10 → ℚ} (h : ProjectionFeasible v) :
    17 ≤ ∑ p, v p := by
  have ht := h.2 2
  have h1 := h.1 1
  have h2 := h.1 2
  have h4 := h.1 4
  have h5 := h.1 5
  have h7 := h.1 7
  have h8 := h.1 8
  have h9 := h.1 9
  simp [canonicalIndex, pairVector, pairPatterns, triplePatterns, pairValues, tripleValues,
    Fin.sum_univ_succ] at ht h1 h2 h4 h5 h7 h8 h9 ⊢
  linarith

def MetricFeasible (v : Fin 10 → ℚ) : Prop :=
  ProjectionFeasible v ∧ PairMetric (pairVector v)

def metricVector : Fin 10 → ℚ := ![1, 1, 1, 2, 2, 2, 3, 2, 3, 1]

theorem metric_feasible : MetricFeasible metricVector := by
  constructor
  · unfold ProjectionFeasible
    decide +kernel
  · constructor <;> decide +kernel

theorem metric_total : ∑ p, metricVector p = 18 := by decide +kernel

/-- Every vector in the metric-strengthened LP has objective at least 18. -/
theorem metric_lower {v : Fin 10 → ℚ} (h : MetricFeasible v) :
    18 ≤ ∑ p, v p := by
  have h12 := h.1.1 4
  have h13 := h.1.1 5
  have h23 := h.1.1 7
  have h014 := h.1.2 2
  have h024 := h.1.2 4
  have ht := h.2.triangle 0 3 4
  simp [canonicalIndex, pairVector, pairPatterns, triplePatterns, pairValues, tripleValues,
    Fin.sum_univ_succ] at h12 h13 h23 h014 h024 ht ⊢
  linarith

/-- The strict comparison includes all pair and all triple optima. -/
theorem strict_witness :
    (ProjectionFeasible plainVector ∧ (∑ p, plainVector p) = 17) ∧
    (∀ v, ProjectionFeasible v → 17 ≤ ∑ p, v p) ∧
    (MetricFeasible metricVector ∧ (∑ p, metricVector p) = 18) ∧
    (∀ v, MetricFeasible v → 18 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment witnessSequences (zeroState 5 3) ms →
      18 ≤ pathCost unitScore witnessSequences (zeroState 5 3) ms) ∧
    (GridAlignment witnessSequences (zeroState 5 3) witnessPath ∧
      pathCost unitScore witnessSequences (zeroState 5 3) witnessPath = 18) := by
  exact ⟨⟨plain_feasible, plain_total⟩, fun _ h => plain_lower h,
    ⟨metric_feasible, metric_total⟩, fun _ h => metric_lower h,
    fun _ h => witness_lower h, witness_attaining⟩

end MetricProjection
