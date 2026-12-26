module

public import MetricProjection.Hypermetric
public import MetricProjection.HypermetricData
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MetricProjection.HyperWitness

open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem pair_tables_valid : ∀ p : Fin 10,
    ValidPotential unitScore (witnessSequences ∘ pairPatterns p) (pairPotential p) := by
  decide +kernel

theorem triple_tables_valid : ∀ p : Fin 10,
    ValidPotential unitScore (witnessSequences ∘ triplePatterns p) (triplePotential p) := by
  decide +kernel

theorem pair_initial : ∀ p : Fin 10,
    pairPotential p (zeroState 2 2) = pairValues p := by decide +kernel

theorem triple_initial : ∀ p : Fin 10,
    triplePotential p (zeroState 3 2) = tripleValues p := by decide +kernel

theorem pair_attaining : ∀ p : Fin 10,
    follows (witnessSequences ∘ pairPatterns p) (zeroState 2 2) (pairPaths p) = true ∧
    pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 2)
      (pairPaths p) = pairValues p := by decide +kernel

theorem triple_attaining : ∀ p : Fin 10,
    follows (witnessSequences ∘ triplePatterns p) (zeroState 3 2) (triplePaths p) = true ∧
    pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 2)
      (triplePaths p) = tripleValues p := by decide +kernel

/-- Every reported pair optimum is both a universal lower bound and attained. -/
theorem pair_optimal (p : Fin 10) :
    (∀ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 2) ms →
      pairValues p ≤ pathCost unitScore (witnessSequences ∘ pairPatterns p)
        (zeroState 2 2) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ pairPatterns p) (zeroState 2 2) ms ∧
      pathCost unitScore (witnessSequences ∘ pairPatterns p) (zeroState 2 2) ms =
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
    (∀ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 2) ms →
      tripleValues p ≤ pathCost unitScore (witnessSequences ∘ triplePatterns p)
        (zeroState 3 2) ms) ∧
    ∃ ms, GridAlignment (witnessSequences ∘ triplePatterns p) (zeroState 3 2) ms ∧
      pathCost unitScore (witnessSequences ∘ triplePatterns p) (zeroState 3 2) ms =
        tripleValues p := by
  constructor
  · intro ms h
    have hb := potential_bound (triple_tables_valid p) h
    rw [triple_initial] at hb
    exact hb
  · exact ⟨triplePaths p, (follows_iff _ _ _).mp (triple_attaining p).1,
      (triple_attaining p).2⟩

theorem pair_projection_lower (p : Fin 10) {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 2) ms) :
    pairValues p ≤ spCost unitScore
      (project (pairPatterns p) (columns witnessSequences (zeroState 5 2) ms)) := by
  have hb := potential_bound (pair_tables_valid p) (project_grid (pairPatterns p) h)
  rw [pathCost_eq_spCost, project_columns] at hb
  have hz : zeroState 5 2 ∘ pairPatterns p = zeroState 2 2 := rfl
  rw [hz, pair_initial] at hb
  exact hb

theorem triple_projection_lower (p : Fin 10) {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 2) ms) :
    tripleValues p ≤ spCost unitScore
      (project (triplePatterns p) (columns witnessSequences (zeroState 5 2) ms)) := by
  have hb := potential_bound (triple_tables_valid p) (project_grid (triplePatterns p) h)
  rw [pathCost_eq_spCost, project_columns] at hb
  have hz : zeroState 5 2 ∘ triplePatterns p = zeroState 3 2 := rfl
  rw [hz, triple_initial] at hb
  exact hb

def hyperWeights : Fin 5 → ℤ := ![-1, 1, -1, 1, 1]

theorem hyperWeights_sum : ∑ i, hyperWeights i = 1 := by decide +kernel

/-- The five-point hypermetric inequality actually used by the certificate. -/
theorem pentagon (A : Alignment (Fin 5) Bool) :
    pairCost unitScore A 0 2 + pairCost unitScore A 1 3 +
      pairCost unitScore A 1 4 + pairCost unitScore A 3 4 ≤
    pairCost unitScore A 0 1 + pairCost unitScore A 0 3 +
      pairCost unitScore A 0 4 + pairCost unitScore A 1 2 +
      pairCost unitScore A 2 3 + pairCost unitScore A 2 4 := by
  have hh := unit_pairCost_hypermetric hyperWeights hyperWeights_sum A
  have hm := pairCost_metric unitScore_metric A
  simp only [Fin.sum_univ_succ] at hh
  norm_num [hyperWeights] at hh
  simp only [hm.self 0, hm.self 1, hm.self 2, hm.self 3, hm.self 4,
    hm.symm 1 0, hm.symm 2 0, hm.symm 3 0, hm.symm 4 0,
    hm.symm 2 1, hm.symm 3 1, hm.symm 4 1,
    hm.symm 3 2, hm.symm 4 2, hm.symm 4 3] at hh
  linarith

theorem five_hypermetric_certificate (x : Fin 5 → Fin 5 → ℚ)
    (h01 : 1 ≤ x 0 1) (h02 : 2 ≤ x 0 2) (h12 : 1 ≤ x 1 2)
    (h13 : 1 ≤ x 1 3) (h14 : 2 ≤ x 1 4)
    (h034 : 4 ≤ x 0 3 + x 0 4 + x 3 4)
    (h234 : 4 ≤ x 2 3 + x 2 4 + x 3 4)
    (hp : x 0 2 + x 1 3 + x 1 4 + x 3 4 ≤
      x 0 1 + x 0 3 + x 0 4 + x 1 2 + x 2 3 + x 2 4) :
    40 ≤ 3 * (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 1 2 +
      x 1 3 + x 1 4 + x 2 3 + x 2 4 + x 3 4) := by
  linarith

theorem witness_lower_scaled {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 2) ms) :
    40 ≤ 3 * pathCost unitScore witnessSequences (zeroState 5 2) ms := by
  let A := columns witnessSequences (zeroState 5 2) ms
  have h01 := pair_projection_lower 0 h
  have h02 := pair_projection_lower 1 h
  have h12 := pair_projection_lower 4 h
  have h13 := pair_projection_lower 5 h
  have h14 := pair_projection_lower 6 h
  have h034 := triple_projection_lower 5 h
  have h234 := triple_projection_lower 9 h
  simp [spCost, Fin.sum_univ_succ, pairCost_project, pairValues, pairPatterns]
    at h01 h02 h12 h13 h14
  simp [spCost, Fin.sum_univ_succ, pairCost_project, tripleValues, triplePatterns]
    at h034 h234
  have H := five_hypermetric_certificate (pairCost unitScore A)
    h01 h02 h12 h13 h14 h034 h234 (pentagon A)
  rw [pathCost_eq_spCost]
  simpa [spCost, Fin.sum_univ_succ, A, add_assoc] using H

/-- Unit mismatch/gap scores are integral, so rational lower bounds may be rounded up. -/
theorem unit_pathCost_integral {n L : ℕ} {α : Type} [DecidableEq α]
    (S : Fin n → List α) (s : GridState n L) (ms : List (Move n)) :
    ∃ N : ℕ, pathCost unitScore S s ms = (N : ℚ) := by
  induction ms generalizing s with
  | nil => exact ⟨0, rfl⟩
  | cons m ms ih =>
    obtain ⟨N, hN⟩ := ih (advance s m)
    let M : ℕ := ∑ i, ∑ j, if i < j then
      (if emitted S s m i = emitted S s m j then 0 else 1) else 0
    have hM : (M : ℚ) = columnCost unitScore S s m := by
      simp [M, columnCost, unitScore]
    refine ⟨M + N, ?_⟩
    rw [pathCost, hN, ← hM]
    simp

theorem witness_lower {ms : List (Move 5)}
    (h : GridAlignment witnessSequences (zeroState 5 2) ms) :
    14 ≤ pathCost unitScore witnessSequences (zeroState 5 2) ms := by
  obtain ⟨N, hN⟩ := unit_pathCost_integral witnessSequences (zeroState 5 2) ms
  have hs := witness_lower_scaled h
  rw [hN] at hs ⊢
  have hq : (13 : ℚ) < (N : ℚ) := by linarith
  have hn : 13 < N := by exact_mod_cast hq
  exact_mod_cast (show 14 ≤ N by omega)

def witnessPath : List (Move 5) :=
  [![true, true, true, true, true], ![true, true, true, false, false]]

theorem witness_attaining :
    GridAlignment witnessSequences (zeroState 5 2) witnessPath ∧
    pathCost unitScore witnessSequences (zeroState 5 2) witnessPath = 14 := by
  constructor
  · apply (follows_iff _ _ _).mp
    decide +kernel
  · decide +kernel

def pairVector (v : Fin 10 → ℚ) (i j : Fin 5) : ℚ :=
  ∑ p : Fin 10, if (pairPatterns p (canonicalIndex 0) = i ∧ pairPatterns p (canonicalIndex 1) = j) ∨
      (pairPatterns p (canonicalIndex 0) = j ∧ pairPatterns p (canonicalIndex 1) = i) then v p else 0

def ProjectionFeasible (v : Fin 10 → ℚ) : Prop :=
  (∀ p, pairValues p ≤ v p) ∧
  (∀ p, tripleValues p ≤
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 1)) +
    pairVector v (triplePatterns p (canonicalIndex 0)) (triplePatterns p (canonicalIndex 2)) +
    pairVector v (triplePatterns p (canonicalIndex 1)) (triplePatterns p (canonicalIndex 2)))

def metricVector : Fin 10 → ℚ := ![1, 2, 1, 1, 1, 1, 2, 1, 1, 2]

theorem metric_feasible : ProjectionFeasible metricVector := by
  unfold ProjectionFeasible
  decide +kernel

theorem metric_vector_metric : PairMetric (pairVector metricVector) := by
  constructor <;> decide +kernel

theorem metric_total : ∑ p, metricVector p = 13 := by decide +kernel

theorem plain_lower {v : Fin 10 → ℚ} (h : ProjectionFeasible v) :
    13 ≤ ∑ p, v p := by
  have ht := h.2 5
  have h0 := h.1 0
  have h1 := h.1 1
  have h4 := h.1 4
  have h5 := h.1 5
  have h6 := h.1 6
  have h7 := h.1 7
  have h8 := h.1 8
  simp [canonicalIndex, pairVector, pairPatterns, triplePatterns, pairValues, tripleValues,
    Fin.sum_univ_succ] at ht h0 h1 h4 h5 h6 h7 h8 ⊢
  linarith

/-- All pair and triple optima together with every triangle inequality have
relaxation value 13, while a hypermetric certificate forces the true optimum 14. -/
theorem strict_hypermetric_witness :
    (ProjectionFeasible metricVector ∧ PairMetric (pairVector metricVector) ∧
      (∑ p, metricVector p) = 13) ∧
    (∀ v, ProjectionFeasible v → 13 ≤ ∑ p, v p) ∧
    (∀ ms, GridAlignment witnessSequences (zeroState 5 2) ms →
      14 ≤ pathCost unitScore witnessSequences (zeroState 5 2) ms) ∧
    (GridAlignment witnessSequences (zeroState 5 2) witnessPath ∧
      pathCost unitScore witnessSequences (zeroState 5 2) witnessPath = 14) := by
  exact ⟨⟨metric_feasible, metric_vector_metric, metric_total⟩,
    fun _ h => plain_lower h, fun _ h => witness_lower h, witness_attaining⟩

/-- A feasible point attaining the full hypermetric-relaxation optimum. -/
def hyperVector : Fin 10 → ℚ := ![1, 2, 4/3, 1, 1, 1, 2, 4/3, 1, 5/3]

/-- Seven binary cuts whose pair vector is three times `hyperVector`. -/
def hyperColumns : Alignment (Fin 5) Bool :=
  [![some true, some true, some false, some false, some false],
   ![some false, some true, some true, some false, some false],
   ![some false, some false, some false, some true, some false],
   ![some true, some true, some false, some true, some false],
   ![some true, some true, some false, some true, some false],
   ![some false, some true, some true, some true, some false],
   ![some false, some true, some true, some true, some false]]

def HypermetricFeasible (v : Fin 10 → ℚ) : Prop :=
  ∀ b : Fin 5 → ℤ, (∑ i, b i) = 1 →
    (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * pairVector v i j) ≤ 0

theorem hyper_feasible : ProjectionFeasible hyperVector := by
  unfold ProjectionFeasible
  decide +kernel

theorem hyper_vector_metric : PairMetric (pairVector hyperVector) := by
  constructor <;> decide +kernel

theorem hyper_total : ∑ p, hyperVector p = 40/3 := by decide +kernel

theorem hyper_columns_scaled : ∀ i j : Fin 5,
    pairCost unitScore hyperColumns i j = 3 * pairVector hyperVector i j := by
  decide +kernel

/-- This point satisfies every integer hypermetric inequality, not only the
pentagonal inequality used by the lower certificate. -/
theorem hyper_vector_hypermetric : HypermetricFeasible hyperVector := by
  intro b hb
  have hh := unit_pairCost_hypermetric b hb hyperColumns
  simp_rw [hyper_columns_scaled] at hh
  have he : (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) *
      (3 * pairVector hyperVector i j)) =
      3 * (∑ i, ∑ j, (b i : ℚ) * (b j : ℚ) * pairVector hyperVector i j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [he] at hh
  linarith

theorem hypermetric_relaxation_lower {v : Fin 10 → ℚ}
    (hv : ProjectionFeasible v) (hm : PairMetric (pairVector v))
    (hhyper : HypermetricFeasible v) : 40/3 ≤ ∑ p, v p := by
  have hh := hhyper hyperWeights hyperWeights_sum
  simp only [Fin.sum_univ_succ] at hh
  norm_num [hyperWeights] at hh
  simp only [hm.self 0, hm.self 1, hm.self 2, hm.self 3, hm.self 4,
    hm.symm 1 0, hm.symm 2 0, hm.symm 3 0, hm.symm 4 0,
    hm.symm 2 1, hm.symm 3 1, hm.symm 4 1,
    hm.symm 3 2, hm.symm 4 2, hm.symm 4 3] at hh
  have h01 := hv.1 0
  have h02 := hv.1 1
  have h12 := hv.1 4
  have h13 := hv.1 5
  have h14 := hv.1 6
  have h034 := hv.2 5
  have h234 := hv.2 9
  simp [canonicalIndex, pairVector, pairPatterns, triplePatterns, pairValues, tripleValues,
    Fin.sum_univ_succ] at hh h01 h02 h12 h13 h14 h034 h234 ⊢
  linarith

/-- Adding the entire hypermetric family gives exact LP value 40/3; integer
alignment scores therefore have lower bound 14, attained by `witnessPath`. -/
theorem full_hypermetric_relaxation :
    (ProjectionFeasible hyperVector ∧ PairMetric (pairVector hyperVector) ∧
      HypermetricFeasible hyperVector ∧ (∑ p, hyperVector p) = 40/3) ∧
    (∀ v, ProjectionFeasible v → PairMetric (pairVector v) →
      HypermetricFeasible v → 40/3 ≤ ∑ p, v p) := by
  exact ⟨⟨hyper_feasible, hyper_vector_metric, hyper_vector_hypermetric, hyper_total⟩,
    fun _ hv hm hh => hypermetric_relaxation_lower hv hm hh⟩

end MetricProjection.HyperWitness
