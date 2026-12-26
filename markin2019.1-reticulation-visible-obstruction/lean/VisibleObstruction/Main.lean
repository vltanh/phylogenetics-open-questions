module
public import VisibleObstruction.Graph
public import VisibleObstruction.MetricCapacity
public import VisibleObstruction.Orchard

@[expose] public section
namespace VisibleObstruction

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witness_error : error witness inputTrees chosenSwitches = 0 := by
  simp [error, witness_displays_inputs, rf]

theorem middle_error : error middle inputTrees emptySwitches = 4 := by
  unfold error
  rw [middle_display, middle_display, middle_display]
  decide

theorem witness_score (we wr : ℕ) :
    score witness inputTrees chosenSwitches we wr = 2 * wr := by
  simp [score, witness_error, Nat.mul_comm]

theorem middle_score (we wr : ℕ) :
    score middle inputTrees emptySwitches we wr = 4 * we := by
  simp [score, middle_error, Nat.mul_comm]

/-- This holds for every literal graph decoder, so in particular for every valid network. -/
theorem universal_weighted_lower {n k : ℕ} (N : Network n k 5)
    (s : Fin 3 → Switch k) (we wr : ℕ) :
    min (4 * we) (2 * wr) ≤ score N inputTrees s we wr := by
  have h := weighted_lower (display N) inputTrees s we wr
    input_rf_distances.2.1
    (by have := input_rf_distances.1; omega)
    (by have := input_rf_distances.2.2; omega)
  simpa [score, error, chosenError] using h

/-- Source weights `we=wr=1` are an interior case of the whole optimality regime. -/
theorem witness_optimal (we wr : ℕ) (hwr : wr ≤ 2 * we)
    {n k : ℕ} (N : Network n k 5) (s : Fin 3 → Switch k) :
    score witness inputTrees chosenSwitches we wr ≤ score N inputTrees s we wr := by
  have h := universal_weighted_lower N s we wr
  have hm : min (4 * we) (2 * wr) = 2 * wr := min_eq_right (by omega)
  rw [hm] at h
  rw [witness_score]
  exact h

/-- The complete weighted optimum, attained by actual valid planted binary networks. -/
theorem exact_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ ∃ s : Fin 3 → Switch k, score N inputTrees s we wr = z}
      (min (4 * we) (2 * wr)) := by
  constructor
  · by_cases h : 2 * wr ≤ 4 * we
    · refine ⟨14,2,witness,witness_valid,chosenSwitches,?_⟩
      rw [witness_score]
      exact (min_eq_right h).symm
    · refine ⟨10,0,middle,middle_valid,emptySwitches,?_⟩
      rw [middle_score]
      exact (min_eq_left (by omega)).symm
  · intro z hz
    rcases hz with ⟨n,k,N,_,s,rfl⟩
    exact universal_weighted_lower N s we wr

/-- Three distinct exact inputs force two reticulations; this is not an assumed graph property. -/
theorem at_least_two_reticulations {n k : ℕ} (N : Network n k 5)
    (hdisplay : ∀ i : Fin 3, ∃ s : Switch k, display N s = inputTrees i) : 2 ≤ k := by
  classical
  let s : Fin 3 → Switch k := fun i => Classical.choose (hdisplay i)
  have hs : ∀ i, display N (s i) = inputTrees i :=
    fun i => Classical.choose_spec (hdisplay i)
  have hz : error N inputTrees s = 0 := by
    simp [error, hs, rf]
  have h := universal_weighted_lower N s 1 1
  simpa [score, hz] using h

/-- The obstruction is an optimal RF network for the original positive unit weights. -/
theorem unit_weight_counterexample :
    Valid witness ∧ ReticulationVisible witness ∧
    (∀ i : Fin 3, commonCluster ∈ inputTrees i) ∧
    (∀ i : Fin 3, display witness (chosenSwitches i) = inputTrees i) ∧
    score witness inputTrees chosenSwitches 1 1 = 2 ∧
    (∀ n k : ℕ, ∀ N : Network n k 5, ∀ s : Fin 3 → Switch k,
      2 ≤ score N inputTrees s 1 1) ∧
    ¬ Separated witness commonCluster := by
  refine ⟨witness_valid, witness_reticulation_visible, common_cluster_in_inputs,
    witness_displays_inputs, ?_, ?_, witness_not_separated⟩
  · simpa using witness_score 1 1
  · intro n k N s
    simpa using universal_weighted_lower N s 1 1

theorem witness_is_orchard :
    IsOrchard witness.root (witness.edges, Finset.univ.image witness.leaf) := by
  have h : (witness.edges, Finset.univ.image witness.leaf) = orchard0 := by decide
  rw [h]
  exact orchard_witness

/-- Necessity uses the literal middle-tree competitor; no objective normalization is changed. -/
theorem witness_optimal_iff (we wr : ℕ) :
    (∀ n k : ℕ, ∀ N : Network n k 5, ∀ s : Fin 3 → Switch k,
      score witness inputTrees chosenSwitches we wr ≤ score N inputTrees s we wr) ↔
      wr ≤ 2 * we := by
  constructor
  · intro h
    have hc := h 10 0 middle emptySwitches
    rw [witness_score, middle_score] at hc
    omega
  · intro h n k N s
    exact witness_optimal we wr h N s

/-- Finiteness of the switching set supplies simultaneous nearest embeddings. -/
theorem networkCost_attained {n k l : ℕ} (N : Network n k l)
    (Q : Fin 3 → Clades l) (we wr : ℕ) :
    ∃ s : Fin 3 → Switch k, networkCost N Q we wr = score N Q s we wr := by
  classical
  have each : ∀ i : Fin 3, ∃ t : Switch k,
      embeddingCost N (Q i) = rf (Q i) (display N t) := by
    intro i
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Switch k))) Finset.univ_nonempty
      (fun t => rf (Q i) (display N t))
    exact ⟨t,ht⟩
  choose s hs using each
  refine ⟨s,?_⟩
  simp only [networkCost, score, error, hs]

theorem embeddingCost_le {n k l : ℕ} (N : Network n k l)
    (T : Clades l) (s : Switch k) : embeddingCost N T ≤ rf T (display N s) := by
  exact Finset.inf'_le (fun t => rf T (display N t)) (Finset.mem_univ s)

theorem networkCost_le_score {n k l : ℕ} (N : Network n k l)
    (Q : Fin 3 → Clades l) (s : Fin 3 → Switch k) (we wr : ℕ) :
    networkCost N Q we wr ≤ score N Q s we wr := by
  have h0 := embeddingCost_le N (Q 0) (s 0)
  have h1 := embeddingCost_le N (Q 1) (s 1)
  have h2 := embeddingCost_le N (Q 2) (s 2)
  have hsum := Nat.add_le_add (Nat.add_le_add h0 h1) h2
  exact Nat.add_le_add_right (Nat.mul_le_mul_left we hsum) (wr * k)

theorem witness_networkCost (we wr : ℕ) : networkCost witness inputTrees we wr = 2 * wr := by
  have hu := networkCost_le_score witness inputTrees chosenSwitches we wr
  rw [witness_score] at hu
  have hl : 2 * wr ≤ networkCost witness inputTrees we wr := by
    unfold networkCost
    omega
  exact Nat.le_antisymm hu hl

theorem middle_networkCost (we wr : ℕ) : networkCost middle inputTrees we wr = 4 * we := by
  obtain ⟨s,hs⟩ := networkCost_attained middle inputTrees we wr
  have he : error middle inputTrees s = 4 := by
    unfold error
    rw [middle_display, middle_display, middle_display]
    decide
  rw [hs]
  simp [score, he, Nat.mul_comm]

theorem networkCost_lower {n k : ℕ} (N : Network n k 5) (we wr : ℕ) :
    min (4 * we) (2 * wr) ≤ networkCost N inputTrees we wr := by
  obtain ⟨s,hs⟩ := networkCost_attained N inputTrees we wr
  rw [hs]
  exact universal_weighted_lower N s we wr

/-- Exact source-objective version of the weighted optimum. -/
theorem exact_network_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  constructor
  · by_cases h : 2 * wr ≤ 4 * we
    · refine ⟨14,2,witness,witness_valid,?_⟩
      rw [witness_networkCost]
      exact (min_eq_right h).symm
    · refine ⟨10,0,middle,middle_valid,?_⟩
      rw [middle_networkCost]
      exact (min_eq_left (by omega)).symm
  · intro z hz
    rcases hz with ⟨n,k,N,_,rfl⟩
    exact networkCost_lower N we wr

/-- The complete optimality threshold, now for the original minimized objective. -/
theorem source_optimal_iff (we wr : ℕ) :
    (∀ n k : ℕ, ∀ N : Network n k 5, Valid N →
      networkCost witness inputTrees we wr ≤ networkCost N inputTrees we wr) ↔
      wr ≤ 2 * we := by
  constructor
  · intro h
    have hc := h 10 0 middle middle_valid
    rw [witness_networkCost, middle_networkCost] at hc
    omega
  · intro h n k N _
    have hl := networkCost_lower N we wr
    have hm : min (4 * we) (2 * wr) = 2 * wr := min_eq_right (by omega)
    rw [hm] at hl
    rw [witness_networkCost]
    exact hl

end VisibleObstruction
