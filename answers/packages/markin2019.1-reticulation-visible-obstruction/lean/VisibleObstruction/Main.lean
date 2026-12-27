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

/-- The choice at 4 positions b relative to c and the bridge.
    The choice at 8 positions a within the cluster below that bridge. -/
def splitGall : Network 14 2 5 where
  edges := {(0,1),(1,2),(1,3),(2,11),(2,4),(3,4),(3,5),(4,10),
    (5,6),(5,7),(6,13),(6,8),(7,12),(7,8),(8,9)}
  root := 0
  leaf := ![9,10,11,12,13]
  retic := ![4,8]
  parent := ![fun b => if b then 2 else 3, fun b => if b then 7 else 6]

def split0Matrix : Fin 14 → Finset (Fin 14) := ![
  {0,1,2,3,4,5,6,7,8,9,10,11,12,13},
  {1,2,3,4,5,6,7,8,9,10,11,12,13},
  {2,4,10,11},
  {3,4,5,6,7,8,9,10,12,13},
  {4,10},
  {5,6,7,8,9,12,13},
  {6,8,9,13},
  {7,8,9,12},
  {8,9},
  {9},
  {10},
  {11},
  {12},
  {13}]

def split0Paths (u v : Fin 14) : List (Fin 14) :=
  match u.val, v.val with
  | 0, 1 => [1]
  | 0, 2 => [1,2]
  | 0, 3 => [1,3]
  | 0, 4 => [1,3,4]
  | 0, 5 => [1,3,5]
  | 0, 6 => [1,3,5,6]
  | 0, 7 => [1,3,5,7]
  | 0, 8 => [1,3,5,7,8]
  | 0, 9 => [1,3,5,7,8,9]
  | 0, 10 => [1,3,4,10]
  | 0, 11 => [1,2,11]
  | 0, 12 => [1,3,5,7,12]
  | 0, 13 => [1,3,5,6,13]
  | 1, 2 => [2]
  | 1, 3 => [3]
  | 1, 4 => [3,4]
  | 1, 5 => [3,5]
  | 1, 6 => [3,5,6]
  | 1, 7 => [3,5,7]
  | 1, 8 => [3,5,7,8]
  | 1, 9 => [3,5,7,8,9]
  | 1, 10 => [3,4,10]
  | 1, 11 => [2,11]
  | 1, 12 => [3,5,7,12]
  | 1, 13 => [3,5,6,13]
  | 2, 4 => [4]
  | 2, 10 => [4,10]
  | 2, 11 => [11]
  | 3, 4 => [4]
  | 3, 5 => [5]
  | 3, 6 => [5,6]
  | 3, 7 => [5,7]
  | 3, 8 => [5,7,8]
  | 3, 9 => [5,7,8,9]
  | 3, 10 => [4,10]
  | 3, 12 => [5,7,12]
  | 3, 13 => [5,6,13]
  | 4, 10 => [10]
  | 5, 6 => [6]
  | 5, 7 => [7]
  | 5, 8 => [7,8]
  | 5, 9 => [7,8,9]
  | 5, 12 => [7,12]
  | 5, 13 => [6,13]
  | 6, 8 => [8]
  | 6, 9 => [8,9]
  | 6, 13 => [13]
  | 7, 8 => [8]
  | 7, 9 => [8,9]
  | 7, 12 => [12]
  | 8, 9 => [9]
  | _, _ => []

theorem split0Cert :
    MatrixCertificate splitGall.edges split0Matrix split0Paths := by decide

def split1Matrix : Fin 14 → Finset (Fin 14) := ![
  {0,1,2,3,4,5,6,7,8,9,10,11,12,13},
  {1,2,3,4,5,6,7,8,9,10,11,12,13},
  {2,4,10,11},
  {3,5,6,7,8,9,12,13},
  {4,10},
  {5,6,7,8,9,12,13},
  {6,8,9,13},
  {7,12},
  {8,9},
  {9},
  {10},
  {11},
  {12},
  {13}]

def split1Paths (u v : Fin 14) : List (Fin 14) :=
  match u.val, v.val with
  | 0, 1 => [1]
  | 0, 2 => [1,2]
  | 0, 3 => [1,3]
  | 0, 4 => [1,2,4]
  | 0, 5 => [1,3,5]
  | 0, 6 => [1,3,5,6]
  | 0, 7 => [1,3,5,7]
  | 0, 8 => [1,3,5,6,8]
  | 0, 9 => [1,3,5,6,8,9]
  | 0, 10 => [1,2,4,10]
  | 0, 11 => [1,2,11]
  | 0, 12 => [1,3,5,7,12]
  | 0, 13 => [1,3,5,6,13]
  | 1, 2 => [2]
  | 1, 3 => [3]
  | 1, 4 => [2,4]
  | 1, 5 => [3,5]
  | 1, 6 => [3,5,6]
  | 1, 7 => [3,5,7]
  | 1, 8 => [3,5,6,8]
  | 1, 9 => [3,5,6,8,9]
  | 1, 10 => [2,4,10]
  | 1, 11 => [2,11]
  | 1, 12 => [3,5,7,12]
  | 1, 13 => [3,5,6,13]
  | 2, 4 => [4]
  | 2, 10 => [4,10]
  | 2, 11 => [11]
  | 3, 5 => [5]
  | 3, 6 => [5,6]
  | 3, 7 => [5,7]
  | 3, 8 => [5,6,8]
  | 3, 9 => [5,6,8,9]
  | 3, 12 => [5,7,12]
  | 3, 13 => [5,6,13]
  | 4, 10 => [10]
  | 5, 6 => [6]
  | 5, 7 => [7]
  | 5, 8 => [6,8]
  | 5, 9 => [6,8,9]
  | 5, 12 => [7,12]
  | 5, 13 => [6,13]
  | 6, 8 => [8]
  | 6, 9 => [8,9]
  | 6, 13 => [13]
  | 7, 12 => [12]
  | 8, 9 => [9]
  | _, _ => []

theorem split1Cert :
    MatrixCertificate (switching splitGall (chosenSwitches 0)) split1Matrix split1Paths := by decide

def split2Matrix : Fin 14 → Finset (Fin 14) := ![
  {0,1,2,3,4,5,6,7,8,9,10,11,12,13},
  {1,2,3,4,5,6,7,8,9,10,11,12,13},
  {2,4,10,11},
  {3,5,6,7,8,9,12,13},
  {4,10},
  {5,6,7,8,9,12,13},
  {6,13},
  {7,8,9,12},
  {8,9},
  {9},
  {10},
  {11},
  {12},
  {13}]

def split2Paths (u v : Fin 14) : List (Fin 14) :=
  match u.val, v.val with
  | 0, 1 => [1]
  | 0, 2 => [1,2]
  | 0, 3 => [1,3]
  | 0, 4 => [1,2,4]
  | 0, 5 => [1,3,5]
  | 0, 6 => [1,3,5,6]
  | 0, 7 => [1,3,5,7]
  | 0, 8 => [1,3,5,7,8]
  | 0, 9 => [1,3,5,7,8,9]
  | 0, 10 => [1,2,4,10]
  | 0, 11 => [1,2,11]
  | 0, 12 => [1,3,5,7,12]
  | 0, 13 => [1,3,5,6,13]
  | 1, 2 => [2]
  | 1, 3 => [3]
  | 1, 4 => [2,4]
  | 1, 5 => [3,5]
  | 1, 6 => [3,5,6]
  | 1, 7 => [3,5,7]
  | 1, 8 => [3,5,7,8]
  | 1, 9 => [3,5,7,8,9]
  | 1, 10 => [2,4,10]
  | 1, 11 => [2,11]
  | 1, 12 => [3,5,7,12]
  | 1, 13 => [3,5,6,13]
  | 2, 4 => [4]
  | 2, 10 => [4,10]
  | 2, 11 => [11]
  | 3, 5 => [5]
  | 3, 6 => [5,6]
  | 3, 7 => [5,7]
  | 3, 8 => [5,7,8]
  | 3, 9 => [5,7,8,9]
  | 3, 12 => [5,7,12]
  | 3, 13 => [5,6,13]
  | 4, 10 => [10]
  | 5, 6 => [6]
  | 5, 7 => [7]
  | 5, 8 => [7,8]
  | 5, 9 => [7,8,9]
  | 5, 12 => [7,12]
  | 5, 13 => [6,13]
  | 6, 13 => [13]
  | 7, 8 => [8]
  | 7, 9 => [8,9]
  | 7, 12 => [12]
  | 8, 9 => [9]
  | _, _ => []

theorem split2Cert :
    MatrixCertificate (switching splitGall (chosenSwitches 1)) split2Matrix split2Paths := by decide

def split3Matrix : Fin 14 → Finset (Fin 14) := ![
  {0,1,2,3,4,5,6,7,8,9,10,11,12,13},
  {1,2,3,4,5,6,7,8,9,10,11,12,13},
  {2,11},
  {3,4,5,6,7,8,9,10,12,13},
  {4,10},
  {5,6,7,8,9,12,13},
  {6,13},
  {7,8,9,12},
  {8,9},
  {9},
  {10},
  {11},
  {12},
  {13}]

def split3Paths (u v : Fin 14) : List (Fin 14) :=
  match u.val, v.val with
  | 0, 1 => [1]
  | 0, 2 => [1,2]
  | 0, 3 => [1,3]
  | 0, 4 => [1,3,4]
  | 0, 5 => [1,3,5]
  | 0, 6 => [1,3,5,6]
  | 0, 7 => [1,3,5,7]
  | 0, 8 => [1,3,5,7,8]
  | 0, 9 => [1,3,5,7,8,9]
  | 0, 10 => [1,3,4,10]
  | 0, 11 => [1,2,11]
  | 0, 12 => [1,3,5,7,12]
  | 0, 13 => [1,3,5,6,13]
  | 1, 2 => [2]
  | 1, 3 => [3]
  | 1, 4 => [3,4]
  | 1, 5 => [3,5]
  | 1, 6 => [3,5,6]
  | 1, 7 => [3,5,7]
  | 1, 8 => [3,5,7,8]
  | 1, 9 => [3,5,7,8,9]
  | 1, 10 => [3,4,10]
  | 1, 11 => [2,11]
  | 1, 12 => [3,5,7,12]
  | 1, 13 => [3,5,6,13]
  | 2, 11 => [11]
  | 3, 4 => [4]
  | 3, 5 => [5]
  | 3, 6 => [5,6]
  | 3, 7 => [5,7]
  | 3, 8 => [5,7,8]
  | 3, 9 => [5,7,8,9]
  | 3, 10 => [4,10]
  | 3, 12 => [5,7,12]
  | 3, 13 => [5,6,13]
  | 4, 10 => [10]
  | 5, 6 => [6]
  | 5, 7 => [7]
  | 5, 8 => [7,8]
  | 5, 9 => [7,8,9]
  | 5, 12 => [7,12]
  | 5, 13 => [6,13]
  | 6, 13 => [13]
  | 7, 8 => [8]
  | 7, 9 => [8,9]
  | 7, 12 => [12]
  | 8, 9 => [9]
  | _, _ => []

theorem split3Cert :
    MatrixCertificate (switching splitGall (chosenSwitches 2)) split3Matrix split3Paths := by decide


theorem split_valid : Valid splitGall := by
  refine ⟨by decide, ?_, ?_⟩
  · intro v
    apply (matrix_reach split0Cert splitGall.root v).mpr
    exact (show ∀ w : Fin 14, w ∈ split0Matrix splitGall.root by decide) v
  · apply acyclic_of_rank (fun v : Fin 14 => v.val)
    decide

theorem split_visible : ReticulationVisible splitGall := by
  let tips : Fin 2 → Fin 5 := ![1,0]
  let A : Fin 2 → Finset (Fin 14) := ![Finset.univ \ {4,10}, Finset.univ \ {8,9}]
  intro i
  refine ⟨tips i, ?_⟩
  intro h
  have hc : ∀ j : Fin 2, ∀ u v : Fin 14, u ∈ A j →
      (u,v) ∈ withoutVertex splitGall.edges (splitGall.retic j) → v ∈ A j := by
    unfold A
    decide
  have hr : ∀ j : Fin 2, splitGall.root ∈ A j := by unfold A; decide
  have hn : ∀ j : Fin 2, splitGall.leaf (tips j) ∉ A j := by unfold A tips; decide
  exact hn i (reach_stays_in (hc i) (hr i) h)

theorem split_separated : Separated splitGall commonCluster := by
  refine ⟨3,5,by decide,?_,?_⟩
  · rw [cluster_of_certificate split0Cert]
    decide
  · let A : Finset (Fin 14) := {0,1,2,3,4,10,11}
    have hc : ∀ u v : Fin 14, u ∈ A →
        (u,v) ∈ undirectedAfter splitGall.edges 3 5 → v ∈ A := by unfold A; decide
    intro h
    exact (show 5 ∉ A by unfold A; decide)
      (reach_stays_in hc (show 3 ∈ A by unfold A; decide) h)

theorem middle_separated : Separated middle commonCluster := by
  refine ⟨1,3,by decide,?_,?_⟩
  · rw [cluster_of_certificate middle_certificate]
    decide
  · let A : Finset (Fin 10) := {0,1,2,6,7}
    have hc : ∀ u v : Fin 10, u ∈ A →
        (u,v) ∈ undirectedAfter middle.edges 1 3 → v ∈ A := by unfold A; decide
    intro h
    exact (show 3 ∉ A by unfold A; decide)
      (reach_stays_in hc (show 1 ∈ A by unfold A; decide) h)

theorem split_exact : error splitGall inputTrees chosenSwitches = 0 := by
  have h0 : display splitGall (chosenSwitches 0) = inputTrees 0 := by
    change graphClades (switching splitGall (chosenSwitches 0)) splitGall.leaf = _
    rw [clades_of_certificate split1Cert]
    decide
  have h1 : display splitGall (chosenSwitches 1) = inputTrees 1 := by
    change graphClades (switching splitGall (chosenSwitches 1)) splitGall.leaf = _
    rw [clades_of_certificate split2Cert]
    decide
  have h2 : display splitGall (chosenSwitches 2) = inputTrees 2 := by
    change graphClades (switching splitGall (chosenSwitches 2)) splitGall.leaf = _
    rw [clades_of_certificate split3Cert]
    decide

  simp only [error, h0, h1, h2]
  decide

/-- A bridge separating the common cluster carries no cost on these inputs. -/
theorem separated_optimum (we wr : ℕ) :
    IsLeast {z : ℕ | ∃ n k : ℕ, ∃ N : Network n k 5,
      Valid N ∧ ReticulationVisible N ∧ Separated N commonCluster ∧
      networkCost N inputTrees we wr = z}
      (min (4 * we) (2 * wr)) := by
  constructor
  · by_cases h : 2 * wr ≤ 4 * we
    · refine ⟨14,2,splitGall,split_valid,split_visible,split_separated,?_⟩
      apply Nat.le_antisymm _ (networkCost_lower _ _ _)
      apply le_trans (networkCost_le_score _ _ chosenSwitches _ _)
      simp [score, split_exact, min_eq_right h, Nat.mul_comm wr 2]
    · refine ⟨10,0,middle,middle_valid,(fun i => Fin.elim0 i),middle_separated,?_⟩
      rw [middle_networkCost]
      exact (min_eq_left (by omega)).symm
  · rintro z ⟨n,k,N,_,_,_,rfl⟩
    exact networkCost_lower N we wr


open scoped symmDiff

theorem rf_include {l : ℕ} {A : Clades l} (B : Clades l) {C : Finset (Fin l)}
    (h : C ∈ A) :
    rf A (insert C B) + (if C ∈ B then 0 else 1) = rf A B := by
  by_cases hb : C ∈ B
  · simp [hb, Finset.insert_eq_of_mem]
  · have hd : A ∆ insert C B = (A ∆ B).erase C := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hx : x = C
      · subst x
        simp [h]
      · simp [hx]
    have hm : C ∈ A ∆ B := by simp [Finset.mem_symmDiff, h, hb]
    unfold rf
    rw [hd, ite_eq_right hb, Finset.card_erase_add_one hm]

/-- Every consensus cluster belongs to every nearest display in any optimum
    on this input, including at the weight tie. -/
theorem consensus_nearest {n k : ℕ} (N : Network n k 5) (we wr : ℕ) (hw : 0 < we)
    (ho : networkCost N inputTrees we wr = min (4 * we) (2 * wr))
    (C : Finset (Fin 5)) (hc : ∀ j : Fin 3, C ∈ inputTrees j)
    (i : Fin 3) (t : Switch k)
    (ht : embeddingCost N (inputTrees i) = rf (inputTrees i) (display N t)) :
    C ∈ display N t := by
  classical
  have each : ∀ j : Fin 3, ∃ u : Switch k,
      embeddingCost N (inputTrees j) = rf (inputTrees j) (display N u) := by
    intro j
    obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_inf'
      (s := (Finset.univ : Finset (Switch k))) Finset.univ_nonempty
      (fun u => rf (inputTrees j) (display N u))
    exact ⟨u,hu⟩
  choose q hq using each
  let s : Fin 3 → Switch k := fun j => if j = i then t else q j
  have hs (j : Fin 3) : embeddingCost N (inputTrees j) =
      rf (inputTrees j) (display N (s j)) := by
    by_cases h : j = i
    · subst j
      simpa [s] using ht
    · simpa [s,h] using hq j
  let F : Switch k → Clades 5 := fun u => insert C (display N u)
  have lo := weighted_lower F inputTrees s we wr input_rf_distances.2.1
    (by have := input_rf_distances.1; omega)
    (by have := input_rf_distances.2.2; omega)
  rw [← ho] at lo
  simp only [networkCost, hs] at lo
  have ub := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right lo) hw
  have h (j : Fin 3) :
      rf (inputTrees j) (F (s j)) + (if C ∈ display N (s j) then 0 else 1) =
      rf (inputTrees j) (display N (s j)) := rf_include _ (hc j)
  unfold chosenError at ub
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  suffices C ∈ display N (s i) by simpa [s] using this
  have p0 : C ∈ display N (s 0) := by
    by_contra hn
    rw [ite_eq_right hn] at h0
    omega
  have p1 : C ∈ display N (s 1) := by
    by_contra hn
    rw [ite_eq_right hn] at h1
    omega
  have p2 : C ∈ display N (s 2) := by
    by_contra hn
    rw [ite_eq_right hn] at h2
    omega
  fin_cases i
  · exact p0
  · exact p1
  · exact p2

end VisibleObstruction
