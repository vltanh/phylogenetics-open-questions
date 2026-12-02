import OmaParallel.Defs

namespace OmaParallelChallenge

theorem empty_pair_step_resets_lane (matrix : Option ℕ → Option ℕ → ℤ) (opening : ℤ)
    (a b : List ℕ) (old : PairMove) (nonnegative : 0 ≤ opening) :
    suffixCost matrix opening a b old ≤ suffixCost matrix opening a b (false, false) := by
  sorry

theorem pair_suffix_is_consistent {k : ℕ} (p : AlignmentInput k) (x : Prefix k) (a : Mask k)
    (zeroGap : p.matrix none none = 0) (opening : 0 ≤ p.opening)
    (weights : ∀ i j, 0 ≤ p.weight i j) (step : allowed p x a) :
    lowerBound p x ≤ stepCost p x a + lowerBound p (destination x a) := by
  sorry

theorem lower_bound_vanishes_at_goal {k : ℕ} (p : AlignmentInput k) (x : Prefix k)
    (final : completePrefix p x) : lowerBound p x = 0 := by
  sorry

theorem transition_increases_priority {V : Type} (G : SearchGraph V)
    (ok : wellFormed G) (u v : V) (g c : ℤ) (h : (v, c) ∈ G.arcs u) :
    earlier (key G ⟨u, g, none⟩) (key G ⟨v, g + c, some u⟩) := by
  sorry

theorem bounded_search_finds_optimal_goal {V : Type} [DecidableEq V] (G : SearchGraph V)
    (ok : wellFormed G) (bound : Option ℤ) (s : V) (possible : feasible G bound s)
    {shards : ℕ} (owner : V → Fin shards) (batch : Bool) :
    ∃ e, (run G bound s owner batch).goal = some e ∧ isOptimal G s e := by
  sorry

theorem settled_records_are_distinct_and_optimal {V : Type} [DecidableEq V]
    (G : SearchGraph V) (ok : wellFormed G) (bound : Option ℤ) (s : V)
    (possible : feasible G bound s) {shards : ℕ} (owner : V → Fin shards)
    (batch : Bool) :
    let records := (run G bound s owner batch).settled
    (records.map Label.state).Nodup ∧
      ∀ e ∈ records, (∃ path, Route G s e.state e.cost path) ∧
        ∀ c path, Route G s e.state c path → e.cost ≤ c := by
  sorry

theorem batch_and_serial_agree_on_goal_and_records {V : Type} [DecidableEq V]
    (G : SearchGraph V) (ok : wellFormed G) (bound : Option ℤ) (s : V)
    (possible : feasible G bound s) {shards : ℕ} (owner : V → Fin shards) :
    let parallel := run G bound s owner true
    let serial := run G bound s (fun _ => (0 : Fin 1)) false
    parallel.goal = serial.goal ∧ ∀ e, e ∈ parallel.settled ↔ e ∈ serial.settled := by
  sorry

theorem returned_trace_follows_optimal_arcs {V : Type} [DecidableEq V] (G : SearchGraph V)
    (ok : wellFormed G) (bound : Option ℤ) (s : V) (possible : feasible G bound s)
    {shards : ℕ} (owner : V → Fin shards) (batch : Bool) (e : Label V)
    (found : (run G bound s owner batch).goal = some e) :
    Route G s e.state e.cost
      (traceParents (run G bound s owner batch).settled (G.vertices.length + 1) e) := by
  sorry

theorem alignment_grid_is_well_formed {k : ℕ} (p : AlignmentInput k)
    (zeroGap : p.matrix none none = 0) (opening : 0 ≤ p.opening)
    (weights : ∀ i j, 0 ≤ p.weight i j) :
    wellFormed (gridGraph p) ∧ feasible (gridGraph p) none (gridSource p) := by
  sorry

theorem equal_length_zero_cost_expanded_count (k n : ℕ) (nPositive : 0 < n)
    (rows : 2 ≤ k) :
    let p : AlignmentInput k := ⟨fun _ => List.replicate n 0, fun _ _ => 0, fun _ _ => 1, 0⟩
    (run (gridGraph p) none (gridSource p) (fun _ => (0 : Fin 1)) true).settled.length =
      1 + ((1 + 2 * n) ^ k - (1 + n) ^ k - (2 ^ k - 1)) := by
  sorry

end OmaParallelChallenge
