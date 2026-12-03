import RowParallel.Defs

open scoped BigOperators

namespace RowParallel

/-- A root traversal visits a vertex exactly once and with the unique path distance. -/
theorem walk_correct {n : ℕ} (tree : Tree n) (u v : ℕ)
    (hu : u ∈ tree.vertices) (hv : v ∈ tree.vertices) :
    (walk tree u).filter (fun entry => entry.1 == v) = [(v, pathDistance tree u v)] := by
  sorry

/-- For nonnegative edge weights a farthest leaf can start a diameter path. -/
theorem farthest_leaf_diameter {n : ℕ} (tree : Tree n) (x y : Fin n)
    (d : ℝ) (hxy : leafDistance tree x y = some d)
    (hy : ∀ z a, leafDistance tree x z = some a → a ≤ d) :
    ∃ z, leafDistance tree y z = some (diameter tree) := by
  sorry

/-- The exact result of reducing disjoint locus groups in a row. -/
theorem mean_from_shards {n k m : ℕ} (trees : Fin k → Tree n)
    (groups : Fin m → Finset (Fin k))
    (partition : ∀ g, ∃! j, g ∈ groups j) (x y : Fin n) (hxy : x < y) :
    finish (∑ j, (shardStat trees (groups j) x y).1)
      (∑ j, (shardStat trees (groups j) x y).2) = exactMean trees x y := by
  sorry

/-- Order jobs by their starting cost prefix. Only the final job can overrun a bucket. -/
theorem bucket_load_bound (costs : List ℕ) (width bucket maxJob : ℕ)
    (hwidth : 0 < width) (hcost : ∀ t ∈ costs, t ≤ maxJob) :
    bucketLoad costs width bucket ≤ width + maxJob := by
  sorry

/-- Row sharding needs at most one extra partial row per processor. -/
theorem shard_count_bound {n : ℕ} (costs : Fin n → List ℕ)
    (processors : ℕ) (hp : 0 < processors) (hpn : processors ≤ n) :
    (∑ x, groupCount (costs x) (ceilDiv (work costs) processors)) ≤ n + processors := by
  sorry

/-- The processor-count restriction absorbs the per-row scheduling costs. -/
theorem small_tree_time_bound (n total input maxTree processors c : ℕ)
    (hp : 0 < processors) (hpn : processors ≤ n)
    (hn : n * n ≤ total) (hu : input ≤ total) (hs : maxTree ≤ c * n) :
    ceilDiv total processors + n + maxTree + Nat.log2 (1 + input)
      ≤ (c + 5) * ceilDiv total processors := by
  sorry

end RowParallel
