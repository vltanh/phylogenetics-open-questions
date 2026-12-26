module

public import RowParallel.Defs

open scoped BigOperators

public section

namespace RowParallel

theorem mean_from_shards {n k m : ℕ} (trees : Fin k → Tree n)
    (groups : Fin m → Finset (Fin k))
    (partition : ∀ g, ∃! j, g ∈ groups j) (x y : Fin n)
    (walkAgrees : ∀ g, visitedDistance (trees g) x y = leafDistance (trees g) x y) :
    finish (∑ j, (shardStat trees (groups j) x y).1)
      (∑ j, (shardStat trees (groups j) x y).2) = exactMean trees x y := by
  sorry

theorem farthest_from_four_point {X : Type*} (d : X → X → ℝ) (x y a b : X)
    (farthest : ∀ z, d x z ≤ d x y) (diameterBound : ∀ u v, d u v ≤ d a b)
    (fourPoint : d x y + d a b ≤ max (d x a + d y b) (d x b + d y a)) :
    d y a = d a b ∨ d y b = d a b := by
  sorry

theorem bucket_load_bound (costs : List ℕ) (width bucket maxJob : ℕ)
    (hwidth : 0 < width) (hcost : ∀ t ∈ costs, t ≤ maxJob) :
    bucketLoad costs width bucket ≤ width + maxJob := by
  sorry

theorem shard_count_bound {n : ℕ} (costs : Fin n → List ℕ)
    (processors : ℕ) (hp : 0 < processors) (hpn : processors ≤ n) :
    (∑ x, groupCount (costs x) (ceilDiv (work costs) processors)) ≤ n + processors := by
  sorry

theorem small_tree_time_bound (n total input maxTree processors c : ℕ)
    (hp : 0 < processors) (hpn : processors ≤ n)
    (hn : n * n ≤ total) (hu : input ≤ total) (hs : maxTree ≤ c * n) :
    ceilDiv total processors + n + maxTree + Nat.log2 (1 + input)
      ≤ (c + 5) * ceilDiv total processors := by
  sorry

end RowParallel
