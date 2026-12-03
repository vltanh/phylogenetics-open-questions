module

public import FilteredTopology.Results

public section

namespace FilteredTopologyChallenge

open FilteredTopology

/-- Theorem 1. Observe the rectangle after fixing two distinct anchor states. -/
theorem quartet_ranks {n m k : ℕ} (t : Tree n m) (p : Parameters m k)
    (ht : t.IsPhylo) (hp : p.admissible t)
    (leaves : Fin 6 ↪ Fin n) (a b : Fin k) (hab : a ≠ b) :
    let r := rectangle (filtered (joint t p)) leaves a b
    let fits := t.split (leaves 0) (leaves 1) (leaves 2) (leaves 3) ∨
      t.star (leaves 0) (leaves 1) (leaves 2) (leaves 3)
    (fits → r.rank = k) ∧ (¬fits → r.rank = 2 * k - 1) := by
  exact FilteredTopology.quartet_ranks t p ht hp leaves a b hab

/-- Theorem 2. The actual conditional law identifies the leaf-labeled unrooted topology. -/
theorem topology_recovery {n m m' k : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k)
    (t : Tree n m) (t' : Tree n m') (p : Parameters m k) (p' : Parameters m' k)
    (ht : t.IsPhylo) (ht' : t'.IsPhylo) (hp : p.admissible t) (hp' : p'.admissible t')
    (heq : filtered (joint t p) = filtered (joint t' p')) : SameTopology t t' := by
  exact FilteredTopology.topology_recovery hn hk t t' p p' ht ht' hp hp' heq

/-- Theorem 3. These positive binary models have equal filtered laws and different trees. -/
theorem five_leaf_collision :
    let t := twoCherries firstOrder
    let t' := twoCherries secondOrder
    let p := continuousBinary firstFidelity
    let p' := continuousBinary secondFidelity
    t.IsPhylo ∧ t'.IsPhylo ∧ p.admissible t ∧ p'.admissible t' ∧
      (∀ v, v ≠ t.root → 0 < firstFidelity v ∧ firstFidelity v < 1) ∧
      (∀ v, v ≠ t'.root → 0 < secondFidelity v ∧ secondFidelity v < 1) ∧
      ¬SameTopology t t' ∧ filtered (joint t p) = filtered (joint t' p') := by
  exact FilteredTopology.five_leaf_collision

end FilteredTopologyChallenge
