module

public import FilteredTopology.Model

public section

namespace FilteredTopology

/-- The block factorization of the matching rectangle in Theorem 1. -/
theorem matched_rank {k : ℕ} (a b : Fin k) (U V W D H : StateMatrix k)
    (hU : PositiveMatrix U) (hV : PositiveMatrix V)
    (hW : PositiveMatrix W) (hD : PositiveMatrix D)
    (iU : U.det ≠ 0) (iV : V.det ≠ 0) (iW : W.det ≠ 0) (iD : D.det ≠ 0)
    (iH : H.det ≠ 0) :
    (matched a b U V W D H).rank = k := by
  sorry -- Factor through H and compare the invertible k-by-k retained block.

/-- The Schur complement and positive covariance argument of Theorem 1. -/
theorem crossed_rank {k : ℕ} (a b : Fin k) (U V W D H : StateMatrix k)
    (hU : PositiveMatrix U) (hV : PositiveMatrix V)
    (hW : PositiveMatrix W) (hD : PositiveMatrix D) (hH : PositiveMatrix H)
    (iU : U.det ≠ 0) (iV : V.det ≠ 0) (iW : W.det ≠ 0) (iD : D.det ≠ 0) :
    (crossed a b U V W D H).rank = 2 * k - 1 := by
  sorry -- Split off the anchor block and calculate the kernel of its complement.

-- BEGIN QUARTET TARGET
/-- Theorem 1. Observe the rectangle after fixing two distinct anchor states. -/
theorem quartet_ranks {n m k : ℕ} (t : Tree n m) (p : Parameters m k)
    (ht : t.IsPhylo) (hp : p.admissible t)
    (leaves : Fin 6 ↪ Fin n) (a b : Fin k) (hab : a ≠ b) :
    let r := rectangle (filtered (joint t p)) leaves a b
    let fits := t.split (leaves 0) (leaves 1) (leaves 2) (leaves 3) ∨
      t.star (leaves 0) (leaves 1) (leaves 2) (leaves 3)
    (fits → r.rank = k) ∧ (¬fits → r.rank = 2 * k - 1) := by
-- END QUARTET TARGET
  sorry -- Prove the positive conditioned-quartet product and apply the two rank lemmas.

-- BEGIN RECOVERY TARGET
/-- Theorem 2. The actual conditional law identifies the leaf-labeled unrooted topology. -/
theorem topology_recovery {n m m' k : ℕ} (hn : 6 ≤ n) (hk : 2 ≤ k)
    (t : Tree n m) (t' : Tree n m') (p : Parameters m k) (p' : Parameters m' k)
    (ht : t.IsPhylo) (ht' : t'.IsPhylo) (hp : p.admissible t) (hp' : p'.admissible t')
    (heq : filtered (joint t p) = filtered (joint t' p')) : SameTopology t t' := by
-- END RECOVERY TARGET
  sorry -- Extend each quartet to six leaves and use Semple–Steel quartet determinacy.

-- BEGIN COLLISION TARGET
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
-- END COLLISION TARGET
  sorry -- Verify the products and normalize the ten complementary pattern classes.

end FilteredTopology
