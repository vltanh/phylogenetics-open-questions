import SegmentSkeletons.Model

open SegmentSkeletons

namespace SegmentSkeletonsChallenge

theorem singleton_pair_eligibility {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (K : Alignment n) (hK : feasible I (long I) ∅ K) (ordered : Bool)
    (u v : Segment n) (shortU : I.length u = 1) (shortV : I.length v = 1)
    (allowed : orderedPair u v ∈ I.matches) :
    individuallyFeasible I K ordered u v ↔
      ¬ Relation.TransGen (baseArc I K ordered) (baseBlock I K u) (baseBlock I K v) ∧
      ¬ Relation.TransGen (baseArc I K ordered) (baseBlock I K v) (baseBlock I K u) := by
  sorry

theorem region_is_finest {n k : ℕ} (I : Instance n k) (K : Alignment n) (ordered : Bool)
    (R : Column n → ℕ)
    (orders : ∀ X Y, baseArc I K ordered X Y → R X ≤ R Y)
    (keeps : ∀ u v, I.length u = 1 → I.length v = 1 →
      individuallyFeasible I K ordered u v → R {u} = R {v})
    (X Y : Column n)
    (there : Relation.TransGen (couplingArc I K ordered) X Y)
    (back : Relation.TransGen (couplingArc I K ordered) Y X) :
    R X = R Y := by
  sorry

theorem region_sum {n k r : ℕ} (I : Instance n k) (hI : I.valid)
    (K : Alignment n) (hK : feasible I (long I) ∅ K) (ordered : Bool)
    (R : RegionPartition I K ordered r) :
    completionValue I Finset.univ K ordered =
      ∑ i, completionValue I (regionVertices R.part i)
        (project (regionVertices R.part i) K) ordered := by
  sorry

theorem sum_of_class_optima_bound {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) :
    optimum I Finset.univ F ≤ classBound I F := by
  sorry

theorem compatible_class_optima_exact {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (F : Finset (Pair n)) (L S A : Alignment n)
    (legalL : feasible I (long I) F L) (legalS : feasible I (short I) F S)
    (legalA : feasible I Finset.univ F A) (sameColumns : A.Perm (L ++ S))
    (maxL : (score I L : Value) = optimum I (long I) F)
    (maxS : (score I S : Value) = optimum I (short I) F) :
    (score I A : Value) = optimum I Finset.univ F ∧
      optimum I Finset.univ F = classBound I F := by
  sorry

theorem mixed_cycle_excludes_witnesses {n k m : ℕ} (I : Instance n k) (hI : I.valid)
    (hm : 0 < m) (arrival departure : Fin m → Segment n)
    (cycle : ∀ i, rowOrder I (departure i) (arrival (cyclicNext i)))
    (F : Finset (Pair n)) (A : Alignment n) (legal : feasible I Finset.univ F A) :
    ∃ e ∈ cyclePairs arrival departure, e ∉ usedPairs A := by
  sorry

theorem exhaustive_branch {n k : ℕ} (I : Instance n k)
    (F W : Finset (Pair n)) (fresh : Disjoint F W)
    (exclusion : ∀ A, feasible I Finset.univ F A → ∃ e ∈ W, e ∉ usedPairs A) :
    optimum I Finset.univ F = W.sup (fun e => optimum I Finset.univ (insert e F)) := by
  sorry

theorem vertex_cover_supersequence {n : ℕ} (E : Finset (Pair n))
    (simple : ∀ e ∈ E, e.1 < e.2) (t : ℕ) :
    (∃ w : List (Segment n), supersequence E w ∧ w.length ≤ n + t) ↔
      ∃ C : Column n, cover E C ∧ C.card ≤ t := by
  sorry

theorem singleton_column_count {n k : ℕ} (I : Instance n k) (hI : I.valid)
    (uniform : I.reward = uniformReward I)
    (F : Finset (Pair n)) (S : Alignment n) (hS : feasible I (short I) F S) :
    score I S = ((short I).card : ℤ) - S.length := by
  sorry

theorem greedy_skeleton_gap (m : ℕ) (hm : 3 ≤ m) :
    ∃ (I : Instance (2 * m + 2) 2) (K : Alignment (2 * m + 2)),
      I.valid ∧ transitiveMatches I ∧ I.reward = uniformReward I ∧ feasible I (long I) ∅ K ∧
      (score I K : Value) = optimum I (long I) ∅ ∧
      (∀ R : Alignment (2 * m + 2), feasible I (long I) ∅ R →
        (score I R : Value) = optimum I (long I) ∅ → R = K) ∧
      completionValue I Finset.univ K false = (2 : Value) ∧
      optimum I Finset.univ ∅ = ((m : ℤ) : Value) := by
  sorry

end SegmentSkeletonsChallenge
