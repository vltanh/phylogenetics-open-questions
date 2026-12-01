import SharedClusters.Defs
import SharedClusters.RunDefs

namespace SharedClustersChallenge

open SharedClusters
open SharedClusters.UniformLength

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem complete_local_family (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Common P Q S ↔ ∃ R : Finset X, (∀ x ∈ R, Safe P Q x) ∧ S = R.biUnion (atom P Q) := by
  sorry

theorem minimal_local_choices (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Candidate P Q S ↔ Common P Q S ∧ 2 ≤ S.card ∧
      ∀ R : Finset X, Common P Q R → 2 ≤ R.card → R ⊆ S → R = S := by
  sorry

theorem local_weighted_budget (P : PartialPartition X I) (Q : PartialPartition X J) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Common P Q S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ localCandidates P Q, weight w C ≤ k := by
  sorry

theorem literal_child_map_bridge (T : PhyloTree X) (u S : Finset X) :
    SiblingUnion T u S ↔ ∃ A : Set (Finset X),
      ∀ x, x ∈ S ↔ Selected (childMap T u) A x := by
  sorry

theorem global_weighted_budget (T U : PhyloTree X) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ globalCandidates T U, weight w C ≤ k := by
  sorry

theorem candidate_optimum_equivalence (T U : PhyloTree X) (w : X → ℕ) (S : Finset X)
    (hS : S ∈ globalCandidates T U) :
    MinimumCandidate T U w S ↔ MinimumShared T U w S := by
  sorry

theorem minimum_exists_in_pool (T U : PhyloTree X) (w : X → ℕ)
    (h : ∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card) :
    ∃ S ∈ globalCandidates T U, MinimumShared T U w S := by
  sorry

theorem shared_clusters_are_soft (T U : PhyloTree X) {S : Finset X} (hc : 2 ≤ S.card) :
    Shared T U S ↔ Soft (T.clades ∪ U.clades) S := by
  sorry

theorem quotient_tree_exists {H P : Finset (Finset X)} (T : PhyloTree X) (hP : BlockPartition H P) :
    ∃ V : PhyloTree (CurrentLeaf P), V.clades = quotientClades T P := by
  sorry

theorem literal_quotient_shared_iff (T U : PhyloTree X) {P : Finset (Finset X)}
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    (A : Finset (CurrentLeaf P)) (hc : 2 ≤ A.card) :
    Shared V W A ↔ Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  sorry

theorem merge_preserves_partition {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    BlockPartition H (mergeBlocks P A) := by
  sorry

theorem merge_rank_decreases {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    (mergeBlocks P A).card < P.card := by
  sorry

theorem minimal_overlap_pairs {H P A B : Finset (Finset X)} (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    A.card = 2 ∧ B.card = 2 ∧ (A \ B).card = 1 ∧ (B \ A).card = 1 := by
  sorry

theorem concrete_minimal_diamond {H P Q R : Finset (Finset X)} (hP : BlockPartition H P)
    (hQ : MinimalStep H P Q) (hR : MinimalStep H P R) :
    Q = R ∨ ∃ S, MinimalStep H Q S ∧ MinimalStep H R S := by
  sorry

theorem minimal_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimalMove H) P n := by
  sorry

theorem minimal_run_length_unique {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (MinimalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n = m := by
  sorry

theorem legal_move_refines {H : Finset (Finset X)} {P Q : PartitionState H} (h : LegalMove H P Q) :
    ∃ k, 0 < k ∧ Steps (MinimalMove H) P Q k := by
  sorry

theorem minimal_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n ≤ m := by
  sorry

theorem minimum_card_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimumCardMove H) P n := by
  sorry

theorem minimum_card_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimumCardMove H) P m) : n ≤ m := by
  sorry

theorem weighted_cardinality_tie_is_minimal {H P A : Finset (Finset X)} (w : Finset X → ℕ) (hA : Legal H P A)
    (hweight : ∀ B, Legal H P B → weight w A ≤ weight w B)
    (htie : ∀ B, Legal H P B → weight w A = weight w B → A.card ≤ B.card) : Minimal H P A := by
  sorry

theorem initial_partition (H : Finset (Finset X)) :
    BlockPartition H (Finset.univ.image (fun x : X => ({x} : Finset X))) := by
  sorry

theorem terminal_iff_small {H : Finset (Finset X)} (P : PartitionState H) :
    Terminal (MinimalMove H) P ↔ P.1.card ≤ 1 := by
  sorry

theorem two_minima_pair_weight (w : X → ℕ) (K : Finset X) {x y a b : X}
    (hxy : x ≠ y) (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K)
    (hfirst : ∀ z ∈ K, w x ≤ w z)
    (hsecond : ∀ z ∈ K, z ≠ x → w y ≤ w z) :
    weight w {x, y} ≤ weight w {a, b} := by
  sorry

end SharedClustersChallenge
