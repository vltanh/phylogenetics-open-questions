module

public import SharedClusters.ShellDefs

@[expose] public section
namespace SharedClustersChallenge

open Finset SharedClusters SharedClusters.UniformLength Relation
open scoped Classical

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

omit [Fintype X] [DecidableEq X] in
theorem linked_symm {x y : X} (h : Linked P Q x y) : Linked P Q y x := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem reach_symm {x y : X} (h : Reach P Q x y) : Reach P Q y x := by
  sorry

omit [DecidableEq X] in
theorem mem_atom (x y : X) : y ∈ atom P Q x ↔ Reach P Q x y := by
  sorry

omit [DecidableEq X] in
theorem self_mem_atom (x : X) : x ∈ atom P Q x := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem common_linked {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Linked P Q x y) : y ∈ S := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem common_reach {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Reach P Q x y) : y ∈ S := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem common_safe {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : Safe P Q x := by
  sorry

omit [DecidableEq X] in
theorem atom_subset_common {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : atom P Q x ⊆ S := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem safe_of_reach {x y : X} (hx : Safe P Q x) (hxy : Reach P Q x y) :
    Safe P Q y := by
  sorry

omit [DecidableEq X] in
theorem common_iff_saturated (S : Finset X) :
    Common P Q S ↔ ∀ x ∈ S, Safe P Q x ∧ atom P Q x ⊆ S := by
  sorry

omit [DecidableEq X] in
theorem atom_common {x : X} (hx : Safe P Q x) : Common P Q (atom P Q x) := by
  sorry

omit [DecidableEq X] in
theorem atom_eq_of_reach {x y : X} (hxy : Reach P Q x y) : atom P Q x = atom P Q y := by
  sorry

omit [DecidableEq X] in
theorem atoms_equal_or_disjoint (x y : X) :
    atom P Q x = atom P Q y ∨ Disjoint (atom P Q x) (atom P Q y) := by
  sorry

theorem common_union {S T : Finset X} (hS : Common P Q S) (hT : Common P Q T) :
    Common P Q (S ∪ T) := by
  sorry

omit [DecidableEq X] in
theorem common_empty : Common P Q (∅ : Finset X) := by
  sorry

theorem common_biUnion {R : Finset X} (hR : ∀ x ∈ R, Safe P Q x) :
    Common P Q (R.biUnion (atom P Q)) := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem complete_local_family (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Common P Q S ↔ ∃ R : Finset X, (∀ x ∈ R, Safe P Q x) ∧ S = R.biUnion (atom P Q) := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

theorem mem_localCandidates (S : Finset X) :
    S ∈ localCandidates P Q ↔ Candidate P Q S := by
  sorry

theorem candidate_properties {S : Finset X} (hS : Candidate P Q S) :
    Common P Q S ∧ 2 ≤ S.card := by
  sorry

omit [DecidableEq X] in
theorem atom_singleton_of_small {x : X} (hx : (atom P Q x).card < 2) :
    atom P Q x = {x} := by
  sorry

theorem candidate_subset {S : Finset X} (hS : Common P Q S) (hcard : 2 ≤ S.card) :
    ∃ C : Finset X, Candidate P Q C ∧ C ⊆ S := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimal_local_choices (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Candidate P Q S ↔ Common P Q S ∧ 2 ≤ S.card ∧
      ∀ R : Finset X, Common P Q R → 2 ≤ R.card → R ⊆ S → R = S := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

omit [Fintype X] [DecidableEq X] in
theorem weight_mono (w : X → ℕ) {S T : Finset X} (hST : S ⊆ T) :
    weight w S ≤ weight w T := by
  sorry

omit [Fintype X] [DecidableEq X] in
theorem unit_weight (S : Finset X) : weight (fun _ : X => 1) S = S.card := by
  sorry

end

section

theorem two_minima_pair_weight {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℕ) (K : Finset X) {x y a b : X}
    (hxy : x ≠ y) (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K)
    (hfirst : ∀ z ∈ K, w x ≤ w z)
    (hsecond : ∀ z ∈ K, z ≠ x → w y ≤ w z) :
    weight w {x, y} ≤ weight w {a, b} := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem local_weighted_budget (P : PartialPartition X I) (Q : PartialPartition X J) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Common P Q S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ localCandidates P Q, weight w C ≤ k := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem mem_children (T : PhyloTree X) (u C : Finset X) :
    C ∈ children T u ↔ Child T u C := by
  sorry

theorem children_equal_of_meet (T : PhyloTree X) {u C D : Finset X}
    (hC : Child T u C) (hD : Child T u D) {x : X} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  sorry

theorem childMap_eq_some (T : PhyloTree X) (u C : Finset X) (x : X) :
    childMap T u x = some C ↔ Child T u C ∧ x ∈ C := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem literal_child_map_bridge (T : PhyloTree X) (u S : Finset X) :
    SiblingUnion T u S ↔ ∃ A : Set (Finset X),
      ∀ x, x ∈ S ↔ Selected (childMap T u) A x := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem shared_iff_common (T U : PhyloTree X) (S : Finset X) :
    Shared T U S ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Common (childMap T u) (childMap U v) S := by
  sorry

theorem mem_globalCandidates (T U : PhyloTree X) (S : Finset X) :
    S ∈ globalCandidates T U ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Candidate (childMap T u) (childMap U v) S := by
  sorry

theorem global_candidate_properties (T U : PhyloTree X) {S : Finset X}
    (hS : S ∈ globalCandidates T U) : Shared T U S ∧ 2 ≤ S.card := by
  sorry

theorem global_candidate_subset (T U : PhyloTree X) {S : Finset X}
    (hS : Shared T U S) (hcard : 2 ≤ S.card) :
    ∃ C ∈ globalCandidates T U, C ⊆ S := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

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

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem compatible_symm {A B : Finset X} (h : Compatible A B) : Compatible B A := by
  sorry

theorem child_above (T : PhyloTree X) {u C : Finset X}
    (hC : C ∈ T.clades) (hCu : C ⊂ u) :
    ∃ D, Child T u D ∧ C ⊆ D := by
  sorry

theorem leaf_in_child (T : PhyloTree X) {u : Finset X} (_hu : u ∈ T.clades)
    (hc : 2 ≤ u.card) {x : X} (hx : x ∈ u) :
    ∃ C, Child T u C ∧ x ∈ C := by
  sorry

theorem siblingUnion_subset_parent (T : PhyloTree X) {u S : Finset X}
    (hS : SiblingUnion T u S) : S ⊆ u := by
  sorry

theorem siblingUnion_soft (T : PhyloTree X) {u S : Finset X}
    (hu : u ∈ T.clades) (hS : SiblingUnion T u S) : Soft T.clades S := by
  sorry

theorem soft_siblingUnion (T : PhyloTree X) {S : Finset X}
    (hcard : 2 ≤ S.card) (hS : Soft T.clades S) :
    ∃ u ∈ T.clades, SiblingUnion T u S := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem shared_clusters_are_soft (T U : PhyloTree X) {S : Finset X} (hc : 2 ≤ S.card) :
    Shared T U S ↔ Soft (T.clades ∪ U.clades) S := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem compatible_inter {A B C : Finset X} (hA : Compatible A C)
    (hB : Compatible B C) : Compatible (A ∩ B) C := by
  sorry

omit [Fintype X] in
theorem compatible_union_of_meet {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hmeet : (A ∩ B).Nonempty) :
    Compatible (A ∪ B) C := by
  sorry

omit [Fintype X] in
theorem compatible_sdiff_of_outside {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hout : (B \ A).Nonempty) :
    Compatible (A \ B) C := by
  sorry

omit [Fintype X] in
theorem soft_inter {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) : Soft H (A ∩ B) := by
  sorry

omit [Fintype X] in
theorem soft_union_of_meet {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hmeet : (A ∩ B).Nonempty) : Soft H (A ∪ B) := by
  sorry

omit [Fintype X] in
theorem soft_sdiff_of_outside {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hout : (B \ A).Nonempty) : Soft H (A \ B) := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

theorem blocks_equal_of_meet (hP : BlockPartition H P) {B C : Finset X}
    (hB : B ∈ P) (hC : C ∈ P) {x : X} (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  sorry

omit [Fintype X] in
theorem blockUnion_mono {A B : Finset (Finset X)} (hAB : A ⊆ B) :
    blockUnion A ⊆ blockUnion B := by
  sorry

omit [Fintype X] in
theorem subset_blockUnion {A : Finset (Finset X)} {C : Finset X} (hC : C ∈ A) :
    C ⊆ blockUnion A := by
  sorry

theorem block_of_union (hP : BlockPartition H P) (hA : A ⊆ P)
    {C : Finset X} (hC : C ∈ P) {x : X} (hxC : x ∈ C)
    (hxA : x ∈ blockUnion A) : C ∈ A := by
  sorry

theorem blockUnion_subset_iff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion A ⊆ blockUnion B ↔ A ⊆ B := by
  sorry

theorem blockUnion_injective (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (heq : blockUnion A = blockUnion B) : A = B := by
  sorry

omit [Fintype X] in
theorem blockUnion_union (A B : Finset (Finset X)) :
    blockUnion (A ∪ B) = blockUnion A ∪ blockUnion B := by
  sorry

omit [Fintype X] in
theorem blockUnion_insert (C : Finset X) (A : Finset (Finset X)) :
    blockUnion (insert C A) = C ∪ blockUnion A := by
  sorry

theorem blockUnion_inter (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A ∩ B) = blockUnion A ∩ blockUnion B := by
  sorry

theorem blockUnion_sdiff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A \ B) = blockUnion A \ blockUnion B := by
  sorry

theorem blockUnion_nonempty (hP : BlockPartition H P) (hA : A ⊆ P) (hne : A.Nonempty) :
    (blockUnion A).Nonempty := by
  sorry

theorem blockUnion_disjoint (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (hAB : Disjoint A B) : Disjoint (blockUnion A) (blockUnion B) := by
  sorry

theorem blockUnion_not_mem (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    blockUnion A ∉ P := by
  sorry

theorem merge_card (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    (mergeBlocks P A).card + A.card = P.card + 1 := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem merge_rank_decreases {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    (mergeBlocks P A).card < P.card := by
  sorry

theorem merge_preserves_partition {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    BlockPartition H (mergeBlocks P A) := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

omit [Fintype X] in
theorem minimal_exists_inside (hA : Legal H P A) :
    ∃ B, Minimal H P B ∧ B ⊆ A := by
  sorry

omit [Fintype X] in
theorem pair_minimal (hA : Legal H P A) (hc : A.card = 2) : Minimal H P A := by
  sorry

theorem nonempty_sdiff_of_not_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : ¬ A ⊆ B) : (A \ B).Nonempty := by
  sorry

theorem card_split_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card + (A ∩ B).card = A.card := by
  sorry

omit [Fintype X] in
theorem minimal_not_subset (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    ¬ A ⊆ B := by
  sorry

theorem minimal_inter_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  sorry

theorem minimal_difference_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) : (A \ B).card ≤ 1 := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimal_overlap_pairs {H P A B : Finset (Finset X)} (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    A.card = 2 ∧ B.card = 2 ∧ (A \ B).card = 1 ∧ (B \ A).card = 1 := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

omit [Fintype X] in
theorem residual_subset (hB : B ⊆ P) : residualChoice A B ⊆ mergeBlocks P A := by
  sorry

theorem residual_union (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (residualChoice A B) = blockUnion (A ∪ B) := by
  sorry

theorem residual_card (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    (residualChoice A B).card = (B \ A).card + 1 := by
  sorry

theorem merge_residual (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    mergeBlocks (mergeBlocks P A) (residualChoice A B) = mergeBlocks P (A ∪ B) := by
  sorry

omit [Fintype X] in
theorem disjoint_choice_after (_hA : Legal H P A) (hB : Minimal H P B)
    (hAB : Disjoint A B) : Minimal H (mergeBlocks P A) B := by
  sorry

theorem merge_disjoint_commute (hP : BlockPartition H P)
    (hA : Legal H P A) (hB : Legal H P B) (_hAB : Disjoint A B) :
    mergeBlocks (mergeBlocks P A) B = mergeBlocks (mergeBlocks P B) A := by
  sorry

theorem overlap_choice_after (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    Minimal H (mergeBlocks P A) (residualChoice A B) := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem concrete_minimal_diamond {H P Q R : Finset (Finset X)} (hP : BlockPartition H P)
    (hQ : MinimalStep H P Q) (hR : MinimalStep H P R) :
    Q = R ∨ ∃ S, MinimalStep H Q S ∧ MinimalStep H R S := by
  sorry

end

section

variable {α : Type*}

theorem terminal_run_exists (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a) (a : α) :
    ∃ n, TerminalRun R a n := by
  sorry

theorem terminal_length_unique (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R) (a : α) {n m : ℕ}
    (hn : TerminalRun R a n) (hm : TerminalRun R a m) : n = m := by
  sorry

theorem steps_append_terminal (R : α → α → Prop) {a b : α} {n m : ℕ}
    (h : Steps R a b n) (ht : TerminalRun R b m) :
    TerminalRun R a (n + m) := by
  sorry

theorem steps_trans (R : α → α → Prop) {a b c : α} {n m : ℕ}
    (hab : Steps R a b n) (hbc : Steps R b c m) :
    Steps R a c (n + m) := by
  sorry

theorem refined_run_bound (R S : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R)
    (refines : ∀ {a b}, S a b → ∃ k, 0 < k ∧ Steps R a b k)
    (terminal : ∀ a, Terminal S a → Terminal R a)
    (a : α) {n m : ℕ} (hn : TerminalRun S a n)
    (hm : TerminalRun R a m) : n ≤ m := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

theorem minimal_move_legal {P Q : PartitionState H} (h : MinimalMove H P Q) :
    LegalMove H P Q := by
  sorry

theorem minimal_move_decreases {P Q : PartitionState H} (h : MinimalMove H P Q) :
    partitionRank Q < partitionRank P := by
  sorry

theorem minimal_move_diamond : StrongDiamond (MinimalMove H) := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem legal_move_refines {H : Finset (Finset X)} {P Q : PartitionState H} (h : LegalMove H P Q) :
    ∃ k, 0 < k ∧ Steps (MinimalMove H) P Q k := by
  sorry

theorem minimal_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimalMove H) P n := by
  sorry

theorem minimal_run_length_unique {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (MinimalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n = m := by
  sorry

theorem minimal_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n ≤ m := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

omit [Fintype X] in
theorem minimum_cardinality_is_minimal {P A : Finset (Finset X)}
    (hA : Legal H P A) (hmin : ∀ B, Legal H P B → A.card ≤ B.card) :
    Minimal H P A := by
  sorry

theorem whole_choice_legal (P : PartitionState H) (hc : 2 ≤ P.1.card) : Legal H P.1 P.1 := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem terminal_iff_small {H : Finset (Finset X)} (P : PartitionState H) :
    Terminal (MinimalMove H) P ↔ P.1.card ≤ 1 := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

omit [Fintype X] in
theorem singleton_soft (H : Finset (Finset X)) (x : X) : Soft H {x} := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem initial_partition (H : Finset (Finset X)) :
    BlockPartition H (Finset.univ.image (fun x : X => ({x} : Finset X))) := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

omit [Fintype X] in
theorem currentBlocks_subset (A : Finset (CurrentLeaf P)) : currentBlocks P A ⊆ P := by
  sorry

omit [Fintype X] in
theorem mem_currentBlocks (A : Finset (CurrentLeaf P)) (B : CurrentLeaf P) :
    B.1 ∈ currentBlocks P A ↔ B ∈ A := by
  sorry

omit [Fintype X] in
theorem currentBlocks_subset_iff {A B : Finset (CurrentLeaf P)} :
    currentBlocks P A ⊆ currentBlocks P B ↔ A ⊆ B := by
  sorry

omit [Fintype X] in
theorem currentBlocks_card (A : Finset (CurrentLeaf P)) :
    (currentBlocks P A).card = A.card := by
  sorry

omit [Fintype X] in
theorem currentBlocks_asCurrent {A : Finset (Finset X)} (hA : A ⊆ P) :
    currentBlocks P (asCurrent P A) = A := by
  sorry

omit [Fintype X] in
theorem mem_projectClade (C : Finset X) (B : CurrentLeaf P) :
    B ∈ projectClade P C ↔ B.1 ⊆ C := by
  sorry

omit [Fintype X] in
theorem mem_liftCurrent (A : Finset (CurrentLeaf P)) (x : X) :
    x ∈ liftCurrent P A ↔ ∃ B ∈ A, x ∈ B.1 := by
  sorry

theorem liftCurrent_subset_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    liftCurrent P A ⊆ liftCurrent P B ↔ A ⊆ B := by
  sorry

theorem liftCurrent_disjoint_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Disjoint (liftCurrent P A) (liftCurrent P B) ↔ Disjoint A B := by
  sorry

theorem compatible_lifts_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Compatible (liftCurrent P A) (liftCurrent P B) ↔ Compatible A B := by
  sorry

omit [Fintype X] in
theorem project_mono {C D : Finset X} (hCD : C ⊆ D) :
    projectClade P C ⊆ projectClade P D := by
  sorry

theorem compatible_projected (hP : BlockPartition H P) {C D : Finset X}
    (hCD : Compatible C D) : Compatible (projectClade P C) (projectClade P D) := by
  sorry

theorem compatible_singleton {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    Compatible A {x} := by
  sorry

theorem clade_inside_or_projection (hP : BlockPartition H P) {C : Finset X}
    (hC : C ∈ H) :
    (∃ B ∈ P, C ⊆ B) ∨ C = liftCurrent P (projectClade P C) := by
  sorry

theorem compatible_inside_block (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C B : Finset X} (hB : B ∈ P) (hCB : C ⊆ B) : Compatible (liftCurrent P A) C := by
  sorry

theorem compatible_to_projection (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C : Finset X} (hC : Compatible (liftCurrent P A) C) : Compatible A (projectClade P C) := by
  sorry

theorem quotient_soft_iff (T : PhyloTree X) (hP : BlockPartition H P)
    (hT : T.clades ⊆ H) (A : Finset (CurrentLeaf P)) :
    Soft (quotientClades T P) A ↔ Soft T.clades (liftCurrent P A) := by
  sorry

theorem quotient_shared_iff_legal (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    (A : Finset (CurrentLeaf P))
    (hc : 2 ≤ A.card) :
    Shared V W A ↔
      Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  sorry

theorem phyloTree_eq_of_clades {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T U : PhyloTree Y) (h : T.clades = U.clades) : T = U := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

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

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem minimum_card_move_minimal {P Q : PartitionState H} (h : MinimumCardMove H P Q) :
    MinimalMove H P Q := by
  sorry

end

section

theorem weighted_cardinality_tie_is_minimal {X : Type*} [Fintype X] [DecidableEq X] {H P A : Finset (Finset X)} (w : Finset X → ℕ) (hA : Legal H P A)
    (hweight : ∀ B, Legal H P B → weight w A ≤ weight w B)
    (htie : ∀ B, Legal H P B → weight w A = weight w B → A.card ≤ B.card) : Minimal H P A := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem minimum_card_move_exists (P : PartitionState H) (hc : 2 ≤ P.1.card) :
    ∃ Q, MinimumCardMove H P Q := by
  sorry

theorem minimum_card_terminal_small (P : PartitionState H)
    (ht : Terminal (MinimumCardMove H) P) : P.1.card ≤ 1 := by
  sorry

theorem minimum_card_run_minimal (P : PartitionState H) {n : ℕ}
    (h : TerminalRun (MinimumCardMove H) P n) : TerminalRun (MinimalMove H) P n := by
  sorry

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimum_card_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimumCardMove H) P n := by
  sorry

theorem minimum_card_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimumCardMove H) P m) : n ≤ m := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem quotient_minimum_supplies_move (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    {A : Finset (CurrentLeaf P)}
    (hA : MinimumShared V W
      (fun _ => 1) A) :
    Legal (T.clades ∪ U.clades) P (currentBlocks P A) ∧
      ∀ B, Legal (T.clades ∪ U.clades) P B → (currentBlocks P A).card ≤ B.card := by
  sorry

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}

theorem reaches_hard (hC : C ∈ H) (h : accessible H C D) : D ∈ H := by
  sorry

theorem force_inside (h : forces H C D)
    (hd : Compatible D S) (hc : C ⊆ S) : D ⊆ S := by
  sorry

theorem unreachable (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    Compatible C D := by
  sorry

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}
variable [DecidableEq X]

theorem mem_enclosure {x : X} :
    x ∈ enclosure H C ↔ ∃ D ∈ H, accessible H C D ∧ x ∈ D := by
  sorry

theorem in_enclosure (hC : C ∈ H) : C ⊆ enclosure H C := by
  sorry

theorem enclosure_mono (h : accessible H C D) :
    enclosure H D ⊆ enclosure H C := by
  sorry

theorem enclosure_least (hs : Soft H S) (hc : C ⊆ S) :
    enclosure H C ⊆ S := by
  sorry

theorem outside_enclosure (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    enclosure H C ⊆ D ∨ Disjoint (enclosure H C) D := by
  sorry

theorem enclosure_soft (hC : C ∈ H) : Soft H (enclosure H C) := by
  sorry

theorem enclosure_strong (hC : C ∈ H) : Strong H (enclosure H C) := by
  sorry

theorem soft_iff_enclosure (hC : C ∈ H) : Soft H C ↔ enclosure H C = C := by
  sorry

theorem mem_band :
    C ∈ band H U ↔ C ∈ H ∧ enclosure H C = U ∧ C ⊂ U := by
  sorry

theorem band_iff (hC : C ∈ H) : C ∈ band H (enclosure H C) ↔ ¬ Soft H C := by
  sorry

theorem mem_branching :
    U ∈ branching H ↔ (band H U).Nonempty := by
  sorry

theorem proper_accessible (hC : C ∈ H) (hD : D ∈ H) (hn : D.Nonempty)
    (h : D ⊂ enclosure H C) : accessible H C D := by
  sorry

theorem nonempty_band_member (hc : C ∈ band H U) : C.Nonempty := by
  sorry

theorem accessible_strict (hc : C ∈ band H U) (h : accessible H C D) :
    D ⊂ U := by
  sorry

theorem band_component (hc : C ∈ band H U) :
    D ∈ band H U ↔ accessible H C D ∧ accessible H D C := by
  sorry

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}
variable [DecidableEq X]
variable [Fintype X]

theorem shell_strong (hu : U ∈ shells H) : Strong H U := by
  sorry

theorem enclosure_shell (hC : C ∈ H) : enclosure H C ∈ shells H := by
  sorry

theorem branching_shell (hu : U ∈ branching H) : U ∈ shells H := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)} {C D U S Z : Finset X}
    {x y : X}

theorem mem_profile :
    C ∈ profile H U x ↔ C ∈ band H U ∧ x ∈ C := by
  sorry

theorem mem_region :
    y ∈ region H U x ↔ y ∈ U ∧ profile H U y = profile H U x := by
  sorry

theorem in_region (H : Finset (Finset X)) (hx : x ∈ U) : x ∈ region H U x := by
  sorry

theorem region_member (H : Finset (Finset X)) (hx : x ∈ U) :
    region H U x ∈ regions H U := by
  sorry

theorem region_subset (hz : Z ∈ regions H U) : Z ⊆ U := by
  sorry

theorem region_nonempty (hz : Z ∈ regions H U) : Z.Nonempty := by
  sorry

theorem region_unique (hz : Z ∈ regions H U) (hx : x ∈ Z) :
    Z = region H U x := by
  sorry

theorem regions_cover (H : Finset (Finset X)) (U : Finset X) :
    blockUnion (regions H U) = U := by
  sorry

theorem region_band (hz : Z ∈ regions H U) (hc : C ∈ band H U) (hx : x ∈ Z)
    (hxc : x ∈ C) : Z ⊆ C := by
  sorry

theorem soft_region (hs : Soft H S) (hu : S ⊂ U) (hx : x ∈ S) :
    S ⊆ region H U x := by
  sorry

theorem different_regions (hc : C ∈ band H U) (hx : x ∈ C) (hy : y ∈ U) (hyn : y ∉ C) :
    region H U x ≠ region H U y := by
  sorry

theorem many_regions (hu : U ∈ branching H) : 3 ≤ (regions H U).card := by
  sorry

theorem uniform_region (hu : U ∉ branching H) :
    region H U x = U := by
  sorry

theorem region_proper (hu : U ∈ branching H) (hz : Z ∈ regions H U) : Z ⊂ U := by
  sorry

theorem region_soft (hu : Soft H U) (hz : Z ∈ regions H U) : Soft H Z := by
  sorry

theorem region_strong (hu : Strong H U) (hz : Z ∈ regions H U) : Strong H Z := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)} {C D U S Z : Finset X}
    {x y : X}
variable [Fintype X]

theorem group_soft (hu : U ∈ shells H) (hz : Z ∈ regions H U) (hs : S ⊆ Z)
    (hf : ∀ D ∈ shells H, D ⊂ U → ∀ a ∈ S, a ∈ D → D ⊆ S) :
    Soft H S := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U D B C : Finset X}

theorem union_unresolved (hp : BlockPartition H P) (ha : A ⊆ P) (hc : 2 ≤ A.card) :
    Unresolved P (blockUnion A) := by
  sorry

theorem block_strict (hp : BlockPartition H P) (ha : Legal H P A)
    (hb : B ∈ A) : B ⊂ blockUnion A := by
  sorry

theorem unresolved_projection (hp : BlockPartition H P) (hu : Strong H U)
    (hn : Unresolved P U) :
    blockUnion (P.filter fun B => B ⊆ U) = U := by
  sorry

theorem minimal_strong (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : Strong H U) (hn : Unresolved P U) (hs : U ⊆ blockUnion A) :
    U = blockUnion A := by
  sorry

theorem no_between (hp : BlockPartition H P) (ha : Minimal H P A) (hb : B ∈ A)
    (hd : Strong H D) (hbd : B ⊂ D) : blockUnion A ⊆ D := by
  sorry

theorem smallest_shell (H : Finset (Finset X)) (S : Finset X) :
    ∃ U ∈ shells H, S ⊆ U ∧ ∀ D ∈ shells H, D ⊂ U → ¬ S ⊆ D := by
  sorry

theorem minimal_available (hp : BlockPartition H P) (ha : Minimal H P A)
    (hs : blockUnion A ⊆ U) (hm : ∀ D ∈ shells H, D ⊂ U → ¬ blockUnion A ⊆ D)
    (hb : B ∈ A) : Available H U B := by
  sorry

theorem available_group (hp : BlockPartition H P) (ha : A ⊆ P) (hu : U ∈ shells H)
    (hav : ∀ B ∈ A, Available H U B) {Z : Finset X} (hz : Z ∈ regions H U)
    (hs : blockUnion A ⊆ Z) : Soft H (blockUnion A) := by
  sorry

theorem ready_pair_minimal (hp : BlockPartition H P) (hb : B ∈ P)
    (hc : C ∈ P) (hne : B ≠ C) (hr : PairReady H B C) : Minimal H P {B,C} := by
  sorry

theorem whole_is_regions (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : blockUnion A ∈ branching H) : A = regions H (blockUnion A) := by
  sorry

theorem regions_minimal (hp : BlockPartition H P) (hu : U ∈ branching H)
    (hs : regions H U ⊆ P) : Minimal H P (regions H U) := by
  sorry

theorem minimal_iff_ready (hp : BlockPartition H P) :
    Minimal H P A ↔ (∃ B ∈ P, ∃ C ∈ P, B ≠ C ∧ PairReady H B C ∧ A = {B,C}) ∨
      (∃ U ∈ branching H, A = regions H U ∧ A ⊆ P) := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U : Finset X}

theorem remove_pending (hp : BlockPartition H P) (ha : Minimal H P A) :
    pending H (mergeBlocks P A) = (pending H P).erase (blockUnion A) := by
  sorry

theorem pending_charge (hp : BlockPartition H P) (ha : Minimal H P A)
    (f : Finset (Finset X) → ℕ) (hf : ∀ A, A.card = 2 → f A = 0) :
    (∑ U ∈ pending H P, f (regions H U)) =
      f A + ∑ U ∈ pending H (mergeBlocks P A), f (regions H U) := by
  sorry

theorem terminal_partition (hp : BlockPartition H P) (hc : P.card ≤ 1) [Nonempty X] :
    P = {univ} := by
  sorry

theorem pending_empty (H : Finset (Finset X)) :
    pending H {univ} = ∅ := by
  sorry

theorem trace_profile [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Minimal H) P T) (f : Finset (Finset X) → ℕ)
    (hf : ∀ A, A.card = 2 → f A = 0) :
    (T.map f).sum = ∑ U ∈ pending H P, f (regions H U) := by
  sorry

theorem excess_step (hp : BlockPartition H P) (ha : Minimal H P A) :
    excess H P = (A.card - 2) + excess H (mergeBlocks P A) := by
  sorry

theorem terminal_formula [Nonempty X] (S : PartitionState H) {m : ℕ}
    (ht : TerminalRun (MinimalMove H) S m) : S.1.card = 1 + m + excess H S.1 := by
  sorry

theorem legal_step_cost [Nonempty X] (hp : BlockPartition H P) (ha : Legal H P A) :
    (mergeBlocks P A).card + 1 + excess H P ≤ P.card + excess H (mergeBlocks P A) ∧
      ((mergeBlocks P A).card + 1 + excess H P = P.card + excess H (mergeBlocks P A) →
        Minimal H P A) := by
  sorry

theorem trace_optimum [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Legal H) P T) :
    1 + T.length + excess H P ≤ P.card ∧
      (1 + T.length + excess H P = P.card ↔ Trace (Minimal H) P T) := by
  sorry

theorem initial_pending (H : Finset (Finset X)) :
    pending H (univ.image (fun x : X => ({x} : Finset X))) = branching H := by
  sorry

theorem initial_optimum [Nonempty X] (H : Finset (Finset X)) {n : ℕ}
    (ht : TerminalRun (MinimumCardMove H) ⟨_,initial_partition H⟩ n) :
    Fintype.card X = 1 + n + ∑ U ∈ branching H, ((regions H U).card - 2) := by
  sorry

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {F : Finset (Finset (Finset X))} {T V : PhyloTree X} {C A D U : Finset X}

theorem base_exists (T : PhyloTree X) (ha : A.Nonempty) : ∃ U, Base T A U := by
  sorry

theorem base_unique (hu : Base T A U) (hd : Base T A D) : U = D := by
  sorry

theorem arc_forces (h : Arc F C D) : forces (F.biUnion id) C D := by
  sorry

theorem descend (ht : T.clades ∈ F) (hc : C ∈ T.clades) (hd : D ∈ T.clades)
    (hs : D ⊆ C) : ReflTransGen (Arc F) C D := by
  sorry

theorem descend_meeting (ht : T.clades ∈ F) (hv : V.clades ∈ F)
    (hc : C ∈ T.clades) (hu : Base V C U) (hd : Child V U D) {x : X}
    (hx : x ∈ C) (hx' : x ∈ D) : ReflTransGen (Arc F) C D := by
  sorry

theorem clade_occurrence (hf : Forest F) (hc : C ∈ F.biUnion id) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ C ∈ T.clades := by
  sorry

theorem force_path (hf : Forest F) (h : forces (F.biUnion id) C D) :
    ReflTransGen (Arc F) C D := by
  sorry

theorem compact_reachability (hf : Forest F) :
    ReflTransGen (Arc F) C D ↔ accessible (F.biUnion id) C D := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {U A B C D : Finset X} {x y : X}

theorem under_band (hc : C ∈ band H U) (h : accessible H C D) :
    ∃ B ∈ band H U, D ⊆ B := by
  sorry

theorem band_cover (hu : U ∈ branching H) : blockUnion (band H U) = U := by
  sorry

theorem band_size (hc : C ∈ band H U) : 2 ≤ C.card := by
  sorry

theorem exit_below (hc : C ∈ band H U) (ha : A ∈ H) (hs : A ⊆ C) (hn : A ∉ band H U) :
    enclosure H A ⊂ U := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {U A B C D : Finset X} {x y : X}
variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem exits_cover (hf : Forest F) (hu : U ∈ branching (F.biUnion id)) (hx : x ∈ U) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ ∃ C ∈ band (F.biUnion id) U,
      C ∈ T.clades ∧ ∃ A, Child T C A ∧ x ∈ A ∧ A ∉ band (F.biUnion id) U := by
  sorry

theorem nearest_exists {T : PhyloTree X} (hc : C ∈ T.clades) (hp : C ∈ profile H U x) :
    ∃ B, Nearest T H U x B := by
  sorry

theorem nearest_unique {T : PhyloTree X} (hb : Nearest T H U x B) (hc : Nearest T H U x C) :
    B = C := by
  sorry

theorem nearest_mono (hf : Forest F)
    (h : ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
      Nearest T (F.biUnion id) U x B → Nearest T (F.biUnion id) U y B) :
    profile (F.biUnion id) U x ⊆ profile (F.biUnion id) U y := by
  sorry

theorem profile_by_nearest (hf : Forest F) :
    profile (F.biUnion id) U x = profile (F.biUnion id) U y ↔
      ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
        Nearest T (F.biUnion id) U x B ↔ Nearest T (F.biUnion id) U y B := by
  sorry

theorem lower_shell_ready {P : Finset (Finset X)} (hu : U ∈ shells H) (hp : BlockPartition H P)
    (hn : Unresolved P U) (hl : ∀ D ∈ shells H, D ⊂ U → ¬ Unresolved P D)
    (hb : B ∈ P) (hx : x ∈ B) (hu' : x ∈ U) :
    Available H U B ∧ B ⊆ region H U x := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {C E D : Finset X}

theorem accessibility_criterion (hc : C ∈ H) (hd : D ∈ H) (hn : D.Nonempty) :
    accessible H C D ↔ D = C ∨ D ⊂ enclosure H C := by
  sorry

theorem ancestors_comparable (hc : C ∈ H) (he : E ∈ H) (hn : ∀ B ∈ H, B.Nonempty)
    (h : accessible H C D) (h' : accessible H E D) :
    accessible H C E ∨ accessible H E C := by
  sorry

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {C E D : Finset X}
variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem forest_nonempty (hf : Forest F) : ∀ C ∈ F.biUnion id, C.Nonempty := by
  sorry

theorem last_entry (hf : Forest F) (h : accessible (F.biUnion id) C D)
    (hn : ¬ accessible (F.biUnion id) D C) :
    ∃ A B, Arc F A B ∧ accessible (F.biUnion id) C A ∧
      accessible (F.biUnion id) B D ∧ accessible (F.biUnion id) D B ∧
      ¬ accessible (F.biUnion id) D A := by
  sorry

theorem component_parent (hf : Forest F) (rank : Finset X → ℕ)
    (horder : ∀ A B, accessible (F.biUnion id) A B → ¬ accessible (F.biUnion id) B A →
      rank B < rank A)
    {S : Finset X} (he : Arc F E S) (hs : accessible (F.biUnion id) S D)
    (hm : ∀ A B, Arc F A B → accessible (F.biUnion id) B D →
      accessible (F.biUnion id) D B → ¬ accessible (F.biUnion id) D A → rank E ≤ rank A)
    (h : accessible (F.biUnion id) C D) (hn : ¬ accessible (F.biUnion id) D C) :
    accessible (F.biUnion id) C E := by
  sorry

end

end SharedClustersChallenge
