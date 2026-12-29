module

public import SharedClusters

@[expose] public section
namespace SharedClustersChallenge

open Finset SharedClusters SharedClusters.UniformLength Relation
open scoped Classical

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

omit [Fintype X] [DecidableEq X] in
theorem linked_symm {x y : X} (h : Linked P Q x y) : Linked P Q y x := by
  exact SharedClusters.linked_symm h

omit [Fintype X] [DecidableEq X] in
theorem reach_symm {x y : X} (h : Reach P Q x y) : Reach P Q y x := by
  exact SharedClusters.reach_symm h

omit [DecidableEq X] in
theorem mem_atom (x y : X) : y ∈ atom P Q x ↔ Reach P Q x y := by
  exact SharedClusters.mem_atom x y

omit [DecidableEq X] in
theorem self_mem_atom (x : X) : x ∈ atom P Q x := by
  exact SharedClusters.self_mem_atom x

omit [Fintype X] [DecidableEq X] in
theorem common_linked {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Linked P Q x y) : y ∈ S := by
  exact SharedClusters.common_linked hS hx hxy

omit [Fintype X] [DecidableEq X] in
theorem common_reach {S : Finset X} (hS : Common P Q S)
    {x y : X} (hx : x ∈ S) (hxy : Reach P Q x y) : y ∈ S := by
  exact SharedClusters.common_reach hS hx hxy

omit [Fintype X] [DecidableEq X] in
theorem common_safe {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : Safe P Q x := by
  exact SharedClusters.common_safe hS hx

omit [DecidableEq X] in
theorem atom_subset_common {S : Finset X} (hS : Common P Q S)
    {x : X} (hx : x ∈ S) : atom P Q x ⊆ S := by
  exact SharedClusters.atom_subset_common hS hx

omit [Fintype X] [DecidableEq X] in
theorem safe_of_reach {x y : X} (hx : Safe P Q x) (hxy : Reach P Q x y) :
    Safe P Q y := by
  exact SharedClusters.safe_of_reach hx hxy

omit [DecidableEq X] in
theorem common_iff_saturated (S : Finset X) :
    Common P Q S ↔ ∀ x ∈ S, Safe P Q x ∧ atom P Q x ⊆ S := by
  exact SharedClusters.common_iff_saturated S

omit [DecidableEq X] in
theorem atom_common {x : X} (hx : Safe P Q x) : Common P Q (atom P Q x) := by
  exact SharedClusters.atom_common hx

omit [DecidableEq X] in
theorem atom_eq_of_reach {x y : X} (hxy : Reach P Q x y) : atom P Q x = atom P Q y := by
  exact SharedClusters.atom_eq_of_reach hxy

omit [DecidableEq X] in
theorem atoms_equal_or_disjoint (x y : X) :
    atom P Q x = atom P Q y ∨ Disjoint (atom P Q x) (atom P Q y) := by
  exact SharedClusters.atoms_equal_or_disjoint x y

theorem common_union {S T : Finset X} (hS : Common P Q S) (hT : Common P Q T) :
    Common P Q (S ∪ T) := by
  exact SharedClusters.common_union hS hT

omit [DecidableEq X] in
theorem common_empty : Common P Q (∅ : Finset X) := by
  exact SharedClusters.common_empty

theorem common_biUnion {R : Finset X} (hR : ∀ x ∈ R, Safe P Q x) :
    Common P Q (R.biUnion (atom P Q)) := by
  exact SharedClusters.common_biUnion hR

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem complete_local_family (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Common P Q S ↔ ∃ R : Finset X, (∀ x ∈ R, Safe P Q x) ∧ S = R.biUnion (atom P Q) := by
  exact SharedClusters.common_iff_component_union S

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

theorem mem_localCandidates (S : Finset X) :
    S ∈ localCandidates P Q ↔ Candidate P Q S := by
  exact SharedClusters.mem_localCandidates S

theorem candidate_properties {S : Finset X} (hS : Candidate P Q S) :
    Common P Q S ∧ 2 ≤ S.card := by
  exact SharedClusters.candidate_properties hS

omit [DecidableEq X] in
theorem atom_singleton_of_small {x : X} (hx : (atom P Q x).card < 2) :
    atom P Q x = {x} := by
  exact SharedClusters.atom_singleton_of_small hx

theorem candidate_subset {S : Finset X} (hS : Common P Q S) (hcard : 2 ≤ S.card) :
    ∃ C : Finset X, Candidate P Q C ∧ C ⊆ S := by
  exact SharedClusters.candidate_subset hS hcard

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimal_local_choices (P : PartialPartition X I) (Q : PartialPartition X J) (S : Finset X) :
    Candidate P Q S ↔ Common P Q S ∧ 2 ≤ S.card ∧
      ∀ R : Finset X, Common P Q R → 2 ≤ R.card → R ⊆ S → R = S := by
  exact SharedClusters.candidate_iff_inclusion_minimal S

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]
variable {P : PartialPartition X I} {Q : PartialPartition X J}

omit [Fintype X] [DecidableEq X] in
theorem weight_mono (w : X → ℕ) {S T : Finset X} (hST : S ⊆ T) :
    weight w S ≤ weight w T := by
  exact SharedClusters.weight_mono w hST

omit [Fintype X] [DecidableEq X] in
theorem unit_weight (S : Finset X) : weight (fun _ : X => 1) S = S.card := by
  exact SharedClusters.unit_weight S

end

section

theorem two_minima_pair_weight {X : Type*} [Fintype X] [DecidableEq X] (w : X → ℕ) (K : Finset X) {x y a b : X}
    (hxy : x ≠ y) (hab : a ≠ b) (ha : a ∈ K) (hb : b ∈ K)
    (hfirst : ∀ z ∈ K, w x ≤ w z)
    (hsecond : ∀ z ∈ K, z ≠ x → w y ≤ w z) :
    weight w {x, y} ≤ weight w {a, b} := by
  exact SharedClusters.two_minima_pair_weight w K hxy hab ha hb hfirst hsecond

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem local_weighted_budget (P : PartialPartition X I) (Q : PartialPartition X J) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Common P Q S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ localCandidates P Q, weight w C ≤ k := by
  exact SharedClusters.local_budget_iff w k

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem mem_children (T : PhyloTree X) (u C : Finset X) :
    C ∈ children T u ↔ Child T u C := by
  exact SharedClusters.mem_children T u C

theorem children_equal_of_meet (T : PhyloTree X) {u C D : Finset X}
    (hC : Child T u C) (hD : Child T u D) {x : X} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  exact SharedClusters.children_equal_of_meet T hC hD hxC hxD

theorem childMap_eq_some (T : PhyloTree X) (u C : Finset X) (x : X) :
    childMap T u x = some C ↔ Child T u C ∧ x ∈ C := by
  exact SharedClusters.childMap_eq_some T u C x

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem literal_child_map_bridge (T : PhyloTree X) (u S : Finset X) :
    SiblingUnion T u S ↔ ∃ A : Set (Finset X),
      ∀ x, x ∈ S ↔ Selected (childMap T u) A x := by
  exact SharedClusters.siblingUnion_iff_selected T u S

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem shared_iff_common (T U : PhyloTree X) (S : Finset X) :
    Shared T U S ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Common (childMap T u) (childMap U v) S := by
  exact SharedClusters.shared_iff_common T U S

theorem mem_globalCandidates (T U : PhyloTree X) (S : Finset X) :
    S ∈ globalCandidates T U ↔ ∃ u ∈ T.clades, ∃ v ∈ U.clades,
      Candidate (childMap T u) (childMap U v) S := by
  exact SharedClusters.mem_globalCandidates T U S

theorem global_candidate_properties (T U : PhyloTree X) {S : Finset X}
    (hS : S ∈ globalCandidates T U) : Shared T U S ∧ 2 ≤ S.card := by
  exact SharedClusters.global_candidate_properties T U hS

theorem global_candidate_subset (T U : PhyloTree X) {S : Finset X}
    (hS : Shared T U S) (hcard : 2 ≤ S.card) :
    ∃ C ∈ globalCandidates T U, C ⊆ S := by
  exact SharedClusters.global_candidate_subset T U hS hcard

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem global_weighted_budget (T U : PhyloTree X) (w : X → ℕ) (k : ℕ) :
    (∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card ∧ weight w S ≤ k) ↔
      ∃ C ∈ globalCandidates T U, weight w C ≤ k := by
  exact SharedClusters.global_budget_iff T U w k

theorem candidate_optimum_equivalence (T U : PhyloTree X) (w : X → ℕ) (S : Finset X)
    (hS : S ∈ globalCandidates T U) :
    MinimumCandidate T U w S ↔ MinimumShared T U w S := by
  exact SharedClusters.minimum_candidate_iff T U w S hS

theorem minimum_exists_in_pool (T U : PhyloTree X) (w : X → ℕ)
    (h : ∃ S : Finset X, Shared T U S ∧ 2 ≤ S.card) :
    ∃ S ∈ globalCandidates T U, MinimumShared T U w S := by
  exact SharedClusters.minimum_shared_exists T U w h

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem compatible_symm {A B : Finset X} (h : Compatible A B) : Compatible B A := by
  exact SharedClusters.compatible_symm h

theorem child_above (T : PhyloTree X) {u C : Finset X}
    (hC : C ∈ T.clades) (hCu : C ⊂ u) :
    ∃ D, Child T u D ∧ C ⊆ D := by
  exact SharedClusters.child_above T hC hCu

theorem leaf_in_child (T : PhyloTree X) {u : Finset X} (_hu : u ∈ T.clades)
    (hc : 2 ≤ u.card) {x : X} (hx : x ∈ u) :
    ∃ C, Child T u C ∧ x ∈ C := by
  exact SharedClusters.leaf_in_child T _hu hc hx

theorem siblingUnion_subset_parent (T : PhyloTree X) {u S : Finset X}
    (hS : SiblingUnion T u S) : S ⊆ u := by
  exact SharedClusters.siblingUnion_subset_parent T hS

theorem siblingUnion_soft (T : PhyloTree X) {u S : Finset X}
    (hu : u ∈ T.clades) (hS : SiblingUnion T u S) : Soft T.clades S := by
  exact SharedClusters.siblingUnion_soft T hu hS

theorem soft_siblingUnion (T : PhyloTree X) {S : Finset X}
    (hcard : 2 ≤ S.card) (hS : Soft T.clades S) :
    ∃ u ∈ T.clades, SiblingUnion T u S := by
  exact SharedClusters.soft_siblingUnion T hcard hS

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem shared_clusters_are_soft (T U : PhyloTree X) {S : Finset X} (hc : 2 ≤ S.card) :
    Shared T U S ↔ Soft (T.clades ∪ U.clades) S := by
  exact SharedClusters.shared_iff_soft T U hc

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem compatible_inter {A B C : Finset X} (hA : Compatible A C)
    (hB : Compatible B C) : Compatible (A ∩ B) C := by
  exact SharedClusters.compatible_inter hA hB

omit [Fintype X] in
theorem compatible_union_of_meet {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hmeet : (A ∩ B).Nonempty) :
    Compatible (A ∪ B) C := by
  exact SharedClusters.compatible_union_of_meet hA hB hmeet

omit [Fintype X] in
theorem compatible_sdiff_of_outside {A B C : Finset X}
    (hA : Compatible A C) (hB : Compatible B C) (hout : (B \ A).Nonempty) :
    Compatible (A \ B) C := by
  exact SharedClusters.compatible_sdiff_of_outside hA hB hout

omit [Fintype X] in
theorem soft_inter {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) : Soft H (A ∩ B) := by
  exact SharedClusters.soft_inter hA hB

omit [Fintype X] in
theorem soft_union_of_meet {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hmeet : (A ∩ B).Nonempty) : Soft H (A ∪ B) := by
  exact SharedClusters.soft_union_of_meet hA hB hmeet

omit [Fintype X] in
theorem soft_sdiff_of_outside {H : Finset (Finset X)} {A B : Finset X}
    (hA : Soft H A) (hB : Soft H B) (hout : (B \ A).Nonempty) : Soft H (A \ B) := by
  exact SharedClusters.soft_sdiff_of_outside hA hB hout

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

theorem blocks_equal_of_meet (hP : BlockPartition H P) {B C : Finset X}
    (hB : B ∈ P) (hC : C ∈ P) {x : X} (hxB : x ∈ B) (hxC : x ∈ C) : B = C := by
  exact SharedClusters.blocks_equal_of_meet hP hB hC hxB hxC

omit [Fintype X] in
theorem blockUnion_mono {A B : Finset (Finset X)} (hAB : A ⊆ B) :
    blockUnion A ⊆ blockUnion B := by
  exact SharedClusters.blockUnion_mono hAB

omit [Fintype X] in
theorem subset_blockUnion {A : Finset (Finset X)} {C : Finset X} (hC : C ∈ A) :
    C ⊆ blockUnion A := by
  exact SharedClusters.subset_blockUnion hC

theorem block_of_union (hP : BlockPartition H P) (hA : A ⊆ P)
    {C : Finset X} (hC : C ∈ P) {x : X} (hxC : x ∈ C)
    (hxA : x ∈ blockUnion A) : C ∈ A := by
  exact SharedClusters.block_of_union hP hA hC hxC hxA

theorem blockUnion_subset_iff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion A ⊆ blockUnion B ↔ A ⊆ B := by
  exact SharedClusters.blockUnion_subset_iff hP hA hB

theorem blockUnion_injective (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (heq : blockUnion A = blockUnion B) : A = B := by
  exact SharedClusters.blockUnion_injective hP hA hB heq

omit [Fintype X] in
theorem blockUnion_union (A B : Finset (Finset X)) :
    blockUnion (A ∪ B) = blockUnion A ∪ blockUnion B := by
  exact SharedClusters.blockUnion_union A B

omit [Fintype X] in
theorem blockUnion_insert (C : Finset X) (A : Finset (Finset X)) :
    blockUnion (insert C A) = C ∪ blockUnion A := by
  exact SharedClusters.blockUnion_insert C A

theorem blockUnion_inter (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A ∩ B) = blockUnion A ∩ blockUnion B := by
  exact SharedClusters.blockUnion_inter hP hA hB

theorem blockUnion_sdiff (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (A \ B) = blockUnion A \ blockUnion B := by
  exact SharedClusters.blockUnion_sdiff hP hA hB

theorem blockUnion_nonempty (hP : BlockPartition H P) (hA : A ⊆ P) (hne : A.Nonempty) :
    (blockUnion A).Nonempty := by
  exact SharedClusters.blockUnion_nonempty hP hA hne

theorem blockUnion_disjoint (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P)
    (hAB : Disjoint A B) : Disjoint (blockUnion A) (blockUnion B) := by
  exact SharedClusters.blockUnion_disjoint hP hA hB hAB

theorem blockUnion_not_mem (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    blockUnion A ∉ P := by
  exact SharedClusters.blockUnion_not_mem hP hA hc

theorem merge_card (hP : BlockPartition H P) (hA : A ⊆ P) (hc : 2 ≤ A.card) :
    (mergeBlocks P A).card + A.card = P.card + 1 := by
  exact SharedClusters.merge_card hP hA hc

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem merge_rank_decreases {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    (mergeBlocks P A).card < P.card := by
  exact SharedClusters.merge_decreases hP hA

theorem merge_preserves_partition {H P A : Finset (Finset X)} (hP : BlockPartition H P) (hA : Legal H P A) :
    BlockPartition H (mergeBlocks P A) := by
  exact SharedClusters.merge_partition hP hA

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

omit [Fintype X] in
theorem minimal_exists_inside (hA : Legal H P A) :
    ∃ B, Minimal H P B ∧ B ⊆ A := by
  exact SharedClusters.minimal_exists_inside hA

omit [Fintype X] in
theorem pair_minimal (hA : Legal H P A) (hc : A.card = 2) : Minimal H P A := by
  exact SharedClusters.pair_minimal hA hc

theorem nonempty_sdiff_of_not_subset {α : Type*} [DecidableEq α]
    {A B : Finset α} (h : ¬ A ⊆ B) : (A \ B).Nonempty := by
  exact SharedClusters.nonempty_sdiff_of_not_subset h

theorem card_split_inter {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A \ B).card + (A ∩ B).card = A.card := by
  exact SharedClusters.card_split_inter A B

omit [Fintype X] in
theorem minimal_not_subset (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    ¬ A ⊆ B := by
  exact SharedClusters.minimal_not_subset hA hB hne

theorem minimal_inter_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B) :
    (A ∩ B).card ≤ 1 := by
  exact SharedClusters.minimal_inter_small hP hA hB hne

theorem minimal_difference_small (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) : (A \ B).card ≤ 1 := by
  exact SharedClusters.minimal_difference_small hP hA hB hne hmeet

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimal_overlap_pairs {H P A B : Finset (Finset X)} (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    A.card = 2 ∧ B.card = 2 ∧ (A \ B).card = 1 ∧ (B \ A).card = 1 := by
  exact SharedClusters.minimal_overlap_pairs hP hA hB hne hmeet

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P A B : Finset (Finset X)}

omit [Fintype X] in
theorem residual_subset (hB : B ⊆ P) : residualChoice A B ⊆ mergeBlocks P A := by
  exact SharedClusters.residual_subset hB

theorem residual_union (hP : BlockPartition H P) (hA : A ⊆ P) (hB : B ⊆ P) :
    blockUnion (residualChoice A B) = blockUnion (A ∪ B) := by
  exact SharedClusters.residual_union hP hA hB

theorem residual_card (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    (residualChoice A B).card = (B \ A).card + 1 := by
  exact SharedClusters.residual_card hP hA hc hB

theorem merge_residual (hP : BlockPartition H P) (hA : A ⊆ P)
    (hc : 2 ≤ A.card) (hB : B ⊆ P) :
    mergeBlocks (mergeBlocks P A) (residualChoice A B) = mergeBlocks P (A ∪ B) := by
  exact SharedClusters.merge_residual hP hA hc hB

omit [Fintype X] in
theorem disjoint_choice_after (_hA : Legal H P A) (hB : Minimal H P B)
    (hAB : Disjoint A B) : Minimal H (mergeBlocks P A) B := by
  exact SharedClusters.disjoint_choice_after _hA hB hAB

theorem merge_disjoint_commute (hP : BlockPartition H P)
    (hA : Legal H P A) (hB : Legal H P B) (_hAB : Disjoint A B) :
    mergeBlocks (mergeBlocks P A) B = mergeBlocks (mergeBlocks P B) A := by
  exact SharedClusters.merge_disjoint_commute hP hA hB _hAB

theorem overlap_choice_after (hP : BlockPartition H P)
    (hA : Minimal H P A) (hB : Minimal H P B) (hne : A ≠ B)
    (hmeet : (A ∩ B).Nonempty) :
    Minimal H (mergeBlocks P A) (residualChoice A B) := by
  exact SharedClusters.overlap_choice_after hP hA hB hne hmeet

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem concrete_minimal_diamond {H P Q R : Finset (Finset X)} (hP : BlockPartition H P)
    (hQ : MinimalStep H P Q) (hR : MinimalStep H P R) :
    Q = R ∨ ∃ S, MinimalStep H Q S ∧ MinimalStep H R S := by
  exact SharedClusters.minimal_step_diamond hP hQ hR

end

section

variable {α : Type*}

theorem terminal_run_exists (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a) (a : α) :
    ∃ n, TerminalRun R a n := by
  exact SharedClusters.UniformLength.terminal_run_exists R rank decreases a

theorem terminal_length_unique (R : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R) (a : α) {n m : ℕ}
    (hn : TerminalRun R a n) (hm : TerminalRun R a m) : n = m := by
  exact SharedClusters.UniformLength.terminal_length_unique R rank decreases diamond a hn hm

theorem steps_append_terminal (R : α → α → Prop) {a b : α} {n m : ℕ}
    (h : Steps R a b n) (ht : TerminalRun R b m) :
    TerminalRun R a (n + m) := by
  exact SharedClusters.UniformLength.steps_append_terminal R h ht

theorem steps_trans (R : α → α → Prop) {a b c : α} {n m : ℕ}
    (hab : Steps R a b n) (hbc : Steps R b c m) :
    Steps R a c (n + m) := by
  exact SharedClusters.UniformLength.steps_trans R hab hbc

theorem refined_run_bound (R S : α → α → Prop) (rank : α → ℕ)
    (decreases : ∀ {a b}, R a b → rank b < rank a)
    (diamond : StrongDiamond R)
    (refines : ∀ {a b}, S a b → ∃ k, 0 < k ∧ Steps R a b k)
    (terminal : ∀ a, Terminal S a → Terminal R a)
    (a : α) {n m : ℕ} (hn : TerminalRun S a n)
    (hm : TerminalRun R a m) : n ≤ m := by
  exact SharedClusters.UniformLength.refined_run_bound R S rank decreases diamond refines terminal a hn hm

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

theorem minimal_move_legal {P Q : PartitionState H} (h : MinimalMove H P Q) :
    LegalMove H P Q := by
  exact SharedClusters.minimal_move_legal h

theorem minimal_move_decreases {P Q : PartitionState H} (h : MinimalMove H P Q) :
    partitionRank Q < partitionRank P := by
  exact SharedClusters.minimal_move_decreases h

theorem minimal_move_diamond : StrongDiamond (MinimalMove H) := by
  exact SharedClusters.minimal_move_diamond

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem legal_move_refines {H : Finset (Finset X)} {P Q : PartitionState H} (h : LegalMove H P Q) :
    ∃ k, 0 < k ∧ Steps (MinimalMove H) P Q k := by
  exact SharedClusters.legal_move_refines h

theorem minimal_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimalMove H) P n := by
  exact SharedClusters.minimal_run_exists P

theorem minimal_run_length_unique {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (MinimalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n = m := by
  exact SharedClusters.minimal_run_length_unique P hn hm

theorem minimal_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimalMove H) P m) : n ≤ m := by
  exact SharedClusters.minimal_run_is_longest P hn hm

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

omit [Fintype X] in
theorem minimum_cardinality_is_minimal {P A : Finset (Finset X)}
    (hA : Legal H P A) (hmin : ∀ B, Legal H P B → A.card ≤ B.card) :
    Minimal H P A := by
  exact SharedClusters.minimum_cardinality_is_minimal hA hmin

theorem whole_choice_legal (P : PartitionState H) (hc : 2 ≤ P.1.card) : Legal H P.1 P.1 := by
  exact SharedClusters.whole_choice_legal P hc

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem terminal_iff_small {H : Finset (Finset X)} (P : PartitionState H) :
    Terminal (MinimalMove H) P ↔ P.1.card ≤ 1 := by
  exact SharedClusters.terminal_iff_small P

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H : Finset (Finset X)}

omit [Fintype X] in
theorem singleton_soft (H : Finset (Finset X)) (x : X) : Soft H {x} := by
  exact SharedClusters.singleton_soft H x

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem initial_partition (H : Finset (Finset X)) :
    BlockPartition H (Finset.univ.image (fun x : X => ({x} : Finset X))) := by
  exact SharedClusters.initial_partition H

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

omit [Fintype X] in
theorem currentBlocks_subset (A : Finset (CurrentLeaf P)) : currentBlocks P A ⊆ P := by
  exact SharedClusters.currentBlocks_subset A

omit [Fintype X] in
theorem mem_currentBlocks (A : Finset (CurrentLeaf P)) (B : CurrentLeaf P) :
    B.1 ∈ currentBlocks P A ↔ B ∈ A := by
  exact SharedClusters.mem_currentBlocks A B

omit [Fintype X] in
theorem currentBlocks_subset_iff {A B : Finset (CurrentLeaf P)} :
    currentBlocks P A ⊆ currentBlocks P B ↔ A ⊆ B := by
  exact SharedClusters.currentBlocks_subset_iff

omit [Fintype X] in
theorem currentBlocks_card (A : Finset (CurrentLeaf P)) :
    (currentBlocks P A).card = A.card := by
  exact SharedClusters.currentBlocks_card A

omit [Fintype X] in
theorem currentBlocks_asCurrent {A : Finset (Finset X)} (hA : A ⊆ P) :
    currentBlocks P (asCurrent P A) = A := by
  exact SharedClusters.currentBlocks_asCurrent hA

omit [Fintype X] in
theorem mem_projectClade (C : Finset X) (B : CurrentLeaf P) :
    B ∈ projectClade P C ↔ B.1 ⊆ C := by
  exact SharedClusters.mem_projectClade C B

omit [Fintype X] in
theorem mem_liftCurrent (A : Finset (CurrentLeaf P)) (x : X) :
    x ∈ liftCurrent P A ↔ ∃ B ∈ A, x ∈ B.1 := by
  exact SharedClusters.mem_liftCurrent A x

theorem liftCurrent_subset_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    liftCurrent P A ⊆ liftCurrent P B ↔ A ⊆ B := by
  exact SharedClusters.liftCurrent_subset_iff hP A B

theorem liftCurrent_disjoint_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Disjoint (liftCurrent P A) (liftCurrent P B) ↔ Disjoint A B := by
  exact SharedClusters.liftCurrent_disjoint_iff hP A B

theorem compatible_lifts_iff (hP : BlockPartition H P) (A B : Finset (CurrentLeaf P)) :
    Compatible (liftCurrent P A) (liftCurrent P B) ↔ Compatible A B := by
  exact SharedClusters.compatible_lifts_iff hP A B

omit [Fintype X] in
theorem project_mono {C D : Finset X} (hCD : C ⊆ D) :
    projectClade P C ⊆ projectClade P D := by
  exact SharedClusters.project_mono hCD

theorem compatible_projected (hP : BlockPartition H P) {C D : Finset X}
    (hCD : Compatible C D) : Compatible (projectClade P C) (projectClade P D) := by
  exact SharedClusters.compatible_projected hP hCD

theorem compatible_singleton {α : Type*} [DecidableEq α] (A : Finset α) (x : α) :
    Compatible A {x} := by
  exact SharedClusters.compatible_singleton A x

theorem clade_inside_or_projection (hP : BlockPartition H P) {C : Finset X}
    (hC : C ∈ H) :
    (∃ B ∈ P, C ⊆ B) ∨ C = liftCurrent P (projectClade P C) := by
  exact SharedClusters.clade_inside_or_projection hP hC

theorem compatible_inside_block (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C B : Finset X} (hB : B ∈ P) (hCB : C ⊆ B) : Compatible (liftCurrent P A) C := by
  exact SharedClusters.compatible_inside_block hP A hB hCB

theorem compatible_to_projection (hP : BlockPartition H P) (A : Finset (CurrentLeaf P))
    {C : Finset X} (hC : Compatible (liftCurrent P A) C) : Compatible A (projectClade P C) := by
  exact SharedClusters.compatible_to_projection hP A hC

theorem quotient_soft_iff (T : PhyloTree X) (hP : BlockPartition H P)
    (hT : T.clades ⊆ H) (A : Finset (CurrentLeaf P)) :
    Soft (quotientClades T P) A ↔ Soft T.clades (liftCurrent P A) := by
  exact SharedClusters.quotient_soft_iff T hP hT A

theorem quotient_shared_iff_legal (T U : PhyloTree X)
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    (A : Finset (CurrentLeaf P))
    (hc : 2 ≤ A.card) :
    Shared V W A ↔
      Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  have hv : V = quotientTree T hP := SharedClusters.phyloTree_eq_of_clades V _ hV
  have hw : W = quotientTree U hP := SharedClusters.phyloTree_eq_of_clades W _ hW
  subst V
  subst W
  exact SharedClusters.quotient_shared_iff_legal T U hP A hc

theorem phyloTree_eq_of_clades {Y : Type*} [Fintype Y] [DecidableEq Y]
    (T U : PhyloTree Y) (h : T.clades = U.clades) : T = U := by
  exact SharedClusters.phyloTree_eq_of_clades T U h

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem quotient_tree_exists {H P : Finset (Finset X)} (T : PhyloTree X) (hP : BlockPartition H P) :
    ∃ V : PhyloTree (CurrentLeaf P), V.clades = quotientClades T P := by
  exact SharedClusters.quotient_tree_exists T hP

theorem literal_quotient_shared_iff (T U : PhyloTree X) {P : Finset (Finset X)}
    (hP : BlockPartition (T.clades ∪ U.clades) P)
    (V W : PhyloTree (CurrentLeaf P))
    (hV : V.clades = quotientClades T P) (hW : W.clades = quotientClades U P)
    (A : Finset (CurrentLeaf P)) (hc : 2 ≤ A.card) :
    Shared V W A ↔ Legal (T.clades ∪ U.clades) P (currentBlocks P A) := by
  exact SharedClusters.literal_quotient_shared_iff T U hP V W hV hW A hc

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem minimum_card_move_minimal {P Q : PartitionState H} (h : MinimumCardMove H P Q) :
    MinimalMove H P Q := by
  exact SharedClusters.minimum_card_move_minimal h

end

section

theorem weighted_cardinality_tie_is_minimal {X : Type*} [Fintype X] [DecidableEq X] {H P A : Finset (Finset X)} (w : Finset X → ℕ) (hA : Legal H P A)
    (hweight : ∀ B, Legal H P B → weight w A ≤ weight w B)
    (htie : ∀ B, Legal H P B → weight w A = weight w B → A.card ≤ B.card) : Minimal H P A := by
  exact SharedClusters.weighted_cardinality_tie_is_minimal w hA hweight htie

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {H P : Finset (Finset X)}

theorem minimum_card_move_exists (P : PartitionState H) (hc : 2 ≤ P.1.card) :
    ∃ Q, MinimumCardMove H P Q := by
  exact SharedClusters.minimum_card_move_exists P hc

theorem minimum_card_terminal_small (P : PartitionState H)
    (ht : Terminal (MinimumCardMove H) P) : P.1.card ≤ 1 := by
  exact SharedClusters.minimum_card_terminal_small P ht

theorem minimum_card_run_minimal (P : PartitionState H) {n : ℕ}
    (h : TerminalRun (MinimumCardMove H) P n) : TerminalRun (MinimalMove H) P n := by
  exact SharedClusters.minimum_card_run_minimal P h

end

section

variable {X I J : Type*} [Fintype X] [DecidableEq X]

theorem minimum_card_run_exists {H : Finset (Finset X)} (P : PartitionState H) :
    ∃ n, TerminalRun (MinimumCardMove H) P n := by
  exact SharedClusters.minimum_card_run_exists P

theorem minimum_card_run_is_longest {H : Finset (Finset X)} (P : PartitionState H) {n m : ℕ}
    (hn : TerminalRun (LegalMove H) P n) (hm : TerminalRun (MinimumCardMove H) P m) : n ≤ m := by
  exact SharedClusters.minimum_card_run_is_longest P hn hm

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
  have hv : V = quotientTree T hP := SharedClusters.phyloTree_eq_of_clades V _ hV
  have hw : W = quotientTree U hP := SharedClusters.phyloTree_eq_of_clades W _ hW
  subst V
  subst W
  exact SharedClusters.quotient_minimum_supplies_move T U hP hA

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}

theorem reaches_hard (hC : C ∈ H) (h : accessible H C D) : D ∈ H := by
  exact SharedClusters.reaches_hard hC h

theorem force_inside (h : forces H C D)
    (hd : Compatible D S) (hc : C ⊆ S) : D ⊆ S := by
  exact SharedClusters.force_inside h hd hc

theorem unreachable (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    Compatible C D := by
  exact SharedClusters.unreachable hC hD hn

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}
variable [DecidableEq X]

theorem mem_enclosure {x : X} :
    x ∈ enclosure H C ↔ ∃ D ∈ H, accessible H C D ∧ x ∈ D := by
  exact SharedClusters.mem_enclosure

theorem in_enclosure (hC : C ∈ H) : C ⊆ enclosure H C := by
  exact SharedClusters.in_enclosure hC

theorem enclosure_mono (h : accessible H C D) :
    enclosure H D ⊆ enclosure H C := by
  exact SharedClusters.enclosure_mono h

theorem enclosure_least (hs : Soft H S) (hc : C ⊆ S) :
    enclosure H C ⊆ S := by
  exact SharedClusters.enclosure_least hs hc

theorem outside_enclosure (hC : C ∈ H) (hD : D ∈ H) (hn : ¬ accessible H C D) :
    enclosure H C ⊆ D ∨ Disjoint (enclosure H C) D := by
  exact SharedClusters.outside_enclosure hC hD hn

theorem enclosure_soft (hC : C ∈ H) : Soft H (enclosure H C) := by
  exact SharedClusters.enclosure_soft hC

theorem enclosure_strong (hC : C ∈ H) : Strong H (enclosure H C) := by
  exact SharedClusters.enclosure_strong hC

theorem soft_iff_enclosure (hC : C ∈ H) : Soft H C ↔ enclosure H C = C := by
  exact SharedClusters.soft_iff_enclosure hC

theorem mem_band :
    C ∈ band H U ↔ C ∈ H ∧ enclosure H C = U ∧ C ⊂ U := by
  exact SharedClusters.mem_band

theorem band_iff (hC : C ∈ H) : C ∈ band H (enclosure H C) ↔ ¬ Soft H C := by
  exact SharedClusters.band_iff hC

theorem mem_branching :
    U ∈ branching H ↔ (band H U).Nonempty := by
  exact SharedClusters.mem_branching

theorem proper_accessible (hC : C ∈ H) (hD : D ∈ H) (hn : D.Nonempty)
    (h : D ⊂ enclosure H C) : accessible H C D := by
  exact SharedClusters.proper_accessible hC hD hn h

theorem nonempty_band_member (hc : C ∈ band H U) : C.Nonempty := by
  exact SharedClusters.nonempty_band_member hc

theorem accessible_strict (hc : C ∈ band H U) (h : accessible H C D) :
    D ⊂ U := by
  exact SharedClusters.accessible_strict hc h

theorem band_component (hc : C ∈ band H U) :
    D ∈ band H U ↔ accessible H C D ∧ accessible H D C := by
  exact SharedClusters.band_component hc

end

section

variable {X : Type*} {H : Finset (Finset X)} {C D U S : Finset X}
variable [DecidableEq X]
variable [Fintype X]

theorem shell_strong (hu : U ∈ shells H) : Strong H U := by
  exact SharedClusters.shell_strong hu

theorem enclosure_shell (hC : C ∈ H) : enclosure H C ∈ shells H := by
  exact SharedClusters.enclosure_shell hC

theorem branching_shell (hu : U ∈ branching H) : U ∈ shells H := by
  exact SharedClusters.branching_shell hu

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)} {C D U S Z : Finset X}
    {x y : X}

theorem mem_profile :
    C ∈ profile H U x ↔ C ∈ band H U ∧ x ∈ C := by
  exact SharedClusters.mem_profile

theorem mem_region :
    y ∈ region H U x ↔ y ∈ U ∧ profile H U y = profile H U x := by
  exact SharedClusters.mem_region

theorem in_region (H : Finset (Finset X)) (hx : x ∈ U) : x ∈ region H U x := by
  exact SharedClusters.in_region H hx

theorem region_member (H : Finset (Finset X)) (hx : x ∈ U) :
    region H U x ∈ regions H U := by
  exact SharedClusters.region_member H hx

theorem region_subset (hz : Z ∈ regions H U) : Z ⊆ U := by
  exact SharedClusters.region_subset hz

theorem region_nonempty (hz : Z ∈ regions H U) : Z.Nonempty := by
  exact SharedClusters.region_nonempty hz

theorem region_unique (hz : Z ∈ regions H U) (hx : x ∈ Z) :
    Z = region H U x := by
  exact SharedClusters.region_unique hz hx

theorem regions_cover (H : Finset (Finset X)) (U : Finset X) :
    blockUnion (regions H U) = U := by
  exact SharedClusters.regions_cover H U

theorem region_band (hz : Z ∈ regions H U) (hc : C ∈ band H U) (hx : x ∈ Z)
    (hxc : x ∈ C) : Z ⊆ C := by
  exact SharedClusters.region_band hz hc hx hxc

theorem soft_region (hs : Soft H S) (hu : S ⊂ U) (hx : x ∈ S) :
    S ⊆ region H U x := by
  exact SharedClusters.soft_region hs hu hx

theorem different_regions (hc : C ∈ band H U) (hx : x ∈ C) (hy : y ∈ U) (hyn : y ∉ C) :
    region H U x ≠ region H U y := by
  exact SharedClusters.different_regions hc hx hy hyn

theorem many_regions (hu : U ∈ branching H) : 3 ≤ (regions H U).card := by
  exact SharedClusters.many_regions hu

theorem uniform_region (hu : U ∉ branching H) :
    region H U x = U := by
  exact SharedClusters.uniform_region hu

theorem region_proper (hu : U ∈ branching H) (hz : Z ∈ regions H U) : Z ⊂ U := by
  exact SharedClusters.region_proper hu hz

theorem region_soft (hu : Soft H U) (hz : Z ∈ regions H U) : Soft H Z := by
  exact SharedClusters.region_soft hu hz

theorem region_strong (hu : Strong H U) (hz : Z ∈ regions H U) : Strong H Z := by
  exact SharedClusters.region_strong hu hz

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)} {C D U S Z : Finset X}
    {x y : X}
variable [Fintype X]

theorem group_soft (hu : U ∈ shells H) (hz : Z ∈ regions H U) (hs : S ⊆ Z)
    (hf : ∀ D ∈ shells H, D ⊂ U → ∀ a ∈ S, a ∈ D → D ⊆ S) :
    Soft H S := by
  exact SharedClusters.group_soft hu hz hs hf

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U D B C : Finset X}

theorem union_unresolved (hp : BlockPartition H P) (ha : A ⊆ P) (hc : 2 ≤ A.card) :
    Unresolved P (blockUnion A) := by
  exact SharedClusters.union_unresolved hp ha hc

theorem block_strict (hp : BlockPartition H P) (ha : Legal H P A)
    (hb : B ∈ A) : B ⊂ blockUnion A := by
  exact SharedClusters.block_strict hp ha hb

theorem unresolved_projection (hp : BlockPartition H P) (hu : Strong H U)
    (hn : Unresolved P U) :
    blockUnion (P.filter fun B => B ⊆ U) = U := by
  exact SharedClusters.unresolved_projection hp hu hn

theorem minimal_strong (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : Strong H U) (hn : Unresolved P U) (hs : U ⊆ blockUnion A) :
    U = blockUnion A := by
  exact SharedClusters.minimal_strong hp ha hu hn hs

theorem no_between (hp : BlockPartition H P) (ha : Minimal H P A) (hb : B ∈ A)
    (hd : Strong H D) (hbd : B ⊂ D) : blockUnion A ⊆ D := by
  exact SharedClusters.no_between hp ha hb hd hbd

theorem smallest_shell (H : Finset (Finset X)) (S : Finset X) :
    ∃ U ∈ shells H, S ⊆ U ∧ ∀ D ∈ shells H, D ⊂ U → ¬ S ⊆ D := by
  exact SharedClusters.smallest_shell H S

theorem minimal_available (hp : BlockPartition H P) (ha : Minimal H P A)
    (hs : blockUnion A ⊆ U) (hm : ∀ D ∈ shells H, D ⊂ U → ¬ blockUnion A ⊆ D)
    (hb : B ∈ A) : Available H U B := by
  exact SharedClusters.minimal_available hp ha hs hm hb

theorem available_group (hp : BlockPartition H P) (ha : A ⊆ P) (hu : U ∈ shells H)
    (hav : ∀ B ∈ A, Available H U B) {Z : Finset X} (hz : Z ∈ regions H U)
    (hs : blockUnion A ⊆ Z) : Soft H (blockUnion A) := by
  exact SharedClusters.available_group hp ha hu hav hz hs

theorem ready_pair_minimal (hp : BlockPartition H P) (hb : B ∈ P)
    (hc : C ∈ P) (hne : B ≠ C) (hr : PairReady H B C) : Minimal H P {B,C} := by
  exact SharedClusters.ready_pair_minimal hp hb hc hne hr

theorem whole_is_regions (hp : BlockPartition H P) (ha : Minimal H P A)
    (hu : blockUnion A ∈ branching H) : A = regions H (blockUnion A) := by
  exact SharedClusters.whole_is_regions hp ha hu

theorem regions_minimal (hp : BlockPartition H P) (hu : U ∈ branching H)
    (hs : regions H U ⊆ P) : Minimal H P (regions H U) := by
  exact SharedClusters.regions_minimal hp hu hs

theorem minimal_iff_ready (hp : BlockPartition H P) :
    Minimal H P A ↔ (∃ B ∈ P, ∃ C ∈ P, B ≠ C ∧ PairReady H B C ∧ A = {B,C}) ∨
      (∃ U ∈ branching H, A = regions H U ∧ A ⊆ P) := by
  exact SharedClusters.minimal_iff_ready hp

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {H P A : Finset (Finset X)} {U : Finset X}

theorem remove_pending (hp : BlockPartition H P) (ha : Minimal H P A) :
    pending H (mergeBlocks P A) = (pending H P).erase (blockUnion A) := by
  exact SharedClusters.remove_pending hp ha

theorem pending_charge (hp : BlockPartition H P) (ha : Minimal H P A)
    (f : Finset (Finset X) → ℕ) (hf : ∀ A, A.card = 2 → f A = 0) :
    (∑ U ∈ pending H P, f (regions H U)) =
      f A + ∑ U ∈ pending H (mergeBlocks P A), f (regions H U) := by
  exact SharedClusters.pending_charge hp ha f hf

theorem terminal_partition (hp : BlockPartition H P) (hc : P.card ≤ 1) [Nonempty X] :
    P = {univ} := by
  exact SharedClusters.terminal_partition hp hc

theorem pending_empty (H : Finset (Finset X)) :
    pending H {univ} = ∅ := by
  exact SharedClusters.pending_empty H

theorem trace_profile [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Minimal H) P T) (f : Finset (Finset X) → ℕ)
    (hf : ∀ A, A.card = 2 → f A = 0) :
    (T.map f).sum = ∑ U ∈ pending H P, f (regions H U) := by
  exact SharedClusters.trace_profile hp ht f hf

theorem excess_step (hp : BlockPartition H P) (ha : Minimal H P A) :
    excess H P = (A.card - 2) + excess H (mergeBlocks P A) := by
  exact SharedClusters.excess_step hp ha

theorem terminal_formula [Nonempty X] (S : PartitionState H) {m : ℕ}
    (ht : TerminalRun (MinimalMove H) S m) : S.1.card = 1 + m + excess H S.1 := by
  exact SharedClusters.terminal_formula S ht

theorem legal_step_cost [Nonempty X] (hp : BlockPartition H P) (ha : Legal H P A) :
    (mergeBlocks P A).card + 1 + excess H P ≤ P.card + excess H (mergeBlocks P A) ∧
      ((mergeBlocks P A).card + 1 + excess H P = P.card + excess H (mergeBlocks P A) →
        Minimal H P A) := by
  exact SharedClusters.legal_step_cost hp ha

theorem trace_optimum [Nonempty X] (hp : BlockPartition H P) {T : List (Finset (Finset X))}
    (ht : Trace (Legal H) P T) :
    1 + T.length + excess H P ≤ P.card ∧
      (1 + T.length + excess H P = P.card ↔ Trace (Minimal H) P T) := by
  exact SharedClusters.trace_optimum hp ht

theorem initial_pending (H : Finset (Finset X)) :
    pending H (univ.image (fun x : X => ({x} : Finset X))) = branching H := by
  exact SharedClusters.initial_pending H

theorem initial_optimum [Nonempty X] (H : Finset (Finset X)) {n : ℕ}
    (ht : TerminalRun (MinimumCardMove H) ⟨_,initial_partition H⟩ n) :
    Fintype.card X = 1 + n + ∑ U ∈ branching H, ((regions H U).card - 2) := by
  exact SharedClusters.initial_optimum H ht

end

section

variable {X : Type*} [Fintype X] [DecidableEq X]
    {F : Finset (Finset (Finset X))} {T V : PhyloTree X} {C A D U : Finset X}

theorem base_exists (T : PhyloTree X) (ha : A.Nonempty) : ∃ U, Base T A U := by
  exact SharedClusters.base_exists T ha

theorem base_unique (hu : Base T A U) (hd : Base T A D) : U = D := by
  exact SharedClusters.base_unique hu hd

theorem arc_forces (h : Arc F C D) : forces (F.biUnion id) C D := by
  exact SharedClusters.arc_forces h

theorem descend (ht : T.clades ∈ F) (hc : C ∈ T.clades) (hd : D ∈ T.clades)
    (hs : D ⊆ C) : ReflTransGen (Arc F) C D := by
  exact SharedClusters.descend ht hc hd hs

theorem descend_meeting (ht : T.clades ∈ F) (hv : V.clades ∈ F)
    (hc : C ∈ T.clades) (hu : Base V C U) (hd : Child V U D) {x : X}
    (hx : x ∈ C) (hx' : x ∈ D) : ReflTransGen (Arc F) C D := by
  exact SharedClusters.descend_meeting ht hv hc hu hd hx hx'

theorem clade_occurrence (hf : Forest F) (hc : C ∈ F.biUnion id) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ C ∈ T.clades := by
  exact SharedClusters.clade_occurrence hf hc

theorem force_path (hf : Forest F) (h : forces (F.biUnion id) C D) :
    ReflTransGen (Arc F) C D := by
  exact SharedClusters.force_path hf h

theorem compact_reachability (hf : Forest F) :
    ReflTransGen (Arc F) C D ↔ accessible (F.biUnion id) C D := by
  exact SharedClusters.compact_reachability hf

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {U A B C D : Finset X} {x y : X}

theorem under_band (hc : C ∈ band H U) (h : accessible H C D) :
    ∃ B ∈ band H U, D ⊆ B := by
  exact SharedClusters.under_band hc h

theorem band_cover (hu : U ∈ branching H) : blockUnion (band H U) = U := by
  exact SharedClusters.band_cover hu

theorem band_size (hc : C ∈ band H U) : 2 ≤ C.card := by
  exact SharedClusters.band_size hc

theorem exit_below (hc : C ∈ band H U) (ha : A ∈ H) (hs : A ⊆ C) (hn : A ∉ band H U) :
    enclosure H A ⊂ U := by
  exact SharedClusters.exit_below hc ha hs hn

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {U A B C D : Finset X} {x y : X}
variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem exits_cover (hf : Forest F) (hu : U ∈ branching (F.biUnion id)) (hx : x ∈ U) :
    ∃ T : PhyloTree X, T.clades ∈ F ∧ ∃ C ∈ band (F.biUnion id) U,
      C ∈ T.clades ∧ ∃ A, Child T C A ∧ x ∈ A ∧ A ∉ band (F.biUnion id) U := by
  exact SharedClusters.exits_cover hf hu hx

theorem nearest_exists {T : PhyloTree X} (hc : C ∈ T.clades) (hp : C ∈ profile H U x) :
    ∃ B, Nearest T H U x B := by
  exact SharedClusters.nearest_exists hc hp

theorem nearest_unique {T : PhyloTree X} (hb : Nearest T H U x B) (hc : Nearest T H U x C) :
    B = C := by
  exact SharedClusters.nearest_unique hb hc

theorem nearest_mono (hf : Forest F)
    (h : ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
      Nearest T (F.biUnion id) U x B → Nearest T (F.biUnion id) U y B) :
    profile (F.biUnion id) U x ⊆ profile (F.biUnion id) U y := by
  exact SharedClusters.nearest_mono hf h

theorem profile_by_nearest (hf : Forest F) :
    profile (F.biUnion id) U x = profile (F.biUnion id) U y ↔
      ∀ T : PhyloTree X, T.clades ∈ F → ∀ B,
        Nearest T (F.biUnion id) U x B ↔ Nearest T (F.biUnion id) U y B := by
  exact SharedClusters.profile_by_nearest hf

theorem lower_shell_ready {P : Finset (Finset X)} (hu : U ∈ shells H) (hp : BlockPartition H P)
    (hn : Unresolved P U) (hl : ∀ D ∈ shells H, D ⊂ U → ¬ Unresolved P D)
    (hb : B ∈ P) (hx : x ∈ B) (hu' : x ∈ U) :
    Available H U B ∧ B ⊆ region H U x := by
  exact SharedClusters.lower_shell_ready hu hp hn hl hb hx hu'

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {C E D : Finset X}

theorem accessibility_criterion (hc : C ∈ H) (hd : D ∈ H) (hn : D.Nonempty) :
    accessible H C D ↔ D = C ∨ D ⊂ enclosure H C := by
  exact SharedClusters.accessibility_criterion hc hd hn

theorem ancestors_comparable (hc : C ∈ H) (he : E ∈ H) (hn : ∀ B ∈ H, B.Nonempty)
    (h : accessible H C D) (h' : accessible H E D) :
    accessible H C E ∨ accessible H E C := by
  exact SharedClusters.ancestors_comparable hc he hn h h'

end

section

variable {X : Type*} [DecidableEq X] {H : Finset (Finset X)}
    {C E D : Finset X}
variable [Fintype X] {F : Finset (Finset (Finset X))}

theorem forest_nonempty (hf : Forest F) : ∀ C ∈ F.biUnion id, C.Nonempty := by
  exact SharedClusters.forest_nonempty hf

theorem last_entry (hf : Forest F) (h : accessible (F.biUnion id) C D)
    (hn : ¬ accessible (F.biUnion id) D C) :
    ∃ A B, Arc F A B ∧ accessible (F.biUnion id) C A ∧
      accessible (F.biUnion id) B D ∧ accessible (F.biUnion id) D B ∧
      ¬ accessible (F.biUnion id) D A := by
  exact SharedClusters.last_entry hf h hn

theorem component_parent (hf : Forest F) (rank : Finset X → ℕ)
    (horder : ∀ A B, accessible (F.biUnion id) A B → ¬ accessible (F.biUnion id) B A →
      rank B < rank A)
    {S : Finset X} (he : Arc F E S) (hs : accessible (F.biUnion id) S D)
    (hm : ∀ A B, Arc F A B → accessible (F.biUnion id) B D →
      accessible (F.biUnion id) D B → ¬ accessible (F.biUnion id) D A → rank E ≤ rank A)
    (h : accessible (F.biUnion id) C D) (hn : ¬ accessible (F.biUnion id) D C) :
    accessible (F.biUnion id) C E := by
  exact SharedClusters.component_parent hf rank horder he hs hm h hn

end

end SharedClustersChallenge
