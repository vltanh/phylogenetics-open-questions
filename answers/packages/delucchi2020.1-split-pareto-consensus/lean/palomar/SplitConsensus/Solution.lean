import SplitConsensus.Main

set_option autoImplicit false

namespace SplitConsensusChallenge
open SplitConsensus
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem small_compatible_laminar {A B : Finset α}
    (hA : SplitConsensus.Small A) (hB : SplitConsensus.Small B) (h : SplitCompatible A B) : Laminar A B := by
  exact SplitConsensus.small_compatible_laminar hA hB h

theorem consensus_is_tree {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) : IsTree (consensus P) := by
  exact SplitConsensus.consensus_is_tree P hP

theorem exact_splits {I : Type*} [Nonempty I] (P : I → Family α) (A : Finset α) :
    HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A := by
  exact SplitConsensus.exact_splits P A

theorem consensus_unanimity {I : Type*} [Nonempty I] (H : Family α) :
    consensus (fun _ : I => H) = H := by
  exact SplitConsensus.consensus_unanimity (I := I) H

theorem consensus_reindex {I J : Type*} (f : J → I) (hf : Function.Surjective f)
    (P : I → Family α) : consensus (fun j => P (f j)) = consensus P := by
  exact SplitConsensus.consensus_reindex f hf P

theorem consensus_neutrality {β I : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : I → Family α) :
    rename e (consensus P) = consensus (fun i => rename e (P i)) := by
  exact SplitConsensus.consensus_neutrality e P

theorem consensus_monotone {I : Type*} (P Q : I → Family α)
    (h : ∀ i, Refines (P i) (Q i)) : Refines (consensus P) (consensus Q) := by
  exact SplitConsensus.consensus_monotone P Q h

theorem no_invented_cluster {I : Type*} [Nonempty I] (P : I → Family α)
    {A : Finset α} (h : A ∈ consensus P) : ∃ i, A ∈ P i := by
  exact SplitConsensus.no_invented_cluster P h

theorem consensus_batching {I : Type*} [Nonempty I]
    {J : I → Type*} [∀ i, Nonempty (J i)] (P : ∀ i, J i → Family α) :
    consensus (fun i => consensus (P i)) =
      consensus (fun z : Sigma J => P z.1 z.2) := by
  exact SplitConsensus.consensus_batching P

theorem pair_associative (H K L : Family α) :
    pair (pair H K) L = pair H (pair K L) := by
  exact SplitConsensus.pair_associative H K L

theorem pair_is_glb (H K L : Family α) :
    ConsensusLE L (pair H K) ↔ ConsensusLE L H ∧ ConsensusLE L K := by
  exact SplitConsensus.pair_is_glb H K L

theorem consensus_append {I J : Type*} [Nonempty I] [Nonempty J]
    (P : I → Family α) (Q : J → Family α) :
    consensus (Sum.elim P Q) = pair (consensus P) (consensus Q) := by
  exact SplitConsensus.consensus_append P Q

theorem main_guarantee {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) :
    IsTree (consensus P) ∧
      (∀ A, HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A) ∧
      (∀ A, (∀ i, A ∈ P i) → A ∈ consensus P) ∧
      (∀ A, A ∈ consensus P → ∃ i, A ∈ P i) := by
  exact SplitConsensus.main_guarantee P hP

theorem opposite_rootings_example :
    IsTree fourLeft ∧ IsTree fourRight ∧
    pair fourLeft fourRight = fourCenter ∧
    fourLeft ∩ fourRight = fourStar ∧
    HasSplit fourCenter {0, 1} ∧ ¬HasSplit fourStar {0, 1} := by
  exact SplitConsensus.opposite_rootings_example

theorem rooted_triple_boundary :
    IsTree fourLeft ∧ IsTree fourLarge ∧
    DisplaysTriple fourLeft 0 1 2 ∧ DisplaysTriple fourLarge 0 1 2 ∧
    ¬DisplaysTriple (pair fourLeft fourLarge) 0 1 2 := by
  exact SplitConsensus.rooted_triple_boundary

theorem extension_boundary :
    IsTree fiveLeft ∧ IsTree fiveRight ∧
    RestrictsAlong firstFour fiveLeft fourLeft ∧
    RestrictsAlong firstFour fiveRight fourLeft ∧
    RestrictsAlong firstFour (pair fiveLeft fiveRight) fourStar ∧
    HasSplit (pair fourLeft fourLeft) {0, 1} ∧
    ¬HasSplit fourStar {0, 1} := by
  exact SplitConsensus.extension_boundary

theorem addOutgroup_is_tree {H : Family α} (hH : IsTree H) : IsTree (addOutgroup H) := by
  exact SplitConsensus.addOutgroup_is_tree hH

theorem rootAtOutgroup_is_tree [Nonempty α] {H : Family (Option α)}
    (hH : IsTree H) : IsTree (rootAtOutgroup H) := by
  exact SplitConsensus.rootAtOutgroup_is_tree hH

theorem rootAtOutgroup_addOutgroup {H : Family α} (hH : IsTree H) :
    rootAtOutgroup (addOutgroup H) = H := by
  exact SplitConsensus.rootAtOutgroup_addOutgroup hH

theorem addOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family β) :
    restrictTree (optionEmbedding e) (addOutgroup H) =
      addOutgroup (restrictTree e H) := by
  exact SplitConsensus.addOutgroup_restrict e H

theorem rootAtOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family (Option β)) :
    restrictTree e (rootAtOutgroup H) =
      rootAtOutgroup (restrictTree (optionEmbedding e) H) := by
  exact SplitConsensus.rootAtOutgroup_restrict e H

theorem rootAtOutgroup_cluster_iff_split (H : Family (Option α)) (A : Finset α) :
    A ∈ rootAtOutgroup H ↔ HasSplit H (liftCluster A) := by
  exact SplitConsensus.rootAtOutgroup_cluster_iff_split H A

theorem outgroupMethod_regular {k : ℕ} (F : ProfileMethod k) (hF : IsRegularMethod F) :
    IsRegularMethod (outgroupMethod F) := by
  exact SplitConsensus.outgroupMethod_regular F hF

theorem outgroupMethod_extension {k : ℕ} (F : ProfileMethod k)
    (hF : SplitExtensionStable F) : RootExtensionStable (outgroupMethod F) := by
  exact SplitConsensus.outgroupMethod_extension F hF

theorem extension_obstruction_transfer {k : ℕ}
    (hroot : ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ RootExtensionStable F) :
    ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ SplitExtensionStable F := by
  exact SplitConsensus.extension_obstruction_transfer hroot

end SplitConsensusChallenge
