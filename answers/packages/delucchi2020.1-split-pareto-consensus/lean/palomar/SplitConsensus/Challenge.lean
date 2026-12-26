-- BEGIN SHARED DEFINITIONS
import Mathlib

/-!
The exact hierarchy representation of rooted phylogenetic trees from
Delucchi--Hoessly--Paolini, Section 1.1. A split is an UNORDERED bipartition
of the original taxon set. It is not a cluster with a distinguished outgroup.
-/
set_option autoImplicit false

namespace SplitConsensus

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Family (α : Type*) := Set (Finset α)

def Laminar (A B : Finset α) : Prop :=
  Disjoint A B ∨ A ⊆ B ∨ B ⊆ A

def SplitCompatible (A B : Finset α) : Prop :=
  Laminar A B ∨ A ∪ B = Finset.univ

/-- Actual rooted phylogenetic trees, represented by their complete cluster families. -/
structure IsTree (H : Family α) : Prop where
  empty_absent : (∅ : Finset α) ∉ H
  full_present : Finset.univ ∈ H
  singleton_present : ∀ x : α, {x} ∈ H
  laminar : ∀ A ∈ H, ∀ B ∈ H, Laminar A B

/-- Split support, extended to the empty/full pair to simplify the algebra. -/
def CutSupport (H : Family α) (A : Finset α) : Prop :=
  A ∈ H ∨ Aᶜ ∈ H

/-- A genuine edge split has two nonempty sides. -/
def HasSplit (H : Family α) (A : Finset α) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ CutSupport H A

def Small (A : Finset α) : Prop := 2 * A.card ≤ Fintype.card α

/-- Unanimous clusters are retained; small sides may use either rooting of a shared split. -/
def Selected {I : Type*} (P : I → Family α) (A : Finset α) : Prop :=
  (∀ i, A ∈ P i) ∨
    (Small A ∧ (∃ i, A ∈ P i) ∧ ∀ i, CutSupport (P i) A)

def consensus {I : Type*} (P : I → Family α) : Family α :=
  {A | Selected P A}

def Refines (H K : Family α) : Prop := H ⊆ K

/-- Relabelling by an actual taxon bijection; the inverse is applied to each cluster. -/
def rename {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (H : Family α) : Family β :=
  {B | B.map e.symm.toEmbedding ∈ H}

/-- The two-profile operation; finite profiles are still defined directly above. -/
def pair (H K : Family α) : Family α :=
  consensus (fun b : Bool => if b then H else K)

def ConsensusLE (H K : Family α) : Prop := pair H K = H

/-- The usual rooted-triple test in the cluster representation. -/
def DisplaysTriple (H : Family α) (a b c : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∃ A ∈ H, a ∈ A ∧ b ∈ A ∧ c ∉ A

/-- Pull a cluster back to a selected, injectively labelled subset of taxa. -/
def pullCluster {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (B : Finset β) : Finset α :=
  Finset.univ.filter (fun a => e a ∈ B)

/-- Literal restriction semantics: intersect every cluster and discard empty intersections. -/
def RestrictsAlong {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family β) (K : Family α) : Prop :=
  ∀ A : Finset α, A ∈ K ↔ A.Nonempty ∧ ∃ B ∈ H, pullCluster e B = A

/-- Four-taxon examples retain the root information through their actual clusters. -/
def fourStar : Family (Fin 4) :=
  {Finset.univ, {0}, {1}, {2}, {3}}

def fourLeft : Family (Fin 4) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {0, 1}}

def fourRight : Family (Fin 4) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {2, 3}}

def fourCenter : Family (Fin 4) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {0, 1}, {2, 3}}

def fourLarge : Family (Fin 4) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {0, 1, 3}}

def fiveLeft : Family (Fin 5) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {4}, {0, 1}}

def fiveRight : Family (Fin 5) :=
  {Finset.univ, {0}, {1}, {2}, {3}, {4}, {0, 1, 4}}

def firstFour : Fin 4 ↪ Fin 5 where
  toFun i := ⟨i.val, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 5 => x.val) h

/-- Restriction as an actual family, rather than merely the relational interface above. -/
def restrictTree {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family β) : Family α :=
  {A | A.Nonempty ∧ ∃ B ∈ H, pullCluster e B = A}

/-- `none` is the additional outgroup, and the old taxa are the `some` labels. -/
def someEmbedding : α ↪ Option α := ⟨some, Option.some_injective α⟩

def liftCluster (A : Finset α) : Finset (Option α) := A.map someEmbedding

/-- Add a new root with children the outgroup leaf and the old rooted tree. -/
def addOutgroup (H : Family α) : Family (Option α) :=
  {B | B = Finset.univ ∨ B = {none} ∨ ∃ A ∈ H, B = liftCluster A}

/-- Orient every ordinary split away from the outgroup and then remove that leaf. -/
def rootAtOutgroup (H : Family (Option α)) : Family α :=
  {A | A.Nonempty ∧ CutSupport H (liftCluster A)}

def optionEmbedding {β : Type*} (e : α ↪ β) : Option α ↪ Option β where
  toFun
    | none => none
    | some a => some (e a)
  inj' := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => cases h
    | some a =>
      cases b with
      | none => cases h
      | some b => exact congrArg some (e.injective (Option.some_injective _ h))

def optionEquiv {β : Type*} (e : α ≃ β) : Option α ≃ Option β where
  toFun := optionEmbedding e.toEmbedding
  invFun := optionEmbedding e.symm.toEmbedding
  left_inv := by intro a; cases a <;> simp [optionEmbedding]
  right_inv := by intro a; cases a <;> simp [optionEmbedding]

/-- A fixed-length method on every nonempty finite taxon type. Its naturality condition
below is the usual taxon neutrality, written as transport by a bijective restriction. -/
abbrev ProfileMethod (k : ℕ) :=
  (α : Type) → [Fintype α] → [DecidableEq α] → [Nonempty α] →
    (Fin k → Family α) → Family α

structure IsRegularMethod {k : ℕ} (F : ProfileMethod k) : Prop where
  tree : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : Fin k → Family α), (∀ i, IsTree (P i)) → IsTree (F α P)
  unanimous : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : Family α), IsTree H → F α (fun _ => H) = H
  anonymous : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (P : Fin k → Family α), (∀ i, IsTree (P i)) → ∀ s : Fin k ≃ Fin k,
      F α (fun i => P (s i)) = F α P
  neutral : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (e : α ≃ β)
    (P : Fin k → Family β), (∀ i, IsTree (P i)) →
      F α (fun i => restrictTree e.toEmbedding (P i)) =
        restrictTree e.toEmbedding (F β P)

def RootExtensionStable {k : ℕ} (F : ProfileMethod k) : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (e : α ↪ β)
    (P : Fin k → Family β), (∀ i, IsTree (P i)) →
      Refines (F α (fun i => restrictTree e (P i))) (restrictTree e (F β P))

/-- Literal single-split adaptation of DHP Definition 2.1. -/
def SplitExtensionStable {k : ℕ} (F : ProfileMethod k) : Prop :=
  ∀ {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β] (e : α ↪ β)
    (P : Fin k → Family β), (∀ i, IsTree (P i)) → ∀ A : Finset α,
      HasSplit (F α (fun i => restrictTree e (P i))) A →
        HasSplit (restrictTree e (F β P)) A

/-- The derived rooted method adds an outgroup before consensus and removes it by rerooting. -/
def outgroupMethod {k : ℕ} (F : ProfileMethod k) : ProfileMethod k :=
  fun α _ _ _ P => rootAtOutgroup (F (Option α) (fun i => addOutgroup (P i)))

end SplitConsensus
-- END SHARED DEFINITIONS

namespace SplitConsensusChallenge
open SplitConsensus
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem small_compatible_laminar {A B : Finset α}
    (hA : SplitConsensus.Small A) (hB : SplitConsensus.Small B) (h : SplitCompatible A B) : Laminar A B := by
  sorry

theorem consensus_is_tree {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) : IsTree (consensus P) := by
  sorry

theorem exact_splits {I : Type*} [Nonempty I] (P : I → Family α) (A : Finset α) :
    HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A := by
  sorry

theorem consensus_unanimity {I : Type*} [Nonempty I] (H : Family α) :
    consensus (fun _ : I => H) = H := by
  sorry

theorem consensus_reindex {I J : Type*} (f : J → I) (hf : Function.Surjective f)
    (P : I → Family α) : consensus (fun j => P (f j)) = consensus P := by
  sorry

theorem consensus_neutrality {β I : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : I → Family α) :
    rename e (consensus P) = consensus (fun i => rename e (P i)) := by
  sorry

theorem consensus_monotone {I : Type*} (P Q : I → Family α)
    (h : ∀ i, Refines (P i) (Q i)) : Refines (consensus P) (consensus Q) := by
  sorry

theorem no_invented_cluster {I : Type*} [Nonempty I] (P : I → Family α)
    {A : Finset α} (h : A ∈ consensus P) : ∃ i, A ∈ P i := by
  sorry

theorem consensus_batching {I : Type*} [Nonempty I]
    {J : I → Type*} [∀ i, Nonempty (J i)] (P : ∀ i, J i → Family α) :
    consensus (fun i => consensus (P i)) =
      consensus (fun z : Sigma J => P z.1 z.2) := by
  sorry

theorem pair_associative (H K L : Family α) :
    pair (pair H K) L = pair H (pair K L) := by
  sorry

theorem pair_is_glb (H K L : Family α) :
    ConsensusLE L (pair H K) ↔ ConsensusLE L H ∧ ConsensusLE L K := by
  sorry

theorem consensus_append {I J : Type*} [Nonempty I] [Nonempty J]
    (P : I → Family α) (Q : J → Family α) :
    consensus (Sum.elim P Q) = pair (consensus P) (consensus Q) := by
  sorry

theorem main_guarantee {I : Type*} [Nonempty I] (P : I → Family α)
    (hP : ∀ i, IsTree (P i)) :
    IsTree (consensus P) ∧
      (∀ A, HasSplit (consensus P) A ↔ ∀ i, HasSplit (P i) A) ∧
      (∀ A, (∀ i, A ∈ P i) → A ∈ consensus P) ∧
      (∀ A, A ∈ consensus P → ∃ i, A ∈ P i) := by
  sorry

theorem opposite_rootings_example :
    IsTree fourLeft ∧ IsTree fourRight ∧
    pair fourLeft fourRight = fourCenter ∧
    fourLeft ∩ fourRight = fourStar ∧
    HasSplit fourCenter {0, 1} ∧ ¬HasSplit fourStar {0, 1} := by
  sorry

theorem rooted_triple_boundary :
    IsTree fourLeft ∧ IsTree fourLarge ∧
    DisplaysTriple fourLeft 0 1 2 ∧ DisplaysTriple fourLarge 0 1 2 ∧
    ¬DisplaysTriple (pair fourLeft fourLarge) 0 1 2 := by
  sorry

theorem extension_boundary :
    IsTree fiveLeft ∧ IsTree fiveRight ∧
    RestrictsAlong firstFour fiveLeft fourLeft ∧
    RestrictsAlong firstFour fiveRight fourLeft ∧
    RestrictsAlong firstFour (pair fiveLeft fiveRight) fourStar ∧
    HasSplit (pair fourLeft fourLeft) {0, 1} ∧
    ¬HasSplit fourStar {0, 1} := by
  sorry

theorem addOutgroup_is_tree {H : Family α} (hH : IsTree H) : IsTree (addOutgroup H) := by
  sorry

theorem rootAtOutgroup_is_tree [Nonempty α] {H : Family (Option α)}
    (hH : IsTree H) : IsTree (rootAtOutgroup H) := by
  sorry

theorem rootAtOutgroup_addOutgroup {H : Family α} (hH : IsTree H) :
    rootAtOutgroup (addOutgroup H) = H := by
  sorry

theorem addOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family β) :
    restrictTree (optionEmbedding e) (addOutgroup H) =
      addOutgroup (restrictTree e H) := by
  sorry

theorem rootAtOutgroup_restrict {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ↪ β) (H : Family (Option β)) :
    restrictTree e (rootAtOutgroup H) =
      rootAtOutgroup (restrictTree (optionEmbedding e) H) := by
  sorry

theorem rootAtOutgroup_cluster_iff_split (H : Family (Option α)) (A : Finset α) :
    A ∈ rootAtOutgroup H ↔ HasSplit H (liftCluster A) := by
  sorry

theorem outgroupMethod_regular {k : ℕ} (F : ProfileMethod k) (hF : IsRegularMethod F) :
    IsRegularMethod (outgroupMethod F) := by
  sorry

theorem outgroupMethod_extension {k : ℕ} (F : ProfileMethod k)
    (hF : SplitExtensionStable F) : RootExtensionStable (outgroupMethod F) := by
  sorry

theorem extension_obstruction_transfer {k : ℕ}
    (hroot : ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ RootExtensionStable F) :
    ¬ ∃ F : ProfileMethod k, IsRegularMethod F ∧ SplitExtensionStable F := by
  sorry

end SplitConsensusChallenge
