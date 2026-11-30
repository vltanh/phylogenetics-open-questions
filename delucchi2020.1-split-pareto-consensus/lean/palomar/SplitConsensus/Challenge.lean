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
    exact congrArg Fin.val h

end SplitConsensus
-- END SHARED DEFINITIONS

namespace SplitConsensusChallenge
open SplitConsensus
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem small_compatible_laminar {A B : Finset α}
    (hA : Small A) (hB : Small B) (h : SplitCompatible A B) : Laminar A B := by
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

end SplitConsensusChallenge
