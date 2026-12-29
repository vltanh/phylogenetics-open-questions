module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.ByContra

@[expose] public section
namespace SharedClusters

open Finset
open scoped BigOperators

variable {X I J : Type*} [Fintype X] [DecidableEq X]

abbrev PartialPartition (X I : Type*) := X → Option I

def Selected (P : PartialPartition X I) (A : Set I) (x : X) : Prop :=
  ∃ i, P x = some i ∧ i ∈ A

def Common (P : PartialPartition X I) (Q : PartialPartition X J)
    (S : Finset X) : Prop :=
  ∃ A : Set I, ∃ B : Set J,
    (∀ x, x ∈ S ↔ Selected P A x) ∧ (∀ x, x ∈ S ↔ Selected Q B x)

def Linked (P : PartialPartition X I) (Q : PartialPartition X J) (x y : X) : Prop :=
  (∃ i, P x = some i ∧ P y = some i) ∨
  (∃ j, Q x = some j ∧ Q y = some j)

abbrev Reach (P : PartialPartition X I) (Q : PartialPartition X J) :=
  Relation.ReflTransGen (Linked P Q)

def Safe (P : PartialPartition X I) (Q : PartialPartition X J) (x : X) : Prop :=
  ∀ y, Reach P Q x y → P y ≠ none ∧ Q y ≠ none

noncomputable def atom (P : PartialPartition X I) (Q : PartialPartition X J)
    (x : X) : Finset X := by
  classical
  exact univ.filter (Reach P Q x)

def Candidate (P : PartialPartition X I) (Q : PartialPartition X J)
    (S : Finset X) : Prop :=
  (∃ x, Safe P Q x ∧ 2 ≤ (atom P Q x).card ∧ S = atom P Q x) ∨
  (∃ x y, x ≠ y ∧ Safe P Q x ∧ Safe P Q y ∧
    atom P Q x = {x} ∧ atom P Q y = {y} ∧ S = {x, y})

noncomputable def localCandidates (P : PartialPartition X I)
    (Q : PartialPartition X J) : Finset (Finset X) := by
  classical
  exact ((univ.filter fun x => Safe P Q x ∧ 2 ≤ (atom P Q x).card).image (atom P Q)) ∪
    ((univ.product univ).filter fun xy : X × X => xy.1 ≠ xy.2 ∧
      Safe P Q xy.1 ∧ Safe P Q xy.2 ∧ atom P Q xy.1 = {xy.1} ∧
      atom P Q xy.2 = {xy.2}).image (fun xy => {xy.1, xy.2})

def Compatible (A B : Finset X) : Prop := A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def Overlap (A B : Finset X) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

def Soft (H : Finset (Finset X)) (S : Finset X) : Prop :=
  ∀ C ∈ H, Compatible S C

structure PhyloTree (X : Type*) [Fintype X] [DecidableEq X] where
  clades : Finset (Finset X)
  root_mem : univ ∈ clades
  singleton_mem : ∀ x, {x} ∈ clades
  nonempty : ∀ C ∈ clades, C.Nonempty
  laminar : ∀ A ∈ clades, ∀ B ∈ clades, Compatible A B

def Child (T : PhyloTree X) (u C : Finset X) : Prop :=
  C ∈ T.clades ∧ C ⊂ u ∧
    ∀ D ∈ T.clades, C ⊂ D → D ⊂ u → False

noncomputable def children (T : PhyloTree X) (u : Finset X) : Finset (Finset X) := by
  classical
  exact T.clades.filter (Child T u)

noncomputable def childMap (T : PhyloTree X) (u : Finset X) (x : X) : Option (Finset X) := by
  classical
  exact if h : ∃ C, Child T u C ∧ x ∈ C then some (Classical.choose h) else none

def SiblingUnion (T : PhyloTree X) (u S : Finset X) : Prop :=
  ∃ A : Finset (Finset X), A ⊆ children T u ∧ S = A.biUnion id

def Shared (T U : PhyloTree X) (S : Finset X) : Prop :=
  ∃ u ∈ T.clades, ∃ v ∈ U.clades, SiblingUnion T u S ∧ SiblingUnion U v S

noncomputable def globalCandidates (T U : PhyloTree X) : Finset (Finset X) := by
  classical
  exact T.clades.biUnion fun u =>
    U.clades.biUnion fun v => localCandidates (childMap T u) (childMap U v)

def weight (w : X → ℕ) (S : Finset X) : ℕ := ∑ x ∈ S, w x

def MinimumShared (T U : PhyloTree X) (w : X → ℕ) (S : Finset X) : Prop :=
  Shared T U S ∧ 2 ≤ S.card ∧
    ∀ R : Finset X, Shared T U R → 2 ≤ R.card → weight w S ≤ weight w R

def MinimumCandidate (T U : PhyloTree X) (w : X → ℕ) (S : Finset X) : Prop :=
  S ∈ globalCandidates T U ∧
    ∀ R ∈ globalCandidates T U, weight w S ≤ weight w R

def BlockPartition (H : Finset (Finset X)) (P : Finset (Finset X)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  P.biUnion id = univ ∧ (∀ B ∈ P, Soft H B)

def blockUnion (A : Finset (Finset X)) : Finset X := A.biUnion id

def mergeBlocks (P A : Finset (Finset X)) : Finset (Finset X) :=
  insert (blockUnion A) (P \ A)

def residualChoice (A B : Finset (Finset X)) : Finset (Finset X) :=
  insert (blockUnion A) (B \ A)

def Legal (H : Finset (Finset X)) (P A : Finset (Finset X)) : Prop :=
  A ⊆ P ∧ 2 ≤ A.card ∧ Soft H (blockUnion A)

def Minimal (H : Finset (Finset X)) (P A : Finset (Finset X)) : Prop :=
  Legal H P A ∧ ∀ B, Legal H P B → B ⊆ A → B = A

def MinimalStep (H : Finset (Finset X)) (P Q : Finset (Finset X)) : Prop :=
  ∃ A, Minimal H P A ∧ Q = mergeBlocks P A

abbrev PartitionState (H : Finset (Finset X)) :=
  {P : Finset (Finset X) // BlockPartition H P}

def MinimalMove (H : Finset (Finset X)) (P Q : PartitionState H) : Prop :=
  MinimalStep H P.1 Q.1

def LegalMove (H : Finset (Finset X)) (P Q : PartitionState H) : Prop :=
  ∃ A, Legal H P.1 A ∧ Q.1 = mergeBlocks P.1 A

def MinimumCardMove (H : Finset (Finset X)) (P Q : PartitionState H) : Prop :=
  ∃ A, Legal H P.1 A ∧ (∀ B, Legal H P.1 B → A.card ≤ B.card) ∧
    Q.1 = mergeBlocks P.1 A

def partitionRank {H : Finset (Finset X)} (P : PartitionState H) : ℕ := P.1.card

abbrev CurrentLeaf (P : Finset (Finset X)) := {B : Finset X // B ∈ P}

def currentBlocks (P : Finset (Finset X)) (A : Finset (CurrentLeaf P)) : Finset (Finset X) :=
  A.image Subtype.val

def liftCurrent (P : Finset (Finset X)) (A : Finset (CurrentLeaf P)) : Finset X :=
  blockUnion (currentBlocks P A)

noncomputable def projectClade (P : Finset (Finset X)) (C : Finset X) :
    Finset (CurrentLeaf P) := by
  classical
  exact univ.filter (fun B => B.1 ⊆ C)

noncomputable def quotientClades (T : PhyloTree X) (P : Finset (Finset X)) :
    Finset (Finset (CurrentLeaf P)) := by
  classical
  exact ((T.clades.image (projectClade P)).filter Finset.Nonempty) ∪
    (univ.image fun B : CurrentLeaf P => ({B} : Finset (CurrentLeaf P)))

noncomputable def asCurrent (P A : Finset (Finset X)) : Finset (CurrentLeaf P) := by
  classical
  exact univ.filter (fun B => B.1 ∈ A)

end SharedClusters
