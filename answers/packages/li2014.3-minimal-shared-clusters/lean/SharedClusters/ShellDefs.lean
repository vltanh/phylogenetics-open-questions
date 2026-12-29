module

public import SharedClusters.Defs
public import SharedClusters.RunDefs

@[expose] public section
namespace SharedClusters

noncomputable section

open Finset

open scoped Classical

variable {X : Type*}

def forces (H : Finset (Finset X)) (C D : Finset X) : Prop :=
  C ∈ H ∧ D ∈ H ∧ (D ⊆ C ∨ ¬ Compatible C D)

abbrev accessible (H : Finset (Finset X)) := Relation.ReflTransGen (forces H)

variable [DecidableEq X]

def enclosure (H : Finset (Finset X)) (C : Finset X) :=
  blockUnion (H.filter (accessible H C))

def Strong (H : Finset (Finset X)) (U : Finset X) : Prop :=
  Soft H U ∧ ∀ S, Soft H S → Compatible U S

def band (H : Finset (Finset X)) (U : Finset X) :=
  H.filter (fun C => enclosure H C = U ∧ C ⊂ U)

def profile (H : Finset (Finset X)) (U : Finset X) (x : X) :=
  (band H U).filter (fun C => x ∈ C)

def region (H : Finset (Finset X)) (U : Finset X) (x : X) :=
  U.filter (fun y => profile H U y = profile H U x)

def regions (H : Finset (Finset X)) (U : Finset X) :=
  U.image (region H U)

def branching (H : Finset (Finset X)) :=
  (H.filter (fun C => ¬ Soft H C)).image (enclosure H)

def Unresolved (P : Finset (Finset X)) (U : Finset X) : Prop :=
  ¬ ∃ B ∈ P, U ⊆ B

def pending (H P : Finset (Finset X)) :=
  (branching H).filter (Unresolved P)

def excess (H P : Finset (Finset X)) :=
  ∑ U ∈ pending H P, ((regions H U).card - 2)

def Trace (R : Finset (Finset X) → Finset (Finset X) → Prop) :
    Finset (Finset X) → List (Finset (Finset X)) → Prop
  | P, [] => P.card ≤ 1
  | P, A :: T => R P A ∧ Trace R (mergeBlocks P A) T

variable [Fintype X]

def shells (H : Finset (Finset X)) :=
  insert univ (H.image (enclosure H))

def Available (H : Finset (Finset X)) (U B : Finset X) : Prop :=
  B ⊂ U ∧ ∀ D ∈ shells H, D ⊂ U → ¬ B ⊂ D

def PairReady (H : Finset (Finset X)) (B C : Finset X) : Prop :=
  ∃ U ∈ shells H, Available H U B ∧ Available H U C ∧
    ∃ Z ∈ regions H U, B ⊆ Z ∧ C ⊆ Z

def Nearest (T : PhyloTree X) (H : Finset (Finset X)) (U : Finset X) (x : X)
    (B : Finset X) : Prop :=
  B ∈ T.clades ∧ B ∈ profile H U x ∧ ∀ C ∈ T.clades, C ∈ profile H U x → B ⊆ C

def Base (T : PhyloTree X) (A U : Finset X) : Prop :=
  U ∈ T.clades ∧ A ⊆ U ∧ ∀ V ∈ T.clades, A ⊆ V → U ⊆ V

def Arc (F : Finset (Finset (Finset X))) (C D : Finset X) : Prop :=
  ∃ T V : PhyloTree X, T.clades ∈ F ∧ V.clades ∈ F ∧ C ∈ T.clades ∧
    (Child T C D ∨ (D ∈ V.clades ∧ Base T D C) ∨
      ∃ U A, Base V C U ∧ Child T C A ∧ Child V U D ∧ A ⊆ D)

def Forest (F : Finset (Finset (Finset X))) : Prop :=
  ∀ H ∈ F, ∃ T : PhyloTree X, T.clades = H

end

end SharedClusters
