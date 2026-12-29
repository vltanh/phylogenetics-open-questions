module

public import GreedyAnomaly.Defs

@[expose] public section
namespace GreedyAnomaly

def agree {X : Type*} (A B : Set X) : Prop :=
  A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def hierarchy {X : Type*} (H : Finset (Set X)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, agree A B

def multiple {X : Type*} (A : Set X) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b

def withinFibers {X Y : Type*} (f : Y → X) (K : Finset (Set Y)) : Prop :=
  ∀ B ∈ K, ∃ a, ∀ b ∈ B, f b = a

noncomputable def graft {X Y : Type*} (f : Y → X) (K : Finset (Set Y))
    (H : Finset (Set X)) : Finset (Set Y) := by
  classical
  exact K ∪ H.image (Set.preimage f)

end GreedyAnomaly
