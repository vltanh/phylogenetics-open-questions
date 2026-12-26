module
public import BackboneSplits.ConstructionDefs

@[expose] public section
namespace BackboneSplits
open Finset

structure Source (α : Type*) where
  leaves : Finset α
  anchor : α
  tree : SplitFamily α

variable {α : Type*} [DecidableEq α]

def ValidProfile (V : Finset α) (P : Finset (Source α)) : Prop :=
  ∀ q ∈ P, q.leaves ⊆ V ∧ Binary q.leaves q.anchor q.tree

def Displays (V : Finset α) (P : Finset (Source α)) (T : SplitFamily α) : Prop :=
  ∀ q ∈ P, BackboneSplits.restrict V q.leaves q.anchor T = q.tree

def Allowed (V : Finset α) (P : Finset (Source α)) (s : Finset α) : Prop :=
  ∀ q ∈ P, restrictSplit V q.leaves q.anchor s = ∅ ∨ restrictSplit V q.leaves q.anchor s ∈ q.tree

instance (V : Finset α) (P : Finset (Source α)) (s : Finset α) : Decidable (Allowed V P s) := by
  unfold Allowed
  infer_instance

def screen (V : Finset α) (P : Finset (Source α)) (X : SplitFamily α) : SplitFamily α :=
  X.filter (Allowed V P)

def agrees (s t : Finset α) : Prop := s ⊆ t ∨ t ⊆ s ∨ Disjoint s t

instance (s t : Finset α) : Decidable (agrees s t) := by
  unfold agrees
  infer_instance

def compatible (X : SplitFamily α) (s : Finset α) : SplitFamily α :=
  X.filter (agrees s)

def level (X : SplitFamily α) : ℕ → SplitFamily α
  | 0 => ∅
  | n+1 =>
    let Y := level X n
    X.filter fun s => s.card = 1 ∨ ∃ u ∈ Y, ∃ v ∈ Y, Disjoint u v ∧ u ∪ v = s

def feasible (V : Finset α) (anchor : α) (X : SplitFamily α) : Prop :=
  anchor ∈ V ∧ 3 ≤ V.card ∧ V.erase anchor ∈ level X (V.card - 1)

instance (V : Finset α) (a : α) (X : SplitFamily α) : Decidable (feasible V a X) := by
  unfold feasible
  infer_instance

/-- Reachability from the feasible root by splitting into productive children.
    Either child can occur first in the ordered pair. -/
inductive Marked (V : Finset α) (a : α) (X : SplitFamily α) : Finset α → Prop where
  | root (h : feasible V a X) : Marked V a X (V.erase a)
  | child {u v : Finset α} (parent : Marked V a X (u ∪ v)) (hd : Disjoint u v)
      (hu : u ∈ level X (V.card - 1)) (hv : v ∈ level X (V.card - 1)) :
      Marked V a X u

def prune (V : Finset α) (anchor : α) (X : SplitFamily α) : SplitFamily α :=
  X.filter fun s => s.Nonempty ∧ s ⊆ V ∧ anchor ∉ s ∧ feasible V anchor (compatible X s)

noncomputable def matchesQuartets (V : Finset α) (T : SplitFamily α) (q : Source α) : ℕ := by
  classical
  exact ((q.leaves.powersetCard 4).filter fun S => ∀ z ∈ S,
    BackboneSplits.restrict V S z T = BackboneSplits.restrict q.leaves S z q.tree).card

noncomputable def score {ι : Type*} (V : Finset α) (T : SplitFamily α)
    (I : Finset ι) (Q : ι → Source α) : ℕ :=
  ∑ i ∈ I, matchesQuartets V T (Q i)

noncomputable def padded {ι : Type*} (C : Finset α) (x : α)
    (I : Finset ι) (Q : ι → Source α) (D : Finset α) (R : α → Source α)
    (T : SplitFamily α) : ℕ :=
  (4 * C.card.choose 4 + 1) * score (insert x C) T I Q + score (insert x C) T D R

end BackboneSplits
