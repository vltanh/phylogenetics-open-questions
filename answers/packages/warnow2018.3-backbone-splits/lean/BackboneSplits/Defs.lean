module
public import Mathlib

@[expose] public section

namespace BackboneSplits

variable {α : Type*} [DecidableEq α]

abbrev SplitFamily (α : Type*) := Finset (Finset α)

/-- Orient every split away from a fixed anchor. A maximal laminar split family
    with trivial splits represents an unrooted binary labelled tree. -/
def Binary (V : Finset α) (anchor : α) (T : SplitFamily α) : Prop :=
  anchor ∈ V ∧ 3 ≤ V.card ∧
  (∀ s ∈ T, s.Nonempty ∧ s ⊆ V ∧ anchor ∉ s) ∧
  (∀ x ∈ V, x ≠ anchor → {x} ∈ T) ∧
  V.erase anchor ∈ T ∧
  (∀ s ∈ T, ∀ t ∈ T, s ⊆ t ∨ t ⊆ s ∨ Disjoint s t) ∧
  T.card = 2 * V.card - 3

/-- Reorient at a possibly new anchor in the restricted leaf set. -/
def restrictSplit (V S : Finset α) (newAnchor : α) (s : Finset α) : Finset α :=
  (if newAnchor ∈ s then V \ s else s) ∩ S

def restrict (V S : Finset α) (newAnchor : α) (T : SplitFamily α) : SplitFamily α :=
  (T.image (restrictSplit V S newAnchor)).erase ∅

/-- A placement sits between two lifts of a backbone split, one containing
    the extra leaf on the anchor-free side and one excluding it. -/
def Attaches (T : SplitFamily α) (C : Finset α) (x : α) (e : Finset α) : Prop :=
  e.Nonempty ∧ ∃ s ∈ T, ∃ t ∈ T, s ∩ C = e ∧ t ∩ C = e ∧ x ∈ s ∧ x ∉ t

def ValidChoices (V C : Finset α) (B : SplitFamily α)
    (A : α → SplitFamily α) : Prop :=
  C ⊆ V ∧ ∀ x ∈ V \ C, (A x).Nonempty ∧ A x ⊆ B

def Admissible (V C : Finset α) (anchor : α) (B : SplitFamily α)
    (A : α → SplitFamily α) (T : SplitFamily α) : Prop :=
  Binary V anchor T ∧ restrict V C anchor T = B ∧
  ∀ x ∈ V \ C, ∃ e ∈ A x, Attaches T C x e

/-- All edges strictly in the anchor-free component are strict subclusters.
    The split edge itself may be used on either side of a lift. -/
def Positive (A : α → SplitFamily α) (x : α) (e : Finset α) : Prop :=
  ∃ f ∈ A x, f ⊆ e

def Negative (A : α → SplitFamily α) (x : α) (e : Finset α) : Prop :=
  ∃ f ∈ A x, ¬ f ⊂ e

/-- A cut description of the edge-connected hull in a tree. -/
def Hull (P : SplitFamily α) (e : Finset α) : Prop :=
  e ∈ P ∨ ∃ f ∈ P, ∃ g ∈ P, f ⊂ e ∧ ¬ g ⊆ e

def EdgeConnected (B P : SplitFamily α) : Prop :=
  ∀ e ∈ B, Hull P e → e ∈ P

def Hanging (V C : Finset α) (A : α → SplitFamily α) (e : Finset α) : Finset α :=
  (V \ C).filter fun x => e ∈ A x

def IsCandidate (V C : Finset α) (B : SplitFamily α)
    (A : α → SplitFamily α) (s : Finset α) : Prop :=
  s.Nonempty ∧
  ∃ e ∈ B,
    (s ∩ C = e ∧ (∀ x ∈ V \ C, x ∈ s → Positive A x e) ∧
      (∀ x ∈ V \ C, x ∉ s → Negative A x e)) ∨ s ⊆ Hanging V C A e

noncomputable def candidates (V C : Finset α) (B : SplitFamily α)
    (A : α → SplitFamily α) : SplitFamily α := by
  classical
  exact V.powerset.filter (IsCandidate V C B A)

/-- Edge projection via the restriction of a single extra leaf extension.
    The two anchors may differ when the first one is absent from the observation. -/
def ProjectsTo (C S : Finset α) (anchor newAnchor x : α)
    (B : SplitFamily α) (e d : Finset α) : Prop :=
  ∃ T : SplitFamily α,
    Binary (insert x C) anchor T ∧ restrict (insert x C) C anchor T = B ∧
    Attaches T C x e ∧
    Attaches (restrict (insert x C) (insert x S) newAnchor T) S x d

noncomputable def preimage (C S : Finset α) (anchor newAnchor x : α)
    (B : SplitFamily α) (d : Finset α) : SplitFamily α := by
  classical
  exact B.filter fun e => ProjectsTo C S anchor newAnchor x B e d

end BackboneSplits
