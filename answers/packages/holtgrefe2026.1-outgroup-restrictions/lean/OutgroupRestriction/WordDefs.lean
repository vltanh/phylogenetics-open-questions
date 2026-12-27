module

public import OutgroupRestriction.BridgeDefs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- A two-leaf restriction of a reduced view records the blocks visible
along a branch and the positions of the original cut-arcs on it. -/
abbrev Slots (L B : Type*) := List (B ⊕ Finset L)

/-- Substitute the word of hidden blocks at each cut-arc. -/
def fillSlots {L B : Type*} (W : Finset L → List B) (p : Slots L B) : List B :=
  p.flatMap (Sum.elim (fun b => [b]) W)

/-- Proper cut clusters are laminar. A branch to u has a single slot for
each cut cluster separating u from v. Literal symbols need no restriction. -/
def Layout {L B : Type*} (S : Finset L) (cuts : Finset (Finset L))
    (path : L → L → Slots L B) : Prop :=
  (∀ C ∈ cuts, C.Nonempty ∧ C ⊂ S) ∧
  (∀ C ∈ cuts, ∀ D ∈ cuts, ∀ u ∈ C, u ∈ D → C ⊆ D ∨ D ⊆ C) ∧
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (∀ C, Sum.inr C ∈ path u v → C ∈ cuts ∧ u ∈ C ∧ v ∉ C) ∧
    (∀ C ∈ cuts, u ∈ C → v ∉ C → ∃ a b : Slots L B,
      path u v = a ++ Sum.inr C :: b ∧ Sum.inr C ∉ a ∧ Sum.inr C ∉ b)

/-- The decoration on a card is empty away from cut clusters. -/
def Supported {L B : Type*} (cuts : Finset (Finset L)) (W : Finset L → List B) : Prop :=
  ∀ C, C ∉ cuts → W C = []

/-- Bad deletions charge distinct reticulations. In a hidden block,
two distinct surviving reticulations cannot both be charged. -/
def Charges {L B : Type*} (S : Finset L) (k r : ℕ) (visible : L → ℕ)
    (W : L → Finset L → List B) : Prop :=
  r ≤ k ∧ ∃ bad ⊆ S, ∃ H : Finset ℕ, H.card = r ∧ ∃ hit : L → ℕ,
    (∀ x ∈ bad, hit x ∈ H) ∧ Set.InjOn hit bad ∧
    (∀ x ∈ S, visible x ≤ r ∧ (visible x = r ↔ x ∉ bad) ∧
       (visible x = r → ∀ C, W x C = [])) ∧
    (∀ x ∈ S, ∀ C, W x C ≠ [] → ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧
      ¬ ∃ y ∈ bad, ∃ z ∈ bad, hit y = a ∧ hit z = b)

/-- A reduced view and a word for each suppressed cut chain. -/
structure Decorated (L V B : Type*) where
  view : V
  word : Finset L → List B

/-- The same two-leaf branch is read from each ordinary card retaining
both taxa. The literal symbols and cut positions depend only on the view. -/
def DeckLaws {L V B : Type*} [DecidableEq L] (S : Finset L) (k r : ℕ)
    (count : V → ℕ) (cuts : V → Finset (Finset L)) (path : V → L → L → Slots L B)
    (D : L → Decorated L V B) (read : L → L → List B) : Prop :=
  Charges S k r (fun x => count (D x).view) (fun x => (D x).word) ∧
  ∀ x ∈ S, Layout (S.erase x) (cuts (D x).view) (path (D x).view) ∧
    Supported (cuts (D x).view) (D x).word ∧
    ∀ u ∈ S.erase x, ∀ v ∈ S.erase x, u ≠ v →
      fillSlots (D x).word (path (D x).view u v) = read u v

end OutgroupRestriction
