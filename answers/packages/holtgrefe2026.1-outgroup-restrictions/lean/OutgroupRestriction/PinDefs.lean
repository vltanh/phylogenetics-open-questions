module

public import OutgroupRestriction.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

@[expose] public section

namespace OutgroupRestriction

/-- The unfixed reticulations, indexed in reverse topological order. -/
abbrev ChoiceMap (m : ℕ) := Fin m ≃ Fin m

/-- At any nonfinal step the chosen parent of an identified head has at
most two images. Its bit fixes the choice once the earlier images agree. -/
def BinaryParents (m : ℕ) (P : Finset (ChoiceMap m)) (bit : ChoiceMap m → Fin m → Bool) : Prop :=
  ∀ f ∈ P, ∀ g ∈ P, ∀ i : Fin m, i.val < m - 1 →
    (∀ j : Fin m, j.val < i.val → f j = g j) → bit f i = bit g i → f i = g i

/-- An orbit constraint asks for the image of one point. If f and g agree
with that prescription, h after the inverse of g after f meets it iff h does. -/
def Transports {m L : Type*} (P : Finset (m ≃ m)) (ok : (m ≃ m) → L → Prop) : Prop :=
  ∀ f ∈ P, ∀ g ∈ P, ∀ h ∈ P, ((f.trans g.symm).trans h) ∈ P ∧
    ∀ x, ok f x → ok g x → (ok ((f.trans g.symm).trans h) x ↔ ok h x)

/-- The marked generator determines the orbit of each leaf-bearing side.
An orbit match may still require an exchange of identical sibling subtrees.
The value of `wrong` records which labels need that exchange under a fixed lift. -/
structure Placement (L J : Type*) (m : ℕ) where
  maps : Finset (ChoiceMap m)
  bit : ChoiceMap m → Fin m → Bool
  ok : ChoiceMap m → L → Prop
  region : L → Option J
  wrong : ChoiceMap m → L → Bool

/-- Correct the copy choice independently in each interchangeable pair.
All labels outside a pair stay on their rigid side. -/
def Fitted {L J : Type*} {m : ℕ} (S : Finset L) (A : Placement L J m) : Prop :=
  ∃ f ∈ A.maps, ∃ flip : J → Bool, ∀ x ∈ S, A.ok f x ∧
    A.wrong f x = (A.region x).elim false flip

/-- Matching each orbit and comparing copy membership. If a lift matches
a pair of orbits, equality of its required exchanges means exactly that
the two copy assignments have the same relative positions. -/
def PlacementLaws {L J : Type*} {m : ℕ} (S : Finset L) (A : Placement L J m)
    (sameSource sameTarget : L → L → Prop) : Prop :=
  BinaryParents m A.maps A.bit ∧ Transports A.maps A.ok ∧
  (∀ T ⊆ S, T.card ≤ (m - 1) + 1 → ∃ f ∈ A.maps, ∀ x ∈ T, A.ok f x) ∧
  (∀ f ∈ A.maps, ∀ x ∈ S, A.ok f x → A.region x = none → A.wrong f x = false) ∧
  (∀ f ∈ A.maps, ∀ x ∈ S, ∀ y ∈ S, A.ok f x → A.ok f y →
    ∀ j, A.region x = some j → A.region y = some j →
      (A.wrong f x = A.wrong f y ↔ (sameSource x y ↔ sameTarget x y)))

end OutgroupRestriction
