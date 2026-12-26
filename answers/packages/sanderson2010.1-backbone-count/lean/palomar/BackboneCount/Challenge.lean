module
public import Mathlib
public section

namespace BackboneCount

abbrev Clade := Finset ℕ
abbrev Hierarchy := Finset Clade
abbrev Profile := Finset (Clade × Clade)

def laminar (H : Hierarchy) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

/-- Maximal binary hierarchy on the non-anchor taxa. Cardinality counts all
singletons and the root. Each hierarchy represents an unordered labelled tree. -/
def binary (Y : Clade) (H : Hierarchy) : Prop :=
  Y.Nonempty ∧ H ⊆ Y.powerset ∧ ∅ ∉ H ∧ Y ∈ H ∧
    (∀ x ∈ Y, {x} ∈ H) ∧ laminar H ∧ H.card = 2 * Y.card - 1

def restriction (H : Hierarchy) (K : Clade) : Hierarchy :=
  (H.image (fun C => C ∩ K)).erase ∅

def displays (H : Hierarchy) (P : Profile) : Prop :=
  ∀ p ∈ P, ∃ C ∈ H, (p.1 ⊆ C ∧ Disjoint p.2 C) ∨ (p.2 ⊆ C ∧ Disjoint p.1 C)

def allowed (P : Profile) (C : Clade) : Prop :=
  ∀ p ∈ P, Disjoint p.1 C ∨ Disjoint p.2 C ∨ p.1 ⊆ C ∨ p.2 ⊆ C

def states (Y K : Clade) (B : Hierarchy) : Hierarchy :=
  ((insert ∅ B).biUnion fun D => ((Y \ K).powerset.image fun E => D ∪ E)).erase ∅



/-- A displayed split cannot cross any clade of a laminar hierarchy. -/
theorem allowed_of_displays {H : Hierarchy} {P : Profile}
    (hH : laminar H) (hP : displays H P) : ∀ C ∈ H, allowed P C := by
  sorry

/-- Each backbone clade or empty core has at most one state per extra-taxon subset. -/
theorem state_card_bound {Y K : Clade} {B : Hierarchy}
    (hB : binary K B) : (states Y K B).card ≤ (2 * K.card) * 2 ^ (Y \ K).card := by
  sorry

end BackboneCount
