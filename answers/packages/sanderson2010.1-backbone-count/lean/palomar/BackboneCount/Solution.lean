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
  intro C hC
  unfold allowed
  intro p hp
  obtain ⟨D, hD, hsep | hsep⟩ := hP p hp
  · rcases hH C hC D hD with hCD | hDC | hdis
    · exact Or.inr (Or.inl (hsep.2.mono_right hCD))
    · exact Or.inr (Or.inr (Or.inl (hsep.1.trans hDC)))
    · exact Or.inl (hdis.symm.mono_left hsep.1)
  · rcases hH C hC D hD with hCD | hDC | hdis
    · exact Or.inl (hsep.2.mono_right hCD)
    · exact Or.inr (Or.inr (Or.inr (hsep.1.trans hDC)))
    · exact Or.inr (Or.inl (hdis.symm.mono_left hsep.1))

/-- Each backbone clade or empty core has at most one state per extra-taxon subset. -/
theorem state_card_bound {Y K : Clade} {B : Hierarchy}
    (hB : binary K B) : (states Y K B).card ≤ (2 * K.card) * 2 ^ (Y \ K).card := by
  classical
  rcases hB with ⟨hK, _, _, _, _, _, hBcard⟩
  have hcore : (insert ∅ B).card ≤ 2 * K.card := by
    have hins := Finset.card_insert_le ∅ B
    have hpos := Finset.card_pos.mpr hK
    omega
  unfold states
  calc
    _ ≤ ((insert ∅ B).biUnion fun D => ((Y \ K).powerset.image fun E => D ∪ E)).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    _ ≤ (insert ∅ B).card * 2 ^ (Y \ K).card := by
      apply Finset.card_biUnion_le_card_mul
      intro D _
      exact Finset.card_image_le.trans_eq (Finset.card_powerset _)
    _ ≤ _ := Nat.mul_le_mul_right _ hcore

end BackboneCount
