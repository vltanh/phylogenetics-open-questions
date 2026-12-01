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

def proper (X : Clade) (P : Profile) : Prop :=
  ∀ p ∈ P, p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 ⊆ X

def displays (H : Hierarchy) (P : Profile) : Prop :=
  ∀ p ∈ P, ∃ C ∈ H, (p.1 ⊆ C ∧ Disjoint p.2 C) ∨ (p.2 ⊆ C ∧ Disjoint p.1 C)

def allowed (P : Profile) (C : Clade) : Prop :=
  ∀ p ∈ P, Disjoint p.1 C ∨ Disjoint p.2 C ∨ p.1 ⊆ C ∨ p.2 ⊆ C

noncomputable def stand (Y K : Clade) (B : Hierarchy) (P : Profile) : Finset Hierarchy := by
  classical
  exact Y.powerset.powerset.filter fun H => binary Y H ∧ restriction H K = B ∧ displays H P

def states (Y K : Clade) (B : Hierarchy) : Hierarchy :=
  ((insert ∅ B).biUnion fun D => ((Y \ K).powerset.image fun E => D ∪ E)).erase ∅

/-- Choose one of the two orders of each nontrivial bipartition. -/
noncomputable def leftChildren (S : Hierarchy) (C : Clade) : Hierarchy := by
  classical
  exact C.powerset.filter fun A =>
    A ∈ S ∧ (C \ A) ∈ S ∧ ∃ x ∈ A, ∀ y ∈ C \ A, x < y

noncomputable def inside (S : Hierarchy) (P : Profile) : ℕ → Clade → ℕ
  | 0, _ => 0
  | k + 1, C => by
    classical
    exact if C ∈ S ∧ allowed P C then
      if C.card = 1 then 1 else
        ∑ A ∈ leftChildren S C, inside S P k A * inside S P k (C \ A)
      else 0

/-- Count contexts by walking up to a larger parent, with the sibling filled
in by its inside table. Fuel equal to the number of non-anchor taxa suffices. -/
noncomputable def outside (Y : Clade) (S : Hierarchy) (P : Profile) : ℕ → Clade → ℕ
  | 0, _ => 0
  | k + 1, C => by
    classical
    exact (if C = Y then 1 else 0) +
      ∑ D ∈ S, if allowed P D then
        outside Y S P k D * (∑ A ∈ leftChildren S D,
          (if C = A then inside S P Y.card (D \ A) else 0) +
          (if C = D \ A then inside S P Y.card A else 0)) else 0

end BackboneCount

namespace BackboneCountChallenge
open BackboneCount

theorem edgeCriterion {X : Clade} {r : ℕ} {H : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hsize : 3 ≤ X.card) (hH : binary (X.erase r) H)
    (hP : proper X P) : displays H P ↔ ∀ C ∈ H, allowed P C := by
  sorry

theorem standCount {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) :
    let Y := X.erase r
    inside (states Y K B) P Y.card Y = (stand Y K B P).card := by
  sorry

theorem tableBounds {Y K : Clade} {B : Hierarchy}
    (hK : K ⊆ Y) (hm : 2 ≤ K.card) (hB : binary K B) :
    let S := states Y K B
    S.card ≤ (2 * K.card) * 2 ^ (Y \ K).card ∧
    (∑ C ∈ S, (leftChildren S C).card) ≤ (4 * K.card) * 3 ^ (Y \ K).card := by
  sorry

theorem splitMultiplicity {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) (C : Clade) :
    let Y := X.erase r
    let S := states Y K B
    outside Y S P Y.card C * inside S P Y.card C =
      ((stand Y K B P).filter fun H => C ∈ H).card := by
  sorry

end BackboneCountChallenge
