module
public import BackboneCount.Results
public section

namespace BackboneCountChallenge
open BackboneCount

theorem edgeCriterion {X : Clade} {r : ℕ} {H : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hsize : 3 ≤ X.card) (hH : binary (X.erase r) H)
    (hP : proper X P) : displays H P ↔ ∀ C ∈ H, allowed P C :=
  BackboneCount.edgeCriterion hr hsize hH hP

theorem standCount {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) :
    let Y := X.erase r
    inside (states Y K B) P Y.card Y = (stand Y K B P).card :=
  BackboneCount.standCount hr hK hm hB hP

theorem tableBounds {Y K : Clade} {B : Hierarchy}
    (hK : K ⊆ Y) (hm : 2 ≤ K.card) (hB : binary K B) :
    let S := states Y K B
    S.card ≤ (2 * K.card) * 2 ^ (Y \ K).card ∧
    (∑ C ∈ S, (leftChildren S C).card) ≤ (4 * K.card) * 3 ^ (Y \ K).card :=
  BackboneCount.tableBounds hK hm hB

theorem splitMultiplicity {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) (C : Clade) :
    let Y := X.erase r
    let S := states Y K B
    outside Y S P Y.card C * inside S P Y.card C =
      ((stand Y K B P).filter fun H => C ∈ H).card :=
  BackboneCount.splitMultiplicity hr hK hm hB hP C

end BackboneCountChallenge
