module
public import BackboneCount.Defs
public section

namespace BackboneCount

/-- Lemma 1, edge compatibility for the projected splits of a binary tree. -/
theorem edgeCriterion {X : Clade} {r : ℕ} {H : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hsize : 3 ≤ X.card) (hH : binary (X.erase r) H)
    (hP : proper X P) : displays H P ↔ ∀ C ∈ H, allowed P C := by
  sorry

/-- Theorem 2, count trees up to leaf-preserving isomorphism. The anchor is
part of the backbone and may be absent from any of the other input trees. -/
theorem standCount {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) :
    let Y := X.erase r
    inside (states Y K B) P Y.card Y = (stand Y K B P).card := by
  sorry

/-- Corollary 3, size of the state space and work for admissible child pairs. -/
theorem tableBounds {Y K : Clade} {B : Hierarchy}
    (hK : K ⊆ Y) (hm : 2 ≤ K.card) (hB : binary K B) :
    let S := states Y K B
    S.card ≤ (2 * K.card) * 2 ^ (Y \ K).card ∧
    (∑ C ∈ S, (leftChildren S C).card) ≤ (4 * K.card) * 3 ^ (Y \ K).card := by
  sorry

/-- Theorem 4, multiplicity of every oriented edge split in the stand. -/
theorem splitMultiplicity {X K : Clade} {r : ℕ} {B : Hierarchy} {P : Profile}
    (hr : r ∈ X) (hK : K ⊆ X.erase r) (hm : 2 ≤ K.card) (hB : binary K B)
    (hP : proper X P) (C : Clade) :
    let Y := X.erase r
    let S := states Y K B
    outside Y S P Y.card C * inside S P Y.card C =
      ((stand Y K B P).filter fun H => C ∈ H).card := by
  sorry

end BackboneCount
