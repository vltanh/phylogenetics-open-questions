module

public import FoldingGap.FigInput

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure


theorem near {x y : Pt} (h : x = y ∨ Arc host x y ∨ (Arc host x 4 ∧ Arc host 4 y)) :
    Reach host x y := by
  rcases h with rfl|e|⟨p,q⟩
  · exact .refl
  · exact Relation.ReflTransGen.single e
  · exact (Relation.ReflTransGen.single p).tail q

theorem fits : Fits input host location := by
  constructor
  · intro i
    split
    · exact (show ∀ j, input.spec j → location.tail j = location.head j by
        simp only [input]; decide) i (by assumption)
    · exact (show ∀ j, ¬input.spec j → Arc host (location.tail j) (location.head j) by
        simp only [input,Arc]; decide) i (by assumption)
  · intro i sp
    rcases sp with rfl|rfl|rfl
    · exact ⟨_,_,Or.inr ⟨2,by decide,rfl⟩,Or.inr ⟨3,by decide,rfl⟩,
        2,3,by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,.refl⟩
    · exact ⟨_,_,Or.inl ⟨1,by decide,rfl⟩,Or.inl ⟨2,by decide,rfl⟩,
        6,7,by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,.refl⟩
    · exact ⟨_,_,Or.inr ⟨4,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,4,9,
        by unfold Arc; decide,by unfold Arc; decide,by decide,
        Relation.ReflTransGen.single (by unfold Arc; decide),.refl⟩
  · have h : ∀ i j, j ∈ input.branch i →
        (¬input.spec i ∧ ¬input.spec j ∧ location.head i = location.head j ∧
          location.tail i = location.tail j) ∨
        ((location.head i = location.tail j ∨ Arc host (location.head i) (location.tail j)) ∧
          (input.spec i → input.spec j → location.head i ≠ location.head j)) := by
      simp only [input,Arc]; decide
    intro i j e
    exact (h i j e).imp_right (fun h => ⟨near (h.1.imp_right Or.inl),h.2⟩)
  · have h : ∀ i a, a ∈ input.buds i →
        (location.head i = host.leaf a ∨ Arc host (location.head i) (host.leaf a) ∨
          (Arc host (location.head i) 4 ∧ Arc host 4 (host.leaf a))) ∧
        (input.spec i → location.head i ≠ host.leaf a) := by
      simp only [input,Arc]; decide
    exact fun i a e => ⟨near (h i a e).1,(h i a e).2⟩

theorem host_cost : costs host = ⟨1,1,3,10,10,1⟩ := by
  have h : hybrids host = 1 := by
    unfold hybrids
    rw [filter_congr (fun i _ => show Hybrid host i ↔ 2 ≤ (host.parents i).length from Iff.rfl)]
    decide
  have t : trees host = 3 := by
    unfold trees
    rw [filter_congr
      (fun i _ => show TreePoint host i ↔ 2 ≤ (host.children i).length from Iff.rfl)]
    decide
  have l := Valid.upper_level host
  have f := Valid.has_block host h.ge
  have v : Fintype.card Pt = 10 := by decide
  have r : excess host = 1 := by unfold excess; decide
  have e := good_host.total_arcs
  simp only [costs,Costs.mk.injEq]
  omega


end Figure

end FoldingGap
