module

public import FoldingGap.AltDefs
public import FoldingGap.Narrow

@[expose] public section

noncomputable section
namespace FoldingGap
open Finset
open scoped Classical BigOperators

namespace Figure

theorem wide_valid : Valid wide := by
  constructor
  · decide
  · decide
  · unfold Arc; decide
  · unfold Arc; decide
  · rfl
  · rfl
  · rfl
  · decide
  · unfold Function.Injective
    decide
  · decide
  · decide
  · decide

theorem wide_terminal : Terminal wide := by
  unfold Terminal
  decide

theorem thin_multi : Multi thin := by
  constructor
  · rw [Subsingleton.elim (show DecidableEq ThinPt from fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq ThinPt)]
    decide
  · unfold Arc; decide
  · rfl
  · rfl
  · rfl
  · decide
  · unfold Function.Injective
    decide
  · decide
  · decide
  · decide

theorem wide_fit : Fits input wide wideMap := by
  constructor
  · intro i
    split
    · exact (show ∀ j, input.spec j → wideMap.tail j = wideMap.head j by
        simp only [input]; decide) i (by assumption)
    · exact (show ∀ j, ¬input.spec j → Arc wide (wideMap.tail j) (wideMap.head j) by
        simp only [input,Arc]; decide) i (by assumption)
  · intro i sp
    rcases sp with rfl|rfl|rfl
    · exact ⟨_,_,Or.inr ⟨2,by decide,rfl⟩,Or.inr ⟨3,by decide,rfl⟩,
        2,4,by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,.refl⟩
    · exact ⟨_,_,Or.inl ⟨1,by decide,rfl⟩,Or.inl ⟨2,by decide,rfl⟩,
        8,5,by unfold Arc; decide,by unfold Arc; decide,by decide,.refl,
        Relation.ReflTransGen.single (by unfold Arc; decide)⟩
    · exact ⟨_,_,Or.inr ⟨4,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,6,11,
        by unfold Arc; decide,by unfold Arc; decide,by decide,
        Relation.ReflTransGen.single (by unfold Arc; decide),.refl⟩
  · have h : ∀ i j, j ∈ input.branch i →
        (¬input.spec i ∧ ¬input.spec j ∧ wideMap.head i = wideMap.head j ∧
          wideMap.tail i = wideMap.tail j) ∨
        ((wideMap.head i = wideMap.tail j ∨ Arc wide (wideMap.head i) (wideMap.tail j)) ∧
          (input.spec i → input.spec j → wideMap.head i ≠ wideMap.head j)) := by
      simp only [input,Arc]; decide
    intro i j e
    exact (h i j e).imp_right (fun h => ⟨h.1.elim (fun e => by rw [e]) Relation.ReflTransGen.single,h.2⟩)
  · have h : ∀ i a, a ∈ input.buds i →
        (wideMap.head i = wide.leaf a ∨ Arc wide (wideMap.head i) (wide.leaf a) ∨
          ∃ z, Arc wide (wideMap.head i) z ∧ Arc wide z (wide.leaf a)) ∧
        (input.spec i → wideMap.head i ≠ wide.leaf a) := by
      simp only [input,Arc]; decide
    intro i a e
    refine ⟨?_,(h i a e).2⟩
    rcases (h i a e).1 with r|r|⟨_,r,q⟩
    · rw [r]
    · exact .single r
    · exact (Relation.ReflTransGen.single r).tail q

theorem thin_path : Reach thin 2 4 :=
  (Relation.ReflTransGen.single (show Arc thin 2 3 by unfold Arc; decide)).tail
    (by unfold Arc; decide)

theorem thin_fit : Fits input thin thinMap := by
  constructor
  · intro i
    split
    · exact (show ∀ j, input.spec j → thinMap.tail j = thinMap.head j by
        simp only [input]; decide) i (by assumption)
    · exact (show ∀ j, ¬input.spec j → Arc thin (thinMap.tail j) (thinMap.head j) by
        simp only [input,Arc]; decide) i (by assumption)
  · intro i sp
    rcases sp with rfl|rfl|rfl
    · exact ⟨_,_,Or.inr ⟨2,by decide,rfl⟩,Or.inr ⟨3,by decide,rfl⟩,
        2,3,by unfold Arc; decide,by unfold Arc; decide,by decide,thin_path,
        Relation.ReflTransGen.single (by unfold Arc; decide)⟩
    · exact ⟨_,_,Or.inl ⟨1,by decide,rfl⟩,Or.inl ⟨2,by decide,rfl⟩,
        6,7,by unfold Arc; decide,by unfold Arc; decide,by decide,
        Relation.ReflTransGen.single (by unfold Arc; decide),
        Relation.ReflTransGen.single (by unfold Arc; decide)⟩
    · exact ⟨_,_,Or.inr ⟨4,by decide,rfl⟩,Or.inr ⟨5,by decide,rfl⟩,8,9,
        by unfold Arc; decide,by unfold Arc; decide,by decide,
        Relation.ReflTransGen.single (by unfold Arc; decide),
        Relation.ReflTransGen.single (by unfold Arc; decide)⟩
  · have h : ∀ i j, j ∈ input.branch i →
        (¬input.spec i ∧ ¬input.spec j ∧ thinMap.head i = thinMap.head j ∧
          thinMap.tail i = thinMap.tail j) ∨
        ((thinMap.head i = thinMap.tail j ∨ Arc thin (thinMap.head i)
            (thinMap.tail j) ∨ (thinMap.head i = 1 ∧ thinMap.tail j = 4)) ∧
          (input.spec i → input.spec j → thinMap.head i ≠ thinMap.head j)) := by
      simp only [input,Arc]; decide
    intro i j e
    rcases h i j e with x|⟨q,d⟩
    · exact .inl x
    refine .inr ⟨?_,d⟩
    rcases q with r|r|⟨r,t⟩
    · rw [r]
    · exact .single r
    · rw [r,t]
      exact thin_path.head (by unfold Arc; decide)
  · have h : ∀ i a, a ∈ input.buds i →
        (thinMap.head i = thin.leaf a ∨ Arc thin (thinMap.head i) (thin.leaf a) ∨
          ∃ z, Arc thin (thinMap.head i) z ∧ Arc thin z (thin.leaf a)) ∧
        (input.spec i → thinMap.head i ≠ thin.leaf a) := by
      simp only [input,Arc]; decide
    intro i a e
    refine ⟨?_,(h i a e).2⟩
    rcases (h i a e).1 with r|r|⟨_,r,q⟩
    · rw [r]
    · exact .single r
    · exact (Relation.ReflTransGen.single r).tail q

end Figure

end FoldingGap
