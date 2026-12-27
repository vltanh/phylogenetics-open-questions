module

public import AnchoredHybrids.Realization

set_option autoImplicit false

@[expose] public section

namespace AnchoredHybridsDraft

open Finset Relation

namespace Proof

variable {X : Type*} [Fintype X] [DecidableEq X] {E : X → X → Prop}
  {m : X → Finset (ColorRow X)} {k : ℕ}

open scoped Classical

omit [Fintype X] [DecidableEq X] in
lemma discrete_rows : AllIncomparable (ColorRow X) :=
  fun _ _ h => h

omit [Fintype X] [DecidableEq X] in
lemma shared (hc : Completes (colorSpec E) m) (x : X) :
    .left ∈ m x ∧ .right ∈ m x ∧ .vertex x ∈ m x :=
  ⟨(hc .left x).1 trivial,(hc .right x).1 trivial,(hc (.vertex x) x).1 rfl⟩

lemma all_mixed (hc : Completes (colorSpec E) m) :
    MixedSignatures m = univ.image m := by
  ext s
  refine ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,?_⟩⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨l,r,_⟩ := shared hc x
  refine ⟨⟨_,l⟩,?_⟩
  intro i he
  rw [he,in_principal] at l r
  have eq := (discrete_rows _ _ l).symm.trans (discrete_rows _ _ r)
  cases eq

/-- `lem:color` -/
theorem color_cost (E : X → X → Prop) (m : X → Finset (ColorRow X))
    (hc : Completes (colorSpec E) m) :
    (MixedSignatures m).card = (univ.image m).card ∧
    BlockBudget m = (univ.image m).card := by
  have hm := all_mixed hc
  refine ⟨congrArg card hm,le_antisymm ?_ ?_⟩
  · apply Finset.sup_le
    intro i _
    rw [← hm]
    exact card_le_card (filter_subset _ _)
  apply Finset.le_sup_of_le (mem_univ (ColorRow.left : ColorRow X))
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨hm ▸ hs,?_⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  intro i hi
  exact .single ⟨x,(shared hc x).1,hi⟩

noncomputable def classSet (f : X → Fin k) (c : Fin k) : Finset (ColorRow X) :=
  univ.filter fun i => match i with
    | ColorRow.left | ColorRow.right => True
    | ColorRow.vertex x => f x = c

omit [DecidableEq X] in
lemma class_completion (f : X → Fin k) (hf : ∀ x y, E x y → f x ≠ f y) :
    Completes (colorSpec E) (classSet f ∘ f) := by
  intro i x
  cases i with
  | left => simp [classSet,colorSpec]
  | right => simp [classSet,colorSpec]
  | vertex y =>
    simp only [Function.comp_apply,classSet,mem_filter,mem_univ,true_and,colorSpec]
    exact ⟨fun h => congrArg f h.symm,fun e => (hf x y e).symm⟩

/-- `lem:color` -/
theorem color_completion (E : X → X → Prop) (k : ℕ) :
    Colorable E k ↔ ∃ m : X → Finset (ColorRow X), Completes (colorSpec E) m ∧
      (univ.image m).card ≤ k := by
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨_,class_completion f hf,?_⟩
    rw [← image_image]
    exact card_image_le.trans (le_trans (card_le_univ _) (Fintype.card_fin k).le)
  rintro ⟨m,hc,hk⟩
  let S := univ.image m
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥S) ≤ Fintype.card (Fin k) by
      rw [Fintype.card_coe,Fintype.card_fin]
      exact hk)
  let f (x : X) : ↥S := ⟨m x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  refine ⟨c ∘ f,?_⟩
  intro x y he h
  have hs : m x = m y := congrArg Subtype.val (c.injective h)
  exact (hc (.vertex y) x).2 he (hs ▸ (shared hc y).2.2)

end Proof

end AnchoredHybridsDraft
