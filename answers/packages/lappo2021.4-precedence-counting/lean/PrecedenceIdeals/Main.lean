module

public import PrecedenceIdeals.Defs

@[expose] public section

namespace PrecedenceIdeals

variable {A : Type} [Preorder A] [DecidableEq A]
  [DecidableRel ((· ≤ ·) : A → A → Prop)]

private def withoutPivot (s : Finset A) (x : A) (hx : x ∈ s) :
    {I : Ideal s // x ∉ I.val} ≃ Ideal (s \ upper s x) where
  toFun I := ⟨I.val.val, by
    constructor
    · intro y hy
      refine Finset.mem_sdiff.mpr ⟨I.val.property.1 hy, ?_⟩
      intro hu
      exact I.property (I.val.property.2 hx hy (Finset.mem_filter.mp hu).2)
    · intro a b ha hb hab
      exact I.val.property.2 (Finset.mem_sdiff.mp ha).1 hb hab⟩
  invFun I := ⟨⟨I.val, by
    constructor
    · exact I.property.1.trans Finset.sdiff_subset
    · intro a b ha hb hab
      refine I.property.2 (Finset.mem_sdiff.mpr ⟨ha, ?_⟩) hb hab
      intro hu
      exact (Finset.mem_sdiff.mp (I.property.1 hb)).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (I.property.1 hb)).1,
          (Finset.mem_filter.mp hu).2.trans hab⟩)⟩, by
    intro hi
    exact (Finset.mem_sdiff.mp (I.property.1 hi)).2 (Finset.mem_filter.mpr ⟨hx, le_rfl⟩)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private def withPivot (s : Finset A) (x : A) (hx : x ∈ s) :
    {I : Ideal s // x ∈ I.val} ≃ Ideal (s \ lower s x) where
  toFun I := ⟨I.val.val \ lower s x, by
    constructor
    · intro y hy
      exact Finset.mem_sdiff.mpr ⟨I.val.property.1 (Finset.mem_sdiff.mp hy).1,
        (Finset.mem_sdiff.mp hy).2⟩
    · intro a b ha hb hab
      exact Finset.mem_sdiff.mpr ⟨I.val.property.2 (Finset.mem_sdiff.mp ha).1
        (Finset.mem_sdiff.mp hb).1 hab, (Finset.mem_sdiff.mp ha).2⟩⟩
  invFun I := ⟨⟨I.val ∪ lower s x, by
    constructor
    · exact Finset.union_subset (I.property.1.trans Finset.sdiff_subset) (Finset.filter_subset _ _)
    · intro a b ha hb hab
      by_cases hlow : a ∈ lower s x
      · exact Finset.mem_union_right _ hlow
      · rcases Finset.mem_union.mp hb with hb | hb
        · exact Finset.mem_union_left _ (I.property.2 (Finset.mem_sdiff.mpr ⟨ha, hlow⟩) hb hab)
        · exact False.elim (hlow (Finset.mem_filter.mpr ⟨ha, hab.trans (Finset.mem_filter.mp hb).2⟩))⟩,
    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, le_rfl⟩)⟩
  left_inv I := by
    apply Subtype.ext
    apply Subtype.ext
    exact Finset.sdiff_union_of_subset (fun y hy =>
      I.val.property.2 (Finset.mem_filter.mp hy).1 I.property (Finset.mem_filter.mp hy).2)
  right_inv I := by
    apply Subtype.ext
    ext y
    have hdisjoint (hy : y ∈ I.val) : y ∉ lower s x := (Finset.mem_sdiff.mp (I.property.1 hy)).2
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hy | hy, hn⟩
      · exact hy
      · exact False.elim (hn hy)
    · exact fun hy => ⟨Or.inl hy, hdisjoint hy⟩

theorem ideal_count_recurrence {A : Type} [Fintype A] [Preorder A] [DecidableEq A]
    [DecidableRel ((· ≤ ·) : A → A → Prop)] (s : Finset A) (x : A) (hx : x ∈ s) :
    Nat.card (Ideal s) =
      Nat.card (Ideal (s \ upper s x)) + Nat.card (Ideal (s \ lower s x)) := by
  classical
  let split := (Equiv.sumCompl (fun I : Ideal s => x ∈ I.val)).symm.trans
    (Equiv.sumCongr (withPivot s x hx) (withoutPivot s x hx))
  rw [Nat.card_congr split, Nat.card_sum, add_comm]

theorem ideal_count_empty {A : Type} [Preorder A] :
    Nat.card (Ideal (∅ : Finset A)) = 1 := by
  classical
  have h : Unique (Ideal (∅ : Finset A)) := {
    default := ⟨∅, by simp [IsIdeal]⟩
    uniq := fun I => Subtype.ext (Finset.subset_empty.mp I.property.1)
  }
  let _ := h
  exact Nat.card_unique

end PrecedenceIdeals
