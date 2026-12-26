module
public import FragmentRefinement.Defs

@[expose] public noncomputable section
namespace FragmentRefinement
open scoped Classical
variable {X : Type*} [DecidableEq X] {C A B : Finset X} {lower h w r : ℝ}
  {tip : X → ℝ} {obs : Observations X} {t l u : DepthTree X}

def Clear (C : Finset X) (lower : ℝ) (tip : X → ℝ) (obs : Observations X) : Prop :=
  (∀ i ∈ C, lower < tip i) ∧
    ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ v, obs i j = some v → lower < v

omit [DecidableEq X] in
lemma Clear.sub (d : Clear C lower tip obs) (sub : A ⊆ C) :
    Clear A lower tip obs :=
  ⟨fun i hi => d.1 i (sub hi),
    fun i hi j hj => d.2 i (sub hi) j (sub hj)⟩

lemma Clear.raise (d : Clear C lower tip obs) :
    ∃ r, lower < r ∧ Clear C r tip obs := by
  let pairs := (C ×ˢ C).filter fun p => p.1 ≠ p.2
  let val : X × X → ℝ := fun p => (obs p.1 p.2).getD (lower + 1)
  let vals := insert (lower + 1) (C.image tip ∪ pairs.image val)
  have high : ∀ a ∈ vals, lower < a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with eq|z
    · linarith
    rcases Finset.mem_union.mp z with l|r
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp l
      exact d.1 i hi
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp r
    have ⟨hp,ne⟩ := Finset.mem_filter.mp hij
    have ⟨hi,hj⟩ := Finset.mem_product.mp hp
    cases e : obs i j with
    | none => simp [val,e]
    | some v => simpa [val,e] using d.2 _ hi _ hj ne v e
  have hn : vals.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  obtain ⟨r,hr,hs⟩ := exists_between (high _ (Finset.min'_mem vals hn))
  have small : ∀ a ∈ vals, r < a := fun a ha => lt_of_lt_of_le hs (Finset.min'_le vals a ha)
  refine ⟨r,hr,fun i hi => small _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))),?_⟩
  intro i hi j hj ne v eq
  apply small
  refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,ne⟩,?_⟩))
  simp [val,eq]

end FragmentRefinement
