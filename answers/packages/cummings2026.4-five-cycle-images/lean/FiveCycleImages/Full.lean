module

public import FiveCycleImages.Affine

@[expose] public noncomputable section

namespace FiveCycleImages


private lemma lift_image {O : Type} (reduce : CF → O) (expand : O → CF)
    (h : ∀ v, reduce (expand v) = v) (D : Params → Prop) (f : Params → O)
    (test : O → Prop)
    (img : ∀ o, (∀ p, D p → test (f p)) ∧ (test o ↔ ∃! p, D p ∧ f p = o))
    (rev : Bool) (u : CF) :
    let T := fun v => expand (reduce (orient rev v)) = orient rev v ∧ test (reduce (orient rev v))
    (∀ p, D p → T (orient rev (expand (f p)))) ∧
    (T u ↔ ∃! p, D p ∧ orient rev (expand (f p)) = u) := by
  intro T
  have hf (p : Params) (hp : D p) : T (orient rev (expand (f p))) := by
    unfold T
    rw [orient_twice, h]
    exact ⟨rfl, (img (f p)).1 p hp⟩
  refine ⟨hf, ?_⟩
  constructor
  · rintro ⟨hu,ht⟩
    obtain ⟨p, ⟨hp, he⟩, huniq⟩ := (img _).2.mp ht
    refine ⟨p, ⟨hp, ?_⟩, ?_⟩
    · rw [he, hu, orient_twice]
    rintro v ⟨hv, heq⟩
    apply huniq v
    exact ⟨hv, by rw [← heq, orient_twice, h]⟩
  rintro ⟨p, ⟨hp, rfl⟩, _⟩
  exact hf _ hp

/-- Exact image and unique effective parameters in the original probability space. -/
theorem full_image (j : Row) (rev : Bool) (u : CF) :
    (∀ p, rowDomain j p → fits j rev (render j rev p)) ∧
    (fits j rev u ↔ ∃! p, rowDomain j p ∧ render j rev p = u) := by
  cases j with
  | B => exact lift_image _ _ reduce_expand0 _ _ _ pendant_B_image rev u
  | C => exact lift_image _ _ reduce_expand1 _ _ _ pendant_C_image rev u
  | AB => exact lift_image _ _ reduce_expand4 _ _ _ hybrid_arc_image rev u
  | BC => exact lift_image _ _ reduce_expand5 _ _ _ next_arc_image rev u
  | CD => exact lift_image _ _ reduce_expand6 _ _ _ central_arc_image rev u

end FiveCycleImages
