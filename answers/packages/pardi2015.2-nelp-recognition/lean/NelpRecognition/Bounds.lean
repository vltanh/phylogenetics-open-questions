module

public import NelpRecognition.Inference

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {A T : Type}

/-- Keep one contained tree for each reduced tree of interest. -/
theorem trim_image [DecidableEq A] (W : Patterns A T) (S R : Finset T) (s : A → Bool)
    (hs : exactImage W S s) (p : T → Finset A)
    (hp : ∀ t ∈ R, (p t,t) ∈ W ∧ ∀ a ∈ p t, s a = true) :
    ∃ F : Finset T, R ⊆ F ∧ F ⊆ S ∧
      exactImage W F (fun a => decide (a ∈ R.biUnion p)) := by
  let u (a : A) := decide (a ∈ R.biUnion p)
  have sub (t : T) (h : produces W u t) : t ∈ S := by
    obtain ⟨q,hq,hu⟩ := h
    apply (hs t).mp
    refine ⟨q,hq,?_⟩
    intro a ha
    have hm : a ∈ R.biUnion p := of_decide_eq_true (hu a ha)
    obtain ⟨t',ht',hv⟩ := mem_biUnion.mp hm
    exact (hp t' ht').2 a hv
  refine ⟨S.filter (produces W u),?_,filter_subset ..,?_⟩
  · intro t ht
    have h : produces W u t :=
      ⟨p t,(hp t ht).1,fun a ha => decide_eq_true (mem_biUnion.mpr ⟨t,ht,ha⟩)⟩
    exact mem_filter.mpr ⟨sub t h,h⟩
  · intro t
    exact ⟨fun h => mem_filter.mpr ⟨sub t h,h⟩,fun h => (mem_filter.mp h).2⟩

theorem option_difference (U : Finset ℝ) (w : ℝ) (d : ℝ)
    (left : d ∈ U) (right : d+w ∈ U) (pos : 0 < w) :
    w ∈ ((U ×ˢ U).image (fun z => z.2-z.1)).filter (fun x => 0 < x) := by
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(d,d+w),mem_product.mpr ⟨left,right⟩,
    add_sub_cancel_left d w⟩,pos⟩

end NelpRecognition
