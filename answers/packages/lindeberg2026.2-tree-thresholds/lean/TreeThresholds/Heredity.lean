module

public import TreeThresholds.Static

set_option autoImplicit false

@[expose] public section

namespace TreeThresholdsDraft.Proof
open Finset Relation
open scoped Classical

variable {X : Type*} [DecidableEq X]

lemma intersect_good {i : Input X} {μ : Profile X} {k : ℕ} {s : Finset X}
    (good : Good i μ k s) (d : Finset X) (sub : d ⊆ s) (ne : d.Nonempty)
    (cl : ClosedAt i μ d) : Good i μ k d := by
  induction good generalizing d with
  | grow s B _ _ cap sm c subgood ih =>
    by_cases covered : ∃ t ∈ B, d ⊆ t
    · obtain ⟨t,ht,h⟩ := covered
      exact ih t ht d h ne cl
    let F := (B.image (fun t => d ∩ t)).filter Finset.Nonempty
    refine Good.grow d F ne cl ((card_filter_le _ _).trans (card_image_le.trans cap)) ?_ ?_ ?_
    · intro w hw
      obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_filter.mp hw).1
      exact ssubset_def.mpr ⟨inter_subset_left,fun e => covered ⟨t,ht,e.trans inter_subset_right⟩⟩
    · intro p hp h hn
      have miss : μ p ≠ s := fun he => hn (Subset.antisymm (cl p hp h) (he.symm ▸ sub))
      obtain ⟨t,ht,h'⟩ := c p hp (h.trans sub) miss
      have inside := subset_inter h h'
      exact ⟨d ∩ t,mem_filter.mpr ⟨mem_image_of_mem _ ht,
        (card_pos.mp p.property.1).mono inside⟩,inside⟩
    intro w hw
    obtain ⟨mem,nonempty⟩ := mem_filter.mp hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp mem
    refine ih t ht (d ∩ t) inter_subset_right nonempty ?_
    intro p hp h
    exact subset_inter (cl _ hp (h.trans inter_subset_left))
      (closed_good (subgood _ ht) _ hp (h.trans inter_subset_right))

variable [Fintype X]

/-- `thm:hereditary` A single closed set with no local cover obstructs a profile. -/
theorem independent_covers (i : Input X) (μ : Profile X) (k : ℕ) :
    Good i μ k univ ↔ (univ : Finset X).Nonempty ∧
      ∀ s : Finset X, s.Nonempty → ClosedAt i μ s →
        ∃ B : Finset (Finset X), B.card ≤ k ∧
          (∀ t ∈ B, t ⊂ s ∧ t.Nonempty ∧ ClosedAt i μ t) ∧ Fits i μ s B := by
  constructor
  · intro h
    refine ⟨nonempty_good h,?_⟩
    intro s ne cl
    obtain ⟨B,cap,sm,cov,sub⟩ := next_sets (intersect_good h s (subset_univ s) ne cl)
    exact ⟨B,cap,fun t ht => ⟨sm t ht,nonempty_good (sub t ht),closed_good (sub t ht)⟩,cov⟩
  rintro ⟨ne,test⟩
  apply (table_criterion i μ k).mpr
  let S := univ.filter fun s : Finset X => s.Nonempty ∧ ClosedAt i μ s
  refine ⟨S,mem_filter.mpr ⟨mem_univ _,ne,fun _ _ _ => subset_univ _⟩,?_⟩
  intro s hs
  obtain ⟨ns,cl⟩ := (mem_filter.mp hs).2
  obtain ⟨B,cap,sm,cov⟩ := test _ ns cl
  exact ⟨ns,cl,B,fun t ht => mem_filter.mpr ⟨mem_univ _,(sm t ht).2⟩,
    cap,fun t ht => (sm t ht).1,cov⟩

end TreeThresholdsDraft.Proof
