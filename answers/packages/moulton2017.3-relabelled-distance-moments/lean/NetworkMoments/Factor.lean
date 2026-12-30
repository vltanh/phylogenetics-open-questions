module

public import NetworkMoments.RowDefs

@[expose] public section

namespace NetworkMoments
open Finset
noncomputable section

theorem free_weight {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (f : α → κ) (b : κ) (h : ∀ x y, f x = f y → f x ≠ b → x = y) :
    profileWeight (Fintype.card α) (colourProfile f) =
      ((colourProfile f b).factorial : ℚ) / (Fintype.card α).factorial := by
  unfold profileWeight
  rw [prod_eq_single b]
  · intro c _ hc
    have hle : colourProfile f c ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      exact h x y (hx'.trans hy'.symm) (hx' ▸ hc)
    interval_cases colourProfile f c <;> rfl
  · simp

variable {α I : Type*} [Fintype I] [DecidableEq I] [DecidableEq α]

omit [DecidableEq I] in
lemma marked_unique (u : I → α) (x y : α) (h : marks u x = marks u y)
    (hne : marks u x ≠ ∅) : x = y := by
  obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
  have hj : i ∈ marks u y := h ▸ hi
  exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2

variable [Fintype α]

theorem marks_weight (u : I → α) :
    profileWeight (Fintype.card α) (colourProfile (marks u)) =
      ((colourProfile (marks u) ∅).factorial : ℚ) / (Fintype.card α).factorial :=
  free_weight _ ∅ (marked_unique u)

theorem paired_weight (u v : I → α) :
    profileWeight (Fintype.card α) (colourProfile (fun x => (marks u x, marks v x))) =
      ((colourProfile (fun x => (marks u x, marks v x)) (∅,∅)).factorial : ℚ) /
        (Fintype.card α).factorial := by
  refine free_weight _ (∅,∅) ?_
  intro x y he hne
  obtain ⟨hu,hv⟩ := Prod.mk.inj he
  by_cases h : marks u x = ∅
  · exact marked_unique v x y hv (fun hh => hne (Prod.ext h hh))
  · exact marked_unique u x y hu h

end
end NetworkMoments
