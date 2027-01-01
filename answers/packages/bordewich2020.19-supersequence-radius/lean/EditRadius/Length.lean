module

public import EditRadius.Distance

@[expose] public noncomputable section

namespace EditRadius

open Finset

/-- **Lemma 14** (`lem:cap`). Padding and the insertion budgets give a supersequence of prescribed length. -/
theorem scs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, v.length ≤ L) :
    (∃ y : Word, y.length ≤ L ∧ ∀ v ∈ F, v.Sublist y) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ L-v.length := by
  constructor
  · rintro ⟨y,hy,all⟩
    let t : Word := y ++ List.replicate (L - y.length) 0
    have ht : t.length = L := by simp [t]; omega
    refine ⟨t,ht,fun v hv => ?_⟩
    have u := (length_tight v t).mpr ((all v hv).trans (List.sublist_append_left ..))
    omega
  rintro ⟨y,hy,all⟩
  refine ⟨y,hy.le,fun v hv => (length_tight v y).mp ?_⟩
  have := h v hv
  have := all v hv
  have := lev_band v y
  omega

/-- **Lemma 14** (`lem:cap`). Truncation and the deletion budgets give a subsequence of prescribed length. -/
theorem lcs_cap (F : List Word) (L : ℕ) (h : ∀ v ∈ F, L ≤ v.length) :
    (∃ y : Word, L ≤ y.length ∧ ∀ v ∈ F, y.Sublist v) ↔
      ∃ y : Word, y.length = L ∧ ∀ v ∈ F, lev v y ≤ v.length-L := by
  constructor
  · rintro ⟨y,hy,all⟩
    have ht : (y.take L).length = L := by rw [List.length_take,min_eq_left hy]
    refine ⟨y.take L,ht,fun v hv => ?_⟩
    rw [lev_symm]
    have u := (length_tight (y.take L) v).mpr ((List.take_sublist L y).trans (all v hv))
    omega
  rintro ⟨y,hy,all⟩
  refine ⟨y,hy.ge,fun v hv => (length_tight y v).mp ?_⟩
  rw [lev_symm]
  have := h v hv
  have := all v hv
  have := lev_band v y
  omega

end EditRadius
