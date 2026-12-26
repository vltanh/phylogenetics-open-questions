module

public import LikelihoodFaces.Defs

@[expose] public section

namespace LikelihoodFaces
open scoped BigOperators
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

private theorem product_nonneg {s : Finset E} {f : E → ℝ}
    (h : ∀ e ∈ s, 0 ≤ f e) : 0 ≤ ∏ e ∈ s, f e :=
  Finset.prod_induction f (fun x => 0 ≤ x)
    (fun _ _ ha hb => mul_nonneg ha hb) zero_le_one h

private theorem product_pos {s : Finset E} {f : E → ℝ}
    (h : ∀ e ∈ s, 0 < f e) : 0 < ∏ e ∈ s, f e :=
  Finset.prod_induction f (fun x => 0 < x)
    (fun _ _ ha hb => mul_pos ha hb) zero_lt_one h

theorem weight_nonneg {q : E → ℝ} (hq : Admissible q) (C : Finset E) :
    0 ≤ weight q C := by
  unfold weight
  exact mul_nonneg (product_nonneg (fun e _ => (hq e).1))
    (product_nonneg (fun e _ => sub_nonneg.mpr (hq e).2))

theorem weight_sum (q : E → ℝ) : ∑ C : Finset E, weight q C = 1 := by
  classical
  have h := Finset.prod_add q (fun e => 1 - q e) (Finset.univ : Finset E)
  simpa [weight] using h.symm

theorem weight_pos_iff {q : E → ℝ} (hq : Admissible q) (C : Finset E) :
    0 < weight q C ↔ saturated q ⊆ C ∧ C ⊆ positive q := by
  classical
  constructor
  · intro hw
    have hne : weight q C ≠ 0 := ne_of_gt hw
    have hprod := mul_ne_zero_iff.mp hne
    constructor
    · intro e he
      have heq : q e = 1 := (Finset.mem_filter.mp he).2
      by_contra heC
      have hx : e ∈ Finset.univ \ C := by simp [heC]
      have hfactor := (Finset.prod_ne_zero_iff.mp hprod.2) e hx
      exact hfactor (by simp [heq])
    · intro e he
      have hf := (Finset.prod_ne_zero_iff.mp hprod.1) e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e,
        lt_of_le_of_ne (hq e).1 (Ne.symm hf)⟩
  · rintro ⟨hS, hD⟩
    unfold weight
    apply mul_pos
    · exact product_pos (fun e he => (Finset.mem_filter.mp (hD he)).2)
    · apply product_pos
      intro e he
      have heC : e ∉ C := (Finset.mem_sdiff.mp he).2
      have hne : q e ≠ 1 := by
        intro h1
        exact heC (hS (Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1⟩))
      exact sub_pos.mpr (lt_of_le_of_ne (hq e).2 hne)

theorem saturated_subset_positive {q : E → ℝ} : saturated q ⊆ positive q := by
  classical
  intro e he
  have h : q e = 1 := (Finset.mem_filter.mp he).2
  simp [positive, h]

theorem weight_saturated_pos {q : E → ℝ} (hq : Admissible q) :
    0 < weight q (saturated q) :=
  (weight_pos_iff hq _).2 ⟨Finset.Subset.refl _, saturated_subset_positive⟩

theorem weight_positive_pos {q : E → ℝ} (hq : Admissible q) :
    0 < weight q (positive q) :=
  (weight_pos_iff hq _).2 ⟨saturated_subset_positive, Finset.Subset.refl _⟩

theorem endpoint_admissible (C : Finset E) : Admissible (endpoint C) := by
  intro e
  by_cases he : e ∈ C <;> simp [endpoint, he]

theorem saturated_endpoint (C : Finset E) : saturated (endpoint C) = C := by
  classical
  ext e
  simp [saturated, endpoint]

theorem positive_endpoint (C : Finset E) : positive (endpoint C) = C := by
  classical
  ext e
  constructor
  · intro h
    have hp : 0 < endpoint C e := (Finset.mem_filter.mp h).2
    by_contra he
    simpa [endpoint, he] using hp
  · intro he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ e, ?_⟩
    simp [endpoint, he]

theorem weight_endpoint (C D : Finset E) :
    weight (endpoint C) D = if C = D then 1 else 0 := by
  classical
  by_cases h : C = D
  · subst D
    rw [if_pos rfl]
    unfold weight
    have h1 : (∏ e ∈ C, endpoint C e) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      simp [endpoint, he]
    have h0 : (∏ e ∈ Finset.univ \ C, (1 - endpoint C e)) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      have hn : e ∉ C := (Finset.mem_sdiff.mp he).2
      simp [endpoint, hn]
    rw [h1, h0, one_mul]
  · rw [if_neg h]
    have hn := weight_nonneg (endpoint_admissible C) D
    have hnp : ¬ 0 < weight (endpoint C) D := by
      rw [weight_pos_iff (endpoint_admissible C) D, saturated_endpoint, positive_endpoint]
      rintro ⟨hCD, hDC⟩
      exact h (Finset.Subset.antisymm hCD hDC)
    exact le_antisymm (le_of_not_gt hnp) hn

end
end LikelihoodFaces
