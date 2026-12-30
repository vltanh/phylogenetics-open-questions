module

public import WickedForests.Transition
public import WickedForests.Weighted

set_option autoImplicit false

@[expose] public noncomputable section

namespace WickedForests
open Finset

theorem Proofs.necessary_row (t g : Tree) (length : Edge t → ℝ)
    (pos : ∀ s, 0 < length s) (beats : probability t t length < probability t g length) :
    ∃ y, (1,y) ∈ profiles true t ∧ countAt t y < countAt g y := by
  by_contra! no
  rw [WickedForests.Proofs.probability_rows,WickedForests.Proofs.probability_rows] at beats
  apply (not_le.mpr beats) (List.sum_le_sum ?_)
  rintro ⟨⟨e,y⟩,w⟩ hr
  have h := List.mem_map_of_mem (f:=Prod.fst) hr
  rw [factor_profiles] at h
  have one : e = 1 := by
    cases t <;> simp [profiles] at h <;> grind
  subst e
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (no y h))
    (factors_nonnegative _ _ _ pos _ hr)

variable {I : Type} [Fintype I]

private theorem blend (t : Tree) (g : I → Tree) (m : I → ℕ) (length : Edge t → ℝ)
    (pos : ∀ s, 0 < length s)
    (h : ∀ y, (1,y) ∈ profiles true t →
      (∑ i, m i * countAt (g i) y) ≤ (∑ i, m i) * countAt t y)
    (rs : List (Row t)) (hrs : rs ⊆ factors t true t) :
    let mass (u : Tree) := (rs.map fun row =>
        (countAt u row.1.2:ℝ) * row.2.value (fun s => Real.exp (-length s))).sum
    (∑ i, (m i:ℝ) * mass (g i)) ≤ (∑ i, (m i:ℝ)) * mass t := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨⟨e,y⟩,w⟩ := r
    obtain ⟨hr,tail⟩ := List.cons_subset.mp hrs
    have member := List.mem_map_of_mem (f:=Prod.fst) hr
    rw [factor_profiles] at member
    have one : e = 1 := by
      cases t <;> simp [profiles] at member <;> grind
    subst e
    have bound : (∑ i, (m i:ℝ) * countAt (g i) y) ≤ (∑ i, (m i:ℝ)) * countAt t y := by
      exact_mod_cast h y member
    have step := mul_le_mul_of_nonneg_right bound (factors_nonnegative t t true pos _ hr)
    simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    apply add_le_add _ (ih tail)
    simpa only [sum_mul,mul_assoc] using step

/-- The coefficients can involve arbitrarily many proposed rivals.
The same weights on the history rows apply to every rival. -/
theorem Proofs.mixture_exclusion (t : Tree) (gs : List Tree) (g : I → Tree) (m : I → ℕ)
    (present : ∀ i, g i ∈ gs) (nonzero : 0 < ∑ i, m i)
    (h : ∀ y, (1,y) ∈ profiles true t →
      (∑ i, m i * countAt (g i) y) ≤ (∑ i, m i) * countAt t y) : ¬Beats t gs := by
  rintro ⟨length,pos,beats⟩
  have upper : (∑ i, (m i:ℝ) * probability t (g i) length) ≤
      (∑ i, (m i:ℝ)) * probability t t length := by
    simp only [WickedForests.Proofs.probability_rows]
    exact blend t g m length pos h _ (fun _ hx => hx)
  apply (not_lt.mpr upper)
  rw [sum_mul]
  apply sum_lt_sum
  · intro i _
    exact mul_le_mul_of_nonneg_left (beats _ (present i)).le (Nat.cast_nonneg _)
  · obtain ⟨i,hi⟩ : ∃ i, 0 < m i := by
      by_contra! no
      simp [fun i => Nat.eq_zero_of_le_zero (no i)] at nonzero
    exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (beats _ (present i))
      (by exact_mod_cast hi)⟩

end WickedForests
