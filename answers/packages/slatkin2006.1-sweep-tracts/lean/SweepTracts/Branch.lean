module

public import SweepTracts.Root

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
variable (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)

omit [Fintype I] [Fintype A] [Nontrivial A] [DecidableEq A] in
theorem branch_initial_overlap (s : List (A → I)) (a b a' b' : A) :
    overlap (branchEdges s a b) (branchEdges s a' b') ≤ 1 := by
  cases s with
  | nil => norm_num [branchEdges,overlap]
  | cons j s => exact single_overlap (j a) (j b) (j a') (j b')

omit [Fintype I] [Nontrivial A] in
private theorem branch_next_overlap (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchValid w σ last ρ S s) (i j i' j' : I) (x y : I → A) :
    overlap (branchEdges s (x i) (x j)) (branchEdges s (y i') (y j')) ≤
    continued {(i,j)} {(i',j')} x y := by
  cases s with
  | nil => simpa [branchEdges,overlap] using continued_nonneg {(i,j)} {(i',j')} x y
  | cons u s =>
    rw [branchValid] at h
    simpa [branchEdges] using overlap_children {(i,j)} {(i',j')} x y u h.1.1

include hd in
private theorem branch_restart_bound (ρ : List (RootRows A I)) (s : List (A → I))
    (S : Finset I) (h : branchValid w σ last ρ S s) (c c' : A)
    (ih : ∀ a b a' b', a ≠ b → a' ≠ b' →
      both w d (branchSignal σ last ρ s a b c) (branchSignal σ last ρ s a' b' c') ≤
        branchBound (uniformCell A) (Real.exp (-d)) ρ.length
          (overlap (branchEdges s a b) (branchEdges s a' b')))
    (i j i' j' : I) (x y : I → A) :
    both w d (branchRestart σ last ρ s i j c x) (branchRestart σ last ρ s i' j' c' y) ≤
      budget (uniformCell A) (Real.exp (-d)) * continued {(i,j)} {(i',j')} x y +
      branchBound (uniformCell A) (Real.exp (-d)) ρ.length 0 * (1 - together i j x) := by
  obtain ⟨hq,hq'⟩ := cell_range A
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hb := budget_nonneg _ _ hq.le ht ht'
  have h₀ := add_nonneg (mul_nonneg hb (continued_nonneg {(i,j)} {(i',j')} x y))
    (mul_nonneg (branch_nonneg _ _ hq.le hq'.le ht ht' ρ.length)
      (show 0 ≤ 1-together i j x by unfold together; split <;> norm_num))
  unfold branchRestart
  by_cases he : x i = x j
  · simp only [he,↓reduceIte,both_zero_left]
    exact h₀
  by_cases he' : y i' = y j'
  · simp only [he',↓reduceIte,both_zero_right]
    exact h₀
  simp only [he,he',↓reduceIte,together,sub_zero,mul_one]
  refine le_trans (ih _ _ _ _ he he') ?_
  have hv := branch_next_overlap w σ last ρ s S h i j i' j' x y
  unfold branchBound
  linarith only [mul_le_mul_of_nonneg_left hv hb]

include hw in
omit [Nontrivial A] in
private theorem pair_change_bound (i j i' j' : I) (u : ℝ) (hu : |u| ≤ 1)
    (h : legal w {(i,j)}) (h' : legal w {(i',j')}) :
    both w d (fun x => u * pairContrast i j x) (fun x => u * pairContrast i' j' x) ≤
    Real.exp (-d)^2 * uniformCell A * overlap {(i,j)} {(i',j')} := by
  have h₀ := increment_bound w hw d _ _ (fun _ => u) (fun _ => u)
    h h' (fun _ _ => hu) (fun _ _ => hu)
  simpa [signal,both] using h₀

include hw hn hd in
/-- `thm:covariance` Covariance bound for distinct entering sisters. -/
theorem branch_covariance (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchValid w σ last ρ S s) (a b c a' b' c' : A) (hab : a ≠ b) (hab' : a' ≠ b') :
    both w d (branchSignal σ last ρ s a b c) (branchSignal σ last ρ s a' b' c') ≤
      branchBound (uniformCell A) (Real.exp (-d)) ρ.length
        (overlap (branchEdges s a b) (branchEdges s a' b')) := by
  obtain ⟨hq,hq'⟩ := cell_range A
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hb := budget_nonneg _ _ hq.le ht ht'
  induction s generalizing S a b a' b' with
  | nil =>
    rw [branch_leaf σ last ρ a b c hab,branch_leaf σ last ρ a' b' c' hab']
    have h₁ : distinct (Sum.inl a) (Sum.inl b) (Sum.inr c) := by simp [distinct,hab]
    have h₂ : distinct (Sum.inl a') (Sum.inl b') (Sum.inr c') := by simp [distinct,hab']
    have ho := root_initial_overlap w σ last ρ S h _ _ _ _ _ _ h₁ h₂
    refine le_trans (root_covariance w hw hn σ last d hd ρ S h _ _ _ _ _ _ h₁ h₂) ?_
    simp only [branchBound,branchEdges,overlap,Finset.sum_empty,rootBound]
    unfold overlap at ho
    linarith only [hb,mul_le_mul_of_nonneg_left ho hb]
  | cons j s ih =>
    rw [branchValid] at h
    obtain ⟨hj,_,htail⟩ := h
    have h₁ : legal w {(j a,j b)} := by
      simp only [legal, Finset.mem_singleton, forall_eq]
      exact ⟨hj.1.ne hab,hj.2 _,hj.2 _⟩
    have h₂ : legal w {(j a',j b')} := by
      simp only [legal, Finset.mem_singleton, forall_eq]
      exact ⟨hj.1.ne hab',hj.2 _,hj.2 _⟩
    have hu : |-(2/3)*(1-uniformCell A)^s.length| ≤ 1 := by
      rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2/3),
        abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hq'.le) _)]
      exact le_trans (mul_le_of_le_one_right (by norm_num)
        (pow_le_one₀ (sub_nonneg.mpr hq'.le) (by linarith))) (by norm_num)
    rw [both_decompose w d hw hn hd.le (rowSet j) _ _ _ _
      (branch_conditional_mean w hw σ last ρ j s S htail a b c hab)
      (branch_conditional_mean w hw σ last ρ j s S htail a' b' c' hab')]
    have hf := branch_free w σ last ρ s _ htail
    simp_rw [branch_decomp w σ last ρ j s S hf a b c hab,
      branch_decomp w σ last ρ j s S hf a' b' c' hab', add_sub_cancel_left]
    have hleft := pair_change_bound w hw d _ _ _ _ _ hu h₁ h₂
    have hright := stage_estimate w hw hn d hd.le _ _ h₁ h₂ _ _ (hj.1.ne hab) (hj.2 _) _ _ hb _
      (branch_restart_bound w σ last d hd ρ s _ htail c c' (ih _ htail)
        (j a) (j b) (j a') (j b'))
    simp only [Finset.card_singleton,Nat.cast_one] at hright
    exact le_trans (add_le_add hleft hright) (branch_step _ _ _ hq.le hq'.le ht ht' _)

end SweepTracts
