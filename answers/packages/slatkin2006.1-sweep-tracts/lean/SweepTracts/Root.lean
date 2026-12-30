module

public import SweepTracts.Budget

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A] [Nontrivial A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)
variable (σ : A → Bool) (last : I) (d : ℝ) (hd : 0 < d)

omit [Fintype I] [Nontrivial A] [DecidableEq A] in
theorem root_initial_overlap (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c a' b' c' : A ⊕ A)
    (habc : distinct a b c) (habc' : distinct a' b' c') :
    overlap (rootEdges ρ a b c) (rootEdges ρ a' b' c') ≤ 3 := by
  cases ρ with
  | nil => norm_num [rootEdges,overlap]
  | cons j ρ =>
    obtain ⟨j,k⟩ := j
    rw [rootValid] at h
    have h₁ := distinct_map j h.1.1 _ _ _ habc
    have h₂ := distinct_map j h.1.1 _ _ _ habc'
    exact (triangle_overlap _ _ _ _ h₂).trans (by rw [rootEdges,triangle_card _ _ _ h₁]; norm_num)

omit [Fintype I] [Nontrivial A] in
private theorem root_next_overlap (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (i j k i' j' k' : I) (x y : I → A) :
    overlap (rootEdges ρ (.inl (x i)) (.inl (x j)) (.inl (x k)))
      (rootEdges ρ (.inl (y i')) (.inl (y j')) (.inl (y k'))) ≤
    continued (triangle i j k) (triangle i' j' k') x y := by
  cases ρ with
  | nil => simpa [rootEdges,overlap] using continued_nonneg (triangle i j k) (triangle i' j' k') x y
  | cons u ρ =>
    obtain ⟨u,l⟩ := u
    rw [rootValid] at h
    exact triangle_children _ _ _ _ _ _ x y (u ∘ Sum.inl) (h.1.1.comp Sum.inl_injective)

include hd in
private theorem root_restart_bound (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ)
    (ih : ∀ a b c a' b' c', distinct a b c → distinct a' b' c' →
      both w d (rootSignal σ last ρ a b c) (rootSignal σ last ρ a' b' c') ≤
        rootBound (uniformCell A) (Real.exp (-d)) ρ.length
          (overlap (rootEdges ρ a b c) (rootEdges ρ a' b' c')))
    (i j k i' j' k' : I) (x y : I → A) :
    both w d (rootRestart σ last ρ i j k x) (rootRestart σ last ρ i' j' k' y) ≤
      budget (uniformCell A) (Real.exp (-d)) * continued (triangle i j k) (triangle i' j' k') x y +
      rootBound (uniformCell A) (Real.exp (-d)) ρ.length 0 * (1 - together i j x) := by
  classical
  obtain ⟨hq,hq'⟩ := cell_range A
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hb := budget_nonneg _ _ hq.le ht ht'
  have h₀ := add_nonneg (mul_nonneg hb (continued_nonneg (triangle i j k) (triangle i' j' k') x y))
    (mul_nonneg (root_nonneg _ _ hq.le hq'.le ht ht' ρ.length 0 le_rfl)
      (show 0 ≤ 1-together i j x by unfold together; split <;> norm_num))
  unfold rootRestart
  by_cases he : distinct (x i) (x j) (x k)
  · by_cases he' : distinct (y i') (y j') (y k')
    · simp only [he,he',↓reduceIte,together,he.1,sub_zero,mul_one]
      refine le_trans (ih _ _ _ _ _ _ (distinct_map _ Sum.inl_injective _ _ _ he)
        (distinct_map _ Sum.inl_injective _ _ _ he')) ?_
      have hv := root_next_overlap w σ last ρ S h i j k i' j' k' x y
      unfold rootBound
      linarith only [mul_le_mul_of_nonneg_left hv hb]
    · simp only [he',↓reduceIte,both_zero_right]
      exact h₀
  · simp only [he,↓reduceIte,both_zero_left]
    exact h₀

include hw hn hd in
/-- `thm:covariance` Covariance bound through the common ancestor. -/
theorem root_covariance (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c a' b' c' : A ⊕ A)
    (habc : distinct a b c) (habc' : distinct a' b' c') :
    both w d (rootSignal σ last ρ a b c) (rootSignal σ last ρ a' b' c') ≤
      rootBound (uniformCell A) (Real.exp (-d)) ρ.length
        (overlap (rootEdges ρ a b c) (rootEdges ρ a' b' c')) := by
  obtain ⟨hq,hq'⟩ := cell_range A
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hb := budget_nonneg _ _ hq.le ht ht'
  induction ρ generalizing S a b c a' b' c' with
  | nil =>
    rw [root_leaf,root_leaf,tie_covariance w hw d σ last h.2]
    simp only [rootBound,List.length_nil,pow_zero,mul_one]
    have hz := overlap_nonneg (rootEdges [] a b c : Finset (I × I))
      (rootEdges [] a' b' c')
    linarith only [ht,mul_nonneg ht hq.le,mul_nonneg hb (add_nonneg hz (by norm_num : (0:ℝ) ≤ 18))]
  | cons u ρ ih =>
    obtain ⟨j,k⟩ := u
    rw [rootValid] at h
    obtain ⟨hj,hk,hv,_,htail⟩ := h
    have h₁ := distinct_map j hj.1 _ _ _ habc
    have h₂ := distinct_map j hj.1 _ _ _ habc'
    have h₃ := triangle_legal w _ _ _ h₁ (hj.2 _) (hj.2 _) (hj.2 _)
    have h₄ := triangle_legal w _ _ _ h₂ (hj.2 _) (hj.2 _) (hj.2 _)
    rw [both_decompose w d hw hn hd.le (insert k (rowSet j)) _ _ _ _
      (root_conditional_mean w hw σ last j k ρ S htail a b c)
      (root_conditional_mean w hw σ last j k ρ S htail a' b' c')]
    simp_rw [root_decomp w σ last j k ρ S htail, add_sub_cancel_left]
    have hleft := change_bound w hw σ k hv _ hk d hn hd.le _ _ _ _ _ _ h₁ h₂
      (own_row j a) (own_row j b) (own_row j c) (own_row j a') (own_row j b') (own_row j c')
      (row_uniform w j hj)
    have hright := stage_estimate w hw hn d hd.le _ _ h₃ h₄ _ _ h₁.1 (hj.2 _) _ _ hb _
      (root_restart_bound w σ last d hd ρ _ htail (ih _ htail)
        (j a) (j b) (j c) (j a') (j b') (j c'))
    rw [triangle_card _ _ _ h₁,triangle_card _ _ _ h₂,Nat.cast_ofNat] at hright
    exact le_trans (add_le_add hleft hright) (root_step _ _ _ ht ht' _).le

end SweepTracts
