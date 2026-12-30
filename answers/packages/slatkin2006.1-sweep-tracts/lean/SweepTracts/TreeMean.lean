module

public import SweepTracts.Independent
public import SweepTracts.Change

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (σ : A → Bool) (last : I)

omit [Fintype I] [Fintype A] [DecidableEq I] in
theorem root_leaf (a b c : A ⊕ A) :
    rootSignal σ last [] a b c = tie σ last := by
  ext x
  cases he : σ (x last) <;> simp [rootSignal,dissent,rootMatch,tie,vote,he]

omit [Fintype I] [DecidableEq I] in
theorem branch_leaf (ρ : List (RootRows A I)) (a b c : A) (hab : a ≠ b) :
    branchSignal σ last ρ [] a b c = rootSignal σ last ρ (.inl a) (.inl b) (.inr c) := by
  ext x
  simp [branchSignal,dissent,branchMatch,hab,rootSignal]

omit [DecidableEq A] in
private theorem mean_scale' (a : ℝ) (f : (I → A) → ℝ) :
    mean (productLaw w) (fun x => a*f x) = a * mean (productLaw w) f := by
  simp [mean,Finset.mul_sum,mul_left_comm]

omit [DecidableEq A] in
private theorem mean_const_add (h : ∑ x, productLaw w x = 1) (a : ℝ) (f : (I → A) → ℝ)
    (hf : mean (productLaw w) f = 0) :
    mean (productLaw w) (fun x => a + f x) = a := by
  simpa [mean,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h] using
    congrArg (a + ·) hf

include hw in
/-- `lem:changes` Centering the discordance score at the root. -/
theorem root_mean (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last S ρ) (a b c : A ⊕ A) (hd : distinct a b c) :
    mean (productLaw w) (rootSignal σ last ρ a b c) = 0 := by
  classical
  induction ρ generalizing S a b c with
  | nil =>
    rw [root_leaf]
    exact tie_mean w hw σ last h.2
  | cons j ρ ih =>
    obtain ⟨j,k⟩ := j
    rw [rootValid] at h
    obtain ⟨hj,hk,hv,_,ht⟩ := h
    have hrest (x) : mean (productLaw w) (rootRestart σ last ρ (j a) (j b) (j c) x) = 0 := by
      unfold rootRestart
      by_cases hd' : distinct (x (j a)) (x (j b)) (x (j c))
      · simp only [hd', ↓reduceIte]
        exact ih _ ht _ _ _ (distinct_map _ Sum.inl_injective _ _ _ hd')
      · simp [hd',mean]
    rw [mean_splice w hw (insert k (rowSet j))]
    simp_rw [root_decomp w σ last j k ρ S ht,
      mean_const_add w (product_mass w hw) _ _ (hrest _)]
    have hd' := distinct_map j hj.1 _ _ _ hd
    exact change_mean w hw σ k hv _ hk _ _ _ hd' (own_row j a) (own_row j b) (own_row j c)
      (triangle_legal w _ _ _ hd' (hj.2 _) (hj.2 _) (hj.2 _))

include hw in
theorem root_conditional_mean (j : A ⊕ A → I) (k : I) (ρ : List (RootRows A I)) (S : Finset I)
    (h : rootValid w σ last (S ∪ insert k (rowSet j)) ρ) (a b c : A ⊕ A) (x : I → A) :
    mean (productLaw w) (fun u => rootSignal σ last ((j,k)::ρ) a b c
      (splice (insert k (rowSet j)) x u)) = change σ (j a) (j b) (j c) k x := by
  classical
  simp_rw [root_decomp w σ last j k ρ S h]
  apply mean_const_add w (product_mass w hw)
  unfold rootRestart
  by_cases h' : distinct (x (j a)) (x (j b)) (x (j c))
  · simp only [h',↓reduceIte]
    exact root_mean w hw σ last ρ _ h _ _ _ (distinct_map _ Sum.inl_injective _ _ _ h')
  · simp [h',mean]

include hw in
/-- `lem:changes` Centering along the sister population branch. -/
theorem branch_mean (ρ : List (RootRows A I)) (s : List (A → I)) (S : Finset I)
    (h : branchValid w σ last ρ S s) (a b c : A) (hab : a ≠ b) :
    mean (productLaw w) (branchSignal σ last ρ s a b c) = 0 := by
  induction s generalizing S a b with
  | nil =>
    rw [branch_leaf σ last ρ a b c hab]
    exact root_mean w hw σ last ρ S h _ _ _ (by simp [distinct,hab])
  | cons j s ih =>
    rw [branchValid] at h
    obtain ⟨hj,_,ht⟩ := h
    have hrest (x) : mean (productLaw w) (branchRestart σ last ρ s (j a) (j b) c x) = 0 := by
      unfold branchRestart
      by_cases he : x (j a) = x (j b)
      · simp [he,mean]
      · simp only [he,↓reduceIte]
        exact ih _ ht _ _ he
    rw [mean_splice w hw (rowSet j)]
    simp_rw [branch_decomp w σ last ρ j s S (branch_free w σ last ρ s _ ht) a b c hab,
      mean_const_add w (product_mass w hw) _ _ (hrest _)]
    rw [mean_scale',contrast_mean w hw _ _ (hj.1.ne hab) (hj.2 _),mul_zero]

include hw in
theorem branch_conditional_mean (ρ : List (RootRows A I)) (j : A → I) (s : List (A → I))
    (S : Finset I) (h : branchValid w σ last ρ (S ∪ rowSet j) s)
    (a b c : A) (hab : a ≠ b) (x : I → A) :
    mean (productLaw w) (fun u => branchSignal σ last ρ (j::s) a b c
      (splice (rowSet j) x u)) =
      (-(2/3)*(1-uniformCell A)^s.length) * pairContrast (j a) (j b) x := by
  simp_rw [branch_decomp w σ last ρ j s S (branch_free w σ last ρ s _ h) a b c hab]
  apply mean_const_add w (product_mass w hw)
  unfold branchRestart
  by_cases he : x (j a) = x (j b)
  · simp [he,mean]
  · simp only [he,↓reduceIte]
    exact branch_mean w hw σ last ρ s _ h _ _ c he

end SweepTracts
