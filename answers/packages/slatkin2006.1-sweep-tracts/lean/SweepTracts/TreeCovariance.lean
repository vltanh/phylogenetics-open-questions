module

public import SweepTracts.Branch

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1) (hn : ∀ i a, 0 ≤ w i a)

include hn in
theorem joint_support (d : ℝ) (hd : 0 ≤ d)
    (f g : (I → A) → (I → A) → ℝ)
    (h : ∀ x y, productLaw w x ≠ 0 → productLaw w y ≠ 0 → f x y ≤ g x y) :
    jointMean w d f ≤ jointMean w d g := by
  have hr := reset_reversible w hn d hd
  rw [joint_expand,joint_expand]
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases hx : productLaw w x = 0
  · simp [hx]
  by_cases hy : productLaw w y = 0
  · rw [hr.2.2]
    simp [hy]
  exact mul_le_mul_of_nonneg_left (h _ _ hx hy) (mul_nonneg (hr.1 x) (hr.2.1 x y))

theorem both_dissent (d : ℝ) (C : (I → A) → Bool) (m : ℝ) :
    neutralCov (productLaw w) C (1-m) (future w (centered C (1-m))) d =
    both w d (dissent C m) (dissent C m) := by
  have he (x) : centered C (1-m) x = -dissent C m x := by
    unfold centered dissent
    split <;> ring
  simp only [both,joint_expand,neutralCov,future,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem shortfall_bound (q t c : ℝ) (n : ℕ)
    (hq : 0 ≤ q) (ht : 0 ≤ t) (ht' : t < 1) (hn : (1-q)^n ≤ q)
    (h : c ≤ branchBound q t n 1) :
    c * (1-t) ≤ 12*q*t := by
  have hp : 0 < 1-t := by linarith
  have hb := mul_le_mul_of_nonneg_right h hp.le
  have he : budget q t * (1-t^2) = t^2*q :=
    div_mul_cancel₀ _ (by nlinarith)
  unfold branchBound rootBound at hb
  apply le_of_mul_le_mul_left _ (show 0 < 1+t by linarith)
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+t by linarith),
    mul_le_mul_of_nonneg_left hn (show 0 ≤ t*(1-t^2) from mul_nonneg ht (by nlinarith)),
    he, mul_nonneg (mul_nonneg hq ht) (mul_nonneg hp.le (show 0 ≤ 10-2*t by linarith))]

variable (σ : A → Bool) (last : I) (ρ : List (RootRows A I)) (s : List (A → I))
variable (S : Finset I) (pick : (I → A) → A × A × A)
variable (h : branchValid w σ last ρ S s) (hp : terminal w S pick)

include hp in
theorem tree_splice (hf : branchFree w σ last ρ S s) (x u : I → A) :
    treeMatch σ last ρ s pick (splice S x u) =
    branchMatch σ last ρ s (pick x).1 (pick x).2.1 (pick x).2.2 u := by
  have he := hp.1 (splice S x u) x (by intro i hi; simp [splice,hi])
  unfold treeMatch
  rw [he]
  exact branch_independent w σ last ρ s S hf _ _ _ _ _ (fun i hi => by simp [splice,hi])

include hw h hp in
/-- `lem:changes` Neutral concordance for arbitrary terminal ancestry. -/
theorem neutral_match :
    mean (productLaw w) (score (treeMatch σ last ρ s pick)) = neutralAgreement A s.length := by
  let C := treeMatch σ last ρ s pick
  let m := (2/3)*(1-uniformCell A)^s.length
  have h₀ : mean (productLaw w) (dissent C m) = 0 := by
    rw [mean_splice w hw S]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : productLaw w x = 0
    · exact mul_eq_zero_of_left hx _
    have he (u) := tree_splice w σ last ρ s S pick hp (branch_free w σ last ρ s S h) x u
    simp only [dissent,C,he]
    exact mul_eq_zero_of_right _ (branch_mean w hw σ last ρ s S h _ _ (pick x).2.2 (hp.2 x hx))
  have he : score C = fun x => (1-m) - dissent C m x := by
    ext x
    unfold score dissent
    split <;> ring
  change mean (productLaw w) (score C) = 1-m
  rw [he]
  unfold mean at h₀ ⊢
  simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, product_mass w hw, h₀]

include hw hn h hp in
/-- `thm:covariance` Two-marker covariance including terminal variation. -/
theorem neutral_tree_covariance [Nontrivial A] (d : ℝ) (hd : 0 < d)
    (hJ : (1-uniformCell A)^ρ.length ≤ uniformCell A) :
    let C := treeMatch σ last ρ s pick
    let p := neutralAgreement A s.length
    neutralCov (productLaw w) C p (future w (centered C p)) d * (1-Real.exp (-d)) ≤
      12 * uniformCell A * Real.exp (-d) := by
  dsimp only [neutralAgreement]
  obtain ⟨hq,hq'⟩ := cell_range A
  have ht := (Real.exp_pos (-d)).le
  have ht' := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  have hb := budget_nonneg _ _ hq.le ht ht'
  rw [both_dissent]
  apply shortfall_bound _ _ _ ρ.length hq.le ht ht' hJ
  unfold both
  rw [joint_splice w d hw S]
  refine le_trans ?_ (joint_const w d hw _).le
  refine joint_support w hn d hd.le _ _ fun x y hx hy => ?_
  simp only [dissent, tree_splice w σ last ρ s S pick hp (branch_free w σ last ρ s S h)]
  refine le_trans (branch_covariance w hw hn σ last d hd ρ s S h _ _ (pick x).2.2
    _ _ (pick y).2.2 (hp.2 x hx) (hp.2 y hy)) ?_
  unfold branchBound
  linarith only [mul_le_mul_of_nonneg_left
    (branch_initial_overlap s (pick x).1 (pick x).2.1 (pick y).1 (pick y).2.1) hb]

end SweepTracts
