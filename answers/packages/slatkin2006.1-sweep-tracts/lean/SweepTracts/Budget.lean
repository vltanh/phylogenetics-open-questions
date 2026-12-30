module

public import SweepTracts.TreeMean

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

theorem cell_range (A : Type*) [Fintype A] [Nontrivial A] :
    0 < uniformCell A ∧ uniformCell A < 1 := by
  have h : (1:ℝ) < Fintype.card A := by exact_mod_cast Fintype.one_lt_card
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_iff₀ (by linarith)).mpr (by linarith)⟩

theorem budget_nonneg (q t : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t) (ht' : t < 1) :
    0 ≤ budget q t := by
  exact div_nonneg (mul_nonneg (sq_nonneg _) hq) (by nlinarith)

theorem root_nonneg (q t : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ rootBound q t n z := by
  have := budget_nonneg q t hq ht ht'
  have : 0 ≤ 1-q := by linarith
  unfold rootBound
  positivity

theorem branch_nonneg (q t : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    0 ≤ branchBound q t n 0 := by
  unfold branchBound
  have := budget_nonneg q t hq ht ht'
  have := root_nonneg q t hq hq' ht ht' n 3 (by norm_num)
  positivity

private theorem balance (q t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :
    budget q t * (1-t^2) = t^2*q := by
  exact div_mul_cancel₀ _ (show 1-t^2 ≠ 0 by nlinarith)

theorem root_step (q t z : ℝ) (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    t^2*q*z + t*q^2 + (budget q t * (t^2*z + 3*3*(2*q)) + rootBound q t n 0 * (1-q)) =
      rootBound q t (n+1) z := by
  unfold rootBound
  rw [pow_succ (1-q) n]
  linarith only [congrArg (· * z) (balance q t ht ht')]

theorem branch_step (q t z : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (n : ℕ) :
    t^2*q*z + (budget q t * (t^2*z + 1*1*(2*q)) + branchBound q t n 0 * (1-q)) ≤
      branchBound q t n z := by
  unfold branchBound
  linarith only [congrArg (· * z) (balance q t ht ht'), mul_nonneg hq
    (root_nonneg q t hq hq' ht ht' n 3 (by norm_num))]

theorem stage_estimate (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hn : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (E F : Finset (I × I)) (he : legal w E) (hf : legal w F)
    (i j : I) (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A)
    (b m : ℝ) (hb : 0 ≤ b) (g : (I → A) → (I → A) → ℝ)
    (hg : ∀ x y, g x y ≤ b * continued E F x y + m * (1 - together i j x)) :
    jointMean w d g ≤
      b * (Real.exp (-d)^2 * overlap E F + E.card * F.card * (2*uniformCell A)) +
      m * (1-uniformCell A) := by
  have hp : mean (productLaw w) (fun x => 1 - together i j x) = 1-uniformCell A := by
    have hh := pair_mean w hw i j hij hi
    simp only [mean] at hh ⊢
    rw [← hh]
    simp [mul_sub, Finset.sum_sub_distrib, product_mass w hw]
  refine le_trans (joint_mono w d hn hd g _ hg) ?_
  rw [joint_add, joint_scale, joint_scale, joint_first w d hw, hp]
  exact add_le_add (mul_le_mul_of_nonneg_left (overlap_bound w hw hn d hd _ _ he hf) hb) le_rfl

end SweepTracts
