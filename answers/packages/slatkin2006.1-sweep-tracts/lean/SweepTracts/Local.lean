module

public import SweepTracts.Edges

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

private theorem joint_sum {B : Type*} (w : I → A → ℝ) (d : ℝ) (E : Finset B)
    (h : B → (I → A) → (I → A) → ℝ) :
    jointMean w d (fun x y => ∑ e ∈ E, h e x y) =
      ∑ e ∈ E, jointMean w d (h e) := by
  simp only [joint_expand, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem joint_scale (w : I → A → ℝ) (d : ℝ) (c : ℝ)
    (h : (I → A) → (I → A) → ℝ) :
    jointMean w d (fun x y => c * h x y) = c * jointMean w d h := by
  simp only [joint_expand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- `lem:rows` Covariance of bounded combinations of pair contrasts. -/
theorem increment_bound (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (d : ℝ) (E F : Finset (I × I)) (u v : I × I → ℝ)
    (hE : legal w E) (hF : legal w F)
    (hu : ∀ e ∈ E, |u e| ≤ 1) (hv : ∀ f ∈ F, |v f| ≤ 1) :
    jointMean w d (fun x y => signal E u x * signal F v y) ≤
      Real.exp (-d)^2 * uniformCell A * overlap E F := by
  have he (x y : I → A) : signal E u x * signal F v y =
      ∑ e ∈ E, ∑ f ∈ F, u e * v f * (pairContrast e.1 e.2 x * pairContrast f.1 f.2 y) := by
    unfold signal
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he, joint_sum, overlap, Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f hf => ?_
  have he' := hE e he
  have hf' := hF f hf
  rw [joint_scale, linked_pairs w hw _ _ _ _ _ he'.1 hf'.1 he'.2.1 he'.2.2 hf'.2.1 hf'.2.2]
  split
  · have hp : u e * v f ≤ 1 := by
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      simpa using mul_le_mul (hu e he) (hv f hf) (abs_nonneg _) zero_le_one
    have hq : 0 ≤ uniformCell A := by unfold uniformCell; positivity
    have hq' : uniformCell A ≤ 1 := by
      unfold uniformCell
      by_cases h : Fintype.card A = 0
      · simp [h]
      · have hN : (1:ℝ) ≤ Fintype.card A := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
        exact div_le_self zero_le_one hN
    have hq'' := sub_nonneg.mpr hq'
    have hl := mul_le_of_le_one_left (show 0 ≤ Real.exp (-d)^2 *
        (uniformCell A * (1-uniformCell A)) from by positivity) hp
    refine hl.trans ?_
    rw [← mul_assoc, mul_one]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ hq)
  · simp

/-- `lem:rows` Expected overlap of parent pairs. -/
theorem overlap_bound (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hw₀ : ∀ i a, 0 ≤ w i a) (d : ℝ) (hd : 0 ≤ d)
    (E F : Finset (I × I)) (hE : legal w E) (hF : legal w F) :
    jointMean w d (continued E F) ≤
      Real.exp (-d)^2 * overlap E F + E.card * F.card * (2 * uniformCell A) := by
  have he : (E.card:ℝ) * F.card * (2 * uniformCell A) =
      ∑ _ ∈ E, ∑ _ ∈ F, (2 * uniformCell A) := by simp [mul_assoc]
  unfold continued
  simp only [joint_sum, overlap, he, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun f hf => ?_
  rw [mul_ite, mul_one, mul_zero]
  exact edge_overlap w hw hw₀ d hd e.1 e.2 f.1 f.2 (hE e he).1 (hE e he).2.1
    (hE e he).2.2 (hF f hf).2.1 (hF f hf).2.2

end SweepTracts
