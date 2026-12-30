module

public import SweepTracts.Splice

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
variable (w : I → A → ℝ) (hw : ∀ i, ∑ a, w i a = 1)

omit [DecidableEq A] in
theorem mean_shift (f : (I → A) → ℝ) (c : ℝ) (h : ∀ i, ∑ a, w i a = 1) :
    mean (productLaw w) (fun x => f x - c) = mean (productLaw w) f - c := by
  simp [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, product_mass w h]

include hw in
theorem tie_mean (σ : A → Bool) (i : I) (hi : fairVote w σ i) :
    mean (productLaw w) (tie σ i) = 0 := by
  unfold tie
  rw [mean_shift w _ _ hw, marginal w hw i (vote σ), hi, sub_self]

include hw in
theorem tie_covariance (d : ℝ) (σ : A → Bool) (i : I) (hi : fairVote w σ i) :
    both w d (tie σ i) (tie σ i) = Real.exp (-d) * (2/9) := by
  have h (x) : future w (tie σ i) d x = Real.exp (-d) * tie σ i x := by
    let v := retained w d x
    have hu := retained_total w hw d x
    change mean (productLaw v) (fun y => vote σ (y i) - 2/3) = _
    rw [mean_shift v _ _ hu, marginal v hu i (vote σ)]
    simp only [v, retained, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
      show (∑ a, w i a * vote σ a) = 2/3 from hi, tie]
    simp [ite_mul]
    ring
  have hm : mean (productLaw w) (fun x => tie σ i x * tie σ i x) = 2/9 := by
    unfold tie
    rw [marginal w hw i (fun a => (vote σ a - 2/3) * (vote σ a - 2/3))]
    have he (a) : w i a * ((vote σ a - 2/3)*(vote σ a - 2/3)) =
        4/9 * w i a - 1/3 * (w i a * vote σ a) := by
      unfold vote
      split <;> ring
    unfold fairVote at hi
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hi]
    norm_num
  have he (x) : future w (fun y => tie σ i x * tie σ i y) d x =
      tie σ i x * future w (tie σ i) d x := by
    simp [future, Finset.mul_sum, mul_left_comm]
  unfold both jointMean
  simp_rw [he, h]
  rw [← hm]
  unfold mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

include hw in
theorem contrast_mean (i j : I) (hij : i ≠ j) (hi : ∀ a, w i a = uniformCell A) :
    mean (productLaw w) (pairContrast i j) = 0 := by
  unfold pairContrast
  rw [mean_shift w _ _ hw, pair_mean w hw i j hij hi, sub_self]

include hw in
theorem signal_mean (E : Finset (I × I)) (u : I × I → ℝ) (h : legal w E) :
    mean (productLaw w) (signal E u) = 0 := by
  simp only [mean, signal, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e he => ?_
  have hz := contrast_mean w hw _ _ (h e he).1 (h e he).2.1
  rw [← mul_zero (u e), ← hz]
  simp [mean, Finset.mul_sum, mul_left_comm]

end SweepTracts
