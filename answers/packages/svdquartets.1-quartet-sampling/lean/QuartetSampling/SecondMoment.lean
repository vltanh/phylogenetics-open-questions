import Mathlib

namespace QuartetSampling
open Finset

/-- Expectation on a finite sample space with specified (possibly unnormalised) weights. -/
def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

/-- A finite probability vector. -/
def ProbabilityWeights {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1

/-- Weighted second-moment lower bound for the event that a nonnegative variable is nonzero. -/
theorem nonzero_second_moment {Ω : Type*} [Fintype Ω]
    (w z : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (μ : ℝ)
    (hμ : 0 ≤ μ) (hmean : expect w z = μ)
    (hsecond : expect w (fun x => (z x)^2) ≤ μ^2 + μ) :
    μ / (1 + μ) ≤ expect w (fun x => if z x = 0 then 0 else 1) := by
  classical
  let r : ℝ := expect w (fun x => if z x = 0 then 0 else 1)
  have hr : 0 ≤ r := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg (hw x) (by dsimp only; split_ifs <;> norm_num)
  have hCS : μ^2 ≤ r * expect w (fun x => (z x)^2) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
      (r := fun x => w x * z x)
      (f := fun x => w x * (if z x = 0 then 0 else 1))
      (g := fun x => w x * (z x)^2)
      (by intro x _; exact mul_nonneg (hw x) (by split_ifs <;> norm_num))
      (by intro x _; exact mul_nonneg (hw x) (sq_nonneg _))
      (by intro x _; by_cases hz : z x = 0 <;> simp [hz] <;> nlinarith)
    simpa [expect,←hmean,r] using h
  have hbound : μ^2 ≤ r * (μ^2 + μ) :=
    hCS.trans (mul_le_mul_of_nonneg_left hsecond hr)
  by_cases hz : μ = 0
  · simpa [hz] using hr
  · have hp : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hz)
    apply (div_le_iff₀ (by linarith : 0 < 1+μ)).mpr
    nlinarith

/-- If each missing coordinate causes conditional error at least 2/3, this is the finite
coupon-collector risk lower bound. The hypotheses are verified for actual samples elsewhere. -/
theorem error_of_second_moment {Ω : Type*} [Fintype Ω]
    (w z err : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (μ : ℝ)
    (hμ : 0 ≤ μ) (hmean : expect w z = μ)
    (hsecond : expect w (fun x => (z x)^2) ≤ μ^2 + μ)
    (herr : ∀ x, (2:ℝ)/3 * (if z x = 0 then 0 else 1) ≤ err x) :
    (2:ℝ)/3 * μ/(1+μ) ≤ expect w err := by
  have h := nonzero_second_moment w z hw μ hμ hmean hsecond
  calc
    (2:ℝ)/3 * μ/(1+μ) = (2:ℝ)/3 * (μ/(1+μ)) := by ring
    _ ≤ (2:ℝ)/3 * expect w (fun x => if z x = 0 then 0 else 1) := by linarith
    _ = expect w (fun x => (2:ℝ)/3 * (if z x = 0 then 0 else 1)) := by
      simp only [expect,Finset.mul_sum]
      congr 1
      ext x
      ring
    _ ≤ expect w err := by
      apply Finset.sum_le_sum
      intro x _
      exact mul_le_mul_of_nonneg_left (herr x) (hw x)

/-- Rearranging the risk bound gives the necessary upper bound on the expected number
of unseen pendant triples. -/
theorem necessary_missing_budget {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ : δ < (2:ℝ)/3)
    (hrisk : (2:ℝ)/3 * μ/(1+μ) ≤ δ) : μ ≤ 3*δ/(2-3*δ) := by
  have hd : 0 < 2-3*δ := by linarith
  apply (le_div_iff₀ hd).mpr
  have h := (div_le_iff₀ (by linarith : 0 < 1+μ)).mp hrisk
  nlinarith

end QuartetSampling
