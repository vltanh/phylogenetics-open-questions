module

public import SplitTest.Likelihood

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {A I : Type} [Fintype A] [Fintype I] {p f g : A → ℝ} {α : ℝ}

theorem centered_test (h : Law p) (unit : admissible f) (level : avg p f ≤ α)
    (small : α ≤ 1/2) :
    avg p (fun x => (f x - α)^2) ≤ α * (1-α) := by
  have b (x : A) : (f x - α)^2 ≤ (1-2*α) * f x - (-(α^2)) := by
    have z := unit x
    nlinarith [z.1,z.2]
  refine (h.mono b).trans ?_
  rw [avg_sub,avg_mul,h.const]
  nlinarith [mul_le_mul_of_nonneg_left level (show 0 ≤ 1-2*α by linarith)]

theorem covariance (h : Law p) (unit : admissible f) (level : avg p f ≤ α)
    (small : α ≤ 1/2) (zero : avg p g = 0) :
    (avg p (fun x => f x * g x))^2 ≤ α*(1-α)*avg p (fun x => (g x)^2) := by
  have c := h.cauchy (fun x => f x - α) g
  simp only [sub_mul] at c
  rw [avg_sub,avg_mul,zero,mul_zero,sub_zero] at c
  exact c.trans (mul_le_mul_of_nonneg_right (centered_test h unit level small)
    (h.nonneg (fun x => sq_nonneg _)))

theorem sum_variance [DecidableEq I] (p : A → ℝ) (f : I → A → ℝ)
    (v : ℝ) (cov : ∀ i j, avg p (fun x => f i x * f j x) = if i = j then v else 0) :
    avg p (fun x => (∑ i, f i x)^2) = Fintype.card I * v := by
  simp only [sq,sum_mul]
  simp only [mul_sum]
  rw [avg_sum p (fun i x => ∑ j, f i x * f j x)]
  simp_rw [fun i => avg_sum p (fun j x => f i x * f j x),cov]
  simp [nsmul_eq_mul]

variable {t u : ℝ} {m n : ℕ}

theorem ratio_zero (h : Sparse t u) (j : Fin m) :
    avg (iid n (star m)) (fun x => ratio t u j x - 1) = 0 := by
  rw [avg_sub,sample_ratio h,((star_law m).sample n).const,sub_self]

theorem ratio_cov (h : Sparse t u) (i j : Fin m) :
    avg (iid n (star m)) (fun x => (ratio t u i x - 1) * (ratio t u j x - 1)) =
      if i = j then (1 + chi t u)^n - 1 else 0 := by
  simp only [sub_mul,one_mul,mul_sub,mul_one]
  rw [avg_sub,avg_sub,ratio_zero h,sample_ratio h,sub_zero]
  split
  · rename_i eq
    subst j
    simp_rw [← sq]
    rw [ratio_square]
  · rename_i ne
    rw [disjoint_ratios h (Ne.symm ne),sub_self]

theorem inverse_avg (h : Sparse t u) (j : Fin m) (f : (Fin n → Pattern m) → ℝ) :
    avg (iid n (change t u j)) (fun x => f x * (ratio t u j x)⁻¹) = avg (iid n (star m)) f := by
  rw [← shifted_avg]
  congr 1
  funext x
  rw [mul_assoc,inv_mul_cancel₀ (ratio_pos h _ _).ne',mul_one]

theorem inverse_mean (h : Sparse t u) (j : Fin m) :
    avg (iid n (change t u j)) (fun x => (ratio t u j x)⁻¹) = 1 := by
  simpa [((star_law m).sample n).const] using
    inverse_avg h j (fun _ : Fin n → Pattern m => 1)

theorem inverse_variance (h : Sparse t u) (j : Fin m) :
    avg (iid n (change t u j)) (fun x => ((ratio t u j x)⁻¹ - 1)^2) ≤
      (1 + 2 * chi t u)^n - 1 := by
  simp only [sub_sq,mul_one,one_pow]
  have val (x : Fin n → Pattern m) :
      (ratio t u j x)⁻¹ ^ 2 - 2 * (ratio t u j x)⁻¹ + 1 =
      (ratio t u j x)⁻¹ ^ 2 - (2 * (ratio t u j x)⁻¹ - 1) := by ring
  simp_rw [val]
  rw [avg_sub,avg_sub,avg_mul,inverse_mean h,((change_law h j).sample n).const]
  linarith [reverse_square (n:=n) h j]

end SplitTest
