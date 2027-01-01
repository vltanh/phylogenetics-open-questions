module

public import CriticalCensus.Average

@[expose] public noncomputable section

namespace CriticalCensus

open MeasureTheory

namespace FinLaw

variable {α : Type} (P : FinLaw α)

theorem avg_const (x : ℝ) : P.avg (fun _ => x) = x := by
  rw [avg, ← Finset.sum_mul, P.mass, one_mul]

theorem avg_add (f g : α → ℝ) : P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp only [avg, mul_add, Finset.sum_add_distrib]

theorem avg_sub (f g : α → ℝ) : P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [avg, mul_sub, Finset.sum_sub_distrib]

theorem avg_mul (a : ℝ) (f : α → ℝ) : P.avg (fun x => a * f x) = a * P.avg f := by
  simp only [avg, Finset.mul_sum, mul_left_comm a]

theorem avg_mono {f g : α → ℝ} (h : ∀ x ∈ P.support, f x ≤ g x) : P.avg f ≤ P.avg g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (P.pos x hx).le

theorem avg_congr {f g : α → ℝ} (h : ∀ x ∈ P.support, f x = g x) : P.avg f = P.avg g :=
  Finset.sum_congr rfl fun x hx => congrArg _ (h x hx)

theorem cavg_const (z : ℂ) : P.cavg (fun _ => z) = z := by
  rw [cavg, ← Finset.sum_mul, ← Complex.ofReal_sum, P.mass, Complex.ofReal_one, one_mul]

theorem cavg_add (f g : α → ℂ) : P.cavg (fun x => f x + g x) = P.cavg f + P.cavg g := by
  simp only [cavg, mul_add, Finset.sum_add_distrib]

theorem cavg_sub (f g : α → ℂ) : P.cavg (fun x => f x - g x) = P.cavg f - P.cavg g := by
  simp only [cavg, mul_sub, Finset.sum_sub_distrib]

theorem cavg_mul (a : ℂ) (f : α → ℂ) : P.cavg (fun x => a * f x) = a * P.cavg f := by
  simp only [cavg, Finset.mul_sum, mul_left_comm a]

theorem norm_cavg (f : α → ℂ) : ‖P.cavg f‖ ≤ P.avg (fun x => ‖f x‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.pos x hx).le]

end FinLaw

end CriticalCensus
