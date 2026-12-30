module

public import SplitTest.BlockDefs
public import SplitTest.Law

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {t u : ℝ}

theorem base_pos (w : Word) : 0 < base w := by
  have h (b : Bool) : 0 < errorBit b := by cases b <;> norm_num [errorBit]
  exact mul_pos (mul_pos (mul_pos (h _) (h _)) (h _)) (h _)

theorem base_law : Law base := by
  refine ⟨(fun x => (base_pos x).le), ?_⟩
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,base,errorBit]

theorem altered_half (h : Sparse t u) (w : Word) : base w / 2 ≤ altered t u w := by
  obtain ⟨ht,bt,hu,bu⟩ := h
  have p := base_pos w
  have t' : 0 ≤ t-u := by nlinarith
  unfold altered
  nlinarith [mul_nonneg t' (add_nonneg (base_pos (flipBD w)).le (base_pos (flipCD w)).le),
    mul_nonneg hu (base_pos (flipBC w)).le,mul_nonneg (by linarith : 0 ≤ 1/2 - 2*t + u) p.le]

theorem altered_pos (h : Sparse t u) (w : Word) : 0 < altered t u w :=
  (half_pos (base_pos w)).trans_le (altered_half h w)

theorem altered_law (h : Sparse t u) : Law (altered t u) := by
  refine ⟨fun w => (altered_pos h w).le,?_⟩
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,altered,base,errorBit,flipBD,flipCD,flipBC]
  ring

theorem ratio_mean (h : Sparse t u) : avg base (localRatio t u) = 1 := by
  unfold avg localRatio
  simp_rw [mul_div_cancel₀ _ (base_pos _).ne']
  exact (altered_law h).2

theorem ratio_chi (t u : ℝ) :
    avg base (fun w => localRatio t u w ^ 2) = 1 + chi t u := by
  norm_num [avg,Fintype.sum_prod_type,Fintype.sum_bool,localRatio,altered,
    base,errorBit,flipBD,flipCD,flipBC,chi]
  ring

theorem chi_le (h : Sparse t u) : chi t u ≤ (104/9) * t^2 := by
  obtain ⟨ht,bt,hu,bu⟩ := h
  unfold chi
  nlinarith [mul_nonneg hu (show 0 ≤ t-u by nlinarith),mul_nonneg hu ht.le]

theorem ratio_half (h : Sparse t u) (w : Word) : 1/2 ≤ localRatio t u w := by
  apply (le_div_iff₀ (base_pos w)).mpr
  linarith [altered_half h w]

theorem reciprocal_mean (h : Sparse t u) :
    avg base (fun w => (localRatio t u w)⁻¹) ≤ 1 + 2 * chi t u := by
  have pointwise (a : ℝ) (l : 1/2 ≤ a) : a⁻¹ ≤ 4 - (5 * a - 2 * a^2) := by
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < a)]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*a-1) (sq_nonneg (a-1))]
  refine (base_law.mono (fun w => pointwise _ (ratio_half h w))).trans_eq ?_
  rw [avg_sub,base_law.const,avg_sub,avg_mul,avg_mul,ratio_mean h,ratio_chi]
  ring

theorem base_eq : base = altered 0 0 := by
  funext w
  simp [altered]

theorem cell_mean (a : Slot) (t u : ℝ) :
    avg (altered t u) (fun w => spin w a) =
      (if a.1 then (if a.2 then 1-4*(t-u) else 1-2*t)
        else (if a.2 then 1-2*t else 1)) / 2 := by
  rcases a with ⟨_|_,_|_⟩ <;>
    norm_num [avg,Fintype.sum_prod_type,Fintype.sum_bool,spin,bit,altered,
      base,errorBit,flipBD,flipCD,flipBC] <;> ring

theorem cell_corr (a b : Slot) (t u : ℝ) :
    avg (altered t u) (fun w => spin w a * spin w b) =
      if a = b then 1 else
      if a.1 ≠ b.1 ∧ a.2 ≠ b.2 then (1-4*(t-u))/4 else (1-2*t)/4 := by
  rcases a with ⟨_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_⟩ <;>
    norm_num [avg,Fintype.sum_prod_type,Fintype.sum_bool,spin,bit,altered,
      base,errorBit,flipBD,flipCD,flipBC] <;> ring

end SplitTest
