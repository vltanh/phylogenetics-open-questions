module

public import SplitTest.Blocks

@[expose] public section

noncomputable section
namespace SplitTest
open Finset
open scoped Classical BigOperators

variable {t u : ℝ} {m n : ℕ}

theorem ratio_identity (t u : ℝ) (j : Fin m) (x : Pattern m) :
    change t u j x = star m x * localRatio t u (x j) := by
  unfold change star localRatio
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _
    (fun i => base (x i)) (mem_univ j)]
  simp only [↓reduceIte]
  have l : (∏ i ∈ univ.erase j, (if i = j then altered t u else base) (x i)) =
      ∏ i ∈ univ.erase j, base (x i) := by
    apply prod_congr rfl
    intro i hi
    rw [ite_eq_right (mem_erase.mp hi).1]
  rw [l]
  have h := base_pos (x j)
  field_simp

theorem tilt (t u : ℝ) (j : Fin m) (x : Fin n → Pattern m) :
    iid n (change t u j) x = iid n (star m) x * ratio t u j x := by
  simp [iid,ratio,ratio_identity,prod_mul_distrib]

theorem ratio_pos (h : Sparse t u) (j : Fin m) (x : Fin n → Pattern m) :
    0 < ratio t u j x := prod_pos fun _ _ => lt_of_lt_of_le (by norm_num) (ratio_half h _)

theorem shifted_avg (t u : ℝ) (j : Fin m) (f : (Fin n → Pattern m) → ℝ) :
    avg (iid n (star m)) (fun x => f x * ratio t u j x) = avg (iid n (change t u j)) f := by
  unfold avg
  apply sum_congr rfl
  intro x _
  rw [tilt]
  ring

theorem sample_ratio (h : Sparse t u) (j : Fin m) :
    avg (iid n (star m)) (ratio t u j) = 1 := by
  have e := shifted_avg t u j (fun _ : Fin n → Pattern m => 1)
  simpa [((change_law h j).sample n).const] using e

theorem ratio_square (t u : ℝ) (j : Fin m) :
    avg (iid n (star m)) (fun x => ratio t u j x ^ 2) = (1 + chi t u)^n := by
  simp only [ratio,← prod_pow]
  rw [avg_iid n (star m) (fun x : Pattern m => localRatio t u (x j) ^ 2)]
  unfold star
  rw [avg_coord (fun _ => base_law) j (fun w => localRatio t u w ^ 2),ratio_chi]

theorem disjoint_ratios (h : Sparse t u) {i j : Fin m} (ne : j ≠ i) :
    avg (iid n (star m)) (fun x => ratio t u i x * ratio t u j x) = 1 := by
  simp only [ratio,← prod_mul_distrib]
  rw [avg_iid n (star m) (fun x : Pattern m => localRatio t u (x i) * localRatio t u (x j))]
  unfold star
  rw [avg_coords (fun _ => base_law) ne (localRatio t u) (localRatio t u),ratio_mean h]
  simp

theorem reverse_square (h : Sparse t u) (j : Fin m) :
    avg (iid n (change t u j)) (fun x => (ratio t u j x)⁻¹ ^ 2) ≤
      (1 + 2 * chi t u)^n := by
  rw [← shifted_avg]
  have eq (x : Fin n → Pattern m) : (ratio t u j x)⁻¹ ^ 2 * ratio t u j x =
      ∏ i, (localRatio t u (x i j))⁻¹ := by
    rw [prod_inv_distrib]
    change _ = (ratio t u j x)⁻¹
    have p := ratio_pos h j x
    field_simp
  simp_rw [eq]
  rw [avg_iid n (star m) (fun x : Pattern m => (localRatio t u (x j))⁻¹)]
  unfold star
  rw [avg_coord (fun _ => base_law) j (fun w => (localRatio t u w)⁻¹)]
  apply pow_le_pow_left₀ _ (reciprocal_mean h)
  exact base_law.nonneg fun w => inv_nonneg.mpr (by linarith [ratio_half h w])

end SplitTest
