module

public import InversionMoments.Orthogonal
public import InversionMoments.Design

open scoped Classical

@[expose] public section

namespace InversionMoments

open Finset


@[simp] theorem kernel_zero (l : ℕ) : kernel l 0 = 2*l := by simp [kernel,two_mul]

theorem zero_data (n : ℕ) {L : ℕ} (eta : Fin L → ℝ) :
    logMeans n eta 0 / 2 = pathHeight eta := by
  simp only [logMeans,expectedMoment,Real.log_exp,neg_neg,intensity,pathHeight]
  have e : angle n 0 = 0 := by simp [angle]
  rw [e,sum_div]
  exact sum_congr rfl fun i _ => by rw [kernel_zero]; ring

theorem projection_kernel (n d l : ℕ) (hd : d+l < n) :
    (∑ k ∈ range n, (kernel l (angle n k) - l) * Real.cos (d * angle n k)) =
      if d < l ∧ d % 2 ≠ l % 2 then (n : ℝ) else 0 := by
  induction l using Nat.twoStepInduction with
  | zero => simp [kernel]
  | one =>
    have u (t : ℝ) : kernel 1 t = 2 := by norm_num [kernel]
    simp only [u,Nat.cast_one,show (2 : ℝ)-1=1 by norm_num,one_mul]
    rw [cos_sum (show d < n by omega)]
    split_ifs <;> first | rfl | omega
  | more j ih _ =>
    have e (x : ℝ) :
        kernel (j+2) x - (j+2 : ℕ) =
          kernel j x - j + 2 * Real.cos (((j+1 : ℕ) : ℝ) * x) := by
      rw [kernel_step]; push_cast; ring
    simp_rw [e,add_mul]
    rw [sum_add_distrib,ih (by omega),cos_pair (show 0 < j+1 by omega) (by omega)]
    split_ifs <;> first | omega | ring

theorem cosine_reconstruction (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ) (d : ℕ) :
    cosinePart n L d (logMeans n eta) =
      ∑ i : Fin L, if d < i.val+1 ∧ d%2 ≠ (i.val+1)%2 then eta i else 0 := by
  unfold cosinePart
  split
  next hd =>
    have np : 0 < n := by omega
    have e (k : ℕ) : logMeans n eta k - logMeans n eta 0 / 2 =
        ∑ i : Fin L, (kernel (i.val+1) (angle n k) - (i.val+1 : ℕ)) * eta i := by
      rw [zero_data,logMeans,expectedMoment,Real.log_exp,neg_neg,intensity,pathHeight,
        ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
    simp_rw [e,sum_mul]
    rw [sum_comm,sum_div]
    apply sum_congr rfl
    intro i _
    simp_rw [mul_right_comm _ (eta i),← sum_mul]
    rw [projection_kernel n d (i.val+1) (by omega)]
    split <;> simp [mul_div_cancel_left₀ _ (show (n : ℝ) ≠ 0 by positivity)]
  next hd =>
    symm
    exact sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem class_reconstruction (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ) :
    classEstimate n L (logMeans n eta) = eta := by
  funext j
  rw [classEstimate,cosine_reconstruction n L hn,cosine_reconstruction n L hn,← sum_sub_distrib,
    sum_eq_single j]
  · split_ifs <;> first | omega | ring
  · intro i _ ne
    have h := Fin.val_ne_of_ne ne
    split_ifs <;> first | omega | ring
  simp

theorem total_reconstruction (n L : ℕ) (hn : 2*L ≤ n) (eta : Fin L → ℝ) :
    totalEstimate n L (logMeans n eta) = ∑ i, eta i := by
  rw [totalEstimate,cosine_reconstruction n L hn,cosine_reconstruction n L hn,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

end InversionMoments
