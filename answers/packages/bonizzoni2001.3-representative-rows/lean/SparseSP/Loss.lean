module
public import SparseSP.Score
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem product_gap (a b c d h : ℝ) (pos : 0 ≤ b) (non : 0 ≤ c) (ac : a ≤ c+h)
    (bd : b ≤ d+h) : a*b - c*d ≤ h*(b+c) := by
  linarith [mul_le_mul_of_nonneg_right ac pos, mul_le_mul_of_nonneg_left bd non]

theorem sum_pair {A : Type} [Fintype A] (x y : A → ℝ) (t : ℝ) :
    ∑ a, ∑ b, t*(x b+y a) =
      t * Fintype.card A * (Weight x + Weight y) := by
  simp_rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp only [← mul_sum,card_univ]
  unfold Weight
  ring

theorem lose {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m h : ℝ) (metric : Matrix d m) (hm : 0 ≤ m) (hh : 0 ≤ h) (e : A)
    (x y : A → ℝ) (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a)
    (cover : ∀ a, a ≠ e → x a ≤ y a + h) :
    Reward d e x - Reward d e y ≤
      2*m*h*Fintype.card A*(Rad d e x + Rad d e y) := by
  have inc (a : A) : dev e x a ≤ dev e y a + h := by
    by_cases eq : e = a
    · simpa [dev,eq]
    · simpa [dev,eq] using cover a (Ne.symm eq)
  have nn (a : A) : 0 ≤ dev e x a := by unfold dev; split <;> simp [hx]
  have nn' (a : A) : 0 ≤ dev e y a := by unfold dev; split <;> simp [hy]
  rw [ignore_base d m metric e x,ignore_base d m metric e y]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (volume d m metric e x hx) (volume d m metric e y hy))
    (by positivity : (0:ℝ) ≤ 2*m*h*Fintype.card A))
  rw [← sum_pair]
  unfold Reward Bill
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [mul_assoc,mul_assoc (tip d e a b),← mul_sub,mul_assoc (2*m)]
  have g := product_gap _ _ _ _ _ (nn b) (nn' a) (inc a) (inc b)
  have pr := bounds d m metric a b e
  exact (mul_le_mul_of_nonneg_left g pr.1).trans
    (mul_le_mul_of_nonneg_right pr.2.1 (mul_nonneg hh (add_nonneg (nn b) (nn' a))))

theorem mixture {A I : Type} [Fintype A] [Fintype I]
    (d : A → A → ℝ) (row : I → A → ℝ) :
    Bill d (fun a => ∑ i, row i a) (fun a => ∑ i, row i a) =
    ∑ i, ∑ j, Bill d (row i) (row j) := by
  unfold Bill
  simp_rw [mul_sum,sum_mul]
  conv => rhs; rw [sum_comm]
  conv => lhs; arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => lhs; arg 2; ext a; rw [sum_comm]
  rw [sum_comm]

theorem remove_self {I : Type} [Fintype I] [DecidableEq I] (cost : I → I → ℝ)
    (self : ∀ i, 0 ≤ cost i i) :
    (∑ i, ∑ j ∈ univ.erase i, cost i j) ≤ ∑ i, ∑ j, cost i j := by
  apply sum_le_sum
  intro i _
  rw [← add_sum_erase _ (cost i) (mem_univ i)]
  exact le_add_of_nonneg_left (self i)

end SparseSP
