module
public import SparseSP.Period
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem bounds {A : Type} (d : A → A → ℝ) (m : ℝ) (metric : Matrix d m)
    (a b e : A) : 0 ≤ tip d e a b ∧ tip d e a b ≤ 2*m ∧ tip d e a b ≤ 2*d e a := by
  rcases metric with ⟨refl,symm,tri,top,bot⟩
  have pos : 0 ≤ d a b := by
    by_cases eq : a = b
    · rw [eq,refl]
    · linarith [bot a b eq]
  unfold tip
  exact ⟨by linarith [symm e a,tri a e b],by linarith [top e a,top e b],
    by linarith [tri e a b]⟩

theorem identity {A : Type} [Fintype A] (d : A → A → ℝ) (x : A → ℝ) (e : A) :
    Bill d x x + Reward d e x = 2 * Weight x * Rad d e x := by
  unfold Bill Reward tip Weight Rad
  unfold Bill
  rw [← sum_add_distrib]
  have eq (a : A) :
      ∑ b, d a b * x a * x b + ∑ b, (d e a + d e b - d a b) * x a * x b =
        d e a * x a * (∑ b, x b) + x a * ∑ b, d e b * x b := by
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro b _
    ring
  simp_rw [eq]
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  ring

theorem ignore_base {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) :
    Reward d e x = Reward d e (dev e x) := by
  unfold Reward Bill
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases ha : e = a
  · subst a
    simp [tip,metric.1]
  by_cases hb : e = b
  · subst b
    simp [tip,metric.1,metric.2.1 a e]
  simp [dev,ha,hb]

theorem volume {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) :
    Weight (dev e x) ≤ Rad d e x := by
  apply sum_le_sum
  intro a _
  by_cases h : e = a
  · subst a
    simp [dev,metric.1]
  · simp only [dev,ite_eq_right h]
    exact le_mul_of_one_le_left (non a) (metric.2.2.2.2 e a h)

theorem private_cost {A : Type} [Fintype A] [DecidableEq A] (d : A → A → ℝ)
    (m : ℝ) (metric : Matrix d m) (e : A) (x : A → ℝ) (non : ∀ a, 0 ≤ x a) (small : ℝ)
    (rare : Weight (dev e x) ≤ small) :
    Reward d e x ≤ 2 * small * Rad d e x := by
  rw [ignore_base d m metric e x]
  have h (a : A) : 0 ≤ dev e x a := by unfold dev; split <;> simp [non]
  have eq : Rad d e (dev e x) = Rad d e x := by
    apply sum_congr rfl
    intro a _
    by_cases u : e = a
    · subst a
      simp [metric.1]
    · simp [dev,u]
  rw [← eq]
  let y := dev e x
  have rad : 0 ≤ Rad d e y := le_trans (sum_nonneg (fun i _ => by
    unfold dev; split; exact le_rfl; exact h i)) (volume d m metric e y h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rare (by norm_num : (0:ℝ) ≤ 2)) rad)
  calc
    Reward d e y ≤ ∑ a, ∑ b, 2 * (d e a * y a) * y b := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      rw [← mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (bounds d m metric a b e).2.2 (h a)) (h b)
    _ = _ := by
      simp_rw [← mul_sum]
      rw [← sum_mul,← mul_sum]
      unfold Weight Rad
      ring

end SparseSP
