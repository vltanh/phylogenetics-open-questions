import NonbinaryME.Defs

namespace NonbinaryME

open scoped BigOperators

theorem normal_loss_gap {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x y : E → ℝ)
    (hn : Normal w d M x) :
    loss w d M y = loss w d M x +
      ∑ p, w p * (predict M y p - predict M x p) ^ 2 := by
  classical
  unfold Normal at hn
  have cross : ∑ p, w p * (d p - predict M x p) *
      (predict M y p - predict M x p) = 0 := by
    calc
      _ = ∑ p, ∑ e, (y e - x e) *
          (w p * (d p - predict M x p) * M p e) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [predict, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e he
        ring
      _ = ∑ e, ∑ p, (y e - x e) *
          (w p * (d p - predict M x p) * M p e) := Finset.sum_comm
      _ = ∑ e, (y e - x e) *
          (∑ p, w p * (d p - predict M x p) * M p e) := by
        simp only [Finset.mul_sum]
      _ = 0 := by simp only [hn, mul_zero, Finset.sum_const_zero]
  have identity (p : P) :
      w p * (d p - predict M y p) ^ 2 =
      w p * (d p - predict M x p) ^ 2 +
      w p * (predict M y p - predict M x p) ^ 2 -
      2 * (w p * (d p - predict M x p) *
        (predict M y p - predict M x p)) := by ring
  simp only [loss, identity, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, cross, mul_zero, sub_zero]

/-- A checked normal-equation certificate proves actual least-squares minimization. -/
theorem normal_minimizes {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hn : Normal w d M x) :
    Minimizes w d M x := by
  intro y
  rw [normal_loss_gap w d M x y hn]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ =>
    mul_nonneg (hw p) (sq_nonneg _))

theorem normal_unique {P E : Type*} [Fintype P] [Fintype E]
    (w d : P → ℝ) (M : P → E → ℝ) (x : E → ℝ)
    (hw : ∀ p, 0 < w p) (hn : Normal w d M x)
    (hi : Function.Injective (predict M)) :
    ∀ y, loss w d M y = loss w d M x → y = x := by
  classical
  intro y hy
  have hz : ∑ p, w p * (predict M y p - predict M x p) ^ 2 = 0 := by
    have hg := normal_loss_gap w d M x y hn
    linarith
  apply hi
  funext p
  have ht : w p * (predict M y p - predict M x p) ^ 2 ≤ 0 := by
    have hu := Finset.single_le_sum
      (fun q (_ : q ∈ (Finset.univ : Finset P)) =>
        mul_nonneg (hw q).le (sq_nonneg (predict M y q - predict M x q)))
      (Finset.mem_univ p)
    exact hz ▸ hu
  have hsq : (predict M y p - predict M x p) ^ 2 = 0 := by
    nlinarith [sq_nonneg (predict M y p - predict M x p), hw p]
  nlinarith

end NonbinaryME
