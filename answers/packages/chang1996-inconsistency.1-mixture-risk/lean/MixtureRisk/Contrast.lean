module
public import MixtureRisk.Kernel
public import MixtureRisk.Moments
import Mathlib.Tactic
@[expose] public noncomputable section
namespace MixtureRisk
open Finset
open scoped Classical

variable {I X : Type} [Fintype I] [Fintype X] [Nonempty X]

private theorem law_base (t u : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (a : X) :
    ∑ b : X, ∑ d : X, base t u a b d = 1 := by
  simp only [base, ← mul_sum, (row_law u hu a).2, mul_one, (row_law t ht a).2]

omit [Nonempty X] in
private theorem crossed (t u m n : ℝ) (a z : X) :
    (∑ b : X, ∑ d : X, base t u a b d * (base m n z b d / base m n a b d)) =
      pull t m a z * pull u n a z := by
  unfold pull base
  rw [sum_mul]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [div_eq_mul_inv, mul_inv]
  ring

omit [Nonempty X] in
private theorem inside (t u m n : ℝ) (a : X) :
    (∑ b : X, ∑ d : X, base t u a b d * (switched m n b d / base m n a b d)) =
      (∑ z : X, pull t m a z * pull u n a z)/q X := by
  simp_rw [← crossed]
  unfold switched
  rw [sum_comm (f := fun z b => ∑ d, base t u a b d * (base m n z b d / base m n a b d))]
  rw [sum_div]
  apply sum_congr rfl
  intro b _
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro d _
  simp only [← mul_sum, ← sum_div]
  ring

private theorem avg_pull (w t u : I → ℝ) (hw : law w)
    (m n : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (mt : mean w t = m) (mu : mean w u = n) (a z : X) :
    mean w (fun i => pull (t i) m a z * pull (u i) n a z) =
      1 + (if z=a then 0 else D m X * D n X * cov w t u) := by
  by_cases e : z=a
  · simp [e,overlap _ m hm,overlap _ n hn,mean,hw.2]
  · simp only [overlap _ m hm,overlap _ n hn,ite_eq_right (Ne.symm e),ite_eq_right e]
    rw [← mt,← mu]
    exact centered w t u _ _ hw

theorem expected_excess (X : Type) [Fintype X] [Nonempty X]
    (w t u : I → ℝ) (hw : law w)
    (ht : ∀ i, t i ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (m n : ℝ) (hm : m ∈ Set.Ioo (0:ℝ) 1) (hn : n ∈ Set.Ioo (0:ℝ) 1)
    (mt : mean w t = m) (mu : mean w u = n) :
    mean (star (X := X) w t u) (excess m n) =
      (q X-1)/q X * (D m X * D n X * cov w t u) := by
  have hq := alphabet_pos X
  let v := D m X * D n X * cov w t u
  have each (a : X) :
      mean w (fun i => ∑ b, ∑ d, base (t i) (u i) a b d * excess m n (a,b,d)) =
        (q X-1)/q X * v := by
    simp only [excess,mul_sub,mul_one,sum_sub_distrib,
      law_base _ _ (ht _) (hu _),inside]
    have exch : mean w (fun i => (∑ z, pull (t i) m a z * pull (u i) n a z)/q X - 1) =
        (∑ z, mean w (fun i => pull (t i) m a z * pull (u i) n a z))/q X - 1 := by
      simp only [mean,mul_sub,mul_one,sum_sub_distrib,hw.2,← mul_div_assoc,← sum_div,mul_sum]
      rw [sum_comm]
    rw [exch]
    simp_rw [avg_pull w t u hw m n hm hn mt mu]
    have rewrite (z : X) : (if z=a then (0:ℝ) else v) = v - if z=a then v else 0 := by
      by_cases e : z=a <;> simp [e]
    change (∑ z : X, (1 + if z=a then (0:ℝ) else v))/q X - 1 = _
    simp only [rewrite, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
      sum_ite_eq', mem_univ,ite_true]
    change (q X*1+(q X*v-v))/q X-1 = _
    field_simp
    ring
  rw [expand_star]
  simp_rw [each]
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hq.ne'

end MixtureRisk
