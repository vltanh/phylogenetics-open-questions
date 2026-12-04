import ShrinkingEdge.Defs

namespace ShrinkingEdge
open scoped BigOperators
noncomputable section

theorem empirical_law {α : Type*} [Fintype α] (c : α → ℕ)
    (hn : 0 < size c) : IsLaw (empirical c) := by
  constructor
  · intro a
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · simp only [empirical, ← Finset.sum_div, ← Nat.cast_sum, size]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt hn))

theorem likelihood_positive {α : Type*} [Fintype α] (c : α → ℕ)
    (p : α → ℝ) (hp : ∀ a, 0 < p a) : 0 < likelihood c p := by
  exact Finset.prod_pos fun a _ => pow_pos (hp a) _

theorem likelihood_support {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hfit : likelihood c p ≤ likelihood c q) (a : α) (hc : 0 < c a) :
    0 < q a := by
  classical
  have hprod : 0 < likelihood c q := lt_of_lt_of_le (likelihood_positive c p hp) hfit
  have hterm := (Finset.prod_ne_zero_iff.mp (ne_of_gt hprod)) a (Finset.mem_univ a)
  have hqa : q a ≠ 0 := by
    intro hz
    exact hterm (by rw [hz, zero_pow (Nat.ne_of_gt hc)])
  exact lt_of_le_of_ne (hq a) hqa.symm

theorem likelihood_log_score {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    0 ≤ ∑ a, empirical c a * Real.log (q a / p a) := by
  classical
  have hpp := likelihood_positive c p hp
  have hqp : 0 < likelihood c q := lt_of_lt_of_le hpp hfit
  have hplog : Real.log (likelihood c p) = ∑ a, (c a : ℝ) * Real.log (p a) := by
    rw [likelihood, Real.log_prod (fun a _ => pow_ne_zero _ (ne_of_gt (hp a)))]
    simp only [Real.log_pow]
  have hqlog : Real.log (likelihood c q) = ∑ a, (c a : ℝ) * Real.log (q a) := by
    rw [likelihood, Real.log_prod (Finset.prod_ne_zero_iff.mp (ne_of_gt hqp))]
    simp only [Real.log_pow]
  have hlog := Real.log_le_log hpp hfit
  rw [hplog, hqlog] at hlog
  have hsum : 0 ≤ ∑ a, (c a : ℝ) * (Real.log (q a) - Real.log (p a)) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    linarith
  have heq : (∑ a, empirical c a * Real.log (q a / p a)) =
      (∑ a, (c a : ℝ) * (Real.log (q a) - Real.log (p a))) / size c := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hc : c a = 0
    · simp [empirical, hc]
    · have hqa := likelihood_support c p q hp hq hfit a (Nat.pos_of_ne_zero hc)
      rw [Real.log_div (ne_of_gt hqa) (ne_of_gt (hp a)), empirical]
      ring
  rw [heq]
  exact div_nonneg hsum (Nat.cast_nonneg _)

theorem log_sqrt_bound (t : ℝ) (ht : 0 < t) :
    Real.log t ≤ 2 * (Real.sqrt t - 1) := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 ht)
  rw [Real.log_sqrt ht.le] at h
  linarith

theorem likelihood_affinity {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    1 ≤ ∑ a, empirical c a * rootRatio p q a := by
  classical
  have he := empirical_law c hn
  have hlog := likelihood_log_score c p q hp hq hn hfit
  have hb : (∑ a, empirical c a * Real.log (q a / p a)) ≤
      ∑ a, empirical c a * (2 * (rootRatio p q a - 1)) := by
    apply Finset.sum_le_sum
    intro a _
    by_cases hc : c a = 0
    · simp [empirical, hc]
    · have hqa := likelihood_support c p q hp hq hfit a (Nat.pos_of_ne_zero hc)
      exact mul_le_mul_of_nonneg_left
        (log_sqrt_bound _ (div_pos hqa (hp a))) (he.1 a)
  have heq : (∑ a, empirical c a * (2 * (rootRatio p q a - 1))) =
      2 * ((∑ a, empirical c a * rootRatio p q a) - 1) := by
    simp_rw [show ∀ a, empirical c a * (2 * (rootRatio p q a - 1)) =
      2 * (empirical c a * rootRatio p q a) - 2 * empirical c a by intro a; ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, he.2]
    ring
  rw [heq] at hb
  linarith

theorem rootRatio_square {α : Type*} (p q : α → ℝ)
    (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 ≤ q a) (a : α) :
    p a * rootRatio p q a ^ 2 = q a := by
  rw [rootRatio, Real.sq_sqrt (div_nonneg (hq a) (hp a).le)]
  field_simp [ne_of_gt (hp a)]

theorem hellinger_identity {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q) :
    hellingerSq p q = 2 - 2 * ∑ a, p a * rootRatio p q a := by
  have pointwise : ∀ a, p a * (rootRatio p q a - 1) ^ 2 =
      q a + p a - 2 * (p a * rootRatio p q a) := by
    intro a
    have h := rootRatio_square p q hp0 hq.1 a
    nlinarith
  simp only [hellingerSq, pointwise, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2]
  ring

theorem likelihood_hellinger_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    hellingerSq p q ≤ 4 * pearson p (empirical c) := by
  classical
  let d := ∑ a, (empirical c a - p a) * (rootRatio p q a - 1)
  have he := empirical_law c hn
  have ha := likelihood_affinity c p q hp0 hq.1 hn hfit
  have hid := hellinger_identity p q hp hp0 hq
  have hd : d = (∑ a, empirical c a * rootRatio p q a) -
      (∑ a, p a * rootRatio p q a) := by
    dsimp [d]
    simp_rw [show ∀ a, (empirical c a - p a) * (rootRatio p q a - 1) =
      (empirical c a * rootRatio p q a - p a * rootRatio p q a) -
        (empirical c a - p a) by intro a; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, he.2, hp.2]
    ring
  have hh : 0 ≤ hellingerSq p q := Finset.sum_nonneg fun a _ =>
    mul_nonneg (hp.1 a) (sq_nonneg _)
  have hc : d ^ 2 ≤ pearson p (empirical c) * hellingerSq p q := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (s := Finset.univ)
      (f := fun a => (empirical c a - p a) ^ 2 / p a)
      (g := fun a => p a * (rootRatio p q a - 1) ^ 2)
    · intro a _
      exact div_nonneg (sq_nonneg _) (hp.1 a)
    · intro a _
      exact mul_nonneg (hp.1 a) (sq_nonneg _)
    · intro a _
      have ha0 := ne_of_gt (hp0 a)
      apply le_of_eq
      field_simp [ha0]
      <;> ring
  have hhalf : hellingerSq p q ≤ 2 * d := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hsq : hellingerSq p q ^ 2 ≤ 4 * d ^ 2 := by
    have h := mul_self_le_mul_self hh hhalf
    nlinarith
  by_cases hz : hellingerSq p q = 0
  · rw [hz]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ =>
      div_nonneg (sq_nonneg _) (hp.1 a))
  · have hhpos : 0 < hellingerSq p q := lt_of_le_of_ne hh (Ne.symm hz)
    by_contra hfail
    have hgap : 0 < hellingerSq p q - 4 * pearson p (empirical c) := by linarith
    have hprod := mul_pos hhpos hgap
    nlinarith

theorem l1_hellinger_bound {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q) :
    l1 p q ^ 2 ≤ 4 * hellingerSq p q := by
  classical
  let plus := ∑ a, p a * (rootRatio p q a + 1) ^ 2
  have hh : 0 ≤ hellingerSq p q := Finset.sum_nonneg fun a _ =>
    mul_nonneg (hp.1 a) (sq_nonneg _)
  have hsum : hellingerSq p q + plus = 4 := by
    rw [hellingerSq, ← Finset.sum_add_distrib]
    calc
      _ = ∑ a, (2 * q a + 2 * p a) := by
        apply Finset.sum_congr rfl
        intro a _
        have h := rootRatio_square p q hp0 hq.1 a
        nlinarith
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hp.2, hq.2]; norm_num
  have hc : l1 p q ^ 2 ≤ hellingerSq p q * plus := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (s := Finset.univ)
      (f := fun a => p a * (rootRatio p q a - 1) ^ 2)
      (g := fun a => p a * (rootRatio p q a + 1) ^ 2)
    · intro a _
      exact mul_nonneg (hp.1 a) (sq_nonneg _)
    · intro a _
      exact mul_nonneg (hp.1 a) (sq_nonneg _)
    · intro a _
      rw [sq_abs]
      have h := rootRatio_square p q hp0 hq.1 a
      rw [← h]
      apply le_of_eq
      ring
  have hplus : plus ≤ 4 := by linarith
  exact le_trans hc (by nlinarith)

theorem likelihood_l1_bound {α : Type*} [Fintype α] (c : α → ℕ)
    (p q : α → ℝ) (hp : IsLaw p) (hp0 : ∀ a, 0 < p a) (hq : IsLaw q)
    (hn : 0 < size c) (hfit : likelihood c p ≤ likelihood c q) :
    l1 p q ^ 2 ≤ 16 * pearson p (empirical c) := by
  have h1 := l1_hellinger_bound p q hp hp0 hq
  have h2 := likelihood_hellinger_bound c p q hp hp0 hq hn hfit
  linarith

end
end ShrinkingEdge
