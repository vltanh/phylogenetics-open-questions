module

public import NNISPRGap.Sampling

@[expose] public noncomputable section

namespace NNISPRGap

open scoped Classical

theorem iid_pmf {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p) (N : ℕ) :
    pmf (iid p N) := by
  constructor
  · exact fun d ↦ Finset.prod_nonneg fun j _ ↦ hp.1 (d j)
  · unfold iid
    rw [← Fintype.prod_sum (κ := fun _ : Fin N ↦ X) (fun _ ↦ p)]
    exact Finset.prod_eq_one fun _ _ ↦ hp.2

private theorem exp_indicator_le {X : Type} [Fintype X] {p : Distribution X}
    (hp : pmf p) (A : X → Prop) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ x, p x * Real.exp (t * if A x then 1 else 0)) ≤
      Real.exp (chance p A * (t + t^2)) := by
  have hq : 0 ≤ chance p A := Finset.sum_nonneg fun x _ ↦ ite_nonneg (hp.1 x) le_rfl
  have htaylor : Real.exp t - 1 ≤ t + t^2 := by
    linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le ht)).2]
  calc
    _ = chance p A * (Real.exp t - 1) + ∑ x, p x := by
      rw [chance, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : A x <;> simp [h, mul_sub]
    _ ≤ chance p A * (t + t^2) + 1 := add_le_add (mul_le_mul_of_nonneg_left htaylor hq) hp.2.le
    _ ≤ _ := Real.add_one_le_exp _

private theorem exp_tally_le {X : Type} [Fintype X] {p : Distribution X}
    (hp : pmf p) (N : ℕ) (A : X → Prop) {t : ℝ} (ht : |t| ≤ 1) :
    (∑ d, iid p N d * Real.exp (t * tally A d)) ≤
      Real.exp ((N : ℝ) * (chance p A * (t + t^2))) := by
  simp only [iid, tally, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin N ↦ X)
    (fun _ x ↦ p x * Real.exp (t * if A x then 1 else 0)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_natCast_mul]
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.1 x) (Real.exp_nonneg _))
    (exp_indicator_le hp A ht) N

theorem chernoff {X : Type} [Fintype X] {p : Distribution X} (hp : pmf p) (N : ℕ)
    (A : X → Prop) {t : ℝ} (ht : |t| ≤ 1) (b : ℝ) :
    chance (iid p N) (fun d => (N:ℝ)*b ≤ t*tally A d) ≤
      Real.exp ((N:ℝ)*(chance p A * (t+t^2)-b)) := by
  calc
    _ ≤ ∑ d, iid p N d * Real.exp (t * tally A d - N*b) := by
      apply Finset.sum_le_sum
      intro d _
      have hd := (iid_pmf hp N).1 d
      split
      · rename_i h
        exact le_mul_of_one_le_right hd (Real.one_le_exp (sub_nonneg.mpr h))
      · exact mul_nonneg hd (Real.exp_nonneg _)
    _ = (∑ d, iid p N d * Real.exp (t * tally A d)) / Real.exp (N*b) := by
      simp only [Real.exp_sub, Finset.sum_div, mul_div_assoc]
    _ ≤ _ := by
      rw [mul_sub, Real.exp_sub]
      exact div_le_div_of_nonneg_right (exp_tally_le hp N A ht) (Real.exp_nonneg _)

end NNISPRGap
