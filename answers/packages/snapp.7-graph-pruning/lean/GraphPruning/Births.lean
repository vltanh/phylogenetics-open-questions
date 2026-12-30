module

public import GraphPruning.Defs

@[expose] public noncomputable section

namespace GraphPruning.Proof
open Finset

theorem family_product (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (s : ℝ)
    (hs : HasSum w s) (n : ℕ) :
    HasSum (fun b : Fin n → ℕ => ∏ i, w (b i)) (s ^ n) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff, pow_succ']
    have h : 0 ≤ (fun b : Fin n → ℕ => ∏ i, w (b i)) :=
      fun b => prod_nonneg fun i _ => hw (b i)
    have t := hs.mul ih (hs.summable.mul_of_nonneg ih.summable hw h)
    convert t using 1
    funext b
    rw [Function.comp_apply, Fin.prod_univ_succ]
    simp [Fin.consEquiv]

theorem yule_moment (n : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hmax : q ≤ 1)
    (hz : 0 ≤ z) (hr : (1-q)*z < 1) :
    HasSum (fun b : Fin n → ℕ => ∏ i, yuleBirthMass q (b i) * z ^ b i)
      ((q / (1 - (1-q)*z))^n) := by
  have hc : 0 ≤ 1-q := by linarith
  apply family_product (fun k => yuleBirthMass q k * z ^ k)
  · intro k
    unfold yuleBirthMass
    positivity
  · simpa only [yuleBirthMass, mul_pow, div_eq_mul_inv, mul_assoc] using
      (hasSum_geometric_of_lt_one (mul_nonneg hc hz) hr).mul_left q

theorem yule_pruning_bound (n : ℕ) (q : ℝ) (hmin : 1 / 2 < q) (hmax : q ≤ 1) :
    (∑' births : Fin n → ℕ,
        ∏ a : Fin n, yuleBirthMass q (births a) * 2 ^ births a) =
      (q / (2 * q - 1)) ^ n := by
  have h := yule_moment n q 2 (by linarith) hmax (by norm_num) (by linarith)
  rw [show 1 - (1-q)*2 = 2*q - 1 by ring] at h
  exact h.tsum_eq

theorem yule_overflow (n K : ℕ) (q z : ℝ) (hq : 0 ≤ q) (hmax : q ≤ 1)
    (hz : 1 < z) (hr : (1-q)*z < 1) :
    (∑' b : Fin n → ℕ, if K ≤ ∑ i, b i then ∏ i, yuleBirthMass q (b i) else 0)
      ≤ (q / (1-(1-q)*z))^n / z^K := by
  let f := fun b : Fin n → ℕ => if K ≤ ∑ i, b i then ∏ i, yuleBirthMass q (b i) else 0
  have hq' : 0 ≤ 1-q := by linarith
  have hz' : 0 < z := by linarith
  have nn (k) : 0 ≤ yuleBirthMass q k := by unfold yuleBirthMass; positivity
  have h := yule_moment n q z hq hmax hz'.le hr
  have major (b : Fin n → ℕ) :
      f b * z^K ≤ ∏ i, yuleBirthMass q (b i) * z ^ b i := by
    rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have a : 0 ≤ ∏ i, yuleBirthMass q (b i) := prod_nonneg fun _ _ => nn _
    unfold f
    split
    · rename_i ht
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz.le ht) a
    · rw [zero_mul]
      positivity
  have hnn (b : Fin n → ℕ) : 0 ≤ f b * z^K := by
    apply mul_nonneg _ (by positivity)
    unfold f
    split
    · exact prod_nonneg fun _ _ => nn _
    · exact le_rfl
  have sn := Summable.of_nonneg_of_le hnn major h.summable
  rw [le_div_iff₀ (by positivity : 0 < z^K), ← tsum_mul_right]
  exact (sn.tsum_le_tsum major h.summable).trans_eq h.tsum_eq

end GraphPruning.Proof
