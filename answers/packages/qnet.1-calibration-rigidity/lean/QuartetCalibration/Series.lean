module

public import QuartetCalibration.Block

@[expose] public section
namespace QuartetCalibration
open Finset

theorem sample_mean {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x) =
      truncated m (∑ x, p x * g x) := by
  simp only [distanceSample,mul_sum]
  rw [sum_comm,truncated,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [prefixTerm,← mul_div_assoc,← sum_div,partial_product p g hp,Fin.card_Iic]

theorem sample_bias (m : ℕ) (z q : ℝ) (hz : 0 ≤ z) (le : z ≤ q) (hq : q < 1) :
    |truncated m z - (-Real.log (1-z))| ≤ tailBound m q := by
  have e := Real.abs_log_sub_add_sum_range_le ((abs_of_nonneg hz).trans_lt (le.trans_lt hq)) m
  rw [abs_of_nonneg hz] at e
  rw [sub_neg_eq_add]
  exact e.trans (div_le_div₀ (pow_nonneg (hz.trans le) _) (pow_le_pow_left₀ hz le _)
    (by linarith) (by linarith))

theorem sample_second {X : Type*} [Fintype X] (p g : X → ℝ) (hp : IsLaw p)
    (m : ℕ) (hm : 0 < m) (r : ℝ) (hr : 0 < r) (cap : r < 1)
    (hSq : (∑ x, p x * g x ^ 2) ≤ r^2) :
    (∑ x : Fin m → X, productMass p x * distanceSample g x ^ 2) ≤
      (-Real.log (1-r))^2 := by
  let Z (x : Fin m → X) (i : Fin m) := prefixTerm g x i / ((i.val:ℝ)+1)
  let u (i : Fin m) := r^(i.val+1) / ((i.val:ℝ)+1)
  have hu (i) : 0 < u i := by unfold u; positivity
  have pos : 0 < ∑ i, u i := sum_pos (fun i _ => hu i) ⟨⟨0,hm⟩,mem_univ _⟩
  have bd : ∑ i, u i ≤ -Real.log (1-r) := by
    have e := Real.hasSum_pow_div_log_of_abs_lt_one
      ((abs_of_pos hr).trans_lt cap)
    unfold u
    rw [Fin.sum_univ_eq_sum_range (fun i => r^(i+1) / ((i:ℝ)+1)),← e.tsum_eq]
    exact e.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have second (i : Fin m) : (∑ x : Fin m → X, productMass p x * Z x i ^ 2) ≤ u i ^ 2 := by
    have h0 : 0 ≤ ∑ x, p x * g x ^ 2 :=
      sum_nonneg (fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _))
    have g2 (x : Fin m → X) : (prefixTerm g x i)^2 =
        ∏ j ∈ Iic i, (g (x j))^2 := by rw [prefixTerm,prod_pow]
    simp only [Z,u,div_pow,g2,← mul_div_assoc,← sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [partial_product p (fun x => (g x)^2) hp,Fin.card_Iic,← pow_mul,mul_comm _ 2,pow_mul]
    exact pow_le_pow_left₀ h0 hSq _
  have each (x : Fin m → X) :
      distanceSample g x ^ 2 ≤ (∑ i, Z x i ^ 2 / u i) * (∑ i, u i) :=
    (div_le_iff₀ pos).mp (sq_sum_div_le_sum_sq_div univ (Z x) (fun i _ => hu i))
  calc
    _ ≤ ∑ x : Fin m → X, productMass p x * ((∑ i, Z x i ^ 2 / u i) * (∑ i, u i)) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (each x) ((productLaw p hp m).1 x))
    _ ≤ (∑ i, u i)^2 := by
      simp only [← mul_assoc,← sum_mul]
      rw [sq (∑ i, u i)]
      apply mul_le_mul_of_nonneg_right _ pos.le
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      simp only [← mul_div_assoc,← sum_div]
      exact (div_le_iff₀ (hu i)).mpr (by simpa only [sq] using second i)
    _ ≤ _ := pow_le_pow_left₀ pos.le bd _

end QuartetCalibration
