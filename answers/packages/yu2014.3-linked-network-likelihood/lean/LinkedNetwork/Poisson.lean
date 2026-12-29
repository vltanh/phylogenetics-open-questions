module

public import LinkedNetwork.Law

set_option autoImplicit false

@[expose] public section

namespace LinkedNetwork
noncomputable section
open Finset
open scoped Classical

open Filter Topology

variable {α : Type} {K : Op α} {F : α → ℝ} {x : ℝ}

lemma exp_sum (x : ℝ) : HasSum (coeff x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma coeff_nonneg (hx : 0 ≤ x) (n : ℕ) : 0 ≤ coeff x n := by
  unfold coeff
  positivity

lemma start_positive (hx : 0 ≤ x) (n : ℕ) :
    0 < ∑ i ∈ range (n+1), coeff x i := by
  exact sum_pos' (fun k _ => coeff_nonneg hx k)
    ⟨0, by simp, by simp [coeff]⟩

lemma truncated_law (hx : 0 ≤ x) (hK : Law K) (n : ℕ) : Law (truncated x K n) where
  mono h s := div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((hK.iter i).mono h s) (coeff_nonneg hx i))
    (start_positive hx n).le
  const a s := by
    unfold truncated
    simp only [(hK.iter _).const, ← Finset.sum_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ (start_positive hx n).ne']
  add A B s := by simp only [truncated, (hK.iter _).add, mul_add, sum_add_distrib, add_div]

/-- `lem:tail` The normalized Poisson tail from k onward is bounded by its unnormalized k term. -/
theorem Proof.poisson_tail {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.exp x - ∑ i ∈ range k, coeff x i ≤ coeff x k * Real.exp x := by
  have h := exp_sum x
  have a : ∀ i, coeff x (i+k) ≤ coeff x k * coeff x i := by
    intro i
    unfold coeff
    rw [mul_comm (x^k / _), div_mul_div_comm, pow_add]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i k)
  have b := Summable.tsum_le_tsum a ((summable_nat_add_iff k).mpr h.summable)
    (h.summable.mul_left (coeff x k))
  rw [tsum_mul_left, h.tsum_eq] at b
  have e := h.summable.sum_add_tsum_nat_add k
  rw [h.tsum_eq] at e
  linarith

lemma edge_range (hx : 0 ≤ x) (hK : Law K) (hF : unitPay F) :
    unitPay (series x K F) := by
  intro s
  have a : ∀ k, 0 ≤ coeff x k * steps K k F s := fun k =>
    mul_nonneg (coeff_nonneg hx k) (((hK.iter k).unit hF) s).1
  have b : ∀ k, coeff x k * steps K k F s ≤ coeff x k := fun k =>
    mul_le_of_le_one_right (coeff_nonneg hx k) (((hK.iter k).unit hF) s).2
  refine ⟨div_nonneg (tsum_nonneg a) (Real.exp_pos _).le, (div_le_one (Real.exp_pos x)).mpr ?_⟩
  have h := exp_sum x
  exact (Summable.tsum_le_tsum b (h.summable.of_nonneg_of_le a b) h.summable).trans_eq h.tsum_eq

/-- `thm:edge` Conditional Poisson averaging gives a finite law with a factorial error bound. -/
theorem Proof.edge {α : Type} {K : Op α} {F : α → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hK : Law K) (hF : unitPay F) (n : ℕ) :
    Law (truncated x K n) ∧ unitPay (series x K F) ∧
    ∀ s, |series x K F s - truncated x K n F s| ≤ coeff x (n+1) := by
  have ht := truncated_law hx hK n
  refine ⟨ht, edge_range hx hK hF, fun s => ?_⟩
  let f k := coeff x k * steps K k F s
  have a : ∀ k, 0 ≤ f k := fun k =>
    mul_nonneg (coeff_nonneg hx k) (((hK.iter k).unit hF) s).1
  have b : ∀ k, f k ≤ coeff x k := fun k =>
    mul_le_of_le_one_right (coeff_nonneg hx k) (((hK.iter k).unit hF) s).2
  have h := exp_sum x
  have hf := h.summable.of_nonneg_of_le a b
  let m := n+1
  let y := truncated x K n F s
  have hy : y ∈ Set.Icc (0:ℝ) 1 := (ht.unit hF) s
  have he : y * ∑ k ∈ range m, coeff x k = ∑ k ∈ range m, f k :=
    div_mul_cancel₀ _ (start_positive hx n).ne'
  have c := hf.sum_add_tsum_nat_add m
  have d := h.summable.sum_add_tsum_nat_add m
  rw [h.tsum_eq] at d
  have g : (∑' k, f (k+m)) ≤ ∑' k, coeff x (k+m) := by
    exact Summable.tsum_le_tsum (fun k => b (k+m))
      ((summable_nat_add_iff m).mpr hf) ((summable_nat_add_iff m).mpr h.summable)
  have ga : 0 ≤ ∑' k, f (k+m) := tsum_nonneg (fun k => a _)
  have gy := mul_le_of_le_one_left (ga.trans g) hy.2
  have gy' := mul_nonneg hy.1 (ga.trans g)
  have ge : y * Real.exp x = (∑ k ∈ range m, f k) + y * ∑' k, coeff x (k+m) := by
    rw [← d, mul_add, he]
  change |(∑' k, f k) / Real.exp x - y| ≤ coeff x m
  rw [div_sub' (Real.exp_pos _).ne', mul_comm (Real.exp x) y, abs_div, abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _)]
  have tail := Proof.poisson_tail hx m
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma coeff_zero (x : ℝ) :
    Tendsto (fun n : ℕ => coeff x (n+1)) atTop (𝓝 0) :=
  (exp_sum x).summable.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)

end
end LinkedNetwork
