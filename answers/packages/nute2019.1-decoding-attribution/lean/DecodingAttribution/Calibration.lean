module
public import DecodingAttribution.Defs

@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory
namespace DecodingAttribution

theorem gap_swap {m : ℕ} (A R : Alignment m) :
    precision A R - «recall» A R = -(precision R A - «recall» R A) := by
  simp only [precision, «recall», Finset.inter_comm (pairs R)]
  ring

theorem gap_bounds {m : ℕ} (A R : Alignment m) :
    -1 ≤ precision A R - «recall» A R ∧ precision A R - «recall» A R ≤ 1 := by
  have frac (a b : ℕ) (h : a ≤ b) : 0 ≤ (a : ℚ)/b ∧ (a : ℚ)/b ≤ 1 := by
    by_cases hb : b = 0
    · simp [hb]
    exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by simpa using (Nat.cast_le.mpr h : (a : ℚ) ≤ b))⟩
  have hp := frac _ _ (Finset.card_le_card (Finset.inter_subset_left (s₁ := pairs A) (s₂ := pairs R)))
  have hr := frac _ _ (Finset.card_le_card (Finset.inter_subset_right (s₁ := pairs A) (s₂ := pairs R)))
  unfold precision «recall»
  constructor <;> linarith

theorem gap_exchange {ι : Type} [Fintype ι] {m : ℕ} (A : ι → Alignment m)
    (mass : ι → ι → ℝ) (symm : ∀ i j, mass i j = mass j i) :
    ∑ i, ∑ j, mass i j * ((precision (A i) (A j) - «recall» (A i) (A j) : ℚ) : ℝ) = 0 := by
  let f : ι → ι → ℝ := fun i j =>
    mass i j * ((precision (A i) (A j) - «recall» (A i) (A j) : ℚ) : ℝ)
  have h (i j : ι) : f i j = -f j i := by
    unfold f
    rw [gap_swap, symm i j, Rat.cast_neg, mul_neg]
  change ∑ i, ∑ j, f i j = 0
  have e : (∑ i, ∑ j, f i j) = -∑ i, ∑ j, f i j := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h _ _
  linarith

theorem gap_tail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (X : Fin n → Ω → ℝ)
    (indep : iIndepFun X μ) (meas : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-1) 1)
    (center : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (report : Ω → ℝ) (d b : ℝ) (hdb : b ≤ d) :
    μ.real {ω | d ≤ report ω ∧ report ω - (∑ i, X i ω) / n ≤ b} ≤
      Real.exp (-(n : ℝ)*(d-b)^2/2) := by
  have sub (i : Fin n) : HasSubgaussianMGF (X i) 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (meas i) (bounded i) (center i)
    convert h using 1
    norm_num
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) (c := fun _ => 1) indep (fun i _ => sub i)
    (mul_nonneg hp.le (sub_nonneg.mpr hdb))
  apply le_trans _ (h.trans_eq ?_)
  · refine measureReal_mono ?_
    intro ω hω
    change (n : ℝ) * (d-b) ≤ ∑ i, X i ω
    rw [mul_comm, ← le_div_iff₀ hp]
    linarith [hω.1,hω.2]
  · simp
    field_simp

theorem benchmark_bound :
    Real.exp (-(1192 : ℝ)*((0.12 : ℝ)-0.045)^2/2) < 1/25 := by
  rw [show -(1192 : ℝ)*((0.12 : ℝ)-0.045)^2/2 = -((↑(3 : ℕ) : ℝ)*1+0.3525) by norm_num,
    Real.exp_neg, Real.exp_add, Real.exp_natCast_mul, inv_eq_one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have h := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 0.3525)
    (by positivity : 0 ≤ Real.exp 1 ^ 3)]

end DecodingAttribution
