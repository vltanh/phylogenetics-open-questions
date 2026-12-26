import QuartetKmer.AllKDefs

/-! The two lowest coefficients suffice for the uniform all-k argument.
All finite sums remain the exact binomial source model. -/

noncomputable section
open scoped BigOperators
namespace QuartetKmer

private theorem polynomial_sum_zero (k : ℕ) (c : ℕ → ℝ) (hk : 0 < k) :
    (∑ j ∈ Finset.range k, c j * (0 : ℝ)^j) = c 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

private theorem polynomial_sum_deriv_zero (k : ℕ) (c : ℕ → ℝ) (hk : 1 < k) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range k, c j * x^j) (c 1) 0 := by
  have hd : HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range k, c j * x^j)
      (∑ j ∈ Finset.range k, c j * ((j : ℝ) * (0 : ℝ)^(j-1))) 0 := by
    exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j (0 : ℝ)).const_mul (c j))
  convert hd using 1
  rw [Finset.sum_eq_single 1]
  · simp
  · intro j _ hj
    rcases j with _ | j
    · simp
    rcases j with _ | j
    · exact (hj rfl).elim
    · simp
  · intro h
    exact (h (Finset.mem_range.mpr hk)).elim

theorem merCoefficient_zero (k : ℕ) : merCoefficient k 0 = 3*(k : ℝ) := by
  simp [merCoefficient, Nat.choose_one_right]
  ring

theorem merCoefficient_one (k : ℕ) :
    merCoefficient k 1 = (9/2 : ℝ)*(k : ℝ)*((k : ℝ)-1) := by
  simp only [merCoefficient, Nat.reduceAdd, Nat.cast_choose_two]
  ring

theorem merCoefficient_nonneg (k j : ℕ) : 0 ≤ merCoefficient k j := by
  unfold merCoefficient
  positivity

theorem slopeX_zero {k : ℕ} (hk : 0 < k) : slopeX k 0 = 3*(k : ℝ)/2 := by
  rw [slopeX, polynomial_sum_zero k _ hk, merCoefficient_zero]
  norm_num

theorem slopeS_zero {k : ℕ} (hk : 0 < k) : slopeS k 0 = -(3*(k : ℝ))/4 := by
  rw [slopeS, polynomial_sum_zero k _ hk, merCoefficient_zero]
  norm_num

theorem slopeX_hasDerivAt_zero {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (slopeX k) (3*(k : ℝ)*((k : ℝ)-1)) 0 := by
  have h := polynomial_sum_deriv_zero k
    (fun j => merCoefficient k j * (j+1 : ℝ) / (j+2 : ℝ)) (by omega)
  have hc : merCoefficient k 1 * (1+1 : ℝ) / (1+2 : ℝ) =
      3*(k : ℝ)*((k : ℝ)-1) := by rw [merCoefficient_one]; ring
  unfold slopeX
  simpa only [Nat.cast_one, hc] using h

theorem slopeS_hasDerivAt_zero {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (slopeS k) (-(k : ℝ)*((k : ℝ)-1)) 0 := by
  have h := polynomial_sum_deriv_zero k
    (fun j => -(merCoefficient k j * (j+1 : ℝ)) / (j+2 : ℝ)^2) (by omega)
  have hc : -(merCoefficient k 1 * (1+1 : ℝ)) / (1+2 : ℝ)^2 =
      -(k : ℝ)*((k : ℝ)-1) := by rw [merCoefficient_one]; ring
  unfold slopeS
  simpa only [Nat.cast_one, hc] using h

theorem slopeX_pos {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 0 ≤ x) :
    0 < slopeX k x := by
  have hterm : ∀ j ∈ Finset.range k,
      0 ≤ (merCoefficient k j * (j+1 : ℝ) / (j+2 : ℝ)) * x^j := by
    intro j _
    exact mul_nonneg
      (div_nonneg (mul_nonneg (merCoefficient_nonneg k j) (by positivity))
        (by positivity)) (pow_nonneg hx j)
  have hle := Finset.single_le_sum hterm (Finset.mem_range.mpr hk)
  have hcast : (0 : ℝ) < k := by exact_mod_cast hk
  have hfirst : 0 < (merCoefficient k 0 * (0+1 : ℝ) / (0+2 : ℝ)) * x^0 := by
    rw [merCoefficient_zero]
    positivity
  exact hfirst.trans_le hle

/-- The removable population tangent has positive first derivative for every k≥2. -/
theorem populationRatio_hasDerivAt {k : ℕ} (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  have hk0 : 0 < k := by omega
  have ha : slopeX k 0 ≠ 0 := ne_of_gt (slopeX_pos hk0 (by norm_num))
  have h := (slopeS_hasDerivAt_zero hk).div (slopeX_hasDerivAt_zero hk) ha
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk0)
  change HasDerivAt (fun x => slopeS k x / slopeX k x) (((k : ℝ)-1)/3) 0
  convert h using 1
  rw [slopeX_zero hk0, slopeS_zero hk0]
  field_simp [hkR]
  <;> ring

theorem populationRatio_derivative_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < ((k : ℝ)-1)/3 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

theorem populationRatio_zero {k : ℕ} (hk : 0 < k) :
    populationRatio k 0 = -(1/2 : ℝ) := by
  rw [populationRatio, slopeS_zero hk, slopeX_zero hk]
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk)
  field_simp [hkR]
  <;> ring

theorem merSignal_two (s x : ℝ) : merSignal 2 s x = signal s x := by
  norm_num [merSignal, merCoefficient, Finset.sum_range_succ, signal]

end QuartetKmer
