import IndelSpectra.Probability

namespace IndelSpectra
noncomputable section
open scoped BigOperators

theorem fairBinomial_nonneg (n k : ℕ) : 0 ≤ fairBinomial n k := by
  unfold fairBinomial
  positivity

theorem fairBinomial_normalized (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), fairBinomial n k) = 1 := by
  unfold fairBinomial
  rw [← Finset.sum_div]
  have h : (∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)) = (2 : ℝ)^n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [h]
  exact div_self (by positivity)

theorem fairBinomial_mode (n k : ℕ) : fairBinomial n k ≤ fairBinomial n (n/2) := by
  unfold fairBinomial
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle k n) (by positivity)

/-- Exact successive ratio identity, including its zero boundary cases. -/
theorem fairBinomial_ratio (n k : ℕ) :
    fairBinomial n (k+1) * ((k+1 : ℕ) : ℝ) =
      fairBinomial n k * ((n-k : ℕ) : ℝ) := by
  unfold fairBinomial
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- A mass in any finite window lower-bounds the mode by its window size. -/
theorem window_mass_le_mode (n : ℕ) (t : Finset ℕ) :
    (∑ k ∈ t, fairBinomial n k) ≤ (t.card : ℝ)*fairBinomial n (n/2) := by
  calc
    _ ≤ ∑ _k ∈ t, fairBinomial n (n/2) := by
      exact Finset.sum_le_sum (fun k _ => fairBinomial_mode n k)
    _ = _ := by simp

/-- The elementary logarithmic estimate used for the central-binomial ratio. -/
theorem log_one_sub_lower {x : ℝ} (h0 : 0 ≤ x) (hhalf : x ≤ 1/2) :
    -2*x ≤ Real.log (1-x) := by
  have hpos : 0 < 1-x := by linarith
  have hId : (1-(1-x)⁻¹)*(1-x) = -x := by
    field_simp [ne_of_gt hpos]
    ring
  have hbound : -2*x ≤ 1-(1-x)⁻¹ := by
    apply le_of_mul_le_mul_right _ hpos
    rw [hId]
    have : 0 ≤ x*(1-2*x) := mul_nonneg h0 (by linarith)
    nlinarith
  exact hbound.trans (Real.one_sub_inv_le_log_of_pos hpos)

/-- Finite product version; no limiting approximation is used. -/
theorem product_one_sub_lower {ι : Type*} (t : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ t, 0 ≤ x i) (hxhalf : ∀ i ∈ t, x i ≤ 1/2) :
    Real.exp (-2 * ∑ i ∈ t, x i) ≤ ∏ i ∈ t, (1-x i) := by
  calc
    _ = ∏ i ∈ t, Real.exp (-2*x i) := by
      rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ i ∈ t, (1-x i) := by
      apply Finset.prod_le_prod₀
      · intro i hi; exact (Real.exp_pos _).le
      · intro i hi
        have h := Real.exp_le_exp.mpr (log_one_sub_lower (hx0 i hi) (hxhalf i hi))
        rwa [Real.exp_log (by linarith [hxhalf i hi])] at h

/-- Product lower bound for actual independent fair-binomial coordinates. -/
theorem coinKernel_lower {ι : Type*} [Fintype ι] (n r : ι → ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hlocal : ∀ j, c ≤ fairBinomial (n j) (r j)) :
    c^(Fintype.card ι) ≤ coinKernel n r := by
  unfold coinKernel
  calc
    _ = ∏ _j : ι, c := by simp
    _ ≤ _ := by
      exact Finset.prod_le_prod₀ (fun _ _ => hc) (fun j _ => hlocal j)

end
end IndelSpectra
