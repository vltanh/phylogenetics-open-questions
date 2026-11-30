import GTRScore.Defs

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace GTRScore

/-- The finite product derivative used in Proposition 2(a). -/
theorem product_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℝ) (d : ι → ℝ) (x : ℝ)
    (hf : ∀ i ∈ s, HasDerivAt (f i) (d i) x) :
    HasDerivAt (fun y => ∏ i ∈ s, f i y)
      (productSlope s (fun i => f i x) d) x := by
  simpa [productSlope, smul_eq_mul, mul_comm] using
    HasDerivAt.fun_finsetProd hf

/-- Proposition 2(a): products add coordinate score budgets, including
when some factors vanish. The slope is the ordinary product-rule sum. -/
theorem product_score_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p d B : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hB : ∀ i ∈ s, 0 ≤ B i)
    (hd : ∀ i ∈ s, |d i| ≤ B i * p i) :
    |productSlope s p d| ≤ (∑ i ∈ s, B i) * ∏ i ∈ s, p i := by
  unfold productSlope
  calc
    |∑ i ∈ s, d i * ∏ j ∈ s.erase i, p j|
        ≤ ∑ i ∈ s, |d i * ∏ j ∈ s.erase i, p j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, B i * ∏ j ∈ s, p j := by
      apply Finset.sum_le_sum
      intro i hi
      have hpE : 0 ≤ ∏ j ∈ s.erase i, p j :=
        Finset.prod_nonneg fun j hj => hp j (Finset.mem_of_mem_erase hj)
      rw [abs_mul, abs_of_nonneg hpE]
      calc
        |d i| * (∏ j ∈ s.erase i, p j)
            ≤ (B i * p i) * (∏ j ∈ s.erase i, p j) :=
          mul_le_mul_of_nonneg_right (hd i hi) hpE
        _ = B i * ∏ j ∈ s, p j := by
          rw [mul_assoc, s.mul_prod_erase p hi]
    _ = (∑ i ∈ s, B i) * ∏ i ∈ s, p i := by
      rw [Finset.sum_mul]

/-- The alignment-length specialization of Proposition 2(a). -/
theorem product_constant_bound {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p d : ι → ℝ) (B : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hB : 0 ≤ B)
    (hd : ∀ i ∈ s, |d i| ≤ B * p i) :
    |productSlope s p d| ≤ ((s.card : ℝ) * B) * ∏ i ∈ s, p i := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    product_score_bound s p d (fun _ => B) hp
    (fun _ _ => hB) hd

/-- Proposition 2(b): nonnegative latent-state weights preserve a common
coordinate score budget. No normalization of the weights is required. -/
theorem mixture_score_bound {ι : Type*} (s : Finset ι)
    (c p d : ι → ℝ) (B : ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hd : ∀ i ∈ s, |d i| ≤ B * p i) :
    |mixtureSlope s c d| ≤ B * mixtureMass s c p := by
  unfold mixtureSlope mixtureMass
  calc
    |∑ i ∈ s, c i * d i| ≤ ∑ i ∈ s, |c i * d i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, B * (c i * p i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hc i hi)]
      calc
        c i * |d i| ≤ c i * (B * p i) :=
          mul_le_mul_of_nonneg_left (hd i hi) (hc i hi)
        _ = B * (c i * p i) := by ring
    _ = B * ∑ i ∈ s, c i * p i := by rw [Finset.mul_sum]

/-- Proposition 2(c): arbitrary positive measures preserve the bound.
Differentiation under the integral is a separate analytic interpretation,
not an assumption silently made by this inequality. -/
theorem integral_score_bound {Ω : Type*} [MeasurableSpace Ω]
    (mu : Measure Ω) (p d : Ω → ℝ) (B : ℝ)
    (hp : Integrable p mu) (hd : Integrable d mu)
    (hbound : ∀ᵐ z ∂mu, |d z| ≤ B * p z) :
    |∫ z, d z ∂mu| ≤ B * ∫ z, p z ∂mu := by
  calc
    |∫ z, d z ∂mu| ≤ ∫ z, |d z| ∂mu :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z, B * p z ∂mu := integral_mono_ae hd.abs (hp.const_mul B) hbound
    _ = B * ∫ z, p z ∂mu := integral_const_mul B p

/-- A positive likelihood turns the division-free certificate into the
usual log-likelihood score bound. -/
theorem normalized_score_bound (p d B : ℝ) (hp : 0 < p)
    (h : |d| ≤ B * p) : |d / p| ≤ B := by
  rw [abs_div, abs_of_pos hp]
  exact (div_le_iff₀ hp).2 h

end GTRScore
