module

public import ContinuousLikelihood.Frequencies
public import ContinuousLikelihood.Inequalities

@[expose] public noncomputable section

namespace ContinuousLikelihood

open Finset

private theorem tally_weighted_sum {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (x : Fin k → Ω) (f : Ω → ℝ) :
    ∑ y, tally x y * f y = ∑ i, f (x i) := by
  unfold tally
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

private theorem residual_term {k q : ℝ} (hk : 0 < k) (hq : 0 < q) (N t : ℝ) :
    N * t ≤ k * (q * t) + (N - k * q) ^ 2 / q / k + k / 4 * (q * t ^ 2) := by
  field_simp
  linarith only [sq_nonneg (2 * (N - k * q) - k * q * t)]

private theorem ratio_moments {Ω : Type} [Fintype Ω] (q z a : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (ha : ∀ y, 0 ≤ a y)
    (hsq : ∀ y, a y ^ 2 * q y = z y) :
    (∑ y, q y * (a y - 1)) = affinity q z - 1 ∧
    (∑ y, q y * (a y - 1) ^ 2) = 2 * (1 - affinity q z) := by
  have mean : ∑ y, q y * a y = affinity q z := by
    refine sum_congr rfl fun y _ => ?_
    rw [← hsq y, show q y * (a y ^ 2 * q y) = (q y * a y) ^ 2 by ring,
      Real.sqrt_sq (mul_nonneg (hq.1 y) (ha y))]
  constructor
  · simp_rw [mul_sub, mul_one, sum_sub_distrib, mean, hq.2]
  · have term (y : Ω) : q y * (a y - 1) ^ 2 = z y - 2 * (q y * a y) + q y := by
      rw [← hsq y]
      ring
    simp_rw [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, mean, hz.2, hq.2]
    ring

private theorem ratio_sum {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q z a : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (hpos : ∀ y, 0 < q y)
    (ha : ∀ y, 0 ≤ a y) (hsq : ∀ y, a y ^ 2 * q y = z y) (hk : 0 < k) (x : Fin k → Ω) :
    ∑ i, (a (x i) - 1) ≤ residual q x / k - k * tv q z ^ 2 / 4 := by
  obtain ⟨mean, second⟩ := ratio_moments q z a hq hz ha hsq
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  calc
    _ = ∑ y, tally x y * (a y - 1) := (tally_weighted_sum x (fun y => a y - 1)).symm
    _ ≤ ∑ y, (k * (q y * (a y - 1)) + (tally x y - k * q y) ^ 2 / q y / k +
        (k : ℝ) / 4 * (q y * (a y - 1) ^ 2)) :=
      sum_le_sum fun y _ => residual_term hk' (hpos y) _ _
    _ = k * (affinity q z - 1) + residual q x / k + (k : ℝ) / 4 * (2 * (1 - affinity q z)) := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_div, ← mul_sum, mean, second]
      rfl
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left (affinity_deficit q z hq hz) hk'.le]

/-- A single residual bound controls every likelihood far from the reference law.  Paper `lem:local`. -/
theorem residual_ratio {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ} (q z : Law Ω)
    (hq : ProbabilityLaw q) (hz : ProbabilityLaw z) (hpos : ∀ y, 0 < q y)
    (hk : 0 < k) (x : Fin k → Ω) :
    likelihood z x ≤ Real.exp (2 * residual q x / k - k * tv q z ^ 2 / 2) * likelihood q x := by
  let a (y : Ω) := Real.sqrt (z y / q y)
  have ha (y : Ω) : 0 ≤ a y := Real.sqrt_nonneg _
  have hsq (y : Ω) : a y ^ 2 * q y = z y := by
    unfold a
    rw [Real.sq_sqrt (div_nonneg (hz.1 y) (hq.1 y)), div_mul_cancel₀ _ (hpos y).ne']
  have hexp (y : Ω) : a y ≤ Real.exp (a y - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (a y - 1)
  have bound : ∏ i, a (x i) ≤ Real.exp (residual q x / k - k * tv q z ^ 2 / 4) := by
    calc
      _ ≤ ∏ i, Real.exp (a (x i) - 1) :=
        prod_le_prod₀ (fun _ _ => ha _) (fun _ _ => hexp _)
      _ = Real.exp (∑ i, (a (x i) - 1)) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (ratio_sum q z a hq hz hpos ha hsq hk x)
  calc
    likelihood z x = (∏ i, a (x i)) ^ 2 * likelihood q x := by
      unfold likelihood
      rw [← prod_pow, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => (hsq (x i)).symm
    _ ≤ Real.exp (residual q x / k - k * tv q z ^ 2 / 4) ^ 2 * likelihood q x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (prod_nonneg fun _ _ => ha _) bound 2)
        (prod_nonneg fun _ _ => hq.1 _)
    _ = _ := by
      rw [sq, ← Real.exp_add]
      congr 2
      ring

end ContinuousLikelihood
