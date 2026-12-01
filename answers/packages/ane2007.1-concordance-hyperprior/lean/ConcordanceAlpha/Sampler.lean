import ConcordanceAlpha.Propriety

namespace ConcordanceAlpha

open MeasureTheory Set

/-- Each locus contributes an independent binary table indicator, including repeated topologies. -/
theorem table_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (j : ι → ℕ) (a : ℝ) :
    (∏ i, (a * p i + j i)) =
      ∑ S : Finset ι, a ^ S.card * (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, (j i : ℝ)) := by
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem bernoulli_factor (a p : ℝ) (j : ℕ) (z : ℝ) (ha : 0 < a) (hp : 0 < p) :
    ((j : ℝ) + a * p * z) / (a * p + j) =
      (1 - a * p / (a * p + j)) + (a * p / (a * p + j)) * z := by
  have hd : a * p + (j : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  <;> ring

/-- The prior h(a)=(1+a)^(-2) is a Gamma-rate mixture, with no improper mixing distribution. -/
theorem concordance_prior_mixture (a : ℝ) (ha : 0 < a) :
    (∫ v : ℝ in Ioi 0, v * Real.exp (-((1 + a) * v))) = (1 / (1 + a)) ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := 2) (r := 1 + a) (by norm_num) (by linarith)
  norm_num [Real.rpow_natCast, Real.Gamma_two] at h
  simpa [one_div, inv_pow] using h

/-- The concentration conditional is Gamma(k+1, v-log u). -/
theorem concentration_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * v * (1 - u) ^ m * Real.exp (-v - Real.log u)) *
        gammaKernel a k (v - Real.log u) := by
  unfold augmentedKernel gammaKernel
  rw [show -v * (1 + a) + (a - 1) * Real.log u =
      (-v - Real.log u) + (-((v - Real.log u) * a)) by ring,
    Real.exp_add]
  ring

/-- The mixing-rate conditional is Gamma(2,1+a). -/
theorem rate_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * (1 - u) ^ m * Real.exp ((a - 1) * Real.log u)) *
        gammaKernel v 1 (1 + a) := by
  unfold augmentedKernel gammaKernel
  rw [show -v * (1 + a) = -((1 + a) * v) by ring, Real.exp_add]
  simp only [pow_one]
  ring

/-- The beta-auxiliary conditional is Beta(a,m+1). -/
theorem beta_conditional (c a v u : ℝ) (k m : ℕ) :
    augmentedKernel c a v u k m =
      (c * a ^ k * v * Real.exp (-v * (1 + a))) * betaKernel u a m := by
  unfold augmentedKernel betaKernel
  rw [Real.exp_add]
  ring

theorem conditional_rates_positive (a v u : ℝ) (ha : 0 < a) (hv : 0 < v)
    (hu : 0 < u) (hu1 : u < 1) : 0 < v - Real.log u ∧ 0 < 1 + a := by
  have hlog := Real.log_neg hu hu1
  constructor <;> linarith

end ConcordanceAlpha
