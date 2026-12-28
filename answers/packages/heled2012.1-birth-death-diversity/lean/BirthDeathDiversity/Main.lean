module

public import BirthDeathDiversity.Rank
public import BirthDeathDiversity.Quantile
public import BirthDeathDiversity.Waiting
public import BirthDeathDiversity.AgeLaw

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators

theorem birth_death_asd_formula {n : ℕ} (hn : 2 ≤ n)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death ≤ birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth death N s =
      (3 / 4 : ℝ) * (1 - pairLaplace n birth death s / (1 + s * N)) := by
  have hcomponent (k : ℕ) (hk : k ∈ Finset.Icc 2 n) :
      (∫ u, conditionalDissimilarity N s (birthDeathQuantile birth death u)
        ∂rankAgeMeasure n k) =
      (3 / 4 : ℝ) * (1 -
        (∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k) /
          (1 + s * N)) := by
    have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    letI := rankAgeMeasure_probability n k hk1
    simp_rw [conditional_dissimilarity_formula hN hs]
    rw [integral_const_mul, integral_sub (integrable_const _)
      ((laplace_kernel_integrable hk1 hb hd hs).div_const _), integral_div]
    simp
  let ell : ℕ → ℝ := fun k =>
    ∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k
  unfold birthDeathASD pairLaplace
  change (∑ k ∈ Finset.Icc 2 n, pairRankWeight n k *
    ∫ u, conditionalDissimilarity N s (birthDeathQuantile birth death u) ∂rankAgeMeasure n k) =
    (3 / 4 : ℝ) * (1 - (∑ k ∈ Finset.Icc 2 n, pairRankWeight n k * ell k) / (1 + s * N))
  calc
    _ = ∑ k ∈ Finset.Icc 2 n, pairRankWeight n k * ((3 / 4 : ℝ) * (1 - ell k / (1 + s * N))) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hcomponent k hk]
    _ = ∑ k ∈ Finset.Icc 2 n,
        ((3 / 4 : ℝ) * pairRankWeight n k -
          ((3 / 4 : ℝ) / (1 + s * N)) * (pairRankWeight n k * ell k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, pairRankWeight_sum hn]
      ring

theorem supercritical_laplace_formula {n : ℕ}
    {birth death s : ℝ} (hb : 0 < birth) (hd : death < birth) :
    pairLaplace n birth death s = supercriticalFormula n birth death s := by
  unfold pairLaplace supercriticalFormula
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [rank_age_integral n k hk1]
  unfold eulerIntegral
  have heq : (∫ u in Ioo (0 : ℝ) 1,
      u ^ (n - k) * (1 - u) ^ (k - 1) * Real.exp (-s * birthDeathQuantile birth death u)) =
      ∫ u in Ioo (0 : ℝ) 1,
        u ^ (n - k) * (1 - u) ^ (k - 1) *
          (((1 - u) / (1 - death / birth * u)) ^ (s / (birth - death)) : ℝ) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    unfold birthDeathQuantile
    simp only [if_neg (ne_of_lt hd)]
    rw [supercritical_laplace_kernel hb hd hu]
  rw [heq]
  ring

theorem critical_laplace_formula (n : ℕ) (birth s : ℝ) :
    pairLaplace n birth birth s = criticalFormula n birth s := by
  unfold pairLaplace criticalFormula
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [rank_age_integral n k hk1]
  simp [birthDeathQuantile, criticalIntegral]
  ring

theorem supercritical_asd_formula {n : ℕ} (hn : 2 ≤ n)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death < birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth death N s =
      (3 / 4 : ℝ) * (1 - supercriticalFormula n birth death s / (1 + s * N)) := by
  rw [birth_death_asd_formula hn hb hd.le hN hs, supercritical_laplace_formula hb hd]

theorem critical_asd_formula {n : ℕ} (hn : 2 ≤ n)
    {birth N s : ℝ} (hb : 0 < birth) (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth birth N s =
      (3 / 4 : ℝ) * (1 - criticalFormula n birth s / (1 + s * N)) := by
  rw [birth_death_asd_formula hn hb le_rfl hN hs, critical_laplace_formula]

end BirthDeathDiversity
