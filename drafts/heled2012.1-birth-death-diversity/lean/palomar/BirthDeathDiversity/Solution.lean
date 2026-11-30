module

public import BirthDeathDiversity.Strict
public import BirthDeathDiversity.GridRate

@[expose] public section

namespace BirthDeathDiversityChallenge
open BirthDeathDiversity
open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators

theorem pairRankMass_eq_weight {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    pairRankMass n k = pairRankWeight n k := by
  exact BirthDeathDiversity.pairRankMass_eq_weight hk hkn

theorem pairRankWeight_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 2 n, pairRankWeight n k) = 1 := by
  exact BirthDeathDiversity.pairRankWeight_sum hn

theorem supercritical_cdf_inverse {birth death u : ℝ} (hb : 0 < birth)
    (hd : death < birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    supercriticalCDF birth death (supercriticalQuantile birth death u) = u := by
  exact BirthDeathDiversity.supercritical_cdf_inverse hb hd hu

theorem critical_cdf_inverse {birth u : ℝ} (hb : 0 < birth)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    criticalCDF birth (criticalQuantile birth u) = u := by
  exact BirthDeathDiversity.critical_cdf_inverse hb hu

theorem supercritical_laplace_kernel {birth death s u : ℝ} (hb : 0 < birth)
    (hd : death < birth) (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.exp (-s * supercriticalQuantile birth death u) =
      (((1 - u) / (1 - (death / birth) * u)) ^ (s / (birth - death)) : ℝ) := by
  exact BirthDeathDiversity.supercritical_laplace_kernel hb hd hu

theorem yule_quantile {birth u : ℝ} (hb : 0 < birth)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    birthDeathQuantile birth 0 u = -Real.log (1 - u) / birth := by
  exact BirthDeathDiversity.yule_quantile hb hu

theorem conditional_dissimilarity_formula {N s : ℝ} (hN : 0 < N)
    (hs : 0 ≤ s) (divergence : ℝ) :
    conditionalDissimilarity N s divergence =
      (3 / 4 : ℝ) * (1 - Real.exp (-s * divergence) / (1 + s * N)) := by
  exact BirthDeathDiversity.conditional_dissimilarity_formula hN hs divergence

theorem supercritical_asd_formula {n : ℕ} (hn : 2 ≤ n)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death < birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth death N s =
      (3 / 4 : ℝ) * (1 - supercriticalFormula n birth death s / (1 + s * N)) := by
  exact BirthDeathDiversity.supercritical_asd_formula hn hb hd hN hs

theorem critical_asd_formula {n : ℕ} (hn : 2 ≤ n)
    {birth N s : ℝ} (hb : 0 < birth) (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth birth N s =
      (3 / 4 : ℝ) * (1 - criticalFormula n birth s / (1 + s * N)) := by
  exact BirthDeathDiversity.critical_asd_formula hn hb hN hs

theorem quantile_integral_representation {birth death u : ℝ} (hb : 0 < birth)
    (hd : death ≤ birth) (hu : u ∈ Ico (0 : ℝ) 1) :
    birthDeathQuantile birth death u =
      ∫ v in (0 : ℝ)..u, 1 / ((1 - v) * (birth - death * v)) := by
  exact BirthDeathDiversity.quantile_integral_representation hb hd hu

theorem asd_monotone_extinction {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h12 : death₁ ≤ death₂) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 ≤ s) :
    birthDeathASD n birth death₁ N s ≤ birthDeathASD n birth death₂ N s := by
  exact BirthDeathDiversity.asd_monotone_extinction hn hb h12 h2 hN hs

theorem asd_strict_extinction {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h12 : death₁ < death₂) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 < s) :
    birthDeathASD n birth death₁ N s < birthDeathASD n birth death₂ N s := by
  exact BirthDeathDiversity.asd_strict_extinction hn hb h12 h2 hN hs

theorem extinction_identifiable {n : ℕ} (hn : 2 ≤ n)
    {birth death₁ death₂ N s : ℝ} (hb : 0 < birth)
    (h1 : death₁ ≤ birth) (h2 : death₂ ≤ birth) (hN : 0 < N) (hs : 0 < s)
    (heq : birthDeathASD n birth death₁ N s = birthDeathASD n birth death₂ N s) :
    death₁ = death₂ := by
  exact BirthDeathDiversity.extinction_identifiable hn hb h1 h2 hN hs heq

theorem laplace_grid_enclosure {n m : ℕ} (hm : 0 < m)
    {birth death s : ℝ} (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    laplaceLower n m birth death s ≤ pairLaplace n birth death s ∧
      pairLaplace n birth death s ≤ laplaceUpper n m birth death s ∧
      laplaceUpper n m birth death s - laplaceLower n m birth death s ≤
        laplaceGridBound n m := by
  exact BirthDeathDiversity.laplace_grid_enclosure (n := n) (m := m) (birth := birth) (death := death) (s := s) hm hb hd hs

theorem asd_grid_enclosure {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death ≤ birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    asdLower n m birth death N s ≤ birthDeathASD n birth death N s ∧
      birthDeathASD n birth death N s ≤ asdUpper n m birth death N s ∧
      asdUpper n m birth death N s - asdLower n m birth death N s ≤
        (3 / 4 : ℝ) * laplaceGridBound n m / (1 + s * N) := by
  exact BirthDeathDiversity.asd_grid_enclosure (n := n) (m := m) (birth := birth) (death := death) (N := N) (s := s) hn hm hb hd hN hs

theorem rank_beta_cell_formula {n k : ℕ} (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (rankAgeMeasure n k).real (Ioc a b) =
      betaCellMassFormula (n - k) (k - 1) a b := by
  exact BirthDeathDiversity.rank_beta_cell_formula (n := n) (k := k) (a := a) (b := b) hk ha hab hb

theorem uniform_rank_bin_formula {n k m i : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    (hi : i < m) :
    binMass (rankAgeMeasure n k) (uniformCut m) i =
      betaCellMassFormula (n - k) (k - 1) (uniformCut m i) (uniformCut m (i + 1)) := by
  exact BirthDeathDiversity.uniform_rank_bin_formula (n := n) (k := k) (m := m) (i := i) hk hm hi

theorem laplaceGridBound_le {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) :
    laplaceGridBound n m ≤ (n : ℝ) / m := by
  exact BirthDeathDiversity.laplaceGridBound_le (n := n) (m := m) hn hm

theorem asd_grid_width_rate {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death ≤ birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    asdUpper n m birth death N s - asdLower n m birth death N s ≤
      (3 * (n : ℝ)) / (4 * (m : ℝ) * (1 + s * N)) := by
  exact BirthDeathDiversity.asd_grid_width_rate (n := n) (m := m) (birth := birth) (death := death) (N := N) (s := s) hn hm hb hd hN hs

end BirthDeathDiversityChallenge
