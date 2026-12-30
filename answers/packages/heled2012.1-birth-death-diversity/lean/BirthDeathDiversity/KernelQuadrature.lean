module

public import BirthDeathDiversity.KernelQuadratureDefs
public import BirthDeathDiversity.Quadrature
public import BirthDeathDiversity.Monotonicity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section

namespace BirthDeathDiversity

open MeasureTheory Set
open scoped BigOperators

theorem quantile_monotone_unit {birth death : ℝ} (hb : 0 < birth) (hd : death ≤ birth) :
    MonotoneOn (birthDeathQuantile birth death) (Ico (0 : ℝ) 1) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0 : ℝ) 1)
  · intro u hu
    exact (quantile_hasDerivAt hb hd hu.1 hu.2).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := interior_subset hu
    exact (quantile_hasDerivAt hb hd hu'.1 hu'.2).hasDerivWithinAt
  · intro u hu
    have hu' : u ∈ Ico (0 : ℝ) 1 := interior_subset hu
    have hprod := mul_pos hb (sub_pos.mpr hu'.2)
    have hnum : 0 < birth - death * u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hd) hu'.1]
    exact div_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hu'.2.le) hnum.le)

theorem closedLaplaceKernel_nonneg (birth death s u : ℝ) :
    0 ≤ closedLaplaceKernel birth death s u := by
  unfold closedLaplaceKernel
  split_ifs <;> positivity

theorem closedLaplaceKernel_zero {birth death s : ℝ} (hb : 0 < birth) :
    closedLaplaceKernel birth death s 0 = 1 := by
  simp [closedLaplaceKernel, birthDeathQuantile_zero hb]

theorem closedLaplaceKernel_antitone {birth death s : ℝ}
    (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    AntitoneOn (closedLaplaceKernel birth death s) (Icc (0 : ℝ) 1) := by
  by_cases hs0 : s = 0
  · subst s
    intro x _ y _ _
    simp [closedLaplaceKernel]
  · intro x hx y hy hxy
    by_cases hy1 : y = 1
    · subst y
      simpa [closedLaplaceKernel, hs0] using
        closedLaplaceKernel_nonneg birth death s x
    · have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
      have hx1 : x ≠ 1 := ne_of_lt (lt_of_le_of_lt hxy hylt)
      simp only [closedLaplaceKernel, if_neg hx1, if_neg hy1]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left
        (quantile_monotone_unit hb hd ⟨hx.1, lt_of_le_of_lt hxy hylt⟩ ⟨hy.1, hylt⟩ hxy)
        (neg_nonpos.mpr hs)

theorem closedLaplaceKernel_ae (n k : ℕ) (birth death s : ℝ) :
    closedLaplaceKernel birth death s =ᵐ[rankAgeMeasure n k]
      (fun u => Real.exp (-s * birthDeathQuantile birth death u)) := by
  filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
  simp only [closedLaplaceKernel, if_neg (ne_of_lt hu.2)]

theorem uniformCut_monotone (m : ℕ) : Monotone (uniformCut m) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg m)

theorem rank_laplace_grid_enclosure {n k m : ℕ} (hk : 1 ≤ k) (hm : 0 < m)
    {birth death s : ℝ} (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    lowerQuadrature (rankAgeMeasure n k) (uniformCut m) m
        (closedLaplaceKernel birth death s) ≤
      ∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k ∧
    (∫ u, Real.exp (-s * birthDeathQuantile birth death u) ∂rankAgeMeasure n k) ≤
      upperQuadrature (rankAgeMeasure n k) (uniformCut m) m
        (closedLaplaceKernel birth death s) ∧
    upperQuadrature (rankAgeMeasure n k) (uniformCut m) m
        (closedLaplaceKernel birth death s) -
      lowerQuadrature (rankAgeMeasure n k) (uniformCut m) m
        (closedLaplaceKernel birth death s) ≤
      maxBinMass (rankAgeMeasure n k) (uniformCut m) m := by
  letI := rankAgeMeasure_probability n k hk
  have h0 : uniformCut m 0 = 0 := by simp [uniformCut]
  have h1 : uniformCut m m = 1 := by
    simp [uniformCut, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)]
  have hae := closedLaplaceKernel_ae n k birth death s
  have hint := (laplace_kernel_integrable (n := n) hk hb hd hs).congr hae.symm
  have hcover : ∀ᵐ u ∂rankAgeMeasure n k,
      u ∈ Ioc (uniformCut m 0) (uniformCut m m) := by
    filter_upwards [beta_ae_unit_interval ((n - k : ℕ) + 1) k] with u hu
    simpa only [h0, h1, mem_Ioc] using ⟨hu.1, hu.2.le⟩
  have h := probability_quadrature_enclosure (uniformCut_monotone m)
    (by simpa only [h0, h1] using closedLaplaceKernel_antitone hb hd hs)
    hint hcover (by simp [h0, closedLaplaceKernel_zero hb])
    (closedLaplaceKernel_nonneg birth death s _)
  rwa [integral_congr_ae hae] at h

/-- A finite enclosure for the actual birth-death beta mixture. -/
theorem laplace_grid_enclosure {n m : ℕ} (hm : 0 < m)
    {birth death s : ℝ} (hb : 0 < birth) (hd : death ≤ birth) (hs : 0 ≤ s) :
    laplaceLower n m birth death s ≤ pairLaplace n birth death s ∧
      pairLaplace n birth death s ≤ laplaceUpper n m birth death s ∧
      laplaceUpper n m birth death s - laplaceLower n m birth death s ≤
        laplaceGridBound n m := by
  have hcomp (k : ℕ) (hk : k ∈ Finset.Icc 2 n) :=
    rank_laplace_grid_enclosure (n := n) (k := k) (m := m)
      (by have := (Finset.mem_Icc.mp hk).1; omega) hm hb hd hs
  have hw (k : ℕ) (hk : k ∈ Finset.Icc 2 n) : 0 ≤ pairRankWeight n k :=
    pairRankWeight_nonneg (by have := Finset.mem_Icc.mp hk; omega)
      (Finset.mem_Icc.mp hk).1
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hcomp k hk).1 (hw k hk)
  · apply Finset.sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left (hcomp k hk).2.1 (hw k hk)
  · unfold laplaceUpper laplaceLower laplaceGridBound
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro k hk
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hcomp k hk).2.2 (hw k hk)

/-- Dissimilarity reverses the Laplace bounds and rescales their width. -/
theorem asd_grid_enclosure {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    {birth death N s : ℝ} (hb : 0 < birth) (hd : death ≤ birth)
    (hN : 0 < N) (hs : 0 ≤ s) :
    asdLower n m birth death N s ≤ birthDeathASD n birth death N s ∧
      birthDeathASD n birth death N s ≤ asdUpper n m birth death N s ∧
      asdUpper n m birth death N s - asdLower n m birth death N s ≤
        (3 / 4 : ℝ) * laplaceGridBound n m / (1 + s * N) := by
  obtain ⟨hl, hu, hw⟩ := laplace_grid_enclosure (n := n) hm hb hd hs
  have hden : 0 < 1 + s * N := by positivity
  rw [birth_death_asd_formula hn hb hd hN hs]
  unfold asdLower asdUpper
  have hl' := (div_le_div_iff_of_pos_right hden).mpr hl
  have hu' := (div_le_div_iff_of_pos_right hden).mpr hu
  have hw' := (div_le_div_iff_of_pos_right hden).mpr hw
  rw [sub_div] at hw'
  refine ⟨by linarith, by linarith, ?_⟩
  have hscaled := mul_le_mul_of_nonneg_left hw' (by norm_num : (0 : ℝ) ≤ 3 / 4)
  calc
    _ = (3 / 4 : ℝ) *
        (laplaceUpper n m birth death s / (1 + s * N) -
          laplaceLower n m birth death s / (1 + s * N)) := by ring
    _ ≤ _ := by simpa only [mul_div_assoc] using hscaled

end BirthDeathDiversity
