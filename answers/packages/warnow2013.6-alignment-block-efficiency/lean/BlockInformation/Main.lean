module
public import BlockInformation.Blocks
public import BlockInformation.Site
public import BlockInformation.Regret

@[expose] public section
namespace BlockInformationProof
open scoped BigOperators
open BlockInformation Filter

open MeasureTheory

theorem phi_strict : StrictMono Phi := by
  let f : ℝ → ℝ := fun z => Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)
  have hf : Integrable f volume := by
    have h := (integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)).div_const
      (Real.sqrt (2 * Real.pi))
    convert h using 1
    ext z
    dsimp [f]
    ring_nf
  intro x y h
  change (∫ z in Set.Iic x, f z) < (∫ z in Set.Iic y, f z)
  rw [← sub_pos, intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  apply intervalIntegral.integral_pos h
  · exact (show Continuous f by unfold f; fun_prop).continuousOn
  · intro z _
    unfold f
    positivity
  · exact ⟨x,⟨le_rfl,h.le⟩,by unfold f; positivity⟩

/-- Theorem 2, the exact block-to-site equality point. -/
theorem exact_crossover : siteInformation / gaussianInformation = 171 / 208 := by
  rw [exact_site_information,exact_gaussian_information]
  norm_num

/-- Section 5, the per-block score means for both JC69 simple hypotheses. -/
theorem exact_score_means (b : ℕ) (hb : 0 < b) (q : ℚ) (_hq : 0 ≤ q ∧ q ≤ 1) :
    blockMean b (plusPattern q) = (2 / 3) * (1 - q) ∧
      blockMean b (minusPattern q) = -(2 / 3) * (1 - q) := by
  have hp := mix q _ (plus_mix q) plus_endpoints.1 plus_endpoints.2
  have hn := mix (p := minusPattern q) (p₀ := minusPattern 0) (p₁ := minusPattern 1)
    q _ (fun x => plus_mix q (relabel x))
    minus_endpoints.1 minus_endpoints.2
  rw [mean hp b hb,mean hn b hb]
  constructor <;> ring

/-- Section 5, the exact variance of the block score at the star. -/
theorem exact_star_score_variance (b : ℕ) (hb : 0 < b) :
    blockSecondMoment b (plusPattern 1) = blockVariance b := by
  rw [second_score plus_endpoints.2,star_moments.1,star_moments.2,blockVariance]
  have nb : (b : ℚ) ≠ 0 := by positivity
  field_simp
  ring

/-- Proposition 3, the finite-block direct-score efficiency. -/
theorem score_efficiency (b : ℕ) (hb : 0 < b) :
    gaussianInformation ^ 2 / blockVariance b = (4 / 3) / (1 + 2 / (9 * b : ℚ)) := by
  rw [exact_gaussian_information,blockVariance]
  have bp : (0 : ℚ) < b := by positivity
  field_simp
  ring

/-- Theorem 2, testing comparison from the two local-normal accuracy laws. -/
theorem crossover_accuracy (c κ : ℝ) (hc : 0 < c) (_hκ : 0 ≤ κ)
    (hPhi : StrictMono Phi) :
    (Phi (c * Real.sqrt (57 / 52) / 2) <
      Phi (c * Real.sqrt (4 * κ / 3) / 2)) ↔ 171 / 208 < κ := by
  rw [hPhi.lt_iff_lt,div_lt_div_iff_of_pos_right (by norm_num),
    mul_lt_mul_iff_right₀ hc, Real.sqrt_lt_sqrt_iff (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Theorem 2, comparison of the limiting accuracies. -/
theorem compare_limits (c κ : ℝ) (hc : 0 < c) (hκ : 0 ≤ κ) :
    (Phi (c * Real.sqrt (57 / 52) / 2) <
      Phi (c * Real.sqrt (4 * κ / 3) / 2)) ↔ 171 / 208 < κ := by
  exact crossover_accuracy c κ hc hκ phi_strict

/-- Lemma 1, sufficient product-TV window for the jitter approximation. -/
theorem long_block_approximation (B b : ℕ → ℕ) (error : ℕ → ℝ)
    (C : ℝ) (_hC : 0 ≤ C)
    (herr : ∀ n, 0 ≤ error n ∧ error n ≤
      C * (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ))
    (hbudget : Tendsto (fun n =>
      (B n : ℝ) * (Real.log (b n : ℝ)) ^ 6 / Real.sqrt (b n : ℝ)) atTop (nhds 0)) :
    Tendsto error atTop (nhds 0) := by
  have hi := hbudget.const_mul C
  rw [mul_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun i => (herr i).1) (fun i => ?_)
  dsimp
  exact (herr i).2.trans_eq (by ring)

/-- Theorem 4, a fixed aligned sample eventually dominates all global counts. -/
theorem finite_marker_beats_global (aligned global : ℕ → ℝ) (g : ℝ)
    (hgap : g < 1) (ha : Tendsto aligned atTop (nhds 1))
    (hg : Tendsto global atTop (nhds g)) :
    ∃ m, ∀ᶠ n in atTop, global n < aligned m := by
  obtain ⟨m,hm⟩ := (ha.eventually (lt_mem_nhds hgap)).exists
  exact ⟨m,hg.eventually (gt_mem_nhds hm)⟩

end BlockInformationProof
