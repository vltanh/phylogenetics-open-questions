import CastlesBias.Rays

namespace CastlesBias
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators Function
noncomputable section

theorem channel_measurable (j : Channel) : Measurable (channel j) := by
  cases j with
  | none =>
      exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const
  | some z =>
      rcases z with ⟨b, e⟩
      exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        ((measurable_pi_apply e).comp measurable_snd) measurable_const

theorem normalized_ratio {a b n : ℝ} (hn : n ≠ 0) : (a / n) / (b / n) = a / b := by
  by_cases hb : b = 0
  · simp [hb]
  · field_simp [hn, hb]

theorem normalized_nonmatch_ratio {a b n : ℝ} (hn : n ≠ 0) :
    (a / n) / (1 - b / n) = a / (n - b) := by
  by_cases hb : n - b = 0
  · have he : b = n := by linarith
    simp [he, hn]
  · have hden : 1 - b / n ≠ 0 := by
      intro h
      apply hb
      have he : b / n = 1 := by linarith
      have hbn : b = n := by simpa using (div_eq_iff hn).mp he
      exact sub_eq_zero.mpr hbn.symm
    field_simp [hn, hb, hden]

theorem pseudocount_identity (n : ℕ) (hn : 0 < n) (m : ℝ) :
    (3 * (m / n) - 1 - (n : ℝ)⁻¹) / (2 * (1 + (n : ℝ)⁻¹)) =
      (m - (1 + ((n : ℝ) - m)) / 2) / ((n : ℝ) + 1) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnr
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hden : 1 + (n : ℝ)⁻¹ ≠ 0 := by positivity
  field_simp [hn0, hn1, hden]
  ring

theorem boolean_count_complement {Ω : Type*} (G : ℕ → Ω → Gene) (n : ℕ) (ω : Ω) :
    nonmatchingCount G n ω = (n : ℝ) - matchingCount G n ω := by
  have hpoint (g : Gene) : (if g.1 = false then (1 : ℝ) else 0) =
      1 - (if g.1 = true then (1 : ℝ) else 0) := by
    cases h : g.1 <;> simp [h]
  unfold nonmatchingCount matchingCount
  simp_rw [hpoint, Finset.sum_sub_distrib]
  simp

theorem empirical_eq_author {Ω : Type*} (G : ℕ → Ω → Gene)
    (n : ℕ) (hn : 0 < n) (ω : Ω) :
    empiricalMatch G n ω = authorMatch G n ω ∧
    empiricalNonmatch G n ω = authorNonmatch G n ω ∧
    empiricalPHat G n ω = authorPHat G n ω := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnr
  constructor
  · funext e
    exact normalized_ratio hn0
  constructor
  · funext e
    rw [authorNonmatch, boolean_count_complement]
    exact normalized_nonmatch_ratio hn0
  · unfold authorPHat
    rw [boolean_count_complement]
    have hden : (n : ℝ) - matchingCount G n ω + matchingCount G n ω + 1 = n + 1 := by ring
    rw [hden]
    exact pseudocount_identity n hn (matchingCount G n ω)

theorem eventually_positive_counts {Ω : Type*} (G : ℕ → Ω → Gene) (ω : Ω)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hcount : Tendsto (fun n => average G none n ω) atTop (𝓝 ρ)) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < matchingCount G n ω ∧ 0 < nonmatchingCount G n ω := by
  have hlo := hcount.eventually (lt_mem_nhds hρ)
  have hhi := hcount.eventually (gt_mem_nhds hρ1)
  filter_upwards [hlo, hhi, eventually_ge_atTop 1] with n hnlo hnhi hn
  have hnp : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnp
  have hm : matchingCount G n ω = (n : ℝ) * average G none n ω := by
    dsimp [matchingCount, average, channel]
    field_simp [ne_of_gt hnr]
  have hnon : nonmatchingCount G n ω = (n : ℝ) * (1 - average G none n ω) := by
    rw [boolean_count_complement, hm]
    ring
  refine ⟨hnp, ?_, ?_⟩
  · rw [hm]
    exact mul_pos hnr hnlo
  · rw [hnon]
    exact mul_pos hnr (sub_pos.mpr hnhi)

/-- The probability theorem applies to literal metric-quartet observations, not to
assumed convergent empirical summaries. Published one-gene means and finite first
moments are the explicit MSC interface. Independence is only between genes. -/
theorem iid_channels_strong_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Ω → Gene)
    (p : Parameters)
    (hint : ∀ j, Integrable (fun ω => channel j (G 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on G))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hmom : ∀ j, (∫ ω, channel j (G 0 ω) ∂μ) = expectedChannel p j) :
    ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => average G j n ω) atTop (𝓝 (expectedChannel p j)) := by
  apply ae_all_iff.2
  intro j
  have hc := channel_measurable j
  have hs := strong_law_ae_real (fun i ω => channel j (G i ω)) (hint j)
    (fun i k hik => (hindep hik).comp hc hc)
    (fun i => (hident i).comp hc)
  simpa only [average, hmom j] using hs

theorem conditional_means_and_pseudocount_tendsto {Ω : Type*} (G : ℕ → Ω → Gene)
    {p : Parameters} (hp : Valid p) (ω : Ω)
    (h : ∀ j, Tendsto (fun n => average G j n ω) atTop (𝓝 (expectedChannel p j))) :
    (∀ e, Tendsto (fun n => empiricalMatch G n ω e) atTop (𝓝 (matchMean p e))) ∧
    (∀ e, Tendsto (fun n => empiricalNonmatch G n ω e) atTop (𝓝 (nonmatchMean p e))) ∧
    Tendsto (fun n => empiricalPHat G n ω) atTop (𝓝 (1 - q p)) := by
  rcases matching_probability_bounds hp with ⟨hρ, hρ1⟩
  have hcount : Tendsto (fun n => average G none n ω) atTop (𝓝 (matchProbability p)) := h none
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hThree : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
  have hρn : 1 - matchProbability p ≠ 0 := by linarith
  constructor
  · intro e
    have he : matchProbability p * matchMean p e / matchProbability p = matchMean p e := by
      field_simp [ne_of_gt hρ]
    simpa only [empiricalMatch, expectedChannel, he] using!
      (h (some (true, e))).div hcount (ne_of_gt hρ)
  constructor
  · intro e
    have he : (1 - matchProbability p) * nonmatchMean p e / (1 - matchProbability p) =
        nonmatchMean p e := by field_simp [hρn]
    simpa only [empiricalNonmatch, expectedChannel, he] using!
      (h (some (false, e))).div (hOne.sub hcount) hρn
  · have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hn
    have hz := (((hThree.mul hcount).sub hOne).sub hinv).div
      (hTwo.mul (hOne.add hinv)) (by norm_num : (2 : ℝ) * (1 + 0) ≠ 0)
    have he : (3 * matchProbability p - 1 - 0) / (2 * (1 + 0)) = 1 - q p := by
      dsimp [matchProbability]
      ring
    simpa only [empiricalPHat, he] using! hz

theorem eventually_regular_code_domain {Ω : Type*} (G : ℕ → Ω → Gene)
    {p : Parameters} (hp : Valid p) (ω : Ω)
    (h : ∀ j, Tendsto (fun n => average G j n ω) atTop (𝓝 (expectedChannel p j))) :
    ∀ᶠ n in atTop, 0 < n ∧ 0 < matchingCount G n ω ∧ 0 < nonmatchingCount G n ω ∧
      0 < empiricalNonmatch G n ω .inner ∧
      empiricalNonmatch G n ω .inner < empiricalMatch G n ω .inner ∧
      0 < empiricalPHat G n ω ∧ empiricalPHat G n ω < 1 := by
  rcases matching_probability_bounds hp with ⟨hρ, hρ1⟩
  have hcounts := eventually_positive_counts G ω hρ hρ1 (h none)
  rcases conditional_means_and_pseudocount_tendsto G hp ω h with ⟨hM, hN, hP⟩
  have hc : 0 < nonmatchMean p .inner := hp.2.2.2.2.1
  have hNpos := (hN .inner).eventually (lt_mem_nhds hc)
  have hgap : ∀ᶠ n in atTop,
      empiricalNonmatch G n ω .inner < empiricalMatch G n ω .inner := by
    have hz := ((hM .inner).sub (hN .inner)).eventually
      (lt_mem_nhds (sub_pos.mpr (internal_mean_gap hp)))
    exact hz.mono (fun _ hz => sub_pos.mp hz)
  have hq := q_bounds hp
  have hplo := hP.eventually (lt_mem_nhds (by linarith : 0 < 1 - q p))
  have hphi := hP.eventually (gt_mem_nhds (by linarith : 1 - q p < 1))
  filter_upwards [hcounts, hNpos, hgap, hplo, hphi] with n hcounts hn hg hl hh
  exact ⟨hcounts.1, hcounts.2.1, hcounts.2.2, hn, hg, hl, hh⟩

theorem original_castles_ae_limit {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Ω → Gene)
    {p : Parameters} (hp : Valid p)
    (hint : ∀ j, Integrable (fun ω => channel j (G 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on G))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hmom : ∀ j, (∫ ω, channel j (G 0 ω) ∂μ) = expectedChannel p j) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => empiricalLengths G n ω) atTop (𝓝 (populationLengths p)) := by
  filter_upwards [iid_channels_strong_law μ G p hint hindep hident hmom] with ω hω
  rcases conditional_means_and_pseudocount_tendsto G hp ω hω with ⟨hM, hN, hP⟩
  exact code_lengths_tendsto hp (fun n => empiricalMatch G n ω)
    (fun n => empiricalNonmatch G n ω) (fun n => empiricalPHat G n ω) hM hN hP

theorem original_castles_inconsistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Ω → Gene)
    {p : Parameters} (hp : Valid p)
    (hint : ∀ j, Integrable (fun ω => channel j (G 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on G))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hmom : ∀ j, (∫ ω, channel j (G 0 ω) ∂μ) = expectedChannel p j) :
    ¬ TendstoInMeasure μ (empiricalLengths G) atTop (fun _ => trueLengths p) := by
  exact wrong_ae_limit_not_in_probability μ (empiricalLengths G)
    (populationLengths p) (trueLengths p) (no_correct_population_vector hp)
    (original_castles_ae_limit μ G hp hint hindep hident hmom)

theorem clipped_castles_inconsistent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → Ω → Gene)
    {p : Parameters} (hp : Valid p) (floor : ℝ)
    (hfloor : ∀ e, e ≠ Edge.inner → floor < trueLengths p e)
    (hint : ∀ j, Integrable (fun ω => channel j (G 0 ω)) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on G))
    (hident : ∀ i, IdentDistrib (G i) (G 0) μ μ)
    (hmom : ∀ j, (∫ ω, channel j (G 0 ω) ∂μ) = expectedChannel p j) :
    ¬ TendstoInMeasure μ (fun n ω => clipTips floor (empiricalLengths G n ω))
      atTop (fun _ => trueLengths p) := by
  apply wrong_ae_limit_not_in_probability μ _ (clipTips floor (populationLengths p))
    (trueLengths p) (no_correct_clipped_vector hp floor hfloor)
  filter_upwards [original_castles_ae_limit μ G hp hint hindep hident hmom] with ω hω
  apply tendsto_pi_nhds.2
  intro e
  have he := (tendsto_pi_nhds.1 hω) e
  by_cases hei : e = Edge.inner
  · simpa [clipTips, hei] using he
  · simpa only [clipTips, if_neg hei] using
      (tendsto_const_nhds.max he : Tendsto (fun n => max floor (empiricalLengths G n ω e))
        atTop (𝓝 (max floor (populationLengths p e))))

end
end CastlesBias
