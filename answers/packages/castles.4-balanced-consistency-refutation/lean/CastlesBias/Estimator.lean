import CastlesBias.Model

namespace CastlesBias
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
noncomputable section

theorem taylor_quadratic {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    taylor c Δ ^ 2 - Δ * taylor c Δ - c * Δ / 3 = 0 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ Δ ^ 2 + 4 * c * Δ / 3)
  dsimp [taylor]
  nlinarith

theorem taylor_bounds {c Δ : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) :
    Δ < taylor c Δ ∧ taylor c Δ < Δ + c / 3 := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ Δ ^ 2 + 4 * c * Δ / 3)
  have hn := Real.sqrt_nonneg (Δ ^ 2 + 4 * c * Δ / 3)
  have hprod : 0 < c * Δ := mul_pos hc hΔ
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  dsimp [taylor]
  constructor <;> nlinarith

theorem code_internal_eq_taylor {M N : ℝ} (hN : 0 < N) (hMN : N < M) :
    codeInternal M N = taylor N (M - N) := by
  have hn : N ≠ 0 := ne_of_gt hN
  have hscale : 0 ≤ 3 / N := le_of_lt (div_pos (by norm_num) hN)
  have hr : 3 * ((M - N) / N) * (4 + 3 * ((M - N) / N)) =
      (3 / N) ^ 2 * ((M - N) ^ 2 + 4 * N * (M - N) / 3) := by
    field_simp [hn]
    ring
  unfold codeInternal
  rw [if_pos hMN]
  change (3 * ((M - N) / N) + Real.sqrt (3 * ((M - N) / N) * (4 + 3 * ((M - N) / N)))) *
    N / 6 = taylor N (M - N)
  rw [hr, Real.sqrt_mul (sq_nonneg (3 / N)), Real.sqrt_sq hscale]
  unfold taylor
  field_simp [hn]
  ring

theorem taylor_continuous : Continuous (fun z : ℝ × ℝ => taylor z.1 z.2) := by
  unfold taylor
  fun_prop

theorem code_internal_tendsto {M N : ℕ → ℝ} {m n : ℝ}
    (hM : Tendsto M atTop (𝓝 m)) (hN : Tendsto N atTop (𝓝 n))
    (hn : 0 < n) (hmn : n < m) :
    Tendsto (fun k => codeInternal (M k) (N k)) atTop (𝓝 (taylor n (m - n))) := by
  have hpos : ∀ᶠ k in atTop, 0 < N k := hN.eventually (lt_mem_nhds hn)
  have hlt : ∀ᶠ k in atTop, N k < M k :=
    (hM.sub hN).eventually (lt_mem_nhds (sub_pos.mpr hmn)) |>.mono
      (fun _ h => sub_pos.mp h)
  have heq : (fun k => codeInternal (M k) (N k)) =ᶠ[atTop]
      (fun k => taylor (N k) (M k - N k)) := by
    filter_upwards [hpos, hlt] with k hk hl
    exact code_internal_eq_taylor hk hl
  exact (taylor_continuous.continuousAt.tendsto.comp (hN.prodMk_nhds (hM.sub hN))).congr' heq.symm

theorem population_code_internal {p : Parameters} (hp : Valid p) :
    codeInternal (matchMean p .inner) (nonmatchMean p .inner) = populationInternal p := by
  have hn : 0 < nonmatchMean p .inner := hp.2.2.2.2.1
  rw [code_internal_eq_taylor hn (internal_mean_gap hp)]
  simp [populationInternal, matchMean, nonmatchMean, meanDifference]

theorem population_terminal_formula {p : Parameters} (hp : Valid p) (e : Edge)
    (he : e ≠ .inner) :
    codeTerminal (matchMean p e) (nonmatchMean p e) (populationInternal p) (1 - q p) =
      populationLengths p e := by
  have hd := ne_of_gt (denominator_pos hp)
  have ht := ne_of_gt (depth_pos hp)
  unfold codeTerminal
  rw [population_log_depth]
  cases e <;> try contradiction
  all_goals
    dsimp [populationLengths, leftBias, rightBias, matchMean, nonmatchMean,
      meanDifference, deltaLeft, deltaRight, H]
    field_simp [hd, ht]
    dsimp [D, q, x, y, depth]
    ring

theorem population_code_lengths {p : Parameters} (hp : Valid p) :
    codeLengths (matchMean p) (nonmatchMean p) (1 - q p) = populationLengths p := by
  funext e
  unfold codeLengths
  split_ifs with he
  · subst e
    exact population_code_internal hp
  · rw [population_code_internal hp]
    exact population_terminal_formula hp e he

theorem code_lengths_tendsto {p : Parameters} (hp : Valid p)
    (M N : ℕ → Edge → ℝ) (P : ℕ → ℝ)
    (hM : ∀ e, Tendsto (fun n => M n e) atTop (𝓝 (matchMean p e)))
    (hN : ∀ e, Tendsto (fun n => N n e) atTop (𝓝 (nonmatchMean p e)))
    (hP : Tendsto P atTop (𝓝 (1 - q p))) :
    Tendsto (fun n => codeLengths (M n) (N n) (P n)) atTop (𝓝 (populationLengths p)) := by
  have hF := code_internal_tendsto (hM .inner) (hN .inner)
    hp.2.2.2.2.1 (internal_mean_gap hp)
  have hF' : Tendsto (fun n => codeInternal (M n .inner) (N n .inner))
      atTop (𝓝 (populationInternal p)) := by
    simpa [populationInternal, matchMean, nonmatchMean, meanDifference] using hF
  have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hTwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hThree : Tendsto (fun _ : ℕ => (3 : ℝ)) atTop (𝓝 3) := tendsto_const_nhds
  have hlog : Tendsto (fun n => -Real.log (1 - P n)) atTop (𝓝 (depth p)) := by
    have hq : 1 - (1 - q p) ≠ 0 := by have := (q_bounds hp).1; linarith
    rw [← population_log_depth p]
    exact ((hOne.sub hP).log hq).neg
  apply tendsto_pi_nhds.2
  intro e
  by_cases he : e = .inner
  · subst e
    simpa [codeLengths, populationLengths] using hF'
  · have hterminal := (hN e).sub
        (((hTwo.add hP).mul hF').div
          (hThree.mul hlog) (by have := depth_pos hp; positivity))
    have hall := hterminal.add
      (((hOne.add (hTwo.mul hP)).mul
        ((hM e).sub (hN e))).div_const 3)
    have heq := population_terminal_formula hp e he
    rw [codeTerminal, population_log_depth] at heq
    simpa only [codeLengths, if_neg he, codeTerminal, heq, Pi.div_apply] using hall

theorem bias_factorization {p : Parameters} (hp : Valid p) :
    biasPolynomial p = D p * (populationInternal p - trueInternal p) *
      (populationInternal p + trueInternal p - deltaInner p) := by
  have hd : D p ≠ 0 := ne_of_gt (denominator_pos hp)
  have hquad := taylor_quadratic hp.2.2.2.2.1 (delta_pos hp)
  change populationInternal p ^ 2 - deltaInner p * populationInternal p -
    p.c * deltaInner p / 3 = 0 at hquad
  have hdΔ : D p * deltaInner p = 3 * U p := by
    dsimp [deltaInner]
    field_simp [hd]
  have hscaled := congrArg (fun z : ℝ => D p * z) hquad
  dsimp [biasPolynomial]
  nlinarith [congrArg (fun z : ℝ => z * trueInternal p) hdΔ,
    congrArg (fun z : ℝ => z * p.c) hdΔ]

theorem internal_bias_classification {p : Parameters} (hp : Valid p) :
    (trueInternal p < populationInternal p ↔ 0 < biasPolynomial p) ∧
    (populationInternal p = trueInternal p ↔ biasPolynomial p = 0) ∧
    (populationInternal p < trueInternal p ↔ biasPolynomial p < 0) := by
  have hd := denominator_pos hp
  have hi := internal_pos hp
  have hf := (taylor_bounds hp.2.2.2.2.1 (delta_pos hp)).1
  change deltaInner p < populationInternal p at hf
  have hb : 0 < populationInternal p + trueInternal p - deltaInner p := by linarith
  have he := bias_factorization hp
  have hcoef : 0 < D p * (populationInternal p + trueInternal p - deltaInner p) := mul_pos hd hb
  have hform : biasPolynomial p = (populationInternal p - trueInternal p) *
      (D p * (populationInternal p + trueInternal p - deltaInner p)) := by rw [he]; ring
  constructor
  · rw [hform, mul_pos_iff_of_pos_right hcoef, sub_pos]
  constructor
  · rw [hform, mul_eq_zero, or_iff_left (ne_of_gt hcoef), sub_eq_zero]
  · have hneg : biasPolynomial p < 0 ↔ 0 < -biasPolynomial p := neg_pos.symm
    rw [hneg, hform, ← neg_mul, mul_pos_iff_of_pos_right hcoef]
    constructor <;> intro h <;> linarith

theorem underestimation_witness :
    (221 : ℝ) / 30 < trueInternal (witness 10) - populationInternal (witness 10) := by
  have hp := witness_valid (r := (10 : ℝ)) (by norm_num)
  have hb := (taylor_bounds hp.2.2.2.2.1 (delta_pos hp)).2
  change populationInternal (witness 10) < deltaInner (witness 10) + 1 / 3 at hb
  rcases witness_values 10 with ⟨hi, hΔ⟩
  rw [hΔ] at hb
  rw [hi]
  have hL := log_two_bounds.2
  linarith

theorem overestimation_witness :
    (9 : ℝ) / 50 < populationInternal (witness (1 / 10)) - trueInternal (witness (1 / 10)) := by
  have hp := witness_valid (r := (1 / 10 : ℝ)) (by norm_num)
  have hb := (taylor_bounds hp.2.2.2.2.1 (delta_pos hp)).1
  change deltaInner (witness (1 / 10)) < populationInternal (witness (1 / 10)) at hb
  rcases witness_values (1 / 10) with ⟨hi, hΔ⟩
  rw [hΔ] at hb
  rw [hi]
  have hL := log_two_bounds.1
  linarith

end
end CastlesBias
