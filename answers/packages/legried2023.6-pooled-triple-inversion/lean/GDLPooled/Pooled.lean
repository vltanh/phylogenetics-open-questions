module

public import GDLPooled.ModelDefs

public import GDLPooled.Moments
public import GDLPooled.Algebra
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace GDLPooled

open scoped ENNReal

noncomputable section

namespace TripleExperiment

theorem score_ac (e : TripleExperiment) :
    e.score TripleCounts.ac = rootDiscord e.root e.weight *
      (countMoment e.internal 1 * countMoment e.terminalA 1) *
      (countMoment e.internal 1 * countMoment e.terminalB 1) * countMoment e.terminalC 1 := by
  unfold score
  have hs (t : Stem) := congrArg TripleMoments.ac
    (summarize_GDL_stem e.internal e.terminalA e.terminalB e.terminalC t)
  dsimp [summarize, TripleMoments.closed] at hs
  simp only [block, hs]
  calc
    _ = e.root.expect (fun t => (e.weight t * (discordCoeff t.size : ℝ≥0∞)) *
        ((countMoment e.internal 1 * countMoment e.terminalA 1) *
        (countMoment e.internal 1 * countMoment e.terminalB 1) * countMoment e.terminalC 1)) := by
      apply DiscreteLaw.expect_congr
      intro t
      ring1
    _ = _ := by
      rw [DiscreteLaw.expect_mul_const]
      unfold rootDiscord
      ring1

theorem score_bc_eq_ac (e : TripleExperiment) : e.score TripleCounts.bc = e.score TripleCounts.ac := by
  apply e.root.expect_congr
  intro t
  have h := summarize_GDL_stem e.internal e.terminalA e.terminalB e.terminalC t
  have hc := congrArg TripleMoments.ac h
  have hb := congrArg TripleMoments.bc h
  dsimp [summarize, TripleMoments.closed] at hc hb
  dsimp [block]
  rw [hb, hc]

theorem score_ab (e : TripleExperiment) :
    e.score TripleCounts.ab = rootMoment e.root e.weight 2 *
      (countMoment e.internal 2 * countMoment e.terminalA 1 * countMoment e.terminalB 1) *
      countMoment e.terminalC 1 + rootCherry e.root e.weight *
      (countMoment e.internal 1 * countMoment e.terminalA 1) *
      (countMoment e.internal 1 * countMoment e.terminalB 1) * countMoment e.terminalC 1 := by
  unfold score
  have hs (t : Stem) := congrArg TripleMoments.ab
    (summarize_GDL_stem e.internal e.terminalA e.terminalB e.terminalC t)
  dsimp [summarize, TripleMoments.closed] at hs
  simp only [block, hs]
  calc
    _ = e.root.expect (fun t =>
        (e.weight t * (t.size : ℝ≥0∞) ^ 2) *
          ((countMoment e.internal 2 * countMoment e.terminalA 1 * countMoment e.terminalB 1) *
            countMoment e.terminalC 1) +
        (e.weight t * (cherryCoeff t.size : ℝ≥0∞)) *
          ((countMoment e.internal 1 * countMoment e.terminalA 1) *
            (countMoment e.internal 1 * countMoment e.terminalB 1) * countMoment e.terminalC 1)) := by
      apply DiscreteLaw.expect_congr
      intro t
      ring1
    _ = _ := by
      rw [DiscreteLaw.expect_add, DiscreteLaw.expect_mul_const, DiscreteLaw.expect_mul_const]
      unfold rootMoment rootCherry
      ring1

theorem total_eq_scores (e : TripleExperiment) :
    e.total = e.score TripleCounts.ab + e.score TripleCounts.ac + e.score TripleCounts.bc := by
  unfold total score block
  simp only [stem_total, summarize, mul_add, DiscreteLaw.expect_add]

theorem score_ac_real (e : TripleExperiment) (hf : e.Finite) :
    (e.score TripleCounts.ac).toReal =
      e.mean ^ 2 * e.terminalFactor * (e.moment 3 - e.moment 1) / 3 := by
  rw [score_ac]
  simp only [ENNReal.toReal_mul, rootDiscord_real _ _ hf.1]
  dsimp [mean, terminalFactor, moment]
  ring1

theorem score_ab_real (e : TripleExperiment) (hf : e.Finite) :
    (e.score TripleCounts.ab).toReal =
      e.terminalFactor * (e.moment 2 * e.second + e.mean ^ 2 *
        (e.moment 3 + 2 * e.moment 1 - 3 * e.moment 2) / 3) := by
  have h2 := ne_top_of_le_ne_top hf.1 (rootMoment_two_le_three e.root e.weight)
  have hc := ne_top_of_le_ne_top hf.1 (rootCherry_le_three e.root e.weight)
  have hm := ne_top_of_le_ne_top hf.2.1 (countMoment_one_le_two e.internal)
  rw [score_ab, ENNReal.toReal_add]
  · simp only [ENNReal.toReal_mul, rootCherry_real _ _ hf.1]
    dsimp [mean, second, terminalFactor, moment]
    ring1
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hf.2.1 hf.2.2.1) hf.2.2.2.1)) hf.2.2.2.2
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top hm hf.2.2.1))
      (ENNReal.mul_ne_top hm hf.2.2.2.1)) hf.2.2.2.2

theorem score_ne_top (e : TripleExperiment) (hf : e.Finite) :
    e.score TripleCounts.ab ≠ ∞ ∧ e.score TripleCounts.ac ≠ ∞ ∧ e.score TripleCounts.bc ≠ ∞ := by
  have h2 := ne_top_of_le_ne_top hf.1 (rootMoment_two_le_three e.root e.weight)
  have hc := ne_top_of_le_ne_top hf.1 (rootCherry_le_three e.root e.weight)
  have hd := ne_top_of_le_ne_top hf.1 (rootDiscord_le_three e.root e.weight)
  have hm := ne_top_of_le_ne_top hf.2.1 (countMoment_one_le_two e.internal)
  have hAC : e.score TripleCounts.ac ≠ ∞ := by
    rw [score_ac]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hd (ENNReal.mul_ne_top hm hf.2.2.1))
      (ENNReal.mul_ne_top hm hf.2.2.2.1)) hf.2.2.2.2
  refine ⟨?_, hAC, by simpa only [score_bc_eq_ac] using hAC⟩
  rw [score_ab]
  apply ENNReal.add_ne_top.mpr
  constructor
  · exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top h2 (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hf.2.1 hf.2.2.1) hf.2.2.2.1)) hf.2.2.2.2
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hc (ENNReal.mul_ne_top hm hf.2.2.1))
      (ENNReal.mul_ne_top hm hf.2.2.2.1)) hf.2.2.2.2

theorem total_real (e : TripleExperiment) (hf : e.Finite) :
    e.total.toReal = e.terminalFactor *
      (e.mean ^ 2 * e.moment 3 + (e.second - e.mean ^ 2) * e.moment 2) := by
  obtain ⟨hab, hac, hbc⟩ := score_ne_top e hf
  rw [total_eq_scores, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hab, hac⟩) hbc,
    ENNReal.toReal_add hab hac, score_bc_eq_ac, score_ac_real e hf, score_ab_real e hf]
  ring1

theorem total_closed (e : TripleExperiment) (hf : e.Finite) (hm : e.mean ≠ 0) :
    e.total.toReal = e.mean ^ 2 * e.terminalFactor *
      tripleDenom (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion := by
  rw [total_real e hf]
  unfold dispersion tripleDenom
  field_simp

theorem dispersion_nonneg (e : TripleExperiment) (hf : e.Finite) (hm : 0 < e.mean) :
    0 ≤ e.dispersion := by
  have hv : e.mean ^ 2 ≤ e.second := countMoment_variance_nonneg e.internal hf.2.1
  unfold dispersion
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
  simpa only [one_mul] using hv

theorem moment_three_pos (e : TripleExperiment) (hf : e.Finite) (h1 : 0 < e.moment 1) :
    0 < e.moment 3 := by
  have h := ENNReal.toReal_mono hf.1 (rootMoment_one_le_three e.root e.weight)
  exact lt_of_lt_of_le h1 h

theorem total_pos (e : TripleExperiment) (hf : e.Finite) (h1 : 0 < e.moment 1)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) : 0 < e.total.toReal := by
  rw [total_closed e hf (ne_of_gt hm)]
  apply mul_pos (mul_pos (sq_pos_of_pos hm) hk)
  exact tripleDenom_pos (moment_three_pos e hf h1) ENNReal.toReal_nonneg
    (dispersion_nonneg e hf hm)

/-- Exact pooled discordance derived from the complete count-law experiment. -/
theorem discordance_closed (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    e.discordance = tripleDiscord (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion := by
  have hd := tripleDenom_pos (M1 := e.moment 1) (M2 := e.moment 2) (moment_three_pos e hf h1)
    ENNReal.toReal_nonneg (dispersion_nonneg e hf hm)
  unfold discordance tripleDiscord
  rw [score_ac_real e hf, total_closed e hf (ne_of_gt hm)]
  field_simp

theorem concordance_closed (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    e.concordance = tripleConcord (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion := by
  have ht := total_pos e hf h1 hm hk
  have hac := discordance_closed e hf h1 hm hk
  obtain ⟨hab, hacfin, hbc⟩ := score_ne_top e hf
  have he := congrArg ENNReal.toReal (total_eq_scores e)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hab, hacfin⟩) hbc,
    ENNReal.toReal_add hab hacfin, score_bc_eq_ac] at he
  unfold tripleConcord
  rw [← hac]
  unfold concordance discordance
  apply (div_eq_iff (ne_of_gt ht)).mpr
  field_simp
  linarith

theorem signal_closed (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    e.signal = tripleSignal (e.moment 1) (e.moment 2) (e.moment 3) e.dispersion := by
  have hd := tripleDenom_pos (M1 := e.moment 1) (M2 := e.moment 2) (moment_three_pos e hf h1)
    ENNReal.toReal_nonneg (dispersion_nonneg e hf hm)
  rw [signal, concordance_closed e hf h1 hm hk, discordance_closed e hf h1 hm hk,
    tripleSignal_eq_one_sub_discord (ne_of_gt hd)]
  unfold tripleConcord
  ring1

/-- A concrete inverse for the dispersion, with exactly the nondegenerate
ancestral-moment condition. -/
theorem recover_dispersion (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (h2 : e.moment 2 ≠ 0) (h13 : e.moment 1 ≠ e.moment 3)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) :
    recoverDispersion (e.moment 1) (e.moment 2) (e.moment 3) e.signal = e.dispersion := by
  rw [signal_closed e hf h1 hm hk]
  exact recoverDispersion_signal h2 h13 (ne_of_gt (tripleDenom_pos
    (moment_three_pos e hf h1) ENNReal.toReal_nonneg (dispersion_nonneg e hf hm)))

theorem no_signal_if_single_lineage (e : TripleExperiment) (hf : e.Finite)
    (h1 : 0 < e.moment 1) (h13 : e.moment 1 = e.moment 3)
    (hm : 0 < e.mean) (hk : 0 < e.terminalFactor) : e.signal = 1 := by
  rw [signal_closed e hf h1 hm hk]
  have hd := tripleDenom_pos (M1 := e.moment 3) (M2 := e.moment 2) (moment_three_pos e hf h1)
    ENNReal.toReal_nonneg (dispersion_nonneg e hf hm)
  rw [h13]
  exact tripleSignal_degenerate (ne_of_gt hd)

end TripleExperiment

end

end GDLPooled
