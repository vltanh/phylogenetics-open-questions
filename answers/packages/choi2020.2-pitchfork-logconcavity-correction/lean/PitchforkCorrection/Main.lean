import PitchforkCorrection.Defs

namespace PitchforkCorrection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Lemma 1: literal component counts after each of the seven subdivisions. -/
theorem seven_edge_counts (i : Fin 7) :
    pitchforkCount (grow i) = if i = 0 then 0 else 2 := by
  fin_cases i <;> decide

/-- Proposition 2a: the source's YHK probability mass function, from actual edges. -/
theorem yhk_six_law (k : ℕ) : yhkLaw k = twoPoint (1 / 5) k := by
  have zeroCount : (({0, 1, 2, 3, 4} : Finset (Fin 7)).filter (· = 0)).card = 1 := by decide
  have twoCount : (({0, 1, 2, 3, 4} : Finset (Fin 7)).filter (· ≠ 0)).card = 4 := by decide
  by_cases h0 : k = 0
  · subst k
    norm_num [yhkLaw, growthLaw, yhkChoices, seven_edge_counts, twoPoint, zeroCount]
  · by_cases h2 : k = 2
    · subst k
      norm_num [yhkLaw, growthLaw, yhkChoices, seven_edge_counts, twoPoint, twoCount]
    · have h0' : 0 ≠ k := Ne.symm h0
      have h2' : 2 ≠ k := Ne.symm h2
      simp [yhkLaw, growthLaw, yhkChoices, seven_edge_counts, twoPoint, h0, h2, h0', h2']

/-- Proposition 2b: the source's PDA probability mass function, from actual edges. -/
theorem pda_six_law (k : ℕ) : pdaLaw k = twoPoint (1 / 7) k := by
  have zeroCount : (({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)).filter (· = 0)).card = 1 := by decide
  have twoCount : (({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 7)).filter (· ≠ 0)).card = 6 := by decide
  have hu : (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
  by_cases h0 : k = 0
  · subst k
    norm_num [pdaLaw, growthLaw, pdaChoices, hu, seven_edge_counts, twoPoint, zeroCount]
  · by_cases h2 : k = 2
    · subst k
      norm_num [pdaLaw, growthLaw, pdaChoices, hu, seven_edge_counts, twoPoint, twoCount]
    · have h0' : 0 ≠ k := Ne.symm h0
      have h2' : 2 ≠ k := Ne.symm h2
      simp [pdaLaw, growthLaw, pdaChoices, hu, seven_edge_counts, twoPoint, h0, h2, h0', h2']

/-- Lemma 3: a nontrivial two-point law with the middle cell missing is not log-concave. -/
theorem two_point_not_logconcave (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬LogConcave (twoPoint r) := by
  intro h
  have hzero := h 0
  norm_num [twoPoint] at hzero
  have hp : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
  linarith

/-- Theorem 4a: the literal universal YHK conjecture is false at six leaves. -/
theorem yhk_not_logconcave : ¬LogConcave yhkLaw := by
  have he : yhkLaw = twoPoint (1 / 5) := funext yhk_six_law
  rw [he]
  exact two_point_not_logconcave (1 / 5) (by norm_num) (by norm_num)

/-- Theorem 4b: the literal universal PDA conjecture is false at six leaves. -/
theorem pda_not_logconcave : ¬LogConcave pdaLaw := by
  have he : pdaLaw = twoPoint (1 / 7) := funext pda_six_law
  rw [he]
  exact two_point_not_logconcave (1 / 7) (by norm_num) (by norm_num)

/-- Proposition 5: exact positive defects of the failed log-concavity inequalities. -/
theorem exact_defects :
    yhkLaw 0 * yhkLaw 2 - yhkLaw 1 ^ 2 = 4 / 25 ∧
    pdaLaw 0 * pdaLaw 2 - pdaLaw 1 ^ 2 = 6 / 49 := by
  norm_num [yhk_six_law, pda_six_law, twoPoint]

/-- Corollary 6: every convex mixture of the two source models retains the obstruction. -/
theorem mixture_not_logconcave (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ¬LogConcave (mixtureLaw a) := by
  have he : mixtureLaw a = twoPoint (1 / 7 + 2 * a / 35) := by
    funext k
    rw [mixtureLaw, yhk_six_law, pda_six_law]
    by_cases h0 : k = 0
    · simp [twoPoint, h0] <;> ring
    · by_cases h2 : k = 2
      · simp [twoPoint, h0, h2] <;> ring
      · simp [twoPoint, h0, h2]
  rw [he]
  apply two_point_not_logconcave
  · nlinarith
  · nlinarith

end PitchforkCorrection
