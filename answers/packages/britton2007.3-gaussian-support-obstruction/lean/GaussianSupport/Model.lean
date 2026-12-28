import GaussianSupport.Defs

noncomputable section
open scoped BigOperators

namespace GaussianSupport

theorem pendant_exists : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a ^ 2 = 1 / 5 := by
  refine ⟨Real.sqrt (1 / 5), Real.sqrt_pos.mpr (by norm_num), ?_,
    Real.sq_sqrt (by norm_num)⟩
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 5 by norm_num)
  have hn := Real.sqrt_nonneg (1 / 5 : ℝ)
  nlinarith

theorem cfn_bridge (a x : ℝ) (ha : a ^ 2 = 1 / 5) (t : Topology) (p : Pattern) :
    cfnProbability a x t p = probability t x p := by
  have ha4 : a ^ 4 = (1 / 25 : ℝ) := by
    calc
      a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ = (1 / 5 : ℝ) ^ 2 := by rw [ha]
      _ = 1 / 25 := by norm_num
  fin_cases t <;> fin_cases p <;>
    norm_num [cfnProbability, patterns, rawCFN, transition, probability] <;>
    ring_nf <;> norm_num [ha, ha4] <;> ring

theorem probability_sum (t : Topology) (x : ℝ) :
    ∑ p : Pattern, probability t x p = 1 := by
  fin_cases t <;> norm_num [probability, Fin.sum_univ_succ] <;> ring

theorem probability_positive (t : Topology) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (p : Pattern) : 0 < probability t x p := by
  rcases hx with ⟨hx₀, hx₁⟩
  fin_cases t <;> fin_cases p <;> norm_num [probability] <;> linarith

theorem counts_positive (p : Pattern) : 0 < counts p := by
  fin_cases p <;> norm_num [counts]

theorem counts_sum : ∑ p : Pattern, counts p = 50 := by
  norm_num [counts, Fin.sum_univ_succ]

theorem exact_expected_counts (p : Pattern) :
    probability 0 (1 / 5) p = (counts p : ℝ) / 50 := by
  fin_cases p <;> norm_num [probability, counts]

theorem positive_common_scale : 0 < commonScale := by
  norm_num [commonScale]

theorem likelihood_factor (t : Topology) (x : ℝ) :
    dataLikelihood t x = commonScale * likelihood t x := by
  fin_cases t <;>
    norm_num [dataLikelihood, probability, counts, Fin.prod_univ_succ,
      likelihood, likelihood₀, likelihood₁, commonScale] <;> ring

end GaussianSupport
