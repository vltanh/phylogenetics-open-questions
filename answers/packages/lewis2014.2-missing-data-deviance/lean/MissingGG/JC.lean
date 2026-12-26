module

public import MissingGG.LogBounds
public import MissingGG.Score

@[expose] public section
namespace MissingGG
open scoped BigOperators

/-- The explicit presence-bin law is the pushforward of the actual JC pair law. -/
theorem jc_predictive_bins (r : ℝ) (j : Fin 15) :
    (∑ a : Fin 4, ∑ b : Fin 4, if jcBin a b = j then jcPair r a b else 0) =
      jcPredWeight ((1+3*r^2)/4) j := by
  fin_cases j <;>
    norm_num [jcBin,jc_pair_formula,jcPredWeight,Fin.sum_univ_succ] <;> ring

/-- Condition on the first leaf being A: its marginal probability is 1/4. -/
theorem jc_completion_bins (r : ℝ) (j : Fin 15) :
    (∑ b : Fin 4, if jcBin 0 b = j then 4*jcPair r 0 b else 0) =
      jcCompWeight ((1+3*r^2)/4) j := by
  fin_cases j <;>
    norm_num [jcBin,jc_pair_formula,jcCompWeight,Fin.sum_univ_succ] <;> ring

theorem jc_pred_total (d : ℝ) : ∑ j, jcPredWeight d j = 1 := by
  norm_num [jcPredWeight,Fin.sum_univ_succ]
  ring

theorem jc_comp_total (d : ℝ) : ∑ j, jcCompWeight d j = 1 := by
  norm_num [jcCompWeight,Fin.sum_univ_succ]
  ring

noncomputable def jcPredLaw (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Law (Fin 15) where
  weight := jcPredWeight d
  nonneg := by
    intro j
    unfold jcPredWeight
    split_ifs
    · exact div_nonneg h0 (by norm_num)
    · exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)
    · exact le_refl 0
  total := jc_pred_total d

noncomputable def jcCompLaw (d : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) : Law (Fin 15) where
  weight := jcCompWeight d
  nonneg := by
    intro j
    unfold jcCompWeight
    split_ifs
    · exact h0
    · exact div_nonneg (sub_nonneg.mpr h1) (by norm_num)
    · exact le_refl 0
  total := jc_comp_total d

theorem mean_oneHot (P : Law (Fin 15)) : mean P oneHot = P.weight := by
  funext j
  simp [mean,Law.expect,oneHot,mul_ite]

theorem entropy_oneHot (i : Fin 15) (ε : ℝ) :
    entropy ε (oneHot i) = oneHotEntropy ε := by
  fin_cases i <;>
    norm_num [entropy,oneHot,oneHotEntropy,Fin.sum_univ_succ] <;> ring

theorem entropyMoment_oneHot (P : Law (Fin 15)) (ε : ℝ) :
    entropyMoment P oneHot ε = oneHotEntropy ε := by
  unfold entropyMoment
  simp_rw [entropy_oneHot]
  exact expect_const P _

theorem jc_compromise (d : ℝ) :
    compromise (jcPredWeight d) (jcCompWeight d) 1 = jcActionWeight d := by
  funext j
  fin_cases j <;>
    norm_num [compromise,jcPredWeight,jcCompWeight,jcActionWeight] <;> ring

theorem jc_action_entropy (d ε : ℝ) :
    entropy ε (jcActionWeight d) = jcActionEntropy d ε := by
  norm_num [entropy,jcActionWeight,jcActionEntropy,Fin.sum_univ_succ]
  ring

theorem jc_completion_entropy (d ε : ℝ) :
    entropy ε (jcCompWeight d) = jcCompletionEntropy d ε := by
  norm_num [entropy,jcCompWeight,jcCompletionEntropy,Fin.sum_univ_succ]
  ring

/-- The numerical witness formulas are exactly the general GG scores. -/
theorem jc_scores_are_general (d c ε : ℝ) (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    score (jcPredLaw d h0 h1) oneHot (jcCompLaw d h0 h1) oneHot c ε 1 =
      jcFullScore d c ε ∧
    fractionalScore (jcPredLaw d h0 h1) oneHot (jcCompLaw d h0 h1) oneHot c ε 1 =
      jcFractionalScore d c ε := by
  constructor <;>
    simp only [score,fractionalScore,entropyMoment_oneHot,mean_oneHot,
      jcPredLaw,jcCompLaw,jc_compromise,jc_action_entropy,jc_completion_entropy,
      jcFullScore,jcFractionalScore] <;> ring

end MissingGG
