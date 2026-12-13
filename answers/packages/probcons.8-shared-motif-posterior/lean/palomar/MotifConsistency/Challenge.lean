import MotifConsistency.Defs

open scoped BigOperators
open MotifConsistency

namespace MotifConsistencyChallenge

variable {S U J W : Type} [Fintype S] [Fintype U] [Fintype J] [Fintype W]

theorem shared_label_ratio (model : PanelModel S U J W) (hr : 0 < Fintype.card S)
    (x : S → W) (hm : ∀ s, 0 < wordMass model x s) :
    sharedMass model x / independentMass model x =
      contraction model.prior.weight (labelPosterior model x) := by
  sorry

theorem shared_placement_posterior (model : PanelModel S U J W) (hr : 0 < Fintype.card S)
    (x : S → W) (hm : ∀ s, 0 < wordMass model x s) (hshared : 0 < sharedMass model x)
    (u : U) (j : S → J) :
    sharedPlacementMass model x u j / sharedMass model x =
      (∏ s, localPosterior model x s u (j s)) /
        (contraction model.prior.weight (labelPosterior model x) *
          model.prior.weight u ^ (Fintype.card S - 1)) := by
  sorry

theorem sparse_contraction_error [DecidableEq S] [DecidableEq U]
    (hr : 0 < Fintype.card S) (prior : U → ℝ) (hp : ∀ u, 0 < prior u)
    (q : S → U → ℝ) (hq : ∀ s u, 0 ≤ q s u)
    (kept : S → Finset U) (M : S → ℝ) (hM0 : ∀ s, 0 ≤ M s)
    (hM : ∀ s u, q s u / prior u ≤ M s) :
    0 ≤ contraction prior q - sparseContraction prior q kept ∧
    contraction prior q - sparseContraction prior q kept ≤
      ∑ s, omittedMass q kept s * (∏ v ∈ Finset.univ.erase s, M v) := by
  sorry

theorem ratio_mean_one {Y : Type} [Fintype Y] (null alt : Law Y)
    (hsupport : Supported null alt) : testMean null (ratio null alt) = 1 := by
  sorry

theorem marginal_is_conditional_mean {C X : Type} [Fintype C] [Fintype X]
    (null alt : Law (C × X)) (hsupport : Supported null alt) (x : X) :
    sumPanel alt x / sumPanel null x = conditionalMeanRatio null alt x := by
  sorry

theorem strict_sensitivity_gain {C X : Type} [Fintype C] [Fintype X] (null alt : Law (C × X))
    (hsupport : Supported null alt) {t : ℝ} (ht : 0 < t)
    (hcross : ∃ x c₁ c₂, 0 < null.weight (c₁, x) ∧ 0 < null.weight (c₂, x) ∧
      ratio null alt (c₁, x) < t ∧ t < ratio null alt (c₂, x)) (test : X → ℝ)
    (htest : ∀ x, 0 ≤ test x ∧ test x ≤ 1)
    (hsize : testMean null (fun y => test y.2) ≤ testMean null (cutoff null alt t)) :
    testMean alt (fun y => test y.2) < testMean alt (cutoff null alt t) := by
  sorry

theorem example_panel_sensitivity :
    exampleMean exampleNull detectRare = 9/256 ∧
    exampleMean exampleAlt detectRare = 12/256 := by
  sorry

theorem example_words_only_upper (test : WordPair → ℝ) (htest : ∀ x, 0 ≤ test x ∧ test x ≤ 1)
    (hsize : exampleMean exampleNull (fun _ => test) ≤ 9/256) :
    exampleMean exampleAlt (fun _ => test) ≤ 45/1088 := by
  sorry

theorem example_words_only_attained :
    ∃ test : WordPair → ℝ, (∀ x, 0 ≤ test x ∧ test x ≤ 1) ∧
      exampleMean exampleNull (fun _ => test) = 9/256 ∧
      exampleMean exampleAlt (fun _ => test) = 45/1088 := by
  sorry

end MotifConsistencyChallenge
