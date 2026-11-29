import ThreeTaxonNewton.Defs

noncomputable section
namespace ThreeTaxonNewton
open Set

/-- Each row is a probability vector on the physical closed interval. -/
theorem transition_stochastic {x : ℝ} (hx : x ∈ Icc 0 1) (i : DNA) :
    (∀ j : DNA, 0 ≤ transition x i j) ∧ ∑ j : DNA, transition x i j = 1 := by
  have hx0 : 0 ≤ x := hx.1
  constructor
  · intro j
    unfold transition
    split_ifs
    · positivity
    · have h := mul_nonneg (show 0 ≤ 1-x by linarith [hx.2])
        (show 0 ≤ 1+2*x by linarith [hx.1])
      nlinarith
    · linarith [hx.2]
  · fin_cases i <;> norm_num [transition, Fin.sum_univ_succ] <;> ring

/-- Multiplication of branch Fourier coordinates is composition of transitions. -/
theorem transition_semigroup (x y : ℝ) (i j : DNA) :
    (∑ h : DNA, transition x i h * transition y h j) = transition (x*y) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [transition, Fin.sum_univ_succ] <;> ring

/-- Exact probabilities of the three observed patterns, obtained by summing all
four root states, with both fixed pendant coordinates equal to 1/6. -/
theorem three_pattern_probabilities (x : ℝ) :
    siteProbability x (1/6) (1/6) 0 0 2 = (5/6912)*q₁ x ∧
    siteProbability x (1/6) (1/6) 0 1 1 = (1/41472)*q₂ x ∧
    siteProbability x (1/6) (1/6) 0 2 3 = (5/41472)*q₃ x := by
  constructor
  · norm_num [siteProbability, transition, Fin.sum_univ_succ, q₁] <;> ring
  constructor
  · norm_num [siteProbability, transition, Fin.sum_univ_succ, q₂] <;> ring
  · norm_num [siteProbability, transition, Fin.sum_univ_succ, q₃] <;> ring

/-- The certificate polynomial is the actual alignment likelihood times a
positive constant independent of the optimized branch. -/
theorem likelihood_factorization (x : ℝ) :
    likelihood x = likelihoodScale * scaledLikelihood x := by
  obtain ⟨h₁,h₂,h₃⟩ := three_pattern_probabilities x
  rw [likelihood, h₁, h₂, h₃]
  unfold likelihoodScale scaledLikelihood
  ring

theorem scale_pos : 0 < likelihoodScale := by
  unfold likelihoodScale
  positivity

theorem factors_pos {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < q₁ x ∧ 0 < q₂ x ∧ 0 < q₃ x := by
  have hsq : x^2 ≤ x := by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  dsimp [q₁, q₂, q₃]
  constructor
  · positivity
  constructor <;> nlinarith [hx.1, hx.2]

theorem scaledLikelihood_pos {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < scaledLikelihood x := by
  obtain ⟨h₁,h₂,h₃⟩ := factors_pos hx
  unfold scaledLikelihood
  positivity

theorem likelihood_pos {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < likelihood x := by
  rw [likelihood_factorization]
  exact mul_pos scale_pos (scaledLikelihood_pos hx)

theorem denominator_pos {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < denominator x := by
  obtain ⟨h₁,h₂,h₃⟩ := factors_pos hx
  unfold denominator
  positivity

/-- The translated alignment has exactly thirteen copies of every base in
 each taxon, so its empirical base frequencies are uniform. -/
theorem balanced_base_counts (t : Fin 3) (a : DNA) : balancedBaseCount t a = 13 := by
  fin_cases t <;> fin_cases a <;>
    norm_num [balancedBaseCount, multiplicity, patternBase, translate, Fin.sum_univ_succ]

theorem translated_pattern_probabilities (x : ℝ) (k : DNA) :
    siteProbability x (1/6) (1/6) (translate k 0) (translate k 0) (translate k 2) =
      siteProbability x (1/6) (1/6) 0 0 2 ∧
    siteProbability x (1/6) (1/6) (translate k 0) (translate k 1) (translate k 1) =
      siteProbability x (1/6) (1/6) 0 1 1 ∧
    siteProbability x (1/6) (1/6) (translate k 0) (translate k 2) (translate k 3) =
      siteProbability x (1/6) (1/6) 0 2 3 := by
  fin_cases k <;>
    norm_num [siteProbability, transition, translate, Fin.sum_univ_succ] <;>
    constructor <;> try constructor <;> ring

/-- Symmetrization raises the actual likelihood to its fourth power. -/
theorem balanced_likelihood (x : ℝ) : balancedLikelihood x = likelihood x ^ 4 := by
  unfold balancedLikelihood
  calc
    _ = ∏ _k : DNA, likelihood x := by
      apply Finset.prod_congr rfl
      intro k _
      obtain ⟨h₁,h₂,h₃⟩ := translated_pattern_probabilities x k
      rw [h₁,h₂,h₃]
      rfl
    _ = likelihood x ^ 4 := by simp

end ThreeTaxonNewton
