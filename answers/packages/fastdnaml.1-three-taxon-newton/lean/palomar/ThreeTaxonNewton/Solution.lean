import ThreeTaxonNewton.Main

/-! Proofs of exactly the independent Challenge statements. -/

noncomputable section
namespace ThreeTaxonNewtonChallenge
open ThreeTaxonNewton Set

theorem likelihood_factorization (x : ℝ) :
    likelihood x = likelihoodScale * scaledLikelihood x := by
  exact ThreeTaxonNewton.likelihood_factorization x

theorem two_interior_peaks : ∃ r s : ℝ,
    StrictPeak likelihood (83/1000) (21/250) r ∧
    StrictPeak likelihood (17/20) (43/50) s ∧ r < s := by
  exact ThreeTaxonNewton.two_interior_peaks

theorem suboptimal_newton_fixed_point : ∃ r : ℝ,
    StrictPeak likelihood (83/1000) (21/250) r ∧
    likelihood r < likelihood (17/20) ∧ score r = 0 ∧
    deriv score r < 0 ∧ newtonStep r = r := by
  exact ThreeTaxonNewton.suboptimal_newton_fixed_point

theorem suboptimal_branch_length_newton_fixed_point : ∃ t : ℝ,
    0 < t ∧ branchLikelihood t < branchLikelihood (-2*Real.log (17/20)) ∧
    branchScore t = 0 ∧ deriv branchScore t < 0 ∧ branchNewtonStep t = t := by
  exact ThreeTaxonNewton.suboptimal_branch_length_newton_fixed_point

theorem replicated_quantitative_peak (m : ℕ) (hm : 0 < m) : ∃ r : ℝ,
    StrictPeak (fun x => likelihood x ^ m) (83/1000) (21/250) r ∧
    (1001/1000 : ℝ)^m * likelihood r^m < likelihood (17/20)^m := by
  exact ThreeTaxonNewton.replicated_quantitative_peak m hm

theorem balanced_base_counts (t : Fin 3) (a : DNA) : balancedBaseCount t a = 13 := by
  exact ThreeTaxonNewton.balanced_base_counts t a

theorem balanced_likelihood (x : ℝ) : balancedLikelihood x = likelihood x ^ 4 := by
  exact ThreeTaxonNewton.balanced_likelihood x

theorem balanced_suboptimal_peak : ∃ r : ℝ,
    StrictPeak balancedLikelihood (83/1000) (21/250) r ∧
    (1001/1000 : ℝ)^4 * balancedLikelihood r < balancedLikelihood (17/20) := by
  exact ThreeTaxonNewton.balanced_suboptimal_peak

end ThreeTaxonNewtonChallenge
