import BranchBootstrap.Defs

noncomputable section
open scoped BigOperators Classical
open MeasureTheory

namespace BranchBootstrapChallenge

theorem all_reset_positive {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (hpi : distribution pi) (x : Pattern q l) :
    copyLikelihood T pi x (fun _ => 0) = ∏ i : Fin l, pi (x i) := by
  sorry

theorem copy_basis_likelihood {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (hpi : distribution pi) (x : Pattern q l) (f : Fin e → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    evalBasis 1 (copyLikelihood T pi x) f = treeSiteLikelihood T pi f x := by
  sorry

theorem alignment_basis_likelihood {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (hpi : distribution pi) (alignment : List (Pattern q l)) (f : Fin e → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    evalBasis alignment.length (alignmentCoefficients T pi alignment) f =
      directAlignmentLikelihood T pi alignment f := by
  sorry

theorem beta_increment_ratio (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (i j : ℕ) :
    betaFunction (a + (i : ℝ)) (b + (j : ℝ)) / betaFunction a b = betaRatio a b i j := by
  sorry

theorem branch_mixture_density {q v e l : ℕ} (T : RootedTree v e l) (pi : Fin q → ℝ)
    (hpi : distribution pi) (alignment : List (Pattern q l)) (a b f : Fin e → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hf : ∀ j, 0 < f j ∧ f j < 1) :
    mixtureDensity alignment.length (alignmentCoefficients T pi alignment) a b f =
      directAlignmentLikelihood T pi alignment f * jointPrior a b f := by
  sorry

theorem triangular_division {e : ℕ} (a D : Coefficients e)
    (ha : 0 < a (fun _ => 0)) (c : Exponent e) :
    removeEquation c a (addSite a D) D = D c := by
  sorry

theorem division_unique_on_box {e m : ℕ} (a C D D' : Coefficients e)
    (ha : 0 < a (fun _ => 0))
    (hD : ∀ c ∈ degreeBox e m, D c = removeEquation c a C D)
    (hD' : ∀ c ∈ degreeBox e m, D' c = removeEquation c a C D') :
    ∀ c ∈ degreeBox e m, D c = D' c := by
  sorry

theorem independent_bootstrap_change_bound {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hd : 0 < d) (site : Fin n → Fin d) :
    expectedReplacements (m := m) site ≤ min (m : ℝ) (Real.sqrt ((m : ℝ) * ((d : ℝ)-1) / 2)) := by
  sorry

theorem independent_refresh_epochs {N Y : Type} (mu : N → ℝ) (posterior : N → Y → ℝ)
    (initial : N × Y) (outputs : List (N × Y)) :
    pathMass mu posterior initial outputs =
      (outputs.map fun next => mu next.1 * posterior next.1 next.2).prod := by
  sorry

end BranchBootstrapChallenge
