module

public import CollessMoments.ClosedForms
public import CollessMoments.Queries
import all CollessMoments.Defs

public noncomputable section
namespace CollessMoments
open scoped BigOperators

theorem mean_clade_formula (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 1 ≤ n) :
    mean M t n = cladeSum M n (rootMean M t) :=
  mean_clade_formula_of_counts M t n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

theorem variance_clade_formula (M : Model) (t : Toll) (_hs : Symmetric t) (n : ℕ) (hn : 1 ≤ n) :
    variance M t n = cladeSum M n (rootVariance M t) :=
  variance_clade_formula_of_counts M t n hn (fun k hk =>
    expected_closed M n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)

theorem four_leaf_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : clades M n 4 * prob M 4 2 * (1-prob M 4 2) *
      (t 1 2+t 1 3)^2 ≤ variance M t n :=
  four_leaf_bound_of_count M t hs hz n hn (expected_closed M n 4 (by decide) hn)

theorem linear_bound (M : Model) (t : Toll) (hs : Symmetric t) (hz : ∀ i, t i i = 0)
    (n : ℕ) (hn : 4 ≤ n) : (n : ℝ)*(t 1 2+t 1 3)^2 /
      (if M = .yule then 45 else 80) ≤ variance M t n := by
  cases M
  · exact pda_linear_bound t hs hz n hn
  · exact yule_linear_bound t hs hz n hn

end CollessMoments
