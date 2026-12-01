module
public import IMoments.Defs
public noncomputable section
namespace IMoments
open Filter Topology
open scoped BigOperators

theorem five_yule : moment .yule false true 5 1 = 5/12 ∧
    moment .yule true true 5 1 = 3/8 := by
  sorry

theorem root_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 4 ≤ n) :
    average M n (fun t => (rootScore c t)^r) = rootMoment M c n r := by
  sorry

theorem marked_recursion (M : Model) (c : Bool) (n r : ℕ) (hn : 2 ≤ n) (hr : r ≤ 2) :
    marked M c n r = Polynomial.X^(if 4≤n then 1 else 0) *
      ∑ i ∈ Finset.Ico 1 n, Polynomial.C (split M n i) * combine M c n i r := by
  sorry

theorem total_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c false n r = (marked M c n r).eval 1 := by
  sorry

theorem mean_moments (M : Model) (c : Bool) (n r : ℕ) (hn : 1 ≤ n) (hr : r=1 ∨ r=2) :
    moment M c true n r = ∑ k ∈ Finset.Icc 1 n, (marked M c n r).coeff k/(k : ℝ)^r := by
  sorry

theorem eligible_lower_bound (t : Tree) : t.size ≤ 3*(t.eligible+1) := by
  sorry

theorem corrected_yule_total (n : ℕ) (hn : 4 ≤ n) :
    moment .yule true false n 1 = (n : ℝ)/4-1/2 := by
  sorry

theorem yule_bias_rate (c : Bool) : ∃ C : ℝ, ∀ n : ℕ, 4≤n →
    |moment .yule c true n 1-yuleLimit c| ≤ C/n := by
  sorry

theorem yule_variance_rate (c : Bool) : ∃ C : ℝ, ∀ n : ℕ, 4≤n →
    variance .yule c true n ≤ C/n := by
  sorry

theorem uniform_quadratic_limit (c : Bool) :
    Tendsto (fun n : ℕ => average .uniform n (fun t => (t.stat c true-uniformLimit c)^2))
      atTop (𝓝 0) := by
  sorry

end IMoments
