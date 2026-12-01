module
public import SShape.Main
public noncomputable section
namespace SShapeChallenge
open SShape Filter Topology
open scoped BigOperators

theorem hook_identity (t : Tree) : t.score=Real.log t.hook := by
  apply SShape.hook_identity <;> assumption

theorem yule_probability (t : Tree) :
    (t.weight .yule : ℝ)/total .yule t.size=Real.exp (-t.score) := by
  apply SShape.yule_probability <;> assumption

theorem finite_mean (M : Model) (n : ℕ) (hn : 1≤n) : mean M n=mu M n := by
  apply SShape.finite_mean <;> assumption

theorem finite_variance (M : Model) (n : ℕ) (hn : 1≤n) :
    variance M n=∑ k ∈ Finset.Icc 2 n, clade M n k*rootVar M k := by
  apply SShape.finite_variance <;> assumption

theorem uniform_mean_expansion : ∃ C : ℝ, ∀ n : ℕ, 1≤n →
    |mean .uniform n-muConstant*n+2*Real.sqrt (Real.pi*(n-1 : ℕ))|≤C := by
  apply SShape.uniform_mean_expansion <;> assumption

theorem uniform_variance_limit :
    Tendsto (fun n : ℕ => variance .uniform n/((n : ℝ)*Real.log n)) atTop
      (𝓝 (8*(1-Real.log 2))) := by
  apply SShape.uniform_variance_limit <;> assumption

theorem standardized_limits (M : Model) (x : ℝ) :
    Tendsto (fun n : ℕ => standardizedCDF M n x) atTop (𝓝 (normalCDF x)) := by
  apply SShape.standardized_limits <;> assumption

theorem plane_cherries (n j : ℕ) (hn : 2≤n) (hj : 1≤j ∧ 2*j≤n) :
    ((allTrees n).filter (fun t => t.cherries=j)).card =
      cat (j-1)*(n-2).choose (2*j-2)*2^(n-2*j) := by
  apply SShape.plane_cherries <;> assumption

theorem exponential_test :
    ∃ A c : ℝ, 0<A ∧ 0<c ∧ ∀ M n, 1≤n →
      error M n ≤ A*Real.exp (-c*n) := by
  apply SShape.exponential_test <;> assumption
end SShapeChallenge
