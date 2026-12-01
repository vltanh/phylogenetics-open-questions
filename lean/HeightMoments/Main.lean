module
public import HeightMoments.Defs
public noncomputable section
namespace HeightMoments
open Filter Topology
open scoped BigOperators

theorem nilpotence (M : Model) (n : ℕ) (hn : 2 ≤ n) : (Q M n)^(n-1) = 0 := by
  sorry

theorem partition_tail (M : Model) (n h : ℕ) (hn : 2 ≤ n) :
    1-cdf M n h = rowSum (Q M n ^ h) := by
  sorry

theorem height_determinant (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = (border M n z).det := by
  sorry

theorem adjugate_mean (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = rowSum (R M n) := by
  sorry

theorem adjugate_variance (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = rowSum (2 • (R M n)^2 - R M n) - (rowSum (R M n))^2 := by
  sorry

theorem factorial_moments (M : Model) (n r : ℕ) (hn : 1 ≤ n) :
    (average M n (fun t => (t.height.descFactorial r : ℚ)) : ℝ) =
      iteratedDeriv r (fun z : ℝ => ∑ t ∈ allTrees n, (t.weight M : ℝ) * z^t.height / (total M n : ℝ)) 1 := by
  sorry

theorem published_cutoff (M : Model) (h k : ℕ) :
    cutoff M (h+1) (k+1) =
      (∑ i ∈ Finset.range (k+1), cutoff M h i * cutoff M h (k-i)) /
      (if M = .yule then (k+1 : ℚ) else 1) := by
  sorry

theorem common_denominator (N k h : ℕ) (hk : k < N) :
    ∃ a : ℕ, (a : ℚ) = (N-1).factorial * cutoff .yule h k := by
  sorry

theorem uniform_variance_asymptotic :
    Tendsto (fun n : ℕ => (variance .uniform n : ℝ) / n) atTop
      (𝓝 (4*Real.pi^2/3-4*Real.pi)) := by
  sorry

theorem yule_variance_bounded : ∃ C : ℝ, ∀ n : ℕ, (variance .yule n : ℝ) ≤ C := by
  sorry

end HeightMoments
