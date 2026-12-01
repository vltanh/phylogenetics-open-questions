module
public import HeightMoments.Main
public noncomputable section
namespace HeightMomentsChallenge
open HeightMoments Filter Topology
open scoped BigOperators

theorem nilpotence (M : Model) (n : ℕ) (hn : 2 ≤ n) : (Q M n)^(n-1) = 0 := by
  apply HeightMoments.nilpotence <;> assumption

theorem partition_tail (M : Model) (n h : ℕ) (hn : 2 ≤ n) :
    1-cdf M n h = rowSum (Q M n ^ h) := by
  apply HeightMoments.partition_tail <;> assumption

theorem height_determinant (M : Model) (n : ℕ) (hn : 1 ≤ n) (z : ℚ) :
    pgf M n z = (border M n z).det := by
  apply HeightMoments.height_determinant <;> assumption

theorem adjugate_mean (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    mean M n = rowSum (R M n) := by
  apply HeightMoments.adjugate_mean <;> assumption

theorem adjugate_variance (M : Model) (n : ℕ) (hn : 1 ≤ n) :
    variance M n = rowSum (2 • (R M n)^2 - R M n) - (rowSum (R M n))^2 := by
  apply HeightMoments.adjugate_variance <;> assumption

theorem factorial_moments (M : Model) (n r : ℕ) (hn : 1 ≤ n) :
    (average M n (fun t => (t.height.descFactorial r : ℚ)) : ℝ) =
      iteratedDeriv r (fun z : ℝ => ∑ t ∈ allTrees n, (t.weight M : ℝ) * z^t.height / (total M n : ℝ)) 1 := by
  apply HeightMoments.factorial_moments <;> assumption

theorem published_cutoff (M : Model) (h k : ℕ) :
    cutoff M (h+1) (k+1) =
      (∑ i ∈ Finset.range (k+1), cutoff M h i * cutoff M h (k-i)) /
      (if M = .yule then (k+1 : ℚ) else 1) := by
  apply HeightMoments.published_cutoff <;> assumption

theorem common_denominator (N k h : ℕ) (hk : k < N) :
    ∃ a : ℕ, (a : ℚ) = (N-1).factorial * cutoff .yule h k := by
  apply HeightMoments.common_denominator <;> assumption

theorem uniform_variance_asymptotic :
    Tendsto (fun n : ℕ => (variance .uniform n : ℝ) / n) atTop
      (𝓝 (4*Real.pi^2/3-4*Real.pi)) := by
  apply HeightMoments.uniform_variance_asymptotic <;> assumption

theorem yule_variance_bounded : ∃ C : ℝ, ∀ n : ℕ, (variance .yule n : ℝ) ≤ C := by
  apply HeightMoments.yule_variance_bounded <;> assumption
end HeightMomentsChallenge
