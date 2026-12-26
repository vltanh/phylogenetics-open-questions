module
public import SymVariance.Main
public noncomputable section
namespace SymVarianceChallenge
open SymVariance Filter Topology
open scoped BigOperators

theorem label_count (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  apply SymVariance.label_count <;> assumption

theorem complement_variance (n : ℕ) (hn : 0 < n) : indexVar n = symVar n := by
  apply SymVariance.complement_variance <;> assumption

theorem coefficient_variance (n : ℕ) (hn : 0 < n) : symVar n = coefficientVariance n := by
  apply SymVariance.coefficient_variance <;> assumption

theorem coefficients (n : ℕ) (hn : 2 ≤ n) (u : ℝ) :
    2 * P n u = (∑ i ∈ Finset.Icc 1 (n-1), P i u * P (n-i) u) +
      (if 2 ∣ n then (2*u-1) * P (n/2) (u^2) else 0) := by
  apply SymVariance.coefficients <;> assumption

theorem coefficient_tails (N : ℕ) :
    let d : ℝ := (1/2 : ℝ)^(N+1)
    let D : ℝ := 2 * ((N : ℝ)+2) * (1/2 : ℝ)^N
    (total hTerm - upto hTerm N ∈ Set.Icc 0 d) ∧
    (total zTerm - upto zTerm N ∈ Set.Icc 0 D) ∧
    (total uTerm - upto uTerm N ∈ Set.Icc 0 D) := by
  apply SymVariance.coefficient_tails <;> assumption

theorem asymptotic_variance :
    ∃ b : ℝ, Tendsto (fun n : ℕ => indexVar n - slope*(n : ℝ) - b) atTop (𝓝 0) := by
  apply SymVariance.asymptotic_variance <;> assumption

theorem certified_slope :
    (1049440415313 : ℝ) / 10^13 < slope ∧ slope < (1049440415319 : ℝ) / 10^13 := by
  apply SymVariance.certified_slope <;> assumption

theorem residual (p q : ℝ) :
    Tendsto (fun n : ℕ => (indexVar n - (p*(n : ℝ)+q)) / (n : ℝ)) atTop (𝓝 (slope - p)) := by
  apply SymVariance.residual <;> assumption

theorem four_leaf_variance : indexVar 4 = 16/25 := by
  apply SymVariance.four_leaf_variance <;> assumption
end SymVarianceChallenge
