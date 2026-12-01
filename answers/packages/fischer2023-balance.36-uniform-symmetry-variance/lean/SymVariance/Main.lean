module
public import SymVariance.Defs
public noncomputable section
namespace SymVariance
open Filter Topology
open scoped BigOperators

/-- Model bridge, Bóna and Flajolet (4). -/
theorem label_count (s : Shape) :
    (decorations s).card * 2 ^ s.sym = s.size.factorial := by
  sorry

/-- Fischer et al. Corollary 18.2 on the literal finite uniform labelled sample. -/
theorem complement_variance (n : ℕ) (hn : 0 < n) : indexVar n = symVar n := by
  sorry

theorem coefficient_variance (n : ℕ) (hn : 0 < n) : symVar n = coefficientVariance n := by
  sorry

/-- The even case supplies the diagonal correction in Lemma 1 of Bóna–Flajolet. -/
theorem coefficients (n : ℕ) (hn : 2 ≤ n) (u : ℝ) :
    2 * P n u = (∑ i ∈ Finset.Icc 1 (n-1), P i u * P (n-i) u) +
      (if 2 ∣ n then (2*u-1) * P (n/2) (u^2) else 0) := by
  sorry

/-- Theorem 2, geometric error bounds for truncating each of the three series. -/
theorem coefficient_tails (N : ℕ) :
    let d : ℝ := (1/2 : ℝ)^(N+1)
    let D : ℝ := 2 * ((N : ℝ)+2) * (1/2 : ℝ)^N
    (total hTerm - upto hTerm N ∈ Set.Icc 0 d) ∧
    (total zTerm - upto zTerm N ∈ Set.Icc 0 D) ∧
    (total uTerm - upto uTerm N ∈ Set.Icc 0 D) := by
  sorry

/-- Theorems 1 and 2, with the slope specified by the bivariate shape series. -/
theorem asymptotic_variance :
    ∃ b : ℝ, Tendsto (fun n : ℕ => indexVar n - slope*(n : ℝ) - b) atTop (𝓝 0) := by
  sorry

theorem certified_slope :
    (1049440415313 : ℝ) / 10^13 < slope ∧ slope < (1049440415319 : ℝ) / 10^13 := by
  sorry

theorem residual (p q : ℝ) :
    Tendsto (fun n : ℕ => (indexVar n - (p*(n : ℝ)+q)) / (n : ℝ)) atTop (𝓝 (slope - p)) := by
  sorry

theorem four_leaf_variance : indexVar 4 = 16/25 := by
  sorry

end SymVariance
