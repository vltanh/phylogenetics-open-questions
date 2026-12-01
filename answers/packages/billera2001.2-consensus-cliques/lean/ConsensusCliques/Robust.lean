import ConsensusCliques.Basic

open scoped BigOperators
namespace ConsensusCliques

/-- The difference of signed dominance margins is 1-Lipschitz in L1. -/
theorem scalar_margin_stability (as bs ca cb ε : ℝ)
    (h : |as-bs| + |ca-cb| ≤ ε) :
    |(as-ca)-(bs-cb)| ≤ ε := by
  calc
    |(as-ca)-(bs-cb)| = |(as-bs)-(ca-cb)| := by ring
    _ ≤ |as-bs| + |ca-cb| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (as-bs) (-(ca-cb))
    _ ≤ ε := h

/-- A positive dominance gap survives any smaller total perturbation. -/
theorem positive_margin_stable (g g' ε : ℝ) (hg : ε < g)
    (h : |g'-g| ≤ ε) : 0 < g' := by
  have hd := neg_abs_le (g'-g)
  linarith

/-- A strictly negative margin remains negative under a smaller perturbation. -/
theorem negative_margin_stable (g g' ε : ℝ) (hg : g < -ε)
    (h : |g'-g| ≤ ε) : g' < 0 := by
  have hd := le_abs_self (g'-g)
  linarith

/-- Within a persistent ray and fixed total weight, the radius is L1 stable. -/
theorem length_stability (W g h ε : ℝ) (hW : 0 < W)
    (hg : |g-h| ≤ ε) : |g/W-h/W| ≤ ε/W := by
  rw [← sub_div, abs_div, abs_of_pos hW]
  exact div_le_div_of_nonneg_right hg hW.le

/-- A split cannot strictly dominate two incompatible alternatives at once. -/
theorem competing_winners_impossible (a b rest : ℝ) (hr : 0 ≤ rest)
    (ha : 2*a > a+b+rest) (hb : 2*b > a+b+rest) : False := by
  linarith

/-- Two majority observations can lose to one sufficiently long minority edge. -/
theorem frequency_reversal_fixture :
    2*(5:ℝ) > 1+1+5 ∧ 2*(1+1:ℝ) < 1+1+5 := by
  norm_num

end ConsensusCliques
