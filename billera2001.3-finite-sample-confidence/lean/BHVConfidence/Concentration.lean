import BHVConfidence.Certificate

set_option autoImplicit false
open scoped BigOperators
namespace BHVConfidence

/-- Finite-product Euclidean upper certificate, from pagewise bounds.
The geometric factorization is proved in the paper, not defined here. -/
theorem product_confidence_radius {ι : Type*} [Fintype ι]
    (d eps : ι → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 2*eps i)
    (heps : ∀ i, 0 ≤ eps i) :
    (∑ i, (d i)^2) ≤ radiusSq eps := by
  classical
  unfold radiusSq
  have h : (∑ i, (d i)^2) ≤ ∑ i, 4*(eps i)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    have hnon := (hd i).1
    have hcap := (hd i).2
    have hp := heps i
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hcap)]
  calc
    _ ≤ ∑ i, 4*(eps i)^2 := h
    _ = 4*(∑ i, (eps i)^2) := by simp [Finset.mul_sum]

/-- All the tail-union and integer rounding is reduced to rational algebra.
The probabilistic inequalities producing the bound `badProb` are the
published McDiarmid/Hoeffding inputs, not axioms added to Lean. -/
theorem dyadic_probability_certificate (M k : ℕ) (delta badProb : ℝ)
    (hbad : badProb ≤ 3*(M:ℝ)/(2:ℝ)^k)
    (hdyad : 3*(M:ℝ) ≤ delta*(2:ℝ)^k) :
    badProb ≤ delta := by
  have hk : 0 < (2:ℝ)^k := pow_pos (by norm_num) k
  have hb : 3*(M:ℝ)/(2:ℝ)^k ≤ delta :=
    (div_le_iff₀ hk).mpr hdyad
  exact hbad.trans hb

/-- Adding an upper rounding margin does not invalidate a positive test. -/
theorem rounded_margin_positive {hat delta eps exactEps : ℝ}
    (hh : |hat-delta| ≤ exactEps) (hr : exactEps ≤ eps)
    (hw : eps < hat) : 0 < delta := by
  exact positive_page_certificate (hh.trans hr) hw

/-- Adding an upper rounding margin does not invalidate an origin test. -/
theorem rounded_margin_negative {hat delta eps exactEps : ℝ}
    (hh : |hat-delta| ≤ exactEps) (hr : exactEps ≤ eps)
    (hw : hat < -eps) : delta < 0 := by
  exact negative_page_certificate (hh.trans hr) (by linarith)

/-- The radicand of a component confidence ball is nonnegative. -/
theorem radius_sq_nonnegative {ι : Type*} [Fintype ι]
    (eps : ι → ℝ) : 0 ≤ radiusSq eps := by
  unfold radiusSq
  positivity

/-- A deterministic good-event implication transfers any external
finite-sample failure bound to a coverage statement. -/
theorem coverage_from_good_event (bad success delta : ℝ)
    (hbad : bad ≤ delta) (hcover : 1-success ≤ bad) :
    1-delta ≤ success := by linarith

end BHVConfidence
