/- GENERATED. Entire canonical source replay, independent of main library. -/
import Mathlib

/- Canonical Basic source replay. -/


set_option autoImplicit false
open scoped BigOperators

namespace BHVConfidenceChallenge

/-- Exact margin of one alternative page: inward Euclidean support minus
outward radial support. The coordinates are supplied by the model. -/
def margin (v b : ℝ) : ℝ := v-b

/-- The only positive radial length permitted by a page margin. -/
noncomputable def rayRadius (m : ℝ) : ℝ := max m 0

/-- At most one alternative page is active. -/
def OnePositive {ι : Type*} (d : ι → ℝ) : Prop :=
  ∀ p q, p ≠ q → d p ≤ 0 ∨ d q ≤ 0

/-- Finite-sample deterministic comparison event on every page. -/
def Within {ι : Type*} (d h : ι → ℝ) (eps : ℝ) : Prop :=
  ∀ p, |h p - d p| ≤ eps

/-- Exact product squared radius certificate. -/
noncomputable def radiusSq {ι : Type*} [Fintype ι] (eps : ι → ℝ) : ℝ :=
  4 * ∑ j, (eps j)^2

/-- The unrooted cone is used only after the published/geometrically proved
identification with a product of Euclidean orthant wedges. -/
noncomputable def pageDist (p q : ℕ) (r s : ℝ) : ℝ :=
  if p = q then |r-s| else r+s

end BHVConfidenceChallenge


/- Canonical Risk source replay. -/


set_option autoImplicit false
namespace BHVConfidenceChallenge

/-- The mean objective on a candidate page is one quadratic in its radius. -/
theorem page_risk_expansion (C W rho v b : ℝ) :
    C + W*rho^2 - 2*rho*v + 2*b*rho =
    C + W*rho^2 - 2*rho*(margin v b) := by
  unfold margin
  ring

/-- A nonpositive margin is minimized at radius zero. -/
theorem page_nonpositive_min (W rho m : ℝ)
    (hW : 0 < W) (hr : 0 ≤ rho) (hm : m ≤ 0) :
    0 ≤ W*rho^2 - 2*rho*m := by
  nlinarith [sq_nonneg rho, mul_nonneg hr (neg_nonneg.mpr hm)]

/-- For a positive margin, the minimizing radius is m/W. -/
theorem page_square_gap (W rho m : ℝ) (hW : 0 < W) :
    (W*rho^2-2*rho*m) -
       (W*(m/W)^2-2*(m/W)*m) = W*(rho-m/W)^2 := by
  field_simp [ne_of_gt hW]
  ring

/-- An active page has positive length. -/
theorem positive_ray_length (W m : ℝ) (hW : 0 < W) (hm : 0 < m) :
    0 < m/W := by
  exact div_pos hm hW

/-- A page containing support energy dominates every alternative page.
This is the elementary uniqueness step from the page-mass inequalities. -/
theorem no_two_positive_from_masses
    (total lp lq up uq : ℝ)
    (hlp : 0 ≤ lp) (hlq : 0 ≤ lq)
    (hu : up ≤ lp) (hv : uq ≤ lq)
    (hsum : lp + lq ≤ total)
    (hp : 0 < up - (total - lp)) :
    uq - (total-lq) < 0 := by
  linarith

end BHVConfidenceChallenge


/- Canonical Certificate source replay. -/


set_option autoImplicit false
namespace BHVConfidenceChallenge

/-- No false positive page selection on the joint concentration event. -/
theorem positive_page_certificate {hat d eps : ℝ}
    (h : |hat-d| ≤ eps) (hc : eps < hat) : 0 < d := by
  have hh := (abs_le.mp h).2
  linarith

/-- No false sticky-origin selection on the joint concentration event. -/
theorem negative_page_certificate {hat d eps : ℝ}
    (h : |hat-d| ≤ eps) (hc : hat < -eps) : d < 0 := by
  have hh := (abs_le.mp h).1
  linarith

/-- Every strictly positive page margin is unique. -/
theorem unique_positive_page {ι : Type*} {d : ι → ℝ} (h : OnePositive d)
    {p q : ι} (hp : 0 < d p) (hq : 0 < d q) : p=q := by
  by_contra hneq
  rcases h p q hneq with hnp | hnq
  · linarith
  · linarith

/-- The positive-part map is 1-Lipschitz, including sticky boundary ties. -/
theorem rayRadius_lipschitz (a b : ℝ) :
    |rayRadius a - rayRadius b| ≤ |a-b| := by
  have hab : a ≤ b+|a-b| := by
    have hh := le_abs_self (a-b)
    linarith
  have hba : b ≤ a+|a-b| := by
    have hh := neg_le_abs (a-b)
    linarith
  have h₁ : rayRadius a ≤ rayRadius b + |a-b| := by
    unfold rayRadius
    apply max_le
    · exact hab.trans (add_le_add_right (le_max_left b 0) _)
    · exact add_nonneg (le_max_right b 0) (abs_nonneg _)
  have h₂ : rayRadius b ≤ rayRadius a + |a-b| := by
    unfold rayRadius
    apply max_le
    · exact hba.trans (add_le_add_right (le_max_left a 0) _)
    · exact add_nonneg (le_max_right a 0) (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith

/-- A strict population winner is not compatible with any distinct
empirical winner, unless it is within eps of the boundary. -/
theorem switched_winners_bound {ι : Type*} {d hat : ι → ℝ}
    {eps : ℝ} (h : Within d hat eps)
    (hpairs : OnePositive d) (hhatpairs : OnePositive hat)
    {p q : ι} (hp : 0 < d p) (hq : 0 < hat q) (hne : p ≠ q) :
    d p + hat q ≤ 2*eps := by
  have hdp : d q ≤ 0 := by
    rcases hpairs p q hne with hnp | hnq
    · linarith
    · exact hnq
  have hhp : hat p ≤ 0 := by
    rcases hhatpairs p q hne with hnp | hnq
    · exact hnp
    · linarith
  have h₁ := (abs_le.mp (h p)).1
  have h₂ := (abs_le.mp (h q)).2
  linarith

/-- If both estimates use the same page, their radial parts differ by at
most the margin error. The vector-direction analogue is proved on paper
using firm nonexpansivity of Euclidean vector soft thresholding. -/
theorem same_page_radial_bound {m hat eps : ℝ}
    (h : |hat-m| ≤ eps) :
    |rayRadius hat-rayRadius m| ≤ eps := by
  exact (rayRadius_lipschitz hat m).trans h

/-- If both selected different pages, the intrinsic wedge distance is
exactly the sum of their positive radii, bounded by 2eps. -/
theorem switched_page_distance_bound {ι : Type*} {d hat : ι → ℝ}
    {eps : ℝ} (h : Within d hat eps)
    (hpairs : OnePositive d) (hhatpairs : OnePositive hat)
    {p q : ι} (hp : 0 < d p) (hq : 0 < hat q) (hne : p ≠ q) :
    rayRadius (d p) + rayRadius (hat q) ≤ 2*eps := by
  rw [rayRadius, max_eq_left (le_of_lt hp), rayRadius, max_eq_left (le_of_lt hq)]
  exact switched_winners_bound h hpairs hhatpairs hp hq hne

/-- Quantitative stability when exactly one side is the origin. -/
theorem missed_positive_bound {m hat eps : ℝ}
    (h : |hat-m| ≤ eps) (hm : 0 < m) (hhat : hat ≤ 0) :
    m ≤ eps := by
  have hh := (abs_le.mp h).1
  linarith

/-- Certifying all estimated pages negative certifies a sticky population origin. -/
theorem certify_origin {ι : Type*} {d hat : ι → ℝ} {eps : ℝ}
    (h : Within d hat eps) (hn : ∀ p, hat p < -eps) :
    ∀ p, d p < 0 := by
  intro p
  exact negative_page_certificate (h p) (hn p)

end BHVConfidenceChallenge


/- Canonical Concentration source replay. -/


set_option autoImplicit false
open scoped BigOperators
namespace BHVConfidenceChallenge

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

end BHVConfidenceChallenge


/- Canonical Boundary source replay. -/


set_option autoImplicit false
namespace BHVConfidenceChallenge

/-- Unbounded contamination: any fixed finite radius is defeated by a
large enough rare outlier, even inside a single Euclidean BHV ray. -/
theorem unbounded_contamination (p R : ℝ) (hp : 0 < p) :
    ∃ L : ℝ, 0 < L ∧ R < p*L := by
  let L : ℝ := (|R|+1)/p
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (by positivity) hp
  refine ⟨L, hL, ?_⟩
  have h : p*L = |R|+1 := by
    dsimp [L]
    field_simp [ne_of_gt hp]
    ring
  rw [h]
  linarith [le_abs_self R]

/-- A rare-outlier law yields exact all-zero sample probability.
The probability interpretation of independent draws is mathematical
background; this target records the finite product calculation. -/
theorem zero_sample_probability (p : ℝ) (n : ℕ) :
    (∏ _i ∈ Finset.range n, (1-p)) = (1-p)^n := by
  simp

end BHVConfidenceChallenge

