/- GENERATED. Independent target skeleton; holes only here. -/
import Mathlib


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


set_option autoImplicit false
namespace BHVConfidenceChallenge
theorem page_risk_expansion (C W rho v b : ℝ) :
    C + W*rho^2 - 2*rho*v + 2*b*rho =
    C + W*rho^2 - 2*rho*(margin v b) := by
  sorry

theorem page_nonpositive_min (W rho m : ℝ)
    (hW : 0 < W) (hr : 0 ≤ rho) (hm : m ≤ 0) :
    0 ≤ W*rho^2 - 2*rho*m := by
  sorry

theorem page_square_gap (W rho m : ℝ) (hW : 0 < W) :
    (W*rho^2-2*rho*m) -
       (W*(m/W)^2-2*(m/W)*m) = W*(rho-m/W)^2 := by
  sorry

theorem positive_ray_length (W m : ℝ) (hW : 0 < W) (hm : 0 < m) :
    0 < m/W := by
  sorry

theorem no_two_positive_from_masses
    (total lp lq up uq : ℝ)
    (hlp : 0 ≤ lp) (hlq : 0 ≤ lq)
    (hu : up ≤ lp) (hv : uq ≤ lq)
    (hsum : lp + lq ≤ total)
    (hp : 0 < up - (total - lp)) :
    uq - (total-lq) < 0 := by
  sorry

end BHVConfidenceChallenge

set_option autoImplicit false
namespace BHVConfidenceChallenge
theorem positive_page_certificate {hat d eps : ℝ}
    (h : |hat-d| ≤ eps) (hc : eps < hat) : 0 < d := by
  sorry

theorem negative_page_certificate {hat d eps : ℝ}
    (h : |hat-d| ≤ eps) (hc : hat < -eps) : d < 0 := by
  sorry

theorem unique_positive_page {ι : Type*} {d : ι → ℝ} (h : OnePositive d)
    {p q : ι} (hp : 0 < d p) (hq : 0 < d q) : p=q := by
  sorry

theorem rayRadius_lipschitz (a b : ℝ) :
    |rayRadius a - rayRadius b| ≤ |a-b| := by
  sorry

theorem switched_winners_bound {ι : Type*} {d hat : ι → ℝ}
    {eps : ℝ} (h : Within d hat eps)
    (hpairs : OnePositive d) (hhatpairs : OnePositive hat)
    {p q : ι} (hp : 0 < d p) (hq : 0 < hat q) (hne : p ≠ q) :
    d p + hat q ≤ 2*eps := by
  sorry

theorem same_page_radial_bound {m hat eps : ℝ}
    (h : |hat-m| ≤ eps) :
    |rayRadius hat-rayRadius m| ≤ eps := by
  sorry

theorem switched_page_distance_bound {ι : Type*} {d hat : ι → ℝ}
    {eps : ℝ} (h : Within d hat eps)
    (hpairs : OnePositive d) (hhatpairs : OnePositive hat)
    {p q : ι} (hp : 0 < d p) (hq : 0 < hat q) (hne : p ≠ q) :
    rayRadius (d p) + rayRadius (hat q) ≤ 2*eps := by
  sorry

theorem missed_positive_bound {m hat eps : ℝ}
    (h : |hat-m| ≤ eps) (hm : 0 < m) (hhat : hat ≤ 0) :
    m ≤ eps := by
  sorry

theorem certify_origin {ι : Type*} {d hat : ι → ℝ} {eps : ℝ}
    (h : Within d hat eps) (hn : ∀ p, hat p < -eps) :
    ∀ p, d p < 0 := by
  sorry

end BHVConfidenceChallenge

set_option autoImplicit false
namespace BHVConfidenceChallenge
theorem product_confidence_radius {ι : Type*} [Fintype ι]
    (d eps : ι → ℝ) (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 2*eps i)
    (heps : ∀ i, 0 ≤ eps i) :
    (∑ i, (d i)^2) ≤ radiusSq eps := by
  sorry

theorem dyadic_probability_certificate (M k : ℕ) (delta badProb : ℝ)
    (hbad : badProb ≤ 3*(M:ℝ)/(2:ℝ)^k)
    (hdyad : 3*(M:ℝ) ≤ delta*(2:ℝ)^k) :
    badProb ≤ delta := by
  sorry

theorem rounded_margin_positive {hat delta eps exactEps : ℝ}
    (hh : |hat-delta| ≤ exactEps) (hr : exactEps ≤ eps)
    (hw : eps < hat) : 0 < delta := by
  sorry

theorem rounded_margin_negative {hat delta eps exactEps : ℝ}
    (hh : |hat-delta| ≤ exactEps) (hr : exactEps ≤ eps)
    (hw : hat < -eps) : delta < 0 := by
  sorry

theorem radius_sq_nonnegative {ι : Type*} [Fintype ι]
    (eps : ι → ℝ) : 0 ≤ radiusSq eps := by
  sorry

theorem coverage_from_good_event (bad success delta : ℝ)
    (hbad : bad ≤ delta) (hcover : 1-success ≤ bad) :
    1-delta ≤ success := by
  sorry

end BHVConfidenceChallenge

set_option autoImplicit false
namespace BHVConfidenceChallenge
theorem unbounded_contamination (p R : ℝ) (hp : 0 < p) :
    ∃ L : ℝ, 0 < L ∧ R < p*L := by
  sorry

theorem zero_sample_probability (p : ℝ) (n : ℕ) :
    (∏ _i ∈ Finset.range n, (1-p)) = (1-p)^n := by
  sorry

end BHVConfidenceChallenge
