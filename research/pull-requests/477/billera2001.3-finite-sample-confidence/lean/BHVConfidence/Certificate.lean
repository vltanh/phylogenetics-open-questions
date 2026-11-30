import BHVConfidence.Risk

set_option autoImplicit false
namespace BHVConfidence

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

end BHVConfidence
