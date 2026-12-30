module
public import FounderARG.Core

public section

open scoped BigOperators

namespace FounderARG

open TwoSites

private theorem states :
    (Finset.univ : Finset TwoSites) = {ff, f, abf, ab, bf, af, aabb, abb, aab} := by
  decide

theorem two_site_generator_terms (c r : ℝ) :
    let Q : Matrix TwoSites TwoSites ℝ := Matrix.of (twoGenerator c r)
    Q ff f = c ∧ (Q * Q) ff f = -c * (c + 3*r) ∧
      (∑ x ∈ siteOneCoalesced, Q ff x * Q x f) = -(c*r) := by
  dsimp only
  refine ⟨by simp [twoGenerator, offDiagonal], ?_, ?_⟩
  · rw [Matrix.mul_apply, states]
    norm_num [Matrix.of_apply, twoGenerator, states, offDiagonal]
    ring
  · norm_num [Matrix.of_apply, twoGenerator, states, offDiagonal, siteOneCoalesced]

/-- The ratio of the first two terms of the marked founder bridge has the stated excess slope. -/
theorem two_site_ratio_coefficient (c r u : ℝ) (hc : 0 < c) :
    let Q : Matrix TwoSites TwoSites ℝ := Matrix.of (twoGenerator c r)
    let denom1 := Q ff f
    let denom2 := (Q * Q) ff f / 2
    let numer1 := u * denom1
    let numer2 := u^2 * denom2 + u*(1-u) * (∑ x ∈ siteOneCoalesced, Q ff x * Q x f)
    (numer2 - numer1 * denom2 / denom1) / denom1 - c*u*(1-u)/2 = r*u*(1-u)/2 := by
  dsimp only
  obtain ⟨h1,h2,h3⟩ := two_site_generator_terms c r
  rw [h1,h2,h3]
  field_simp
  ring

end FounderARG
