import QuartetKmer.Main

noncomputable section
namespace QuartetKmerChallenge
open QuartetKmer

theorem star_same_image :
    chart12 star = chart14 star := by
  exact QuartetKmer.star_same_image

theorem nonsingular_certificate :
    jac12.det ≠ 0 ∧ jac14.det ≠ 0 := by
  exact ⟨QuartetKmer.det12_ne_zero, QuartetKmer.det14_ne_zero⟩

theorem inward_certificate :
    jac12 *ᵥ inward12 = observationDirection ∧
    jac14 *ᵥ inward14 = observationDirection ∧
    0 < inward12 4 ∧ 0 < inward14 4 := by
  exact ⟨QuartetKmer.inward12_certificate, QuartetKmer.inward14_certificate,
    by norm_num [inward12], by norm_num [inward14]⟩

theorem two_mer_open_overlap :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (chart12 '' positiveDomain) ∩ (chart14 '' positiveDomain) := by
  exact QuartetKmer.two_mer_open_overlap

theorem two_mer_open_parameter_ambiguity :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, chart14 q = chart12 p := by
  exact QuartetKmer.two_mer_open_parameter_ambiguity

theorem normalized_distance_eq_iff :
    ∀ a b : E, normalizedDistance a = normalizedDistance b ↔ a = b := by
  exact QuartetKmer.normalized_distance_eq_iff

theorem two_mer_distance_collision :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      normalizedDistance (chart12 p) = normalizedDistance (chart14 q) := by
  exact QuartetKmer.two_mer_distance_collision

end QuartetKmerChallenge
