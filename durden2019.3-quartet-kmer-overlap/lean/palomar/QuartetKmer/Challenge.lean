import QuartetKmer.Defs

/- Deliberate independent comparison goals; placeholders belong only here. -/

noncomputable section
namespace QuartetKmerChallenge
open QuartetKmer

theorem star_same_image :
    chart12 star = chart14 star := by sorry

theorem nonsingular_certificate :
    jac12.det ≠ 0 ∧ jac14.det ≠ 0 := by sorry

theorem inward_certificate :
    jac12 *ᵥ inward12 = observationDirection ∧
    jac14 *ᵥ inward14 = observationDirection ∧
    0 < inward12 4 ∧ 0 < inward14 4 := by sorry

theorem two_mer_open_overlap :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (chart12 '' positiveDomain) ∩ (chart14 '' positiveDomain) := by sorry

theorem two_mer_open_parameter_ambiguity :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, chart14 q = chart12 p := by sorry

theorem normalized_distance_eq_iff :
    ∀ a b : E, normalizedDistance a = normalizedDistance b ↔ a = b := by sorry

theorem two_mer_distance_collision :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      normalizedDistance (chart12 p) = normalizedDistance (chart14 q) := by sorry

end QuartetKmerChallenge
