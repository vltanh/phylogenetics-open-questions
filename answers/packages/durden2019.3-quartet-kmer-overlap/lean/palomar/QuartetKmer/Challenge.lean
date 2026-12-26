import QuartetKmer.AllKDefs

/- Deliberate independent comparison goals; placeholders belong only here. -/

noncomputable section
namespace QuartetKmerChallenge
open QuartetKmer

theorem star_same_image :
    chart12 star = chart14 star := by sorry

theorem nonsingular_certificate :
    jac12.det ≠ 0 ∧ jac14.det ≠ 0 := by sorry

theorem inward_certificate :
    Matrix.mulVec jac12 inward12 = observationDirection ∧
    Matrix.mulVec jac14 inward14 = observationDirection ∧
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

theorem population_ratio_derivative (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  sorry

theorem quotient_injectivity (w : E) (ha : 0 < quotientA w)
    (hd : 0 < quotientB w - quotientA w) :
    Function.Injective (normal12 w) ∧ Function.Injective (normal14 w) := by
  sorry

theorem quotient_inward_coordinate (w : E) (ha : quotientA w ≠ 0)
    (z : E) (hz : normal14 w z = normalInward) :
    z 4 = (quotientB w - quotientA w) / quotientA w := by
  sorry

theorem small_fidelity_ordering {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      w (3*ε^2) + w (8*ε^2) < w (2*ε^2) + w (12*ε^2) ∧
      w (4*ε^2) + w (6*ε^2) < w (3*ε^2) + w (8*ε^2) := by
  sorry

theorem all_k_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' positiveDomain) ∩ (merChart14 k '' positiveDomain) := by
  sorry

theorem all_k_open_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, merChart14 k q = merChart12 k p := by
  sorry

theorem mer_normalized_distance_eq_iff (k : ℕ) (a b : E) :
    merNormalizedDistance k a = merNormalizedDistance k b ↔ a = b := by
  sorry

theorem all_k_distance_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => merNormalizedDistance k (merChart12 k p)) '' positiveDomain) ∩
        ((fun p => merNormalizedDistance k (merChart14 k p)) '' positiveDomain) := by
  sorry

theorem all_k_distance_collision (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      merNormalizedDistance k (merChart12 k p) =
        merNormalizedDistance k (merChart14 k q) := by
  sorry

end QuartetKmerChallenge
