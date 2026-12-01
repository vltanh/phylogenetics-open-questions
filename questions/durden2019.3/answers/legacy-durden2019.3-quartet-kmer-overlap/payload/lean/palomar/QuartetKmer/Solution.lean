import QuartetKmer.AllKMain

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
    Matrix.mulVec jac12 inward12 = observationDirection ∧
    Matrix.mulVec jac14 inward14 = observationDirection ∧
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

theorem population_ratio_derivative (k : ℕ) (hk : 2 ≤ k) :
    HasDerivAt (populationRatio k) (((k : ℝ)-1)/3) 0 := by
  exact QuartetKmer.populationRatio_hasDerivAt hk

theorem quotient_injectivity (w : E) (ha : 0 < quotientA w)
    (hd : 0 < quotientB w - quotientA w) :
    Function.Injective (normal12 w) ∧ Function.Injective (normal14 w) := by
  exact ⟨QuartetKmer.normal12_injective w (ne_of_gt hd),
    QuartetKmer.normal14_injective w (ne_of_gt ha)⟩

theorem quotient_inward_coordinate (w : E) (ha : quotientA w ≠ 0)
    (z : E) (hz : normal14 w z = normalInward) :
    z 4 = (quotientB w - quotientA w) / quotientA w := by
  exact QuartetKmer.normal14_inward_coordinate w ha z hz

theorem small_fidelity_ordering {w : ℝ → ℝ} {d : ℝ}
    (hw : HasDerivAt w d 0) (hd : 0 < d) (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      w (3*ε^2) + w (8*ε^2) < w (2*ε^2) + w (12*ε^2) ∧
      w (4*ε^2) + w (6*ε^2) < w (3*ε^2) + w (8*ε^2) := by
  exact QuartetKmer.exists_fidelity_below_of_deriv_pos hw hd η hη

theorem all_k_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (merChart12 k '' positiveDomain) ∩ (merChart14 k '' positiveDomain) := by
  exact QuartetKmer.all_k_open_overlap k hk

theorem all_k_open_parameter_ambiguity (k : ℕ) (hk : 2 ≤ k) :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, merChart14 k q = merChart12 k p := by
  exact QuartetKmer.all_k_open_parameter_ambiguity k hk

theorem mer_normalized_distance_eq_iff (k : ℕ) (a b : E) :
    merNormalizedDistance k a = merNormalizedDistance k b ↔ a = b := by
  exact QuartetKmer.mer_normalized_distance_eq_iff k a b

theorem all_k_distance_open_overlap (k : ℕ) (hk : 2 ≤ k) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ ((fun p => merNormalizedDistance k (merChart12 k p)) '' positiveDomain) ∩
        ((fun p => merNormalizedDistance k (merChart14 k p)) '' positiveDomain) := by
  exact QuartetKmer.all_k_distance_open_overlap k hk

theorem all_k_distance_collision (k : ℕ) (hk : 2 ≤ k) :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      merNormalizedDistance k (merChart12 k p) =
        merNormalizedDistance k (merChart14 k q) := by
  exact QuartetKmer.all_k_distance_collision k hk

end QuartetKmerChallenge
