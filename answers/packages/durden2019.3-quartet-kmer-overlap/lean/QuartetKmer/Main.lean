import QuartetKmer.Derivatives
import QuartetKmer.LocalOverlap

/-! Positive-interior two-mer nonidentifiability for different quartet splits. -/
noncomputable section
namespace QuartetKmer

/-- The two distinct quartet topologies have a nonempty open overlap of their
six expected two-mer signals, with all five edges strictly positive and a
strictly positive coalescent population parameter on both trees. -/
theorem two_mer_open_overlap :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧
      W ⊆ (chart12 '' positiveDomain) ∩ (chart14 '' positiveDomain) := by
  have H := exists_open_overlap_of_inward_direction
    chart12_hasStrictFDerivAt chart14_hasStrictFDerivAt star_same_image
    (ContinuousLinearMap.proj (4 : Fin 6)) (ContinuousLinearMap.proj (4 : Fin 6))
    observationDirection inverse12_inward inverse14_inward
    outerDomain_open outerDomain_open star_in_outerDomain star_in_outerDomain
  simpa [positiveDomain, star] using H

theorem positiveDomain_open : IsOpen positiveDomain :=
  outerDomain_open.inter (isOpen_lt continuous_const (continuous_apply (4 : Fin 6)))

theorem chart12_continuousOn : ContinuousOn chart12 positiveDomain := by
  intro p hp
  rcases hp.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hs⟩
  have hd1 : 1 + p 5 ≠ 0 := ne_of_gt (by linarith)
  have hd2 : 1 + 2*p 5 ≠ 0 := ne_of_gt (by linarith)
  have hc : ContinuousAt chart12 p := by
    unfold chart12 path12 signal
    fun_prop (disch := assumption)
  exact hc.continuousWithinAt

/-- An open set of source parameters, not only a boundary or exceptional
subvariety, has positive-parameter competitors of the other topology. -/
theorem two_mer_open_parameter_ambiguity :
    ∃ U : Set E, IsOpen U ∧ U.Nonempty ∧ U ⊆ positiveDomain ∧
      ∀ p ∈ U, ∃ q ∈ positiveDomain, chart14 q = chart12 p := by
  obtain ⟨W, hWo, hWn, hW⟩ := two_mer_open_overlap
  exact exists_open_source_ambiguity positiveDomain_open chart12_continuousOn hWo hWn hW

/-- In particular, there are exact collisions away from zero-length or
infinite-length branches. The theorem is existential and not based on a
rounded numerical example. -/
theorem two_mer_positive_collision :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      chart12 p = chart14 q := by
  obtain ⟨W, _, ⟨z, hz⟩, hW⟩ := two_mer_open_overlap
  obtain ⟨⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hW hz
  exact ⟨p, q, hp, hq, hpz.trans hqz.symm⟩

/-- The affine rescaling from signals to normalized expected two-mer squared
Euclidean distances is injective, so equality is precisely preserved. -/
theorem normalized_distance_eq_iff (a b : E) :
    normalizedDistance a = normalizedDistance b ↔ a = b := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    simp only [normalizedDistance] at hi
    linarith
  · rintro rfl; rfl

theorem two_mer_distance_collision :
    ∃ p q : E, p ∈ positiveDomain ∧ q ∈ positiveDomain ∧
      normalizedDistance (chart12 p) = normalizedDistance (chart14 q) := by
  obtain ⟨p, q, hp, hq, heq⟩ := two_mer_positive_collision
  exact ⟨p, q, hp, hq, congrArg normalizedDistance heq⟩

end QuartetKmer
