import RadiusNonuniqueness.Certificates
import RadiusNonuniqueness.Robustness

set_option autoImplicit false

open scoped BigOperators

namespace RadiusNonuniqueness

theorem mixture_has_half_radius : HasRadius mixture (1 / 2) :=
  certified_has_half_radius mixture mixture_certificate

theorem bme_has_half_radius : HasRadius base (1 / 2) :=
  certified_has_half_radius base bme_certificate

theorem mixture_no_larger_radius :
    ∀ r : ℝ, 1 / 2 < r → ¬HasRadius mixture r := by
  intro r hr h
  let d : Coord → ℝ := fun p => (boundaryTwice p : ℝ) / 2
  have herr : ∀ p : Coord, |d p - treeMetric witnessT (fun _ => 1) p| ≤ 1 / 2 := by
    intro p
    have hc : |((unitMetric witnessT p - unitMetric witnessU p : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast boundary_error_certificate p
    rw [treeMetric_unit]
    dsimp [d, boundaryTwice]
    simp only [Int.cast_add, Int.cast_sub] at *
    have heq :
        ((unitMetric witnessT p : ℝ) + (unitMetric witnessU p : ℝ)) / 2 -
            (unitMetric witnessT p : ℝ) =
          -(((unitMetric witnessT p : ℝ) - (unitMetric witnessU p : ℝ)) / 2) := by
      ring
    rw [heq, abs_neg, abs_div]
    norm_num
    linarith
  have hlt := h witnessT (fun _ => 1) 1 (1 / 2) d
    (by norm_num) (by intro s hs; norm_num) (by norm_num)
    (by simpa using hr) herr witnessU (Ne.symm witness_topologies.2.2)
  change score mixture witnessT (fun p => (boundaryTwice p : ℝ) / 2) <
    score mixture witnessU (fun p => (boundaryTwice p : ℝ) / 2) at hlt
  rw [score_of_half_integer_data, score_of_half_integer_data,
      boundary_tie_certificate] at hlt
  exact (lt_irrefl _ hlt)

theorem mixture_exact_half_radius : ExactHalfRadius mixture :=
  ⟨mixture_has_half_radius, mixture_no_larger_radius⟩

theorem bme_unique_witness : UniqueMinimum base witnessData witnessT := by
  intro u hne
  obtain ⟨ht, hb, hu, hc⟩ := witness_integer_bounds
  rw [ht]
  have hbound := hb u hne
  omega

theorem mixture_unique_witness : UniqueMinimum mixture witnessData witnessU := by
  intro u hne
  obtain ⟨ht, hb, hu, hc⟩ := witness_integer_bounds
  rw [hu]
  have hbound := hc u hne
  omega

theorem witness_scores :
    score base witnessT (fun p => (witnessData p : ℝ)) = 141 / 16 ∧
    score mixture witnessU (fun p => (witnessData p : ℝ)) = 437 / 8 := by
  obtain ⟨ht, hb, hu, hc⟩ := witness_integer_bounds
  rw [score_of_integer_data, score_of_integer_data, ht, hu]
  norm_num

/-- A permutation-invariant member of Kleinman's actual class, with sharp
radius 1/2, that makes a different unique choice from BME on a strict metric. -/
theorem symmetric_counterexample :
    (∀ (t : TreeId) (p : Coord),
      (mixture t p : ℚ) / 16 = kleinmanCoefficient (topology t) p) ∧
    FConsistent ∧ PermutationInvariant ∧ ExactHalfRadius mixture ∧
    StrictMetric witnessData ∧ UniqueMinimum base witnessData witnessT ∧
    UniqueMinimum mixture witnessData witnessU ∧ witnessT ≠ witnessU := by
  exact ⟨kleinman_identity, split_consistency, permutation_invariance,
    mixture_exact_half_radius, witness_is_metric, bme_unique_witness,
    mixture_unique_witness, witness_topologies.2.2⟩

end RadiusNonuniqueness
