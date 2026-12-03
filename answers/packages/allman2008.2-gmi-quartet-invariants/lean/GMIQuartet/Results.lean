module

public import GMIQuartet.Model

@[expose] public section

namespace GMIQuartet

open scoped BigOperators

-- BEGIN CENTRALIZER TARGET
/-- Lemma 2, the centralizer of a matrix with a cyclic vector over a commutative ring. -/
theorem cyclic_centralizer {k : ℕ} {K : Type*} [CommRing K]
    (B : Square k K) (v : Fin k → K)
    (hV : IsUnit (Matrix.det (fun r i : Fin k => (B ^ i.val).mulVec v r)))
    (Z : Square k K) :
    Z * B = B * Z ↔ ∃! c : Fin k → K, Z = ∑ i : Fin k, c i • B ^ i.val := by
-- END CENTRALIZER TARGET
  -- Determine the coefficients from the image of v and use the cyclic basis.
  sorry

-- BEGIN MAIN TARGET
/-- Theorem 1, global equality of ideals after saturation. -/
theorem projected_saturation (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    (projectedIdeal k).IsPrime ∧ delta k ∉ projectedIdeal k ∧
    ∀ f : ObservedRing k, f ∈ projectedIdeal k ↔
      ∃ m : ℕ, delta k ^ m * f ∈ selectedIdeal k := by
-- END MAIN TARGET
  -- Prove the rank-chart isomorphism and reducedness of its two frame conditions.
  sorry

-- BEGIN FULL TARGET
/-- Theorem 1, extension to the homogeneous ideal and stochastic normalization. -/
theorem full_and_normalized (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    fullIdeal k = (projectedIdeal k).map (visibleInclusion k) ∧
    normalizedIdeal k = fullIdeal k ⊔ Ideal.span {normalization k} := by
-- END FULL TARGET
  -- Eliminate the freely translated constant coordinates and normalize the cone.
  sorry

-- BEGIN ELIMINATION TARGET
/-- Corollary 4, elimination of the single inverse variable and a generation degree bound. -/
theorem finite_generators (k : ℕ) [NeZero k] (hk : 2 ≤ k) :
    projectedIdeal k = (auxiliaryIdeal k).comap (auxiliaryInclusion k) ∧
    projectedIdeal k = Ideal.span {f : ObservedRing k |
      f ∈ projectedIdeal k ∧ f.totalDegree ≤ generatorBound k} := by
-- END ELIMINATION TARGET
  -- Use the localization presentation and the corrected Macaulay bound.
  sorry

-- BEGIN EXAMPLE TARGET
/-- Theorem 5, a point in the pivot chart passing all rank-minor tests alone. -/
theorem rank_minors_insufficient (k : ℕ) [NeZero k] (hk : 3 ≤ k) :
    let point := fun i : Visible k => exampleFlattening i.val.1 i.val.2
    MvPolynomial.eval point (delta k) ≠ 0 ∧
    (∀ f ∈ observedMinors k, MvPolynomial.eval point f = 0) ∧
    ∃ f ∈ projectedIdeal k, MvPolynomial.eval point f ≠ 0 := by
-- END EXAMPLE TARGET
  -- Use the Vandermonde pivot and the one-entry perturbation in the third slice.
  sorry

end GMIQuartet
