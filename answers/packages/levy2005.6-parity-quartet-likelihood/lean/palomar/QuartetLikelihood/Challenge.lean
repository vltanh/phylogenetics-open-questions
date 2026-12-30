import QuartetLikelihood.Defs

open scoped BigOperators

namespace QuartetLikelihoodChallenge

open QuartetLikelihood

noncomputable section

/-- Lemma 1, the complete folded table is recovered from seven empirical moments. -/
theorem folded_inversion (f : Row) (hf : positiveLaw f) :
    observedProb (pairMoment f) (parityMoment f) = f := by
  sorry

/-- Lemma 1, changing only parity preserves every three-taxon marginal. -/
theorem same_triple_marginal {f g : Row} (hf : positiveLaw f) (hg : positiveLaw g)
    (hp : ∀ i j, i < j → pairMoment f i j = pairMoment g i j) :
    ∀ i y, tripleMass f i y = tripleMass g i y := by
  sorry

/-- Lemma 2, coherent triple weights recover the entries of a pair array. -/
theorem coherent_triple_inverse {n : ℕ} (hn : 5 ≤ n) (d : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, d i j = d j i) (i j : Fin n) (hij : i ≠ j) :
    let F := pairProjection (fun i j k => (d i j+d i k+d j k)/2)
    let total := (∑ i : Fin n, rowSum F i) / (3 * ((n : ℝ) - 2))
    let r := fun i => (rowSum F i-total) / (2 * ((n : ℝ) - 3))
    d i j = (F i j-r i-r j) / ((n : ℝ) - 4) := by
  sorry

/-- Theorem 3, the deterministic cubic error for a known or distance-fitted star. -/
theorem local_profile (a : Leaf → ℝ) (ha : ∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧
      ∀ (f : Row) (T U : Split), positiveLaw f → dist f (QuartetLikelihood.star a) < δ →
        (∀ i j, i < j → 0 < pairMoment f i j) ∧
        (∀ i, starFit f i ∈ Set.Ioo (0 : ℝ) 1) ∧
        |profile T f - profile U f - (gain f a T - gain f a U)| ≤
          C * (dist f (QuartetLikelihood.star a))^3 ∧
        |profile T f - profile U f - (gain f (starFit f) T - gain f (starFit f) U)| ≤
          C * (dist f (QuartetLikelihood.star a))^3 := by
  sorry

/-- Theorem 4, exact Gram-projection entries certifying the example. -/
theorem example_projection_certificate :
    let a := exampleStar
    let p := QuartetLikelihood.star a
    let r := residual a
    let plus := exampleDirection true
    let minus := exampleDirection false
    (117675 * QuartetLikelihood.inner p (r 0) (r 0), 117675 * QuartetLikelihood.inner p (r 1) (r 1),
      117675 * QuartetLikelihood.inner p (r 2) (r 2)) = (1700, 3124, 3124) ∧
    (117675 * QuartetLikelihood.inner p plus (r 0), 117675 * QuartetLikelihood.inner p plus (r 1),
      117675 * QuartetLikelihood.inner p plus (r 2)) = (10560, -3924, 16996) ∧
    (117675 * QuartetLikelihood.inner p minus (r 0), 117675 * QuartetLikelihood.inner p minus (r 1),
      117675 * QuartetLikelihood.inner p minus (r 2)) = (2880, -23892, -2972) := by
  sorry

/-- Theorem 4, a common set of triple margins and opposite profiled ML winners. -/
theorem identical_triples_different_winners :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
      let f := «example» true e
      let g := «example» false e
      positiveLaw f ∧ positiveLaw g ∧
      (∀ i y, tripleMass f i y = tripleMass g i y) ∧
      (∀ T : Split, T ≠ 2 → profile T f < profile 2 f) ∧
      (∀ T : Split, T ≠ 0 → profile T g < profile 0 g) ∧
      (∃ a s, (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧ s ∈ Set.Ioo (0 : ℝ) 1 ∧
        admissible 2 a s ∧ logLikelihood f (modelProb 2 a s) = profile 2 f) ∧
      (∃ a s, (∀ i, a i ∈ Set.Ioo (0 : ℝ) 1) ∧ s ∈ Set.Ioo (0 : ℝ) 1 ∧
        admissible 0 a s ∧ logLikelihood g (modelProb 0 a s) = profile 0 g) := by
  sorry

/-- Theorem 4, an equal-size integer example in folded count coordinates. -/
theorem positive_count_tables :
    ∃ u v : Pattern → ℕ, (∀ x, 0 < u x ∧ 0 < v x) ∧
      (∑ x : Pattern, u x) = (∑ x : Pattern, v x) ∧
      (∀ i y, tripleMass (fromCounts u) i y = tripleMass (fromCounts v) i y) ∧
      (∀ T : Split, T ≠ 2 → profile T (fromCounts u) < profile 2 (fromCounts u)) ∧
      (∀ T : Split, T ≠ 0 → profile T (fromCounts v) < profile 0 (fromCounts v)) := by
  sorry

end

end QuartetLikelihoodChallenge
