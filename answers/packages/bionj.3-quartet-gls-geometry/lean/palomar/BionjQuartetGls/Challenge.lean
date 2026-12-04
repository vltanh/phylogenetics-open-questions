import BionjQuartetGls.Defs

open scoped BigOperators

namespace BionjQuartetGlsChallenge

theorem bionj_q_equals_opposition_minus_sum (y : Distances) (r : Split) :
    qScore (extendDistance y) 0 r.succ = oppositeSums y r - ∑ v, oppositeSums y v := by
  sorry

theorem profiled_nonnegative_internal_fit (m : Sym2) (positive : positiveDefinite m)
    (x : V2) (s : Split) :
    0 ≤ varFitInternal m x s ∧
    (∀ t : ℝ, 0 ≤ t → profile m x s (varFitInternal m x s) ≤ profile m x s t) ∧
    profile m x s (varFitInternal m x s) = bilinear m x x - improvement m x s := by
  sorry

theorem common_star_edges_vanish_under_contrasts (w : Fin 4 → ℝ) :
    contrasts (oppositeSums (starX w)) = 0 := by
  sorry

theorem split_agreement_for_every_observation_iff_isotropy (C : Sym2)
    (positive : positiveDefinite C) :
    (∀ x s, bnWinner x s ↔ glsWinner (inverse C) x s) ↔
      ∃ scale : ℝ, 0 < scale ∧ C = naturalCovariance scale := by
  sorry

theorem unequal_norms_yield_strict_disagreement_near_bisector (m : Sym2)
    (positive : positiveDefinite m) (i j : Split)
    (longer : bilinear m (ray j) (ray j) < bilinear m (ray i) (ray i)) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ eps : ℝ, 0 < eps → eps < delta →
      let x := ray i + (1 + eps) • ray j
      uniqueBionj x j ∧ uniqueGls m x i := by
  sorry

theorem anisotropy_yields_disagreement_at_arbitrary_small_scale (C : Sym2)
    (positive : positiveDefinite C) (anisotropic : ¬ ∃ c : ℝ, 0 < c ∧ C = naturalCovariance c)
    (radius : ℝ) (positiveRadius : 0 < radius) :
    ∃ x : V2, (∀ i, |x i| < radius) ∧
      ∃ a b : Split, a ≠ b ∧ uniqueBionj x a ∧ uniqueGls (inverse C) x b := by
  sorry

theorem corrected_star_contrast_covariance (q : Fin 4 → ℝ) :
    let v1 := q 0 * q 1 + q 2 * q 3
    let v2 := q 0 * q 2 + q 1 * q 3
    let v3 := q 0 * q 3 + q 1 * q 2
    projected (starCovariance q) = ⟨v1 + v2, v1, v1 + v3⟩ := by
  sorry

theorem binary_star_agreement_iff_three_equal (q : Fin 4 → ℝ) (hq : ∀ i, 0 < q i) :
    (∀ x s, bnWinner x s ↔ glsWinner (inverse (projected (starCovariance q))) x s) ↔
      threeEqual q := by
  sorry

theorem rational_metric_yields_strict_disagreement :
    let x := contrasts (oppositeSums exampleY)
    uniqueBionj x 0 ∧ uniqueGls exampleM x 1 ∧
    (fun s => profile exampleM x s (varFitInternal exampleM x s)) =
      ![1, 49/50, 555/386] ∧ varFitInternal exampleM x 1 = 47/25 := by
  sorry

end BionjQuartetGlsChallenge
