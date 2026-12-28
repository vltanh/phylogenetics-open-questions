import CfnProjection.Defs

noncomputable section

set_option autoImplicit false

open scoped BigOperators

namespace CfnProjectionChallenge

open CfnProjection

theorem balanced_interior (u v w : ℝ)
    (hvu : 0 < v ∧ v < u ∧ u < 1) (hw : v ^ 2 ≤ w ∧ w ≤ u ^ 2) :
    0 < optimumCross u v w / u ∧ optimumCross u v w / u < 1 := by
  sorry

theorem orientation_identity (u v w : ℝ)
    (hvu : 0 < v ∧ v < u ∧ u < 1) (hw : v ^ 2 ≤ w ∧ w ≤ u ^ 2)
    (hp : positiveLaw (folded u v w)) :
    ∀ t : Pattern,
      folded u v w t * foldedUV (fitted u v w) (t.1, t.2.1) =
      fitted u v w t * foldedUV (folded u v w) (t.1, t.2.1) := by
  sorry

theorem pair_indicator_correlation (side : Fin 4 → Bool) (a : Fin 4 → ℝ) (b : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : 0 ≤ b ∧ b ≤ 1) :
    splitFidelity side a b 0 3 * splitFidelity side a b 1 2 ≤ (∏ i, a i) := by
  sorry

theorem odds_projection (u v w : ℝ) (q : SideTable)
    (hp : positiveLaw (folded u v w)) (hf : positiveLaw (fitted u v w))
    (hq : positiveLaw q) :
    divergence (foldedUV (folded u v w)) q -
        divergence (foldedUV (folded u v w)) (foldedUV (fitted u v w)) =
      divergence (foldedUV (fitted u v w)) q +
        (u ^ 2 - w) / 4 * Real.log (oddsRatio q) := by
  sorry

theorem likelihood_projection (u v w κ : ℝ) (q : Pattern → ℝ)
    (hvu : 0 < v ∧ v < u ∧ u < 1) (hw : v ^ 2 ≤ w ∧ w ≤ u ^ 2)
    (hp : positiveLaw (folded u v w)) (hf : positiveLaw (fitted u v w))
    (hq : positiveLaw q) (ho : 1 ≤ oddsRatio (foldedUV q))
    (hκ : 0 < κ ∧ κ ≤ 1)
    (hdom : ∀ t, κ * foldedUV (fitted u v w) t ≤ foldedUV (folded u v w) t) :
    κ / 2 * (l1Distance (fitted u v w) q) ^ 2 ≤
      κ * divergence (fitted u v w) q ∧
    κ * divergence (fitted u v w) q ≤ score (folded u v w) (fitted u v w) -
      score (folded u v w) q := by
  sorry

theorem separation_by_contrast (r q : Fin 4 → Fin 4 → ℝ) (d : ℝ)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hq : ∀ i j, 0 ≤ q i j ∧ q i j ≤ 1)
    (hd : ∀ i j, |r i j - q i j| ≤ d) (hcontrast : pairContrast q ≤ 0) :
    pairContrast r / 4 ≤ d := by
  sorry

theorem positive_perturbation_gap (p h best rival : Pattern → ℝ)
    (κ «λ» ω α : ℝ)
    (hp : positiveLaw p) (hb : positiveLaw best) (hr : positiveLaw rival)
    (hh : (∀ x, 0 ≤ h x) ∧ (∑ x, h x) = 1)
    (hκ : 0 < κ) («hλ» : 0 < «λ» ∧ ∀ x, «λ» ≤ best x) (hω : 0 < ω)
    (hα : 0 ≤ α ∧ α < perturbationBound κ «λ» ω)
    (hsep : ω ≤ l1Distance best rival)
    (hgap : κ / 2 * (l1Distance best rival) ^ 2 ≤ score p best - score p rival) :
    score (mixedData p h α) rival < score (mixedData p h α) best := by
  sorry

end CfnProjectionChallenge
