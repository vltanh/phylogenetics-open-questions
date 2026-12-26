import StarMoments.FullStar

/-! Independent comparison target. Source-reviewed, uncompiled draft. -/
namespace StarMomentsChallenge
open StarMoments
open scoped BigOperators

/-- Theorem 1: uniform H-description. -/
theorem projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    InProjection n X Y ↔ Halfspaces n X Y := by
  exact StarMoments.projection_iff_halfspaces hn X Y

/-- Theorem 1: explicit at-most-three-cardinality reconstruction. -/
theorem halfspaces_certificate {n : ℕ} (hn : 4 ≤ n) {X Y : ℝ}
    (h : Halfspaces n X Y) : Nonempty (FanCertificate n X Y) := by
  exact StarMoments.halfspaces_certificate hn h

/-- Four-taxon exact projected test. -/
theorem normalized_four (x y : ℝ) :
    NormalizedProjection 4 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧ 2 * x - 1 ≤ y := by
  exact StarMoments.normalized_four x y

/-- Five-taxon exact projected test. -/
theorem normalized_five (x y : ℝ) :
    NormalizedProjection 5 x y ↔
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ x ∧
      (2 / 3 : ℝ) * x - 1 / 5 ≤ y ∧ 2 * x - 1 ≤ y := by
  exact StarMoments.normalized_five x y

/-- Theorem 2: full-star flat-profile threshold. -/
theorem full_flat_iff {n : ℕ} (hn : 4 ≤ n) (x : ℝ) :
    InStar n (flatProfile x) ↔ 0 ≤ x ∧ pairCount n * x ≤ 6 := by
  exact StarMoments.full_flat_iff hn x

/-- Theorem 2: actual full-star construction. -/
theorem flat_star_of_threshold {n : ℕ} (hn : 3 ≤ n) (x : ℝ)
    (hx : 0 ≤ x) (hbound : pairCount n * x ≤ 6) : InStar n (flatProfile x) := by
  exact StarMoments.flat_star_of_threshold hn x hx hbound

/-- Walsh identity in Section 4. -/
theorem character_orthogonal {n : ℕ} (A B : Finset (Fin n)) :
    (∑ z : Fin n → Bool, character A z * character B z) =
      if A = B then (2 : ℝ) ^ n else 0 := by
  exact StarMoments.character_orthogonal A B

/-- All Fourier moments of the actual density. -/
theorem degree_two_fourier (n : ℕ) (x : ℝ) (A : Finset (Fin n)) :
    fourier (degreeTwoDensity n x) A = flatProfile x A := by
  exact StarMoments.degree_two_fourier n x A

/-- Compatibility with ordinary finite probability marginals. -/
theorem fourier_marginal {n k : ℕ} (f : Fin k ↪ Fin n)
    (p : (Fin n → Bool) → ℝ) (A : Finset (Fin k)) :
    fourier (marginal f p) A = restrictProfile f (fourier p) A := by
  exact StarMoments.fourier_marginal f p A

/-- Theorem 3: full positive probability-law obstruction. -/
theorem every_proper_marginal_obstruction {n : ℕ} (hn : 6 ≤ n) :
    (∀ z : Fin n → Bool, 0 < degreeTwoDensity n (hiddenParameter n) z) ∧
    (∑ z : Fin n → Bool, degreeTwoDensity n (hiddenParameter n) z) = 1 ∧
    (∀ k : ℕ, k < n → ∀ f : Fin k ↪ Fin n,
      InStar k (fourier (marginal f (degreeTwoDensity n (hiddenParameter n))))) ∧
    ¬ InStar n (fourier (degreeTwoDensity n (hiddenParameter n))) := by
  exact StarMoments.every_proper_marginal_obstruction hn

/-- Proposition 4: raw five-taxon probability law. -/
theorem five_mass_probability : (∀ z : Fin 5 → Bool, 0 < fiveMass z) ∧
      (∑ z : Fin 5 → Bool, fiveMass z) = 1 := by
  exact StarMoments.five_mass_probability

/-- Proposition 4: raw five-taxon Fourier verification. -/
theorem five_moments_exact : ∀ A : Finset (Fin 5), fiveMoment A =
      if A = ∅ then 1 else if A.card = 2 then 2 / 5 else 0 := by
  exact StarMoments.five_moments_exact

/-- Proposition 4: quartet full-star membership. -/
theorem quintet_four_marginal_star : InStar 4 (flatProfile (2 / 5 : ℝ)) := by
  exact StarMoments.quintet_four_marginal_star

/-- Proposition 4: full quintet nonmembership. -/
theorem quintet_full_not_star : ¬ InStar 5 (flatProfile (2 / 5 : ℝ)) := by
  exact StarMoments.quintet_full_not_star

/-- Proposition 5: deterministic perturbation certificate. -/
theorem robust_nonmembership {n : ℕ} (hn : 4 ≤ n)
    (X Y X' Y' eX eY : ℝ)
    (hX : |X' - X| ≤ eX) (hY : |Y' - Y| ≤ eY)
    (hgap : 4 * eX + eY < 4 * X - Y - 24) :
    ¬ InProjection n X' Y'  := by
  exact StarMoments.robust_nonmembership hn X Y X' Y' eX eY hX hY hgap

/-- Theorem 1: exact projection of the full endpoint-star model. -/
theorem full_projection_iff_halfspaces {n : ℕ} (hn : 4 ≤ n) (X Y : ℝ) :
    (∃ q : Finset (Fin n) → ℝ, InStar n q ∧
      X = 2 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, q A ∧
      Y = 24 * ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 4, q A) ↔
      Halfspaces n X Y := by
  exact StarMoments.full_projection_iff_halfspaces hn X Y

end StarMomentsChallenge
