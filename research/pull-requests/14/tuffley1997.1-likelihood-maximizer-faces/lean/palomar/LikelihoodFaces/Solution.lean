module

public import LikelihoodFaces.Faces

@[expose] public section

universe uV uE uX uS

open scoped BigOperators

namespace LikelihoodFacesChallenge
open LikelihoodFaces
variable {V : Type uV} {E : Type uE} {X : Type uX}
  [Fintype E] [DecidableEq E] [Fintype X]

theorem global_maximizer_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    (∀ p : E → ℝ, InCube p → likelihood G χ p ≤ likelihood G χ q) ↔
      Compatible G χ (forced q) ∧ blocks G (possible q) = minBlocks G χ := by
  exact LikelihoodFaces.global_maximizer_iff hr G χ hq

theorem optimum_attained {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X) (χ : X → Fin r) :
    ∃ q : E → ℝ, InCube q ∧ likelihood G χ q = optimum G χ := by
  exact LikelihoodFaces.optimum_attained hr G χ

theorem maximizer_faces_iff {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) :
    likelihood G χ q = optimum G χ ↔
      ∃ D A : Finset E, D ⊆ A ∧ Compatible G χ D ∧
        blocks G A = minBlocks G χ ∧ InFace D A q := by
  exact LikelihoodFaces.maximizer_faces_iff hr G χ hq

theorem deficit_identity {r : ℕ} (G : ObservedGraph V E X) (χ : X → Fin r) (q : E → ℝ) :
    optimum G χ - likelihood G χ q =
      ∑ D : Finset E, weight q D * (optimum G χ - vertexValue G χ D) := by
  exact LikelihoodFaces.deficit_identity G χ q

theorem deficit_ge_cut {r : ℕ} (hr : 2 ≤ r) (G : ObservedGraph V E X)
    (χ : X → Fin r) {q : E → ℝ} (hq : InCube q) (D : Finset E) :
    weight q D * (optimum G χ - vertexValue G χ D) ≤ optimum G χ - likelihood G χ q := by
  exact LikelihoodFaces.deficit_ge_cut hr G χ hq D

theorem symmetric_transition {r : ℕ} (hr : 2 ≤ r) (p : ℝ) (a b : Fin r) :
    (1 - (r : ℝ) * p) * (if a = b then 1 else 0) + ((r : ℝ) * p) / r =
      if a = b then 1 - ((r : ℝ) - 1) * p else p := by
  exact LikelihoodFaces.symmetric_transition hr p a b

end LikelihoodFacesChallenge
