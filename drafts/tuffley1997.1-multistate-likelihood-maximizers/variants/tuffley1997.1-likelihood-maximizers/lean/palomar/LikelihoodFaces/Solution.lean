module

public import LikelihoodFaces.Classification

@[expose] public section

namespace LikelihoodFacesChallenge
open LikelihoodFaces
noncomputable section
variable {V E : Type*} {r : ℕ} [Fintype E] [DecidableEq E]

theorem likelihood_bound (d : Data V E r) {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {q : E → ℝ} (hq : Admissible q) :
    likelihood d a q ≤ a ^ minimumCount d := by
  exact LikelihoodFaces.likelihood_le d ha0 ha1 hq

theorem maximum_attained (d : Data V E r) (a : ℝ) :
    ∃ C : Finset E, likelihood d a (endpoint C) = a ^ minimumCount d := by
  exact LikelihoodFaces.maximum_endpoint_attained d a

theorem full_classification (d : Data V E r) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {q : E → ℝ} (hq : Admissible q) :
    Maximizes d a q ↔
      Valid d (saturated q) ∧ componentCount d (positive q) = minimumCount d := by
  exact LikelihoodFaces.maximizes_iff d ha0 ha1 hq

theorem uniform_r_classification (d : Data V E r)
    (hr : 2 ≤ r) {q : E → ℝ} (hq : Admissible q) :
    Maximizes d (r : ℝ)⁻¹ q ↔
      Valid d (saturated q) ∧ componentCount d (positive q) = minimumCount d := by
  exact LikelihoodFaces.symmetric_maximizers d hr hq

theorem support_invariance (d : Data V E r) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) {q q' : E → ℝ}
    (hq : Admissible q) (hq' : Admissible q')
    (hs : saturated q = saturated q') (hp : positive q = positive q') :
    Maximizes d a q ↔ Maximizes d a q' := by
  exact LikelihoodFaces.same_support_same_optimality d ha0 ha1 hq hq' hs hp

end
end LikelihoodFacesChallenge
