module

public import ContinuousLikelihood.Model
public import ContinuousLikelihood.Determinant

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Summing out the other leaves does not increase the entrywise error. -/
theorem pair_perturbation {n r : ℕ} (p q : Law (Pattern n r))
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (a b : Fin n) :
    |mag p a b - mag q a b| ≤ 2 * tv p q := by
  sorry

/-- A cross factorization gives equality of the determinant products even at singular matrices. -/
theorem cross_identity {n r : ℕ} (q : Law (Pattern n r)) (a b c d : Fin n)
    (hc : crosses q a b c d) :
    mag q a b * mag q c d = mag q a d * mag q c b := by
  sorry

/-- Dividing by the true arm factors separates the two products on a wrong quartet. -/
theorem quartet_separation {n r : ℕ} (p q : Law (Pattern n r)) (s u : ℝ)
    (hp : ProbabilityLaw p) (hq : ProbabilityLaw q) (hs : 0 < s) (hu : 0 ≤ u) (hu1 : u < 1)
    (a b c d : Fin n) (ht : arms p s u a b c d)
    (hqf : crosses q a b c d ∨ crosses q a b d c) :
    gap s u ≤ tv p q := by
  sorry

end ContinuousLikelihood
