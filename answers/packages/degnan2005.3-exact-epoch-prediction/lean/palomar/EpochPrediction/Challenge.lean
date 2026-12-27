import EpochPrediction.Defs

open scoped BigOperators
open EpochPrediction
namespace EpochPredictionChallenge

variable {F : Type*} [Fintype F] [DecidableEq F]
variable {S T : Type*} [Fintype S] [Fintype T]

theorem race_partition (e : Epoch F) (f : F) :
    e.stop f + (∑ h, e.jump f h) + e.kill f = 1 := by sorry

theorem first_event (e : Epoch F) (f h : F) :
    e.kernel f h = (if f = h then e.stop f else 0) +
      ∑ u, e.jump f u * e.kernel u h := by sorry

theorem epoch_mass (e : Epoch F) (input : F → ℝ) :
    (∑ h, e.output input h) + e.lost input = ∑ h, input h := by sorry

theorem root_first_event (r : Coalescence F) (complete : F → Bool)
    (htotal : ∀ f, if complete f then r.total f = 0 else 0 < r.total f) (f : F) :
    r.rootKernel complete f = (if complete f then 1 else
      ∑ h, r.rootJump f h * r.rootKernel complete h) := by sorry

theorem posterior_sums_to_one (prior : Law S) (likelihood : S → ℝ)
    (hp : 0 < expectation prior likelihood) :
    (∑ s, posterior prior likelihood s) = 1 := by sorry

theorem mismatch_variance (prior : Law S) (p : S → Law T) :
    independentMismatch prior p - sharedMismatch prior p =
      ∑ g, variance prior (fun s => (p s).mass g) := by sorry

theorem marked_transition (k : ℕ) (z : Mark) (hk : 2 ≤ k)
    (hz : numMarked z ≤ k) : (∑ y, markJump k z y) = 1 := by sorry

theorem triplet_disagreement (prior : Law S) (preferred : S → Fin 3)
    (q : S → ℝ) (p : S → Law (Fin 3))
    (hform : ∀ s g, (p s).mass g = tripletMass (preferred s) (q s) g)
    (huniform : ∀ g, predMarginal prior p g = 1 / 3) :
    sharedMismatch prior p = 4 / 3 * expectation prior q -
        2 / 3 * expectation prior (fun s => (q s)^2) ∧
      independentMismatch prior p = 2 / 3 := by sorry

end EpochPredictionChallenge
