module

public import ParsimonyTies.Main

@[expose] public section

namespace ParsimonyTiesChallenge

open ParsimonyTies

/-- Theorem 1. Fixed-priority MP is admissible against every randomized rule. -/
theorem priority_admissible {n r k : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (C : Finset (Graph n)) (hC : representsTrees C) (rank : Graph n → ℕ)
    (hRank : Set.InjOn rank (↑C : Set (Graph n))) (D : Rule n r k)
    (hD : stochastic C D) (hChoice : ∀ x T, D x T = 1 ↔ priorityChoice C rank x T) :
    admissible C D := by
  exact ParsimonyTies.priority_admissible hn hr hk C hC rank hRank D hD hChoice

/-- Theorem 4. A single decision rule improves a full-support MP tie rule on a dense
set of legal parameters for every topology, with weak gain everywhere. -/
theorem stochastic_ties_dominated {n r k : ℕ} (hn : 5 ≤ n) (hr : 2 ≤ r) (hk : 16 ≤ k)
    (C : Finset (Graph n)) (hC : representsTrees C) (D : Rule n r k)
    (hD : stochastic C D) (hSupport : ∀ x T, 0 < D x T ↔ minimumScore C x T) :
    ∃ F : Rule n r k, stochastic C F ∧
      (∀ T ∈ C, ∀ p, legal r T p → correct D T p ≤ correct F T p) ∧
      (∀ T ∈ C, denseGain T D F) ∧
      (∀ x T, 0 < F x T ↔ minimumScore C x T) := by
  exact ParsimonyTies.stochastic_ties_dominated hn hr hk C hC D hD hSupport

end ParsimonyTiesChallenge
