import SteinerRealization.Main

-- This file imports no Challenge and contains no proof placeholders.

namespace SteinerRealizationChallenge

open SteinerRealization
open scoped BigOperators

variable {V : Type*} [DecidableEq V] {I : Type*} [Fintype I]

theorem protected_card_le (X : Finset V) (A : I → Finset V)
    (w : ∀ i, Witness (A i)) :
    (protectedSites X A w).card ≤ protectionSize X A := by
  exact SteinerRealization.protected_card_le X A w

theorem transport_realizes (N M : Network V) (A : I → Finset V) (D : I → ℝ)
    (W : Finset V) (hN : Realizes N A D) (hp : PairwiseReduction N M W)
    (w : ∀ i, Witness (A i))
    (hs : ∀ i, (w i).sites ⊆ W)
    (hc : ∀ i, (w i).weight N.distance = D i) : Realizes M A D := by
  exact SteinerRealization.transport_realizes N M A D W hN hp w hs hc

theorem finite_realization_reduction
    (Allowed : Network V → Prop) (pairwise : PairwiseSparsifier Allowed)
    (N : Network V) (hAllowed : Allowed N)
    (X : Finset V) (A : I → Finset V) (D : I → ℝ)
    (hXne : X.Nonempty) (hX : X ⊆ N.sites) (hA : ∀ i, A i ⊆ X)
    (hN : Realizes N A D) :
    ∃ M, Allowed M ∧ Realizes M A D ∧
      M.totalLength ≤ N.totalLength ∧
      M.sites.card ≤ pairBudget (protectionSize X A) := by
  exact SteinerRealization.finite_realization_reduction Allowed pairwise N hAllowed X A D hXne hX hA hN

theorem explicit_table_arithmetic (q r : ℕ)
    (hsubsets : 2 ^ r - r - 1 ≤ q) (hsizes : r - 1 ≤ q) :
    2 ^ r ≤ 2 * (q + 1) ∧ 3 ^ r ≤ 4 * (q + 1) ^ 2 := by
  exact SteinerRealization.explicit_table_arithmetic q r hsubsets hsizes

end SteinerRealizationChallenge
