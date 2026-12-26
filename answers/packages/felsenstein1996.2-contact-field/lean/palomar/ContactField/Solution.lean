module

public import ContactField.Results

public section

open scoped BigOperators
open ContactField

namespace ContactFieldChallenge

theorem normalized_likelihood {n : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (m : Model n H) (valid : m.valid) :
    0 < m.normalizer ∧ (∑ z, m.hiddenPrior z) = 1 ∧
    m.likelihood = m.evidence / m.normalizer ∧
    ((∀ e ∈ m.contacts, ∀ h h', m.potential e h h' = 1) →
      m.normalizer = 1 ∧ m.likelihood = m.forwardLikelihood) := by
  exact ContactField.normalized_likelihood m valid

theorem exact_elimination {V H : Type} [Fintype V] [DecidableEq V] [Fintype H]
    (factors : List (Factor V H)) (order : List V)
    (complete : completeOrder order)
    (scopes : ∀ f ∈ factors, f.respectsScope) (anchor : V → H) :
    factorProduct (finish order factors) anchor = partition factors ∧
    (finish order factors).length ≤ factors.length + order.length := by
  exact ContactField.exact_elimination factors order complete scopes anchor

theorem elimination_cost {V H : Type} [DecidableEq V] [Fintype H]
    (factors : List (Factor V H)) (order : List V) (w : ℕ)
    (width : ∀ step ∈ eliminationTrace order factors, step.2 ≤ w + 1) :
    ((eliminationTrace order factors).map Prod.fst).sum ≤ factors.length + order.length ∧
    replacementCost (Fintype.card H) (eliminationTrace order factors) ≤
      (factors.length + 2 * order.length) * (Fintype.card H) ^ (w + 1) := by
  exact ContactField.elimination_cost factors order w width

theorem factor_width {n : ℕ} {H : Type} [Fintype H]
    (m : Model n H) (order : List (Fin (n + 1))) (_complete : completeOrder order) :
    ∀ step ∈ eliminationTrace order m.dataFactors,
      step.2 ≤ inducedWidth (interactionGraph m.contacts) order + 1 := by
  exact ContactField.factor_width m order _complete

theorem likelihood_elimination {n : ℕ} {H : Type} [Fintype H] [Nonempty H]
    (m : Model n H) (_valid : m.valid) (order : List (Fin (n + 1)))
    (complete : completeOrder order) (anchor : Fin (n + 1) → H) :
    factorProduct (finish order m.priorFactors) anchor = m.normalizer ∧
    factorProduct (finish order m.dataFactors) anchor = m.evidence ∧
    m.likelihood = factorProduct (finish order m.dataFactors) anchor /
      factorProduct (finish order m.priorFactors) anchor := by
  exact ContactField.likelihood_elimination m _valid order complete anchor

theorem distinct_tips_emission (u : ℝ) (left right : Fin 20)
    (distinct : left ≠ right) :
    pairTipEmission u left right = (1 - u ^ 2) / 400 := by
  exact ContactField.distinct_tips_emission u left right distinct

theorem positive_reduction_inputs {n : ℕ}
    (contacts : Finset (Fin (n + 1) × Fin (n + 1))) (ordered : orderedContacts contacts) :
    (reductionModel contacts).valid ∧
    (∀ i h, 0 < (reductionModel contacts).emission i h) ∧
    (∀ i j : Fin 20, 0 < equalInputKernel (1 / 2) i j ∧
      0 < equalInputKernel (1 - slowKernelGap (n + 1)) i j) := by
  exact ContactField.positive_reduction_inputs contacts ordered

end ContactFieldChallenge
